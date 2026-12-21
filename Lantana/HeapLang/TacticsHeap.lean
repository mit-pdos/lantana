/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.TacticLemmasHeap
public import Lantana.HeapLang.Tactics

/-! # HeapLang: the tactics of the heap, fork, calls and values

The tactics of HeapLang beyond the pure steps of `Lantana/HeapLang/Tactics.lean`, at a goal
`Δ ⊢ glwp β d J r g i E e Φ` of the proof mode (or `plwp`), after the package's
`HeapLang/Tactics.lean`. A step of the heap or a fork takes the subexpression of its redex in
evaluation position, after the pure steps before it if it is not there yet; it finds the token
`threadExpr i C e`, the bill `thCarriers i D`, one unit of its fuel and the resources of its law
in the context, observes no witness, and continues at the hypotheses `g g` with the bill, the
rest of the fuel, the token at the new expression and what the law gives back, under their
names. The new expression is computed (`lwp_expr_simp`); at a value the postcondition is left to
`lwp_value`.

* `lwp_load`, `lwp_cmpxchg_fail`: a read, with a points-to of the location at any fraction in
  either context (`l ↦□ v` included); `lwp_store`, `lwp_xchg`, `lwp_faa`, `lwp_free`,
  `lwp_cmpxchg_suc`: a write, with the whole points-to in the spatial context. The side
  conditions of a compare-and-exchange are tried, else left as goals.
* `lwp_alloc l with H`, `lwp_alloc l`: the allocation `ref(v)`, the fresh location `l` with
  `H : l ↦ v`.
* `lwp_fork K $$ [H₁ … Hₙ]`: fork, the children `K` of the thread into the forked thread, with
  their fuel `Obl.fuels K 1`; the goals are the forked thread, given `H₁ … Hₙ`, and the rest of
  the program. `K ⊆ D` is tried, else left as a goal.
* `lwp_apply t $$ spats with pats`, `lwp_smart_apply t …`: apply the specification `t` at the
  subexpression, from the outside, at which its conclusion unifies with the goal, bound first
  so that the token is at the context of the bind; a rule stated for `plwp` applies too.
  `lwp_smart_apply` takes pure steps until `t` applies.
* `lwp_value`, `lwp_finish`: at a value, the postcondition, under a model update unless it
  eliminates one; `lwp_finish` computes the expression first and also succeeds elsewhere.
* `lwp_rec`, `lwp_lam`, `lwp_let`, `lwp_seq`, `lwp_if`, `lwp_if_true`, `lwp_if_false`,
  `lwp_unop`, `lwp_binop`, `lwp_op`, `lwp_proj`, `lwp_case`, `lwp_inj`, `lwp_pair`,
  `lwp_closure`, `lwp_match`: the named pure steps, `lwp_pure` at a pattern (the package's
  text); `lwp_rec` unfolds the function of the call and keeps it folded in the body.

## Main statements
`evalPath`, `findHeapRedex`, `runAtomic`, the tactics above -/

@[expose] public section

namespace Lantana.HeapLang

open Iris Iris.BI Iris.ProofMode Lantana

public meta section

open Lean Elab Tactic Meta

/-! ## The subexpressions in evaluation position -/

/-- The value that `e` is, `Exp.val v` up to instance unfolding. -/
def expVal? (e : Expr) : MetaM (Option Expr) := do
  let e ← withTransparency .instances <| whnf (← instantiateMVars e)
  return if e.isAppOfArity ``Exp.val 1 then some (e.getArg! 0) else none

/-- The literal that the value `v` is. -/
def valLit? (v : Expr) : MetaM (Option Expr) := do
  let v ← whnfR (← instantiateMVars v)
  unless v.isAppOfArity ``Val.lit 1 do return none
  return some (← whnfR (v.getArg! 0))

/-- The location `l` of an expression `#l`. -/
def expLoc? (e : Expr) : MetaM (Option Expr) := do
  let some v ← expVal? e | return none
  let some lit ← valLit? v | return none
  return if lit.isAppOfArity ``BaseLit.loc 1 then some (lit.getArg! 0) else none

/-- The integer `n` of a value `#n`. -/
def valInt? (v : Expr) : MetaM (Option Expr) := do
  let some lit ← valLit? v | return none
  return if lit.isAppOfArity ``BaseLit.int 1 then some (lit.getArg! 0) else none

/-- The subexpressions of `e` in evaluation position, from `e` inwards: below a node, its argument
that the contexts of `InCtx` reach, the rightmost one that is not a value. -/
partial def evalPath (e : Expr) : MetaM (List Expr) := do
  let e := (← instantiateMVars e).consumeMData
  let some c := e.getAppFn.constName? | return [e]
  let a := e.getAppArgs
  let order : List Expr :=
    if c == ``Exp.app && a.size == 2 then [a[1]!, a[0]!]
    else if c == ``Exp.unop && a.size == 2 then [a[1]!]
    else if c == ``Exp.binop && a.size == 3 then [a[2]!, a[1]!]
    else if (c == ``Exp.if || c == ``Exp.case) && a.size == 3 then [a[0]!]
    else if (c == ``Exp.pair || c == ``Exp.allocN || c == ``Exp.store || c == ``Exp.xchg ||
        c == ``Exp.faa) && a.size == 2 then [a[1]!, a[0]!]
    else if (c == ``Exp.fst || c == ``Exp.snd || c == ``Exp.injL || c == ``Exp.injR ||
        c == ``Exp.free || c == ``Exp.load) && a.size == 1 then [a[0]!]
    else if c == ``Exp.cmpXchg && a.size == 3 then [a[2]!, a[1]!, a[0]!]
    else if c == ``Exp.label && a.size == 2 then [a[1]!]
    else []
  match ← order.findM? fun x => return !(← isValExp x) with
  | some x => return e :: (← evalPath x)
  | none => return [e]

/-- The first subexpression of `e` in evaluation position, from the outside, at which `pat`
gives its data. -/
def findOnPath? {α : Type} (e : Expr) (pat : Expr → MetaM (Option α)) :
    MetaM (Option (Expr × α)) := do
  for e' in ← evalPath e do
    if let some a ← pat e' then return some (e', a)
  return none

/-- The context `K` of the subexpression `e'` of `e` in evaluation position (`InCtx e' e K`), as a
list literal, with the instance. -/
def inCtx? (e' e : Expr) : MetaM (Option (Expr × Expr)) := do
  let K ← mkFreshExprMVar (← mkAppM ``List #[mkConst ``ECtxItem])
  let some inst ← synthInstance? (mkAppN (mkConst ``InCtx) #[e', e, K]) | return none
  let some ks ← listLit? K | return none
  return some (← mkListLit (mkConst ``ECtxItem) ks, ← instantiateMVars inst)

/-! ## The redex of a step and its hypotheses -/

/-- The redex of a step of the heap or of a fork in the main goal, with the data of its pattern,
its context `K` as a list literal, the instance `InCtx redex e K`, and the hypotheses that pay
for the step. -/
structure HeapRedex (α : Type) where
  /-- The goal. -/
  goal : LwpGoal
  /-- The redex. -/
  redex : Expr
  /-- What the pattern read off the redex. -/
  data : α
  /-- The context of the redex. -/
  K : Expr
  /-- The instance `InCtx redex e K`. -/
  inst : Expr
  /-- The token, the bill and the fuel. -/
  hyps : StepHyps

/-- The redex at which `pat` gives its data, for the tactic `tac`: at once if it is in evaluation
position, else after the expression is computed and, if `pures`, the pure steps before it are
taken. -/
def findHeapRedex {α : Type} (tac : String) (what : MessageData)
    (pat : Expr → MetaM (Option α)) (pures : Bool := true) : TacticM (HeapRedex α) := do
  let find : TacticM (LwpGoal × Option (Expr × α)) := withMainContext do
    let some g ← lwpGoal? (← getMainTarget)
      | throwError "{tac}: the goal is not a glwp of HeapLang in the proof mode"
    if ← isValExp g.e then throwError "{tac}: the expression is a value"
    return (g, ← findOnPath? g.e pat)
  let (g, found) ← match ← find with
    | (_, none) =>
      try evalTactic (← `(tactic| lwp_expr_simp)) catch _ => pure ()
      if pures then try evalTactic (← `(tactic| lwp_pures)) catch _ => pure ()
      find
    | r => pure r
  let some (e', a) := found | throwError "{tac}: no {what} in{indentExpr g.e}"
  withMainContext do
    let some (K, inst) ← inCtx? e' g.e
      | throwError "{tac}: the redex{indentExpr e'}\nis not in evaluation position in\
          {indentExpr g.e}"
    let hyps ← findStepHyps tac g.ig g.i g.e
    return { goal := g, redex := e', data := a, K, inst, hyps }

/-- A points-to of a location in the context: its name, whether it is intuitionistic, its
fraction and its content (`some v`, or `none` for a freed location). -/
structure PointsToHyp where
  /-- The name of the hypothesis. -/
  name : Name
  /-- Whether it is in the intuitionistic context. -/
  intu : Bool
  /-- The fraction. -/
  dq : Expr
  /-- The content. -/
  content : Expr

/-- The points-to hypotheses of the location `l`, the most recent first. -/
def pointsToHyps {u : Lean.Level} {prop bi e : Expr} (hyps : @Hyps u prop bi e) (l : Expr) :
    MetaM (Array PointsToHyp) := do
  let found ← IO.mkRef (#[] : Array PointsToHyp)
  let _ ← hyps.findM? fun name _ b ty => do
    let some #[l', dq, ov] := lastArgs? (← whnfR ty.consumeMData) ``pointsTo 3 | return false
    if ← eqReducible l' l then
      found.modify (·.push { name, intu := isTrue b, dq, content := ov })
    return false
  found.get

/-- The value `v` of a content `some v`. -/
def someVal? (ov : Expr) : Option Expr :=
  if ov.isAppOfArity ``Option.some 2 then some (ov.getArg! 1) else none

/-- A points-to `l ↦{dq} v` of the location `l` at any fraction in either context, for a read:
its name, whether it is intuitionistic, the fraction and the value. -/
def readPointsTo (tac : String) {u : Lean.Level} {prop bi e : Expr} (hyps : @Hyps u prop bi e)
    (l : Expr) : MetaM (Name × Bool × Expr × Expr) := do
  for h in ← pointsToHyps hyps l do
    if let some v := someVal? h.content then return (h.name, h.intu, h.dq, v)
  throwError "{tac}: no points-to {l} ↦\{_} _ in the context"

/-- The whole points-to `l ↦ v` of the location `l` in the spatial context, for a write: its name
and the value; a points-to of `l` at another fraction is refused by its name. -/
def writePointsTo (tac : String) {u : Lean.Level} {prop bi e : Expr} (hyps : @Hyps u prop bi e)
    (l : Expr) : TacticM (Name × Expr) := do
  let one ← Term.elabTerm (← `((DFrac.own 1 : DFrac))) none
  let hs ← pointsToHyps hyps l
  for h in hs do
    if let some v := someVal? h.content then
      if !h.intu && (← eqReducible h.dq one) then return (h.name, v)
  if let some h := hs.find? (someVal? ·.content |>.isSome) then
    throwError "{tac}: the points-to {h.name} of {l} is at the fraction {h.dq}: a write needs \
      the whole points-to {l} ↦ _ in the spatial context"
  throwError "{tac}: no points-to {l} ↦ _ in the spatial context"

/-- A proof of the side condition `ty`, by `assumption`, `rfl`, `decide` or `simp` and `omega`,
or a goal tagged `tag` left for the user. -/
def sideCondition (ty : Expr) (tag : Name) : TacticM (Expr × Option MVarId) := do
  let m ← mkFreshExprSyntheticOpaqueMVar ty tag
  let solved ← try
      let gs ← Term.withoutErrToSorry <| Tactic.run m.mvarId! <| evalTactic (←
        `(tactic| first | assumption | rfl | decide | (simp <;> omega)))
      pure gs.isEmpty
    catch _ => pure false
  return (m, if solved then none else some m.mvarId!)

/-- The goals without `pending`. -/
def dropGoals (pending : List MVarId) : TacticM Unit := do
  setGoals ((← getGoals).filter (!pending.contains ·))

/-- The goals `pending` moved after the others, those not yet solved. -/
def appendGoals (pending : List MVarId) : TacticM Unit := do
  dropGoals pending
  let new ← pending.filterM fun m => return !(← m.isAssigned)
  setGoals ((← getGoals) ++ new)

/-! ## The atomic steps -/

/-- The step `tac_lwp_atomic` at the redex `r` by the law `law`, with the resource `res` of the
law (intuitionistic if `intu`); the bill, the fuel, the token and what the law gives back come
back under their names (the copy of an intuitionistic resource is dropped), and the new
expression is computed; the side conditions `pending` of the law come last. -/
def runAtomic {α : Type} (tac : String) (r : HeapRedex α) (law : Term) (res : Name)
    (intu : Bool) (pending : List MVarId := []) : TacticM Unit := do
  let (H, HD, HF, Hl) :=
    (mkIdent r.hyps.token, mkIdent r.hyps.bill, mkIdent r.hyps.fuel, mkIdent res)
  let (K, inst, e') :=
    (← Term.exprToSyntax r.K, ← Term.exprToSyntax r.inst, ← Term.exprToSyntax r.redex)
  let step ← `(tactic|
    iapply tac_lwp_atomic (K := $K) (h := $inst) $e' rfl (fun _ => $law) $$
      $H:ident $HD:ident $HF:ident $Hl:ident)
  let back ← if intu then `(tactic| iintro $HD:ident $HF:ident $H:ident -)
    else `(tactic| iintro $HD:ident $HF:ident $H:ident $Hl:ident)
  try Term.withoutErrToSorry do
    evalTactic step
    dropGoals pending
    evalTactic back
  catch ex => throwError "{tac}: the step fails:{indentD ex.toMessageData}"
  simpIfNeeded
  appendGoals pending

/-- The redex `!#l`. -/
def loadRedex (e : Expr) : MetaM (Option Expr) := do
  unless e.isAppOfArity ``Exp.load 1 do return none
  expLoc? (e.getArg! 0)

/-- The redex of a write `w(#l, v)` of the constructor `c`: the location and the value. -/
def writeRedex (c : Name) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOfArity c 2 do return none
  let some l ← expLoc? (e.getArg! 0) | return none
  let some v ← expVal? (e.getArg! 1) | return none
  return some (l, v)

/-- `lwp_load`: the load at the first `!#l`, with a points-to of `l` at any fraction in either
context, which comes back under its name. -/
elab "lwp_load" : tactic => do
  let tac := "lwp_load"
  let r ← findHeapRedex tac "load of a location" loadRedex
  withMainContext do
    let (Hl, intu, dq, v) ← readPointsTo tac r.goal.ig.hyps r.data
    let law ← `(glwp_load $(← Term.exprToSyntax r.data) $(← Term.exprToSyntax dq)
      $(← Term.exprToSyntax v))
    runAtomic tac r law Hl intu

/-- `lwp_store`: the store at the first `#l ← v`, with the whole points-to of `l`, which comes back
under its name holding `v`. -/
elab "lwp_store" : tactic => do
  let tac := "lwp_store"
  let r ← findHeapRedex tac "store to a location" (writeRedex ``Exp.store)
  withMainContext do
    let (l, v) := r.data
    let (Hl, v') ← writePointsTo tac r.goal.ig.hyps l
    let law ← `(glwp_store $(← Term.exprToSyntax l) $(← Term.exprToSyntax v')
      $(← Term.exprToSyntax v))
    runAtomic tac r law Hl false

/-- `lwp_xchg`: the exchange at the first `xchg(#l, v)`, with the whole points-to of `l`, which
comes back under its name holding `v`. -/
elab "lwp_xchg" : tactic => do
  let tac := "lwp_xchg"
  let r ← findHeapRedex tac "exchange at a location" (writeRedex ``Exp.xchg)
  withMainContext do
    let (l, v) := r.data
    let (Hl, v') ← writePointsTo tac r.goal.ig.hyps l
    let law ← `(glwp_xchg $(← Term.exprToSyntax l) $(← Term.exprToSyntax v')
      $(← Term.exprToSyntax v))
    runAtomic tac r law Hl false

/-- `lwp_faa`: the fetch-and-add at the first `faa(#l, #n)`, with the whole points-to of `l`,
which holds an integer and comes back under its name with the sum. -/
elab "lwp_faa" : tactic => do
  let tac := "lwp_faa"
  let r ← findHeapRedex tac "fetch-and-add of an integer at a location" fun e => do
    let some (l, v) ← writeRedex ``Exp.faa e | return none
    let some n ← valInt? v | return none
    return some (l, n)
  withMainContext do
    let (l, n₂) := r.data
    let (Hl, v') ← writePointsTo tac r.goal.ig.hyps l
    let some n₁ ← valInt? v'
      | throwError "{tac}: the points-to {Hl} of {l} does not hold an integer:{indentExpr v'}"
    let law ← `(glwp_faa $(← Term.exprToSyntax l) $(← Term.exprToSyntax n₁)
      $(← Term.exprToSyntax n₂))
    runAtomic tac r law Hl false

/-- `lwp_free`: the free at the first `free(#l)`, with the whole points-to of `l`, which comes
back under its name as that of a freed location. -/
elab "lwp_free" : tactic => do
  let tac := "lwp_free"
  let r ← findHeapRedex tac "free of a location" fun e => do
    unless e.isAppOfArity ``Exp.free 1 do return none
    expLoc? (e.getArg! 0)
  withMainContext do
    let (Hl, v) ← writePointsTo tac r.goal.ig.hyps r.data
    let law ← `(glwp_free $(← Term.exprToSyntax r.data) $(← Term.exprToSyntax v))
    runAtomic tac r law Hl false

/-- The redex `cmpXchg(#l, v₁, v₂)`: the location and the two values. -/
def cmpXchgRedex (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  unless e.isAppOfArity ``Exp.cmpXchg 3 do return none
  let some l ← expLoc? (e.getArg! 0) | return none
  let some v₁ ← expVal? (e.getArg! 1) | return none
  let some v₂ ← expVal? (e.getArg! 2) | return none
  return some (l, v₁, v₂)

/-- `lwp_cmpxchg_suc`: the successful compare-and-exchange at the first `cmpXchg(#l, v₁, v₂)`,
with the whole points-to `l ↦ v`, which comes back under its name holding `v₂`; `v = v₁`
(`heq`) and the safety of the comparison (`hsafe`) are tried, else left as goals. -/
elab "lwp_cmpxchg_suc" : tactic => do
  let tac := "lwp_cmpxchg_suc"
  let r ← findHeapRedex tac "compare-and-exchange at a location" cmpXchgRedex
  withMainContext do
    let (l, v₁, v₂) := r.data
    let (Hl, v) ← writePointsTo tac r.goal.ig.hyps l
    let (heq, g₁) ← sideCondition (← mkEq v v₁) `heq
    let (hsafe, g₂) ← sideCondition (← mkEq (← mkAppM ``Val.compareSafe #[v, v₁])
      (mkConst ``true)) `hsafe
    let law ← `(glwp_cmpXchg_suc $(← Term.exprToSyntax l) $(← Term.exprToSyntax v)
      $(← Term.exprToSyntax v₁) $(← Term.exprToSyntax v₂) $(← Term.exprToSyntax heq)
      $(← Term.exprToSyntax hsafe))
    runAtomic tac r law Hl false (g₁.toList ++ g₂.toList)

/-- `lwp_cmpxchg_fail`: the failing compare-and-exchange at the first `cmpXchg(#l, v₁, v₂)`, with a
points-to `l ↦{dq} v` at any fraction in either context, which comes back under its name;
`v ≠ v₁` (`hne`) and the safety of the comparison (`hsafe`) are tried, else left as goals. -/
elab "lwp_cmpxchg_fail" : tactic => do
  let tac := "lwp_cmpxchg_fail"
  let r ← findHeapRedex tac "compare-and-exchange at a location" cmpXchgRedex
  withMainContext do
    let (l, v₁, v₂) := r.data
    let (Hl, intu, dq, v) ← readPointsTo tac r.goal.ig.hyps l
    let (hne, g₁) ← sideCondition (mkNot (← mkEq v v₁)) `hne
    let (hsafe, g₂) ← sideCondition (← mkEq (← mkAppM ``Val.compareSafe #[v, v₁])
      (mkConst ``true)) `hsafe
    let law ← `(glwp_cmpXchg_fail $(← Term.exprToSyntax l) $(← Term.exprToSyntax dq)
      $(← Term.exprToSyntax v) $(← Term.exprToSyntax v₁) $(← Term.exprToSyntax v₂)
      $(← Term.exprToSyntax hne) $(← Term.exprToSyntax hsafe))
    runAtomic tac r law Hl intu (g₁.toList ++ g₂.toList)

/-! ## Allocation and fork -/

/-- `lwp_alloc l with H`: the allocation at the first `ref(v)`, the fresh location `l` with
`H : l ↦ v`. Only one cell is allocated: `allocn(#n, v)` for another `n` has no law. -/
syntax (name := lwpAlloc) "lwp_alloc" ppSpace colGt ident (" with" ppSpace colGt binderIdent)? :
  tactic

elab_rules : tactic
  | `(tactic| lwp_alloc $l $[with $hyp]?) => do
    let tac := "lwp_alloc"
    let r ← findHeapRedex tac "allocation" fun e => do
      unless e.isAppOfArity ``Exp.allocN 2 do return none
      let some n ← expVal? (e.getArg! 0) | return none
      let some v ← expVal? (e.getArg! 1) | return none
      return some (n, v)
    withMainContext do
      let (n, v) := r.data
      let some k ← valInt? n
        | throwError "{tac}: the count{indentExpr n}\nof the allocation is not an integer"
      unless (← instantiateMVars k).int? == some 1 do
        throwError "{tac}: the allocation of {k} cells has no law; only ref(v) allocates, one \
          cell"
      let (H, HD, HF) :=
        (mkIdent r.hyps.token, mkIdent r.hyps.bill, mkIdent r.hyps.fuel)
      let Hl ← match hyp with
        | some h => pure h
        | none => `(binderIdent| _)
      let step ← `(tactic|
        iapply tac_lwp_alloc (K := $(← Term.exprToSyntax r.K)) (h := $(← Term.exprToSyntax r.inst))
          $(← Term.exprToSyntax v) $$ $H:ident $HD:ident $HF:ident)
      let back ← `(tactic| iintro %$l:ident $HD:ident $HF:ident $H:ident $Hl:binderIdent)
      try Term.withoutErrToSorry do
        evalTactic step
        evalTactic back
      catch ex => throwError "{tac}: the step fails:{indentD ex.toMessageData}"
      simpIfNeeded

/-- The children `thKids i D` of the thread `i` at the bill `D`: the name of the hypothesis. -/
def findKids (tac : String) {u : Lean.Level} {prop bi e₀ : Expr} (hyps : @Hyps u prop bi e₀)
    (i D : Expr) : MetaM Name := do
  let thread ← mkAppM ``Parent.thread #[i]
  let some (n, _) ← findSpatialHyp hyps fun ty => do
      let some #[p, D'] := lastArgs? (← whnfR ty) ``Par.kids 2 | return false
      eqReducible p thread <&&> eqReducible D' D
    | throwError "{tac}: no hypothesis thKids {i} {D} (the children of the thread)"
  return n

/-- The fuel `Obl.fuels K 1` of the children `K` that move to the forked thread, other than the
fuel `fuel` of the step. -/
def findChildFuel (tac : String) {u : Lean.Level} {prop bi e₀ : Expr}
    (hyps : @Hyps u prop bi e₀) (K : Expr) (fuel : Name) : MetaM Name := do
  let one ← mkAppOptM ``OfNat.ofNat #[mkConst ``Measure, mkRawNatLit 1, none]
  let some (n, _) ← hyps.findM? (fun name _ b ty => do
      if isTrue b || name == fuel then return false
      let some #[K', m] := lastArgs? ty.consumeMData ``Obl.fuels 2 | return false
      eqReducible K' K <&&> withNewMCtxDepth (isDefEq m one))
      <&> (·.map fun (n, _, _, ty) => (n, ty))
    | throwError "{tac}: no hypothesis Obl.fuels {K} 1 (the fuel of the children of the forked \
        thread)"
  return n

/-- `lwp_fork K $$ [H₁ … Hₙ]`, `lwp_fork K`: the fork at the first `fork(e)`, with the children
`thKids i D` of the thread and the fuel `Obl.fuels K 1` of the children `K ⊆ D` that move to the
forked thread `j`. The first goal is the forked thread, `∀ j, threadExpr j [] e -∗ thActive j -∗
thKids j K -∗ thCarriers j K -∗ glwp β d J g g j ⊤ e _`, given the hypotheses `H₁ … Hₙ` (the
specialization pattern); the second the rest of the program, with the bill and the children
`D \ K` under their names. `K ⊆ D` is tried, else left as the goal `hK`. -/
syntax (name := lwpFork) "lwp_fork" ppSpace colGt term:max (" $$ " colGt specPat)? : tactic

elab_rules : tactic
  | `(tactic| lwp_fork $K $[$$ $spat]?) => do
    let tac := "lwp_fork"
    let r ← findHeapRedex tac "fork" fun e => do
      return if e.isAppOfArity ``Exp.fork 1 then some (e.getArg! 0) else none
    withMainContext do
      let K ← Term.withoutErrToSorry <| Term.elabTermEnsuringType K (mkConst ``OblIds)
      let K ← instantiateMVars K
      let (_, D) ← findBill tac r.goal.ig.hyps r.goal.i
      let kids ← findKids tac r.goal.ig.hyps r.goal.i D
      let fuelK ← findChildFuel tac r.goal.ig.hyps K r.hyps.fuel
      let (hK, g) ← sideCondition (← mkAppM ``HasSubset.Subset #[K, D]) `hK
      let (H, HD, HF, HK, HFK) := (mkIdent r.hyps.token, mkIdent r.hyps.bill,
        mkIdent r.hyps.fuel, mkIdent kids, mkIdent fuelK)
      let spat ← match spat with
        | some p => pure p
        | none => `(specPat| [])
      let step ← `(tactic|
        iapply tac_lwp_fork (K := $(← Term.exprToSyntax r.K)) (h := $(← Term.exprToSyntax r.inst))
          $(← Term.exprToSyntax r.data) $(← Term.exprToSyntax K) $(← Term.exprToSyntax hK) $$
          $H:ident $HD:ident $HF:ident $HK:ident $HFK:ident $spat)
      let back ← `(tactic| focusLastIrisGoal (iintro $HD:ident $HF:ident $HK:ident $H:ident))
      try Term.withoutErrToSorry do
        evalTactic step
        dropGoals g.toList
        evalTactic back
      catch ex => throwError "{tac}: the step fails:{indentD ex.toMessageData}"
      evalTactic (← `(tactic| focusLastIrisGoal (try lwp_expr_simp)))
      appendGoals g.toList


/-! ## Values -/

/-- The postcondition `P` at the value eliminates the model update `mupd β d E E`: it is a `glwp`
at the mask `E`, or a model update from `E`, at the same `β` and `d`. -/
def elimsMupd (β d E P : Expr) : MetaM Bool := do
  let P ← whnfR (← instantiateMVars P).headBeta
  if P.isAppOfArity ``glwp 28 then
    return (← eqReducible (P.getArg! 19) β) && (← eqReducible (P.getArg! 20) d) &&
      (← eqReducible (P.getArg! 25) E)
  if let some #[β', d', E₁, _, _] := lastArgs? P ``mupd 5 then
    return (← eqReducible β' β) && (← eqReducible d' d) && (← eqReducible E₁ E)
  return false

/-- The main goal with its β-redexes reduced. -/
def betaMainGoal : TacticM Unit := do
  let m ← getMainGoal
  let t ← instantiateMVars (← m.getType)
  let t' ← Core.betaReduce t
  if t' != t then replaceMainGoal [← m.replaceTargetDefEq t']

/-- At a value `v` of the goal `glwp β d J r g i E (ofVal v) Φ`, the goal `Φ v` if it eliminates
the model update `mupd β d E E` (`elimsMupd`), else `mupd β d E E (Φ v)`; `false` if the
expression is not a value. -/
def valueHead : TacticM Bool := do
  let some (v, nofupd) ← withMainContext do
      let some g ← lwpGoal? (← getMainTarget) | return none
      let some v ← expVal? g.e | return none
      let W ← whnfR g.ig.goal.consumeMData
      let (β, d, E, Φ) := (W.getArg! 19, W.getArg! 20, W.getArg! 25, W.getArg! 27)
      return some (v, ← elimsMupd β d E (mkApp Φ v))
    | return false
  let law ← if nofupd then `(glwp_value (v := $(← Term.exprToSyntax v)))
    else `(glwp_value_mupd (v := $(← Term.exprToSyntax v)))
  evalTactic (← `(tactic| iapply $law:term))
  betaMainGoal
  return true

/-- `lwp_value`: at a value `v`, after the expression is computed, the postcondition: `Φ v` if it
eliminates the model update `mupd β d E E` (a `glwp` at `E`, or a model update from `E`), else
`mupd β d E E (Φ v)`. It fails if the expression is not a value. -/
elab "lwp_value" : tactic => do
  let tac := "lwp_value"
  let some g ← withMainContext do lwpGoal? (← getMainTarget)
    | throwError "{tac}: the goal is not a glwp of HeapLang in the proof mode"
  unless ← isValExp g.e do
    try evalTactic (← `(tactic| lwp_expr_simp)) catch _ => pure ()
  unless ← valueHead do
    let some g ← withMainContext do lwpGoal? (← getMainTarget)
      | throwError "{tac}: the goal is not a glwp of HeapLang in the proof mode"
    throwError "{tac}: the expression is not a value:{indentExpr g.e}"

/-- `lwp_finish`: the expression computed and, at a value, the postcondition as `lwp_value`
leaves it; elsewhere the goal stays a `glwp`. -/
elab "lwp_finish" : tactic => do
  let tac := "lwp_finish"
  let some _ ← withMainContext do lwpGoal? (← getMainTarget)
    | throwError "{tac}: the goal is not a glwp of HeapLang in the proof mode"
  try evalTactic (← `(tactic| lwp_expr_simp)) catch _ => pure ()
  discard valueHead

/-! ## The β-step of a named function -/

/-- The call `f a` of a value `f` that unfolds to `rec fb xb := body`: `f`, `a`, `fb`, `xb` and
`body`. -/
def recRedex (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr × Expr)) := do
  unless e.isAppOfArity ``Exp.app 2 do return none
  let some f ← expVal? (e.getArg! 0) | return none
  let some a ← expVal? (e.getArg! 1) | return none
  let f' ← whnfD f
  unless f'.isAppOfArity ``Val.rec_ 3 do return none
  return some (f, a, f'.getArg! 0, f'.getArg! 1, f'.getArg! 2)

/-- `lwp_rec`: the β-step of the first call `f a` in evaluation position of a function `f` that
unfolds to `rec fb xb := body`, `f` kept as written in the body: the goal continues at
`(body.subst fb f).subst xb a`, computed. It takes the hypotheses of `lwp_pure`. -/
elab "lwp_rec" : tactic => do
  let tac := "lwp_rec"
  let r ← findHeapRedex tac "call of a function" recRedex (pures := false)
  withMainContext do
    let (f, a, fb, xb, body) := r.data
    let e₂ := mkApp3 (mkConst ``Exp.subst) xb a (mkApp3 (mkConst ``Exp.subst) fb f body)
    let (H, HD, HF) := (mkIdent r.hyps.token, mkIdent r.hyps.bill, mkIdent r.hyps.fuel)
    let (fb, xb, body, a) := (← Term.exprToSyntax fb, ← Term.exprToSyntax xb,
      ← Term.exprToSyntax body, ← Term.exprToSyntax a)
    let (e₁, e₂) := (← Term.exprToSyntax r.redex, ← Term.exprToSyntax e₂)
    let step ← `(tactic|
      iapply tac_lwp_step_at (K := $(← Term.exprToSyntax r.K)) (h := $(← Term.exprToSyntax r.inst))
        (e₂ := $e₂) $e₁ (instPureExecBeta (f := $fb) (x := $xb) (e := $body) (v := $a) :
          Iris.ProgramLogic.Language.PureExec True 1 $e₁ $e₂) trivial $$
        $H:ident $HD:ident $HF:ident)
    let back ← `(tactic| iintro $HD:ident $HF:ident $H:ident)
    try Term.withoutErrToSorry do
      evalTactic step
      evalTactic back
      evalTactic (← `(tactic| imodintro))
    catch ex => throwError "{tac}: the step fails:{indentD ex.toMessageData}"
    simpIfNeeded

/-! ## The named pure steps -/

/-- The step of a conditional. -/
macro "lwp_if" : tactic => `(tactic| lwp_pure (if _ then _ else _))
/-- The step of a conditional on `#true`. -/
macro "lwp_if_true" : tactic => `(tactic| lwp_pure (if #true then _ else _))
/-- The step of a conditional on `#false`. -/
macro "lwp_if_false" : tactic => `(tactic| lwp_pure (if #false then _ else _))
/-- The step of a unary operation. -/
macro "lwp_unop" : tactic => `(tactic| lwp_pure (&(Exp.unop _ _)))
/-- The step of a binary operation. -/
macro "lwp_binop" : tactic => `(tactic| lwp_pure (&(Exp.binop _ _ _)))
/-- The step of an operation. -/
macro "lwp_op" : tactic => `(tactic| first | lwp_unop | lwp_binop)
/-- The β-step of the first call of a function (`lwp_rec`). -/
macro "lwp_lam" : tactic => `(tactic| lwp_rec)
/-- The two steps of a `let` whose bound expression is a value: the closure, then the call. -/
macro "lwp_let" : tactic => `(tactic| (lwp_pure (rec _ &(.named _) := _); lwp_pure (_ _)))
/-- The two steps of a sequence `e₁; e₂` whose first part is a value. -/
macro "lwp_seq" : tactic => `(tactic| (lwp_pure (rec _ _ := _); lwp_pure (_ _)))
/-- The step of a projection. -/
macro "lwp_proj" : tactic => `(tactic| first | lwp_pure (fst(_)) | lwp_pure (snd(_)))
/-- The step of a case analysis. -/
macro "lwp_case" : tactic => `(tactic| lwp_pure (&(Exp.case _ _ _)))
/-- The step of an injection. -/
macro "lwp_inj" : tactic => `(tactic| first | lwp_pure (injl(_)) | lwp_pure (injr(_)))
/-- The step of a pair. -/
macro "lwp_pair" : tactic => `(tactic| lwp_pure ((_, _)))
/-- The step of a closure. -/
macro "lwp_closure" : tactic => `(tactic| lwp_pure (rec &_ &_ := _))
/-- The three steps of a match on an injection: the case analysis, the closure of the branch and
its call. -/
macro "lwp_match" : tactic => `(tactic| (lwp_case; lwp_closure; lwp_pure (_ _)))

/-! ## Applying a specification -/

/-- `t` applied at the main goal `glwp β d J r g i E e Φ`, or, for a rule stated for `plwp`, at
`plwp β d J g i E e Φ` and at `plwp β d J ⊥ i E e Φ`; the error of the last attempt. -/
def applyAtHyps (pmt : TSyntax `pmTerm) : TacticM (Option Exception) := do
  let some g ← withMainContext do lwpGoal? (← getMainTarget) | return none
  let W ← withMainContext do whnfR g.ig.goal.consumeMData
  let gHyp := W.getArg! 23
  let mut attempts : Array Syntax.Tactic := #[← `(tactic| iapply $pmt)]
  unless g.r.isAppOf ``noHyp do
    attempts := attempts.push (← `(tactic| (iapply glwp_of_plwp; iapply $pmt)))
  unless gHyp.isAppOf ``noHyp && g.r.isAppOf ``noHyp do
    attempts := attempts.push (← `(tactic| (iapply glwp_of_plwp_bot; iapply $pmt)))
  let mut err : Option Exception := none
  for t in attempts do
    let saved ← saveState
    try
      Term.withoutErrToSorry <| evalTactic t
      return none
    catch ex =>
      err := some ex
      saved.restore
  return err

/-- `t` applied at the first subexpression of the expression of the goal in evaluation position,
from the outside, at which its conclusion unifies with the goal, bound first (`lwp_bind`); the
error of the last attempt if it applies nowhere. -/
def applyOnPath (tac : String) (pmt : TSyntax `pmTerm) : TacticM (Option MessageData) := do
  let some g ← withMainContext do lwpGoal? (← getMainTarget)
    | throwError "{tac}: the goal is not a glwp of HeapLang in the proof mode"
  let mut err : MessageData := m!""
  let path ← withMainContext <| evalPath g.e
  for e' in path do
    let saved ← saveState
    try
      unless e' == g.e do
        evalTactic (← `(tactic| lwp_bind $(← Term.exprToSyntax e')))
      match ← applyAtHyps pmt with
      | none => return none
      | some ex =>
        err := ex.toMessageData
        saved.restore
    catch ex =>
      err := ex.toMessageData
      saved.restore
  return some m!"{tac}: cannot apply the rule at a subexpression of{indentExpr g.e}\n\
    {indentD err}"

/-- One pure step whose condition is proved, by `lwp_pure`; `false` if there is none. -/
def pureStepClosed : TacticM Bool := do
  let saved ← saveState
  let n := (← getGoals).length
  try
    evalTactic (← `(tactic| lwp_pure))
    if (← getGoals).length == n then return true
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

/-- `t` applied as `lwp_apply` does, after the pure steps that the goal takes until it applies, if
`smart`. -/
partial def applyLoop (tac : String) (pmt : TSyntax `pmTerm) (smart : Bool) : TacticM Unit := do
  let some err ← applyOnPath tac pmt | return
  unless smart && (← pureStepClosed) do throwError err
  applyLoop tac pmt smart

/-- `lwp_apply` (or `lwp_smart_apply`, if `smart`): `applyLoop`, the expressions of the goals of
the proof mode computed, `pats` introduced in the last one, its expression computed again. -/
def lwpApplyTactic (tac : String) (smart : Bool) (pmt : TSyntax `pmTerm)
    (pats : Option (TSyntaxArray `introPat)) : TacticM Unit := do
  applyLoop tac pmt smart
  let simpIris : TacticM Unit := do
    let gs ← getGoals
    let mut out := #[]
    for m in gs do
      if (← m.isAssigned) then continue
      if isIrisGoal (← instantiateMVars (← m.getType)) then
        setGoals [m]
        try evalTactic (← `(tactic| lwp_expr_simp)) catch _ => pure ()
        out := out ++ (← getGoals)
      else out := out.push m
    setGoals out.toList
  simpIris
  if let some pats := pats then
    evalTactic (← `(tactic| focusLastIrisGoal (iintro $pats*)))
    evalTactic (← `(tactic| focusLastIrisGoal (try lwp_expr_simp)))

/-- `lwp_apply t $$ spats with pats`: apply the specification `t`, given the hypotheses of `spats`,
at the subexpression of the goal's expression in evaluation position, from the outside, at which
its conclusion unifies with the goal: the subexpression is bound first, so that the token of a
specification stated at a context `C` is at the context of the bind. A rule stated for `plwp`
applies too (`glwp_of_plwp`, `glwp_of_plwp_bot`). The premises left are goals; the expressions
are computed, so that a token whose expression returned to a value is in step with the goal
again; `pats` are introduced in the last goal of the proof mode. -/
syntax (name := lwpApply) "lwp_apply" ppSpace colGt pmTerm
  (" with" (colGt ppSpace introPat)+)? : tactic

elab_rules : tactic
  | `(tactic| lwp_apply $pmt:pmTerm $[with $pats*]?) => lwpApplyTactic "lwp_apply" false pmt pats

/-- `lwp_smart_apply t $$ spats with pats`: `lwp_apply t $$ spats with pats` after the pure steps
that the goal takes, one unit of fuel each, until `t` applies. -/
syntax (name := lwpSmartApply) "lwp_smart_apply" ppSpace colGt pmTerm
  (" with" (colGt ppSpace introPat)+)? : tactic

elab_rules : tactic
  | `(tactic| lwp_smart_apply $pmt:pmTerm $[with $pats*]?) =>
    lwpApplyTactic "lwp_smart_apply" true pmt pats

end

end Lantana.HeapLang

end

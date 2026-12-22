/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.TacticLemmasHeap
public import Lantana.HeapLang.Tactics

/-! # HeapLang: the tactics of the heap, fork, calls and values

The tactics of HeapLang beyond the pure steps of `Lantana/HeapLang/Tactics.lean`, at a goal
`Δ ⊢ glwp β d J r g i E e Φ` of the proof mode (or `plwp`). A step of the heap or a fork takes
the subexpression of its redex in evaluation position, after the pure steps before it if it is
not there yet; it finds the token `threadExpr i C e`, the bill `thCarriers i D`, one unit of its
fuel and the resources of its law in the context, observes no witness unless one is given, and
continues at the hypotheses `g g` with the bill, the rest of the fuel, the token at the new
expression and what the law gives back, under their names. The new expression is computed
(`lwp_expr_simp`); at a value the postcondition is left to `lwp_value`.

* `lwp_load`, `lwp_cmpxchg_fail`: a read, with a points-to of the location at any fraction in
  either context (`l ↦□ v` included); `lwp_store`, `lwp_xchg`, `lwp_faa`, `lwp_free`,
  `lwp_cmpxchg_suc`: a write, with the whole points-to in the spatial context. The side
  conditions of a compare-and-exchange are tried, else left as goals. Each observes the witness
  `k` of the layer `W : Wit.layer k ℓ` when written `… $$ W with pat`, and `pat` introduces its
  credit `Wit.cred k 1 ∨ Obl.discharged k`.
* `lwp_alloc l with H`, `lwp_alloc l`: the allocation `ref(v)`, the fresh location `l` with
  `H : l ↦ v`.
* `lwp_fork K $$ [H₁ … Hₙ]`: fork, the children `K` of the thread into the forked thread, with
  their fuel `Obl.fuels K 1`; the goals are the forked thread, given `H₁ … Hₙ`, and the rest of
  the program. `K ⊆ D` is tried, else left as a goal.
* `lwp_apply t $$ spats with pats`, `lwp_smart_apply t …`: apply the specification `t` at the
  subexpression, from the outside, at which its conclusion unifies with the goal, bound first
  so that the token is at the context of the bind; a rule stated for `plwp` applies too. The
  rule is elaborated with its instances and its arguments given by a tactic postponed, its
  conclusion unified with the goal first; at the precondition of a triple the token is framed.
  Where `t` does not apply, the closures of the goal that unfold constants of its type are folded
  back and it is tried again. `lwp_smart_apply` takes pure steps until `t` applies.
* `lwp_choose law $$ spats with %n pat`: `chooseNat()` by one of its laws, the precondition of
  the step made from one unit of fuel and framed with the token; `pat` introduces what the law
  gives beside the token and the bill.
* `lwp_value`, `lwp_finish`: at a value, the postcondition, under a model update unless it
  eliminates one; `lwp_finish` computes the expression first and also succeeds elsewhere.
* `lwp_rec`, `lwp_lam`, `lwp_let`, `lwp_seq`, `lwp_if`, `lwp_if_true`, `lwp_if_false`,
  `lwp_unop`, `lwp_binop`, `lwp_op`, `lwp_proj`, `lwp_case`, `lwp_inj`, `lwp_pair`,
  `lwp_closure`, `lwp_match`: the named pure steps, `lwp_pure` at a pattern; `lwp_rec` unfolds
  the function of the call and keeps it folded in the body.

## Main statements
`findOnPath?`, `findHeapRedex`, `witnessOf`, `runAtomic`, `assertRule`, `applyRule`,
`applyFolded`, `applyChoose`, the tactics above -/

@[expose] public section

namespace Lantana.HeapLang

open Iris Iris.BI Iris.ProofMode Lantana

public meta section

open Lean Elab Tactic Meta Qq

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
taken. If there is none where a pure step is left for want of fuel, the message says so
(`fuelRunOut?`). -/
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
      if pures then try evalPures findStepHyps runStep "lwp_pures" catch _ => pure ()
      find
    | r => pure r
  let some (e', a) := found | do
    if let some m ← fuelRunOut? tac then throwError m
    throwError "{tac}: no {what} in{indentExpr g.e}"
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
      let gs ← Term.withoutErrToSorry <| Tactic.run m.mvarId! <| Tactic.withoutRecover <|
        evalTactic (← `(tactic| first | assumption | rfl | decide | (simp <;> omega)))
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

/-- The witness that an atomic step observes, `$$ W with pat`: the layer `W : Wit.layer k ℓ` of
the witness `k`, and the pattern that introduces its credit, `Wit.cred k 1 ∨ Obl.discharged k`. -/
syntax lwpWitness := " $$ " colGt ident " with " colGt introPat

/-- The hypothesis `W` of the clause `w` and the pattern of the credit, after checking that `W`
is the layer `Wit.layer k ℓ` of a witness in the context of the main goal. -/
def witnessOf (tac : String) (w : Option (TSyntax ``lwpWitness)) :
    TacticM (Option (Ident × TSyntax `introPat)) := do
  let some w := w | return none
  let `(lwpWitness| $$ $W:ident with $pat:introPat) := w | throwUnsupportedSyntax
  withMainContext do
    let some ig := parseIrisGoal? (← instantiateMVars (← getMainTarget))
      | throwError "{tac}: the goal is not a glwp of HeapLang in the proof mode"
    let some (_, _, _, ty) ← ig.hyps.findM? fun n _ _ _ => return n == W.getId
      | throwError "{tac}: no hypothesis {W} (the layer of the witness)"
    unless (lastArgs? (← whnfR ty.consumeMData) ``Wit.layer 2).isSome do
      throwError "{tac}: the hypothesis {W} is not the layer Wit.layer _ _ of a witness:\
        {indentExpr ty}"
  return some (W, pat)

/-- The step `tac_lwp_atomic` at the redex `r` by the law `law`, with the resource `res` of the
law (intuitionistic if `intu`); the bill, the fuel, the token and what the law gives back come
back under their names (the copy of an intuitionistic resource is dropped), and the new
expression is computed; the side conditions `pending` of the law come last. With the witness
`wit` (`witnessOf`) the step is `tac_lwp_atomic_wit`, and the pattern introduces the credit; the
new expression is computed in each goal the pattern makes. -/
def runAtomic {α : Type} (tac : String) (r : HeapRedex α) (law : Term) (res : Name)
    (intu : Bool) (pending : List MVarId := []) (wit : Option (Ident × TSyntax `introPat) := none) :
    TacticM Unit := do
  let (H, HD, HF, Hl) :=
    (mkIdent r.hyps.token, mkIdent r.hyps.bill, mkIdent r.hyps.fuel, mkIdent res)
  let (K, inst, e') :=
    (← Term.exprToSyntax r.K, ← Term.exprToSyntax r.inst, ← Term.exprToSyntax r.redex)
  let resPat ← if intu then `(introPat| -) else `(introPat| $Hl:ident)
  let (step, back) ← match wit with
    | none => pure (← `(tactic|
        iapply tac_lwp_atomic (K := $K) (h := $inst) $e' rfl (fun _ => $law) $$
          $H:ident $HD:ident $HF:ident $Hl:ident),
        ← `(tactic| iintro $HD:ident $HF:ident $H:ident $resPat))
    | some (W, pat) => pure (← `(tactic|
        iapply tac_lwp_atomic_wit (K := $K) (h := $inst) $e' rfl (fun _ => $law) $$
          $H:ident $HD:ident $HF:ident $W:ident $Hl:ident),
        ← `(tactic| iintro $HD:ident $HF:ident $H:ident $resPat $pat))
  let others ← try Term.withoutErrToSorry do
      evalTactic step
      dropGoals pending
      let others := (← getGoals).drop 1
      evalTactic back
      pure others
    catch ex => throwError "{tac}: the step fails:{indentD ex.toMessageData}"
  let mut out := #[]
  for m in ← getGoals do
    if others.contains m then
      out := out.push m
    else
      setGoals [m]
      simpIfNeeded
      out := out ++ (← getGoals)
  setGoals out.toList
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
context, which comes back under its name. `lwp_load $$ W with pat` observes the witness of
`W` (`lwpWitness`). -/
syntax (name := lwpLoad) "lwp_load" (ppSpace colGt lwpWitness)? : tactic

elab_rules : tactic
  | `(tactic| lwp_load $[$w]?) => do
    let tac := "lwp_load"
    let wit ← witnessOf tac w
    let r ← findHeapRedex tac "load of a location" loadRedex
    withMainContext do
      let (Hl, intu, dq, v) ← readPointsTo tac r.goal.ig.hyps r.data
      let law ← `(glwp_load $(← Term.exprToSyntax r.data) $(← Term.exprToSyntax dq)
        $(← Term.exprToSyntax v))
      runAtomic tac r law Hl intu (wit := wit)

/-- `lwp_store`: the store at the first `#l ← v`, with the whole points-to of `l`, which comes back
under its name holding `v`. `lwp_store $$ W with pat` observes the witness of `W`
(`lwpWitness`). -/
syntax (name := lwpStore) "lwp_store" (ppSpace colGt lwpWitness)? : tactic

elab_rules : tactic
  | `(tactic| lwp_store $[$w]?) => do
    let tac := "lwp_store"
    let wit ← witnessOf tac w
    let r ← findHeapRedex tac "store to a location" (writeRedex ``Exp.store)
    withMainContext do
      let (l, v) := r.data
      let (Hl, v') ← writePointsTo tac r.goal.ig.hyps l
      let law ← `(glwp_store $(← Term.exprToSyntax l) $(← Term.exprToSyntax v')
        $(← Term.exprToSyntax v))
      runAtomic tac r law Hl false (wit := wit)

/-- `lwp_xchg`: the exchange at the first `xchg(#l, v)`, with the whole points-to of `l`, which
comes back under its name holding `v`. `lwp_xchg $$ W with pat` observes the witness of `W`
(`lwpWitness`). -/
syntax (name := lwpXchg) "lwp_xchg" (ppSpace colGt lwpWitness)? : tactic

elab_rules : tactic
  | `(tactic| lwp_xchg $[$w]?) => do
    let tac := "lwp_xchg"
    let wit ← witnessOf tac w
    let r ← findHeapRedex tac "exchange at a location" (writeRedex ``Exp.xchg)
    withMainContext do
      let (l, v) := r.data
      let (Hl, v') ← writePointsTo tac r.goal.ig.hyps l
      let law ← `(glwp_xchg $(← Term.exprToSyntax l) $(← Term.exprToSyntax v')
        $(← Term.exprToSyntax v))
      runAtomic tac r law Hl false (wit := wit)

/-- `lwp_faa`: the fetch-and-add at the first `faa(#l, #n)`, with the whole points-to of `l`,
which holds an integer and comes back under its name with the sum. `lwp_faa $$ W with pat`
observes the witness of `W` (`lwpWitness`). -/
syntax (name := lwpFaa) "lwp_faa" (ppSpace colGt lwpWitness)? : tactic

elab_rules : tactic
  | `(tactic| lwp_faa $[$w]?) => do
    let tac := "lwp_faa"
    let wit ← witnessOf tac w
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
      runAtomic tac r law Hl false (wit := wit)

/-- `lwp_free`: the free at the first `free(#l)`, with the whole points-to of `l`, which comes
back under its name as that of a freed location. `lwp_free $$ W with pat` observes the witness
of `W` (`lwpWitness`). -/
syntax (name := lwpFree) "lwp_free" (ppSpace colGt lwpWitness)? : tactic

elab_rules : tactic
  | `(tactic| lwp_free $[$w]?) => do
    let tac := "lwp_free"
    let wit ← witnessOf tac w
    let r ← findHeapRedex tac "free of a location" fun e => do
      unless e.isAppOfArity ``Exp.free 1 do return none
      expLoc? (e.getArg! 0)
    withMainContext do
      let (Hl, v) ← writePointsTo tac r.goal.ig.hyps r.data
      let law ← `(glwp_free $(← Term.exprToSyntax r.data) $(← Term.exprToSyntax v))
      runAtomic tac r law Hl false (wit := wit)

/-- The redex `cmpXchg(#l, v₁, v₂)`: the location and the two values. -/
def cmpXchgRedex (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  unless e.isAppOfArity ``Exp.cmpXchg 3 do return none
  let some l ← expLoc? (e.getArg! 0) | return none
  let some v₁ ← expVal? (e.getArg! 1) | return none
  let some v₂ ← expVal? (e.getArg! 2) | return none
  return some (l, v₁, v₂)

/-- `lwp_cmpxchg_suc`: the successful compare-and-exchange at the first `cmpXchg(#l, v₁, v₂)`,
with the whole points-to `l ↦ v`, which comes back under its name holding `v₂`; `v = v₁`
(`heq`) and the safety of the comparison (`hsafe`) are tried, else left as goals.
`lwp_cmpxchg_suc $$ W with pat` observes the witness of `W` (`lwpWitness`). -/
syntax (name := lwpCmpXchgSuc) "lwp_cmpxchg_suc" (ppSpace colGt lwpWitness)? : tactic

elab_rules : tactic
  | `(tactic| lwp_cmpxchg_suc $[$w]?) => do
    let tac := "lwp_cmpxchg_suc"
    let wit ← witnessOf tac w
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
      runAtomic tac r law Hl false (g₁.toList ++ g₂.toList) wit

/-- `lwp_cmpxchg_fail`: the failing compare-and-exchange at the first `cmpXchg(#l, v₁, v₂)`, with a
points-to `l ↦{dq} v` at any fraction in either context, which comes back under its name;
`v ≠ v₁` (`hne`) and the safety of the comparison (`hsafe`) are tried, else left as goals.
`lwp_cmpxchg_fail $$ W with pat` observes the witness of `W` (`lwpWitness`). -/
syntax (name := lwpCmpXchgFail) "lwp_cmpxchg_fail" (ppSpace colGt lwpWitness)? : tactic

elab_rules : tactic
  | `(tactic| lwp_cmpxchg_fail $[$w]?) => do
    let tac := "lwp_cmpxchg_fail"
    let wit ← witnessOf tac w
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
      runAtomic tac r law Hl intu (g₁.toList ++ g₂.toList) wit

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
  let v ← withMainContext (Term.exprToSyntax v)
  let law ← if nofupd then `(glwp_value (v := $v)) else `(glwp_value_mupd (v := $v))
  evalTactic (← `(tactic| iapply $law:term))
  betaMainGoal
  return true

/-- `lwp_value`: at a value `v`, after the expression is computed, the postcondition: `Φ v` if it
eliminates the model update `mupd β d E E` (a `glwp` at `E`, or a model update from `E`), else
`mupd β d E E (Φ v)`. It fails if the expression is not a value, with the message of the step
tactics first if a pure step is left for want of fuel (`fuelRunOut?`). -/
elab "lwp_value" : tactic => do
  let tac := "lwp_value"
  let some g ← withMainContext do lwpGoal? (← getMainTarget)
    | throwError "{tac}: the goal is not a glwp of HeapLang in the proof mode"
  unless ← withMainContext (isValExp g.e) do
    try evalTactic (← `(tactic| lwp_expr_simp)) catch _ => pure ()
  unless ← valueHead do
    let some g ← withMainContext do lwpGoal? (← getMainTarget)
      | throwError "{tac}: the goal is not a glwp of HeapLang in the proof mode"
    let msg := m!"{tac}: the expression is not a value:{indentExpr g.e}"
    match ← fuelRunOut? tac with
    | some m => throwError "{m}\n{msg}"
    | none => throwError msg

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

/-- The side conditions of a rule that `lwp_apply` postpones until the rule is applied: its
premises left open, its instance arguments and its arguments given by a tactic
(`(h : φ := by tac)`). -/
structure SideConditions where
  /-- The premises left open. -/
  premises : Array MVarId := #[]
  /-- The instance arguments. -/
  insts : Array MVarId := #[]
  /-- The arguments given by a tactic. -/
  tactics : Array (MVarId × Syntax × Term.SavedContext × Term.TacticMVarKind) := #[]

/-- After the rule is applied: each instance synthesised and each tactic run; the goals left, the
premises left open first. -/
def SideConditions.close (s : SideConditions) : ProofModeM (Array MVarId) := do
  let mut left ← s.premises.filterM fun m => return !(← m.isAssigned)
  for m in s.insts do
    unless ← m.isAssigned do
      match ← observing? (synthInstance (← instantiateMVars (← m.getType))) with
      | some inst => m.assign inst
      | none => left := left.push m
  for (m, code, ctx, kind) in s.tactics do
    unless ← m.isAssigned do
      let saved ← saveState
      let ok ← try
          Term.withSavedContext ctx (Term.runTactic m code kind (report := false))
          pure !(← instantiateMVars (.mvar m)).hasExprMVar
        catch _ => pure false
      unless ok do
        saved.restore
        left := left.push m
  for m in left do
    addMVarGoal m
  return left

/-- Whether the arguments of the class of an instance type `ty` that are not out-parameters
contain no metavariable. -/
def instInputsKnown (ty : Expr) : MetaM Bool := do
  forallTelescopeReducing (← instantiateMVars ty) fun _ body => do
    let .const c _ := body.getAppFn | return false
    let outs := (getOutParamPositions? (← getEnv) c).getD #[]
    return (body.getAppArgs.zipIdx).all fun (a, i) => outs.contains i || !a.hasExprMVar

/-- Synthesise each instance of `insts` not yet assigned whose inputs are known
(`instInputsKnown`). -/
def synthKnownInsts (insts : Array MVarId) : MetaM Unit := do
  for m in insts do
    unless ← m.isAssigned do
      let ty ← instantiateMVars (← m.getType)
      if ← instInputsKnown ty then
        if let some inst ← observing? (synthInstance ty) then m.assign inst

/-- The conclusion of a rule `A` under its wands and universal quantifiers, each instantiated by a
fresh metavariable. -/
partial def ruleConclusion (A : Expr) : MetaM Expr := do
  let A := (← instantiateMVars A).consumeMData
  if A.isAppOfArity ``BIBase.wand 4 then return ← ruleConclusion (A.getArg! 3)
  if A.isAppOfArity ``BIBase.forall 4 then
    let Φ := A.getArg! 3
    let x ← mkFreshExprMVar (← whnfD (← inferType Φ)).bindingDomain!
    return ← ruleConclusion (Φ.beta #[x])
  return A

/-- The conclusion of the rule `A` unified with the goal up to reducible definitions, if it
unifies: what the goal fixes, its knowledge, thread and expression, is known before the patterns
are processed, so that a hypothesis given for a premise at a knowledge is taken at the goal's.
Nothing else is unfolded, so that a conclusion that is not the goal's fails at once. -/
def unifyConclusion (goal A : Expr) : MetaM Unit := do
  let c ← ruleConclusion A
  let saved ← saveState
  unless ← withReducible (isDefEq c goal) do saved.restore

/-- The thread `i` of the next premise of `A` under its universal quantifiers when the premise is
the precondition of a triple, `threadExpr i C e ∗ P` or `threadExpr i C e`. -/
partial def tokenPremise? (A : Expr) : MetaM (Option Expr) := do
  let A := (← instantiateMVars A).consumeMData
  if A.isAppOfArity ``BIBase.forall 4 then
    let .lam _ _ b _ := A.getArg! 3 | return none
    return ← tokenPremise? b
  unless A.isAppOfArity ``BIBase.wand 4 do return none
  let L := A.getArg! 2
  let T := if L.isAppOfArity ``BIBase.sep 4 then L.getArg! 2 else L
  let some #[i, _, _] := lastArgs? T ``threadExpr 3 | return none
  return some i

/-- The token of the goal's thread `i` at its expression `e`, in `hyps`, if the next premise of
`A` is the precondition of a triple at `i` (`tokenPremise?`). -/
def tokenFor {u : Lean.Level} {prop bi e₀ : Expr} (hyps : @Hyps u prop bi e₀) (A : Expr)
    (ie? : Option (Expr × Expr)) : MetaM (Option Ident) := do
  let some (i, e) := ie? | return none
  let some i' ← tokenPremise? A | return none
  if i'.hasLooseBVars then return none
  unless ← eqReducible i' i do return none
  let some (n, _) ← findSpatialHyp hyps fun ty => do
      let some #[i'', _, e'] := lastArgs? ty ``threadExpr 3 | return false
      eqReducible i'' i <&&> eqReducible e' e
    | return none
  return some (mkIdent n)

/-- The pattern `spat` with the hypothesis `h` framed, if it is the pattern of a spatial goal that
does not name `h`. -/
def framingHyp (h : Ident) (spat : SpecPat) : Option SpecPat :=
  match spat.spat with
  | .goal g n =>
    if g.kind == .intuitionistic || (g.frame ++ g.hyps).any (·.getId == h.getId) then none
    else some ⟨spat.ref, .goal { g with frame := h :: g.frame } n⟩
  | _ => none

/-- The thread and the expression of the judgment `goal`, `glwp … i E e Φ` up to reducible
definitions. -/
def judgmentThreadExp? (goal : Expr) : MetaM (Option (Expr × Expr)) := do
  let W ← whnfR (← instantiateMVars goal).consumeMData
  unless W.isAppOfArity ``glwp 28 do return none
  return some (W.getArg! 24, W.getArg! 26)

/-- The rule `pmt` asserted, as Iris-Lean's `iHave`, its side conditions postponed and its
conclusion unified with the goal (`unifyConclusion`), then specialised with its patterns
(`synthKnownInsts` before each). The token of the goal's thread goes in the goal of the
precondition of a triple when the rule reaches it (`tokenFor`): framed in the pattern given for
it (`framingHyp`), or in a goal of its own if no pattern is left. -/
def assertRule {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e : Q($prop)}
    (hyps : Hyps bi e) (goal : Q($prop)) (pmt : PMTerm) :
    ProofModeM ((e' : Q($prop)) × Hyps bi e' × (p : Q(Bool)) × (A : Q($prop)) ×
      Q(($e' ∗ □?$p $A ⊢ $goal) → $e ⊢ $goal) × SideConditions) := do
  let (init, side) ← if (← observing? (hyps.findWithInfo ⟨pmt.term⟩)).isSome then
      let ⟨_, hyps', p, A, pf⟩ ← iHave hyps goal ⟨pmt.term, []⟩ true
      let init : @SpecializeState u prop bi e goal := { hyps := hyps', p := p, out := A, pf := pf }
      pure (init, {})
    else
      let pending := (← getThe Term.State).pendingMVars
      let val ← instantiateMVars (← elabTerm pmt.term none (mayPostpone := true))
      let mut side : SideConditions := {}
      for m in (← getThe Term.State).pendingMVars do
        unless pending.contains m do
          match ← Term.getSyntheticMVarDecl? m with
          | some { kind := .tactic code ctx kind .., .. } =>
            side := { side with tactics := side.tactics.push (m, code, ctx, kind) }
          | some { kind := .typeClass .., .. } => side := { side with insts := side.insts.push m }
          | _ => pure ()
      let postponed := side.tactics.map (·.1) ++ side.insts
      modifyThe Term.State fun s =>
        { s with pendingMVars := s.pendingMVars.filter (!postponed.contains ·) }
      let (args, binders, _) ← forallMetaTelescope (← instantiateMVars (← inferType val))
      let val := mkAppN val args
      for (m, b) in args.zip binders do
        if b.isInstImplicit then side := { side with insts := side.insts.push m.mvarId! }
      for m in ← getMVarsNoDelayed val do
        unless side.insts.contains m || postponed.contains m do
          if ← isProof (.mvar m) then side := { side with premises := side.premises.push m }
          else addMVarGoal m
      let ty ← instantiateMVars (← inferType val)
      unless ← Meta.isProp ty do throwIPMError "{val} is not a proposition"
      have ty : Q(Prop) := ty
      have val : Q($ty) := val
      let A ← mkFreshExprMVarQ q($prop)
      let some _ ← ProofModeM.trySynthInstanceQ q(AsEmpValid .into $ty .in $prop $bi $A)
        | throwIPMError "{ty} is not an entailment"
      let init : @SpecializeState u prop bi e goal :=
        { hyps := hyps, p := q(true), out := A, pf := q(fun x => (have_asEmpValid $val).trans x) }
      pure (init, side)
  unifyConclusion goal init.out
  let ie? ← judgmentThreadExp? goal
  let mut st := init
  let mut placed := false
  for spat in pmt.spats do
    synthKnownInsts side.insts
    let mut spat := spat
    unless placed do
      if let some tok ← tokenFor st.hyps st.out ie? then
        match spat.spat with
        | .pure _ => pure ()
        | _ =>
          placed := true
          if let some spat' := framingHyp tok spat then spat := spat'
    st ← processWand st spat
  synthKnownInsts side.insts
  unless placed do
    if let some tok ← tokenFor st.hyps st.out ie? then
      let g : SpecGoal :=
        { kind := .spatial, trivial := false, negate := false, frame := [tok], hyps := [] }
      st ← processWand st ⟨← getRef, .goal g .anonymous⟩
      synthKnownInsts side.insts
  return ⟨_, st.hyps, st.p, st.out, st.pf, side⟩

/-- The proof of `Δ ⊢ P` when `P` is syntactically `True`, or `emp` and `Δ` is affine; nothing is
unfolded. -/
def trivialProof? {u : Level} {prop : Q(Type u)} (_bi : Q(BI $prop)) (Δ P : Q($prop)) :
    MetaM (Option Q($Δ ⊢ $P)) := do
  let P' := (← instantiateMVars P).consumeMData
  if P'.isAppOfArity ``BIBase.pure 3 && (P'.getArg! 2).isConstOf ``True then
    have : $P =Q iprop(True) := ⟨⟩
    return some q(true_intro)
  if P'.isAppOfArity ``BIBase.emp 2 then
    have : $P =Q emp := ⟨⟩
    let .some _ ← trySynthInstanceQ q(Affine $Δ) | return none
    return some q(affine)
  return none

/-- Close each goal of the proof mode whose conclusion is syntactically `True` or `emp`
(`trivialProof?`). -/
def closeTrivialGoals : ProofModeM Unit := do
  let goals ← (← get).goals.filterM fun m => do
    if ← m.isAssigned then return true
    let some { bi, e, goal, .. } := parseIrisGoal? (← instantiateMVars (← m.getType))
      | return true
    let some pf ← trivialProof? bi e goal | return true
    m.assign pf
    return false
  modify fun s => { s with goals }

/-- The rule `pmt` applied at the main goal of the proof mode: asserted and specialised
(`assertRule`), applied by Iris-Lean's `iApply`, its side conditions then closed or left as goals,
and the goals that are `True` or `emp` closed. -/
def applyRule (tac : Name) (pmt : PMTerm) : TacticM Unit :=
  ProofModeM.runTactic tac fun mvar { hyps, goal, .. } => do
    let ⟨_, hyps', p, A, pf, side⟩ ← assertRule hyps goal pmt
    let pf' ← iApply hyps' p A goal
    discard side.close
    closeTrivialGoals
    mvar.assign q($pf $pf')

/-- `pmt` applied at the main goal `glwp β d J r g i E e Φ` (`applyRule`), or, for a rule stated
for `plwp`, at `plwp β d J g i E e Φ` and at `plwp β d J ⊥ i E e Φ`; the error of the last
attempt. -/
def applyAtHyps (tac : Name) (pmt : PMTerm) : TacticM (Option Exception) := do
  let some g ← withMainContext do lwpGoal? (← getMainTarget) | return none
  let W ← withMainContext do whnfR g.ig.goal.consumeMData
  let gHyp := W.getArg! 23
  let core : TacticM Unit := applyRule tac pmt
  let mut attempts : Array (TacticM Unit) := #[core]
  unless g.r.isAppOf ``noHyp do
    attempts := attempts.push do evalTactic (← `(tactic| iapply glwp_of_plwp)); core
  unless gHyp.isAppOf ``noHyp && g.r.isAppOf ``noHyp do
    attempts := attempts.push do evalTactic (← `(tactic| iapply glwp_of_plwp_bot)); core
  let mut err : Option Exception := none
  for t in attempts do
    let saved ← saveState
    try
      Term.withoutErrToSorry t
      return none
    catch ex =>
      err := some ex
      saved.restore
  return err

/-- `pmt` applied at the first subexpression of the expression of the goal in evaluation position,
from the outside, at which it applies (`applyAtHyps`), bound first (`lwp_bind`); the error of the
last attempt if it applies nowhere. -/
def applyOnPath (tac : Name) (pmt : PMTerm) : TacticM (Option MessageData) := do
  let some g ← withMainContext do lwpGoal? (← getMainTarget)
    | throwError "{tac}: the goal is not a glwp of HeapLang in the proof mode"
  let mut err : MessageData := m!""
  let path ← withMainContext <| evalPath g.e
  for e' in path do
    let saved ← saveState
    try
      unless e' == g.e do
        evalTactic (← `(tactic| lwp_bind $(← Term.exprToSyntax e')))
      match ← applyAtHyps tac pmt with
      | none => return none
      | some ex =>
        err := ex.toMessageData
        saved.restore
    catch ex =>
      err := ex.toMessageData
      saved.restore
  return some m!"{tac}: cannot apply the rule at a subexpression of{indentExpr g.e}\n\
    {indentD err}"

/-- The constants of type `Val`, defined, that the type of the rule `pmt` mentions (none if it is
not a term that elaborates; nothing is kept of the elaboration). -/
def ruleClosureConsts (pmt : PMTerm) : TacticM (Array Name) := withMainContext do
  withoutModifyingState do
    try
      let e ← Term.withoutErrToSorry <| Tactic.elabTerm pmt.term none (mayPostpone := true)
      let ty ← instantiateMVars (← inferType e)
      let env ← getEnv
      return ty.getUsedConstants.filter fun c => match env.find? c with
        | some (.defnInfo d) => d.levelParams.isEmpty && d.type == mkConst ``Val
        | _ => false
    catch _ => return #[]

/-- The closures `Val.rec_ f x e` of the expression of the main goal that unfold one of the
constants `cs`, written as that constant in the goal and its context (a definitional change);
whether there was one. -/
def foldClosures (cs : Array Name) : TacticM Bool := withMainContext do
  if cs.isEmpty then return false
  let some g ← lwpGoal? (← getMainTarget) | return false
  let target ← instantiateMVars (← getMainTarget)
  let mut folds : Array (Expr × Expr) := #[]
  for s in closedSubterms (·.isAppOfArity ``Val.rec_ 3) g.e do
    for c in cs do
      if ← withNewMCtxDepth (isDefEq s (mkConst c)) then
        folds := folds.push (s, mkConst c)
        break
  if folds.isEmpty then return false
  let target' := target.replace fun e => (folds.find? (·.1 == e)).map (·.2)
  replaceMainGoal [← (← getMainGoal).replaceTargetDefEq target']
  return true

/-- `pmt` applied as `applyOnPath` does, after the closures of the goal that unfold constants of the
type of `pmt` are folded back (`foldClosures`); whether it applied (nothing is changed if not). -/
def applyFolded (tac : Name) (pmt : PMTerm) : TacticM Bool := do
  let saved ← saveState
  unless ← foldClosures (← ruleClosureConsts pmt) do return false
  match ← applyOnPath tac pmt with
  | none => return true
  | some _ =>
    saved.restore
    return false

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

/-- `pmt` applied as `lwp_apply` does, after the pure steps that the goal takes until it applies,
if `smart`; where it does not apply, it is tried again with the closures of the goal that unfold
constants of its type folded back (`applyFolded`). If it applies nowhere where a pure step is left
for want of fuel, the message of the step tactics comes first (`fuelRunOut?`). -/
partial def applyLoop (tac : Name) (pmt : PMTerm) (smart : Bool) : TacticM Unit := do
  let some err ← applyOnPath tac pmt | return
  if ← applyFolded tac pmt then return
  unless smart && (← pureStepClosed) do
    match ← fuelRunOut? tac.toString with
    | some m => throwError "{m}\n{err}"
    | none => throwError err
  applyLoop tac pmt smart

/-- `lwp_apply` (or `lwp_smart_apply`, if `smart`): `applyLoop`, the expressions of the goals of
the proof mode computed, `pats` introduced in the last one, its expression computed again. -/
def lwpApplyTactic (tac : Name) (smart : Bool) (pmt : PMTerm)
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
specification stated at a context `C` is at the context of the bind. The rule is elaborated with
its instance arguments and the arguments given by a tactic postponed until its patterns are
processed, after its conclusion is unified with the goal. At the precondition of a triple,
`threadExpr i C e ∗ P`, the token of the thread is framed in the goal of the pattern given for it,
or in a goal of its own if no pattern is left: the goal left is `P`. A rule stated for `plwp`
applies too (`glwp_of_plwp`, `glwp_of_plwp_bot`). Where it applies nowhere, the closures of the
goal's expression that unfold constants of the type of `t`, such as a recursive function unfolded
by `unfold`, are written as those constants and it is tried again (`applyFolded`). The premises
left are goals; the expressions are computed, so that a token whose expression returned to a
value is in step with the goal again; `pats` are introduced in the last goal of the proof mode. -/
syntax (name := lwpApply) "lwp_apply" ppSpace colGt pmTerm
  (" with" (colGt ppSpace introPat)+)? : tactic

elab_rules : tactic
  | `(tactic| lwp_apply $pmt:pmTerm $[with $pats*]?) => do
    lwpApplyTactic `lwp_apply false (← liftMacroM <| PMTerm.parse pmt) pats

/-- `lwp_smart_apply t $$ spats with pats`: `lwp_apply t $$ spats with pats` after the pure steps
that the goal takes, one unit of fuel each, until `t` applies. -/
syntax (name := lwpSmartApply) "lwp_smart_apply" ppSpace colGt pmTerm
  (" with" (colGt ppSpace introPat)+)? : tactic

elab_rules : tactic
  | `(tactic| lwp_smart_apply $pmt:pmTerm $[with $pats*]?) => do
    lwpApplyTactic `lwp_smart_apply true (← liftMacroM <| PMTerm.parse pmt) pats

/-! ## `chooseNat` -/

/-- Whether the continuation of a law of `chooseNat()`, the conclusion of the goal `goal` of the
proof mode, gives something beside the token and the bill: `true` for
`∀ n, threadExpr i C _ ∗ stepPost i D R ∗ Q -∗ W`, `false` for
`∀ n, threadExpr i C _ ∗ stepPost i D R -∗ W`, `none` for another shape. -/
def chooseGives? (goal : Expr) : MetaM (Option Bool) := do
  let some ig := parseIrisGoal? (← instantiateMVars goal) | return none
  let A := ig.goal.consumeMData
  unless A.isAppOfArity ``BIBase.forall 4 do return none
  let .lam _ _ b _ := A.getArg! 3 | return none
  let b := b.consumeMData
  unless b.isAppOfArity ``BIBase.wand 4 do return none
  let L := (b.getArg! 2).consumeMData
  unless L.isAppOfArity ``BIBase.sep 4 do return none
  let R := (L.getArg! 3).consumeMData
  if R.isAppOf ``stepPost then return some false
  if R.isAppOfArity ``BIBase.sep 4 && (R.getArg! 2).consumeMData.isAppOf ``stepPost then
    return some true
  return none

/-- The law `pmt` of `chooseNat()` applied as `lwp_apply` applies a rule, with the hypothesis `pre`
of the precondition of the step, `stepPre i D ∅`, framed beside the token in the goal of the law's
precondition: in the pattern of the first spatial goal of `pmt`, or in a goal of its own. The
token and the bill come back under the names `token` and `bill`, the number chosen under the
pattern `n`, and what the law gives beside them under `pat?` (`chooseGives?`). The payer of the
step is the caller's: it makes `pre`. -/
def applyChoose (tac : Name) (pmt : PMTerm) (pre : Ident) (token bill : Name)
    (n : TSyntax `icasesPat) (pat? : Option (TSyntax `icasesPat)) : TacticM Unit := do
  let mut spats := #[]
  let mut placed := false
  for s in pmt.spats do
    match placed, framingHyp pre s with
    | false, some s' =>
      spats := spats.push s'
      placed := true
    | _, _ => spats := spats.push s
  unless placed do
    let g : SpecGoal :=
      { kind := .spatial, trivial := false, negate := false, frame := [pre], hyps := [] }
    spats := spats.push ⟨← getRef, .goal g .anonymous⟩
  lwpApplyTactic tac false { pmt with spats := spats.toList } none
  let some m ← (← getGoals).reverse.findM? fun m =>
      return isIrisGoal (← instantiateMVars (← m.getType))
    | throwError "{tac}: no goal of the proof mode is left"
  let (H, HD) := (mkIdent token, mkIdent bill)
  let pat ← match ← chooseGives? (← m.getType), pat? with
    | some false, none => `(introPat| ⟨$H:ident, ⟨$HD:ident, -⟩⟩)
    | some true, some p => `(introPat| ⟨$H:ident, ⟨$HD:ident, -⟩, $p:icasesPat⟩)
    | some true, none => throwError "{tac}: the law gives something beside the token and the \
        bill: name it, `with {n} pat`"
    | some false, some _ => throwError "{tac}: the law gives nothing beside the token and the \
        bill: `with {n}`"
    | none, _ => throwError "{tac}: the continuation of the law is not \
        `∀ n, threadExpr _ _ _ ∗ stepPost _ _ _ ∗ _ -∗ _`"
  evalTactic (← `(tactic| focusLastIrisGoal (iintro $n:icasesPat $pat:introPat)))
  evalTactic (← `(tactic| focusLastIrisGoal (try lwp_expr_simp)))

/-- `lwp_choose law $$ spats with %n pat`: the step of the first `chooseNat()` in evaluation
position, after the pure steps before it, by the law `law` (`glwp_chooseNat hi`,
`glwp_chooseNat_fair hi hf`, `glwp_chooseNat_count hi hf`). One unit of the fuel of the bill
`thCarriers i D` of the token `threadExpr i C e` makes the precondition of the step,
`stepPre i D ∅`, framed with the token in the goal of the law's precondition (`applyChoose`);
`spats` gives the law's other premises as for `lwp_apply` (`[$H₁ … $Hₙ]` frames `H₁ … Hₙ`). The
token, the bill and the rest of the fuel come back under their names, the number chosen under
`%n`, and what the law gives beside the token and the bill under `pat`, which is given exactly
when the law gives something. -/
syntax (name := lwpChoose) "lwp_choose" ppSpace colGt pmTerm " with" ppSpace colGt icasesPat
  (ppSpace colGt icasesPat)? : tactic

elab_rules : tactic
  | `(tactic| lwp_choose $pmt:pmTerm with $n:icasesPat $[$pat]?) => do
    let tac := "lwp_choose"
    let r ← findHeapRedex tac "chooseNat()" fun e =>
      return if e.isConstOf ``Exp.chooseNat then some () else none
    let pre := mkIdent (Name.mkSimple "pre✝")
    let (HD, HF) := (mkIdent r.hyps.bill, mkIdent r.hyps.fuel)
    try Term.withoutErrToSorry <| evalTactic (← `(tactic|
        icases stepPre_of_fuels _ _ _ $$ $HD:ident $HF:ident with ⟨$pre:ident, $HF:ident⟩))
    catch ex => throwError "{tac}: the step fails:{indentD ex.toMessageData}"
    applyChoose `lwp_choose (← liftMacroM <| PMTerm.parse pmt) pre r.hyps.token r.hyps.bill n pat

end

end Lantana.HeapLang

end

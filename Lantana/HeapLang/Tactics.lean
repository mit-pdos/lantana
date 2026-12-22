/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.TacticLemmas
public import Lantana.ProofMode.Cofix

/-! # HeapLang: the tactics of the proof mode, the core

The step tactics of HeapLang at a goal `Δ ⊢ glwp β d J r g i E e Φ` of the proof mode (or
`plwp`, which abbreviates it), recognized by the head `glwp` at its full arity. A step of thread
`i` takes the token `threadExpr i C e`, the bill `thCarriers i D` and one unit of fuel
`Obl.fuels D (m + 1)`; the tactics find the three in the spatial context by their shapes, give
them back under their names (the fuel with `m` units, the token at the reduct), and strip the
model update. A step ends at the hypotheses `g g`, so the guarded hypothesis is usable after it
and a plain goal stays plain.

* `lwp_pure`: one pure step of the redex, its hypotheses found; `lwp_pure H HG HF` with the
  token, the bill and the fuel named; `lwp_pure (e)` only at a redex that unifies with the
  pattern `e`. The pure condition is tried with `trivial` and `decide`, else left as a goal. When
  no fuel of the bill has a unit left, the message names the fuel and the expression.
* `lwp_pures`: `lwp_pure` until the expression is a value, has no one-step pure redex, has one
  whose pure condition `trivial` and `decide` do not prove, or has no fuel left for it; it fails
  if it takes no step, with the message of `lwp_pure`. The heap tactics, `lwp_apply` and
  `lwp_value` after it give that message too where a pure step is left for want of fuel
  (`fuelRunOut?`). Under `lwp_cofix` it stops where the coinduction hypothesis applies
  (`atCofixHyp`). `lwp_pures [h₁, …, hₙ]` decides the comparisons it meets with the facts
  `h₁, …, hₙ` (`decideByFacts`).
* `lwp_bind e`, `lwp_bind e H`: focus on the subexpression `e` in evaluation position, the first
  from the outside that unifies with `e` if `e` has holes; the token `H` follows it into the
  context, `threadExpr i (K ++ C) e`. At `r = ⊥` and `e` not a value the continuation is at
  `g g` (`tac_lwp_bind_guarded`).
* `lwp_expr_simp`: computes the substitutions, the contexts, the negations, the comparisons of
  closed values and of a value with itself, the decided propositions, the results of the
  operations of HeapLang on literals and the arithmetic of integer literals, in the goal and in
  the context; a token whose expression returned to a value leaves the context of its bind
  (`threadExpr_append_ofVal`), so that it is in step with the goal again.

The redex is found by instance search (`PureExecCtx`, `Lantana/HeapLang/TacticLemmas.lean`). The
driver `evalStep find run` and its repetition `evalPures find run` take the search of the payer
of a step (`find`) and the step itself (`run`) as parameters: here the token, the bill and the
fuel (`findStepHyps`, `runStep`).

## Main statements
`lwpGoal?`, `findToken`, `findBill`, `findFuel`, `findStepHyps`, `evalPath`, `fuelRunOut?`,
`decideByFacts`, `atCofixHyp`, `stepView`, `evalStep`, `evalPures`, the tactics `lwp_pure`,
`lwp_pures`, `lwp_bind`, `lwp_expr_simp` -/

@[expose] public section

namespace Lantana.HeapLang

open Iris Iris.BI Iris.ProofMode Lantana
open Iris.ProgramLogic (EctxItemLanguage)

/-! ## Simplifying the expressions -/

/-- Computes `v₁ == v₂` on closed values by evaluation. -/
simproc_decl reduceValBEq (@BEq.beq Val _ _ _) := fun e => do
  unless e.isAppOfArity ``BEq.beq 4 do return .continue
  if e.hasFVar || e.hasMVar then return .continue
  let r ← Lean.Meta.whnfD e
  if r.isConstOf ``true || r.isConstOf ``false then return .done { expr := r }
  return .continue

/-- The computing pass of `lwp_expr_simp`: the expressions are computed, their values written
`Exp.val v`. -/
macro "lwp_expr_simp_eval" : tactic =>
  `(tactic| simp (config := {decide := true}) only
      [Exp.subst, Exp.substStr, Exp.ofVal, ↓reduceIte, EctxItemLanguage.fill_append,
        EctxItemLanguage.fill_nil, EctxItemLanguage.fill_cons, fillItem_eq, ECtxItem.fill,
        Bool.not_true, Bool.not_false, reduceValBEq, beq_self_eq_true, _root_.decide_true,
        _root_.decide_false,
        UnOp.eval, BinOp.getD_eval_int, BinOp.getD_eval_bool, BinOp.getD_eval_loc,
        BinOp.evalInt, BinOp.evalBool, BinOp.evalLoc, Option.map_eq_map, Option.map_some,
        Option.getD_some, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or,
        Bool.true_xor, Bool.false_xor, Int.reduceAdd, Int.reduceSub, Int.reduceMul,
        Int.reduceNeg, Int.reduceTDiv, Int.reduceTMod])

/-- The passes of `lwp_expr_simp`, each tried: the tokens whose expression returned to a value
leave the context of their bind; the expressions are computed (`lwp_expr_simp_eval`); the values
are written back as `ofVal v`, the form of the instances; and the tokens whose expression became
a value by the computation leave the context of their bind, the passes run again. -/
macro "lwp_expr_simp_passes" : tactic =>
  `(tactic| (
    try simp only [val_to_ofVal, threadExpr_append_ofVal]
    try lwp_expr_simp_eval
    try simp only [val_to_ofVal]
    try (
      simp only [threadExpr_append_ofVal]
      try lwp_expr_simp_eval
      try simp only [val_to_ofVal])))

/-! ## Finding the goal and the hypotheses of a step -/

public meta section

open Lean Elab Tactic Meta

/-- `lwp_expr_simp`: the passes of `lwp_expr_simp_passes`; it fails if they change nothing. -/
elab "lwp_expr_simp" : tactic => do
  let before ← instantiateMVars (← getMainTarget)
  evalTactic (← `(tactic| lwp_expr_simp_passes))
  if (← getGoals).isEmpty then return
  if (← instantiateMVars (← getMainTarget)) == before then
    throwError "lwp_expr_simp: no progress"

/-- A goal of the proof mode whose conclusion is a `glwp` of HeapLang: the parsed goal, and the
hypothesis `r`, the thread `i` and the expression `e` of the conclusion. -/
structure LwpGoal where
  /-- The parsed goal. -/
  ig : IrisGoal
  /-- The hypothesis usable at once. -/
  r : Expr
  /-- The thread. -/
  i : Expr
  /-- The expression. -/
  e : Expr

/-- The goal `Δ ⊢ glwp β d J r g i E e Φ` over HeapLang's expressions, up to reducible
definitions (`plwp`): the head `glwp` at its 28 arguments, the type of expressions `Exp`. The
program parameters are not checked. -/
def lwpGoal? (goal : Expr) : MetaM (Option LwpGoal) := do
  let some ig := parseIrisGoal? (← instantiateMVars goal) | return none
  let g ← whnfR ig.goal.consumeMData
  unless g.isAppOfArity ``glwp 28 && (g.getArg! 8).isConstOf ``Exp do return none
  return some { ig, r := g.getArg! 22, i := g.getArg! 24, e := g.getArg! 26 }

/-- `a` and `b` are equal up to reducible unfolding (no metavariable is assigned). -/
def eqReducible (a b : Expr) : MetaM Bool :=
  withNewMCtxDepth <| withReducible <| isDefEq a b

/-- The last `k` arguments of an application of the constant `c`. -/
def lastArgs? (ty : Expr) (c : Name) (k : Nat) : Option (Array Expr) :=
  if ty.getAppFn.isConstOf c && ty.getAppNumArgs ≥ k then
    some (ty.getAppArgs.extract (ty.getAppNumArgs - k) ty.getAppNumArgs)
  else none

/-- The name and type of the most recent spatial hypothesis whose type satisfies `p`. -/
def findSpatialHyp {u : Lean.Level} {prop bi e : Expr} (hyps : @Hyps u prop bi e)
    (p : Expr → MetaM Bool) : MetaM (Option (Name × Expr)) := do
  let r ← hyps.findM? fun _ _ b ty => do
    if isTrue b then return false
    p ty.consumeMData
  return r.map fun (n, _, _, ty) => (n, ty.consumeMData)

/-- The token `threadExpr i C e` of the thread `i` with the expression `e`: its name and its
context `C`. The threads are compared by the given test, by default up to reducible unfolding. -/
def findToken (tac : String) {u : Lean.Level} {prop bi e₀ : Expr} (hyps : @Hyps u prop bi e₀)
    (i e : Expr) (eqI : Expr → Expr → MetaM Bool := eqReducible) : MetaM (Name × Expr) := do
  let some (n, ty) ← findSpatialHyp hyps fun ty => do
      let some #[i', _, e'] := lastArgs? ty ``threadExpr 3 | return false
      eqI i' i <&&> eqReducible e' e
    | throwError "{tac}: no hypothesis threadExpr {i} _{indentExpr e}\n(the token of the thread)"
  return (n, ty.getAppArgs[ty.getAppNumArgs - 2]!)

/-- The bill `thCarriers i D` of the thread `i` (also written `Par.bill (.thread i) D`): its name
and `D`. The threads are compared by the given test, by default up to reducible unfolding. -/
def findBill (tac : String) {u : Lean.Level} {prop bi e₀ : Expr} (hyps : @Hyps u prop bi e₀)
    (i : Expr) (eqI : Expr → Expr → MetaM Bool := eqReducible) : MetaM (Name × Expr) := do
  let some (n, ty) ← findSpatialHyp hyps fun ty => do
      let some #[i', _] := lastArgs? (← whnfR ty) ``Th.carriers 2 | return false
      eqI i' i
    | throwError "{tac}: no hypothesis thCarriers {i} _ (the bill of the thread)"
  return (n, (← whnfR ty).getAppArgs.back!)

/-- The amount `n` of a fuel is `m + 1` for some `m`, as the step lemma asks (a numeral, or a
successor; no metavariable is assigned). No definition is unfolded, as none is when the step
lemma takes the fuel: an amount `1 + cost k` has a unit only after the user splits it. -/
def hasUnit (n : Expr) : MetaM Bool := withNewMCtxDepth <| withTransparency .instances do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let succ ← mkAppOptM ``Nat.cast #[mkConst ``Measure, none, ← mkAppM ``HAdd.hAdd #[m, mkNatLit 1]]
  try isDefEq n succ catch _ => pure false

/-- The names of the hypotheses of a step: the token, the bill and its fuel. -/
structure StepHyps where
  /-- The token `threadExpr i C e`. -/
  token : Name
  /-- The bill `thCarriers i D`. -/
  bill : Name
  /-- The fuel `Obl.fuels D (m + 1)`. -/
  fuel : Name

/-- A fuel `Obl.fuels D n` of the bill `D` in the spatial context: the most recent one with a unit
left (`true`), else the most recent one, which has none (`false`); its name and type. -/
def findFuel {u : Lean.Level} {prop bi e₀ : Expr} (hyps : @Hyps u prop bi e₀) (D : Expr) :
    MetaM (Option (Name × Expr × Bool)) := do
  let fuelOf (ty : Expr) : MetaM (Option Expr) := do
    let some #[D', n] := lastArgs? ty ``Obl.fuels 2 | return none
    return if ← eqReducible D' D then some n else none
  if let some (fuel, ty) ← findSpatialHyp hyps fun ty => do
      let some n ← fuelOf ty | return false
      hasUnit n then
    return some (fuel, ty, true)
  let some (fuel, ty) ← findSpatialHyp hyps fun ty => return (← fuelOf ty).isSome
    | return none
  return some (fuel, ty, false)

/-- The message of the tactic `tac` that cannot take a step of the expression `e` because the
fuel `fuel : ty` of the bill has no unit left. -/
def noFuelMsg (tac : String) (fuel : Name) (ty e : Expr) : MessageData :=
  m!"{tac}: no unit of fuel left in {fuel} : {ty} for a step of{indentExpr e}"

/-- The token of the thread `i` with the expression `e` in the goal `ig`, its bill
`thCarriers i D` and a fuel `Obl.fuels D n` of the bill with a unit left. -/
def findStepHyps (tac : String) (ig : IrisGoal) (i e : Expr) : MetaM StepHyps := do
  let (token, _) ← findToken tac ig.hyps i e
  let (bill, D) ← findBill tac ig.hyps i
  match ← findFuel ig.hyps D with
  | some (fuel, _, true) => return { token, bill, fuel }
  | some (fuel, ty, false) => throwError noFuelMsg tac fuel ty e
  | none => throwError "{tac}: no hypothesis Obl.fuels {D} _ (the fuel of the bill of the thread)"

/-! ## The redex -/

/-- `e` is a value: `Exp.val v` up to instance unfolding. -/
def isValExp (e : Expr) : MetaM Bool :=
  return (← withTransparency .instances <| whnf e).isAppOf ``Exp.val

/-- `e` is not a value: `toVal e = none` by unfolding (no metavariable is assigned). -/
def notValue (e : Expr) : MetaM Bool := withNewMCtxDepth do
  let none ← mkAppOptM ``Option.none #[mkConst ``Val]
  try isDefEq (← mkAppM ``Iris.ProgramLogic.ToVal.toVal #[e]) none catch _ => pure false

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

/-- `e` has something for `lwp_expr_simp` to compute: a substitution, a context, a negation, a
comparison, a `decide`, an arithmetic operation or the result of an operation of HeapLang. -/
def needsEval (e : Expr) : Bool :=
  (e.find? fun x => x.isConst && [``Exp.subst, ``Iris.ProgramLogic.EvContext.fill,
    ``EctxItemLanguage.fillItem, ``ECtxItem.fill, ``BEq.beq, ``not, ``Decidable.decide,
    ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``Neg.neg, ``UnOp.eval, ``BinOp.eval,
    ``Option.getD].contains x.constName!).isSome

/-- The redex that an instance of `PureExecCtx` steps: the expression of its `ofPureExec`. -/
def redexOf (inst : Expr) : Option Expr :=
  (inst.find? (·.isAppOfArity ``PureExecCtx.ofPureExec 5)).map (·.getArg! 2)

/-- The one-step pure redex of `e` (`PureExecCtx φ 1 e e'`): its pure condition `φ`, the result
`e'` and the redex. -/
def findPureRedex? (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let φ ← mkFreshExprMVar (mkSort .zero)
  let n ← mkFreshExprMVar (mkConst ``Nat)
  let e' ← mkFreshExprMVar (mkConst ``Exp)
  let some inst ← synthInstance? (mkAppN (mkConst ``PureExecCtx) #[φ, n, e, e']) | return none
  unless (← whnfD (← instantiateMVars n)).rawNatLit? == some 1 do return none
  let inst ← instantiateMVars inst
  return some (← instantiateMVars φ, ← instantiateMVars e', (redexOf inst).getD e)

/-- At the main goal whose expression has a one-step pure redex, with the token and the bill of
the thread in the context, the message of the tactic `tac` that cannot take the step because no
fuel of the bill has a unit left (`noFuelMsg`); `none` otherwise. A tactic that fails where the
pure steps before it have stopped for want of fuel gives this message. -/
def fuelRunOut? (tac : String) : TacticM (Option MessageData) := withMainContext do
  let some g ← lwpGoal? (← getMainTarget) | return none
  if ← isValExp g.e then return none
  let some _ ← findPureRedex? g.e | return none
  let D? ← try
      discard <| findToken tac g.ig.hyps g.i g.e
      pure (some (← findBill tac g.ig.hyps g.i).2)
    catch _ => pure none
  let some D := D? | return none
  let some (fuel, ty, false) ← findFuel g.ig.hyps D | return none
  return some (noFuelMsg tac fuel ty g.e)

/-- The pattern `p` elaborated as an expression, its holes as metavariables. -/
def elabPattern (p : TSyntax `hl_exp) : TacticM Expr := withMainContext do
  Term.withoutErrToSorry <| Term.elabTermEnsuringType (← `(hl($p))) (mkConst ``Exp)

/-- The redex unifies with the pattern `p` (nothing is assigned). -/
def matchesPattern (p : TSyntax `hl_exp) (redex : Expr) : TacticM Bool :=
  withoutModifyingState do
    try isDefEq redex (← elabPattern p) catch _ => pure false

/-- The pure condition `φ` is proved by `trivial` or `decide` (nothing is assigned). -/
def provesPureCond (φ : Expr) : TacticM Bool := withMainContext do
  if φ.hasMVar then return false
  let saved ← saveState
  let m ← mkFreshExprMVar φ
  let ok ← try
      let gs ← Term.withoutErrToSorry <| Tactic.run m.mvarId! <|
        evalTactic (← `(tactic| first | trivial | decide))
      pure gs.isEmpty
    catch _ => pure false
  saved.restore
  return ok

/-- The subterms of `e` that satisfy `p` and have no loose bound variable or metavariable, each
once, outermost first. -/
partial def closedSubterms (p : Expr → Bool) (e : Expr) : Array Expr :=
  go e #[]
where
  /-- The subterms of `e` added to `acc`. -/
  go (e : Expr) (acc : Array Expr) : Array Expr :=
    let acc := if p e && !e.hasLooseBVars && !e.hasMVar && !acc.contains e then acc.push e else acc
    match e with
    | .app f a => go a (go f acc)
    | .mdata _ b | .proj _ _ b => go b acc
    | .lam _ t b _ | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | _ => acc

/-- The comparisons in `e`: its closed subterms `a == b` and `decide p` (`closedSubterms`). -/
def comparisons (e : Expr) : Array Expr :=
  closedSubterms (fun e => e.isAppOfArity ``BEq.beq 4 || e.isAppOfArity ``Decidable.decide 2) e

/-- A proof of `c = b` from the facts `facts`, proofs of `P₁, …, Pₙ`: `simp +contextual` proves
`P₁ → … → Pₙ → c = b`, else `Pᵢ → c = b` for one of them (nothing is assigned if none). -/
def decideBy (c : Expr) (b : Bool) (facts : Array Expr) : TacticM (Option Expr) := do
  let goal ← mkEq c (toExpr b)
  let sets := if facts.size ≤ 1 then #[facts] else #[facts] ++ facts.map (#[·])
  for hs in sets do
    let ty ← hs.foldrM (fun h t => do mkArrow (← inferType h) t) goal
    let saved ← saveState
    let m ← mkFreshExprMVar ty
    let closed ← try
        let gs ← Term.withoutErrToSorry <| Tactic.run m.mvarId! <|
          evalTactic (← `(tactic| simp +contextual))
        pure gs.isEmpty
      catch _ => pure false
    if closed then return some (mkAppN (← instantiateMVars m) hs)
    saved.restore
  return none

/-- The comparisons of the expression of the main goal that the facts `facts` decide
(`decideBy`), replaced by their values in the goal, the token included; whether one was. -/
def decideByFacts (facts : Array Expr) : TacticM Bool := withMainContext do
  if facts.isEmpty then return false
  let some g ← lwpGoal? (← getMainTarget) | return false
  let mut decided := false
  for c in comparisons g.e do
    for b in [true, false] do
      let some p ← decideBy c b facts | continue
      let m ← getMainGoal
      let saved ← saveState
      try
        let r ← m.rewrite (← m.getType) p
        replaceMainGoal ((← m.replaceTargetEq r.eNew r.eqProof) :: r.mvarIds)
        decided := true
      catch _ => saved.restore
      break
  return decided

/-- The conclusion of `ty`, a telescope of universal quantifiers and wands of the proof mode, its
variables as new metavariables. -/
partial def telescopeEnd (ty : Expr) : MetaM Expr := do
  let ty ← whnfR (← instantiateMVars ty).consumeMData
  if ty.isAppOfArity ``BIBase.forall 4 then
    let x ← mkFreshExprMVar (ty.getArg! 2)
    return ← telescopeEnd ((ty.getArg! 3).beta #[x])
  if ty.isAppOfArity ``BIBase.wand 4 then return ← telescopeEnd (ty.getArg! 3)
  return ty

/-- The main goal `glwp β d J g g i E e Φ` is the conclusion, up to instances, of an intuitionistic
hypothesis that is a telescope of universal quantifiers and wands ending in a `glwp` at the
hypotheses `g g`, as the coinduction hypothesis of `lwp_cofix` is: that hypothesis applies to the
goal (nothing is assigned). -/
def atCofixHyp : TacticM Bool := withMainContext do
  let some g ← lwpGoal? (← getMainTarget) | return false
  let goal ← whnfR g.ig.goal.consumeMData
  let guard := goal.getArg! 23
  unless ← eqReducible g.r guard do return false
  let found ← g.ig.hyps.findM? fun _ _ b ty => do
    unless isTrue b do return false
    withNewMCtxDepth do
      let c ← telescopeEnd ty
      unless c.isAppOfArity ``glwp 28 do return false
      unless ← eqReducible (c.getArg! 22) guard <&&> eqReducible (c.getArg! 23) guard do
        return false
      try withTransparency .instances <| isDefEq c goal catch _ => pure false
  return found.isSome

/-- The facts `ts` elaborated in the main goal: their proofs. -/
def elabFacts (ts : Array Term) : TacticM (Array Expr) := withMainContext do
  ts.mapM fun t => do instantiateMVars (← Tactic.elabTerm t none)

/-! ## The driver -/

/-- What a step finds in the main goal; `H` holds the hypotheses that pay for a step. -/
inductive StepView (H : Type) where
  /-- The goal is not a `glwp` of HeapLang in the proof mode. -/
  | notLwp
  /-- The expression is a value. -/
  | value
  /-- The expression `e` has no one-step pure redex. -/
  | noRedex (e : Expr)
  /-- The pure redex does not unify with the pattern of the tactic. -/
  | noMatch (redex : Expr) (pattern : TSyntax `hl_exp)
  /-- A pure step to `e'` with the pure condition `φ`, and the hypotheses that pay for it. -/
  | step (φ e' : Expr) (hyps : H)

/-- The view of the main goal for the tactic `tac`; `find tac ig i e` finds the hypotheses that
pay for a step of the thread `i` with the expression `e` in the goal `ig`. A step is taken only
at a redex that unifies with the pattern, if there is one. With `eval`, an expression without
redex is computed with `lwp_expr_simp` first (once) if it has something to compute; then the
comparisons that the facts `facts` decide are replaced by their values (`decideByFacts`), and
computed again. -/
partial def stepView {H : Type} (find : String → IrisGoal → Expr → Expr → MetaM H)
    (tac : String) (pattern : Option (TSyntax `hl_exp) := none) (eval : Bool := true)
    (facts : Array Expr := #[]) : TacticM (StepView H) := withMainContext do
  let some g ← lwpGoal? (← getMainTarget) | return .notLwp
  if ← isValExp g.e then return .value
  match ← findPureRedex? g.e with
  | some (φ, e', redex) =>
    if let some p := pattern then
      unless ← matchesPattern p redex do return .noMatch redex p
    return .step φ e' (← find tac g.ig g.i g.e)
  | none =>
    if eval && needsEval g.e then
      let done ← try
          evalTactic (← `(tactic| lwp_expr_simp))
          pure true
        catch _ => pure false
      if done then return ← stepView find tac pattern (eval := false) facts
    if ← decideByFacts facts then
      try evalTactic (← `(tactic| lwp_expr_simp)) catch _ => pure ()
      return ← stepView find tac pattern (eval := false) facts
    return .noRedex g.e

/-- The reason why the view `v` is not a step, as an error of the tactic `tac`. -/
def throwNoStep {α H : Type} (tac : String) : StepView H → TacticM α
  | .notLwp => throwError "{tac}: the goal is not a glwp of HeapLang in the proof mode"
  | .value => throwError "{tac}: the expression is a value"
  | .noRedex e => throwError "{tac}: no one-step pure redex in{indentExpr e}"
  | .noMatch redex p => throwError "{tac}: the pure redex{indentExpr redex}\ndoes not match \
      the pattern {p}"
  | .step φ _ _ => throwError "{tac}: the pure condition{indentExpr φ}\nis not proved by trivial \
      or decide"

/-- `lwp_expr_simp` at a main goal whose expression has something to compute. -/
def simpIfNeeded : TacticM Unit := do
  if (← getGoals).isEmpty then return
  if let some g ← withMainContext do lwpGoal? (← getMainTarget) then
    if needsEval g.e then
      try evalTactic (← `(tactic| lwp_expr_simp)) catch _ => pure ()

/-- One pure step, as the tactic `tac`: `find` gives its hypotheses as in `stepView`, and
`run tac e' h` takes the step to `e'` with them; the reduct is then computed by `lwp_expr_simp`
if it has something to compute. A step tactic with another payer gives its own `find` and
`run`. -/
def evalStep {H : Type} (find : String → IrisGoal → Expr → Expr → MetaM H)
    (run : String → Expr → H → TacticM Unit) (tac : String)
    (pattern : Option (TSyntax `hl_exp) := none) : TacticM Unit := do
  match ← stepView find tac pattern with
  | .step _ e' h =>
    run tac e' h
    simpIfNeeded
  | v => throwNoStep tac v

/-- The steps of `evalPures`, at most `bound`; the number of steps taken. -/
partial def puresLoop {H : Type} (find : String → IrisGoal → Expr → Expr → MetaM H)
    (run : String → Expr → H → TacticM Unit) (tac : String) (bound : Nat) (taken : Nat := 0)
    (facts : Array Expr := #[]) (stop : TacticM Bool := pure false) : TacticM Nat := do
  if taken ≥ bound then return taken
  let saved ← saveState
  let view ← try stepView find tac (facts := facts) catch _ => do
    saved.restore
    pure .notLwp
  let .step φ e' h := view | return taken
  unless ← provesPureCond φ do return taken
  if taken = 0 then run tac e' h
  else
    let saved ← saveState
    try run tac e' h
    catch _ =>
      saved.restore
      return taken
  simpIfNeeded
  if ← stop then return taken + 1
  puresLoop find run tac bound (taken + 1) facts stop

/-- The steps of `evalStep` repeated, with `lwp_expr_simp` between them, until the expression is
a value, has no one-step pure redex, has one whose pure condition `trivial` and `decide` do not
prove, or, after the first step, has one that `find` or `run` fails to take; it fails if no step
is taken. The comparisons that the facts `facts` decide are replaced by their values where no
redex is left (`stepView`); the steps stop after one at which `stop` holds. -/
def evalPures {H : Type} (find : String → IrisGoal → Expr → Expr → MetaM H)
    (run : String → Expr → H → TacticM Unit) (tac : String) (facts : Array Expr := #[])
    (stop : TacticM Bool := pure false) : TacticM Unit := do
  if (← puresLoop find run tac 10000 (facts := facts) (stop := stop)) == 0 then
    throwNoStep tac (← stepView find tac (facts := facts))

/-- The step `step` at the main goal alone, whose pure condition `hφ` is tried with `trivial` and
`decide`; the hypotheses `back` come back in the goal of the proof mode, which comes first, and a
pure condition not proved comes after it. -/
def stepAtMain (step : TSyntax `tactic) (back : TSyntax `tactic) : TacticM Unit := focus do
  evalTactic (← `(tactic| (
    $step:tactic
    try case hφ => first | trivial | decide
    focusLastIrisGoal $back:tactic
    focusLastIrisGoal imodintro)))
  let gs ← getGoals
  let iris ← gs.filterM fun m => return isIrisGoal (← instantiateMVars (← m.getType))
  setGoals (iris ++ gs.filter (!iris.contains ·))

/-- The step `tac_lwp_step` with the hypotheses `h`, which come back under their names; the
pure condition is tried with `trivial` and `decide`, else left as a goal. -/
def runStep (tac : String) (_ : Expr) (h : StepHyps) : TacticM Unit := do
  let (H, HG, HF) := (mkIdent h.token, mkIdent h.bill, mkIdent h.fuel)
  let step ← `(tactic| iapply tac_lwp_step ?hφ $$ $H:ident $HG:ident $HF:ident)
  let back ← `(tactic| iintro $HG:ident $HF:ident $H:ident)
  try Term.withoutErrToSorry <| stepAtMain step back
  catch ex => throwError "{tac}: the step with {H} {HG} {HF} fails:{indentD ex.toMessageData}"

/-! ## The tactics -/

/-- `lwp_pure`: one pure step of the redex of the goal `glwp β d J r g i E e Φ`, paid by one
unit of the fuel `Obl.fuels D (m + 1)` of the bill `thCarriers i D` of the token
`threadExpr i C e`, all three found in the spatial context; they come back under their names, the
fuel with `m` units and the token at the reduct `e'`, and the goal becomes
`glwp β d J g g i E e' Φ`. An expression without redex is computed with `lwp_expr_simp` first.
`lwp_pure H HG HF` names the token, the bill and the fuel; `lwp_pure (e)` steps only a redex that
unifies with the pattern `e`. The pure condition is tried with `trivial` and `decide`, else left
as a goal. When no fuel of the bill has a unit left, the message names the fuel and the
expression (`noFuelMsg`). -/
syntax (name := lwpPure) "lwp_pure" (ppSpace colGt "(" hl_exp ")")?
  (ppSpace colGt ident ppSpace colGt ident ppSpace colGt ident)? : tactic

elab_rules : tactic
  | `(tactic| lwp_pure $[( $p )]? $[$H $HG $HF]?) => do
    let find : String → IrisGoal → Expr → Expr → MetaM StepHyps :=
      match H, HG, HF with
      | some H, some HG, some HF => fun _ _ _ _ =>
        pure { token := H.getId, bill := HG.getId, fuel := HF.getId }
      | _, _, _ => findStepHyps
    evalStep find runStep "lwp_pure" p

/-- `lwp_pures`: `lwp_pure` repeated, with `lwp_expr_simp` between steps, until the expression
is a value, has no one-step pure redex, has one whose pure condition `trivial` and `decide` do
not prove, or, after the first step, has one that `lwp_pure` cannot take, as when no fuel is
left; it fails if no step is taken, with the message of `lwp_pure`. The steps taken before the
fuel runs out stay, and the fuel left is in the context. A call of a `rec` value is a pure redex,
a recursive call included; under `lwp_cofix` the steps stop after one that reaches the goal of
the coinduction hypothesis (`atCofixHyp`), and `lwp_pure` steps on. `lwp_pures [h₁, …, hₙ]`
decides the comparisons `a == b` and `decide p` that it meets where no redex is left by the facts
`h₁, …, hₙ`, such as `n ≤ 0`, `¬ n ≤ 0`, `x = y` or `x ≠ y` (`decideBy`), and replaces them by
their values in the goal and the token. -/
syntax (name := lwpPures) "lwp_pures" (ppSpace colGt "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| lwp_pures $[[$facts,*]]?) => do
    evalPures findStepHyps runStep "lwp_pures" (← elabFacts ((facts.map (·.getElems)).getD #[]))
      atCofixHyp

/-- The context `K` as a list literal `[k₁, …, kₙ]`, from the appends and conses that the
instances of `InCtx` build. -/
partial def listLit? (K : Expr) : MetaM (Option (List Expr)) := do
  let K ← instantiateMVars K
  if K.isAppOfArity ``List.nil 1 then return some []
  if K.isAppOfArity ``List.cons 3 then
    return (← listLit? (K.getArg! 2)).map (K.getArg! 1 :: ·)
  if K.isAppOfArity ``HAppend.hAppend 6 then
    let some l₁ ← listLit? (K.getArg! 4) | return none
    let some l₂ ← listLit? (K.getArg! 5) | return none
    return some (l₁ ++ l₂)
  return none

/-- `lwp_bind e H`: focus on the subexpression `e` of the goal `glwp β d J r g i E e₀ Φ`, in
evaluation position, `e₀ = fill K e` (`InCtx`); the token `H : threadExpr i C e₀` becomes
`H : threadExpr i (K ++ C) e`, and the goal `glwp β d J r g i E e Ψ` with the continuation
`Ψ v = glwp β d J r g i E (fill K v) Φ`. At `r = ⊥` and `e` not a value, the continuation is at
`g g` and `e` at `⊥ g` (`tac_lwp_bind_guarded`); `e` is not a value when `toVal e = none` holds
by unfolding. At `K = []` nothing changes. `e` may have holes `_`: it is then the first
subexpression in evaluation position, from the outside, that unifies with `e`. `lwp_bind e`
finds the token of the goal's thread and expression. -/
syntax (name := lwpBind) "lwp_bind" ppSpace colGt term:max (ppSpace colGt ident)? : tactic

elab_rules : tactic
  | `(tactic| lwp_bind $e $[$H]?) => withMainContext do
    let tac := "lwp_bind"
    let some g ← lwpGoal? (← getMainTarget)
      | throwError "{tac}: the goal is not a glwp of HeapLang in the proof mode"
    let e' ← Term.withoutErrToSorry do
      let e' ← Term.elabTermEnsuringType e (mkConst ``Exp)
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e'
    let e' ← if !e'.hasExprMVar then pure e' else
      let some e' ← (← evalPath g.e).findM? fun sub => commitWhen (isDefEq e' sub)
        | throwError "{tac}: no subexpression{indentD e}\nin evaluation position \
            in{indentExpr g.e}"
      pure e'
    let H ← match H with
      | some H => pure H
      | none => pure (mkIdent (← findToken tac g.ig.hyps g.i g.e).1)
    let K ← mkFreshExprMVar (← mkAppM ``List #[mkConst ``ECtxItem])
    let some inst ← synthInstance? (mkAppN (mkConst ``InCtx) #[e', g.e, K])
      | throwError "{tac}: no subexpression{indentExpr e'}\nin evaluation position \
          in{indentExpr g.e}"
    let some ks ← listLit? K
      | throwError "{tac}: the context{indentExpr (← instantiateMVars K)}\nis not a list"
    if ks.isEmpty then return
    let K ← Term.exprToSyntax (← mkListLit (mkConst ``ECtxItem) ks)
    let eStx ← Term.exprToSyntax e'
    let instStx ← Term.exprToSyntax inst
    if g.r.isAppOf ``noHyp && (← notValue e') then
      evalTactic (← `(tactic|
        (iapply tac_lwp_bind_guarded (K := $K) (h := $instStx) $eStx rfl $$ $H:ident
         iintro $H:ident)))
    else
      evalTactic (← `(tactic|
        (iapply tac_lwp_bind (K := $K) (h := $instStx) $eStx $$ $H:ident
         iintro $H:ident)))

end

end Lantana.HeapLang

end

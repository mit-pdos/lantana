/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.ProofMode
public import Lantana.Budget.Core
public import Lantana.Budget.HeapLang.Size

/-! # Proof-mode support for the gas of HeapLang code

The lemma `tac_gas_step` and the tactics `gas_step`, `gas_pures`, `gas_fuel` and `gas_unit`: a
step, the fuel of a step rule or the unit of a call is taken from the gas `Budget.gas G w d μ`
of the thread's bill, whose size `μ` stays above the size of the thread's code.
See `docs/budget.md`, §7. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang

open Iris Iris.BI Iris.ProofMode Lantana Iris.ProgramLogic
open scoped Lantana.Measure

section Rules

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF]
  [TemporalInterp Exp State Empty GF] [FairChoices Idx]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {C : List ECtxItem}

/-- One pure step of the redex of `e` that observes no witness, paid by the gas of the bill `G`,
which stays the gas of the smaller size `μ'`. -/
theorem tac_gas_step {e e' : Exp} {φ : Prop} [PureExecCtx φ 1 e e'] (hφ : φ) (o : Fuel)
    {G : OblIds} {w : WaitLevel} {d : Depth} {μ' μ : Measure} (h : μ' < μ)
    (Φ : Val → IProp GF) :
    threadExpr i C e ⊢ thCarriers i G -∗ Budget.gas G w d μ -∗
      (thCarriers i G -∗ Budget.gas G w d μ' -∗ £ₒ o -∗ threadExpr i C e' -∗
        |={E}=>m lWP e' @ s; i; E {{ Φ }}) -∗
      lWP e @ s; i; E {{ Φ }} := by
  iintro HT HG HGas H
  imod Budget.gas_step h $$ HGas with ⟨HGas, HF⟩
  iapply tac_lwp_step hφ o Φ $$ HT HG HF
  iintro HG - Ho HT
  iapply H $$ HG HGas Ho HT

end Rules

/-- The comparison of two sizes with a part that is not known, such as the body of a function
that is a variable: the sizes are computed with the unknown part left as it is. -/
macro "size_lt_open" : tactic =>
  `(tactic| (simp only [Exp.size, Val.bodySize, Exp.subst, Exp.substStr, Exp.ofVal,
      ECtxItem.fill, ↓reduceIte] <;> omega))

section GasStep

open Lean Elab Tactic Meta

/-- The value of a closed natural number term, by the kernel's reduction. -/
meta def evalNatKernel? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if e.hasExprMVar then return none
  let r ← try ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
    catch _ => return none
  if let some n := r.nat? then return some n
  if let some n := r.rawNatLit? then return some n
  if r.isConstOf ``Nat.zero then return some 0
  return none

/-- The items written at the front of the context `C`, and the rest of `C`. -/
meta partial def ctxItems (C : Expr) : MetaM (Array Expr × Expr) := do
  let C := (← instantiateMVars C).consumeMData
  match_expr C with
  | List.cons _ a C' => do
    let (items, rest) ← ctxItems C'
    return (#[a] ++ items, rest)
  | HAppend.hAppend _ _ _ _ K C' => do
    let (items, rest) ← ctxItems K
    unless rest.isAppOf ``List.nil do return (#[], C)
    let (items', rest') ← ctxItems C'
    return (items ++ items', rest')
  | _ => return (#[], C)

/-- The code of a thread with the token `threadExpr i C e`: `e` in the items written at the front
of `C`.  The rest of `C` is the context of the caller. -/
meta def localCode (C e : Expr) : MetaM Expr := do
  let (items, _) ← ctxItems C
  return items.foldl (fun acc Ki => mkApp2 (mkConst ``ECtxItem.fill) Ki acc) e

/-- The code `code` with the unit value for its variables that are values or expressions: a
function that the thread is given is called by its spec, so its body does not count. -/
meta def closeCode (code : Expr) : MetaM Expr := do
  let code ← instantiateMVars code
  let unitVal := mkApp (mkConst ``Val.lit) (mkConst ``BaseLit.unit)
  let mut code := code
  for x in (collectFVars {} code).fvarIds do
    let ty ← whnfR (← x.getType)
    if ty.isConstOf ``Val then
      code := code.replaceFVarId x unitVal
    else if ty.isConstOf ``Exp then
      code := code.replaceFVarId x (mkApp (mkConst ``Exp.val) unitVal)
  return code

/-- What a step takes from the context: the token, the bill and its gas, with the context `C` of
the token and the size `μ` of the gas. -/
structure GasHyps where
  token : Name
  bill : Name
  gas : Name
  ctx : Expr
  bound : Expr

/-- The thread ids `i` and `j` are equal by definition: a rule may state the thread of a fair
choice, which is a number only after its instance is unfolded. -/
meta def eqThread (i j : Expr) : MetaM Bool :=
  withNewMCtxDepth <| isDefEq i j

/-- The token `threadExpr i C e` of the thread `i` with the expression `e`, the bill
`thCarriers i G` and its gas `Budget.gas G w d μ`. -/
meta def findGasHyps (tac : String) {u : Level} {prop bi e₀ : Expr} (hyps : @Hyps u prop bi e₀)
    (i e : Expr) : MetaM GasHyps := do
  let some (token, tyT) ← findSpatialHyp hyps fun ty => do
      let some #[i', _, e'] := lastArgs? ty ``threadExpr 3 | return false
      eqThread i' i <&&> eqReducible e' e
    | throwError "{tac}: no hypothesis threadExpr {i} _{indentExpr e}\n(the token of the thread)"
  let C := tyT.getAppArgs[tyT.getAppNumArgs - 2]!
  let some (bill, tyG) ← findSpatialHyp hyps fun ty => do
      let some #[i', _] := lastArgs? (← whnfR ty) ``Th.carriers 2 | return false
      eqThread i' i
    | throwError "{tac}: no hypothesis thCarriers {i} _ (the bill of the thread)"
  let G := (← whnfR tyG).getAppArgs.back!
  let some (gas, tyGas) ← findSpatialHyp hyps fun ty => do
      let some #[G', _, _, _] := lastArgs? ty ``Lantana.Budget.gas 4 | return false
      eqReducible G' G
    | throwError "{tac}: no hypothesis Budget.gas {G} _ _ _ (the gas of the bill of the thread)"
  return { token, bill, gas, ctx := C, bound := tyGas.getAppArgs.back! }

/-- A size above the code `code` as a measure, and a proof that it is below `bound`, which is `ℵ`
or a natural number.  The size is that of `code`, which is about to lose a node, or with
`after`, one more than that of `code`, which is the code after the step. -/
meta def sizeBelow (tac : String) (code bound : Expr) (after : Bool := false) :
    TacticM (Term × Term) := do
  let size := mkApp (mkConst ``Exp.size) (← closeCode code)
  let bound := (← instantiateMVars bound).consumeMData
  let large := bound.isConstOf ``Lantana.Measure.large
  let boundNat? := if bound.isAppOfArity ``Nat.cast 3 then some bound.appArg! else none
  unless large || boundNat?.isSome do
    throwError "{tac}: the size of the gas is not ℵ or a natural number:{indentExpr bound}"
  let unknown ← `(by first | size_lt_open | fail "the size of the code that is left is not \
    known to be smaller: a spec has to pay for it")
  match ← evalNatKernel? size with
  | some n =>
    let n' := if after then n + 1 else n
    let μ' ← `((($(Syntax.mkNumLit (toString n')) : Nat) : Measure))
    if large then return (μ', ← `(Measure.natCast_lt_large _))
    match ← evalNatKernel? boundNat?.get! with
    | some m =>
      unless n' < m do
        throwError "{tac}: the code that is left has the size {n}, which is not below \
          {if after then m - 1 else m}: a spec has to pay for it"
      return (μ', ← `(Measure.natCast_lt_natCast (by decide)))
    | none => return (μ', ← `(Measure.natCast_lt_natCast $unknown))
  | none =>
    let sizeStx ← Term.exprToSyntax size
    let μ' ← if after then `((($sizeStx + 1 : Nat) : Measure)) else `((($sizeStx : Nat) : Measure))
    if large then return (μ', ← `(Measure.natCast_lt_large _))
    return (μ', ← `(Measure.natCast_lt_natCast $unknown))

/-- The pure condition `φ` and the result `e'` of the one-step pure redex of `e`
(`PureExecCtx φ 1 e e'`). -/
meta def findPureStep? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let φ ← mkFreshExprMVar (mkSort .zero)
  let n ← mkFreshExprMVar (mkConst ``Nat)
  let e' ← mkFreshExprMVar (mkConst ``Exp)
  let some _ ← synthInstance? (mkAppN (mkConst ``PureExecCtx) #[φ, n, e, e']) | return none
  unless (← whnfD (← instantiateMVars n)).rawNatLit? == some 1 do return none
  return some (← instantiateMVars φ, ← instantiateMVars e')

/-- What a step finds in the main goal. -/
inductive GasView where
  /-- The goal is not an `lWP` of the proof mode. -/
  | notLwp
  /-- The expression is a value. -/
  | value
  /-- The expression `e` has no one-step pure redex. -/
  | noRedex (e : Expr)
  /-- A pure step to `e'` with the pure condition `φ`, and the hypotheses that pay for it. -/
  | step (φ e' : Expr) (hyps : GasHyps)

/-- The view of the main goal; with `eval`, an expression without redex is computed with
`lwp_expr_eval` first (once) if it has something to compute. -/
meta partial def gasView (tac : String) (eval : Bool := true) : TacticM GasView :=
    withMainContext do
  let some (ig, i, e) ← lwpGoal? (← getMainTarget) | return .notLwp
  if ← isValExp e then return .value
  match ← findPureStep? e with
  | some (φ, e') => return .step φ e' (← findGasHyps tac ig.hyps i e)
  | none =>
    if eval && needsEval e then
      let done ← try
          evalTactic (← `(tactic| lwp_expr_eval))
          pure true
        catch _ => pure false
      if done then return ← gasView tac (eval := false)
    return .noRedex e

/-- The hypotheses of the thread of the main goal, which is an `lWP`, and the code of the
thread. -/
meta def gasHypsOfGoal (tac : String) : TacticM (GasHyps × Expr) := withMainContext do
  let some (ig, i, e) ← lwpGoal? (← getMainTarget)
    | throwError "{tac}: the goal is not an lWP of the proof mode"
  let h ← findGasHyps tac ig.hyps i e
  return (h, ← localCode h.ctx e)

/-- One pure step to `e'` with the hypotheses `h`, paid by the gas. -/
meta def runGasStep (tac : String) (e' : Expr) (h : GasHyps)
    (with? : Option (TSyntax `ident × Term)) : TacticM Unit := withMainContext do
  let (μ', hlt) ← sizeBelow tac (← localCode h.ctx e') h.bound (after := true)
  let μ ← Term.exprToSyntax h.bound
  let (H, HG, HGas) := (mkIdent h.token, mkIdent h.bill, mkIdent h.gas)
  let stx ← match with? with
    | none =>
      `(tactic| (iapply tac_gas_step (μ' := $μ') (μ := $μ) ?hφ 0 $hlt $$ $H:ident $HG:ident
                   $HGas:ident
                 try case hφ => first | trivial | decide
                 iintro $HG:ident $HGas:ident - $H:ident
                 imodintro))
    | some (Hc, o) =>
      `(tactic| (iapply tac_gas_step (μ' := $μ') (μ := $μ) ?hφ $o $hlt $$ $H:ident $HG:ident
                   $HGas:ident
                 try case hφ => first | trivial | decide
                 iintro $HG:ident $HGas:ident $Hc:ident $H:ident
                 imodintro))
  try Term.withoutErrToSorry <| evalTactic stx
  catch ex => throwError "{tac}: the step with {H} {HG} {HGas} fails:{indentD ex.toMessageData}"

/-- The reason why the view `v` is not a step, as an error of the tactic `tac`. -/
meta def throwNoGasStep {α} (tac : String) : GasView → TacticM α
  | .notLwp => throwError "{tac}: the goal is not an lWP of the proof mode"
  | .value => throwError "{tac}: the expression is a value"
  | .noRedex e => throwError "{tac}: no one-step pure redex in{indentExpr e}"
  | .step φ _ _ => throwError "{tac}: the pure condition{indentExpr φ}\nis not proved by \
      trivial or decide"

/-- The steps of `gas_pures`, at most `bound`; the number of steps taken. -/
meta partial def gasPuresLoop (bound : Nat) (taken : Nat := 0) : TacticM Nat := do
  if taken ≥ bound then return taken
  let .step φ e' h ← gasView "gas_pures" | return taken
  unless ← provesPureCond φ do return taken
  runGasStep "gas_pures" e' h none
  if let some (_, _, e) ← withMainContext do lwpGoal? (← getMainTarget) then
    if needsEval e then
      try evalTactic (← `(tactic| lwp_expr_eval)) catch _ => pure ()
  gasPuresLoop bound (taken + 1)

/-- `gas_step`: one pure step, observing no witness, of the redex of the goal
`lWP e @ s; i; E {{ Φ }}`, paid by the gas `Budget.gas G w d μ` of the bill `thCarriers i G` of
the thread.  The size of the thread's code after the step, plus one, has to be below `μ`, and
becomes the size of the gas.  `gas_step with Hc : o` also gives `Hc : £ₒ o`. -/
syntax (name := gasStep) "gas_step" (" with " ident " : " term)? : tactic

elab_rules : tactic
  | `(tactic| gas_step) => do
    match ← gasView "gas_step" with
    | .step _ e' h => runGasStep "gas_step" e' h none
    | v => throwNoGasStep "gas_step" v
  | `(tactic| gas_step with $Hc:ident : $o) => do
    match ← gasView "gas_step" with
    | .step _ e' h => runGasStep "gas_step" e' h (some (Hc, o))
    | v => throwNoGasStep "gas_step" v

/-- `gas_pures`: `gas_step` repeated, with `lwp_expr_eval` between steps, until the expression is
a value, has no one-step pure redex, or has one whose pure condition `trivial` and `decide` do
not prove; it fails if no step is taken. -/
syntax (name := gasPures) "gas_pures" : tactic

elab_rules : tactic
  | `(tactic| gas_pures) => do
    if (← gasPuresLoop 10000) == 0 then throwNoGasStep "gas_pures" (← gasView "gas_pures")

/-- `gas_fuel HF`: the gas of the thread of the goal gives `HF : Obl.fuels G 1`, the fuel of one
step, for a step rule that is applied by hand.  The size of the thread's code has to be below
the size of the gas, and becomes the size of the gas. -/
syntax (name := gasFuel) "gas_fuel " colGt ident : tactic

elab_rules : tactic
  | `(tactic| gas_fuel $HF:ident) => withMainContext do
    let (h, code) ← gasHypsOfGoal "gas_fuel"
    let (μ', hlt) ← sizeBelow "gas_fuel" code h.bound
    let μ ← Term.exprToSyntax h.bound
    let HGas := mkIdent h.gas
    evalTactic (← `(tactic|
      imod Budget.gas_step (μ' := $μ') (μ := $μ) $hlt $$ $HGas:ident with
        ⟨$HGas:ident, $HF:ident⟩))

/-- `gas_unit HB`: the gas of the thread of the goal gives `HB : Budget.unit G w d`, the unit of
one call.  `gas_unit HB : d'` gives the unit of the depth `d'`, which is at or below the depth
of the gas. -/
syntax (name := gasUnit) "gas_unit " colGt ident (" : " term)? : tactic

elab_rules : tactic
  | `(tactic| gas_unit $HB:ident) => withMainContext do
    let (h, code) ← gasHypsOfGoal "gas_unit"
    let (μ', hlt) ← sizeBelow "gas_unit" code h.bound
    let μ ← Term.exprToSyntax h.bound
    let HGas := mkIdent h.gas
    evalTactic (← `(tactic|
      imod Budget.gas_take (μ' := $μ') (μ := $μ) $hlt $$ $HGas:ident with
        ⟨$HGas:ident, $HB:ident⟩))
  | `(tactic| gas_unit $HB:ident : $d') => withMainContext do
    let (h, code) ← gasHypsOfGoal "gas_unit"
    let (μ', hlt) ← sizeBelow "gas_unit" code h.bound
    let μ ← Term.exprToSyntax h.bound
    let HGas := mkIdent h.gas
    let hd ← `(by first | depth_le | fail "gas_unit: the depth of the call is not known to be at \
      or below the depth of the gas: the depth of the function has to list it")
    evalTactic (← `(tactic|
      imod Budget.gas_call (μ' := $μ') (μ := $μ) (d' := $d') $hlt Ordinals.Ordinal.le_rfl
        $hd $$ $HGas:ident with ⟨$HGas:ident, $HB:ident⟩))

end GasStep

end Lantana.HeapLang

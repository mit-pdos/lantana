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
step, the fuel of a step rule or the unit of a call is taken from the gas `Budget.gas G L d μ`
of the thread's bill, whose size `μ` stays above the size of the thread's code.  An insertion
or a union is also paid by one gas for each part, and `S.erase k` or `S \ K` by the gases of
`S`.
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
    {G : OblIds} {L : Layer} {d : Depth} {μ' μ : Measure} (h : μ' < μ)
    (Φ : Val → IProp GF) :
    threadExpr i C e ⊢ thCarriers i G -∗ Budget.gas G L d μ -∗
      (thCarriers i G -∗ Budget.gas G L d μ' -∗ £ₒ o -∗ threadExpr i C e' -∗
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

/-- A gas `Budget.gas A L d μ` of the context: its name, layer, depth and size. -/
structure GasPart where
  name : Name
  layer : Expr
  depth : Expr
  bound : Expr

/-- How gases of the context pay a bill: one gas for the whole of it, the gases of the two parts
of an insertion or a union, or the gases of a bill that has lost the obligation `k` or the
obligations `K`. -/
inductive GasCover where
  | part (p : GasPart)
  | insert (ck cS : GasCover)
  | union (cS cT : GasCover)
  | erase (k : Expr) (c : GasCover)
  | diff (K : Expr) (c : GasCover)

/-- The gases of a cover. -/
meta def GasCover.parts : GasCover → Array GasPart
  | .part p => #[p]
  | .insert a b | .union a b => a.parts ++ b.parts
  | .erase _ c | .diff _ c => c.parts

/-- What a step takes from the context: the token, the bill and the gases that pay it, with the
context `C` of the token. -/
structure GasHyps where
  token : Name
  bill : Name
  cover : GasCover
  ctx : Expr

/-- The thread ids `i` and `j` are equal by definition: a rule may state the thread of a fair
choice, which is a number only after its instance is unfolded. -/
meta def eqThread (i j : Expr) : MetaM Bool :=
  withNewMCtxDepth <| isDefEq i j

/-- The gas of the context whose bill is `G`. -/
meta def findGasPart? {u : Level} {prop bi e₀ : Expr} (hyps : @Hyps u prop bi e₀) (G : Expr) :
    MetaM (Option GasPart) := do
  let some (name, ty) ← findSpatialHyp hyps fun ty => do
      let some #[G', _, _, _] := lastArgs? ty ``Lantana.Budget.gas 4 | return false
      eqReducible G' G
    | return none
  let args := ty.getAppArgs
  return some { name, layer := args[args.size - 3]!, depth := args[args.size - 2]!,
                bound := args.back! }

/-- The gases of the context that pay the bill `G`: one gas of `G`, the gases of the parts of an
insertion or a union, or the gases of `S` for `S.erase k` and `S \ K`. -/
meta partial def findGasCover? {u : Level} {prop bi e₀ : Expr} (hyps : @Hyps u prop bi e₀)
    (G : Expr) : MetaM (Option GasCover) := do
  if let some p ← findGasPart? hyps G then return some (.part p)
  let G := (← instantiateMVars G).consumeMData
  let ins (k S : Expr) : MetaM (Option GasCover) := do
    let single ← mkAppOptM ``Singleton.singleton #[none, some (← inferType G), none, some k]
    let some pk ← findGasPart? hyps single | return none
    let some cS ← findGasCover? hyps S | return none
    return some (.insert (.part pk) cS)
  match_expr G with
  | Insert.insert _ _ _ k S => ins k S
  | Std.ExtTreeSet.insert _ _ _ S k => ins k S
  | Union.union _ _ S T =>
    let some cS ← findGasCover? hyps S | return none
    let some cT ← findGasCover? hyps T | return none
    return some (.union cS cT)
  | Std.ExtTreeSet.erase _ _ _ S k =>
    let some c ← findGasCover? hyps S | return none
    return some (.erase k c)
  | SDiff.sdiff _ _ S K =>
    let some c ← findGasCover? hyps S | return none
    return some (.diff K c)
  | _ => return none

/-- The token `threadExpr i C e` of the thread `i` with the expression `e`, the bill
`thCarriers i G` and the gases that pay it. -/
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
  let some cover ← findGasCover? hyps G
    | throwError "{tac}: no gas of the bill{indentExpr G}\nof the thread: a hypothesis \
        Budget.gas G _ _ _ for it, one for each part of an insertion or a union, or those of S \
        for S.erase k or S \\ K"
  return { token, bill, cover, ctx := C }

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

/-- What a tactic does with the gases of a cover: `take p μ' μ hlt H` is the tactic that takes `H`
from the gas `p`, which stays the gas of the size `μ'` with `hlt : μ' < μ`, and the four rules
join what the parts gave. -/
structure CoverRules where
  take : GasPart → Term → Term → Term → Ident → TacticM (TSyntax `tactic)
  insert : Term
  union : Term
  erase : Term → TacticM Term
  diff : Term → TacticM Term

/-- Takes from each gas of the cover `c` and joins what they gave as the hypothesis `out`.  The
sizes are compared with that of `code`, as in `sizeBelow`. -/
meta partial def takeCover (tac : String) (r : CoverRules) (code : Expr) (after : Bool)
    (c : GasCover) (out : Ident) : TacticM Unit := withMainContext do
  let sub (s : String) : Ident := mkIdent (Name.mkSimple (out.getId.toString ++ "✝" ++ s))
  match c with
  | .part p =>
    let (μ', hlt) ← sizeBelow tac code p.bound (after := after)
    let μ ← Term.exprToSyntax p.bound
    evalTactic (← r.take p μ' μ hlt out)
  | .insert ck cS =>
    takeCover tac r code after ck (sub "k")
    takeCover tac r code after cS (sub "s")
    evalTactic (← `(tactic| ihave $out:ident :=
      $(r.insert):term $$ $(sub "k"):ident $(sub "s"):ident))
  | .union cS cT =>
    takeCover tac r code after cS (sub "s")
    takeCover tac r code after cT (sub "t")
    evalTactic (← `(tactic| ihave $out:ident :=
      $(r.union):term $$ $(sub "s"):ident $(sub "t"):ident))
  | .erase k c =>
    takeCover tac r code after c (sub "e")
    let rule ← r.erase (← Term.exprToSyntax k)
    evalTactic (← `(tactic| ihave $out:ident := $rule:term $$ $(sub "e"):ident))
  | .diff K c =>
    takeCover tac r code after c (sub "d")
    let rule ← r.diff (← Term.exprToSyntax K)
    evalTactic (← `(tactic| ihave $out:ident := $rule:term $$ $(sub "d"):ident))

/-- The fuel of one step from each gas. -/
meta def fuelRules : TacticM CoverRules := do
  return {
    take := fun p μ' μ hlt H => do
      let HGas := mkIdent p.name
      `(tactic| imod Budget.gas_step (μ' := $μ') (μ := $μ) $hlt $$ $HGas:ident with
          ⟨$HGas:ident, $H:ident⟩)
    insert := ← `(Obl.fuels_singleton_insert _ _ _)
    union := ← `(Obl.fuels_union _ _ _)
    erase := fun k => `(Obl.fuels_erase $k _ _)
    diff := fun K => `(Obl.fuels_diff $K _ _) }

/-- The unit of the depth `d'` in fuel of the layer `L'` from each gas. -/
meta def unitRules (d' L' : Term) : TacticM CoverRules := do
  let hd ← `(by first | depth_le | fail "gas_unit: the depth of the call is not known to be at \
    or below the depth of the gas: the depth of the function has to list it")
  let hL ← `(by first | layer_le | fail "gas_unit: the layer of the unit is not known to be at \
    or below the layer of the gas")
  return {
    take := fun p μ' μ hlt H => do
      let HGas := mkIdent p.name
      `(tactic| imod Budget.gas_call (μ' := $μ') (μ := $μ) (d' := $d') (L' := $L') $hlt $hL $hd
          $$ $HGas:ident with ⟨$HGas:ident, $H:ident⟩)
    insert := ← `(Budget.unit_insert _ _ _)
    union := ← `(Budget.unit_union _ _ _)
    erase := fun k => `(Budget.unit_erase $k _)
    diff := fun K => `(Budget.unit_diff $K _) }

/-- One pure step to `e'` with the hypotheses `h`, paid by the gases. -/
meta def runGasStep (tac : String) (e' : Expr) (h : GasHyps)
    (with? : Option (TSyntax `ident × Term)) : TacticM Unit := withMainContext do
  let code ← localCode h.ctx e'
  let (H, HG) := (mkIdent h.token, mkIdent h.bill)
  let o ← match with? with
    | none => `(0)
    | some (_, o) => pure o
  match h.cover with
  | .part p =>
    let (μ', hlt) ← sizeBelow tac code p.bound (after := true)
    let μ ← Term.exprToSyntax p.bound
    let HGas := mkIdent p.name
    let intro ← match with? with
      | none => `(tactic| iintro $HG:ident $HGas:ident - $H:ident)
      | some (Hc, _) => `(tactic| iintro $HG:ident $HGas:ident $Hc:ident $H:ident)
    let stx ← `(tactic| (iapply tac_gas_step (μ' := $μ') (μ := $μ) ?hφ $o $hlt $$ $H:ident
                           $HG:ident $HGas:ident
                         try case hφ => first | trivial | decide
                         $intro:tactic
                         imodintro))
    try Term.withoutErrToSorry <| evalTactic stx
    catch ex =>
      throwError "{tac}: the step with {H} {HG} {HGas} fails:{indentD ex.toMessageData}"
  | c =>
    let HF := mkIdent (Name.mkSimple "gas✝")
    takeCover tac (← fuelRules) code true c HF
    let intro ← match with? with
      | none => `(tactic| iintro $HG:ident - - $H:ident)
      | some (Hc, _) => `(tactic| iintro $HG:ident - $Hc:ident $H:ident)
    let stx ← `(tactic| (iapply tac_lwp_step (m := 0) ?hφ $o _ $$ $H:ident $HG:ident $HF:ident
                         try case hφ => first | trivial | decide
                         $intro:tactic
                         imodintro))
    try Term.withoutErrToSorry <| evalTactic stx
    catch ex => throwError "{tac}: the step with {H} {HG} fails:{indentD ex.toMessageData}"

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
`lWP e @ s; i; E {{ Φ }}`, paid by the gas `Budget.gas G L d μ` of the bill `thCarriers i G` of
the thread, by one gas for each part of an insertion or a union, or by the gases of `S` for
`S.erase k` or `S \ K`.  The size of the thread's code after the step, plus one, has to be below
`μ`, and becomes the size of the gas.  `gas_step with Hc : o` also gives `Hc : £ₒ o`. -/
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

/-- `gas_fuel HF`: the gases of the thread of the goal give `HF : Obl.fuels G 1`, the fuel of one
step, for a step rule that is applied by hand.  The size of the thread's code has to be below
the size of each gas, and becomes its size. -/
syntax (name := gasFuel) "gas_fuel " colGt ident : tactic

elab_rules : tactic
  | `(tactic| gas_fuel $HF:ident) => withMainContext do
    let (h, code) ← gasHypsOfGoal "gas_fuel"
    takeCover "gas_fuel" (← fuelRules) code false h.cover HF

/-- `gas_unit HB`: the gas of the thread of the goal gives `HB : Budget.unit G L d`, the unit of
one call.  `gas_unit HB : d'` gives the unit of the depth `d'`, which is at or below the depth
of the gas, and `gas_unit HB : d' at L'` gives it in fuel of the layer `L'`, which is at or
below the layer of the gas.  With several gases, the depth and the layer have to be at or below
those of each gas, and are given unless the gases agree on them. -/
syntax (name := gasUnit) "gas_unit " colGt ident (" : " term)? (" at " term)? : tactic

elab_rules : tactic
  | `(tactic| gas_unit $HB:ident $[: $d'?]? $[at $L'?]?) => withMainContext do
    let (h, code) ← gasHypsOfGoal "gas_unit"
    match h.cover, d'?, L'? with
    | .part p, none, none =>
      let (μ', hlt) ← sizeBelow "gas_unit" code p.bound
      let μ ← Term.exprToSyntax p.bound
      let HGas := mkIdent p.name
      evalTactic (← `(tactic|
        imod Budget.gas_take (μ' := $μ') (μ := $μ) $hlt $$ $HGas:ident with
          ⟨$HGas:ident, $HB:ident⟩))
    | c, _, _ =>
      let some first := c.parts[0]? | throwError "gas_unit: no gas of the bill"
      let d' ← match d'? with
        | some d' => pure d'
        | none =>
          unless ← c.parts.allM fun p => eqReducible p.depth first.depth do
            throwError "gas_unit: the gases of the bill are of different depths: give the depth \
              of the unit (gas_unit HB : d')"
          Term.exprToSyntax first.depth
      let L' ← match L'? with
        | some L' => pure L'
        | none =>
          unless ← c.parts.allM fun p => eqReducible p.layer first.layer do
            throwError "gas_unit: the gases of the bill are at different layers: give the layer \
              of the unit (gas_unit HB : d' at L')"
          Term.exprToSyntax first.layer
      takeCover "gas_unit" (← unitRules d' L') code false c HB

end GasStep

end Lantana.HeapLang

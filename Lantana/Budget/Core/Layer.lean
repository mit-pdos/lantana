/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Prelude.Ordinal

/-! # Comparisons of layers

The tactics `layer_lt` and `layer_le` prove the comparisons of fuel layers that the rules of
funds ask: a hypothesis, two layers written with numerals and `succ`, a numeral and `ω`, a
successor, and a chain of these through hypotheses.
See `docs/budget.md`, §2. -/

public section

namespace Lantana

open Lean Meta in
/-- The number that a layer written with numerals, `succ` and abbreviations stands for. -/
meta partial def layerNat? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  match_expr e with
  | Ordinals.Ordinal.succ a => return (← layerNat? a).map (· + 1)
  | Ordinals.Ordinal.ofNat n => return n.nat?
  | OfNat.ofNat _ n _ => return n.rawNatLit?
  | _ =>
    match ← withReducible (unfoldDefinition? e) with
    | some e' => layerNat? e'
    | none => return none

open Lean Meta in
/-- Whether a layer is written as a successor, up to abbreviations. -/
meta partial def layerIsSucc (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  match_expr e with
  | Ordinals.Ordinal.succ _ => return true
  | OfNat.ofNat _ _ _ => return false
  | _ =>
    match ← withReducible (unfoldDefinition? e) with
    | some e' => layerIsSucc e'
    | none => return false

open Lean Elab Tactic Meta in
/-- Proves the main goal, a comparison `a < b` or `a ≤ b` of layers. Two layers that stand for
numbers are compared as numbers. Otherwise the proof goes down a successor or through a
hypothesis on `b`, at most `fuel` times. -/
meta partial def layerCmp (tac : String) (fuel : Nat) : TacticM Unit := withMainContext do
  if ← tryTactic (evalTactic (← `(tactic| assumption))) then return
  let t ← instantiateMVars (← getMainTarget)
  let (strict, a, b) ← match_expr t with
    | LT.lt _ _ a b => pure (true, a, b)
    | LE.le _ _ a b => pure (false, a, b)
    | _ => throwError "{tac}: the goal is not a comparison of layers"
  if strict && (a.getAppFn.isMVar || b.getAppFn.isMVar) then
    throwError "{tac}: a layer of the comparison{indentExpr t}\nis not known yet: give the \
      layer to the rule that asks the comparison"
  if let (some m, some n) := (← layerNat? a, ← layerNat? b) then
    unless (if strict then m < n else m ≤ n) do
      throwError "{tac}: the layer {m} is not {if strict then "below" else "at or below"} \
        the layer {n}"
    let rule := mkIdent (if strict then ``Ordinals.Ordinal.ofNat_lt_ofNat_iff
      else ``Ordinals.Ordinal.ofNat_le_ofNat_iff)
    evalTactic (← `(tactic| exact ($rule (m := $(quote m)) (n := $(quote n))).mpr (by decide)))
    return
  let fail : TacticM Unit :=
    throwError "{tac}: the layer{indentExpr a}\nis not known to be \
      {if strict then "below" else "at or below"} the layer{indentExpr b}"
  if fuel = 0 then fail
  let direct ← if strict then
      `(tactic| exact Ordinals.Ordinal.ofNat_lt_omega _)
    else
      `(tactic| first
        | exact Ordinals.Ordinal.le_rfl
        | exact Ordinals.Ordinal.zero_le _
        | exact Ordinals.Ordinal.le_of_lt (Ordinals.Ordinal.ofNat_lt_omega _))
  if ← tryTactic (evalTactic direct) then return
  let step (rule : TSyntax `tactic) : TacticM Bool := do
    let s ← saveState
    try
      evalTactic rule
      layerCmp tac (fuel - 1)
      return true
    catch _ =>
      s.restore
      return false
  if ← layerIsSucc b then
    let rule ← if strict then `(tactic| refine Ordinals.Ordinal.lt_succ_iff.mpr ?_)
      else `(tactic| refine Ordinals.Ordinal.le_trans ?_ (Ordinals.Ordinal.le_succ _))
    if ← step rule then return
  if !strict && (← layerIsSucc a) then
    if ← step (← `(tactic| refine Ordinals.Ordinal.succ_le_of_lt ?_)) then return
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let some (hstrict, c, b') ← (match_expr ty with
        | LT.lt _ _ c b' => pure (some (true, c, b'))
        | LE.le _ _ c b' => pure (some (false, c, b'))
        | _ => pure none) | continue
    unless ← withReducible (isDefEq b' b) do continue
    let s ← saveState
    try
      let g ← getMainGoal
      let sub ← mkFreshExprSyntheticOpaqueMVar
        (← mkAppM (if strict && !hstrict then ``LT.lt else ``LE.le) #[a, c])
      let h := decl.toExpr
      let pf ← match strict, hstrict with
        | true, true => mkAppM ``Ordinals.Ordinal.lt_of_le_of_lt #[sub, h]
        | true, false => mkAppM ``Ordinals.Ordinal.lt_of_lt_of_le #[sub, h]
        | false, true => do
          mkAppM ``Ordinals.Ordinal.le_of_lt
            #[← mkAppM ``Ordinals.Ordinal.lt_of_le_of_lt #[sub, h]]
        | false, false => mkAppM ``Ordinals.Ordinal.le_trans #[sub, h]
      g.assign pf
      replaceMainGoal [sub.mvarId!]
      layerCmp tac (fuel - 1)
      return
    catch _ => s.restore
  fail

open Lean Elab Tactic in
/-- `layer_lt` proves `ℓ < ℓ'` for layers: from a hypothesis, for two layers written with
numerals and `succ`, for a numeral and `ω`, below a successor, or through hypotheses on `ℓ'`.
It fails when a layer is not known yet and no hypothesis is the comparison. -/
elab "layer_lt" : tactic => withoutRecover (layerCmp "layer_lt" 8)

open Lean Elab Tactic in
/-- `layer_le` proves `ℓ ≤ ℓ'` for layers, in the cases of `layer_lt` and for equal layers. -/
elab "layer_le" : tactic => withoutRecover (layerCmp "layer_le" 8)

end Lantana

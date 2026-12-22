/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach.Rules

/-! # Tests of the rules of ToyMach with units

The boundary that the gas refuses, a boundary paid from a unit of any depth and one at the empty
bill, and obligations made with a unit, at a variable base, bound and decoder.
See `docs/budget.md`, §10. -/

@[expose] public noncomputable section

namespace LantanaTest.Budget.ToyMach.Rules

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.ToyMach
open Ordinals (Ordinal)
open scoped Lantana.Measure

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [Model.ModelIn Idx B]
  [ToyIn B] [TraceIn Expr State Event B] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val}

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {c : Idx → Nat} {D : OblIds}
  {L : Layer}

/- The jump back of the loop raises the rank: the gas of the lap does not pay for it. -/
/--
error: rank_lt: the rank of the label is not below the rank of the gas:
a wait or a unit has to pay for this boundary
B : Type 2
inst✝⁵ : UCMRA B
GF : Type 3 → Type 3
inst✝⁴ : (X : Type 3) → UCMRA (GF X)
inst✝³ : Model.ModelIn Idx B
inst✝² : ToyIn B
inst✝¹ : TraceIn Expr State Event B
U : Type 3 → Type 3
inst✝ : InvIn GF U
β : Bound Ordinal
d : NoStepIndex.Label Ordinal B GF U → iProp B GF
J : LCallSpec B GF Expr Val
γs : EraNames
g : Nat
h : HartId
i : ThreadId
c : Idx → Nat
D : OblIds
L : Layer
δ : Depth
⊢ ↑(Budgeted.boundaries Label.spinAgain) < ↑(Budgeted.boundaries Label.spinLoad)
-/
#guard_msgs (whitespace := lax) in
example (δ : Depth) :
    Budget.gas D L δ (Budgeted.boundaries .spinLoad) ⊢@{iProp B GF}
      wpHartAt β d J γs g h i c D (code .spinAgain) -∗
      wpHartAt β d J γs g h i c D (.jump .spinAgain) := by
  iintro HG K
  iapply Budgeted.wpHartAt_jump_gas (by rank_lt) $$ HG
  iintro -
  iexact K

/-- A unit of any depth pays a boundary. -/
example (δ : Depth) (l : Label) :
    Budget.unit D L δ ⊢@{iProp B GF} wpHartAt β d J γs g h i c D (code l) -∗
      wpHartAt β d J γs g h i c D (.jump l) := by
  iintro HU K
  iapply wpThreadAt_fupd
  imod Budget.pay Budgeted.instructionCost (Budgeted.instructionCost_below δ) $$ HU with HP
  imodintro
  iapply Budgeted.wpHartAt_jump_paid $$ HP K

/-- A boundary at the empty bill costs nothing. -/
example (l : Label) :
    ⊢@{iProp B GF} wpHartAt β d J γs g h i c ∅ (code l) -∗
      wpHartAt β d J γs g h i c ∅ (.jump l) := by
  iintro K
  iapply Budgeted.wpHartAt_jump_paid (L := 0) $$ [] K
  iapply Budget.paid_empty

/-- An obligation made with the unit of a depth as its paid cost. -/
example {j : ThreadId} {K : OblIds} {E : NSet Name} (ℓ : Layer) (δ : Depth) :
    billIs j D ⊢@{iProp B GF} thKids j K -∗ mupd β d E E iprop(∃ k, billIs j (D.insert k) ∗
      Budget.unit {k} ℓ δ) := by
  iintro Hb Hk
  imod Budgeted.billIs_insert_new (E := E) ℓ (.call δ) $$ Hb Hk
    with ⟨%k, -, Hb, -, -, -, -, -, HU⟩
  imodintro
  iexists k
  iframe Hb
  iapply (Budget.paid_call δ).1 $$ HU

/-- An obligation made under a hart joins its bill with a unit of a depth of the caller's
choice. -/
example {K : OblIds} {ℓ : Layer} {m : Prog} (δ : Depth) :
    thKids i K ⊢@{iProp B GF}
      (∀ k, thKids i (K.insert k) -∗ Budget.unit {k} ℓ δ -∗
        wpHartAt β d J γs g h i c (D.insert k) m) -∗
      wpHartAt β d J γs g h i c D m := by
  iintro Hk Hw
  iapply wpThreadAt_bill
  iintro Hb
  imod Budgeted.billIs_insert_new ℓ (.call δ) $$ Hb Hk with ⟨%k, -, Hb, Hk, -, -, -, -, HU⟩
  imodintro
  iexists _
  iframe Hb
  iapply Hw $$ Hk
  iapply (Budget.paid_call δ).1 $$ HU

end LantanaTest.Budget.ToyMach.Rules

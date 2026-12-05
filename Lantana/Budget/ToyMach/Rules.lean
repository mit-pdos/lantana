/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.Core
public import Lantana.ToyMach.RulesAt

/-! # ToyMach with units: the rules

`instr` is the cost of one instruction of a hart, which a unit of any depth pays (`paid_instr`).
`rank` ranks a label by its place in its block, and a boundary takes one instruction from the gas
of the block (`wpHartAt_jump_gas`, by the tactic `gas_jump`) or one that is paid
(`wpHartAt_jump_paid`).
The device's rules take a paid `.large`.  `bill_obl_new_paid` makes an obligation with a cost
paid at its own layer.
See `docs/budget.md`, §10. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach.Budgeted

open Iris Iris.BI Iris.ProofMode Ordinals
open scoped Lantana.Measure Ordinals.Ordinal

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {c : Idx → Nat} {B : OblIds}
  {L : Layer} {d : Depth}

/-! ## The cost of an instruction -/

/-- The cost of one instruction of a hart: what its boundary takes for each obligation of the
bill. -/
def instr : Budget.Cost := .seq (.loop (.wait (.steps 1))) (.wait (.steps 1))

/-- An instruction calls nothing, so a unit of any depth pays it. -/
theorem instr_below (d : Depth) : instr.Below d := ⟨trivial, trivial⟩

/-- The measure of an instruction is at least a hart's large unit. -/
theorem hartLarge_le_instr : hartLarge ≤ instr.measure := fun ℓ => by
  change Measure.rep ℓ ℵ ≤
    Measure.rep ℓ ((((1 : Nat) : Measure) * ▽ + ((1 : Nat) : Measure)) * ℵ +
      (((1 : Nat) : Measure) * ▽ + ((1 : Nat) : Measure)))
  rw [Measure.rep_add, Measure.rep_mul]
  have h1 : (1 : Fuel) ≤
      Measure.rep ℓ (((1 : Nat) : Measure) * ▽ + ((1 : Nat) : Measure)) := by
    rw [Measure.rep_add, Measure.rep_nat]
    exact Ordinal.le_nadd_self _ _
  have h := Ordinal.jmul_le_jmul h1 (Ordinal.le_rfl (a := Measure.rep ℓ ℵ))
  rw [Ordinal.one_jmul] at h
  exact Ordinal.le_trans h (Ordinal.le_self_nadd _ _)

omit [TemporalGS Expr State Event GF] [ToyGS GF] [TemporalInterp Expr State Event GF] in
/-- A paid instruction is a hart's large unit of each obligation of the bill. -/
theorem paid_instr : Budget.paid (GF := GF) B L instr ⊢ |==> Obl.fuels B hartLarge :=
  (Budget.fund_mono hartLarge_le_instr).trans (BIUpdate.mono (Budget.fund_fuels _))

/-! ## The rank of a label -/

/-- The rank of a label: the boundaries from its code to the end of its block.  A jump inside a
block lowers the rank, and the jump back of a loop raises it. -/
def rank : Label → Nat
  | .send1 => 3
  | .send2 => 2
  | .storeFlag => 1
  | .stop => 0
  | .spinAgain => 4
  | .spin => 3
  | .spinLoad => 2
  | .spinExit => 1

/-- `rank_lt` proves that the rank of a label is below `ℵ` or below the rank of another label. -/
macro "rank_lt" : tactic =>
  `(tactic| first
    | exact Measure.natCast_lt_large _
    | exact Measure.natCast_lt_natCast (by decide)
    | fail "rank_lt: the rank of the label is not below the rank of the gas: \
        a wait or a unit has to pay for this boundary")

/-! ## The boundary -/

/-- **A boundary**, paid: `jump l` takes one paid instruction, and the hart continues with the
code at `l`. -/
theorem wpHartAt_jump_paid {l : Label} :
    Budget.paid B L instr ⊢@{IProp GF} ▷ (£ 1 -∗ wpHartAt γs g h i c B (code l)) -∗
      wpHartAt γs g h i c B (.jump l) := by
  iintro HP K
  iapply wpHartAt_fupd
  imod paid_instr $$ HP with Hf
  imodintro
  iapply wpHartAt_jump $$ Hf K

/-- **A boundary**, from the gas of a block: `jump l` takes one instruction from the gas, which
stays the gas of the code at `l`. -/
theorem wpHartAt_jump_gas {l : Label} {μ : Measure} (hl : (rank l : Measure) < μ) :
    Budget.gas B L d μ ⊢@{IProp GF}
      ▷ (£ 1 -∗ Budget.gas B L d (rank l) -∗ wpHartAt γs g h i c B (code l)) -∗
      wpHartAt γs g h i c B (.jump l) := by
  iintro HG K
  iapply wpHartAt_fupd
  imod Budget.gas_pay hl instr (instr_below d) $$ HG with ⟨HG, HP⟩
  imodintro
  iapply wpHartAt_jump_paid $$ HP
  inext
  iintro Hcr
  iapply K $$ Hcr HG

/-- `gas_jump HG`: the boundary `jump l` of the goal takes one instruction from the gas `HG`,
whose rank becomes the rank of `l`; after the later the goal is the code at `l`, unfolded.  It
fails when the rank of `l` is not below the rank of the gas. -/
macro "gas_jump " colGt h:ident : tactic =>
  `(tactic| (
    iapply wpHartAt_jump_gas (by rank_lt) $$ $h:ident
    inext
    iintro - $h:ident
    simp only [code]))

/-! ## The device -/

/-- **The device's loop head with a fairness witness** of `arm i`, allocated at its count `e`,
with a paid `.large`: the device takes its pop arm, with one more grant of `arm i`; or it stays
at its loop head, and the witness gets a credit. -/
theorem wpDevAt_top_wit_acc {e : Nat} {kw : FairWitId} (he : c (.arm i) = e) :
    Fair.wit kw (.arm i) e ⊢@{IProp GF} Budget.paid B L .large -∗
      (|={⊤,∅}=> ▷ ((£ 1 ={∅,⊤}=∗ wpDevAt γs g i (addGrant (.arm i) c) B .pop) ∧
        (£ 1 -∗ Fair.cred kw 1 ={∅,⊤}=∗ wpDevAt γs g i c B .top))) -∗
      wpDevAt γs g i c B .top := by
  iintro #Hw HP H
  iapply ToyMach.wpDevAt_top_wit_acc he $$ Hw [HP]
  · iapply Budget.paid_large $$ HP
  imod H with H
  imodintro
  inext
  isplit
  · iintro Hcr -
    icases H with ⟨H, -⟩
    iapply H $$ Hcr
  · icases H with ⟨-, H⟩
    iexact H

/-- **The device's pop arm**, with a paid `.large` and the queue, the era's bytes and the events
supplied under an update that may open invariants; the step keeps the counts. -/
theorem wpDevAt_pop_acc :
    Budget.paid B L .large ⊢@{IProp GF}
      (|={⊤,∅}=> ▷ ∃ q bs es, queueVar γs q ∗ outVar γs bs ∗ eventsVar es ∗
        (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ £ 1 -∗ queueVar γs q.tail -∗
          outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) ={∅,⊤}=∗
            wpDevAt γs g i c B .top)) -∗
      wpDevAt γs g i c B .pop := by
  iintro HP H
  iapply ToyMach.wpDevAt_pop_acc $$ [HP] H
  iapply Budget.paid_large $$ HP

/-- **The device's pop arm, with a model update after the step**, with a paid `.large`: after
the step the caller, given the half of the record of the bill, proves the loop head at a bill of
its choice in a model update. -/
theorem wpDevAt_pop_acc_mupd :
    Budget.paid B L .large ⊢@{IProp GF}
      (|={⊤,∅}=> eraOver g ∨ ▷ ∃ q bs es, queueVar γs q ∗ outVar γs bs ∗ eventsVar es ∗
        (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ £ 1 -∗ queueVar γs q.tail -∗
          outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) -∗ billIs i B -∗
          |={∅,⊤}=>m ∃ B', billIs i B' ∗ wpDevAt γs g i c B' .top)) -∗
      wpDevAt γs g i c B .pop := by
  iintro HP H
  iapply ToyMach.wpDevAt_pop_acc_mupd $$ [HP] H
  iapply Budget.paid_large $$ HP

/-! ## The ledger's operations -/

/-- **An obligation made under thread `j`**, at the layer `ℓ`, joins `j`'s bill: it carries a
seed, for the one who gets it, and the cost `κ` paid at its own layer, for the one who makes
it. -/
theorem bill_obl_new_paid {j : ThreadId} {K : OblIds} {E : CoPset} (ℓ : Layer)
    (κ : Budget.Cost) :
    billIs j B ⊢@{IProp GF} thKids j K -∗ |={E}=>m ∃ k, ⌜k ∉ K⌝ ∗ billIs j (B.insert k) ∗
      thKids j (K.insert k) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ∗ Wit.layer k ℓ ∗
      Budget.seed {k} ℓ ∗ Budget.paid {k} ℓ κ := by
  iintro Hb Hk
  imod bill_obl_new (E := E) ℓ (κ.measure + 1) $$ Hb Hk with ⟨%k, %hk, Hb, Hk, Hkk, Ha, Hw, Hf⟩
  icases (Obl.fuel_add k ℓ _ _).mp $$ Hf with ⟨Hκ, H1⟩
  imodintro
  iexists k
  iframe Hb Hk Hkk Ha Hw
  isplitr
  · ipureintro
    exact hk
  isplitl [H1]
  · iapply (Budget.seed_singleton k ℓ).2 $$ H1
  · iapply (Budget.paid_singleton k κ).2 $$ Hκ

end Lantana.ToyMach.Budgeted

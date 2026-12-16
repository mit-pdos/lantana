/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.Core
public import Lantana.ToyMach.RulesAt

/-! # ToyMach with units: the rules

`instr` is the cost of one instruction of a hart, which a unit of any depth pays (`instr_below`);
a paid instruction gives a hart's large unit (`paid_instr`).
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

variable {Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _}
  [LogicG PROP GS Nm K] [DecGS PROP K] [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS]
  [ToyGS_gen GS] [TemporalInterp_gen Expr State Event PROP] {rh gh : lwp.Hyp_gen Expr Val PROP}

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
  change Measure.rep ℓ ((1 + 1 * ▽) * ℵ + (1 + 1 * ▽)) ≤
    Measure.rep ℓ ((((1 : Nat) : Measure) * ▽ + ((1 : Nat) : Measure)) * ℵ +
      (((1 : Nat) : Measure) * ▽ + ((1 : Nat) : Measure)))
  simp only [Measure.rep_add, Measure.rep_mul, Measure.rep_ofNat, Measure.rep_nat]
  rw [Ordinal.nadd_comm (1 : Fuel)]
  exact Ordinal.le_rfl

omit [DecGS PROP K] [TemporalGS_gen Expr State Event Lv GS] [ToyGS_gen GS]
  [TemporalInterp_gen Expr State Event PROP] in
/-- A paid instruction is a hart's large unit of each obligation of the bill. -/
theorem paid_instr : Budget.paid (PROP := PROP) B L instr ⊢ |==> Obl.fuels B hartLarge :=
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
    Budget.paid B L instr ⊢@{PROP} wpHartAt γs g h i c B (code l) gh gh -∗
      wpHartAt γs g h i c B (.jump l) rh gh := by
  iintro HP K
  iapply wpThreadAt_fupd
  imod paid_instr $$ HP with Hf
  imodintro
  iapply wpHartAt_jump $$ Hf K

/-- **A boundary**, from the gas of a block: `jump l` takes one instruction from the gas, which
stays the gas of the code at `l`. -/
theorem wpHartAt_jump_gas {l : Label} {μ : Measure} (hl : (rank l : Measure) < μ) :
    Budget.gas B L d μ ⊢@{PROP}
      (Budget.gas B L d (rank l) -∗ wpHartAt γs g h i c B (code l) gh gh) -∗
      wpHartAt γs g h i c B (.jump l) rh gh := by
  iintro HG K
  iapply wpThreadAt_fupd
  imod Budget.gas_pay hl instr (instr_below d) $$ HG with ⟨HG, HP⟩
  imodintro
  iapply wpHartAt_jump_paid $$ HP
  iapply K $$ HG

/-- `gas_jump HG`: the boundary `jump l` of the goal takes one instruction from the gas `HG`,
whose rank becomes the rank of `l`; the goal is then the code at `l`, unfolded.  It fails when
the rank of `l` is not below the rank of the gas. -/
macro "gas_jump " colGt h:ident : tactic =>
  `(tactic| (
    iapply wpHartAt_jump_gas (by rank_lt) $$ $h:ident
    iintro $h:ident
    simp only [code]))

/-! ## The device -/

/-- **The device's loop head with a fairness witness** of `arm i`, allocated at its count `e`,
with a paid `.large`: the device takes its pop arm, with one more grant of `arm i`; or it stays
at its loop head, and the witness gets a credit. -/
theorem wpDevAt_top_wit_acc {e : Nat} {kw : FairWitId} (he : c (.arm i) = e) :
    Fair.wit kw (.arm i) e ⊢@{PROP} Budget.paid B L .large -∗
      (|={⊤,∅}=> ((|={∅,⊤}=> wpDevAt γs g i (addGrant (.arm i) c) B .pop gh gh) ∧
        (Fair.cred kw 1 ={∅,⊤}=∗ wpDevAt γs g i c B .top gh gh))) -∗
      wpDevAt γs g i c B .top rh gh := by
  iintro #Hw HP H
  iapply ToyMach.wpDevAt_top_wit_acc he $$ Hw [HP]
  · iapply Budget.paid_large $$ HP
  imod H with H
  imodintro
  isplit
  · iintro -
    icases H with ⟨H, -⟩
    iexact H
  · icases H with ⟨-, H⟩
    iexact H

/-- **The device's pop arm**, with a paid `.large` and the queue, the era's bytes and the events
supplied under an update that may open invariants; the step keeps the counts. -/
theorem wpDevAt_pop_acc :
    Budget.paid B L .large ⊢@{PROP}
      (|={⊤,∅}=> ∃ q bs es, queueVar γs q ∗ outVar γs bs ∗ eventsVar es ∗
        (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ queueVar γs q.tail -∗
          outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) ={∅,⊤}=∗
            wpDevAt γs g i c B .top gh gh)) -∗
      wpDevAt γs g i c B .pop rh gh := by
  iintro HP H
  iapply ToyMach.wpDevAt_pop_acc $$ [HP] H
  iapply Budget.paid_large $$ HP

/-- **The device's pop arm, with a model update after the step**, with a paid `.large`: after
the step the caller, given the half of the record of the bill, proves the loop head at a bill of
its choice in a model update. -/
theorem wpDevAt_pop_acc_mupd :
    Budget.paid B L .large ⊢@{PROP}
      (|={⊤,∅}=> eraOver g ∨ ∃ q bs es, queueVar γs q ∗ outVar γs bs ∗ eventsVar es ∗
        (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ queueVar γs q.tail -∗
          outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) -∗ billIs i B -∗
          |={∅,⊤}=>m ∃ B', billIs i B' ∗ wpDevAt γs g i c B' .top gh gh)) -∗
      wpDevAt γs g i c B .pop rh gh := by
  iintro HP H
  iapply ToyMach.wpDevAt_pop_acc_mupd $$ [HP] H
  iapply Budget.paid_large $$ HP

/-! ## The ledger's operations -/

/-- **An obligation made under thread `j`**, at the layer `ℓ`, joins `j`'s bill: it carries a
seed, for the one who gets it, and the cost `κ` paid at its own layer, for the one who makes
it. -/
theorem bill_obl_new_paid {j : ThreadId} {K : OblIds} {E : CoPset} (ℓ : Layer)
    (κ : Budget.Cost) :
    billIs j B ⊢@{PROP} thKids j K -∗ |={E}=>m ∃ k, ⌜k ∉ K⌝ ∗ billIs j (B.insert k) ∗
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

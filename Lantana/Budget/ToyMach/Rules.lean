/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.Core.Gas
public import Lantana.ToyMach.RulesAt

/-! # ToyMach with units: the rules

`instructionCost` is the cost of one instruction of a hart, which a unit of any depth pays; a paid
instruction gives a hart's large unit. `boundaries` ranks a label by its place in its block, and
a boundary takes one instruction from the gas of the block (by the tactic `gas_jump`) or one that
is paid. The device's rules take a paid `.large`, and an obligation can be made with a cost paid at
its own layer. Each rule is the rule of `Lantana.ToyMach.RulesAt` or `Lantana.ToyMach.BaseLemmas`
with the fuel it asks paid from a cost. See `docs/budget.md`, §10.

## Main statements
`instructionCost`, `paid_instructionCost`, `boundaries`, `wpHartAt_jump_paid`,
`wpHartAt_jump_gas`, `gas_jump`, `wpDevAt_top_wit_acc`, `wpDevAt_pop_acc`, `wpDevAt_pop_acc_mupd`,
`billIs_insert_new` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach.Budgeted

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Ordinals (Ordinal)
open scoped Lantana.Measure

/-! ## The cost of an instruction -/

/-- The cost of one instruction of a hart: what its boundary takes for each obligation of the
bill. -/
def instructionCost : Budget.Cost := .seq (.loop (.wait (.steps 1))) (.wait (.steps 1))

/-- An instruction calls nothing, so a unit of any depth pays it. -/
theorem instructionCost_below (δ : Depth) : instructionCost.Below δ := ⟨trivial, trivial⟩

/-- A paid instruction is at least a hart's large unit. -/
theorem hartLarge_le_instructionCost : hartLarge ≤ instructionCost.measure := fun ℓ => by
  change Measure.rep ℓ ((1 + 1 * ▽) * ℵ + (1 + 1 * ▽)) ≤
    Measure.rep ℓ ((1 * ▽ + 1) * ℵ + (1 * ▽ + 1))
  simp only [Measure.rep_add, Measure.rep_mul, Measure.rep_ofNat]
  rw [Ordinal.nadd_comm (1 : Fuel)]

section Cost

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [Model.ModelIn Idx B]
  {D : OblIds} {L : Layer}

/-- A paid instruction gives a large unit of each obligation of the bill. -/
theorem paid_instructionCost :
    Budget.paid D L instructionCost ⊢@{iProp B GF} |==> Obl.fuels D hartLarge :=
  (Budget.fund_mono hartLarge_le_instructionCost).trans (BIUpdate.mono (Budget.fund_fuels _))

end Cost

/-! ## The rank of a label -/

/-- The boundaries from a label's code to the end of its block: the rank of the gas at the label.
A jump inside a block lowers it, and the jump back of a loop raises it. -/
def boundaries : Label → Nat
  | .send1 => 3
  | .send2 => 2
  | .storeFlag => 1
  | .stop => 0
  | .spinAgain => 4
  | .spin => 3
  | .spinLoad => 2
  | .spinExit => 1

/-- `rank_lt` proves that the rank of a gas, a number such as `boundaries l`, is below `ℵ` or below
another number. -/
macro "rank_lt" : tactic =>
  `(tactic| first
    | exact Measure.natCast_lt_large _
    | exact Measure.natCast_lt_natCast (by decide)
    | fail "rank_lt: the rank of the label is not below the rank of the gas: \
        a wait or a unit has to pay for this boundary")

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [Model.ModelIn Idx B]
  [ToyIn B] [TraceIn Expr State Event B] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val} {rh gh : LConf B GF Expr Val → iProp B GF}

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {c : Idx → Nat} {D : OblIds}
  {L : Layer}

/-! ## The boundary -/

/-- A boundary, paid: `jump l` takes one paid instruction, and the hart continues with the code at
`l`. -/
theorem wpHartAt_jump_paid {l : Label} :
    Budget.paid D L instructionCost ⊢ wpHartAt β d J γs g h i c D (code l) gh gh -∗
      wpHartAt β d J γs g h i c D (.jump l) rh gh := by
  iintro HP K
  iapply wpThreadAt_fupd
  imod paid_instructionCost $$ HP with Hf
  imodintro
  iapply wpHartAt_jump $$ Hf K

/-- A boundary, from the gas of a block: `jump l` takes one instruction from the gas, which stays
the gas of the code at `l`. -/
theorem wpHartAt_jump_gas {l : Label} {δ : Depth} {μ : Measure}
    (hl : (boundaries l : Measure) < μ) :
    Budget.gas D L δ μ ⊢
      (Budget.gas D L δ (boundaries l) -∗ wpHartAt β d J γs g h i c D (code l) gh gh) -∗
      wpHartAt β d J γs g h i c D (.jump l) rh gh := by
  iintro HG K
  iapply wpThreadAt_fupd
  imod Budget.gas_pay hl instructionCost (instructionCost_below δ) $$ HG with ⟨HG, HP⟩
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

/-- The device's loop head with a fairness witness of `arm i`, allocated at its count `n`, with a
paid `.large`: the device takes its pop arm, with one more grant of `arm i`; or it stays at its loop
head, and the witness gets a credit. -/
theorem wpDevAt_top_wit_acc {n : Nat} {kw : FairWitId} (hc : c (.arm i) = n) :
    Fair.wit kw (.arm i) n ⊢ Budget.paid D L .large -∗
      fupd β d ⊤ ∅ iprop(
        fupd β d ∅ ⊤ (wpDevAt β d J γs g i (addGrant (.arm i) c) D .pop gh gh) ∧
        (Fair.cred kw 1 -∗ fupd β d ∅ ⊤ (wpDevAt β d J γs g i c D .top gh gh))) -∗
      wpDevAt β d J γs g i c D .top rh gh := by
  iintro #Hw HP H
  iapply ToyMach.wpDevAt_top_wit_acc hc $$ Hw [HP]
  · iapply Budget.paid_large $$ HP
  imod H with H
  imodintro
  isplit
  · iintro -
    icases H with ⟨H, -⟩
    iexact H
  · icases H with ⟨-, H⟩
    iexact H

/-- The device's pop arm, with a paid `.large` and the queue, the era's bytes and the events
supplied under an update that may open invariants; the step keeps the counts. -/
theorem wpDevAt_pop_acc :
    Budget.paid D L .large ⊢
      fupd β d ⊤ ∅ iprop(∃ q bs es, queueVar γs q ∗ outVar γs bs ∗ eventsVar es ∗
        (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ queueVar γs q.tail -∗
          outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) -∗
            fupd β d ∅ ⊤ (wpDevAt β d J γs g i c D .top gh gh))) -∗
      wpDevAt β d J γs g i c D .pop rh gh := by
  iintro HP H
  iapply ToyMach.wpDevAt_pop_acc $$ [HP] H
  iapply Budget.paid_large $$ HP

/-- The device's pop arm with a model update after the step, with a paid `.large`: after the step
the caller, given the half of the record of the bill, proves the loop head at a bill of its choice
in a model update. -/
theorem wpDevAt_pop_acc_mupd :
    Budget.paid D L .large ⊢
      fupd β d ⊤ ∅ iprop(eraOver g ∨ ∃ q bs es, queueVar γs q ∗ outVar γs bs ∗ eventsVar es ∗
        (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ queueVar γs q.tail -∗
          outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) -∗ billIs i D -∗
          mupd β d ∅ ⊤ iprop(∃ D', billIs i D' ∗ wpDevAt β d J γs g i c D' .top gh gh))) -∗
      wpDevAt β d J γs g i c D .pop rh gh := by
  iintro HP H
  iapply ToyMach.wpDevAt_pop_acc_mupd $$ [HP] H
  iapply Budget.paid_large $$ HP

/-! ## The ledger's operations -/

/-- An obligation made under thread `j`, at the layer `ℓ`, joins `j`'s bill: it carries a seed, for
the one who gets it, and the cost `κ` paid at its own layer, for the one who makes it. -/
theorem billIs_insert_new {j : ThreadId} {K : OblIds} {E : NSet Name} (ℓ : Layer)
    (κ : Budget.Cost) :
    billIs j D ⊢ thKids j K -∗ mupd β d E E iprop(∃ k, ⌜k ∉ K⌝ ∗ billIs j (D.insert k) ∗
      thKids j (K.insert k) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ∗ Wit.layer k ℓ ∗
      Budget.seed {k} ℓ ∗ Budget.paid {k} ℓ κ) := by
  iintro Hb Hk
  imod ToyMach.billIs_insert_new (E := E) ℓ (κ.measure + 1) $$ Hb Hk
    with ⟨%k, %hk, Hb, Hk, Hkk, Ha, Hw, Hf⟩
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

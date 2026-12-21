/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Lib.Heap.Heap
public import Lantana.Model.Ghost.ModelHistory
public import Lantana.Model.Ghost.OWit

/-! # The base of the tests of the model

A closed base with the cells of the model, as a development states it: a definition with its own
algebra and its own memberships, so that instance search finds each in one step. Then the
initial resources of a run: one element of the base gives the invariants of the obligations and
of both copies of the witnesses, and the history at its first event. The tests of the model use
`Base`; later tests extend it. See `Lantana/Model/Ghost/Cells.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.Model.World
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex Lantana Lantana.Model
open Ordinals (Ordinal)

/-- The base of the tests: the heap and the cells of the model, with fairness assumptions indexed
by `Nat`. -/
def Base : Type 2 := HeapR Nat Nat NatMap × ModelR Nat

/-- Found in one step. -/
instance Base.instUCMRA : UCMRA Base := by unfold Base; infer_instance

/-- The cells of the model in the base. -/
instance Base.modelIn : ModelIn Nat Base := by unfold Base; infer_instance

/-- The heap in the base. -/
instance Base.heapIn : HeapIn Nat Nat NatMap Base := by unfold Base; infer_instance

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-- The propositions of the model have the least rank, found by instance search. -/
example (k : OblId) (q : Qp) (a : Fuel) (Ω : Obligations) (W : Witnesses) :
    HasRank (iprop(OSat.assigned k q ∗ OSat.fuel k a ∗ osat Ω ∗ owit ModelIn.wit W ∗
      OWit.cred ModelIn.fairWit k a ∗ MHist.event 0 (0, Ω)) : iProp Base GF) Rank.zero :=
  inferInstance

/-- The initial resources of a run: the invariants of no obligation and of no witness, in both
copies, and the history at the event `(n, ∅)`. -/
example (n : Nat) : ∃ b : Base, ✓ b ∧ ((ownBase b : iProp Base GF) ⊢
    osat ∅ ∗ owit ModelIn.wit ∅ ∗ owit ModelIn.fairWit ∅ ∗
      modelHistoryInterp [(n, ∅)] 0 n ∅) := by
  obtain ⟨b, hb, hinit⟩ := exists_model_init (B := Base) (GF := GF) n
  refine ⟨b, hb, hinit.trans ?_⟩
  iintro ⟨⟨HS, HN⟩, HW, -, Hh, HF, -⟩
  isplitl [HS HN]
  · iapply osat_init
    unfold OSat.stateAuth OSat.namesAuth
    iframe HS HN
  isplitl [HW]
  · iapply owit_init
    unfold OWit.namesAuth
    iexact HW
  isplitl [HF]
  · iapply owit_init
    unfold OWit.namesAuth
    iexact HF
  · iapply modelHistoryInterp_init $$ Hh

/-! ## The counts of fairness -/

/-- An entry of the counts is a monotone number at a component. -/
example (i : Nat) :
    monoNatAuthAt (ModelIn.counts.comp (entryComponent i)) (.own 1) 0 ⊢@{iProp Base GF}
      |==> (monoNatAuthAt (ModelIn.counts.comp (entryComponent i)) (.own 1) 3 ∗
        monoNatLbAt (ModelIn.counts.comp (entryComponent i)) 3) :=
  monoNatAt_update (by omega)

/-- Ownership of an entry is ownership of the family that is it at the index and the unit
elsewhere. -/
example (i : Nat) (x : MonoNat) :
    ownOf (Component.base.comp (ModelIn.counts.comp (entryComponent i))) x ⊣⊢@{iProp Base GF}
      ownOf (Component.base.comp ModelIn.counts) (discreteFunSingleton i x) :=
  .rfl

end LantanaTest.Model.World

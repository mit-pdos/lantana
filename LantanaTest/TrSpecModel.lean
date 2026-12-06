/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! Tests for the model of trace specifications: a closed world `TestGF : BundledGFunctors.{0}`
with all the ghost state the temporal layer of HeapLang needs before allocation, that is,
world satisfaction and credits (slots 0–3, as in `LantanaTest.FUpd`), obligations (4–7, as in
`LantanaTest.OSat`), witnesses (8–9, as in `LantanaTest.OWit`), the forest (10–11 and 16, as
in `LantanaTest.OForest`), the model history (12), the registry (13–14, as in
`LantanaTest.Registry`), the history (15), the records of the fairness witnesses (17) and the
counts of their assumptions (18), indexed by `Empty`; its `TemporalGpreS` instance (the universe
check of the adequacy theorem's assumptions), the allocations with the ghost names in the
existential (up to the combined allocation of adequacy, `adequacy_alloc_names`, and the
extraction of its names), and the lemmas of `Lantana.Trace.TrSpecModel` in it.

Universes: the model history holds obligation maps (ordinals, `Type 2`), so its slot is
`ULiftOF.{4}` of `constOFP` of the camera, read back with `ElemG.ofLift`, as for the bound and
the bank of obligations. The instance records are in `Type 4`, too large for the existential
property of satisfiability (the last example); the ghost names are small. -/

namespace LantanaTest.TrSpecModel

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap
open Ordinals Ordinal Lantana Lantana.Model Lantana.HeapLang
open scoped Lantana.TrProp Lantana.TrSpec

/-- The functor of saved trace predicates of HeapLang. -/
abbrev TrPredF : COFE.OFunctorPre :=
  DiscreteFunOF fun _ : Trace (EventCfg Exp State Empty) => LaterOF IdOF

noncomputable def TestGF : BundledGFunctors.{0} := fun n =>
  match n with
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨ULiftOF (constOF CoPsetDisjL)⟩
  | 2 => ⟨ULiftOF (constOF (DisjointLeibnizSet PosSet))⟩
  | 3 => ⟨ULiftOF.{4} (CreditF Ordinal.{1})⟩
  | 4 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO Bool)) OblMap))⟩
  | 5 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO OblNames)) OblMap))⟩
  | 6 => ⟨ULiftOF.{4} (constOFP (Agree (DiscreteO Fuel)))⟩
  | 7 => ⟨ULiftOF.{4} (constOFP (Bank Fuel))⟩
  | 8 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO GName)) OblMap))⟩
  | 9 => ⟨ULiftOF.{4} (constOFP (BCred Fuel))⟩
  | 10 => ⟨ULiftOF (constOF (HeapView Parent (Agree (DiscreteO OblIds)) ParentMap))⟩
  | 11 => ⟨ULiftOF (constOF (HeapView ThreadId (Agree (DiscreteO ThreadStatus)) ThreadMap))⟩
  | 12 => ⟨ULiftOF.{4} (constOFP (MonoList (DiscreteO MEvent)))⟩
  | 13 => ⟨ULiftOF (constOF (MonoList (DiscreteO (Nat × RegEntry))))⟩
  | 14 => ⟨DFracAgree.DFracAgreeRF TrPredF⟩
  | 15 => ⟨ULiftOF (constOF (MonoList (DiscreteO (HistEntry Exp State Empty))))⟩
  | 16 => ⟨ULiftOF (constOF (HeapView ThreadId (Agree (DiscreteO OblIds)) ThreadMap))⟩
  | 17 => ⟨ULiftOF (constOF (HeapView FairWitId (Agree (DiscreteO (Empty × Nat)))
      FairWitMap))⟩
  | 18 => ⟨ULiftOF (constOF (Empty → MonoNat))⟩
  | _ => ⟨constOFU Unit⟩

noncomputable instance : WsatGpreS TestGF where
  inv := ElemG.ofEq 0 (by unfold TestGF; rfl)
  enabled := ElemG.ofEqLift 1 (by unfold TestGF; rfl)
  disabled := ElemG.ofEqLift 2 (by unfold TestGF; rfl)

noncomputable instance : TlcGpreS TestGF where
  elem := (ElemG.ofEq 3 (by unfold TestGF; rfl)).ofLift

noncomputable instance : InvGpreS TestGF where
  toWsatGpreS := inferInstance
  toTlcGpreS := inferInstance

noncomputable instance : OSatGpreS TestGF where
  stateG := ⟨ElemG.ofEqLift 4 (by unfold TestGF; rfl)⟩
  namesG := ⟨ElemG.ofEqLift 5 (by unfold TestGF; rfl)⟩
  boundG := (ElemG.ofEq 6 (by unfold TestGF; rfl) :
    ElemG TestGF (ULiftOF.{4} (constOFP (Agree (DiscreteO Fuel))))).ofLift
  bankG := (ElemG.ofEq 7 (by unfold TestGF; rfl) :
    ElemG TestGF (ULiftOF.{4} (constOFP (Bank Fuel)))).ofLift

noncomputable instance : OWitGpreS TestGF where
  namesG := ⟨ElemG.ofEqLift 8 (by unfold TestGF; rfl)⟩
  credG := (ElemG.ofEq 9 (by unfold TestGF; rfl) :
    ElemG TestGF (ULiftOF.{4} (constOFP (BCred Fuel)))).ofLift

noncomputable instance : OForestGpreS TestGF where
  kidsG := ⟨ElemG.ofEqLift 10 (by unfold TestGF; rfl)⟩
  statusG := ⟨ElemG.ofEqLift 11 (by unfold TestGF; rfl)⟩
  billG := ⟨ElemG.ofEqLift 16 (by unfold TestGF; rfl)⟩

noncomputable instance : MHistGpreS TestGF where
  elem := (ElemG.ofEq 12 (by unfold TestGF; rfl) :
    ElemG TestGF (ULiftOF.{4} (constOFP (MonoList (DiscreteO MEvent))))).ofLift

noncomputable instance : OFairGpreS Empty TestGF where
  witG := inferInstance
  recordG := ⟨ElemG.ofEqLift 17 (by unfold TestGF; rfl)⟩
  countsG := ElemG.ofEqLift 18 (by unfold TestGF; rfl)

noncomputable instance : ModelGpreS Empty TestGF where

noncomputable instance : RegGpreS Exp State Empty TestGF where
  listG := ⟨ElemG.ofEqLift 13 (by unfold TestGF; rfl)⟩
  predG := { elemG := ElemG.ofEq 14 (by unfold TestGF; rfl) }

noncomputable instance : MonoListG TestGF (HistEntry Exp State Empty) :=
  ⟨ElemG.ofEqLift 15 (by unfold TestGF; rfl)⟩

noncomputable instance : TemporalGpreS Empty Exp State Empty TestGF where

/-! Allocation: the model (with its `ModelGS`), and with the ghost names in the existential:
world satisfaction, the model, and everything adequacy allocates. -/

example (crashed : ThreadId → Prop) : ⊢@{IProp TestGF} |==> ∃ _ : ModelGS Empty TestGF,
    (∃ x : Ordinal.{1}, ●£ₒ x) ∗ wsat ∗ ownE ⊤ ∗ modelInterp [(0, ∅)] 0 ∅ ∅ ∅ 0 0 crashed ∗
      OFair.counts fun _ => some 0 :=
  modelInterp_alloc 0 crashed

example : ⊢@{IProp TestGF} |==> ∃ γ : InvNames, letI := InvGS.ofNames (GF := TestGF) γ
    iprop((∃ x : Ordinal.{1}, ●£ₒ x) ∗ wsat ∗ ownE ⊤) :=
  invGS_alloc_names

example (crashed : ThreadId → Prop) :
    ⊢@{IProp TestGF} |==> ∃ γ : ModelNames, letI := ModelGS.ofNames (GF := TestGF) γ
      iprop((∃ x : Ordinal.{1}, ●£ₒ x) ∗ wsat ∗ ownE ⊤ ∗
        modelInterp [(0, ∅)] 0 ∅ ∅ ∅ 0 0 crashed ∗ OFair.counts fun _ => some 0) :=
  modelInterp_alloc_names 0 crashed

example (σ : State) (tp : ThreadPool Exp) (crashed : ThreadId → Prop) :
    ⊢@{IProp TestGF} |==> ∃ γ : ModelNames × TemporalNames,
      letI := ModelGS.ofNames (GF := TestGF) γ.1
      letI := TemporalGS.ofNames (Expr := Exp) (State := State) (Event := Empty) (GF := TestGF) γ.2
      iprop((∃ x : Ordinal.{1}, ●£ₒ x) ∗ wsat ∗ ownE ⊤ ∗
        modelInterp [(0, ∅)] 0 ∅ ∅ ∅ 0 tp.length crashed ∗
        ([∗list] j ∈ List.range tp.length,
          (⌜¬crashed j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) ∗
        Fair.counts (fun (_ : Empty) => some 0) ∗
        (∀ _ : StateInterp Exp State Empty TestGF,
          stateInterp σ [] tp ==∗ historyInterp [(σ, tp, [])] 0 σ tp) ∗
        regAuth []) :=
  adequacy_alloc_names σ tp [] crashed

/-- The extraction of the names, as in adequacy (the model at the crashed threads of the initial
configuration): the instances are rebuilt from them, then the state interpretation is chosen
(here a trivial one), the registry gets its interpretation, and, no thread of HeapLang being
crashed, every initial thread gets its pieces (`HeapLang.Examples.init_threads`). -/
example (σ : State) (tp : ThreadPool Exp) : ∃ γ : ModelNames × TemporalNames,
    letI := ModelGS.ofNames (GF := TestGF) γ.1
    letI := TemporalGS.ofNames (Expr := Exp) (State := State) (Event := Empty) (GF := TestGF) γ.2
    letI : StateInterp Exp State Empty TestGF := ⟨fun _ _ _ => iprop(True)⟩
    (iPropSat (GF := TestGF)).sat iprop(wsat ∗ ownE ⊤ ∗ |==> (historyInterp [(σ, tp, [])] 0 σ tp ∗
      regStateWith (fun _ => iprop(True)) ∗
      [∗list] j ∈ List.range tp.length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅)) := by
  obtain ⟨γ, h⟩ :=
    iPropSat.sat_alloc (adequacy_alloc_names (GF := TestGF) σ tp [] (Cfg.Crashed (tp, σ)))
  refine ⟨γ, iPropSat.mono ?_ h⟩
  letI := ModelGS.ofNames (GF := TestGF) γ.1
  letI := TemporalGS.ofNames (Expr := Exp) (State := State) (Event := Empty) (GF := TestGF) γ.2
  letI : StateInterp Exp State Empty TestGF := ⟨fun _ _ _ => iprop(True)⟩
  iintro ⟨-, Hw, HE, -, Hk, -, HH, HR⟩
  ihave Hk := Lantana.HeapLang.Examples.init_threads σ tp $$ Hk
  iframe Hw HE
  have hs : ⊢@{IProp TestGF} stateInterp σ [] tp := true_intro
  ihave Hs := hs
  imod HH $$ %(inferInstance : StateInterp Exp State Empty TestGF) Hs with HH
  imodintro
  iframe HH Hk
  iapply regStateWith_init $$ HR

/-! The lemmas in the closed world. -/

section
variable (τ : Trace (EventCfg Exp State Empty))

example (G : TrSpec Exp State Empty TestGF)
    (h : ∀ [ModelGS Empty TestGF] [TemporalGS Exp State Empty TestGF], ⊢ G.internal τ) :
    G.external τ :=
  TrSpec.valid_ext G τ h

/-- A complete specification true on the trace is valid, so it holds there: `□ ⊤`. -/
example : (□ₛ (⌜True⌝ₛ : TrSpec Exp State Empty TestGF)).external τ :=
  TrSpec.valid_ext _ τ (TrSpec.Complete.complete τ fun _ _ => trivial)

example (G G' : TrSpec Exp State Empty TestGF) [TrSpec.Complete G] (h : G ⊑ₛ G') :
    G.external ⊆ G'.external :=
  TrSpec.le_sound G G' h

/-- Soundness with an `always`: `□ (φ ∧ ψ) ⊑ₛ □ φ`, read on traces. -/
example (φ ψ : State → ThreadPool Exp → Prop) :
    (□ₛ (TrSpec.state φ ∧ₛ TrSpec.state ψ : TrSpec Exp State Empty TestGF)).external ⊆
      (□ₛ (TrSpec.state φ : TrSpec Exp State Empty TestGF)).external :=
  TrSpec.le_sound _ _ (TrSpec.always_mono TrSpec.and_elim_left)

example : ¬ ((□ₛ ⌜False⌝ₛ) ⊑ₛ (⌜False⌝ₛ : TrSpec Exp State Empty TestGF)) :=
  TrSpec.always_elim_not_le τ

example : ¬ (TrSpec.untilBody TrSpec.true ⌜False⌝ₛ
      (TrSpec.mu (TrSpec.untilBody TrSpec.true ⌜False⌝ₛ)) ⊑ₛ
    TrSpec.mu (TrSpec.untilBody (TrSpec.true : TrSpec Exp State Empty TestGF) ⌜False⌝ₛ)) :=
  TrSpec.not_mu_unfold_right_guarded τ

end

/-! The universe finding: the instance records are too large for the existential property. -/

example : True := by
  fail_if_success have : SIdxLarge SI (ModelGS Empty TestGF) := inferInstance
  fail_if_success have : SIdxLarge SI (TemporalGS Exp State Empty TestGF) := inferInstance
  trivial

example : SIdxLarge SI (ModelNames × TemporalNames) := inferInstance

end LantanaTest.TrSpecModel

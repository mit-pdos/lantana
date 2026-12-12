/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.OblForest
public import Lantana.ProgramLogic.Ranks

/-! # Adequacy: allocating the ghost state

`adequacy_alloc_names`: the ghost state that the adequacy theorems allocate before the user's
resources, at ghost names from which the instances are rebuilt inside the derivation.
See `docs/adequacy.md`, §5.2.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex

/-! ## The initial ghost state of adequacy -/

section Alloc

variable {Expr State Event : Type} {GF : WorldSig} {Idx : Type} [ModelGpreS Idx GF.G]
  [RegGpreS Expr State Event GF.I GF.G] [MonoListG GF.G (HistEntry Expr State Event)]

/-- The ghost state of adequacy for the initial configuration `(tp, σ)` whose crashed threads
are `crashed`, at names `γ`: the model at step `0`, the pieces of the initial threads, the counts
of all fairness assumptions at `0`, the history with a first entry with the events `es`, for any
state interpretation, and the empty registry with the whole of its base. -/
theorem adequacy_alloc_names (σ : State) (tp : ThreadPool Expr) (es : List Event)
    (crashed : ThreadId → Prop) :
    ⊢@{IProp GF} |==> ∃ γ : ModelNames × TemporalNames,
      letI := ModelGS.ofNames (G := GF.G) γ.1
      letI := TemporalGS.ofNames (Expr := Expr) (State := State) (Event := Event) (G := GF.G) γ.2
      iprop(Model.modelInterp [(0, ∅)] 0 ∅ ∅ ∅ 0 tp.length crashed ∗
        ([∗list] j ∈ List.range tp.length,
          (⌜¬crashed j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) ∗
        Fair.counts (fun (_ : Idx) => some 0) ∗
        (∀ _ : StateInterp Expr State Event (IProp GF),
          stateInterp σ [] tp ==∗ historyInterp [(σ, tp, es)] 0 σ tp) ∗
        regAuth [] ∗ regBase 1 0) := by
  imod Model.modelInterp_alloc_names (PROP := IProp GF) 0 crashed with ⟨%γm, HM, Hcnt⟩
  imod historyInterp_init_names (PROP := IProp GF) σ tp es with ⟨%γh, HH⟩
  imod regGS_alloc_names (Expr := Expr) (State := State) (Event := Event) (PROP := IProp GF)
    with ⟨%γr, %γb, HR, HB⟩
  letI := ModelGS.ofNames (G := GF.G) γm
  have hk := Th.alloc_threads (PROP := IProp GF) ∅ 0 tp.length crashed
  rw [Nat.zero_add, ← List.range_eq_range'] at hk
  unfold Model.modelInterp
  icases HM with ⟨HMH, Hs, Hf, Hwit, HFW, %hI⟩
  imod hk $$ Hf with ⟨Hf, Hk⟩
  ihave Hcnt := Fair.counts_of_ofair (PROP := IProp GF) _ $$ Hcnt
  imodintro
  iexists (γm, ⟨γh, γr, γb⟩)
  iframe HMH Hs Hf Hwit HFW Hk Hcnt HH HR HB
  ipureintro
  exact hI

end Alloc

end Lantana

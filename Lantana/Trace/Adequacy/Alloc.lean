/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Satisfiable
public import Lantana.ProgramLogic.OblForest

/-! # Adequacy: allocating the ghost state

`adequacy_alloc_names`: the ghost state that the adequacy theorems allocate before the user's
resources, at ghost names from which the instances are rebuilt; `iPropSat.sat_alloc` extracts
the names from an allocation lemma. See `docs/adequacy.md`, §5.2.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Ordinals

universe u v

/-! ## Extracting the ghost names -/

section Sat

variable {GF : BundledGFunctors.{u}} {X : Type v} [SIdxLarge SI X] {Φ : X → IProp GF}

/-- Satisfiability of an update of an existential gives a satisfiable witness. -/
theorem iPropSat.sat_bupd_exists (h : iPropSat.sat iprop(|==> ∃ x, Φ x)) :
    ∃ x, iPropSat.sat (Φ x) :=
  iPropSat.sat_exists (iPropSat.sat_bupd h)

/-- An allocation lemma gives satisfiable resources at some ghost names. -/
theorem iPropSat.sat_alloc (h : ⊢ |==> ∃ x, Φ x) : ∃ x, iPropSat.sat (Φ x) :=
  iPropSat.sat_bupd_exists (iPropSat.mono (true_emp.mp.trans h) iPropSat_intro)

end Sat

/-! ## The initial ghost state of adequacy -/

section Alloc

variable {Expr State Event : Type} {GF : BundledGFunctors} {Idx : Type} [ModelGpreS Idx GF]
  [RegGpreS Expr State Event GF] [MonoListG GF (HistEntry Expr State Event)]

/-- The ghost state of adequacy for the initial configuration `(tp, σ)` whose crashed threads
are `crashed`, at names `γ`: the credits, world satisfaction, the model at step `0`, the pieces
of the initial threads, the counts of all fairness assumptions at `0`, the history with a first
entry with the events `es`, for any state interpretation, and the empty registry. -/
theorem adequacy_alloc_names (σ : State) (tp : ThreadPool Expr) (es : List Event)
    (crashed : ThreadId → Prop) :
    ⊢@{IProp GF} |==> ∃ γ : ModelNames × TemporalNames,
      letI := ModelGS.ofNames (GF := GF) γ.1
      letI := TemporalGS.ofNames (Expr := Expr) (State := State) (Event := Event) (GF := GF) γ.2
      iprop((∃ x : Ordinal.{1}, ●£ₒ x) ∗ wsat ∗ ownE ⊤ ∗
        Model.modelInterp [(0, ∅)] 0 ∅ ∅ ∅ 0 tp.length crashed ∗
        ([∗list] j ∈ List.range tp.length,
          (⌜¬crashed j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) ∗
        Fair.counts (fun (_ : Idx) => some 0) ∗
        (∀ _ : StateInterp Expr State Event GF,
          stateInterp σ [] tp ==∗ historyInterp [(σ, tp, es)] 0 σ tp) ∗
        regAuth []) := by
  imod Model.modelInterp_alloc_names (GF := GF) 0 crashed with ⟨%γm, Hc, Hw, HE, HM, Hcnt⟩
  imod historyInterp_init_names (GF := GF) σ tp es with ⟨%γh, HH⟩
  imod regGS_alloc_names (Expr := Expr) (State := State) (Event := Event) (GF := GF)
    with ⟨%γr, HR⟩
  letI := ModelGS.ofNames (GF := GF) γm
  have hk := Th.alloc_threads (GF := GF) ∅ 0 tp.length crashed
  rw [Nat.zero_add, ← List.range_eq_range'] at hk
  unfold Model.modelInterp
  icases HM with ⟨HMH, Hs, Hf, Hwit, HFW, %hI⟩
  imod hk $$ Hf with ⟨Hf, Hk⟩
  ihave Hcnt := Fair.counts_of_ofair (GF := GF) _ $$ Hcnt
  imodintro
  iexists (γm, ⟨γh, γr⟩)
  iframe Hc Hw HE HMH Hs Hf Hwit HFW Hk Hcnt HH HR
  ipureintro
  exact hI

end Alloc

end Lantana

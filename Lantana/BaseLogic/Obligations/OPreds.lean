/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Obligations.OPredsBase
public import Lantana.BaseLogic.Obligations.OForestSteps
public import Lantana.BaseLogic.Obligations.MUpd
public import Lantana.BaseLogic.BigOp

/-! # The children predicates

The user's predicates on the forest: the children `parKids p K` of a parent, a running thread
`thActive i` and a terminated one `thDone i`, and the layers below which a new obligation may
hang (`parLe`, `parBelow`); their facts without the invariant, and the facts of the forest
invariant through them (`parLe_owner`, `oforest_move`, `oforest_kids_rank`). The model updates
behind the rules of `Lantana.ProgramLogic.OblForest` are in
`Lantana.BaseLogic.Obligations.Rounds`. See `docs/model.md`, §2 and §3. -/

@[expose] public noncomputable section

namespace Lantana.Model.OPreds

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals Ordinal
open Fairness.FairnessAssumption (CounterMove GrantsOnly)
open scoped Lantana.Measure

variable {PROP : Type _} {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K]

/-! ## Definitions -/

section Defs

variable [OSatGS_gen G] [OForestGS_gen G]

/-- What the children predicate of `p` holds of `p` itself: nothing for a thread, the children
share of an obligation. -/
@[reducible] def parSelf : Parent → PROP
  | .thread _ => iprop(emp)
  | .obl k => oblShare k

/-- The children of `p` are exactly `K`. -/
def parKids (p : Parent) (K : OblIds) : PROP :=
  iprop(parSelf p ∗ OForest.kids p K ∗ [∗set] x ∈ K, oblShare x)

/-- Thread `i` is running: the user's half of its running status. -/
def thActive (i : ThreadId) : PROP :=
  OForest.exec i (Qp.half 1)

/-- Thread `i` has terminated. -/
def thDone (i : ThreadId) : PROP :=
  OForest.done i





instance thDone_persistent (i : ThreadId) : Persistent (thDone (PROP := PROP) i) := by
  unfold thDone; infer_instance

theorem parKids_unfold (p : Parent) (K : OblIds) :
    parKids (PROP := PROP) p K ⊣⊢ parSelf p ∗ OForest.kids p K ∗ [∗set] x ∈ K, oblShare x :=
  .rfl

end Defs

section Layers

variable [OSatGS_gen G] [OWitGS_gen G]

/-- A new obligation at layer `ℓ` may be created below `p` (the interface's `Par.le`). -/
@[reducible] def parLe : Parent → Layer → PROP
  | .thread _, _ => iprop(True)
  | .obl q, ℓ => iprop(∃ ℓq : Layer, ⌜ℓq ≤ ℓ⌝ ∗ witLayer q ℓq)

/-- One unit of fuel at layer `ℓ` is enough to hang below `p` (the interface's `Par.below`). -/
@[reducible] def parBelow : Parent → Layer → PROP
  | .thread _, _ => iprop(True)
  | .obl q, ℓ => iprop(∃ ℓq : Layer, ⌜ℓq < ℓ⌝ ∗ witLayer q ℓq)

end Layers

/-! ## Facts without the invariant -/

section Shares

variable [OSatGS_gen G]

/-- The fraction scheme: the user's full assignment and the two children shares. -/
theorem oblAssigned_shares (k : OblId) :
    OSat.elem k ∗ OSat.assigned k 1 ⊣⊢@{PROP} oblAssigned k 1 ∗ oblShare k ∗ oblShare k := by
  have e : OSat.assigned (PROP := PROP) k 1 =
      OSat.assigned k (Qp.half 1 + (Qp.half (Qp.half 1) + Qp.half (Qp.half 1))) := by
    rw [Qp.half_add_half, Qp.half_add_half]
  unfold oblAssigned oblShare
  rw [e, ((OSat.assigned_fractional k).fractional (Qp.half 1) _).to_eq,
    ((OSat.assigned_fractional k).fractional (Qp.half (Qp.half 1)) _).to_eq]
  constructor
  · iintro ⟨#He, Ha, Hb, Hc⟩
    isplitl [Ha]
    · iframe Ha
      iexact He
    isplitl [Hb]
    · iframe Hb
      iexact He
    · iframe Hc
      iexact He
  · iintro ⟨⟨#He, Ha⟩, ⟨-, Hb⟩, ⟨-, Hc⟩⟩
    iframe Ha Hb Hc
    iexact He

theorem oblShare_discharged_false (k : OblId) :
    oblShare (PROP := PROP) k ∗ oblDischarged k ⊢ False := by
  unfold oblShare oblDischarged
  iintro ⟨⟨-, Ha⟩, ⟨-, Hd⟩⟩
  iapply OSat.assigned_discharged_false k _ $$ [$Ha $Hd]

/-- Fuels at one layer with equal interpretations are equal. -/
theorem oblFuel_eq_of_rep (k : OblId) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ = Measure.rep ℓ μ₂) :
    oblFuel (PROP := PROP) k ℓ μ₁ ⊣⊢ oblFuel k ℓ μ₂ := by
  unfold oblFuel modelFuel
  rw [Measure.rep_mul, Measure.rep_mul, h]
  exact .rfl

end Shares

section Facts

variable [OSatGS_gen G] [OForestGS_gen G]

theorem oblKids_discharged_false (k : OblId) (K : OblIds) :
    parKids (PROP := PROP) (.obl k) K ⊢ oblDischarged k -∗ False := by
  unfold parKids
  iintro ⟨Hk, -, -⟩ Hd
  iapply oblShare_discharged_false k $$ [$Hk $Hd]

theorem parKids_discharged (k : OblId) (p : Parent) (K : OblIds) :
    parKids (PROP := PROP) p K ⊢ oblDischarged k -∗ ⌜k ∉ K⌝ := by
  unfold parKids
  iintro ⟨-, -, Hs⟩ Hd
  by_cases hk : k ∈ K
  · icases BigSepS.bigSepS_elem_of_acc hk $$ Hs with ⟨Hk, -⟩
    iexfalso
    iapply oblShare_discharged_false k $$ [$Hk $Hd]
  · ipureintro
    exact hk

omit [OSatGS_gen G] in
theorem thActive_done_false (i : ThreadId) : thActive (PROP := PROP) i ⊢ thDone i -∗ False := by
  unfold thActive thDone
  iintro He Hd
  iapply OForest.exec_done_false i _ $$ [$He $Hd]

end Facts

/-! ## Helpers for the rounds -/

section Helpers

variable [OSatGS_gen G]

theorem witLayer_elem [OWitGS_gen G] (k : OblId) (ℓ : Layer) :
    witLayer (PROP := PROP) k ℓ ⊢ OSat.elem k := by
  unfold witLayer witBoundVal
  iintro ⟨⟨%μ, He, -⟩, -⟩
  iexact He

/-- The witnesses of `R` are obligations of the model. -/
theorem osat_elems [OWitGS_gen G] (Ω : Obligations) (R : OblIds) :
    osat Ω ∗ ([∗set] r ∈ R, ∃ ℓ, witLayer (PROP := PROP) r ℓ) ⊢
      ⌜∀ r, r ∈ R → (get? Ω r).isSome⌝ := by
  refine (BI.forall_intro fun r => ?_).trans BI.pure_forall.2
  by_cases hr : r ∈ R
  · refine (?_ : _ ⊢ ⌜(get? Ω r).isSome⌝).trans (BI.pure_mono fun h _ => h)
    iintro ⟨Hs, HR⟩
    icases BigSepS.bigSepS_elem_of_acc hr $$ HR with ⟨⟨%ℓ, Hw⟩, -⟩
    ihave He := witLayer_elem r ℓ $$ Hw
    iapply osat_elem Ω r $$ [$Hs $He]
  · exact BI.pure_intro fun h => (hr h).elim

/-- One unit of fuel at any layer is positive cash. -/
theorem oblFuel_pos (k : OblId) :
    (∃ ℓ, oblFuel (PROP := PROP) k ℓ 1) ⊢ ∃ c, ⌜0 < c⌝ ∗ OSat.fuel k c := by
  unfold oblFuel oblFuelVal
  iintro ⟨%ℓ, -, Hf⟩
  iexists modelFuel ℓ 1
  iframe Hf
  ipureintro
  rw [modelFuel_one, nadd_comm]
  exact Ordinal.lt_of_lt_of_le zero_lt_one (le_nadd_self _ _)

end Helpers

/-! ## Facts of the forest through the user's predicates -/

section Forest

variable {Idx : Type} [ModelGS_gen Idx G]

/-- The owner `t` of a new obligation below `p`, and a piece `ν` at layer `ℓ` above the fuel of
`p` if it is an obligation. -/
theorem parLe_owner (Ω : Obligations) (tc : Nat) (crashed : ThreadId → Prop) (p : Parent)
    (K : OblIds) (ℓ : Layer) :
    oforest Ω tc crashed ∗ OForest.kids p K ∗ parLe p ℓ ⊢@{PROP}
      ⌜∃ (t : ThreadId) (ν : Measure), match p with
        | .thread j => j = t
        | .obl q => Ω.ownerOf q = some t ∧ Ω.fuelOf q < Measure.rep ℓ ν⌝ := by
  cases p with
  | thread j =>
    iintro -
    ipureintro
    exact ⟨j, ▽, rfl⟩
  | obl q =>
    iintro ⟨Hf, Hk, %ℓq, %hℓ, #Hw⟩
    icases witLayer_bound q ℓq $$ Hw with ⟨%μq, #Hb⟩
    icases oforest_obl_fuel_bound Ω tc q K _ $$ [$Hf $Hk $Hb] with %⟨hle, hlive⟩
    obtain ⟨t, ht⟩ := Obligations.ownerOf_of_live hlive
    ipureintro
    exact ⟨t, μq + 1, ht, Ordinal.lt_of_le_of_lt hle (Measure.layer_le_bound μq hℓ)⟩

/-- The owner `j` of `p`; if `p` is an obligation, its fuel is below `▽` at layer `ℓ`. -/
theorem parBelow_owner (Ω : Obligations) (tc : Nat) (crashed : ThreadId → Prop) (p : Parent)
    (K : OblIds) (ℓ : Layer) :
    oforest Ω tc crashed ∗ OForest.kids p K ∗ parBelow p ℓ ⊢@{PROP}
      ⌜∃ j : ThreadId, match p with
        | .thread j' => j' = j
        | .obl q => Ω.ownerOf q = some j ∧ Ω.fuelOf q < Measure.rep ℓ ▽⌝ := by
  cases p with
  | thread j =>
    iintro -
    ipureintro
    exact ⟨j, rfl⟩
  | obl q =>
    iintro ⟨Hf, Hk, %ℓq, %hℓ, #Hw⟩
    icases witLayer_bound q ℓq $$ Hw with ⟨%μq, #Hb⟩
    icases oforest_obl_fuel_bound Ω tc q K _ $$ [$Hf $Hk $Hb] with %⟨hle, hlive⟩
    obtain ⟨t, ht⟩ := Obligations.ownerOf_of_live hlive
    ipureintro
    exact ⟨t, ht, Ordinal.lt_of_le_of_lt hle (Measure.layer_dominates μq hℓ)⟩

/-- A move of the node `k` from `p₁` to `p₂` (`oforest_move_same` or `oforest_move_cross`), with
the unit `u` that `k` burns if its owner changes and its new piece `π`. -/
theorem oforest_move {Ω : Obligations} {tc : Nat} {crashed : ThreadId → Prop} {p₁ p₂ : Parent}
    {K₁ K₂ B₂ : OblIds} {k : OblId} {j : ThreadId} {u π : Fuel} (hk : k ∈ K₁) (hu : 0 < u)
    (hp₂ : match p₂ with
      | .thread j' => j' = j
      | .obl q => Ω.ownerOf q = some j ∧ Ω.fuelOf q < π) :
    osat Ω ∗ oforest Ω tc crashed ∗ OForest.kids p₁ K₁ ∗ OForest.kids p₂ K₂ ∗
        OForest.parBill p₂ B₂ ∗ OSat.fuel k u ∗ OSat.fuel k π
      ⊢@{PROP} |==> ∃ Ω', ⌜Obligations.NoDischarge Ω Ω' ∧
        (∀ x, (get? Ω' x).isSome ↔ (get? Ω x).isSome) ∧
        k ∉ K₂⌝ ∗ osat Ω' ∗ oforest Ω' tc crashed ∗ OForest.kids p₁ (K₁ \ {k}) ∗
        OForest.kids p₂ ({k} ∪ K₂) ∗ OForest.parBill p₂ ({k} ∪ B₂) := by
  iintro ⟨Hs, Hf, H₁, H₂, HB, Hu, Hπ⟩
  icases oforest_kids_live Ω tc p₁ K₁ $$ [$Hf $H₁] with %⟨hlive, -⟩
  obtain ⟨t, ht⟩ := Obligations.ownerOf_of_live (hlive k hk)
  obtain ⟨a, ha⟩ := Obligations.ownerOf_eq_some.1 ht
  have hpiece : ∀ q, p₂ = .obl q → Ω.fuelOf q < π := by
    rintro q rfl
    exact hp₂.2
  by_cases htj : t = j
  · subst htj
    icases osat_fuel_le Ω k π $$ [$Hs $Hπ] with %hle
    have hπk : π ≤ Ω.fuelOf k := by
      rw [Obligations.fuelOf_eq ha]
      exact hle a t ha
    have hp₂' : match (generalizing := false) p₂ with
        | .thread j => Ω.ownerOf k = some j
        | .obl q => Ω.ownerOf q = Ω.ownerOf k ∧ Ω.fuelOf q < Ω.fuelOf k := by
      cases p₂ with
      | thread j' => exact hp₂ ▸ ht
      | obl q => exact ⟨hp₂.1.trans ht.symm, Ordinal.lt_of_lt_of_le hp₂.2 hπk⟩
    ihave Hπ := OForest.oblPiece_of_fuel hpiece $$ Hπ
    imod oforest_move_same hk hp₂' B₂ $$ [$Hf $H₁ $H₂ $HB $Hπ] with ⟨%hkK, Hf, H₁, H₂, HB⟩
    imodintro
    iexists Ω
    iframe Hs Hf H₁ H₂ HB
    ipureintro
    exact ⟨Obligations.noDischarge_refl Ω, fun _ => Iff.rfl, hkK⟩
  · have hp₂' : match (generalizing := false) p₂ with
        | .thread j' => j' = j
        | .obl q => Ω.ownerOf q = some j := by
      cases p₂ with
      | thread j' => exact hp₂
      | obl q => exact hp₂.1
    ihave Hπ := OForest.oblPiece_of_fuel hpiece $$ Hπ
    imod oforest_move_cross hk ht htj hu hp₂' B₂ $$ [$Hs $Hf $H₁ $H₂ $HB $Hu $Hπ]
      with ⟨%Ω', %hΩ', Hs, Hf, H₁, H₂, HB⟩
    imodintro
    iexists Ω'
    iframe Hs Hf H₁ H₂ HB
    ipureintro
    exact hΩ'

/-- Each child of an obligation of `S` has more fuel than its parent. -/
theorem oforest_kids_rank (Ω : Obligations) (tc : Nat) (crashed : ThreadId → Prop) (S : OblIds)
    (kids : OblId → OblIds) :
    oforest Ω tc crashed ∗ ([∗set] k ∈ S, parKids (PROP := PROP) (.obl k) (kids k)) ⊢
      ⌜∀ k, k ∈ S → ∀ x, x ∈ kids k → Ω.fuelOf k < Ω.fuelOf x⌝ := by
  refine (BI.forall_intro fun k => ?_).trans BI.pure_forall.2
  by_cases hk : k ∈ S
  · refine (?_ : _ ⊢ ⌜∀ x, x ∈ kids k → Ω.fuelOf k < Ω.fuelOf x⌝).trans
      (BI.pure_mono fun h _ => h)
    unfold parKids
    iintro ⟨Hf, HS⟩
    icases BigSepS.bigSepS_elem_of_acc hk $$ HS with ⟨⟨-, Hk, -⟩, -⟩
    icases oforest_kids_obl Ω tc k (kids k) $$ [$Hf $Hk] with %⟨-, h⟩
    ipureintro
    exact fun x hx => (h x hx).2
  · exact BI.pure_intro fun h => (hk h).elim

/-- The node of a thread through the user's predicates. -/
theorem node_eq (j : ThreadId) :
    thActive (PROP := PROP) j ∗ parKids (.thread j) ∅ ⊣⊢ OForest.node j := by
  unfold thActive parKids
  constructor
  · iintro ⟨He, -, Hk, -⟩
    isplitl [He]
    · iexact He
    · iexact Hk
  · iintro ⟨He, Hk⟩
    iframe He Hk
    iapply BigSepS.bigSepS_empty.mpr
    iempintro

/-- `oforest_alloc_threads` through the user's predicates. -/
theorem thKids_alloc_threads (Ω : Obligations) (tc m : Nat) (crashed : ThreadId → Prop) :
    oforest Ω tc crashed ⊢@{PROP} |==> (oforest Ω (tc + m) crashed ∗
      [∗list] j ∈ List.range' tc m,
        (⌜¬crashed j⌝ -∗ thActive j ∗ parKids (.thread j) ∅) ∗ OForest.bill j ∅) := by
  iintro Hf
  imod oforest_alloc_threads Ω tc m $$ Hf with ⟨Hf, Hl⟩
  imodintro
  iframe Hf
  iapply BigSepL.bigSepL_mono_of_forall ?_ $$ Hl
  intro _ j
  exact sep_mono_left (wand_mono_right (node_eq j).2)

end Forest

end Lantana.Model.OPreds

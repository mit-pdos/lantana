/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Preds
public import Lantana.Model.Ghost.OForestSteps
public import Lantana.Prelude.BigOp

/-! # The predicates of the forest

The user's predicates on the forest: the children `parKids p K` of a parent, which holds the
children shares of `K` and, for an obligation, its own; a running and a terminated thread; and
the facts of the forest invariant `oforest` read through them. They have the rank zero. The rounds
of the model update on the forest are in `Lantana/Model/Rounds.lean`. See `docs/model.md`, §2.

## Main statements
`OPreds.parKids`, `OPreds.parLe_owner`, `OPreds.oforest_move`, `OPreds.thKids_alloc_threads` -/

@[expose] public noncomputable section

namespace Lantana.Model.OPreds

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals Ordinal
open scoped Lantana.Measure

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B]

/-! ## Definitions -/

/-- What the children predicate of `p` holds of `p` itself: nothing for a thread, the children
share of an obligation. -/
@[reducible] def parSelf : Parent → iProp B GF
  | .thread _ => iprop(emp)
  | .obl k => oblShare k

instance parSelf_hasRank (p : Parent) : HasRank (parSelf p : iProp B GF) Rank.zero := by
  cases p <;> unfold parSelf <;> infer_instance

/-- The children of `p` are exactly `K`. -/
def parKids (p : Parent) (K : OblIds) : iProp B GF :=
  iprop(parSelf p ∗ OForest.kids p K ∗ [∗set] x ∈ K, oblShare x)

instance parKids_hasRank (p : Parent) (K : OblIds) :
    HasRank (parKids p K : iProp B GF) Rank.zero := by
  unfold parKids; infer_instance

/-- Thread `i` is running: the user's half of its running status. -/
def thActive (i : ThreadId) : iProp B GF :=
  OForest.exec i (Qp.half 1)

instance thActive_hasRank (i : ThreadId) : HasRank (thActive i : iProp B GF) Rank.zero := by
  unfold thActive; infer_instance

/-- Thread `i` has terminated. -/
def thDone (i : ThreadId) : iProp B GF :=
  OForest.done i

instance thDone_hasRank (i : ThreadId) : HasRank (thDone i : iProp B GF) Rank.zero := by
  unfold thDone; infer_instance

instance thDone_persistent (i : ThreadId) : Persistent (thDone i : iProp B GF) := by
  unfold thDone; infer_instance

theorem parKids_unfold (p : Parent) (K : OblIds) :
    parKids p K ⊣⊢@{iProp B GF} parSelf p ∗ OForest.kids p K ∗ [∗set] x ∈ K, oblShare x :=
  .rfl

/-! ## Facts without the invariant -/

theorem oblKids_discharged_false (k : OblId) (K : OblIds) :
    parKids (.obl k) K ⊢@{iProp B GF} oblDischarged k -∗ False := by
  unfold parKids
  iintro ⟨Hk, -, -⟩ Hd
  iapply oblShare_discharged_false k $$ [$Hk $Hd]

theorem parKids_discharged (k : OblId) (p : Parent) (K : OblIds) :
    parKids p K ⊢@{iProp B GF} oblDischarged k -∗ ⌜k ∉ K⌝ := by
  unfold parKids
  iintro ⟨-, -, Hs⟩ Hd
  by_cases hk : k ∈ K
  · icases BigSepS.bigSepS_elem_of_acc hk $$ Hs with ⟨Hk, -⟩
    iexfalso
    iapply oblShare_discharged_false k $$ [$Hk $Hd]
  · ipureintro
    exact hk

theorem thActive_done_false (i : ThreadId) : thActive i ⊢@{iProp B GF} thDone i -∗ False := by
  unfold thActive thDone
  iintro He Hd
  iapply OForest.exec_done_false i _ $$ [$He $Hd]

/-! ## Facts of the forest through the user's predicates -/

theorem parLe_owner (Ω : Obligations) (tc : Nat) (crashed : ThreadId → Prop) (p : Parent)
    (K : OblIds) (ℓ : Layer) :
    oforest Ω tc crashed ∗ OForest.kids p K ∗ parLe p ℓ ⊢@{iProp B GF}
      ⌜∃ (t : ThreadId) (ν : Measure), Ω.OwnedBelow p t (Measure.rep ℓ ν)⌝ := by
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
    exact ⟨t, μq + 1, ht, Ordinal.lt_of_le_of_lt hle (Measure.rep_lt_rep_add_one_of_le μq hℓ)⟩

theorem parBelow_owner (Ω : Obligations) (tc : Nat) (crashed : ThreadId → Prop) (p : Parent)
    (K : OblIds) (ℓ : Layer) :
    oforest Ω tc crashed ∗ OForest.kids p K ∗ parBelow p ℓ ⊢@{iProp B GF}
      ⌜∃ j : ThreadId, Ω.OwnedBelow p j (Measure.rep ℓ ▽)⌝ := by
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
    {K₁ K₂ D₂ : OblIds} {k : OblId} {j : ThreadId} {u π : Fuel} (hk : k ∈ K₁) (hu : 0 < u)
    (hp₂ : Ω.OwnedBelow p₂ j π) :
    osat Ω ∗ oforest Ω tc crashed ∗ OForest.kids p₁ K₁ ∗ OForest.kids p₂ K₂ ∗
        OForest.parBill p₂ D₂ ∗ OSat.fuel k u ∗ OSat.fuel k π
      ⊢@{iProp B GF} |==> ∃ Ω', ⌜Obligations.NoDischarge Ω Ω' ∧
        (∀ x, (get? Ω' x).isSome ↔ (get? Ω x).isSome) ∧
        k ∉ K₂⌝ ∗ osat Ω' ∗ oforest Ω' tc crashed ∗ OForest.kids p₁ (K₁ \ {k}) ∗
        OForest.kids p₂ ({k} ∪ K₂) ∗ OForest.parBill p₂ ({k} ∪ D₂) := by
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
    ihave Hπ := OForest.oblPiece_of_fuel hpiece $$ Hπ
    imod oforest_move_same hk ht (hp₂.mono hπk) D₂ $$ [$Hf $H₁ $H₂ $HB $Hπ]
      with ⟨%hkK, Hf, H₁, H₂, HB⟩
    imodintro
    iexists Ω
    iframe Hs Hf H₁ H₂ HB
    ipureintro
    exact ⟨Obligations.noDischarge_refl Ω, fun _ => Iff.rfl, hkK⟩
  · ihave Hπ := OForest.oblPiece_of_fuel hpiece $$ Hπ
    imod oforest_move_cross hk ht htj hu hp₂.ownedBy D₂ $$ [$Hs $Hf $H₁ $H₂ $HB $Hu $Hπ]
      with ⟨%Ω', %hΩ', Hs, Hf, H₁, H₂, HB⟩
    imodintro
    iexists Ω'
    iframe Hs Hf H₁ H₂ HB
    ipureintro
    exact hΩ'

theorem oforest_kids_rank (Ω : Obligations) (tc : Nat) (crashed : ThreadId → Prop) (S : OblIds)
    (kids : OblId → OblIds) :
    oforest Ω tc crashed ∗ ([∗set] k ∈ S, parKids (.obl k) (kids k)) ⊢@{iProp B GF}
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

theorem node_eq (j : ThreadId) :
    thActive j ∗ parKids (.thread j) ∅ ⊣⊢@{iProp B GF} OForest.node j := by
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

theorem thKids_alloc_threads (Ω : Obligations) (tc m : Nat) (crashed : ThreadId → Prop) :
    oforest Ω tc crashed ⊢@{iProp B GF} |==> (oforest Ω (tc + m) crashed ∗
      [∗list] j ∈ List.range' tc m,
        (⌜¬crashed j⌝ -∗ thActive j ∗ parKids (.thread j) ∅) ∗ OForest.bill j ∅) := by
  iintro Hf
  imod oforest_alloc_threads Ω tc m $$ Hf with ⟨Hf, Hl⟩
  imodintro
  iframe Hf
  iapply BigSepL.bigSepL_mono_of_forall ?_ $$ Hl
  intro _ j
  exact sep_mono_left (wand_mono_right (node_eq j).2)

end Lantana.Model.OPreds

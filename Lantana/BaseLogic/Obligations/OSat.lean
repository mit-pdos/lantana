/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Obligations.OSatGhost

/-! # The invariant of the obligations

The invariant `osat Ω` ties the obligation map `Ω` to the ghost state of the obligations
(`Lantana.BaseLogic.Obligations.OSatGhost`): `OSatWf` relates its authoritative maps to `Ω`
pointwise, and it holds `OSat.oblInv k g` for every obligation. The main lemmas allocate an
obligation (`osat_alloc_obl_assigned`), make it progress by spending cash (`osat_progress_one`,
`osat_progress`, `osat_chown_set`, `osat_progress_owner`) and discharge it (`osat_discharge`).
See `docs/model.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals Ordinal

/-! ## The invariant `osat` -/

/-- The authoritative maps `S` (statuses) and `Ns` (names) of `osat Ω` have the domain of `Ω`,
and `S` records the statuses of `Ω`. -/
structure OSatWf (Ω : Obligations) (S : OblMap Bool) (Ns : OblMap OblNames) : Prop where
  state : ∀ k, get? S k = (get? Ω k).map Obligation.isDischarged
  names : ∀ k, (get? Ns k).isSome = (get? Ω k).isSome

namespace OSatWf

variable {Ω : Obligations} {S : OblMap Bool} {Ns : OblMap OblNames}

theorem empty : OSatWf ∅ ∅ ∅ where
  state k := by simp [get?_empty]
  names k := by simp [get?_empty]

theorem state_none (h : OSatWf Ω S Ns) {k : OblId} (hk : get? Ω k = none) : get? S k = none := by
  simp [h.state k, hk]

theorem names_none (h : OSatWf Ω S Ns) {k : OblId} (hk : get? Ω k = none) : get? Ns k = none := by
  have := h.names k
  simp only [hk, Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
  exact this

theorem alloc (h : OSatWf Ω S Ns) (k : OblId) (g : Obligation) (ns : OblNames) :
    OSatWf (insert Ω k g) (insert S k g.isDischarged) (insert Ns k ns) where
  state j := by
    rw [get?_insert, get?_insert]
    split
    · rfl
    · exact h.state j
  names j := by
    rw [get?_insert, get?_insert]
    split
    · rfl
    · exact h.names j

/-- A change of an obligation that keeps its status. -/
theorem insert_same (h : OSatWf Ω S Ns) {k : OblId} {g g' : Obligation} (hk : get? Ω k = some g)
    (hg : g'.isDischarged = g.isDischarged) : OSatWf (insert Ω k g') S Ns where
  state j := by
    rw [get?_insert]
    split
    · next hkj => subst hkj; rw [h.state k, hk, Option.map_some, Option.map_some, hg]
    · exact h.state j
  names j := by
    rw [get?_insert]
    split
    · next hkj => subst hkj; rw [h.names k, hk]; rfl
    · exact h.names j

/-- The discharge of an obligation. -/
theorem discharge (h : OSatWf Ω S Ns) {k : OblId} {g : Obligation} (hk : get? Ω k = some g) :
    OSatWf (insert Ω k .discharged) (insert S k true) Ns where
  state j := by
    rw [get?_insert, get?_insert]
    split
    · rfl
    · exact h.state j
  names j := by
    rw [get?_insert]
    split
    · next hkj => subst hkj; rw [h.names k, hk]; rfl
    · exact h.names j

theorem assigned_of_state (h : OSatWf Ω S Ns) {k : OblId} (hk : get? S k = some false) :
    ∃ a t, get? Ω k = some (.assigned a t) := by
  rw [h.state k] at hk
  cases e : get? Ω k with
  | none => simp [e] at hk
  | some g =>
    cases g with
    | assigned a t => exact ⟨a, t, rfl⟩
    | discharged => simp [e] at hk

theorem discharged_of_state (h : OSatWf Ω S Ns) {k : OblId} (hk : get? S k = some true) :
    get? Ω k = some .discharged := by
  rw [h.state k] at hk
  cases e : get? Ω k with
  | none => simp [e] at hk
  | some g =>
    cases g with
    | assigned a t => simp [e] at hk
    | discharged => rfl

end OSatWf

/-! ### Pure lemmas for `osat_progress`

`osat_progress` makes the obligations of a submap `D` of `Ω` progress one by one. The condition
of the round is `(get? D k).isSome ∧ C k g`, evaluated on the values of the initial map `Ω`. -/

namespace Obligations

variable {C : OblId → Obligation → Prop}

private theorem condProgress_empty (Ω : Obligations) :
    CondProgress (fun k g => (get? (∅ : Obligations) k).isSome ∧ C k g) Ω Ω :=
  ⟨MapForall2.refl (fun _ _ => .inr ⟨by simp [get?_empty], rfl⟩) Ω, keep_refl Ω⟩

private theorem condProgress_get?_of_none {D Ω Ω₁ : Obligations} {i : OblId} {x : Obligation}
    (h₁ : CondProgress (fun k g => (get? D k).isSome ∧ C k g) Ω Ω₁) (hi : get? D i = none)
    (hΩi : get? Ω i = some x) : get? Ω₁ i = some x := by
  obtain ⟨y, hy, hr⟩ := MapForall2.lookup_left h₁.1 hΩi
  rcases hr with ⟨⟨hc, -⟩, -⟩ | ⟨-, rfl⟩
  · simp [hi] at hc
  · exact hy

private theorem condProgress_insert_step {D Ω Ω₁ : Obligations} {i : OblId} {a a' : Fuel}
    {o : ThreadId} (h₁ : CondProgress (fun k g => (get? D k).isSome ∧ C k g) Ω Ω₁)
    (hΩi : get? Ω i = some (.assigned a o)) (hCi : C i (.assigned a o)) (hlt : a' < a) :
    CondProgress (fun k g => (get? (insert D i (.assigned a o)) k).isSome ∧ C k g) Ω
      (insert Ω₁ i (.assigned a' o)) := by
  obtain ⟨hs, hkeep⟩ := h₁
  refine ⟨MapForall2.intro fun j => ?_, MapForall2.intro fun j => ?_⟩
  · by_cases hij : i = j
    · subst hij
      exact .inr ⟨_, _, hΩi, get?_insert_eq rfl,
        .inl ⟨⟨by simp [get?_insert_eq], hCi⟩, .inl hlt⟩⟩
    · rw [get?_insert_ne hij]
      rcases hs.inv j with ⟨e₁, e₂⟩ | ⟨g₁, g₂, e₁, e₂, hr⟩
      · exact .inl ⟨e₁, e₂⟩
      · refine .inr ⟨g₁, g₂, e₁, e₂, ?_⟩
        simpa only [get?_insert_ne hij] using hr
  · by_cases hij : i = j
    · subst hij
      exact .inr ⟨_, _, hΩi, get?_insert_eq rfl, trivial⟩
    · rw [get?_insert_ne hij]
      exact hkeep.inv j

private theorem condProgress_insert_skip {D Ω Ω₁ : Obligations} {i : OblId} {x : Obligation}
    (h₁ : CondProgress (fun k g => (get? D k).isSome ∧ C k g) Ω Ω₁) (hi : get? D i = none)
    (hΩi : get? Ω i = some x) (hnC : ¬C i x) :
    CondProgress (fun k g => (get? (insert D i x) k).isSome ∧ C k g) Ω Ω₁ := by
  refine ⟨condRel_congr_lookup h₁.1 fun j g hj => ?_, h₁.2⟩
  by_cases hij : i = j
  · subst hij
    rw [hΩi] at hj
    cases hj
    simp [hi, hnC]
  · simp [get?_insert_ne hij]

end Obligations

section Osat

variable {PROP : Type _} {G : GSig} [GhostG PROP G] [OSatGS_gen G]

/-- The invariant of the ghost state of obligations: the authoritative state map records the
statuses of `Ω`, the authoritative name map has the domain of `Ω`, and every obligation
satisfies `OSat.oblInv`. -/
def osat (Ω : Obligations) : PROP :=
  iprop(∃ S Ns, ⌜OSatWf Ω S Ns⌝ ∗ OSat.stateAuth S ∗ OSat.namesAuth Ns ∗
    [∗map] k ↦ g ∈ Ω, OSat.oblInv k g)


/-! ### Lookups -/

theorem osat_elem (Ω : Obligations) (k : OblId) :
    osat Ω ∗ OSat.elem k ⊢@{PROP} ⌜(get? Ω k).isSome⌝ := by
  unfold osat
  iintro ⟨⟨%S, %Ns, %hwf, -, HN, -⟩, He⟩
  icases OSat.elem_lookup Ns k $$ [$HN $He] with %h
  ipureintro
  rw [← hwf.names k]
  exact h

theorem osat_elem_lookup (Ω : Obligations) (k : OblId) :
    osat Ω ∗ OSat.elem k ⊢@{PROP} ⌜∃ a t, get? Ω k = some (.assigned a t)⌝ ∨
      (OSat.discharged k ∗ ⌜get? Ω k = some .discharged⌝) := by
  unfold osat
  iintro ⟨⟨%S, %Ns, %hwf, -, HN, HM⟩, He⟩
  icases OSat.elem_lookup Ns k $$ [$HN $He] with %h
  rw [hwf.names k] at h
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp h
  cases g with
  | assigned a t =>
    ileft
    ipureintro
    exact ⟨a, t, hg⟩
  | discharged =>
    iright
    icases BigSepM.bigSepM_lookup hg $$ HM with ⟨%β, -, %α, -, -, #Hd⟩
    iframe Hd
    ipureintro
    exact hg

/-- An assigned state is in `Ω`. -/
theorem osat_lookup_assigned (Ω : Obligations) (k : OblId) (q : Qp) :
    osat Ω ∗ OSat.assigned k q ⊢@{PROP} ⌜∃ a t, get? Ω k = some (.assigned a t)⌝ := by
  unfold osat
  iintro ⟨⟨%S, %Ns, %hwf, HS, -, -⟩, Ha⟩
  icases OSat.state_lookup_assigned S k q $$ [$HS $Ha] with %h
  ipureintro
  exact hwf.assigned_of_state h

/-- A discharged state is in `Ω`. -/
theorem osat_lookup_discharged (Ω : Obligations) (k : OblId) :
    osat Ω ∗ OSat.discharged k ⊢@{PROP} ⌜get? Ω k = some .discharged⌝ := by
  unfold osat
  iintro ⟨⟨%S, %Ns, %hwf, HS, -, -⟩, Hd⟩
  icases OSat.state_lookup_discharged S k $$ [$HS $Hd] with %h
  ipureintro
  exact hwf.discharged_of_state h

/-- The cash of an obligation is at most its model fuel. -/
theorem osat_fuel_le (Ω : Obligations) (x : OblId) (a : Fuel) :
    osat Ω ∗ OSat.fuel x a ⊢@{PROP}
      ⌜∀ f t, get? Ω x = some (.assigned f t) → a ≤ f⌝ := by
  unfold osat
  iintro ⟨⟨%S, %Ns, %hwf, -, -, HM⟩, Hf⟩
  cases hx : get? Ω x with
  | none =>
    ipureintro
    intro f t h
    cases h
  | some g =>
    cases g with
    | discharged =>
      ipureintro
      intro f t h
      cases h
    | assigned f t =>
      icases BigSepM.bigSepM_lookup hx $$ HM with ⟨%β, -, %α, Hsup, %hα⟩
      icases OSat.supply_fuel_le x α a 1 $$ [$Hsup $Hf] with %h
      ipureintro
      intro f' t' h'
      cases h'
      exact Ordinal.le_trans h hα.2

/-! ### Allocation -/

theorem osat_alloc_obl_assigned {Ω : Obligations} {k : OblId} (hk : get? Ω k = none) (α : Fuel)
    (t : ThreadId) :
    osat Ω ⊢@{PROP} |==> (osat (insert Ω k (.assigned α t)) ∗ OSat.bound k α ∗ OSat.elem k ∗
      OSat.assigned k 1 ∗ OSat.fuel k α ∗ ⌜Obligations.Alloc Ω (insert Ω k (.assigned α t))⌝) := by
  unfold osat
  iintro ⟨%S, %Ns, %hwf, HS, HN, HM⟩
  imod OSat.names_alloc (hwf.names_none hk) α α $$ HN with ⟨%ns, HN, #Hb, Hsup, Hf⟩
  imod OSat.state_insert_assigned (hwf.state_none hk) $$ HS with ⟨HS, Ha⟩
  imodintro
  isplitl [HS HN HM Hsup]
  · iexists insert S k false, insert Ns k ns
    isplitr
    · ipureintro
      exact hwf.alloc k (.assigned α t) ns
    iframe HS HN
    iapply (BigSepM.bigSepM_insert hk).mpr
    iframe HM
    iexists α
    iframe Hb
    iexists α
    iframe Hsup
    ipureintro
    exact ⟨Ordinal.le_rfl, Ordinal.le_rfl⟩
  iframe Hb Ha Hf
  isplitr
  · iapply OSat.bound_elem $$ Hb
  · ipureintro
    exact ⟨k, hk, _, rfl⟩

theorem osat_alloc_obl_discharged {Ω : Obligations} {k : OblId} (hk : get? Ω k = none) (α : Fuel) :
    osat Ω ⊢@{PROP} |==> (osat (insert Ω k .discharged) ∗ OSat.bound k α ∗ OSat.elem k ∗
      OSat.discharged k ∗ OSat.fuel k α ∗ ⌜Obligations.Alloc Ω (insert Ω k .discharged)⌝) := by
  unfold osat
  iintro ⟨%S, %Ns, %hwf, HS, HN, HM⟩
  imod OSat.names_alloc (hwf.names_none hk) α α $$ HN with ⟨%ns, HN, #Hb, Hsup, Hf⟩
  imod OSat.state_insert_discharged (hwf.state_none hk) $$ HS with ⟨HS, #Hd⟩
  imodintro
  isplitl [HS HN HM Hsup]
  · iexists insert S k true, insert Ns k ns
    isplitr
    · ipureintro
      exact hwf.alloc k .discharged ns
    iframe HS HN
    iapply (BigSepM.bigSepM_insert hk).mpr
    iframe HM
    iexists α
    iframe Hb
    iexists α
    iframe Hsup Hd
    ipureintro
    exact Ordinal.le_rfl
  iframe Hb Hd Hf
  isplitr
  · iapply OSat.bound_elem $$ Hb
  · ipureintro
    exact ⟨k, hk, _, rfl⟩

/-! ### Progress, owner change and discharge -/

/-- Spending positive cash makes an assigned obligation progress; its owner may change at the
same time, as the owner is part of the new `Ω`. -/
theorem osat_progress_one_owner {Ω : Obligations} {k : OblId} {a : Fuel} {t₁ : ThreadId}
    (t₂ : ThreadId) {c : Fuel} (hk : get? Ω k = some (.assigned a t₁)) (hc : 0 < c) :
    osat Ω ∗ OSat.fuel k c ⊢@{PROP} |==> ∃ a', osat (insert Ω k (.assigned a' t₂)) ∗
      ⌜Obligation.Progress (.assigned a t₁) (.assigned a' t₂)⌝ := by
  unfold osat
  iintro ⟨⟨%S, %Ns, %hwf, HS, HN, HM⟩, Hf⟩
  icases (BigSepM.bigSepM_delete hk).mp $$ HM with ⟨⟨%β, #Hb, %α, Hsup, %hα⟩, HM⟩
  imod OSat.supply_spend k α c 1 $$ [$Hsup $Hf] with ⟨%a₂, %ha₂, Hsup⟩
  have hlt : a₂ < α := by
    refine Ordinal.lt_of_lt_of_le (lt_nadd_of_pos_right a₂ hc) ?_
    rw [nadd_comm]
    exact ha₂
  imodintro
  iexists a₂
  isplitl
  · iexists S, Ns
    isplitr
    · ipureintro
      exact hwf.insert_same hk rfl
    iframe HS HN
    iapply BigSepM.bigSepM_insert_delete.mpr
    iframe HM
    iexists β
    iframe Hb
    iexists a₂
    iframe Hsup
    ipureintro
    exact ⟨Ordinal.le_trans (Ordinal.le_of_lt hlt) hα.1, Ordinal.le_rfl⟩
  · ipureintro
    exact Ordinal.lt_of_lt_of_le hlt hα.2

/-- Spending positive cash makes an assigned obligation progress. -/
theorem osat_progress_one {Ω : Obligations} {k : OblId} {a : Fuel} {t : ThreadId} {c : Fuel}
    (hk : get? Ω k = some (.assigned a t)) (hc : 0 < c) :
    osat Ω ∗ OSat.fuel k c ⊢@{PROP} |==> ∃ a', osat (insert Ω k (.assigned a' t)) ∗
      ⌜Obligation.Progress (.assigned a t) (.assigned a' t)⌝ :=
  osat_progress_one_owner t hk hc

/-- Discharge an obligation with its full assigned state. -/
theorem osat_discharge (Ω : Obligations) (k : OblId) :
    osat Ω ∗ OSat.assigned k 1 ⊢@{PROP} |==> (osat (insert Ω k .discharged) ∗
      OSat.discharged k ∗ ⌜∃ a t, get? Ω k = some (.assigned a t)⌝) := by
  unfold osat
  iintro ⟨⟨%S, %Ns, %hwf, HS, HN, HM⟩, Ha⟩
  icases OSat.state_lookup_assigned S k 1 $$ [$HS $Ha] with %hS
  obtain ⟨a, t, hk⟩ := hwf.assigned_of_state hS
  imod OSat.assigned_to_discharged S k $$ [$HS $Ha] with ⟨HS, #Hd⟩
  icases (BigSepM.bigSepM_delete hk).mp $$ HM with ⟨⟨%β, #Hb, %α, Hsup, %hα⟩, HM⟩
  imodintro
  isplitl [HS HN HM Hsup]
  · iexists insert S k true, Ns
    isplitr
    · ipureintro
      exact hwf.discharge hk
    iframe HS HN
    iapply BigSepM.bigSepM_insert_delete.mpr
    iframe HM
    iexists β
    iframe Hb
    iexists α
    iframe Hsup Hd
    ipureintro
    exact hα.1
  iframe Hd
  ipureintro
  exact ⟨a, t, hk⟩

/-- The obligations of a submap `D` of `Ω` that satisfy `C`, each with positive cash, progress;
the others stay. -/
private theorem osat_progress_sub (C : OblId → Obligation → Prop)
    (hC : ∀ k g, C k g → ∃ a o, g = .assigned a o) (D : Obligations) :
    ∀ Ω : Obligations, D ⊆ Ω →
      osat Ω ∗ ([∗map] k ↦ g ∈ D, (⌜C k g⌝ ∗ ∃ c, ⌜0 < c⌝ ∗ OSat.fuel k c) ∨ ⌜¬C k g⌝)
        ⊢@{PROP} |==> ∃ Ω', osat Ω' ∗
          ⌜Obligations.CondProgress (fun k g => (get? D k).isSome ∧ C k g) Ω Ω'⌝ := by
  induction D using LawfulFiniteMap.induction_on with
  | hemp =>
    intro Ω _
    iintro ⟨Hs, -⟩
    imodintro
    iexists Ω
    iframe Hs
    ipureintro
    exact Obligations.condProgress_empty Ω
  | hins i x D hi ih =>
    intro Ω hsub
    have hD : D ⊆ Ω := PartialMap.subset_trans (subset_insert hi) hsub
    have hΩi : get? Ω i = some x := hsub i x (get?_insert_eq rfl)
    iintro ⟨Hs, HD⟩
    icases (BigSepM.bigSepM_insert hi).mp $$ HD with ⟨Hi, HD⟩
    imod ih Ω hD $$ [$Hs $HD] with ⟨%Ω₁, Hs, %h₁⟩
    have hΩ₁i := Obligations.condProgress_get?_of_none h₁ hi hΩi
    icases Hi with (⟨%hCi, %c, %hc, Hf⟩ | %hnC)
    · obtain ⟨a, o, rfl⟩ := hC i x hCi
      imod osat_progress_one hΩ₁i hc $$ [$Hs $Hf] with ⟨%a', Hs, %hp⟩
      imodintro
      iexists insert Ω₁ i (.assigned a' o)
      iframe Hs
      ipureintro
      exact Obligations.condProgress_insert_step h₁ hΩi hCi hp
    · imodintro
      iexists Ω₁
      iframe Hs
      ipureintro
      exact Obligations.condProgress_insert_skip h₁ hi hΩi hnC

/-- The obligations that satisfy `C`, each with positive cash, progress; the others stay. -/
theorem osat_progress (Ω : Obligations) (C : OblId → Obligation → Prop)
    (hC : ∀ k g, C k g → ∃ a o, g = .assigned a o) :
    osat Ω ∗ ([∗map] k ↦ g ∈ Ω, (⌜C k g⌝ ∗ ∃ c, ⌜0 < c⌝ ∗ OSat.fuel k c) ∨ ⌜¬C k g⌝)
      ⊢@{PROP} |==> ∃ Ω', osat Ω' ∗ ⌜Obligations.CondProgress C Ω Ω'⌝ := by
  refine (osat_progress_sub C hC Ω Ω (PartialMap.subset_refl Ω)).trans (BIUpdate.mono ?_)
  iintro ⟨%Ω', Hs, %h⟩
  iexists Ω'
  iframe Hs
  ipureintro
  exact ⟨condRel_congr_lookup h.1 fun k g hk => by simp [hk], h.2⟩

/-! ### Owner changes

Owner changes and owner-preserving progress rounds of a set of obligations, by iterating
`osat_progress_one_owner`; a round keeps the owners only when it says so. -/

/-- The obligations of `S`, owned by `t`, each with positive cash, get the new owner `j` and less
fuel. -/
theorem osat_chown_set {Ω : Obligations} (S : OblIds) {t : ThreadId} (j : ThreadId)
    (hS : ∀ x, x ∈ S → Ω.ownerOf x = some t) :
    osat Ω ∗ ([∗set] x ∈ S, ∃ c, ⌜0 < c⌝ ∗ OSat.fuel x c) ⊢@{PROP}
      |==> ∃ Ω', osat Ω' ∗ ⌜ChownRel S t j Ω Ω'⌝ := by
  induction S using FiniteSet.set_ind with
  | hemp =>
    iintro ⟨Hs, -⟩
    imodintro
    iexists Ω
    iframe Hs
    ipureintro
    exact ChownRel.empty t j Ω
  | hadd x X hx ih =>
    have hX : ∀ y, y ∈ X → Ω.ownerOf y = some t := fun y hy =>
      hS y (LawfulSet.mem_insert.2 (.inr hy))
    obtain ⟨a, ha⟩ := Obligations.ownerOf_eq_some.1 (hS x (LawfulSet.mem_insert.2 (.inl rfl)))
    iintro ⟨Hs, Hu⟩
    icases (BigSepS.bigSepS_insert hx).mp $$ Hu with ⟨⟨%c, %hc, Hf⟩, Hu⟩
    imod ih hX $$ [$Hs $Hu] with ⟨%Ω₁, Hs, %h₁⟩
    have hx₁ : get? Ω₁ x = some (.assigned a t) := (h₁.1 x hx).trans ha
    imod osat_progress_one_owner j hx₁ hc $$ [$Hs $Hf] with ⟨%a', Hs, %hpr⟩
    imodintro
    iexists insert Ω₁ x (.assigned a' j)
    iframe Hs
    ipureintro
    exact ChownRel.insert hx h₁ hx₁ hpr

/-- The obligations of thread `i`, each with positive cash, make progress and keep their owner:
a progress round of `i` as `oforest_step` needs it. -/
theorem osat_progress_owner {Ω : Obligations} (i : ThreadId) (G : OblIds)
    (hG : ∀ x, x ∈ G ↔ Ω.ownerOf x = some i) :
    osat Ω ∗ ([∗set] x ∈ G, ∃ c, ⌜0 < c⌝ ∗ OSat.fuel x c) ⊢@{PROP}
      |==> ∃ Ω', osat Ω' ∗
        ⌜Obligations.CondProgress (Obligation.CondOwner i) Ω Ω' ∧
          ∀ x, Ω'.ownerOf x = Ω.ownerOf x⌝ := by
  iintro H
  imod osat_chown_set G i (fun x hx => (hG x).1 hx) $$ H with ⟨%Ω', Hs, %h⟩
  imodintro
  iexists Ω'
  iframe Hs
  ipureintro
  exact ⟨h.condProgress fun x hx => (hG x).2 hx, h.ownerOf_self⟩

end Osat

/-- The ghost names of the ghost state of obligations. -/
structure OSatNames where
  /-- The ghost name of the state map. -/
  state : GName
  /-- The ghost name of the map of per-obligation names. -/
  names : GName

/-- The ghost state of obligations at the names `γ`, over the world's cameras. -/
@[reducible] def OSatGS_gen.ofNames {G : GSig} [OSatGpreS_gen G] (γ : OSatNames) :
    OSatGS_gen G where
  stateName := γ.state
  namesName := γ.names

/-- Allocation of the ghost state of obligations, with no obligation, at names `γ`. -/
theorem osat_alloc_names {PROP : Type _} {G : GSig} [GhostG PROP G] [OSatGpreS_gen G] :
    ⊢@{PROP} |==> ∃ γ : OSatNames, letI := OSatGS_gen.ofNames (G := G) γ; osat ∅ := by
  imod ghost_map_alloc_empty (G := G) (K := OblId) (V := Bool) with ⟨%γs, HS⟩
  imod ghost_map_alloc_empty (G := G) (K := OblId) (V := OblNames) with ⟨%γn, HN⟩
  imodintro
  iexists ⟨γs, γn⟩
  unfold osat OSat.stateAuth OSat.namesAuth
  iexists ∅, ∅
  iframe HS HN
  isplitr
  · ipureintro
    exact OSatWf.empty
  · iapply BigSepM.bigSepM_empty.mpr
    iempintro

/-- Allocation of the ghost state of obligations, with no obligation. -/
theorem osat_alloc {PROP : Type _} {G : GSig} [GhostG PROP G] [OSatGpreS_gen G] :
    ⊢@{PROP} |==> ∃ _ : OSatGS_gen G, osat ∅ := by
  imod osat_alloc_names (PROP := PROP) with ⟨%γ, H⟩
  imodintro
  iexists OSatGS_gen.ofNames γ
  iexact H

end Lantana.Model

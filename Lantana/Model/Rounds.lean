/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.ForestPreds
public import Lantana.Model.Update

/-! # The forest operations as model updates

The operations on the forest, each a round of the model update `mupdBase β d n` under any bound
and decoder: creation, moves and discharge of obligations, the bills, checks of witnesses, the
rank of a forest, the allocation of a fairness witness, and the stages of the two rounds of a
physical step. See `docs/model.md`, §2, §5 and §6.

## Main statements
`OPreds.obl_new_mupdBase`, `OPreds.obl_discharge_mupdBase`, `OPreds.mprog_step_bill`,
`OPreds.mphys_step_kids` -/

@[expose] public noncomputable section

namespace Lantana.Model.OPreds

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals Ordinal
open Fairness.FairnessAssumption (CounterMove GrantsOnly)
open scoped Lantana.Measure

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B]

/-! ## Witness credits and forked threads -/

section Helpers

private theorem witLayer_cred_or (r : OblId) (a : Fuel) :
    (∃ ℓ, witLayer r ℓ) ∗ (OWit.cred ModelIn.wit r a ∨ OSat.discharged r) ⊢@{iProp B GF}
      witCred r a ∨ oblDischarged r := by
  unfold witCred oblDischarged
  iintro ⟨⟨%ℓ, Hw⟩, Hc⟩
  ihave #He := witLayer_elem r ℓ $$ Hw
  icases Hc with (Hc | Hd)
  · ileft
    iframe Hc
    iexact He
  · iright
    iframe Hd
    iexact He

private theorem bigSepS_witLayer_cred_or (R : OblIds) (a : Fuel) :
    ([∗set] r ∈ R, ∃ ℓ, witLayer r ℓ) ∗
        ([∗set] r ∈ R, OWit.cred ModelIn.wit r a ∨ OSat.discharged r) ⊢@{iProp B GF}
      [∗set] r ∈ R, witCred r a ∨ oblDischarged r :=
  BigSepS.bigSepS_sep.mpr.trans (BigSepS.bigSepS_mono_of_forall fun r => witLayer_cred_or r a)

private theorem forked_pieces {tc₁ m : Nat} {crashed : ThreadId → Prop}
    (hcr : ∀ j, tc₁ ≤ j → ¬crashed j) :
    ([∗list] j ∈ List.range' tc₁ m,
        (⌜¬crashed j⌝ -∗ thActive j ∗ parKids (.thread j) ∅) ∗ OForest.bill j ∅) ⊢@{iProp B GF}
      [∗list] j ∈ List.range' tc₁ m, thActive j ∗ parKids (.thread j) ∅ ∗ OForest.bill j ∅ :=
  BigSepL.bigSepL_mono fun {_ j} hj => by
    have hle := (List.mem_range'_1.1 (List.mem_of_getElem? hj)).1
    iintro ⟨Hn, Hb⟩
    icases Hn $$ %(hcr j hle) with ⟨He, Hk⟩
    iframe He Hk Hb

end Helpers

variable {U : Type 3 → Type 3} [InvIn GF U] {β : Bound Ordinal.{2}}
  {d : Label Ordinal.{2} B GF U → iProp B GF}

/-! ## Round templates -/

section Rounds

/-- A round that may change the obligations without discharge, keeping their domain, on the
forest at any view. -/
theorem mupdBase_model_round (n : Nat) (P : iProp B GF) :
    (∀ (Ω : Obligations) (tc : Nat) (crashed : ThreadId → Prop),
      osat Ω ∗ oforest Ω tc crashed ==∗ ∃ Ω' : Obligations,
        ⌜Obligations.NoDischarge Ω Ω' ∧ ∀ x, (get? Ω' x).isSome ↔ (get? Ω x).isSome⌝ ∗
        osat Ω' ∗ oforest Ω' tc crashed ∗ P) ⊢ mupdBase β d n P := by
  iintro H
  iapply mupdBase_noDischarge_step
  iintro %h %i %Ω₁ %W₁ %FW %tc %crashed HM
  unfold modelInterp
  icases HM with ⟨HH, Hs, Hf, Hw, HFW, %hI₁⟩
  imod H $$ %Ω₁ %tc %crashed [$Hs $Hf] with ⟨%Ω₂, %⟨hnd, hdom⟩, Hs, Hf, HP⟩
  imod modelHistoryInterp_step h i (Nat.le_refl n) hnd.stayOrStep.le $$ HH with HH
  imodintro
  iexists Ω₂
  isplitr
  · ipureintro
    exact hnd
  iintro %W₂ %⟨hW, hI₂⟩
  have hmono : W₁.Mono W₂ := hW.mono fun k hk =>
    (hI₁.dom k).1 ((hdom k).1 ((hI₂.dom k).2 hk))
  imodintro
  iframe HH Hs Hf HFW
  isplitl [Hw]
  · isplitl [Hw]
    · iapply owit_mono hmono $$ Hw
    · ipureintro
      exact hI₂
  · iapply mupdBase_intro
    iexact HP

/-- A round that changes only ghost state, on the forest at any view. -/
theorem mupdBase_ghost_round (n : Nat) (P : iProp B GF) :
    (∀ (Ω : Obligations) (tc : Nat) (crashed : ThreadId → Prop),
        osat Ω ∗ oforest Ω tc crashed ==∗ osat Ω ∗ oforest Ω tc crashed ∗ P) ⊢
      mupdBase β d n P := by
  iintro H
  iapply mupdBase_model_round
  iintro %Ω %tc %crashed HΩ
  imod H $$ %Ω %tc %crashed HΩ with ⟨Hs, Hf, HP⟩
  imodintro
  iexists Ω
  iframe Hs Hf HP
  ipureintro
  exact ⟨Obligations.noDischarge_refl Ω, fun _ => Iff.rfl⟩

end Rounds

/-! ## The forest operations as model updates -/

section Operations

theorem thread_terminate_mupdBase (n : Nat) (i : ThreadId) :
    thActive i ⊢@{iProp B GF} parKids (.thread i) ∅ -∗ mupdBase β d n (thDone i) := by
  unfold thActive parKids thDone
  iintro He ⟨-, Hk, -⟩
  iapply mupdBase_ghost_round
  iintro %Ω %tc %crashed ⟨Hs, Hf⟩
  imod oforest_exec_to_done Ω tc i $$ [$Hf $He $Hk] with ⟨Hf, Hd⟩
  imodintro
  iframe Hs Hf Hd

private theorem witnesses_mono_new {Ω₁ : Obligations} {W₁ W₂ : Witnesses} {k : OblId}
    {g : Obligation} (hI₁ : OWitInvFair Ω₁ W₁) (hW : W₁.NoDischarge W₂)
    (hI₂ : OWitInvFair (insert Ω₁ k g) W₂) :
    Witnesses.Mono (insert W₁ k (match g with
      | .assigned a _ => .assigned (fairMeasureUb a)
      | .discharged => .discharged)) W₂ :=
  Witnesses.noDischarge_insert_mono hI₁ hW hI₂ fun w₂ hw₂ => by
    have hr := MapForall2.lookup hI₂ (get?_insert_eq rfl) hw₂
    cases g <;> cases w₂ <;> simp_all [OWitRel, Witness.NoDischargeLe]

private theorem get?_none_witnesses {Ω : Obligations} {W : Witnesses} {k : OblId}
    (hI : OWitInvFair Ω W) (hk : get? Ω k = none) : get? W k = none := by
  have h := hI.dom k
  rw [hk] at h
  cases e : get? W k
  · rfl
  · simp [e] at h

/-- A new live obligation below `p`, with the owner of `p`, added to the bill of `p`. -/
theorem obl_new_mupdBase (n : Nat) (p : Parent) (K D : OblIds) (ℓ : Layer) (μ : Measure) :
    parLe p ℓ ⊢@{iProp B GF} parKids p K -∗ OForest.parBill p D -∗
      mupdBase β d n iprop(∃ k : OblId, ⌜k ∉ K⌝ ∗ parKids p (K.insert k) ∗
        OForest.parBill p (D.insert k) ∗ parKids (.obl k) ∅ ∗ oblAssigned k 1 ∗ oblFuel k ℓ μ ∗
        witLayer k ℓ) := by
  unfold parKids
  iintro Hb ⟨Hx, Hk, Hs⟩ HB
  iapply mupdBase_noDischarge_step
  iintro %h %i %Ω₁ %W₁ %FW %tc %crashed HM
  unfold modelInterp
  icases HM with ⟨HH, Hos, Hf, Hw, HFW, %hI₁⟩
  icases parLe_owner Ω₁ tc crashed p K ℓ $$ [$Hf $Hk $Hb] with %⟨t, ν, hpt⟩
  have hk := NatMap.get?_fresh Ω₁
  have hkW := get?_none_witnesses hI₁ hk
  have hpiece : ∀ q, p = .obl q → Ω₁.fuelOf q < Measure.rep ℓ ν := by
    rintro q rfl
    exact hpt.2
  have hrep : Measure.rep ℓ ((1 + ▽) * μ + ▽ + ν) =
      modelFuel ℓ μ +ₕ Measure.rep ℓ ▽ +ₕ Measure.rep ℓ ν := by
    rw [Measure.rep_add, Measure.rep_add]
    rfl
  imod osat_alloc_obl_assigned hk (modelFuel ℓ μ +ₕ Measure.rep ℓ ▽ +ₕ Measure.rep ℓ ν) t
    $$ Hos with ⟨Hos, #Hβ, #He, Ha, Hfu, -⟩
  icases (OSat.fuel_split Ω₁.fresh _ _).mp $$ Hfu with ⟨Hfu, Hπ⟩
  icases (OSat.fuel_split Ω₁.fresh _ _).mp $$ Hfu with ⟨Hfu, -⟩
  ihave Hπ := OForest.oblPiece_of_fuel hpiece $$ Hπ
  imod oforest_alloc_obl hk (hpt.mono (le_nadd_self _ _)) Ordinal.le_rfl D $$ [$Hf $Hk $HB $Hβ $Hπ]
    with ⟨Hf, %hkK, Hk, HB, Hkk⟩
  imod owit_alloc_witness_assigned hkW
    (fairMeasureUb (modelFuel ℓ μ +ₕ Measure.rep ℓ ▽ +ₕ Measure.rep ℓ ν)) $$ Hw with ⟨Hw, #Hwb⟩
  have hnd := Obligations.noDischarge_insert_fresh (.assigned
    (modelFuel ℓ μ +ₕ Measure.rep ℓ ▽ +ₕ Measure.rep ℓ ν) t) hk
  imod modelHistoryInterp_step h i (Nat.le_refl n) hnd.stayOrStep.le $$ HH with HH
  icases (oblAssigned_shares Ω₁.fresh).mp $$ [$He $Ha] with ⟨Ha, Hsh₁, Hsh₂⟩
  imodintro
  iexists _
  isplitr
  · ipureintro
    exact hnd
  iintro %W₂ %⟨hW, hI₂⟩
  imodintro
  iframe HH Hos Hf HFW
  isplitl [Hw]
  · isplitl [Hw]
    · iapply owit_mono (witnesses_mono_new hI₁ hW hI₂) $$ Hw
    · ipureintro
      exact hI₂
  iapply mupdBase_intro
  iexists Ω₁.fresh
  isplitr
  · ipureintro
    exact hkK
  isplitl [Hx Hk Hs Hsh₁]
  · iframe Hx
    isplitl [Hk]
    · rw [OblIds.insert_eq_singleton_union]
      iexact Hk
    · iapply (OblIds.bigSepS_insert hkK).mpr
      iframe Hsh₁ Hs
  isplitl [HB]
  · rw [OblIds.insert_eq_singleton_union]
    iexact HB
  isplitl [Hkk Hsh₂]
  · iframe Hsh₂ Hkk
    iapply BigSepS.bigSepS_empty.mpr
    iempintro
  iframe Ha
  unfold oblFuel oblFuelVal witLayer witBoundVal
  isplitl [Hfu]
  · iframe Hfu
    iexact He
  isplitl []
  · iexists (1 + ▽) * μ + ▽ + ν
    rw [hrep]
    isplitl []
    · iexact He
    · iexact Hwb
  · iexists (1 + ▽) * μ + ▽ + ν
    rw [hrep]
    iexact Hβ

theorem obl_new_discharged_mupdBase (n : Nat) (ℓ : Layer) :
    ⊢@{iProp B GF} mupdBase β d n iprop(∃ k : OblId, oblDischarged k ∗ witLayer k ℓ) := by
  iapply mupdBase_noDischarge_step
  iintro %h %i %Ω₁ %W₁ %FW %tc %crashed HM
  unfold modelInterp
  icases HM with ⟨HH, Hos, Hf, Hw, HFW, %hI₁⟩
  have hk := NatMap.get?_fresh Ω₁
  have hkW := get?_none_witnesses hI₁ hk
  imod osat_alloc_obl_discharged hk (Measure.rep ℓ 1) $$ Hos with ⟨Hos, #Hβ, #He, #Hd, -, -⟩
  imod owit_alloc_witness_discharged hkW (fairMeasureUb (Measure.rep ℓ 1)) $$ [$Hw $Hd]
    with ⟨Hw, #Hwb⟩
  ihave Hf := oforest_alloc_discharged hk $$ Hf
  have hnd := Obligations.noDischarge_insert_fresh .discharged hk
  imod modelHistoryInterp_step h i (Nat.le_refl n) hnd.stayOrStep.le $$ HH with HH
  imodintro
  iexists _
  isplitr
  · ipureintro
    exact hnd
  iintro %W₂ %⟨hW, hI₂⟩
  imodintro
  iframe HH Hos Hf HFW
  isplitl [Hw]
  · isplitl [Hw]
    · iapply owit_mono (witnesses_mono_new hI₁ hW hI₂) $$ Hw
    · ipureintro
      exact hI₂
  iapply mupdBase_intro
  iexists Ω₁.fresh
  unfold oblDischarged witLayer witBoundVal
  isplitl []
  · isplitl []
    · iexact He
    · iexact Hd
  isplitl []
  · iexists 1
    isplitl []
    · iexact He
    · iexact Hwb
  · iexists 1
    iexact Hβ

/-- The obligation `k` moves with its subtree from `p₁` to `p₂`, added to the bill of `p₂`, for
one unit of fuel at a layer that dominates `p₂`. -/
theorem obl_move_mupdBase (n : Nat) (p₁ p₂ : Parent) (K₁ K₂ D₂ : OblIds) (k : OblId) (ℓ : Layer)
    (hk : k ∈ K₁) :
    parBelow p₂ ℓ ⊢@{iProp B GF} parKids p₁ K₁ -∗ parKids p₂ K₂ -∗ OForest.parBill p₂ D₂ -∗
      oblFuel k ℓ 1 -∗
      mupdBase β d n iprop(⌜k ∉ K₂⌝ ∗ parKids p₁ (K₁.erase k) ∗ parKids p₂ (K₂.insert k) ∗
        OForest.parBill p₂ (D₂.insert k)) := by
  unfold parKids oblFuel oblFuelVal
  rw [modelFuel_one]
  iintro Hb ⟨Hx₁, Hk₁, Hs₁⟩ ⟨Hx₂, Hk₂, Hs₂⟩ HB ⟨-, Hfk⟩
  icases (OblIds.bigSepS_erase hk).mp $$ Hs₁ with ⟨Hsk, Hs₁⟩
  icases (OSat.fuel_split k _ _).mp $$ Hfk with ⟨Hu, Hπ⟩
  iapply mupdBase_model_round
  iintro %Ω %tc %crashed ⟨Hs, Hf⟩
  icases parBelow_owner Ω tc crashed p₂ K₂ ℓ $$ [$Hf $Hk₂ $Hb] with %⟨j, hj⟩
  imod oforest_move hk zero_lt_one hj $$ [$Hs $Hf $Hk₁ $Hk₂ $HB $Hu $Hπ]
    with ⟨%Ω', %⟨hnd, hdom, hkK⟩, Hs, Hf, Hk₁, Hk₂, HB⟩
  imodintro
  iexists Ω'
  isplitr
  · ipureintro
    exact ⟨hnd, hdom⟩
  iframe Hs Hf
  isplitr
  · ipureintro
    exact hkK
  isplitl [Hx₁ Hk₁ Hs₁]
  · iframe Hx₁ Hs₁
    rw [OblIds.erase_eq_diff]
    iexact Hk₁
  isplitl [Hx₂ Hk₂ Hs₂ Hsk]
  · iframe Hx₂
    isplitl [Hk₂]
    · rw [OblIds.insert_eq_singleton_union]
      iexact Hk₂
    · iapply (OblIds.bigSepS_insert hkK).mpr
      iframe Hsk Hs₂
  · rw [OblIds.insert_eq_singleton_union]
    iexact HB

/-- A grandchild `x`, child of `k`, moves up to the parent `p` of `k`, added to the bill of `p`. -/
theorem obl_move_up_mupdBase (n : Nat) (p : Parent) (K D : OblIds) (k : OblId) (Kk : OblIds)
    (x : OblId) (hk : k ∈ K) (hx : x ∈ Kk) :
    parKids p K ⊢@{iProp B GF} OForest.parBill p D -∗ parKids (.obl k) Kk -∗
      mupdBase β d n iprop(⌜x ∉ K⌝ ∗ parKids p (K.insert x) ∗ OForest.parBill p (D.insert x) ∗
        parKids (.obl k) (Kk.erase x)) := by
  unfold parKids
  iintro ⟨Hx, Hp, Hs⟩ HB ⟨Hxk, Hk, Hsk⟩
  icases (OblIds.bigSepS_erase hx).mp $$ Hsk with ⟨Hsx, Hsk⟩
  iapply mupdBase_ghost_round
  iintro %Ω %tc %crashed ⟨Hos, Hf⟩
  imod oforest_move_up hk hx D $$ [$Hf $Hp $HB $Hk] with ⟨%hxK, Hf, Hp, HB, Hk⟩
  imodintro
  iframe Hos Hf
  isplitr
  · ipureintro
    exact hxK
  isplitl [Hx Hp Hs Hsx]
  · iframe Hx
    isplitl [Hp]
    · rw [OblIds.insert_eq_singleton_union]
      iexact Hp
    · iapply (OblIds.bigSepS_insert hxK).mpr
      iframe Hsx Hs
  isplitl [HB]
  · rw [OblIds.insert_eq_singleton_union]
    iexact HB
  · iframe Hxk Hsk
    rw [OblIds.erase_eq_diff]
    iexact Hk

/-! ### Bills -/

theorem bill_kids_subset_mupdBase (n : Nat) (i : ThreadId) (D K : OblIds) :
    OForest.bill i D ⊢@{iProp B GF} parKids (.thread i) K -∗
      mupdBase β d n iprop(⌜K ⊆ D⌝ ∗ OForest.bill i D ∗ parKids (.thread i) K) := by
  unfold parKids
  iintro Hb ⟨Hx, Hk, Hs⟩
  iapply mupdBase_ghost_round
  iintro %Ω %tc %crashed ⟨Hos, Hf⟩
  icases oforest_bill_kids Ω tc i D K $$ [$Hf $Hb $Hk] with %h
  imodintro
  iframe Hos Hf Hb Hx Hk Hs
  ipureintro
  exact h

theorem bill_resync_mupdBase (n : Nat) (i : ThreadId) (D K : OblIds) :
    OForest.bill i D ⊢@{iProp B GF} parKids (.thread i) K -∗
      mupdBase β d n iprop(OForest.bill i K ∗ parKids (.thread i) K) := by
  unfold parKids
  iintro Hb ⟨Hx, Hk, Hs⟩
  iapply mupdBase_ghost_round
  iintro %Ω %tc %crashed ⟨Hos, Hf⟩
  imod oforest_bill_resync Ω tc i D K $$ [$Hf $Hb $Hk] with ⟨Hf, Hb, Hk⟩
  imodintro
  iframe Hos Hf Hb Hx Hk Hs

theorem bill_erase_discharged_mupdBase (n : Nat) (i : ThreadId) (D : OblIds) (k : OblId) :
    OForest.bill i D ⊢@{iProp B GF} oblDischarged k -∗
      mupdBase β d n iprop(OForest.bill i (D.erase k)) := by
  unfold oblDischarged
  iintro Hb ⟨-, Hd⟩
  iapply mupdBase_ghost_round
  iintro %Ω %tc %crashed ⟨Hos, Hf⟩
  icases osat_lookup_discharged Ω k $$ [$Hos $Hd] with %hk
  have hlive : ¬Ω.Live k := fun ⟨_, _, h⟩ => by
    rw [hk] at h
    cases h
  imod oforest_bill_erase hlive i D $$ [$Hf $Hb] with ⟨Hf, Hb⟩
  imodintro
  iframe Hos Hf
  rw [OblIds.erase_eq_diff]
  iexact Hb

/-! ### Witness checks -/

theorem obl_check_witnesses_mupdBase (n : Nat) (R : OblIds) :
    ([∗set] r ∈ R, ∃ ℓ, witLayer r ℓ) ⊢@{iProp B GF}
      mupdBase β d n iprop([∗set] r ∈ R, witCred r 0 ∨ oblDischarged r) := by
  iintro #HR
  iapply mupdBase_noDischarge_step
  iintro %h %i %Ω₁ %W₁ %FW %tc %crashed HM
  unfold modelInterp
  icases HM with ⟨HH, Hos, Hf, Hw, HFW, %hI₁⟩
  icases osat_elems Ω₁ R $$ [$Hos $HR] with %hR
  icases owit_get_credit_zero W₁ $$ Hw with ⟨Hw, Hc⟩
  have hpt : ∀ k w, get? W₁ k = some w → k ∈ R →
      OWit.witCreditZero ModelIn.wit k w ⊢@{iProp B GF}
        OWit.cred ModelIn.wit k 0 ∨ OSat.discharged k := by
    intro k w _ _
    cases w with
    | assigned b => exact BI.or_intro_l
    | discharged => exact BI.or_intro_r
  ihave Hc := bigSepM_restrict W₁ R (fun r hr => (hI₁.dom r).1 (hR r hr)) hpt $$ Hc
  imod modelHistoryInterp_step h i (Nat.le_refl n) (Obligations.le_refl Ω₁) $$ HH with HH
  imodintro
  iexists Ω₁
  isplitr
  · ipureintro
    exact Obligations.noDischarge_refl Ω₁
  iintro %W₂ %⟨hW, hI₂⟩
  imodintro
  iframe HH Hos Hf HFW
  isplitl [Hw]
  · isplitl [Hw]
    · iapply owit_mono (Witnesses.stayOrStep_same_mono hI₁ hW.stayOrStep hI₂) $$ Hw
    · ipureintro
      exact hI₂
  iapply mupdBase_intro
  iapply bigSepS_witLayer_cred_or R 0
  isplitr [Hc]
  · iexact HR
  · iexact Hc

theorem obl_check_witness_mupdBase (n : Nat) (r : OblId) (ℓ : Layer) :
    witLayer r ℓ ⊢@{iProp B GF} mupdBase β d n iprop(witCred r 0 ∨ oblDischarged r) := by
  have h₁ : ([∗set] x ∈ ({r} : OblIds), witCred x 0 ∨ oblDischarged x) ⊢@{iProp B GF}
      witCred r 0 ∨ oblDischarged r :=
    (BigSepS.bigSepS_singleton
      (Φ := fun x => (iprop(witCred x 0 ∨ oblDischarged x) : iProp B GF))).mp
  have h₂ : witLayer r ℓ ⊢@{iProp B GF} [∗set] x ∈ ({r} : OblIds), ∃ ℓ, witLayer x ℓ :=
    (BI.exists_intro (Ψ := fun ℓ => (witLayer r ℓ : iProp B GF)) ℓ).trans
      (BigSepS.bigSepS_singleton
        (Φ := fun x => (iprop(∃ ℓ, witLayer x ℓ) : iProp B GF))).mpr
  exact h₂.trans ((obl_check_witnesses_mupdBase n {r}).trans (mupdBase_mono h₁))

/-! ### Discharge -/

/-- Discharge of a leaf `k` below `p`: the only round that discharges (`Obligations.StayOrStep`). -/
theorem obl_discharge_mupdBase (n : Nat) (p : Parent) (K : OblIds) (k : OblId) (hk : k ∈ K) :
    parKids p K ⊢@{iProp B GF} parKids (.obl k) ∅ -∗ oblAssigned k 1 -∗
      mupdBase β d n iprop(parKids p (K.erase k) ∗ oblDischarged k) := by
  unfold parKids
  iintro ⟨Hx, Hp, Hs⟩ ⟨Hsh₁, Hkk, -⟩ Ha
  icases (OblIds.bigSepS_erase hk).mp $$ Hs with ⟨Hsh₂, Hs⟩
  icases (oblAssigned_shares k).mpr $$ [$Ha $Hsh₁ $Hsh₂] with ⟨#He, Ha⟩
  iapply (mupdBase_unfold n _).2
  unfold mupdPre
  iright
  iintro %h %i %Ω₁ %W₁ %FW %tc %crashed HM
  unfold modelInterp
  icases HM with ⟨HH, Hos, Hf, Hw, HFW, %hI₁⟩
  imod osat_discharge Ω₁ k $$ [$Hos $Ha] with ⟨Hos, #Hd, %⟨a, t, hk₁⟩⟩
  imod oforest_discharge_obl hk $$ [$Hf $Hp $Hkk] with ⟨Hf, Hp⟩
  obtain ⟨w, hw, hr⟩ := MapForall2.lookup_left hI₁ hk₁
  obtain ⟨b, rfl⟩ : ∃ b, w = .assigned b := by
    cases w with
    | assigned b => exact ⟨b, rfl⟩
    | discharged => simp [OWitRel] at hr
  ihave Hw := owit_discharge hw $$ [$Hw $Hd]
  have hlef := Obligations.stayOrStep_insert_step (g₂ := .discharged) hk₁ (.inr trivial)
  imod modelHistoryInterp_step h i (Nat.le_refl n) hlef.le $$ HH with HH
  imodintro
  iexists _, ∅
  isplitr
  · ipureintro
    exact ⟨hlef, fun k hk => by simp [get?_empty] at hk⟩
  iintro %W₂ %FW₂ %⟨hW, hI₂, hext⟩
  obtain rfl := FairWitnesses.extends_empty_iff.mp hext
  imodintro
  iframe HH Hos Hf HFW
  isplitl [Hw]
  · isplitl [Hw]
    · iapply owit_mono (Witnesses.stayOrStep_discharge_mono hI₁ hW hI₂) $$ Hw
    · ipureintro
      exact hI₂
  iapply mupdBase_intro
  isplitl [Hx Hp Hs]
  · iframe Hx Hs
    rw [OblIds.erase_eq_diff]
    iexact Hp
  · unfold oblDischarged
    isplitl []
    · iexact He
    · iexact Hd

/-- A rank of the obligations of `S` growing from parent to child, read from the model: the
fuel. -/
theorem kids_rank_mupdBase (n : Nat) (S : OblIds) (kids : OblId → OblIds) :
    ([∗set] k ∈ S, parKids (.obl k) (kids k)) ⊢@{iProp B GF}
      mupdBase β d n iprop(⌜∃ r : OblId → Fuel, ∀ k, k ∈ S → ∀ x, x ∈ kids k → r k < r x⌝ ∗
        [∗set] k ∈ S, parKids (.obl k) (kids k)) := by
  iintro HS
  iapply mupdBase_ghost_round
  iintro %Ω %tc %crashed ⟨Hos, Hf⟩
  icases oforest_kids_rank Ω tc crashed S kids $$ [$Hf $HS] with %h
  imodintro
  iframe Hos Hf HS
  ipureintro
  exact ⟨Ω.fuelOf, h⟩

/-! ### Fairness witnesses -/

theorem fair_alloc_mupdBase (n : Nat) (f : Idx) (e' : Nat) :
    OFair.granted f e' ⊢@{iProp B GF}
      mupdBase β d n iprop(∃ k e, ⌜e' ≤ e⌝ ∗ OFair.wit k f e) := by
  iintro #Hg
  iapply (mupdBase_unfold n _).2
  unfold mupdPre
  iright
  iintro %h %i %Ω₁ %W₁ %FW₁ %tc %crashed HM
  unfold modelInterp
  icases HM with ⟨HH, Hos, Hf, Hw, HFW, %hI₁⟩
  imod modelHistoryInterp_step h i (Nat.le_refl n) (Obligations.le_refl Ω₁) $$ HH with HH
  imodintro
  iexists Ω₁, insert ∅ (NatMap.fresh FW₁) f
  isplitr
  · ipureintro
    refine ⟨Obligations.stayOrStep_refl Ω₁, fun k hk => ?_⟩
    by_cases hkk : NatMap.fresh FW₁ = k
    · subst hkk
      exact NatMap.get?_fresh FW₁
    · rw [get?_insert_ne hkk, get?_empty] at hk
      cases hk
  iintro %W₂ %FW₂ %⟨hW, hI₂, hext⟩
  ihave HG : [∗map] k ↦ g ∈ (insert ∅ (NatMap.fresh FW₁) f : FairWitMap Idx),
      OFair.granted g e' $$ [Hg]
  · iapply (BigSepM.bigSepM_insert (get?_empty _)).mpr
    iframe Hg
    iapply BigSepM.bigSepM_empty.mpr
    iempintro
  imod ofair_extends hext (fun _ => e') $$ HFW HG with ⟨HFW, HB⟩
  icases (BigSepM.bigSepM_insert (get?_empty _)).1 $$ HB with ⟨⟨%e, %he, #Hk⟩, -⟩
  imodintro
  iframe HH Hos Hf HFW
  isplitl [Hw]
  · isplitl [Hw]
    · iapply owit_mono (Witnesses.stayOrStep_same_mono hI₁ hW hI₂) $$ Hw
    · ipureintro
      exact hI₂
  iapply mupdBase_intro
  iexists NatMap.fresh FW₁, e
  iframe Hk
  ipureintro
  exact he

end Operations

/-! ## Physical steps -/

section Physical

/-- A step of thread `i` at the moves `mv`, paid by one unit of fuel of each obligation of its
bill and by the counts `c` of the assumptions it grants: each witness of `R` gets one credit or is
discharged, the granted counts go up by one, and each fairness witness presented gets its
outcome. -/
theorem mprog_step_bill (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (D R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat) (P : iProp B GF)
    (hc : GrantsOnly (fun f => (c f).isSome) mv) :
    OForest.bill i D ⊢ ([∗set] k ∈ D, ∃ ℓ, oblFuel k ℓ 1) -∗
      ([∗set] r ∈ R, ∃ ℓ, witLayer r ℓ) -∗ OFair.counts c -∗
      ([∗set] k ∈ Rf, ∃ f e, OFair.wit k f e) -∗
      (OForest.bill i D -∗ ([∗set] r ∈ R, witCred r 1 ∨ oblDischarged r) -∗
        OFair.counts (fun f => (c f).map (· + (mv f).grants)) -∗
        ([∗set] k ∈ Rf, ∃ f e, OFair.wit k f e ∗ OFair.outcome k f e (mv f)) -∗
        fupd β d ∅ ∅ P) -∗
      mprog β d n tc crashed mv i P := by
  unfold mprog
  iintro Hb HF #HR Hc #HRf H %h %a %Ω₁ %W₁ %FW₁ HM
  unfold modelInterp
  icases HM with ⟨HH, Hos, Hf, Hw, HFW, %hI₁⟩
  icases osat_elems Ω₁ R $$ [$Hos $HR] with %hR
  icases ofair_lookup_witnesses FW₁ Rf $$ [$HFW $HRf] with %hRf
  ihave HF := BigSepS.bigSepS_mono_of_forall (fun k => oblFuel_pos (B := B) (GF := GF) k) $$ HF
  imod oforest_osat_step Ω₁ tc i D $$ [$Hos $Hf $Hb $HF] with ⟨%Ω₂, %⟨hp, -⟩, Hos, Hf, Hb⟩
  imod modelHistoryInterp_step h a (Nat.le_refl n) (Obligations.condProgress_le hp) $$ HH with HH
  imodintro
  iexists Ω₂
  isplitr
  · ipureintro
    exact hp
  iintro %W₂ %FW₂ %⟨hW, hI₂, hmv⟩
  imod owit_progress hW $$ Hw with ⟨Hw, Hcr⟩
  have hpt : ∀ k w, get? W₁ k = some w → k ∈ R →
      OWit.witCredit ModelIn.wit k w ⊢@{iProp B GF}
        |==> (OWit.cred ModelIn.wit k 1 ∨ OSat.discharged k) := by
    intro k w _ _
    cases w with
    | assigned b =>
      iintro ⟨%c, %hc, Hc⟩
      imod OWit.cred_mono (one_eq_succ_zero ▸ succ_le_of_lt hc) $$ Hc with Hc
      imodintro
      ileft
      iexact Hc
    | discharged =>
      iintro Hd
      imodintro
      iright
      iexact Hd
  ihave Hcr := bigSepM_restrict W₁ R (fun r hr => (hI₁.dom r).1 (hR r hr)) hpt $$ Hcr
  imod BigSepS.bigSepS_bupd _ R $$ Hcr with Hcr
  imod ofair_move hmv c hc $$ [$HFW $Hc] with ⟨HFW, Hc, HO⟩
  have hpt' : ∀ k fw, get? FW₁ k = some fw → k ∈ Rf →
      iprop(∃ e, OFair.wit k fw.1 e ∗ OFair.outcome k fw.1 e (mv fw.1)) ⊢@{iProp B GF}
        ∃ f e, OFair.wit k f e ∗ OFair.outcome k f e (mv f) := fun k fw _ _ => by
    iintro ⟨%e, H⟩
    iexists fw.1, e
    iexact H
  ihave HO := bigSepM_restrict FW₁ Rf hRf hpt' $$ HO
  imod H $$ Hb [Hcr] Hc HO with HP
  · iapply bigSepS_witLayer_cred_or R 1
    isplitr [Hcr]
    · iexact HR
    · iexact Hcr
  imodintro
  iframe HH Hos Hf Hw HFW HP
  ipureintro
  exact hI₂

/-- A step of a crashed thread `i` pays for nothing but the counts of the assumptions it grants,
whatever its bill. -/
theorem mprog_step_crashed (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    {i : ThreadId} (hcr : crashed i) (D R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat)
    (P : iProp B GF) (hc : GrantsOnly (fun f => (c f).isSome) mv) :
    OForest.bill i D ⊢ ([∗set] r ∈ R, ∃ ℓ, witLayer r ℓ) -∗ OFair.counts c -∗
      ([∗set] k ∈ Rf, ∃ f e, OFair.wit k f e) -∗
      (OForest.bill i ∅ -∗ ([∗set] r ∈ R, witCred r 1 ∨ oblDischarged r) -∗
        OFair.counts (fun f => (c f).map (· + (mv f).grants)) -∗
        ([∗set] k ∈ Rf, ∃ f e, OFair.wit k f e ∗ OFair.outcome k f e (mv f)) -∗
        fupd β d ∅ ∅ P) -∗
      mprog β d n tc crashed mv i P := by
  iintro Hb HR Hc HRf H
  unfold mprog
  iintro %h %a %Ω₁ %W₁ %FW₁ HM
  unfold modelInterp
  icases HM with ⟨HH, Hos, Hf, Hw, HFW, %hI₁⟩
  imod oforest_bill_crashed Ω₁ tc hcr D $$ [$Hf $Hb] with ⟨Hf, Hb⟩
  ihave Hstep := mprog_step_bill (β := β) (d := d) n tc crashed mv i ∅ R Rf c P hc
    $$ Hb [] HR Hc HRf H
  · iapply BigSepS.bigSepS_empty.mpr
    iempintro
  unfold mprog modelInterp
  iapply Hstep $$ %h %a %Ω₁ %W₁ %FW₁ [HH Hos Hf Hw HFW]
  iframe HH Hos Hf Hw HFW
  ipureintro
  exact hI₁

/-- The first stage of the physical round: the forked threads `tc₁, …, tc₂ - 1` get their
running handles, empty children predicates and empty bills. -/
theorem mphys_forks {n₁ n₂ tc₁ tc₂ : Nat} {crashed₁ crashed₂ : ThreadId → Prop} {P : iProp B GF}
    (hn : n₁ ≤ n₂) (htc : tc₁ ≤ tc₂) (hcr₁ : ∀ j, tc₁ ≤ j → ¬crashed₁ j) :
    (([∗list] j ∈ List.range' tc₁ (tc₂ - tc₁),
        thActive j ∗ parKids (.thread j) ∅ ∗ OForest.bill j ∅) -∗
      fupd β d ∅ ∅ (mupdBase β d n₂ (mcrash β d n₂ tc₂ crashed₁ crashed₂ P))) ⊢
      mphys β d n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P := by
  unfold mphys
  iintro H %h %a %Ω %W %FW HM
  unfold modelInterp
  icases HM with ⟨HH, Hos, Hf, Hw, HFW, %hI⟩
  imod modelHistoryInterp_step h a hn (Obligations.le_refl Ω) $$ HH with HH
  imod thKids_alloc_threads Ω tc₁ (tc₂ - tc₁) crashed₁ $$ Hf with ⟨Hf, Hl⟩
  rw [show tc₁ + (tc₂ - tc₁) = tc₂ by omega]
  ihave Hl := forked_pieces hcr₁ $$ Hl
  imod H $$ Hl with HP
  imodintro
  iframe HH Hos Hf Hw HFW HP
  ipureintro
  exact hI

/-- The last stage of the physical round: the nodes of the newly crashed threads go in, the nodes
of the recovered ones come out (`oforest_crashed_change`). -/
theorem mcrash_kids (n tc : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : iProp B GF) :
    ([∗list] j ∈ List.range tc,
        ⌜¬crashed₁ j ∧ crashed₂ j⌝ -∗ thActive j ∗ parKids (.thread j) ∅) ∗
      (([∗list] j ∈ List.range tc,
        ⌜crashed₁ j ∧ ¬crashed₂ j⌝ -∗ thActive j ∗ parKids (.thread j) ∅) -∗ P)
      ⊢@{iProp B GF} mcrash β d n tc crashed₁ crashed₂ P := by
  unfold mcrash
  iintro ⟨Hin, HP⟩ %h %a %Ω %W %FW HM
  unfold modelInterp
  icases HM with ⟨HH, Hos, Hf, Hw, HFW, %hI⟩
  ihave Hin := BigSepL.bigSepL_mono_of_forall
    (fun {_ j} => wand_mono_right (node_eq (B := B) (GF := GF) j).1) $$ Hin
  icases oforest_crashed_change Ω tc crashed₁ crashed₂ $$ [$Hf $Hin] with ⟨Hf, Hout⟩
  ihave Hout := BigSepL.bigSepL_mono_of_forall
    (fun {_ j} => wand_mono_right (node_eq (B := B) (GF := GF) j).2) $$ Hout
  imodintro
  iframe HH Hos Hf Hw HFW
  isplitr [HP Hout]
  · ipureintro
    exact hI
  · iapply HP $$ Hout

/-- A step that forks the threads `tc₁, …, tc₂ - 1` and changes the crash map from `crashed₁` to
`crashed₂`. -/
theorem mphys_step_kids (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop)
    (P : iProp B GF) (hn : n₁ ≤ n₂) (htc : tc₁ ≤ tc₂) (hcr₁ : ∀ j, tc₁ ≤ j → ¬crashed₁ j) :
    (([∗list] j ∈ List.range' tc₁ (tc₂ - tc₁),
        thActive j ∗ parKids (.thread j) ∅ ∗ OForest.bill j ∅) -∗
      fupd β d ∅ ∅ (mupdBase β d n₂ iprop(
        ([∗list] j ∈ List.range tc₂,
          ⌜¬crashed₁ j ∧ crashed₂ j⌝ -∗ thActive j ∗ parKids (.thread j) ∅) ∗
        (([∗list] j ∈ List.range tc₂,
          ⌜crashed₁ j ∧ ¬crashed₂ j⌝ -∗ thActive j ∗ parKids (.thread j) ∅) -∗ P)))) ⊢
      mphys β d n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P := by
  iintro H
  iapply mphys_forks hn htc hcr₁
  iintro Hl
  imod H $$ Hl with H
  imodintro
  iapply mupdBase_mono (mcrash_kids n₂ tc₂ crashed₁ crashed₂ P) $$ H

/-- A step that forks the threads `tc₁, …, tc₂ - 1` and keeps the crash map. -/
theorem mphys_step_fork (n₁ n₂ tc₁ tc₂ : Nat) (crashed : ThreadId → Prop) (P : iProp B GF)
    (hn : n₁ ≤ n₂) (htc : tc₁ ≤ tc₂) (hcr : ∀ j, tc₁ ≤ j → ¬crashed j) :
    (([∗list] j ∈ List.range' tc₁ (tc₂ - tc₁),
        thActive j ∗ parKids (.thread j) ∅ ∗ OForest.bill j ∅) -∗
      fupd β d ∅ ∅ (mupdBase β d n₂ P)) ⊢
      mphys β d n₁ n₂ tc₁ tc₂ crashed crashed P := by
  iintro H
  iapply mphys_forks hn htc hcr
  iintro Hl
  imod H $$ Hl with H
  imodintro
  iapply mupdBase_mono (mcrash_intro n₂ tc₂ crashed P) $$ H

end Physical

end Lantana.Model.OPreds

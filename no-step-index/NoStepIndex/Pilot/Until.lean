/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Pilot.Always

/-! # Registered `until` formulas

`untilI N k P Q G₁ G₂` (rank `Rank.succ (Rank.max r r')` for `P` of rank `r` and `Q` of rank
`r'`) is a half of the token of the obligation `k`, an `until` entry, the obligation invariant
`untilBody`, the guarantees of `P` and `Q` and the record of `G₁` at the registration. It
guarantees the strong `until G₁ G₂` (`guar_untilI`), read off one run by a well-founded induction
on the measure of `k` (`until_run`); it is allocated by `untilI_alloc` and discharged by
`untilI_discharge`. See `docs/trace-without-step-indexing.md`, §6. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode

universe u v

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u} {C : Type v}
  {W : Type v} [MeasureOrder W] [TraceG I B U C W] [RunSpec C]

/-! ## The formula -/

/-- `P`, of rank `r`, as a content of rank `Rank.max r r'`. -/
def untilContent (P : IProp I B U) {r : I} [HasRank P r] (r' : I) :
    {P : IProp I B U // Fits (Rank.max r r') P} :=
  ⟨P, HasRank.fits_of_le (Rank.le_max_left r r')⟩

theorem untilContent_intro {P : IProp I B U} {r : I} [HasRank P r] {r' : I} :
    P ⊢ (untilContent P r').1 := .rfl

theorem untilContent_elim {P : IProp I B U} {r : I} [HasRank P r] {r' : I} :
    (untilContent P r').1 ⊢ P := .rfl

/-- The guarantee of a content of rank `s` equal to `P`, from the guarantee of `P`. -/
theorem guar_val {P : IProp I B U} {r s : I} [HasRank P r] (P' : {P' : IProp I B U // Fits s P'})
    (he : P'.1 = P) (hrs : r ≤ s) {G : TrProp C} : (P ⊨ₜ G) ⊢ P'.1 ⊨ₜ G := by
  have hPP : P'.1 ⊢ P := he ▸ .rfl
  refine Entails.trans ?_ (guar_mono (P := P) (Q := P'.1) hrs)
  iintro #H
  isplitl []
  · iintro !> HP
    ihave HP' := hPP $$ HP
    iexact HP'
  · iexact H

/-- The persistent part of `untilI`: an `until` entry registered at position `p`, the obligation
invariant, the guarantees of `P` and `Q`, and the record of `G₁` at `p`. -/
def untilIPers (N : Name → Prop) (k : Nat) (P Q : IProp I B U) {r r' : I} [HasRank P r]
    [HasRank Q r'] (G₁ G₂ : TrProp C) : IProp I B U :=
  iprop(∃ (j p : Nat) (hp : List C), ⌜hp.length = p + 1⌝ ∗
    regIdx j (p, .until (Rank.max r r') N k G₁ G₂) ∗ histLb hp ∗
    invP N (untilBody k (untilContent P r') G₂) ∗ (P ⊨ₜ G₁) ∗ (Q ⊨ₜ G₂) ∗ recordAt r G₁ p)

/-- `untilI N k P Q G₁ G₂`: `P` until `Q` on the obligation `k`, read as `G₁` until `G₂`; it holds
a half of the token of `k`. -/
def untilI (N : Name → Prop) (k : Nat) (P Q : IProp I B U) {r r' : I} [HasRank P r]
    [HasRank Q r'] (G₁ G₂ : TrProp C) : IProp I B U :=
  iprop(assigned k ∗ untilIPers N k P Q G₁ G₂)

instance untilIPers_persistent (N : Name → Prop) (k : Nat) (P Q : IProp I B U) {r r' : I}
    [HasRank P r] [HasRank Q r'] (G₁ G₂ : TrProp C) : Persistent (untilIPers N k P Q G₁ G₂) := by
  unfold untilIPers; infer_instance

/-- The formula has the rank of the handle of its obligation invariant. -/
instance HasRank.untilI (N : Name → Prop) (k : Nat) (P Q : IProp I B U) {r r' m t : I}
    [HasRank P r] [HasRank Q r'] [e₁ : RankEq (Rank.max r r') m] [e : RankEq (Rank.succ m) t]
    (G₁ G₂ : TrProp C) : HasRank (NoStepIndex.untilI N k P Q G₁ G₂) t := by
  obtain ⟨rfl⟩ := e₁
  obtain ⟨rfl⟩ := e
  refine ⟨?_⟩
  have hs : Rank.max r r' ≤ Rank.succ (Rank.max r r') := Rank.le_succ _
  have hr : r ≤ Rank.succ (Rank.max r r') := Rank.le_trans (Rank.le_max_left r r') hs
  have hr' : r' ≤ Rank.succ (Rank.max r r') := Rank.le_trans (Rank.le_max_right r r') hs
  have h0 : (Rank.zero : I) ≤ Rank.succ (Rank.max r r') := Rank.zero_le _
  unfold NoStepIndex.untilI NoStepIndex.untilIPers
  refine (HasRank.fits_of_le h0).sep
    (Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ => ?_)
  refine (fits_pure _ _).sep ((HasRank.fits_of_le h0).sep ((HasRank.fits_of_le h0).sep
    ((HasRank.fits_of_le Rank.le_rfl).sep ((HasRank.fits_of_le hr).sep
      ((HasRank.fits_of_le hr').sep (HasRank.fits_of_le hr))))))

/-! ## Reading the formula off a run -/

omit [MeasureOrder W] [RunSpec C] in
/-- The bundle of the check at `m` at a rank above `s` certifies the left property of an `until`
entry of rank `s` registered before `m`, while its obligation is not discharged. -/
theorem bundle_until_cert {s t : I} {l : List (Nat × RegEntry I C)} {m j p : Nat}
    {N : Name → Prop} {k : Nat} {G₁ G₂ : TrProp C} {τf : Nat → C} {Ω : Obls W} (hst : s < t)
    (hpm : p < m) (hk : Undischarged Ω k) :
    bundle t l m τf Ω ∗ regIdx j (p, .until s N k G₁ G₂) ⊢
      (iprop(⌜G₁ ⟨m, τf⟩⌝) : IProp I B U) := by
  unfold bundle
  iintro ⟨⟨#Hl, %⟨hlast, -, hc⟩⟩, #Hj⟩
  icases regIdx_lb_pos hlast $$ [Hl Hj] with %hpos
  · isplitl [Hl]
    · iexact Hl
    · iexact Hj
  ipureintro
  rcases hpos with hin | hle
  · exact hc _ (List.mem_of_getElem? hin) hst hk
  · omega

/-- Opening the obligation invariant after `k` was discharged at `n'`: the record of `G₂` at
`n'`. -/
theorem untilBody_discharged_record {s : I} {N : Name → Prop} {k n n' : Nat}
    {P : {P : IProp I B U // Fits s P}} {G₂ : TrProp C} {Ω : Obls W}
    (hk : Ω k = some (.discharged n')) :
    invP N (untilBody k P G₂) ∗ oblAuth n Ω ⊢ upd iprop(recordAt s G₂ n' ∗ oblAuth n Ω) := by
  iintro ⟨#Hinv, Ho⟩
  imod invP_acc (D := TraceG.interp) nspace_subset_univ nspace_subset_univ $$ Hinv
    with ⟨HB, Hclose⟩
  icases untilBody_elim $$ HB with (⟨HA, -⟩ | ⟨%n'', #HD, #HR⟩)
  · ihave %ha := TraceG.oblAuth_assigned n Ω k $$ [Ho HA]
    · isplitl [Ho]
      · iexact Ho
      · iexact HA
    obtain ⟨w, hw⟩ := ha
    rw [hk] at hw
    cases hw
  · ihave %hd := TraceG.oblAuth_dischargedAt n Ω k n'' $$ [Ho HD]
    · isplitl [Ho]
      · iexact Ho
      · iexact HD
    rw [hk] at hd
    cases hd
    imod Hclose $$ [] with -
    · iapply untilBody_discharged
      isplitl []
      · iexact HD
      · iexact HR
    imodintro
    isplitl []
    · iexact HR
    · iexact Ho

/-- The loop of `until`, by well-founded induction on the measure `w` of the obligation `k`,
assigned at a position `m` after the registration: the system steps from `m`; if `k` is then
discharged, it was discharged at `m`, and the record of `G₂` stored at the discharge is read off
the step; otherwise the measure dropped, and the check at `m` certified `G₁`. -/
theorem until_run {Sys : Nat → Obls W → IProp I B U} {s t : I} (hst : s < t) {j p : Nat}
    {N : Name → Prop} {k : Nat} {P : {P : IProp I B U // Fits s P}} {G₁ G₂ : TrProp C}
    (w : W) :
    sysStep t Sys ∗ regIdx j (p, .until s N k G₁ G₂) ∗ invP N (untilBody k P G₂) ⊢
      ∀ (m : Nat) (h : List C) (Ω : Obls W) (τf : Nat → C),
        ⌜p < m ∧ RunAt h m τf ∧ Ω k = some (.assigned w)⌝ -∗
        hist h ∗ oblAuth m Ω ∗ Sys m Ω -∗ upd iprop(⌜TrProp.until G₁ G₂ ⟨m, τf⟩⌝) := by
  refine MeasureOrder.lt_wf.induction (C := fun w =>
    sysStep t Sys ∗ regIdx j (p, .until s N k G₁ G₂) ∗ invP N (untilBody k P G₂) ⊢
      ∀ (m : Nat) (h : List C) (Ω : Obls W) (τf : Nat → C),
        ⌜p < m ∧ RunAt h m τf ∧ Ω k = some (.assigned w)⌝ -∗
        hist h ∗ oblAuth m Ω ∗ Sys m Ω -∗ upd iprop(⌜TrProp.until G₁ G₂ ⟨m, τf⟩⌝)) w ?_
  intro w ih
  iintro ⟨#ST, #Hj, #Hinv⟩ %m %h %Ω %τf %⟨hpm, hr, hk⟩ ⟨Hh, Ho, HS⟩
  ihave #Ha := TraceG.assignedAt_intro m Ω k w hk $$ Ho
  imod sysStep_elim hr $$ [ST Hh Ho HS] with ⟨%l, %Ω', %hstep, #Hb, Hh, Ho, HS⟩
  · isplitl []
    · iexact ST
    isplitl [Hh]
    · iexact Hh
    isplitl [Ho]
    · iexact Ho
    · iexact HS
  have hund : Undischarged Ω k := fun n' hn' => by rw [hk] at hn'; cases hn'
  ihave %hG₁ := bundle_until_cert hst hpm hund $$ [Hb Hj]
  · isplitl []
    · iexact Hb
    · iexact Hj
  rcases hstep.drop k w hk with ⟨n', hn'⟩ | ⟨w', hw', hlt⟩
  · ihave %hge := TraceG.oblAuth_assignedAt (m + 1) Ω' k m $$ [Ho Ha]
    · isplitl [Ho]
      · iexact Ho
      · iexact Ha
    have hnm : n' = m := by
      obtain ⟨st, hst', hle⟩ := hge
      rw [hn'] at hst'
      cases hst'
      exact Nat.le_antisymm (hstep.le k n' hn') (hle n' rfl)
    subst hnm
    imod untilBody_discharged_record hn' $$ [Hinv Ho] with ⟨#HR, Ho⟩
    · isplitl []
      · iexact Hinv
      · iexact Ho
    ihave #R := recordAt_elim $$ HR
    ihave H := record_elim_le (Rank.le_of_lt hst) hr.snoc hstep $$ [R ST Hb Hh Ho HS]
    · isplitl []
      · iexact R
      isplitl []
      · iexact ST
      isplitl []
      · iexact Hb
      isplitl [Hh]
      · iexact Hh
      isplitl [Ho]
      · iexact Ho
      · iexact HS
    iapply fupd_mono (pure_mono TrProp.until_now) $$ H
  · ihave IH := ih w' hlt $$ [ST Hj Hinv]
    · isplitl []
      · iexact ST
      isplitl []
      · iexact Hj
      · iexact Hinv
    ihave H := IH $$ %(m + 1) %(h ++ [τf (m + 1)]) %Ω' %τf %⟨by omega, hr.snoc, hw'⟩
      [Hh Ho HS]
    · isplitl [Hh]
      · iexact Hh
      isplitl [Ho]
      · iexact Ho
      · iexact HS
    iapply fupd_mono (pure_mono (TrProp.until_next hG₁)) $$ H

/-- The record of `until G₁ G₂` at a position `n` from the registration on at which `k` is
assigned, at a rank above the rank of the content. -/
theorem until_record {s t : I} (hst : s < t) {j p n : Nat} (hpn : p ≤ n) {N : Name → Prop}
    {k : Nat} {P : {P : IProp I B U // Fits s P}} {G₁ G₂ : TrProp C} :
    regIdx j (p, .until s N k G₁ G₂) ∗ invP N (untilBody k P G₂) ∗ recordAt s G₁ p ∗
      assignedAt k n ⊢ (record t (TrProp.until G₁ G₂) n : IProp I B U) := by
  unfold record
  iintro ⟨#Hj, #Hinv, #Hrec, #Ha⟩ !> %Sys %l %h %Ω %Ω' %τf #ST %⟨hr, hstep⟩ #Hb ⟨Hh, Ho, HS⟩
  ihave %hge := TraceG.oblAuth_assignedAt (n + 1) Ω' k n $$ [Ho Ha]
  · isplitl [Ho]
    · iexact Ho
    · iexact Ha
  obtain ⟨st, hst', hle⟩ := hge
  cases st with
  | assigned w₂ =>
    have hund := hstep.undischarged hst'
    ihave H₁ : upd iprop(⌜G₁ ⟨n, τf⟩⌝ ∗ hist h ∗ oblAuth (n + 1) Ω' ∗ Sys (n + 1) Ω') $$
      [Hh Ho HS]
    · rcases Nat.lt_or_eq_of_le hpn with hlt | rfl
      · ihave %hG₁ := bundle_until_cert hst hlt hund $$ [Hb Hj]
        · isplitl []
          · iexact Hb
          · iexact Hj
        imodintro
        isplitr
        · ipureintro; exact hG₁
        isplitl [Hh]
        · iexact Hh
        isplitl [Ho]
        · iexact Ho
        · iexact HS
      · iapply fupd_pure_keep
        isplitl []
        · iintro HS
          ihave #R := recordAt_elim $$ Hrec
          iapply record_elim_le (Rank.le_of_lt hst) hr hstep $$ [R ST Hb HS]
          isplitl []
          · iexact R
          isplitl []
          · iexact ST
          isplitl []
          · iexact Hb
          · iexact HS
        isplitl [Hh]
        · iexact Hh
        isplitl [Ho]
        · iexact Ho
        · iexact HS
    imod H₁ with ⟨%hG₁, Hh, Ho, HS⟩
    ihave R := until_run hst w₂ $$ [ST Hj Hinv]
    · isplitl []
      · iexact ST
      isplitl []
      · iexact Hj
      · iexact Hinv
    ihave H := R $$ %(n + 1) %h %Ω' %τf %⟨by omega, hr, hst'⟩ [Hh Ho HS]
    · isplitl [Hh]
      · iexact Hh
      isplitl [Ho]
      · iexact Ho
      · iexact HS
    iapply fupd_mono (pure_mono (TrProp.until_next hG₁)) $$ H
  | discharged n₂ =>
    have hnn : n₂ = n := Nat.le_antisymm (hstep.le k n₂ hst') (hle n₂ rfl)
    subst hnn
    imod untilBody_discharged_record hst' $$ [Hinv Ho] with ⟨#HR, Ho⟩
    · isplitl []
      · iexact Hinv
      · iexact Ho
    ihave #R := recordAt_elim $$ HR
    ihave H := record_elim_le (Rank.le_of_lt hst) hr hstep $$ [R ST Hb Hh Ho HS]
    · isplitl []
      · iexact R
      isplitl []
      · iexact ST
      isplitl []
      · iexact Hb
      isplitl [Hh]
      · iexact Hh
      isplitl [Ho]
      · iexact Ho
      · iexact HS
    iapply fupd_mono (pure_mono TrProp.until_now) $$ H

/-- `untilI N k P Q G₁ G₂` guarantees the strong `until G₁ G₂`, at any rank found for it above
the rank of its content. -/
theorem guar_untilI {N : Name → Prop} {k : Nat} {P Q : IProp I B U} {r r' t : I} [HasRank P r]
    [HasRank Q r'] {G₁ G₂ : TrProp C} [HasRank (untilI N k P Q G₁ G₂) t]
    (hst : Rank.max r r' < t) : ⊢ untilI N k P Q G₁ G₂ ⊨ₜ TrProp.until G₁ G₂ := by
  unfold guar untilI untilIPers
  iintro !> %h %n %Ω %hlen ⟨Hh, Ho, HA, %j, %p, %hp, %hplen, #Hj, #Hlb, #Hinv, -, -, #Hrec⟩
  ihave %ha := TraceG.oblAuth_assigned n Ω k $$ [Ho HA]
  · isplitl [Ho]
    · iexact Ho
    · iexact HA
  obtain ⟨w, hw⟩ := ha
  ihave #Ha := TraceG.assignedAt_intro n Ω k w hw $$ Ho
  ihave %hpn := hist_histLb_le hlen hplen $$ [Hh Hlb]
  · isplitl [Hh]
    · iexact Hh
    · iexact Hlb
  ihave #Hrec' := recordAt_mono_rank (Rank.le_max_left r r') $$ Hrec
  have h0 : (Rank.zero : I) ≤ t := Rank.zero_le t
  iapply recordAt_intro (Γ := iprop(regIdx j (p, .until (Rank.max r r') N k G₁ G₂) ∗
      invP N (untilBody k (untilContent P r') G₂) ∗ recordAt (Rank.max r r') G₁ p ∗
      assignedAt k n))
    ((HasRank.fits_of_le h0).sep ((HasRank.fits_of_le (Rank.succ_le_iff.mpr hst)).sep
      ((HasRank.fits_of_le (Rank.le_of_lt hst)).sep (HasRank.fits_of_le h0))))
    (until_record hst hpn)
  isplitl []
  · iexact Hj
  isplitl []
  · iexact Hinv
  isplitl []
  · iexact Hrec'
  · iexact Ha

/-! ## Allocation and discharge -/

/-- Allocation at position `n` of a fresh obligation `k` with the measure `w`: from `P` and the
guarantees, the obligation invariant, a new entry and the formula. -/
theorem untilI_alloc {N : Name → Prop} (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) {k : Nat}
    {P Q : IProp I B U} {r r' : I} [HasRank P r] [HasRank Q r'] {G₁ G₂ : TrProp C} {h : List C}
    {n : Nat} {Ω : Obls W} (w : W) (hlen : h.length = n + 1) (hk : Ω k = none) :
    hist h ∗ oblAuth n Ω ∗ regInterp n ∗ P ∗ (P ⊨ₜ G₁) ∗ (Q ⊨ₜ G₂) ⊢
      upd iprop(hist h ∗ oblAuth n (Ω.set k (.assigned w)) ∗ regInterp n ∗
        untilI N k P Q G₁ G₂) := by
  iintro ⟨Hh, Ho, HI, HP, #Hg₁, #Hg₂⟩
  imod TraceG.oblAuth_alloc (I := I) (B := B) (U := U) (C := C) n Ω k w hk $$ Ho with
    ⟨Ho, HA₁, HA₂⟩
  ihave #Hrec := guar_elim hlen $$ [Hh Ho HP]
  · isplitl []
    · iexact Hg₁
    isplitl [Hh]
    · iexact Hh
    isplitl [Ho]
    · iexact Ho
    · iexact HP
  ihave #Hlb := TraceG.hist_lb h $$ Hh
  imod invP_alloc (D := TraceG.interp) (P := untilBody k (untilContent P r') G₂) hN
    nspace_subset_univ $$ [HA₁ HP] with #Hinv
  · iapply untilBody_assigned
    isplitl [HA₁]
    · iexact HA₁
    · iapply untilContent_intro
      iexact HP
  ihave #Hg₁' := guar_val (P := P) (untilContent P r') rfl (Rank.le_max_left r r') (G := G₁)
    $$ Hg₁
  imod regInterp_register (n := n) (.until (Rank.max r r') N k G₁ G₂) $$ [HI] with
    ⟨%j, HI, #Hj⟩
  · isplitl [HI]
    · iexact HI
    · rw [entryInterp_until]
      iintro !>
      iexists untilContent P r'
      isplitl []
      · iexact Hinv
      · iexact Hg₁'
  imodintro
  isplitl [Hh]
  · iexact Hh
  isplitl [Ho]
  · iexact Ho
  isplitl [HI]
  · iexact HI
  · unfold untilI untilIPers
    isplitl [HA₂]
    · iexact HA₂
    iexists j, n, h
    isplitr
    · ipureintro; exact hlen
    isplitr
    · iexact Hj
    isplitr
    · iexact Hlb
    isplitr
    · iexact Hinv
    isplitr
    · iexact Hg₁
    isplitr
    · iexact Hg₂
    · iexact Hrec

/-- The discharge at position `n`: the owner of `untilI` with `Q` discharges `k` at `n` and closes
the obligation invariant with the record of `G₂` at `n`, getting back `P`. -/
theorem untilI_discharge {N : Name → Prop} {k : Nat} {P Q : IProp I B U} {r r' : I}
    [HasRank P r] [HasRank Q r'] {G₁ G₂ : TrProp C} {h : List C} {n : Nat} {Ω : Obls W}
    (hlen : h.length = n + 1) :
    hist h ∗ oblAuth n Ω ∗ untilI N k P Q G₁ G₂ ∗ Q ⊢
      upd iprop(hist h ∗ oblAuth n (Ω.set k (.discharged n)) ∗ dischargedAt k n ∗ P ∗ Q) := by
  unfold untilI untilIPers
  iintro ⟨Hh, Ho, ⟨HA, %j, %p, %hp, -, -, -, #Hinv, -, #Hg₂, -⟩, HQ⟩
  ihave #R₂ := guar_elim hlen $$ [Hh Ho HQ]
  · isplitl []
    · iexact Hg₂
    isplitl [Hh]
    · iexact Hh
    isplitl [Ho]
    · iexact Ho
    · iexact HQ
  ihave #R₂' := recordAt_mono_rank (Rank.le_max_right r r') $$ R₂
  imod invP_acc (D := TraceG.interp) nspace_subset_univ nspace_subset_univ $$ Hinv
    with ⟨HB, Hclose⟩
  icases untilBody_elim $$ HB with (⟨HA', HP⟩ | ⟨%n', #HD, -⟩)
  · imod TraceG.oblAuth_discharge (I := I) (B := B) (U := U) (C := C) n Ω k $$ [Ho HA HA']
      with ⟨Ho, #HD⟩
    · isplitl [Ho]
      · iexact Ho
      isplitl [HA]
      · iexact HA
      · iexact HA'
    imod Hclose $$ [] with -
    · iapply untilBody_discharged
      isplitl []
      · iexact HD
      · iexact R₂'
    imodintro
    isplitl [Hh]
    · iexact Hh
    isplitl [Ho]
    · iexact Ho
    isplitl []
    · iexact HD
    isplitl [HP]
    · iapply untilContent_elim
      iexact HP
    · iexact HQ
  · ihave %ha := TraceG.oblAuth_assigned n Ω k $$ [Ho HA]
    · isplitl [Ho]
      · iexact Ho
      · iexact HA
    ihave %hd := TraceG.oblAuth_dischargedAt n Ω k n' $$ [Ho HD]
    · isplitl [Ho]
      · iexact Ho
      · iexact HD
    obtain ⟨w, hw⟩ := ha
    rw [hd] at hw
    cases hw

end NoStepIndex

end

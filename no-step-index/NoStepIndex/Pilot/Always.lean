/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Pilot.Record

/-! # Registered `always` formulas

The interpretation of the registry (`entryInterp`, `regInterp`): an `always` entry of rank `s`
holds an invariant of a body of rank `s` and its guarantee. The formula `alwaysI N P G` (rank
`Rank.succ s` for `P` of rank `s`, `HasRank.alwaysI`) is a registered entry, the invariant, the
guarantee and the record at the registration. It guarantees `always G` (`guar_alwaysI`), read off
the run by an induction on positions (`always_run`); it is allocated by `alwaysI_alloc`. See
`docs/trace-without-step-indexing.md`, §4. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode

universe u v

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u} {C : Type v}
  [TraceG I B U C] [RunSpec C]

/-! ## The registry interpretation -/

/-- The interpretation of an entry: an `always` entry of rank `s` holds an invariant whose body
fits at `s`, and the guarantee of the body. -/
def entryInterp : RegEntry I C → IProp I B U
  | .mark => iprop(True)
  | .always s N G => iprop(∃ P : {P : IProp I B U // Fits s P}, invP N P.1 ∗ (P.1 ⊨ₜ G))

theorem entryInterp_always (s : I) (N : Name → Prop) (G : TrProp C) :
    entryInterp (B := B) (U := U) (.always s N G) =
      iprop(∃ P : {P : IProp I B U // Fits s P}, invP N P.1 ∗ (P.1 ⊨ₜ G)) := rfl

instance entryInterp_persistent (e : RegEntry I C) :
    Persistent (entryInterp (B := B) (U := U) e) := by
  cases e <;> unfold entryInterp <;> infer_instance

/-- The registry at position `n`: the authority of a well-formed list whose entries were
registered up to `n`, and the interpretations of its entries. -/
def regInterp (n : Nat) : IProp I B U :=
  iprop(∃ l : List (Nat × RegEntry I C), regAuth l ∗ ⌜RegWf l ∧ ∀ pe ∈ l, pe.1 ≤ n⌝ ∗
    □ (∀ pe, ⌜pe ∈ l⌝ → entryInterp pe.2))

theorem regInterp_init :
    regAuth ([] : List (Nat × RegEntry I C)) ⊢ (regInterp 0 : IProp I B U) := by
  unfold regInterp
  iintro Ha
  iexists []
  isplitl [Ha]
  · iexact Ha
  isplitr
  · ipureintro
    exact ⟨regWf_nil, fun _ h => nomatch h⟩
  · iintro !> %pe %hpe
    exact absurd hpe List.not_mem_nil

theorem regInterp_mono {n m : Nat} (hnm : n ≤ m) :
    (regInterp (C := C) n : IProp I B U) ⊢ regInterp m := by
  unfold regInterp
  iintro ⟨%l, Ha, %⟨hwf, hle⟩, #Hl⟩
  iexists l
  isplitl [Ha]
  · iexact Ha
  isplitr
  · ipureintro
    exact ⟨hwf, fun pe hpe => Nat.le_trans (hle pe hpe) hnm⟩
  · iexact Hl

/-! ## The formula -/

/-- `alwaysI N P G`: an entry registered at position `p`, the invariant `invP N P`, the guarantee
`P ⊨ₜ G` and the record of `G` at `p`. -/
def alwaysI (N : Name → Prop) (P : IProp I B U) {s : I} [HasRank P s] (G : TrProp C) :
    IProp I B U :=
  iprop(∃ (j p : Nat) (hp : List C), ⌜hp.length = p + 1⌝ ∗ regIdx j (p, .always s N G) ∗
    histLb hp ∗ invP N P ∗ (P ⊨ₜ G) ∗ recordAt s G p)

instance alwaysI_persistent (N : Name → Prop) (P : IProp I B U) {s : I} [HasRank P s]
    (G : TrProp C) : Persistent (alwaysI N P G) := by
  unfold alwaysI; infer_instance

/-- The formula has the rank of the handle of its invariant. -/
instance HasRank.alwaysI (N : Name → Prop) (P : IProp I B U) {s t : I} [HasRank P s]
    [e : RankEq (Rank.succ s) t] (G : TrProp C) : HasRank (NoStepIndex.alwaysI N P G) t := by
  obtain ⟨rfl⟩ := e
  refine ⟨?_⟩
  have hs : s ≤ Rank.succ s := Rank.le_succ s
  have h0 : (Rank.zero : I) ≤ Rank.succ s := Rank.zero_le _
  unfold NoStepIndex.alwaysI
  refine Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ => ?_
  refine (fits_pure _ _).sep ((HasRank.fits_of_le h0).sep ((HasRank.fits_of_le h0).sep
    ((HasRank.fits_of_le Rank.le_rfl).sep ((HasRank.fits_of_le hs).sep
      (HasRank.fits_of_le hs)))))

/-! ## Reading the formula off a run -/

omit [RunSpec C] in
/-- The bundle of the check at `m` at a rank above `s` certifies an `always` entry of rank `s`
registered before `m`. -/
theorem bundle_always_cert {s t : I} {l : List (Nat × RegEntry I C)} {m j p : Nat}
    {N : Name → Prop} {G : TrProp C} {τf : Nat → C} (hst : s < t) (hpm : p < m) :
    bundle t l m τf ∗ regIdx j (p, .always s N G) ⊢ (iprop(⌜G ⟨m, τf⟩⌝) : IProp I B U) := by
  unfold bundle
  iintro ⟨⟨#Hl, %⟨hlast, -, hc⟩⟩, #Hj⟩
  icases regIdx_lb_pos hlast $$ [Hl Hj] with %hpos
  · isplitl [Hl]
    · iexact Hl
    · iexact Hj
  ipureintro
  rcases hpos with hin | hle
  · exact hc _ (List.mem_of_getElem? hin) hst
  · omega

/-- The loop of `always`, by induction on the number `k` of steps: from any position `m` after
the registration, the system reaches `m + k`, where the check certifies the entry. -/
theorem always_run {Sys : Nat → IProp I B U} {s t : I} (hst : s < t) {j p : Nat}
    {N : Name → Prop} {G : TrProp C} (k : Nat) :
    sysStep t Sys ∗ regIdx j (p, .always s N G) ⊢
      ∀ (m : Nat) (h : List C) (τf : Nat → C), ⌜p < m ∧ RunAt h m τf⌝ -∗ hist h ∗ Sys m -∗
        upd iprop(⌜G ⟨m + k, τf⟩⌝) := by
  induction k with
  | zero =>
    iintro ⟨#ST, #Hj⟩ %m %h %τf %⟨hpm, hr⟩ HS
    imod sysStep_elim hr $$ [ST HS] with ⟨%l, #Hb, -, -⟩
    · isplitl []
      · iexact ST
      · iexact HS
    ihave %hG := bundle_always_cert hst hpm $$ [Hb Hj]
    · isplitl []
      · iexact Hb
      · iexact Hj
    imodintro
    ipureintro
    exact hG
  | succ k ih =>
    iintro ⟨#ST, #Hj⟩ %m %h %τf %⟨hpm, hr⟩ HS
    imod sysStep_elim hr $$ [ST HS] with ⟨%l, -, HS⟩
    · isplitl []
      · iexact ST
      · iexact HS
    ihave IH := ih $$ [ST Hj]
    · isplitl []
      · iexact ST
      · iexact Hj
    rw [show m + (k + 1) = m + 1 + k by omega]
    iapply IH $$ %(m + 1) %(h ++ [τf (m + 1)]) %τf %⟨by omega, hr.snoc⟩ HS

/-- The record of `always G` at any position, at a rank above the rank of the content. -/
theorem alwaysI_record {N : Name → Prop} {P : IProp I B U} {s t : I} [HasRank P s]
    {G : TrProp C} (hst : s < t) (n : Nat) :
    alwaysI N P G ⊢ record t (TrProp.always G) n := by
  unfold alwaysI record
  iintro ⟨%j, %p, %hp, %hplen, #Hj, #Hlb, -, -, #Hrec⟩ !> %Sys %h %τf #ST %hr ⟨Hh, HS⟩
  ihave %hpn := hist_histLb_le hr.2.2 hplen $$ [Hh Hlb]
  · isplitl [Hh]
    · iexact Hh
    · iexact Hlb
  unfold TrProp.always
  iapply fupd_pure_forall
  iintro %k
  rcases Nat.lt_or_eq_of_le hpn with hlt | rfl
  · ihave R := always_run hst k $$ [ST Hj]
    · isplitl []
      · iexact ST
      · iexact Hj
    iapply R $$ %n %h %τf %⟨hlt, hr⟩ [Hh HS]
    isplitl [Hh]
    · iexact Hh
    · iexact HS
  · cases k with
    | zero =>
      ihave #ST' := sysStep_mono (Rank.le_of_lt hst) $$ ST
      ihave #R := recordAt_elim $$ Hrec
      iapply record_elim hr $$ [R ST' Hh HS]
      isplitl []
      · iexact R
      isplitl []
      · iexact ST'
      isplitl [Hh]
      · iexact Hh
      · iexact HS
    | succ k =>
      imod sysStep_elim hr $$ [ST Hh HS] with ⟨%l, -, HS⟩
      · isplitl []
        · iexact ST
        isplitl [Hh]
        · iexact Hh
        · iexact HS
      ihave R := always_run hst k $$ [ST Hj]
      · isplitl []
        · iexact ST
        · iexact Hj
      rw [show p + (k + 1) = p + 1 + k by omega]
      iapply R $$ %(p + 1) %(h ++ [τf (p + 1)]) %τf %⟨by omega, hr.snoc⟩ HS

/-- `alwaysI N P G` guarantees `always G`, at any rank found for it above the rank of `P`. -/
theorem guar_alwaysI {N : Name → Prop} {P : IProp I B U} {s t : I} [HasRank P s] {G : TrProp C}
    [HasRank (alwaysI N P G) t] (hst : s < t) : ⊢ alwaysI N P G ⊨ₜ TrProp.always G := by
  unfold guar
  iintro !> %h %n %hlen ⟨-, #HA⟩
  iapply recordAt_intro (Γ := alwaysI N P G) HasRank.fits (alwaysI_record hst n)
  iexact HA

/-! ## Allocation -/

/-- Allocation at position `n`: from `P` and its guarantee, the invariant, a new entry and the
formula. -/
theorem alwaysI_alloc {N : Name → Prop} (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    {P : IProp I B U} {s : I} [HasRank P s] {G : TrProp C} {h : List C} {n : Nat}
    (hlen : h.length = n + 1) :
    hist h ∗ regInterp n ∗ P ∗ (P ⊨ₜ G) ⊢ upd iprop(hist h ∗ regInterp n ∗ alwaysI N P G) := by
  unfold regInterp alwaysI
  iintro ⟨Hh, ⟨%l, Ha, %⟨hwf, hle⟩, #Hl⟩, HP, #Hg⟩
  ihave #Hrec := guar_elim hlen $$ [Hh HP]
  · isplitl []
    · iexact Hg
    isplitl [Hh]
    · iexact Hh
    · iexact HP
  ihave #Hlb := TraceG.hist_lb h $$ Hh
  imod invP_alloc (D := TraceG.interp) hN nspace_subset_univ $$ HP with #Hinv
  imod TraceG.regAuth_snoc l (n, .always s N G) $$ Ha with Ha
  ihave #Hl' := TraceG.regAuth_lb _ $$ Ha
  have hwf' := regWf_append (e := .always s N G) hwf hle
  ihave #Hj := regLb_idx hwf' (j := l.length) (pe := (n, .always s N G)) (by simp) $$ Hl'
  imodintro
  isplitl [Hh]
  · iexact Hh
  isplitl [Ha]
  · iexists l ++ [(n, .always s N G)]
    isplitl [Ha]
    · iexact Ha
    isplitr
    · ipureintro
      refine ⟨hwf', fun pe hpe => ?_⟩
      rcases List.mem_append.mp hpe with hpe | hpe
      · exact hle pe hpe
      · simp [List.mem_singleton.mp hpe]
    · iintro !> %pe %hpe
      rcases List.mem_append.mp hpe with hpe | hpe
      · iapply Hl $$ %pe %hpe
      · rw [List.mem_singleton.mp hpe, entryInterp_always]
        iexists ⟨P, HasRank.fits⟩
        isplitl []
        · iexact Hinv
        · iexact Hg
  · iexists l.length, n, h
    isplitr
    · ipureintro; exact hlen
    isplitr
    · iexact Hj
    isplitr
    · iexact Hlb
    isplitr
    · iexact Hinv
    isplitr
    · iexact Hg
    · iexact Hrec

end NoStepIndex

end

module

public import NoStepIndex.Model.Inv.Registry
public import Iris.BI.BigOp

/-! # World satisfaction without a later

`wsat S d`, world satisfaction over a domain `S` of names at a decoder `d`: every registered name
of `S` is closed, holding its body `d c` and the disabled token, or open, holding the enabled
token. Opening yields the body itself, with no later (`docs/two-foundations.md` §2). World
satisfaction over `S` reads the decoder only at the labels admitted by the names of `S`
(`wsat_congr_on`), and splits along a disjoint union of domains (`wsat_union`). -/

@[expose] public section

namespace NoStepIndex
open Iris BI BigSepL

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]

open Registry

/-- The entry of world satisfaction for the registered name `k`: it carries some label `c`,
and is either closed (the body `d c` and the disabled token) or open (the enabled token). -/
abbrev wsatEntry (d : K → PROP) (k : Nm) : PROP :=
  iprop(∃ c, tag k c ∗ ((d c ∗ ownD k) ∨ ownE (NSet.single k)))

/-- World satisfaction over the domain `S`, at the decoder `d`. The list `l` enumerates the
names of `S` registered so far. -/
def wsat (S : NSet Nm) (d : K → PROP) : PROP :=
  iprop(∃ l : List Nm, ⌜l.Nodup ∧ ∀ k ∈ l, S k⌝ ∗ pend S (· ∈ l) ∗ [∗list] k ∈ l, wsatEntry d k)

omit [BIAffine PROP] in
theorem wsat_of_pend {S : NSet Nm} {d : K → PROP} :
    pend (PROP := PROP) S NSet.empty ⊢ wsat S d := by
  unfold wsat
  iintro Hp
  iexists []
  isplitr
  · ipureintro
    exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
  isplitl [Hp]
  · iapply pend_congr ?_ $$ Hp
    intro k _
    simp [NSet.empty]
  · iapply bigSepL_nil.2
    iempintro

theorem tag_open {S : NSet Nm} {d : K → PROP} {k : Nm} {c : K} (hk : S k) :
    wsat S d ∗ tag k c ∗ ownE (NSet.single k) ⊢ wsat S d ∗ d c ∗ ownD k := by
  unfold wsat
  iintro ⟨⟨%l, %hl, Hpend, Hl⟩, #Htag, HE⟩
  ihave %hkl : ⌜k ∈ l⌝ $$ [Hpend Htag]
  · iapply pend_tag hk; isplitl [Hpend] <;> iassumption
  icases bigSepL_mem_acc (Φ := wsatEntry d) hkl $$ Hl with ⟨⟨%c', #Htag', Hk⟩, Hl⟩
  ihave %hc : ⌜c = c'⌝ $$ [Htag Htag']
  · iapply tag_agree; isplitl [Htag] <;> iassumption
  subst hc
  icases Hk with (⟨Hd, HD⟩ | HE')
  · isplitr [Hd HD]
    · iexists l
      isplitr
      · ipureintro; exact hl
      isplitl [Hpend]
      · iassumption
      iapply Hl
      iexists c
      isplitr
      · iassumption
      iright; iassumption
    · isplitl [Hd] <;> iassumption
  · ihave %h := ownE_disjoint $$ [$HE $HE']
    exact (NSet.not_disjoint_single k h).elim

theorem tag_close {S : NSet Nm} {d : K → PROP} {k : Nm} {c : K} (hk : S k) :
    wsat S d ∗ tag k c ∗ d c ∗ ownD k ⊢ wsat S d ∗ ownE (NSet.single k) := by
  unfold wsat
  iintro ⟨⟨%l, %hl, Hpend, Hl⟩, #Htag, Hd, HD⟩
  ihave %hkl : ⌜k ∈ l⌝ $$ [Hpend Htag]
  · iapply pend_tag hk; isplitl [Hpend] <;> iassumption
  icases bigSepL_mem_acc (Φ := wsatEntry d) hkl $$ Hl with ⟨⟨%c', #Htag', Hk⟩, Hl⟩
  ihave %hc : ⌜c = c'⌝ $$ [Htag Htag']
  · iapply tag_agree; isplitl [Htag] <;> iassumption
  subst hc
  icases Hk with (⟨Hd', HD'⟩ | HE)
  · iexfalso
    iapply ownD_exclusive (k := k)
    isplitl [HD] <;> iassumption
  · isplitr [HE]
    · iexists l
      isplitr
      · ipureintro; exact hl
      isplitl [Hpend]
      · iassumption
      iapply Hl
      iexists c
      isplitr
      · iassumption
      ileft; isplitl [Hd] <;> iassumption
    · iassumption

/-- World satisfaction after the registration of a fresh name `k`, from its entry. -/
private theorem wsat_cons {S : NSet Nm} {d : K → PROP} {l : List Nm} {k : Nm}
    (hl : l.Nodup ∧ ∀ k ∈ l, S k) (hkl : k ∉ l) (hkS : S k) :
    pend S (NSet.union (· ∈ l) (NSet.single k)) ∗ ([∗list] k ∈ l, wsatEntry d k) ⊢
      wsatEntry d k -∗ wsat S d := by
  unfold wsat
  iintro ⟨Hpend, Hl⟩ Hk
  iexists k :: l
  isplitr
  · ipureintro
    refine ⟨List.nodup_cons.mpr ⟨hkl, hl.1⟩, fun k' hk' => ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact hkS
    · exact hl.2 k' hk'
  isplitl [Hpend]
  · iapply pend_congr ?_ $$ Hpend
    intro k' _
    simp only [NSet.union, NSet.single, List.mem_cons]
    exact Or.comm
  iapply bigSepL_cons.2
  isplitl [Hk] <;> iassumption

/-- Allocation at a label `c k` that may depend on the fresh name `k`: the body is established
after the name and its tag are known, from the wand, which may use the tag. -/
theorem tag_alloc_dep {S : NSet Nm} {d : K → PROP} (c : Nm → K) (φ : Nm → Prop)
    (hfresh : ∀ l : List Nm, ∃ k, k ∉ l ∧ S k ∧ φ k ∧ admits (PROP := PROP) k (c k)) :
    wsat S d ∗ (∀ k, ⌜φ k⌝ -∗ tag k (c k) -∗ d (c k)) ⊢
      |==> ∃ k, ⌜φ k⌝ ∗ wsat S d ∗ tag k (c k) := by
  conv => lhs; unfold wsat
  iintro ⟨⟨%l, %hl, Hpend, Hl⟩, Hd⟩
  obtain ⟨k, hkl, hkS, hφ, hadm⟩ := hfresh l
  imod pend_alloc (A := (· ∈ l)) hkS hkl hadm $$ Hpend with ⟨Hpend, #Htag, HD⟩
  ispecialize Hd $$ %k %hφ Htag
  imodintro
  iexists k
  isplitr
  · ipureintro; exact hφ
  isplitl
  · iapply wsat_cons hl hkl hkS $$ [$Hpend $Hl]
    iexists c k
    isplitr
    · iassumption
    ileft; isplitl [Hd] <;> iassumption
  · iassumption

/-- Allocation of an open name at a label `c k` that may depend on the fresh name `k`: world
satisfaction comes back once the enabled token of `k` is given, and the body is given later, when
`k` is closed (`tag_close`). -/
theorem tag_alloc_open {S : NSet Nm} {d : K → PROP} (c : Nm → K) (φ : Nm → Prop)
    (hfresh : ∀ l : List Nm, ∃ k, k ∉ l ∧ S k ∧ φ k ∧ admits (PROP := PROP) k (c k)) :
    wsat S d ⊢
      |==> ∃ k, ⌜φ k⌝ ∗ (ownE (NSet.single k) -∗ wsat S d) ∗ tag k (c k) ∗ ownD k := by
  conv => lhs; unfold wsat
  iintro ⟨%l, %hl, Hpend, Hl⟩
  obtain ⟨k, hkl, hkS, hφ, hadm⟩ := hfresh l
  imod pend_alloc (A := (· ∈ l)) hkS hkl hadm $$ Hpend with ⟨Hpend, #Htag, HD⟩
  imodintro
  iexists k
  isplitr
  · ipureintro; exact hφ
  isplitr [HD]
  · iintro HE
    iapply wsat_cons hl hkl hkS $$ [$Hpend $Hl]
    iexists c k
    isplitr
    · iassumption
    iright; iassumption
  · isplitr <;> iassumption

/-! ## Locality of the decoder -/

section DecAgree

omit [BIAffine PROP]

/-- The decoders agree on the labels admitted by the names of `S`. -/
def DecAgree (S : NSet Nm) (d d' : K → PROP) : Prop :=
  ∀ k c, S k → Registry.admits (PROP := PROP) k c → (d c ⊣⊢ d' c)

variable {S : NSet Nm} {d d' : K → PROP}

theorem wsat_mono_on (h : ∀ k c, S k → Registry.admits (PROP := PROP) k c → d c ⊢ d' c) :
    wsat S d ⊢ wsat S d' := by
  unfold wsat
  refine exists_mono fun l => pure_elim _ sep_elim_left fun hl => ?_
  refine sep_mono_right <| sep_mono_right <| bigSepL_mono fun {_ k} hi => ?_
  have hk : S k := hl.2 k (List.mem_of_getElem? hi)
  refine exists_mono fun c => pure_elim _ ((sep_mono_left tag_admits).trans sep_elim_left)
    fun ha => ?_
  exact sep_mono_right (or_mono (sep_mono_left (h k c hk ha)) .rfl)

theorem wsat_congr_on (h : DecAgree S d d') : wsat S d ⊣⊢ wsat S d' :=
  ⟨wsat_mono_on fun k c hk ha => (h k c hk ha).1, wsat_mono_on fun k c hk ha => (h k c hk ha).2⟩

end DecAgree

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] in
theorem bigSepL_filter_split {A : Type _} (Φ : A → PROP) (p : A → Bool) (l : List A) :
    ([∗list] x ∈ l, Φ x) ⊣⊢
      ([∗list] x ∈ l.filter p, Φ x) ∗ [∗list] x ∈ l.filter (fun x => !p x), Φ x :=
  (bigSepL_perm (List.filter_append_perm p l).symm).trans bigSepL_append

theorem wsat_union {S S' : NSet Nm} {d : K → PROP} (hSS' : NSet.Disjoint S S') :
    wsat (NSet.union S S') d ⊣⊢ wsat S d ∗ wsat S' d := by
  classical
  unfold wsat
  constructor
  · iintro ⟨%l, %hl, Hpend, Hl⟩
    icases (pend_union hSS').1 $$ Hpend with ⟨HpS, HpS'⟩
    icases (bigSepL_filter_split (wsatEntry d) (fun k => decide (S k)) l).1 $$ Hl
      with ⟨HlS, HlS'⟩
    isplitl [HpS HlS]
    · iexists l.filter (fun k => decide (S k))
      isplitr
      · ipureintro
        refine ⟨hl.1.sublist List.filter_sublist, fun k hk => ?_⟩
        simpa using (List.mem_filter.mp hk).2
      isplitl [HpS]
      · iapply pend_congr ?_ $$ HpS
        intro k hk
        simp [List.mem_filter, hk]
      · iexact HlS
    · iexists l.filter (fun k => !decide (S k))
      isplitr
      · ipureintro
        refine ⟨hl.1.sublist List.filter_sublist, fun k hk => ?_⟩
        have ⟨hkl, hkS⟩ := List.mem_filter.mp hk
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hkS
        exact (hl.2 k hkl).resolve_left hkS
      isplitl [HpS']
      · iapply pend_congr ?_ $$ HpS'
        intro k hk
        simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not, iff_self_and]
        exact fun _ h => hSS' k h hk
      · iexact HlS'
  · iintro ⟨⟨%lS, %hlS, HpS, HlS⟩, ⟨%lS', %hlS', HpS', HlS'⟩⟩
    iexists lS ++ lS'
    isplitr
    · ipureintro
      refine ⟨List.nodup_append.mpr ⟨hlS.1, hlS'.1, ?_⟩, fun k hk => ?_⟩
      · rintro k hk k' hk' rfl
        exact hSS' k (hlS.2 k hk) (hlS'.2 k hk')
      · rcases List.mem_append.mp hk with hk | hk
        · exact Or.inl (hlS.2 k hk)
        · exact Or.inr (hlS'.2 k hk)
    isplitl [HpS HpS']
    · iapply (pend_union hSS').2
      isplitl [HpS]
      · iapply pend_congr ?_ $$ HpS
        intro k hk
        simp only [List.mem_append, iff_self_or]
        exact fun h => (hSS' k hk (hlS'.2 k h)).elim
      · iapply pend_congr ?_ $$ HpS'
        intro k hk
        simp only [List.mem_append, iff_or_self]
        exact fun h => (hSS' k (hlS.2 k h) hk).elim
    · iapply bigSepL_append.2
      isplitl [HlS]
      · iexact HlS
      · iexact HlS'

end NoStepIndex

end

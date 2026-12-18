module

public import NoStepIndex.Prelude.Iris
public import NoStepIndex.Model.Inv.Registry

/-! # World satisfaction without a later

`wsat S d`, world satisfaction over a domain `S` of cells at a decoder `d`: every registered cell
of `S` is closed, holding its body `d c` and its disabled token, or open, holding the enabled
token of its name. Opening yields the body itself, with no later (`docs/two-foundations.md` §2).
The domain lets one registry serve every rank: over the cells of rank below a rank, at a decoder
that fits below it, world satisfaction fits at that rank (`fits_wsat`,
`Model/InvTower/Below.lean`), and Iris's world satisfaction is the case of all cells. World
satisfaction over `S` reads the decoder only at the labels admitted by the cells of `S`
(`wsat_congr_on`), and splits along a disjoint union of domains (`wsat_union`). -/

@[expose] public section

namespace NoStepIndex
open Iris BI BigSepL Iris.Std.LawfulSet

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Ce Nm K : Type _}
  [Registry PROP Ce Nm K]

open Registry

/-- The entry of world satisfaction for the registered cell `k`: it carries some label `c`,
and is either closed (the body `d c` and the disabled token of `k`) or open (the enabled token of
the name of `k`). -/
abbrev wsatEntry (d : K → PROP) (k : Ce) : PROP :=
  iprop(∃ c, tag k c ∗ ((d c ∗ ownD k) ∨ ownE {name (PROP := PROP) k}))

/-- World satisfaction over the domain `S`, at the decoder `d`. The list `l` enumerates the
cells of `S` registered so far. The domain lets one registry serve every rank: the tower takes the
cells of rank below `b`, so that world satisfaction fits at `b` (`fits_wsat`); Iris's world
satisfaction is the one over every cell. -/
def wsat (S : NSet Ce) (d : K → PROP) : PROP :=
  iprop(∃ l : List Ce,
    ⌜l.Nodup ∧ ∀ k ∈ l, k ∈ S⌝ ∗ pend S (ofList l) ∗ [∗list] k ∈ l, wsatEntry d k)

omit [BIAffine PROP] in
theorem wsat_intro {S A : NSet Ce} {d : K → PROP} (l : List Ce)
    (hl : l.Nodup ∧ ∀ k ∈ l, k ∈ S) (hA : ∀ k ∈ S, k ∈ A ↔ k ∈ l) :
    pend S A ∗ ([∗list] k ∈ l, wsatEntry d k) ⊢ wsat S d := by
  unfold wsat
  iintro ⟨Hp, Hl⟩
  iexists l
  isplitr
  · ipureintro; exact hl
  isplitl [Hp]
  · iapply pend_congr (fun k hk => (hA k hk).trans mem_ofList) $$ Hp
  · iexact Hl

omit [BIAffine PROP] in
theorem wsat_of_pend {S : NSet Ce} {d : K → PROP} :
    pend (PROP := PROP) S ∅ ⊢ wsat S d :=
  (sep_emp.2.trans (sep_mono_right bigSepL_nil.2)).trans <|
    wsat_intro [] ⟨List.nodup_nil, nofun⟩ fun _ _ => ⟨False.elim, nofun⟩

theorem tag_open {S : NSet Ce} {d : K → PROP} {k : Ce} {c : K} (hk : k ∈ S) :
    wsat S d ∗ tag k c ∗ ownE {name (PROP := PROP) k} ⊢ wsat S d ∗ d c ∗ ownD k := by
  conv => lhs; unfold wsat
  iintro ⟨⟨%l, %hl, Hpend, Hl⟩, #Htag, HE⟩
  ihave %hkl := pend_tag hk $$ [$Hpend $Htag]
  icases bigSepL_mem_acc (Φ := wsatEntry d) (mem_ofList.2 hkl) $$ Hl with ⟨⟨%c', #Htag', Hk⟩, Hl⟩
  ihave %hc := tag_agree (c' := c') $$ [$Htag $Htag']
  subst hc
  icases Hk with (⟨Hd, HD⟩ | HE')
  · iframe
    iapply wsat_intro l hl fun _ _ => mem_ofList.symm
    iframe
    iapply Hl
    iexists c
    iframe Htag
    iright
    iexact HE
  · ihave %h := ownE_disjoint $$ [$HE $HE']
    exact (disjoint_singleton_left.1 h (mem_singleton.2 rfl)).elim

theorem tag_close {S : NSet Ce} {d : K → PROP} {k : Ce} {c : K} (hk : k ∈ S) :
    wsat S d ∗ tag k c ∗ d c ∗ ownD k ⊢ wsat S d ∗ ownE {name (PROP := PROP) k} := by
  conv => lhs; unfold wsat
  iintro ⟨⟨%l, %hl, Hpend, Hl⟩, #Htag, Hd, HD⟩
  ihave %hkl := pend_tag hk $$ [$Hpend $Htag]
  icases bigSepL_mem_acc (Φ := wsatEntry d) (mem_ofList.2 hkl) $$ Hl with ⟨⟨%c', #Htag', Hk⟩, Hl⟩
  ihave %hc := tag_agree (c' := c') $$ [$Htag $Htag']
  subst hc
  icases Hk with (⟨Hd', HD'⟩ | HE)
  · iexfalso
    iapply ownD_exclusive (k := k) $$ [$HD $HD']
  · iframe
    iapply wsat_intro l hl fun _ _ => mem_ofList.symm
    iframe
    iapply Hl
    iexists c
    iframe Htag
    ileft
    iframe

/-- World satisfaction after the registration of a fresh cell `k`, from its entry. -/
private theorem wsat_cons {S : NSet Ce} {d : K → PROP} {l : List Ce} {k : Ce}
    (hl : l.Nodup ∧ ∀ k ∈ l, k ∈ S) (hkl : k ∉ l) (hkS : k ∈ S) :
    pend S (ofList l ∪ {k}) ∗ ([∗list] k ∈ l, wsatEntry d k) ⊢
      wsatEntry d k -∗ wsat S d := by
  iintro ⟨Hpend, Hl⟩ Hk
  iapply wsat_intro (A := ofList l ∪ {k}) (k :: l)
    ⟨List.nodup_cons.mpr ⟨hkl, hl.1⟩, fun _ hk' => (List.mem_cons.mp hk').elim (· ▸ hkS) (hl.2 _)⟩
    fun _ _ => by simp only [mem_union, ← mem_ofList, mem_singleton, List.mem_cons]; exact Or.comm
  iframe

/-- Allocation at a label `c k` that may depend on the fresh cell `k`: the body is established
after the cell and its tag are known, from the wand, which may use the tag. -/
theorem tag_alloc_dep {S : NSet Ce} {d : K → PROP} (c : Ce → K) (φ : Ce → Prop)
    (hfresh : PredInfinite fun k => k ∈ S ∧ φ k ∧ admits (PROP := PROP) k (c k)) :
    wsat S d ∗ (∀ k, ⌜φ k⌝ -∗ tag k (c k) -∗ d (c k)) ⊢
      |==> ∃ k, ⌜φ k⌝ ∗ wsat S d ∗ tag k (c k) := by
  conv => lhs; unfold wsat
  iintro ⟨⟨%l, %hl, Hpend, Hl⟩, Hd⟩
  obtain ⟨k, ⟨hkS, hφ, hadm⟩, hkl⟩ := hfresh l
  imod pend_alloc (A := ofList l) hkS (mt mem_ofList.2 hkl) hadm $$ Hpend with ⟨Hpend, #Htag, HD⟩
  ispecialize Hd $$ %k %hφ Htag
  imodintro
  iexists k
  iframe %hφ Htag
  iapply wsat_cons hl hkl hkS $$ [$Hpend $Hl]
  iexists c k
  iframe Htag
  ileft
  iframe

/-- Allocation of an open cell at a label `c k` that may depend on the fresh cell `k`: world
satisfaction comes back once the enabled token of the name of `k` is given, and the body is given
later, when `k` is closed (`tag_close`). -/
theorem tag_alloc_open {S : NSet Ce} {d : K → PROP} (c : Ce → K) (φ : Ce → Prop)
    (hfresh : PredInfinite fun k => k ∈ S ∧ φ k ∧ admits (PROP := PROP) k (c k)) :
    wsat S d ⊢
      |==> ∃ k, ⌜φ k⌝ ∗ (ownE {name (PROP := PROP) k} -∗ wsat S d) ∗ tag k (c k) ∗ ownD k := by
  conv => lhs; unfold wsat
  iintro ⟨%l, %hl, Hpend, Hl⟩
  obtain ⟨k, ⟨hkS, hφ, hadm⟩, hkl⟩ := hfresh l
  imod pend_alloc (A := ofList l) hkS (mt mem_ofList.2 hkl) hadm $$ Hpend with ⟨Hpend, #Htag, HD⟩
  imodintro
  iexists k
  iframe %hφ Htag HD
  iintro HE
  iapply wsat_cons hl hkl hkS $$ [$Hpend $Hl]
  iexists c k
  iframe Htag
  iright
  iexact HE

/-! ## Locality of the decoder -/

section DecAgree

omit [BIAffine PROP]

/-- The decoders agree on the labels admitted by the cells of `S`. -/
def DecAgree (S : NSet Ce) (d d' : K → PROP) : Prop :=
  ∀ k c, k ∈ S → Registry.admits (PROP := PROP) k c → (d c ⊣⊢ d' c)

variable {S : NSet Ce} {d d' : K → PROP}

theorem wsat_mono_on (h : ∀ k c, k ∈ S → Registry.admits (PROP := PROP) k c → d c ⊢ d' c) :
    wsat S d ⊢ wsat S d' := by
  unfold wsat
  refine exists_mono fun l => pure_elim _ sep_elim_left fun hl => ?_
  refine sep_mono_right <| sep_mono_right <| bigSepL_mono fun {_ k} hi => ?_
  have hk : k ∈ S := hl.2 k (List.mem_of_getElem? hi)
  refine exists_mono fun c => pure_elim _ ((sep_mono_left tag_admits).trans sep_elim_left)
    fun ha => ?_
  exact sep_mono_right (or_mono (sep_mono_left (h k c hk ha)) .rfl)

theorem wsat_congr_on (h : DecAgree S d d') : wsat S d ⊣⊢ wsat S d' :=
  ⟨wsat_mono_on fun k c hk ha => (h k c hk ha).1, wsat_mono_on fun k c hk ha => (h k c hk ha).2⟩

end DecAgree

theorem wsat_union {S S' : NSet Ce} {d : K → PROP} (hSS' : S ## S') :
    wsat (S ∪ S') d ⊣⊢ wsat S d ∗ wsat S' d := by
  classical
  constructor
  · conv => lhs; unfold wsat
    iintro ⟨%l, %hl, Hpend, Hl⟩
    icases (pend_union hSS').1 $$ Hpend with ⟨HpS, HpS'⟩
    icases (bigSepL_filter_split (wsatEntry d) (fun k => decide (k ∈ S)) l).1 $$ Hl
      with ⟨HlS, HlS'⟩
    isplitl [HpS HlS]
    · iapply wsat_intro (A := ofList l) (l.filter fun k => decide (k ∈ S))
        ⟨hl.1.sublist List.filter_sublist, fun k hk => by simpa using (List.mem_filter.mp hk).2⟩
        fun k hk => by simp [← mem_ofList, List.mem_filter, hk]
      iframe
    · iapply wsat_intro (A := ofList l) (l.filter fun k => !decide (k ∈ S))
        ⟨hl.1.sublist List.filter_sublist, fun k hk => by
          have ⟨hkl, hkS⟩ := List.mem_filter.mp hk
          exact (mem_union.1 (hl.2 k hkl)).resolve_left (by simpa using hkS)⟩
        fun k hk => by simpa [← mem_ofList, List.mem_filter] using fun _ h => hSS' k ⟨h, hk⟩
      iframe
  · conv => lhs; unfold wsat
    iintro ⟨⟨%lS, %hlS, HpS, HlS⟩, ⟨%lS', %hlS', HpS', HlS'⟩⟩
    iapply wsat_intro (S := S ∪ S') (A := ofList (lS ++ lS')) (lS ++ lS')
      ⟨List.nodup_append.mpr ⟨hlS.1, hlS'.1, fun k hk _ hk' h =>
        hSS' k ⟨hlS.2 k hk, h ▸ hlS'.2 _ hk'⟩⟩,
        fun k hk => (List.mem_append.mp hk).imp (hlS.2 k) (hlS'.2 k)⟩
      fun _ _ => mem_ofList.symm
    isplitl [HpS HpS']
    · iapply (pend_union hSS').2
      isplitl [HpS]
      · iapply pend_congr ?_ $$ HpS
        intro k hk
        simp only [← mem_ofList, List.mem_append, iff_self_or]
        exact fun h => (hSS' k ⟨hk, hlS'.2 k h⟩).elim
      · iapply pend_congr ?_ $$ HpS'
        intro k hk
        simp only [← mem_ofList, List.mem_append, iff_or_self]
        exact fun h => (hSS' k ⟨hlS.2 k h, hk⟩).elim
    · iapply bigSepL_append.2
      iframe

end NoStepIndex

end

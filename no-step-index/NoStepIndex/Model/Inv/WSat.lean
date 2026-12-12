module

public import NoStepIndex.Model.Inv.NSet
public import Iris.BI.BigOp

/-! # World satisfaction without a later

World satisfaction `wsat S d` over a domain `S` of names, at a decoder `d` from labels to
propositions. It lists the names registered so far: each entry is either *closed*, holding its
body `d c` and the disabled token, or *open*, holding the enabled token. Opening an invariant
yields its body itself; there is no later modality anywhere
(`docs/ordinal-semantic-levels-for-higher-order-separation-logic.md`, §4).

The laws: opening and closing (`ownI_open`, `ownI_close`), allocation (`ownI_alloc`,
`ownI_alloc_open`, and `ownI_alloc_dep`, whose label depends on the fresh name), the splitting
of a domain into disjoint parts (`wsat_union`, note 1's `W_b ≡ ↑W_a ∗ T_{a,b}`),
independence from the decoder up to equivalence (`wsat_congr`), and the locality of the decoder:
world satisfaction over `S` reads the decoder only at the labels admitted by the names of `S`,
so decoders that agree there (`DecAgree`) give equivalent world satisfaction
(`wsat_congr_on`). -/

@[expose] public noncomputable section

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
  iprop(∃ l : List Nm, ⌜l.Nodup ∧ ∀ k ∈ l, S k⌝ ∗ pend S (· ∈ l) ∗
    [∗list] k ∈ l, ∃ c, tag k c ∗ ((d c ∗ ownD k) ∨ ownE (NSet.single k)))

omit [BIAffine PROP] in
/-- World satisfaction, with its entries folded into `wsatEntry`. -/
theorem wsat_eq (S : NSet Nm) (d : K → PROP) :
    wsat S d = iprop(∃ l : List Nm, ⌜l.Nodup ∧ ∀ k ∈ l, S k⌝ ∗ pend S (· ∈ l) ∗
      [∗list] k ∈ l, wsatEntry d k) := rfl

omit [BIAffine PROP] in
/-- With no name registered yet, world satisfaction over a domain `S` is the pending cells of all
of `S`. -/
theorem wsat_of_pend {S : NSet Nm} {d : K → PROP} :
    pend (PROP := PROP) S NSet.empty ⊢ wsat S d := by
  rw [wsat_eq]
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

omit [BIAffine PROP] in
/-- Two enabled tokens of the same name are contradictory. -/
theorem ownE_single_twice (k : Nm) :
    ownE (PROP := PROP) (NSet.single k) ∗ ownE (NSet.single k) ⊢ False :=
  ownE_disjoint.trans (pure_mono (NSet.not_disjoint_single k)) |>.trans (pure_elim' False.elim)

omit [BIAffine PROP] in
/-- From `pend` and a tag of a name in the domain, the name is registered (keeping both). -/
theorem pend_tag_keep {S A : NSet Nm} {k : Nm} {c : K} (hk : S k) :
    pend (PROP := PROP) S A ∗ tag k c ⊢ ⌜A k⌝ ∗ pend S A ∗ tag k c :=
  (and_intro (pend_tag hk) .rfl).trans persistent_and_sep_mp

/-- Opening: from world satisfaction, the tag of `k` and `k`'s enabled token, obtain the body
and the disabled token. -/
theorem ownI_open {S : NSet Nm} {d : K → PROP} {k : Nm} {c : K} (hk : S k) :
    wsat S d ∗ tag k c ∗ ownE (NSet.single k) ⊢ wsat S d ∗ d c ∗ ownD k := by
  rw [wsat_eq]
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
  · iexfalso
    iapply ownE_single_twice k
    isplitl [HE] <;> iassumption

/-- Closing: from world satisfaction, the tag of `k`, the body and the disabled token, obtain
`k`'s enabled token. -/
theorem ownI_close {S : NSet Nm} {d : K → PROP} {k : Nm} {c : K} (hk : S k) :
    wsat S d ∗ tag k c ∗ d c ∗ ownD k ⊢ wsat S d ∗ ownE (NSet.single k) := by
  rw [wsat_eq]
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

/-- Name-dependent allocation (in the style of Iris's `own_alloc_cofinite_dep`): register a fresh
name `k` of the domain, satisfying `φ`, with a label `c k` that may depend on the name. The body
`d (c k)` is established *after* the name and its tag are known, from the wand, which may use
the tag. -/
theorem ownI_alloc_dep {S : NSet Nm} {d : K → PROP} (c : Nm → K) (φ : Nm → Prop)
    (hfresh : ∀ l : List Nm, ∃ k, k ∉ l ∧ S k ∧ φ k ∧ admits (PROP := PROP) k (c k)) :
    wsat S d ∗ (∀ k, ⌜φ k⌝ -∗ tag k (c k) -∗ d (c k)) ⊢
      |==> ∃ k, ⌜φ k⌝ ∗ wsat S d ∗ tag k (c k) := by
  rw [wsat_eq]
  iintro ⟨⟨%l, %hl, Hpend, Hl⟩, Hd⟩
  obtain ⟨k, hkl, hkS, hφ, hadm⟩ := hfresh l
  imod pend_alloc (A := (· ∈ l)) hkS hkl hadm $$ Hpend with ⟨Hpend, #Htag, HD⟩
  ispecialize Hd $$ %k %hφ Htag
  imodintro
  iexists k
  isplitr
  · ipureintro; exact hφ
  isplitl
  · iexists k :: l
    isplitr
    · ipureintro
      refine ⟨List.nodup_cons.mpr ⟨hkl, hl.1⟩, ?_⟩
      intro k' hk'
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact hkS
      · exact hl.2 k' hk'
    isplitl [Hpend]
    · iapply pend_congr ?_ $$ Hpend
      intro k' _
      simp only [NSet.union, NSet.single, List.mem_cons]
      exact Or.comm
    iapply bigSepL_cons.2
    isplitl [Hd HD]
    · iexists c k
      isplitr
      · iassumption
      ileft; isplitl [Hd] <;> iassumption
    · iexact Hl
  · iassumption

/-- Allocation: register a fresh name `k` of the domain, satisfying `φ`, with the label `c`,
storing the body `d c`. Freshness is relative to any finite list of names. (`ownI_alloc_dep` at
a constant label.) -/
theorem ownI_alloc {S : NSet Nm} {d : K → PROP} {c : K} (φ : Nm → Prop)
    (hfresh : ∀ l : List Nm, ∃ k, k ∉ l ∧ S k ∧ φ k ∧ admits (PROP := PROP) k c) :
    wsat S d ∗ d c ⊢ |==> ∃ k, ⌜φ k⌝ ∗ wsat S d ∗ tag k c := by
  iintro ⟨Hw, Hd⟩
  iapply ownI_alloc_dep (fun _ => c) φ hfresh
  isplitl [Hw]
  · iexact Hw
  · iintro %_ %_ _
    iexact Hd

/-- Allocation of an open invariant: register a fresh name `k` of the domain, satisfying `φ`,
with the label `c`, whose body is supplied later (by closing it with `ownI_close`). -/
theorem ownI_alloc_open {S : NSet Nm} {d : K → PROP} {c : K} (φ : Nm → Prop)
    (hfresh : ∀ l : List Nm, ∃ k, k ∉ l ∧ S k ∧ φ k ∧ admits (PROP := PROP) k c) :
    wsat S d ⊢ |==> ∃ k, ⌜φ k⌝ ∗ (ownE (NSet.single k) -∗ wsat S d) ∗ tag k c ∗ ownD k := by
  rw [wsat_eq]
  iintro ⟨%l, %hl, Hpend, Hl⟩
  obtain ⟨k, hkl, hkS, hφ, hadm⟩ := hfresh l
  imod pend_alloc (A := (· ∈ l)) hkS hkl hadm $$ Hpend with ⟨Hpend, #Htag, HD⟩
  imodintro
  iexists k
  isplitr
  · ipureintro; exact hφ
  isplitr [HD]
  · iintro HE
    iexists k :: l
    isplitr
    · ipureintro
      refine ⟨List.nodup_cons.mpr ⟨hkl, hl.1⟩, ?_⟩
      intro k' hk'
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact hkS
      · exact hl.2 k' hk'
    isplitl [Hpend]
    · iapply pend_congr ?_ $$ Hpend
      intro k' _
      simp only [NSet.union, NSet.single, List.mem_cons]
      exact Or.comm
    iapply bigSepL_cons.2
    isplitl [HE]
    · iexists c
      isplitr
      · iassumption
      iright; iassumption
    · iexact Hl
  · isplitr <;> iassumption

/-! ## Locality of the decoder

A registered name carries only a label it admits (`Registry.tag_admits`), so world satisfaction
over the domain `S` reads the decoder only at the labels admitted by the names of `S`: decoders
that agree there give the same world satisfaction (`wsat_congr_on`). -/

section DecAgree

omit [BIAffine PROP]

/-- The decoders agree on the labels admitted by the names of `S`. -/
def DecAgree (S : NSet Nm) (d d' : K → PROP) : Prop :=
  ∀ k c, S k → Registry.admits (PROP := PROP) k c → (d c ⊣⊢ d' c)

variable {S S' : NSet Nm} {d d' d'' : K → PROP}

/-- Every decoder agrees with itself. -/
theorem DecAgree.refl (S : NSet Nm) (d : K → PROP) : DecAgree S d d :=
  fun _ _ _ _ => .rfl

/-- Agreement is symmetric. -/
theorem DecAgree.symm (h : DecAgree S d d') : DecAgree S d' d :=
  fun k c hk ha => (h k c hk ha).symm

/-- Agreement is transitive. -/
theorem DecAgree.trans (h₁ : DecAgree S d d') (h₂ : DecAgree S d' d'') : DecAgree S d d'' :=
  fun k c hk ha => (h₁ k c hk ha).trans (h₂ k c hk ha)

/-- Agreement on a domain is agreement on any smaller domain. -/
theorem DecAgree.mono (hS : NSet.Subset S' S) (h : DecAgree S d d') : DecAgree S' d d' :=
  fun k c hk ha => h k c (hS k hk) ha

/-- Decoders that agree everywhere agree on every domain. -/
theorem DecAgree.of_forall (h : ∀ c, d c ⊣⊢ d' c) : DecAgree S d d' :=
  fun _ c _ _ => h c

/-- World satisfaction is monotone in the decoder at the labels admitted by the names of the
domain. -/
theorem wsat_mono_on (h : ∀ k c, S k → Registry.admits (PROP := PROP) k c → d c ⊢ d' c) :
    wsat S d ⊢ wsat S d' := by
  rw [wsat_eq, wsat_eq]
  refine exists_mono fun l => pure_elim _ sep_elim_left fun hl => ?_
  refine sep_mono_right <| sep_mono_right <| bigSepL_mono fun {_ k} hi => ?_
  have hk : S k := hl.2 k (List.mem_of_getElem? hi)
  refine exists_mono fun c => pure_elim _ ((sep_mono_left tag_admits).trans sep_elim_left)
    fun ha => ?_
  exact sep_mono_right (or_mono (sep_mono_left (h k c hk ha)) .rfl)

/-- World satisfaction over `S` depends on the decoder only at the labels admitted by the names
of `S`, up to equivalence. -/
theorem wsat_congr_on (h : DecAgree S d d') : wsat S d ⊣⊢ wsat S d' :=
  ⟨wsat_mono_on fun k c hk ha => (h k c hk ha).1, wsat_mono_on fun k c hk ha => (h k c hk ha).2⟩

/-- World satisfaction is monotone in the decoder. -/
theorem wsat_mono (h : ∀ c, d c ⊢ d' c) : wsat S d ⊢ wsat S d' :=
  wsat_mono_on fun _ c _ _ => h c

/-- World satisfaction depends on the decoder only up to equivalence. -/
theorem wsat_congr (h : ∀ c, d c ⊣⊢ d' c) : wsat S d ⊣⊢ wsat S d' :=
  wsat_congr_on (DecAgree.of_forall h)

end DecAgree

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] in
/-- Split a big separating conjunction over a list along a Boolean predicate. -/
theorem bigSepL_filter_split {A : Type _} (Φ : A → PROP) (p : A → Bool) (l : List A) :
    ([∗list] x ∈ l, Φ x) ⊣⊢
      ([∗list] x ∈ l.filter p, Φ x) ∗ [∗list] x ∈ l.filter (fun x => !p x), Φ x :=
  (bigSepL_perm (List.filter_append_perm p l).symm).trans bigSepL_append

section bigSepL

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K]

variable {A : Type _} {l : List A} {X Y : A → PROP}

/-- Introducing a disjunction under a big separating conjunction. -/
theorem bigSepL_or_intro_right : ([∗list] x ∈ l, Y x) ⊢ [∗list] x ∈ l, iprop(X x ∨ Y x) :=
  BigSepL.bigSepL_mono fun _ => or_intro_r

/-- Eliminating a conjunction under a big separating conjunction. -/
theorem bigSepL_and_elim_right : ([∗list] x ∈ l, iprop(X x ∧ Y x)) ⊢ [∗list] x ∈ l, Y x :=
  BigSepL.bigSepL_mono fun _ => and_elim_r

end bigSepL

section persistent

omit [BIUpdate PROP]

variable {R : PROP}

/-- A persistent proposition distributes over a big separating conjunction. -/
theorem sep_bigSepL_of_persistent [Persistent R] {A : Type _} {l : List A} {Ψ : A → PROP} :
    R ∗ ([∗list] x ∈ l, Ψ x) ⊢ [∗list] x ∈ l, iprop(R ∗ Ψ x) :=
  (sep_mono_left (intuitionistically_of_intuitionistic.2.trans
    (bigSepL_intro fun _ _ _ => intuitionistically_elim))).trans bigSepL_sep_eqv.2

end persistent

/-- World satisfaction over a disjoint union of domains splits into world satisfaction over
each (note 1, §4: `W_b ≡ ↑W_a ∗ T_{a,b}`). -/
theorem wsat_union {S T : NSet Nm} {d : K → PROP} (hST : NSet.Disjoint S T) :
    wsat (NSet.union S T) d ⊣⊢ wsat S d ∗ wsat T d := by
  classical
  rw [wsat_eq, wsat_eq, wsat_eq]
  constructor
  · iintro ⟨%l, %hl, Hpend, Hl⟩
    icases (pend_union hST).1 $$ Hpend with ⟨HpS, HpT⟩
    icases (bigSepL_filter_split (wsatEntry d) (fun k => decide (S k)) l).1 $$ Hl
      with ⟨HlS, HlT⟩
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
      isplitl [HpT]
      · iapply pend_congr ?_ $$ HpT
        intro k hk
        simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not, iff_self_and]
        exact fun _ h => hST k h hk
      · iexact HlT
  · iintro ⟨⟨%lS, %hlS, HpS, HlS⟩, ⟨%lT, %hlT, HpT, HlT⟩⟩
    iexists lS ++ lT
    isplitr
    · ipureintro
      refine ⟨List.nodup_append.mpr ⟨hlS.1, hlT.1, ?_⟩, fun k hk => ?_⟩
      · rintro a ha b hb rfl
        exact hST a (hlS.2 a ha) (hlT.2 a hb)
      · rcases List.mem_append.mp hk with hk | hk
        · exact Or.inl (hlS.2 k hk)
        · exact Or.inr (hlT.2 k hk)
    isplitl [HpS HpT]
    · iapply (pend_union hST).2
      isplitl [HpS]
      · iapply pend_congr ?_ $$ HpS
        intro k hk
        simp only [List.mem_append, iff_self_or]
        exact fun h => (hST k hk (hlT.2 k h)).elim
      · iapply pend_congr ?_ $$ HpT
        intro k hk
        simp only [List.mem_append, iff_or_self]
        exact fun h => (hST k (hlS.2 k h) hk).elim
    · iapply bigSepL_append.2
      isplitl [HlS]
      · iexact HlS
      · iexact HlT

end NoStepIndex

/-! ## Big separating conjunctions

An accessor for two elements of a big separating conjunction at once, as when two entries of a
list of resources held by an invariant are used together (the slots of the old and the new
context in a context switch, `Examples/ProgramLogic/Kernel/Store.lean`). -/

namespace NoStepIndex
open Iris BI BigSepL

/-- Two distinct elements of a list, taken out of a big separating conjunction together, with
the way to put them back. -/
theorem bigSepL_mem_acc₂ {PROP : Type _} [BI PROP] {A : Type _} [DecidableEq A] {Φ : A → PROP}
    {l : List A} {x y : A} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) :
    ([∗list] z ∈ l, Φ z) ⊢ Φ x ∗ Φ y ∗ (Φ x -∗ Φ y -∗ [∗list] z ∈ l, Φ z) := by
  have hp := List.perm_cons_erase hx
  have hy' : y ∈ l.erase x := (List.mem_erase_of_ne (Ne.symm hxy)).2 hy
  refine (bigSepL_perm hp).1.trans ?_
  refine Entails.trans ?_ (sep_mono_right (sep_mono_right
    (wand_mono_right (wand_mono_right (bigSepL_perm hp).2))))
  iintro ⟨Hx, Hl⟩
  icases bigSepL_mem_acc hy' $$ Hl with ⟨Hy, Hback⟩
  isplitl [Hx]
  · iexact Hx
  isplitl [Hy]
  · iexact Hy
  iintro Hx Hy
  iapply bigSepL_cons.2
  isplitl [Hx]
  · iexact Hx
  · iapply Hback $$ Hy

end NoStepIndex

end

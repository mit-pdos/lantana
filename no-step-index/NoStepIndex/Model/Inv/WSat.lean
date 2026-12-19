module

public import Iris.BI
public import Iris.ProofMode
public import NoStepIndex.Prelude.Iris
public import NoStepIndex.Model.Inv.Cells
public import NoStepIndex.Model.Ghost.In
public import NoStepIndex.Model.Ghost.Labels

/-! # The ghost state of invariants and world satisfaction

A world has invariants when the ghost state of invariants is a component of it (`InvIn GF U`, the
one class of the library, Iris-Lean's `WsatGS`), whose atoms are `tagAt`, `ownE`, `ownD` and
`pend`. World satisfaction `wsat S d` is over a set `S` of cells, so that it splits along a
disjoint union. A label is raw data, read by a decoder `d` that is a parameter of world
satisfaction and not of the ghost state, so that a decoder is defined afterwards, by a fixed point
that mentions the atoms; opening yields the body itself, with no later.

## Main statements
`wsat`, `tagAt_open`, `tagAt_close`, `tagAt_alloc_dep`, `wsat_union`, `wsat_congr_on` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI BigSepL Iris.Std.LawfulSet

universe w u v

/-- The ghost state of the invariants of one rank, for the labels `K`: a cell for every name. -/
abbrev RegF (K : Type w) : Type w := Cells K

/-- The world has the ghost state of invariants, over the labels of the family `U`. The family
is determined by the world: a world has one registry of invariants. -/
class InvIn (GF : Type w → Type w) [∀ X, UCMRA (GF X)] (U : outParam (Type w → Type w)) where
  /-- The ghost state of invariants is a component of the ghost state of the world. -/
  [toGhostIn : GhostIn (Over U RegF) GF]

attribute [instance_reducible, instance] InvIn.toGhostIn

namespace InvIn

variable {U F₁ F₂ : Type w → Type w} [∀ X, UCMRA (F₁ X)] [∀ X, UCMRA (F₂ X)]

instance refl : InvIn (Over U RegF) U := {}

instance left [InvIn F₁ U] : InvIn (GProd F₁ F₂) U := {}

instance right [InvIn F₂ U] : InvIn (GProd F₁ F₂) U := {}

end InvIn

/-! ## The unregistered cells, at every rank

Internal: the family that `pend` owns. -/

/-- The names of the cells of `S` of rank `r`. -/
def namesAt {I : Type u} (S : NSet (IName I)) (r : I) : NSet Name := fun i => (r, i) ∈ S

theorem mem_namesAt {I : Type u} {S : NSet (IName I)} {r : I} {i : Name} :
    i ∈ namesAt S r ↔ (r, i) ∈ S :=
  .rfl

section Families
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF U : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- Every cell of `S` outside `A` is unregistered, at the rank `r`. -/
def pendAt (S A : NSet (IName I)) (r : I) : RegF (LabelAt B GF U r) :=
  Cells.pend (namesAt S r) (namesAt A r)

variable {S S' A A' : NSet (IName I)} {r : I} {i : Name}

theorem pendAt_congr (h : ∀ k ∈ S, k ∈ A ↔ k ∈ A') :
    (pendAt S A : (r : I) → RegF (LabelAt B GF U r)) = pendAt S A' :=
  funext fun _ => Cells.pend_congr fun _ hS => h _ hS

theorem pendAt_union (h : S ## S') :
    (pendAt (S ∪ S') A : (r : I) → RegF (LabelAt B GF U r)) =
      fun r => (pendAt S A r : RegF (LabelAt B GF U r)) • pendAt S' A r :=
  funext fun _ => Cells.pend_union fun _ => h _

theorem pendAt_eq_op_single (hS : (r, i) ∈ S) (hA : (r, i) ∉ A) :
    (pendAt S A r : RegF (LabelAt B GF U r)) =
      (pendAt S (A ∪ {(r, i)}) r : RegF (LabelAt B GF U r)) • Cells.single i Cell.fresh := by
  unfold pendAt
  rw [Cells.pend_eq_op_single (S := namesAt S r) (A := namesAt A r) hS hA]
  congr 1
  exact Cells.pend_congr fun _ _ => by
    simp only [mem_namesAt, mem_union, mem_singleton, Prod.ext_iff, true_and]

theorem pendAt_apply_fresh (hS : (r, i) ∈ S) (hA : (r, i) ∉ A) :
    (pendAt S A r : RegF (LabelAt B GF U r)) i = Cell.fresh :=
  ite_eq_left ⟨hS, hA⟩

theorem pendAt_of_ne {s : I} (hs : s ≠ r) :
    (pendAt S A s : RegF (LabelAt B GF U s)) = pendAt S (A ∪ {(r, i)}) s :=
  Cells.pend_congr fun _ _ => by
    simp only [mem_namesAt, mem_union, mem_singleton, Prod.ext_iff, hs, false_and, or_false]

end Families

/-! ## The atoms and their laws -/

section Atoms
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-- The cell `(r, i)` is registered with the label `x` of rank `r` (Iris's `ownI`). -/
def tagAt (r : I) (i : Name) (x : LabelAt B GF U r) : IProp I B GF :=
  ownIn (F := Over U RegF) r (Cells.single i (Cell.tag x))

/-- The enabled tokens of the names of the mask `E`, kept at the rank zero, so that a mask fits at
every rank above zero. -/
def ownE (E : NSet Name) : IProp I B GF :=
  ownIn (F := Over U RegF) Rank.zero (Cells.en E)

/-- The disabled token of the cell `k`, kept at the rank of `k`. -/
def ownD (k : IName I) : IProp I B GF :=
  ownIn (F := Over U RegF) k.1 (Cells.single k.2 (Cell.dis : Cell (LabelAt B GF U k.1)))

/-- Every cell of `S` outside `A` is unregistered. World satisfaction holds it at the cells
registered so far, so that registering a cell updates `pend` alone. -/
def pend (S A : NSet (IName I)) : IProp I B GF :=
  ownGhostIn (F := Over U RegF) (pendAt S A)

instance tagAt_persistent (r : I) (i : Name) (x : LabelAt B GF U r) :
    Persistent (tagAt r i x : IProp I B GF) := by
  unfold tagAt; infer_instance

variable {r : I} {i : Name} {k : IName I} {E E₁ E₂ : NSet Name} {S S' A A' : NSet (IName I)}

theorem tagAt_agree {x y : LabelAt B GF U r} :
    (tagAt r i x ∗ tagAt r i y : IProp I B GF) ⊢ ⌜x = y⌝ :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun hv => by
    rw [discreteFunSingleton_op_eq, discreteFunSingleton_valid_iff] at hv
    exact Cell.tag_agree hv

theorem ownE_union (h : E₁ ## E₂) : (ownE (E₁ ∪ E₂) : IProp I B GF) ⊣⊢ ownE E₁ ∗ ownE E₂ := by
  unfold ownE
  rw [Cells.en_union h]
  exact ownOf_op

theorem ownE_disjoint : (ownE E₁ ∗ ownE E₂ : IProp I B GF) ⊢ ⌜E₁ ## E₂⌝ :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono Cells.disjoint_of_valid_en

theorem ownE_diff_sep (h : E₂ ⊆ E₁) :
    (ownE E₁ : IProp I B GF) ⊣⊢ ownE (E₁ \ E₂) ∗ ownE E₂ := by
  conv => lhs; rw [diff_subset_decomp h]
  exact ownE_union (disjoint_symm disjoint_diff_right)

theorem ownD_exclusive : (ownD k ∗ ownD k : IProp I B GF) ⊢ False := by
  refine ownOf_op.2.trans (ownOf_valid.trans (pure_elim' fun hv => ?_))
  rw [discreteFunSingleton_op_eq, discreteFunSingleton_valid_iff] at hv
  exact (Cell.not_valid_dis_op_dis hv).elim

theorem pend_congr (h : ∀ k ∈ S, k ∈ A ↔ k ∈ A') : (pend S A : IProp I B GF) ⊢ pend S A' := by
  unfold pend
  rw [pendAt_congr h]

theorem pend_union (h : S ## S') :
    (pend (S ∪ S') A : IProp I B GF) ⊣⊢ pend S A ∗ pend S' A := by
  unfold pend
  rw [pendAt_union h]
  exact ownGhostIn_op _ _

theorem pend_tag {x : LabelAt B GF U r} (hk : (r, i) ∈ S) :
    (pend S A ∗ tagAt r i x : IProp I B GF) ⊢ ⌜(r, i) ∈ A⌝ :=
  (ownGhostIn_ownIn_valid (F := Over U RegF) (r := r)).trans <| pure_mono fun hv =>
    Cells.mem_of_valid_pend_op_tag (A := namesAt A r) hk hv

theorem pend_alloc (x : LabelAt B GF U r) (hk : (r, i) ∈ S) (hA : (r, i) ∉ A) :
    (pend S A : IProp I B GF) ⊢ |==> (pend S (A ∪ {(r, i)}) ∗ tagAt r i x ∗ ownD (r, i)) := by
  unfold pend tagAt ownD
  iintro H
  icases (ownGhostIn_split (pendAt_eq_op_single hk hA)
    (fun s hs => pendAt_of_ne hs)).1 $$ H with ⟨Hp, Hf⟩
  have hup : (Cells.single i (Cell.fresh : Cell (LabelAt B GF U r))) ~~>
      (Cells.single i (Cell.tag x) : RegF (LabelAt B GF U r)) •
        (Cells.single i Cell.dis : RegF (LabelAt B GF U r)) := by
    rw [discreteFunSingleton_op_eq]
    exact discreteFunSingleton_update (Cell.fresh_update_tag x)
  imod ownOf_update hup $$ Hf with Ht
  icases ownOf_op.1 $$ Ht with ⟨Ht, Hd⟩
  imodintro
  iframe

end Atoms

/-! ## World satisfaction -/

private theorem exists_fresh {I : Type u} {r : I} {φ : Name → Prop} (hφ : PredInfinite φ)
    (l : List (IName I)) : ∃ i, φ i ∧ (r, i) ∉ l := by
  obtain ⟨i, hi, hil⟩ := hφ (l.map Prod.snd)
  exact ⟨i, hi, fun h => hil (List.mem_map.mpr ⟨_, h, rfl⟩)⟩

section WSat
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-- The entry of world satisfaction for the registered cell `k`: some label `x`, closed (the body
`d ⟨k.1, x⟩` and the disabled token of `k`) or open (the enabled token of the name of `k`). -/
abbrev wsatEntry (d : Label I B GF U → IProp I B GF) (k : IName I) : IProp I B GF :=
  iprop(∃ x : LabelAt B GF U k.1, tagAt k.1 k.2 x ∗ ((d ⟨k.1, x⟩ ∗ ownD k) ∨ ownE {k.2}))

/-- World satisfaction over the set `S` of cells, at the decoder `d`. The list `l` enumerates the
cells of `S` registered so far. -/
def wsat (S : NSet (IName I)) (d : Label I B GF U → IProp I B GF) : IProp I B GF :=
  iprop(∃ l : List (IName I),
    ⌜l.Nodup ∧ ∀ k ∈ l, k ∈ S⌝ ∗ pend S (ofList l) ∗ [∗list] k ∈ l, wsatEntry d k)

variable {S A : NSet (IName I)} {d : Label I B GF U → IProp I B GF} {r : I} {i : Name}

theorem wsat_intro (l : List (IName I))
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

theorem wsat_of_pend : (pend S ∅ : IProp I B GF) ⊢ wsat S d :=
  (sep_emp.2.trans (sep_mono_right bigSepL_nil.2)).trans <|
    wsat_intro [] ⟨List.nodup_nil, nofun⟩ fun _ _ => ⟨False.elim, nofun⟩

/-! ### Opening, closing and registering one cell

The counterparts of Iris-Lean's `ownI_open`, `ownI_close`, `ownI_alloc` and `ownI_alloc_open`. -/

theorem tagAt_open {x : LabelAt B GF U r} (hk : (r, i) ∈ S) :
    wsat S d ∗ tagAt r i x ∗ ownE {i} ⊢ wsat S d ∗ d ⟨r, x⟩ ∗ ownD (r, i) := by
  conv => lhs; unfold wsat
  iintro ⟨⟨%l, %hl, Hpend, Hl⟩, #Htag, HE⟩
  ihave %hkl := pend_tag hk $$ [$Hpend $Htag]
  icases bigSepL_mem_acc (Φ := wsatEntry d) (mem_ofList.2 hkl) $$ Hl with ⟨⟨%x', #Htag', Hk⟩, Hl⟩
  ihave %hx := tagAt_agree (y := x') $$ [$Htag $Htag']
  subst hx
  icases Hk with (⟨Hd, HD⟩ | HE')
  · iframe
    iapply wsat_intro l hl fun _ _ => mem_ofList.symm
    iframe
    iapply Hl
    iexists x
    iframe Htag
    iright
    iexact HE
  · ihave %h := ownE_disjoint $$ [$HE $HE']
    exact (disjoint_singleton_left.1 h (mem_singleton.2 rfl)).elim

theorem tagAt_close {x : LabelAt B GF U r} (hk : (r, i) ∈ S) :
    wsat S d ∗ tagAt r i x ∗ d ⟨r, x⟩ ∗ ownD (r, i) ⊢ wsat S d ∗ ownE {i} := by
  conv => lhs; unfold wsat
  iintro ⟨⟨%l, %hl, Hpend, Hl⟩, #Htag, Hd, HD⟩
  ihave %hkl := pend_tag hk $$ [$Hpend $Htag]
  icases bigSepL_mem_acc (Φ := wsatEntry d) (mem_ofList.2 hkl) $$ Hl with ⟨⟨%x', #Htag', Hk⟩, Hl⟩
  ihave %hx := tagAt_agree (y := x') $$ [$Htag $Htag']
  subst hx
  icases Hk with (⟨Hd', HD'⟩ | HE)
  · iexfalso
    iapply ownD_exclusive (k := (r, i)) $$ [$HD $HD']
  · iframe
    iapply wsat_intro l hl fun _ _ => mem_ofList.symm
    iframe
    iapply Hl
    iexists x
    iframe Htag
    ileft
    iframe

private theorem wsat_cons {l : List (IName I)} {k : IName I}
    (hl : l.Nodup ∧ ∀ k ∈ l, k ∈ S) (hkl : k ∉ l) (hkS : k ∈ S) :
    pend S (ofList l ∪ {k}) ∗ ([∗list] k ∈ l, wsatEntry d k) ⊢
      wsatEntry d k -∗ wsat S d := by
  iintro ⟨Hpend, Hl⟩ Hk
  iapply wsat_intro (A := ofList l ∪ {k}) (k :: l)
    ⟨List.nodup_cons.mpr ⟨hkl, hl.1⟩, fun _ hk' => (List.mem_cons.mp hk').elim (· ▸ hkS) (hl.2 _)⟩
    fun _ _ => by simp only [mem_union, ← mem_ofList, mem_singleton, List.mem_cons]; exact Or.comm
  iframe

theorem tagAt_alloc_dep (x : Name → LabelAt B GF U r) (φ : Name → Prop) (hS : ∀ i, (r, i) ∈ S)
    (hφ : PredInfinite φ) :
    wsat S d ∗ (∀ i, ⌜φ i⌝ -∗ tagAt r i (x i) -∗ d ⟨r, x i⟩) ⊢
      |==> ∃ i, ⌜φ i⌝ ∗ wsat S d ∗ tagAt r i (x i) := by
  conv => lhs; unfold wsat
  iintro ⟨⟨%l, %hl, Hpend, Hl⟩, Hd⟩
  obtain ⟨i, hφi, hil⟩ := exists_fresh hφ l
  imod pend_alloc (A := ofList l) (x i) (hS i) (mt mem_ofList.2 hil) $$ Hpend
    with ⟨Hpend, #Htag, HD⟩
  ispecialize Hd $$ %i %hφi Htag
  imodintro
  iexists i
  iframe %hφi Htag
  iapply wsat_cons hl hil (hS i) $$ [$Hpend $Hl]
  iexists x i
  iframe Htag
  ileft
  iframe

theorem tagAt_alloc_open (x : Name → LabelAt B GF U r) (φ : Name → Prop) (hS : ∀ i, (r, i) ∈ S)
    (hφ : PredInfinite φ) :
    wsat S d ⊢
      |==> ∃ i, ⌜φ i⌝ ∗ (ownE {i} -∗ wsat S d) ∗ tagAt r i (x i) ∗ ownD (r, i) := by
  conv => lhs; unfold wsat
  iintro ⟨%l, %hl, Hpend, Hl⟩
  obtain ⟨i, hφi, hil⟩ := exists_fresh hφ l
  imod pend_alloc (A := ofList l) (x i) (hS i) (mt mem_ofList.2 hil) $$ Hpend
    with ⟨Hpend, #Htag, HD⟩
  imodintro
  iexists i
  iframe %hφi Htag HD
  iintro HE
  iapply wsat_cons hl hil (hS i) $$ [$Hpend $Hl]
  iexists x i
  iframe Htag
  iright
  iexact HE

/-! ### Locality of the decoder and the union of sets of cells -/

theorem wsat_mono_on {d' : Label I B GF U → IProp I B GF}
    (h : ∀ k ∈ S, ∀ x : LabelAt B GF U k.1, d ⟨k.1, x⟩ ⊢ d' ⟨k.1, x⟩) :
    wsat S d ⊢ wsat S d' := by
  unfold wsat
  refine exists_mono fun l => pure_elim _ sep_elim_left fun hl => ?_
  refine sep_mono_right <| sep_mono_right <| bigSepL_mono fun {_ k} hi => ?_
  exact exists_mono fun x =>
    sep_mono_right (or_mono (sep_mono_left (h k (hl.2 k (List.mem_of_getElem? hi)) x)) .rfl)

theorem wsat_congr_on {d' : Label I B GF U → IProp I B GF}
    (h : ∀ k ∈ S, ∀ x : LabelAt B GF U k.1, d ⟨k.1, x⟩ ⊣⊢ d' ⟨k.1, x⟩) :
    wsat S d ⊣⊢ wsat S d' :=
  ⟨wsat_mono_on fun k hk x => (h k hk x).1, wsat_mono_on fun k hk x => (h k hk x).2⟩

theorem wsat_union {S S' : NSet (IName I)} (hSS' : S ## S') :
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

end WSat

end NoStepIndex

end

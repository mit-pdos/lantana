module

public import NoStepIndex.Model.Combined.Block
public import NoStepIndex.Model.InvTower.Invariants

/-! # The lookup block: same-level impredicative quantification at one rank

The example of `docs/positive-recursion-and-wp-inside-invariants.md` ("note 2"), §3, as a
recursive block (`NoStepIndex/Model/Labels/Block.lean`). The names of rank `r` of the signature
`LookupU` are

    LookupU X ::= lookup i | both p i          (i a local name, p : X a raw predicate of rank r)

and the operator of rank `r` reads them, relative to a candidate interpretation `X`, as

    F r X (lookup i)  = ∃ x : LabelAt B GF U r, tag (r, i) ⟨r, x⟩ ∗ decAt r X x
    F r X (both p i)  = lift r p ∗ F r X (lookup i)

where `decAt r X (.inl p) = lift r p` (the native labels of rank `r` are the base labels `base(p)`
of the note, `F(D)(base p) = ↑p`) and `decAt r X (.inr u) = X u`. So `lookup i` is "whatever the
name `(r, i)` of the same rank names" (the note's `F(D)(lookup j) = ∃ c, OwnTag(j, c) ∗ D(c)`),
and `both p i` puts a lower-level semantic parameter next to a lookup. The existential ranges over
*all* the labels of rank `r`, the lookup names included (`lookup i` itself among them), and its
witness is interpreted: this is same-level impredicative quantification. The tag depends only on
the raw label, so the operator is monotone (`lookupOp_mono`), and it observes the ghost state of
invariants up to rank `r` (`fits_lookupOp`): it is a block (`lookupBlock`), with a least
interpretation `lookupLfp` and a greatest `lookupGfp`.

Two kinds of names meet here: the names of the signature (`lookup i`, `both p i`), which a label
of rank `r` may be, and the invariant names `(r, i)` of the registry, which a lookup looks up.

The block is stated once, in any world `GF` that has invariants over an ambient signature `U`
(`[InvIn GF U]`) that contains the lookup names (`lookupBlock : SubBlock I B GF U LookupU`,
`NoStepIndex/Model/Labels/OpenBlock.lean`): the existential then ranges over all the labels of
rank `r` of `U`, those of other libraries included, and the laws of the lookup hold for any
`[LabelIn LookupU U]` and any interpretation `D` with `[lookupBlock.Solves D]`. At
`U := LookupU`, in the world of invariants over it (`GF := Over LookupU RegF`), it is a block, and
every fixed point solves it; `NoStepIndex/Examples/Model/Labels/LabelSum.lean` uses it in a sum of
signatures.

What is shown:

1. The block, `lookupLfp` and `lookupGfp`, both stratified decoders.
2. The equation of the note in terms of the decoder, for every solution `D`:
   `D r (lookup i) ⊣⊢ ∃ c, tag (r, i) c ∗ dec D c` (`lookup_eq`); the tag forces `c.1 = r`.
3. Base and step (`lookup_base`, `lookup_step`), and their converses through a known tag
   (`lookup_open_native`, `lookup_open_step`).
4. "The least fixed point admits lookup chains with an established base", exactly:
   `lookupLfp r u ⊣⊢ ∃ n, chain r n u` (`lookupLfp_iff_chain`).
5. The least interpretation excludes cycles (`lookupLfp_cycle`, `lookupLfp_self_cycle`,
   `lookupLfp_two_cycle`).
6. "A greatest interpretation can additionally admit a cycle backed by duplicable lookup
   fragments" (`lookupGfp_of_cycle`, `lookupGfp_self_cycle`, `lookupGfp_two_cycle`): the tags are
   persistent, so they back the cycle forever.
7. The two interpretations differ (`lookupGfp_not_entails_lookupLfp`), at the valid world owning
   the cyclic tag.
8. The strict gain over native storage (`lookup_strict_gain`): the meaning of the name `lookup i`
   of rank `r` fits at `Rank.succ r` and at no rank `s ≤ r`, so it is the decoding of no native
   label of any rank `s ≤ r`; yet it is the decoding of the name `lookup i` of rank `r`, and is
   stored at an invariant name of rank `r` (`invU N r (lookup i)`).
9. Use with the invariant library (`invU_lookup_acc`, `invU_lookup₂_acc` and the examples): a
   proposition `P` of rank `r` is stored under a name `(r, i₀)` as the native label of an
   invariant (`invP`); the lookup invariant `invU N r (lookup i₀)` is allocated from a second copy
   of `P` (allocation always requires establishing the body); opening it yields `P` (unfold, agree
   on the tag, decode) and closing takes `P`. The same through a chain of two lookups.
10. Allocation and cycles. With the name-dependent allocation `invU_alloc_dep`
    (`NoStepIndex/Model/InvTower/Invariants.lean`, from `inv_alloc_dep` and `ownI_alloc_dep` of the
    generic library), the body is established after the fresh name and its tag are known. At
    `dec lookupGfp` a self-referential name (`(r, i)` with the label `lookup i`) is allocated from
    nothing (`selfLookup_alloc_gfp`); at `dec lookupLfp` the required body is contradictory
    (`lookupLfp_self_cycle`), and the premise of the allocation is derivable from no valid ghost
    state (`not_selfLookup_alloc_lfp`). With the ordinary `inv_alloc` neither can even be stated:
    the label, hence the name it looks up, is fixed before the fresh name is chosen. "A cycle of
    as-yet unallocated names supplies no initial resources": at `dec lookupLfp` the body of a
    name on a cycle is contradictory once the tags of the cycle exist (`lookupLfp_cycle`), so the
    name that closes a cycle can never be allocated; at `dec lookupGfp` the tags alone back it.

## What was awkward

* *Unfolding a definition inside a proof-mode hypothesis.* The proof mode finds the connectives of
  a hypothesis by instance search, which does not unfold definitions (`lookupBody`, `chain`,
  `lookupCycle`) nor reduce `dec D ⟨r, .inr u⟩` to `D r u` or `decAt r X x` on a constructor. The
  workarounds: `unfold` the definition in the entailment before `iintro`; once inside, rewrite the
  whole proof-mode goal (hypotheses included) with `rw [dec_eq_decAt]`, `rw [dec_inr]`,
  `rw [dec_invP_label]` or `simp only [decAt_inr, ...]`; or go through an `ihave` with a stated
  entailment (`(lookup_eq (D := D) r i).1 $$ HD`).
* *Agreement and dependent labels.* A tag's label is a dependent pair `⟨r, x⟩`. Agreement of two
  tags with labels of the same, known rank is stated once (`tag_agree_mk`, in
  `NoStepIndex/Model/InvTower/Registry.lean`) to get `x = y` instead of an equation of dependent
  pairs; then `subst` works inside the proof mode. When the label `c` comes from the equation of
  the note (an arbitrary `c : Label`), the rank is first extracted (`tag_rank`), and `obtain rfl`
  merges it.
* *Candidates for induction and coinduction* are families defined by cases on the label; a named
  definition (`cycleCandidate`, `acyclicCandidate`) keeps the goals readable and is unfolded by
  `simp only` after the label is known.
* *Arguments the proof mode cannot infer.* A lemma about any solution `D` (with an instance
  argument `[lookupBlock.Solves D]`), or one taking `HasRank.fits`, used in `iapply`, `imod` or
  `ihave`, needs `(D := D)` or `(P := P)`: the term is elaborated before it is matched against the
  goal, and an unresolved instance is reported by `istart` as a proposition that is not an emp
  valid, which does not point at the missing argument. Induction and coinduction need the
  candidate (`(X := ...)`): it is not found by higher-order unification from the goal.
* *The signature of a world.* In the world `Over LookupU RegF` the signature `U` is an output of
  the instance `InvIn GF U`, so it is not known when a lemma on any solution is unified with a
  goal that applies `D` to a name: `D r (LabelIn.inj v)` does not unify with `D r v` until the
  injection is found. Such a lemma needs `(D := D)` there (`not_fits_lookup`,
  `invU_lookup₂_acc`).
* *Handles are definitions.* `invP N P` and `invU N r u` are not unfolded by the proof mode, so a
  generic lemma on `inv (nspace r N) c` does not apply to them; the forms with the name exposed are
  stated for each (`invP_nspace`, `invU_nspace`).
* *Pure case splits* inside the proof mode (`by_cases` on a Lean proposition) work directly, and
  so does `subst` of an equation obtained with `ihave %e := ...`.

Nothing needed a later, a step index, or a new resource algebra: the ghost state of invariants
(`NoStepIndex/Model/InvTower/Registry.lean`) is built before the block, and the operator only
mentions its atoms. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace LookupExamples
open Iris Iris.BI Iris.ProofMode ORA Registry

universe u

/-! ## The labels, the operator and the block -/

/-- The names of the lookup block, carrying data of type `X` (at rank `r`, `X` is the carrier
`Carrier B GF r` of the raw predicates of rank `r`). -/
inductive LookupU (X : Type u) : Type u where
  /-- Whatever the name `(r, i)` of the same rank names. -/
  | lookup (i : Name)
  /-- A raw predicate `p` of rank `r` (a lower-level semantic parameter) next to the lookup of
  the name `(r, i)`. -/
  | both (p : X) (i : Name)

section Open
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {GF : Type u → Type u}
  [∀ X, UCMRA (GF X)] {U : Type u → Type u} [InvIn GF U]

/-- The lookup of the name `(r, i)` relative to a candidate interpretation `X` of the ambient
labels of rank `r`: the name is registered with some label `x` of rank `r`, and `x` holds,
decoded with `X`. The existential ranges over all the labels of rank `r` of the ambient
signature, the lookup names and those of the other libraries included. -/
def lookupBody (r : I) (X : U (Carrier B GF r) → IProp I B GF) (i : Name) : IProp I B GF :=
  iprop(∃ x : LabelAt B GF U r, Registry.tag (r, i) ⟨r, x⟩ ∗ decAt r X x)

/-- The operator of the lookup block at rank `r`, open in the ambient signature `U`. -/
def lookupOp (r : I) (X : U (Carrier B GF r) → IProp I B GF) :
    LookupU (Carrier B GF r) → IProp I B GF
  | .lookup i => lookupBody r X i
  | .both p i => iprop(lift r p ∗ lookupBody r X i)

variable {r : I}

/-- The lookup is monotone in the candidate: the tag does not depend on it. -/
theorem lookupBody_mono {X Y : U (Carrier B GF r) → IProp I B GF} (h : ∀ u, X u ⊢ Y u)
    (i : Name) : lookupBody r X i ⊢ lookupBody r Y i :=
  exists_mono fun x => sep_mono_right (decAt_mono h x)

/-- The monotonicity certificate of the lookup block. -/
theorem lookupOp_mono (r : I) ⦃X Y : U (Carrier B GF r) → IProp I B GF⦄ (h : ∀ u, X u ⊢ Y u)
    (v : LookupU (Carrier B GF r)) : lookupOp r X v ⊢ lookupOp r Y v := by
  cases v with
  | lookup i => exact lookupBody_mono h i
  | both p i => exact sep_mono_right (lookupBody_mono h i)

/-- The lookup fits at `Rank.succ r` if the candidate does: the tag of a name of rank `r` fits at
`Rank.succ r`, and so does every decoded label of rank `r`. -/
theorem fits_lookupBody {X : U (Carrier B GF r) → IProp I B GF}
    (h : ∀ u, Fits (Rank.succ r) (X u)) (i : Name) : Fits (Rank.succ r) (lookupBody r X i) :=
  Fits.exists fun x => (fits_tag (Rank.lt_succ r)).sep (fits_decAt h x)

/-- The level certificate of the lookup block. -/
theorem fits_lookupOp (r : I) (X : U (Carrier B GF r) → IProp I B GF)
    (h : ∀ u, Fits (Rank.succ r) (X u)) (v : LookupU (Carrier B GF r)) :
    Fits (Rank.succ r) (lookupOp r X v) := by
  cases v with
  | lookup i => exact fits_lookupBody h i
  | both p i => exact ((fits_lift r p).mono (Rank.le_succ r)).sep (fits_lookupBody h i)

/-- The lookup block, open in the ambient signature `U`; at `U := LookupU` it is a block. -/
def lookupBlock : SubBlock I B GF U LookupU := ⟨lookupOp, lookupOp_mono, fits_lookupOp⟩

/-! ## The laws of any solution -/

section Solution

variable [LabelIn LookupU U] {D : (r : I) → U (Carrier B GF r) → IProp I B GF}
  [(lookupBlock (I := I) (B := B) (GF := GF)).Solves D] {i : Name}

/-- A lookup label unfolds to the lookup. -/
theorem unfold_lookup (r : I) (i : Name) :
    D r (LabelIn.inj (LookupU.lookup i)) ⊣⊢ lookupBody r (D r) i :=
  SubBlock.Solves.unfold (F := lookupBlock) r (.lookup i)

/-- A label `both p i` is the parameter next to the lookup. -/
theorem unfold_both (r : I) (p : Carrier B GF r) (i : Name) :
    D r (LabelIn.inj (LookupU.both p i)) ⊣⊢
      iprop(lift r p ∗ D r (LabelIn.inj (LookupU.lookup i))) :=
  (SubBlock.Solves.unfold (F := lookupBlock) r (.both p i)).trans
    (sep_congr_right (unfold_lookup r i).symm)

/-- The equation of note 2, §3, in terms of the decoder: the lookup of `(r, i)` is "some label
`c` is registered at `(r, i)`, and `c` holds", for every label of the ambient signature. The tag
forces `c.1 = r`, so the existential over all the labels is the existential over the labels of
rank `r` of the operator. -/
theorem lookup_eq (r : I) (i : Name) :
    D r (LabelIn.inj (LookupU.lookup i)) ⊣⊢
      iprop(∃ c : Label I B GF U, Registry.tag (r, i) c ∗ dec D c) := by
  refine (unfold_lookup r i).trans ⟨?_, ?_⟩
  · unfold lookupBody
    iintro ⟨%x, #Ht, Hx⟩
    iexists ⟨r, x⟩
    isplitr [Hx]
    · iexact Ht
    · rw [dec_eq_decAt]
      iexact Hx
  · unfold lookupBody
    iintro ⟨%c, #Ht, Hc⟩
    obtain ⟨s, x⟩ := c
    ihave %e := tag_rank $$ Ht
    obtain rfl : s = r := e
    iexists x
    isplitr [Hc]
    · iexact Ht
    · rw [← dec_eq_decAt]
      iexact Hc

/-- Opening a lookup through a known tag: with `(r, i)` registered with `x`, the lookup of
`(r, i)` gives the decoding of `x` (unfold, agree on the tag, decode). -/
theorem lookup_elim (x : LabelAt B GF U r) :
    Registry.tag (r, i) ⟨r, x⟩ ∗ D r (LabelIn.inj (LookupU.lookup i)) ⊢ dec D ⟨r, x⟩ := by
  refine (sep_mono_right (unfold_lookup r i).1).trans ?_
  unfold lookupBody
  iintro ⟨#Ht, %y, #Ht', Hy⟩
  ihave %e := tag_agree_mk $$ []
  · isplitl []
    · iexact Ht
    · iexact Ht'
  subst e
  rw [dec_eq_decAt]
  iexact Hy

/-- Closing a lookup through a known tag: with `(r, i)` registered with `x`, the decoding of `x`
gives the lookup of `(r, i)`. -/
theorem lookup_intro (x : LabelAt B GF U r) :
    Registry.tag (r, i) ⟨r, x⟩ ∗ dec D ⟨r, x⟩ ⊢ D r (LabelIn.inj (LookupU.lookup i)) := by
  refine Entails.trans ?_ (unfold_lookup r i).2
  unfold lookupBody
  iintro ⟨#Ht, Hd⟩
  iexists x
  isplitr [Hd]
  · iexact Ht
  · rw [← dec_eq_decAt]
    iexact Hd

/-- The base of a lookup: `(r, i)` registered with the native label of a proposition `P` of rank
`r`, and `P`. -/
theorem lookup_base {P : IProp I B GF} (hP : Fits r P) :
    Registry.tag (r, i) ⟨r, .inl (repr r P)⟩ ∗ P ⊢ D r (LabelIn.inj (LookupU.lookup i)) := by
  have h := lookup_intro (D := D) (i := i) (.inl (repr r P))
  rwa [dec_native hP] at h

/-- A step of a lookup: `(r, i)` registered with a name `u` of rank `r` (of any library of the
ambient signature), and the interpretation of `u`. -/
theorem lookup_step (u : U (Carrier B GF r)) :
    Registry.tag (r, i) ⟨r, .inr u⟩ ∗ D r u ⊢ D r (LabelIn.inj (LookupU.lookup i)) :=
  lookup_intro (.inr u)

/-- The converse of the base: through the native tag of `P`, the lookup gives back `P`. -/
theorem lookup_open_native {P : IProp I B GF} (hP : Fits r P) :
    Registry.tag (r, i) ⟨r, .inl (repr r P)⟩ ∗ D r (LabelIn.inj (LookupU.lookup i)) ⊢ P := by
  have h := lookup_elim (D := D) (i := i) (.inl (repr r P))
  rwa [dec_native hP] at h

/-- The converse of a step: through a tag with a name `u`, the lookup gives back the
interpretation of `u`. -/
theorem lookup_open_step (u : U (Carrier B GF r)) :
    Registry.tag (r, i) ⟨r, .inr u⟩ ∗ D r (LabelIn.inj (LookupU.lookup i)) ⊢ D r u :=
  lookup_elim (.inr u)

variable {S E : NSet (IName I)} {N : Name → Prop} {P : IProp I B GF}

/-- The accessor of the lookup invariant of a name `(r, i₀)` registered with the native label of
`P`: opening it yields `P` itself (unfold the lookup, agree on the tag, decode), and closing it
takes `P`. -/
theorem invU_lookup_acc [HasRank P r] {i₀ : Name} (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    Registry.tag (r, i₀) ⟨r, .inl (repr r P)⟩ ∗ invU N r (LabelIn.inj (LookupU.lookup i₀)) ⊢
      fupd S (dec D) E (NSet.diff E (nspace r N))
        iprop(P ∗ (P -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) := by
  iintro ⟨#Ht, #Hinv⟩
  imod invU_acc (D := D) (LabelIn.inj (LookupU.lookup i₀)) hS hE $$ Hinv with ⟨HD, Hclose⟩
  -- unfold the lookup: some label `c` is registered at `(r, i₀)`, and `c` holds
  icases (lookup_eq r i₀).1 $$ HD with ⟨%c, #Ht', Hc⟩
  -- agree on the tag: `c` is the native label of `P`
  ihave %e := tag_agree $$ []
  · isplitl []
    · iexact Ht
    · iexact Ht'
  subst e
  -- decode: the native label of `P` decodes to `P`
  rw [dec_invP_label]
  imodintro
  isplitl [Hc]
  · iexact Hc
  · iintro HP
    iapply Hclose
    iapply lookup_base (D := D) (HasRank.fits (P := P))
    isplitl []
    · iexact Ht
    · iexact HP

end Solution

end Open

/-! ## The block at the lookup names alone, in the world of invariants over them -/

section
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {r : I}

/-- The least interpretation of the lookup names. -/
abbrev lookupLfp :
    (r : I) → LookupU (Carrier B (Over LookupU RegF) r) → IProp I B (Over LookupU RegF) :=
  blockLfp lookupBlock

/-- The greatest interpretation of the lookup names. -/
abbrev lookupGfp :
    (r : I) → LookupU (Carrier B (Over LookupU RegF) r) → IProp I B (Over LookupU RegF) :=
  blockGfp lookupBlock

/-- Both interpretations are stratified, so either is a decoder for world satisfaction over a
cut. -/
example : Stratified (lookupLfp (I := I) (B := B)) ∧ Stratified (lookupGfp (I := I) (B := B)) :=
  ⟨inferInstance, inferInstance⟩

/-- The equation of the note at the least and at the greatest interpretation. -/
example {i : Name} :
    (lookupLfp (B := B) r (.lookup i) ⊣⊢
      iprop(∃ c : Label I B (Over LookupU RegF) LookupU,
        Registry.tag (r, i) c ∗ dec lookupLfp c)) ∧
    (lookupGfp (B := B) r (.lookup i) ⊣⊢
      iprop(∃ c : Label I B (Over LookupU RegF) LookupU,
        Registry.tag (r, i) c ∗ dec lookupGfp c)) :=
  ⟨lookup_eq (D := lookupLfp) r i, lookup_eq (D := lookupGfp) r i⟩

/-- Base and step at the least interpretation. -/
example {i : Name} {P : IProp I B (Over LookupU RegF)} (hP : Fits r P)
    (u : LookupU (Carrier B (Over LookupU RegF) r)) :
    (Registry.tag (r, i) ⟨r, .inl (repr r P)⟩ ∗ P ⊢ lookupLfp r (.lookup i)) ∧
      (Registry.tag (r, i) ⟨r, .inr u⟩ ∗ lookupLfp r u ⊢ lookupLfp r (.lookup i)) :=
  ⟨lookup_base hP, lookup_step u⟩

/-- Base and step at the greatest interpretation. -/
example {i : Name} {P : IProp I B (Over LookupU RegF)} (hP : Fits r P)
    (u : LookupU (Carrier B (Over LookupU RegF) r)) :
    (Registry.tag (r, i) ⟨r, .inl (repr r P)⟩ ∗ P ⊢ lookupGfp r (.lookup i)) ∧
      (Registry.tag (r, i) ⟨r, .inr u⟩ ∗ lookupGfp r u ⊢ lookupGfp r (.lookup i)) :=
  ⟨lookup_base hP, lookup_step u⟩

/-! ## The least interpretation: chains with an established base -/

/-- A lookup chain of `n` steps at rank `r` from a label, ending in a native label whose predicate
holds (an established base). A label `both q i` carries its parameter in front. -/
def chain (r : I) :
    Nat → LookupU (Carrier B (Over LookupU RegF) r) → IProp I B (Over LookupU RegF)
  | 0, .lookup i =>
    iprop(∃ p : Carrier B (Over LookupU RegF) r, Registry.tag (r, i) ⟨r, .inl p⟩ ∗ lift r p)
  | 0, .both q i =>
    iprop(lift r q ∗
      ∃ p : Carrier B (Over LookupU RegF) r, Registry.tag (r, i) ⟨r, .inl p⟩ ∗ lift r p)
  | n + 1, .lookup i =>
    iprop(∃ u, Registry.tag (r, i) ⟨r, .inr u⟩ ∗ chain r n u)
  | n + 1, .both q i =>
    iprop(lift r q ∗ ∃ u, Registry.tag (r, i) ⟨r, .inr u⟩ ∗ chain r n u)

/-- A chain from `both q i` is the parameter next to a chain from `lookup i`. -/
theorem chain_both (n : Nat) (q : Carrier B (Over LookupU RegF) r) (i : Name) :
    chain r n (.both q i) = iprop(lift r q ∗ chain r n (.lookup i)) := by
  cases n <;> rfl

/-- Every chain is below every solution. -/
theorem chain_le
    {D : (r : I) → LookupU (Carrier B (Over LookupU RegF) r) → IProp I B (Over LookupU RegF)}
    [lookupBlock.IsFixedPoint D] (n : Nat) (u : LookupU (Carrier B (Over LookupU RegF) r)) :
    chain r n u ⊢ D r u := by
  induction n generalizing u with
  | zero =>
    have h : ∀ i, chain r 0 (.lookup i) ⊢ D r (.lookup i) :=
      fun i => exists_elim fun p => lookup_intro (.inl p)
    cases u with
    | lookup i => exact h i
    | both q i =>
      rw [chain_both]
      exact (sep_mono_right (h i)).trans (unfold_both r q i).2
  | succ n ih =>
    have h : ∀ i, chain r (n + 1) (.lookup i) ⊢ D r (.lookup i) :=
      fun i => exists_elim fun u => (sep_mono_right (ih u)).trans (lookup_step u)
    cases u with
    | lookup i => exact h i
    | both q i =>
      rw [chain_both]
      exact (sep_mono_right (h i)).trans (unfold_both r q i).2

/-- The least interpretation admits exactly the lookup chains with an established base. -/
theorem lookupLfp_iff_chain (r : I) (u : LookupU (Carrier B (Over LookupU RegF) r)) :
    lookupLfp r u ⊣⊢ iprop(∃ n, chain r n u) := by
  refine ⟨?_, exists_elim fun n => chain_le n u⟩
  have hlookup : ∀ i, lookupBody (B := B) r (fun u => iprop(∃ n, chain r n u)) i ⊢
      iprop(∃ n, chain r n (.lookup i)) := by
    intro i
    unfold lookupBody
    iintro ⟨%x, #Ht, Hx⟩
    cases x with
    | inl p =>
      iexists 0
      simp only [chain, decAt_inl]
      iexists p
      isplitr [Hx]
      · iexact Ht
      · iexact Hx
    | inr u =>
      simp only [decAt_inr]
      icases Hx with ⟨%n, Hc⟩
      iexists n + 1
      simp only [chain]
      iexists u
      isplitr [Hc]
      · iexact Ht
      · iexact Hc
  refine blockLfp_ind lookupBlock (X := fun u => iprop(∃ n, chain r n u)) (fun u => ?_) u
  cases u with
  | lookup i => exact hlookup i
  | both q i =>
    refine (sep_mono_right (hlookup i)).trans (sep_exists_left.1.trans ?_)
    exact exists_mono fun n => (chain_both n q i).symm ▸ .rfl

/-! ## The least interpretation excludes cycles -/

/-- A cycle of lookups at rank `r` through the local names in `C`: every name of `C` is
registered with the lookup of a name of `C`. -/
def lookupCycle (r : I) (C : Name → Prop) : IProp I B (Over LookupU RegF) :=
  iprop(□ ∀ i, ⌜C i⌝ → ∃ j, ⌜C j⌝ ∧ Registry.tag (r, i) ⟨r, .inr (.lookup j)⟩)

variable {C : Name → Prop} {i j : Name}

/-- A cycle is persistent. -/
instance lookupCycle_persistent : Persistent (lookupCycle (B := B) r C) := by
  unfold lookupCycle; infer_instance

/-- In a cycle, a name of `C` is registered with the lookup of a name of `C`. -/
theorem lookupCycle_next (hi : C i) :
    lookupCycle (B := B) r C ⊢ ∃ j, ⌜C j⌝ ∗ Registry.tag (r, i) ⟨r, .inr (.lookup j)⟩ := by
  unfold lookupCycle
  iintro #Hc
  ihave ⟨%j, %hj, #Ht⟩ := Hc $$ %i %hi
  iexists j
  isplitr
  · ipureintro; exact hj
  · iexact Ht

/-- A name registered with its own lookup is a cycle. -/
theorem lookupCycle_self :
    Registry.tag (r, i) ⟨r, .inr (.lookup i)⟩ ⊢ lookupCycle (B := B) r (· = i) := by
  unfold lookupCycle
  iintro #Ht
  imodintro
  iintro %k %hk
  subst hk
  iexists k
  isplit
  · ipureintro; rfl
  · iexact Ht

/-- Two names registered with each other's lookups are a cycle. -/
theorem lookupCycle_two :
    Registry.tag (r, i) ⟨r, .inr (.lookup j)⟩ ∗ Registry.tag (r, j) ⟨r, .inr (.lookup i)⟩ ⊢
      lookupCycle (B := B) r (fun k => k = i ∨ k = j) := by
  unfold lookupCycle
  iintro ⟨#Hi, #Hj⟩
  imodintro
  iintro %k %hk
  rcases hk with rfl | rfl
  · iexists j
    isplit
    · ipureintro; exact Or.inr rfl
    · iexact Hi
  · iexists i
    isplit
    · ipureintro; exact Or.inl rfl
    · iexact Hj

/-- The candidate refuting a cycle through `C`: given the cycle, the looked-up name is not in
`C`. It is a pre-fixed point of the operator (`lookupLfp_cycle`). -/
def acyclicCandidate (r : I) (C : Name → Prop) :
    LookupU (Carrier B (Over LookupU RegF) r) → IProp I B (Over LookupU RegF)
  | .lookup j => iprop(lookupCycle r C -∗ ⌜¬C j⌝)
  | .both _ _ => iprop(True)

/-- The least interpretation excludes cycles: no name of a cycle has a lookup. -/
theorem lookupLfp_cycle (hi : C i) :
    lookupCycle (B := B) r C ∗ lookupLfp r (.lookup i) ⊢ False := by
  have key : lookupLfp (B := B) r (.lookup i) ⊢ iprop(lookupCycle r C -∗ ⌜¬C i⌝) := by
    refine blockLfp_ind lookupBlock (X := acyclicCandidate r C) (fun u => ?_) (.lookup i)
    cases u with
    | lookup j =>
      change lookupBody r _ j ⊢ iprop(lookupCycle r C -∗ ⌜¬C j⌝)
      unfold lookupBody
      iintro ⟨%x, #Ht, HX⟩ #Hc
      by_cases hj : C j
      · ihave ⟨%j', %hj', #Ht'⟩ := lookupCycle_next hj $$ Hc
        ihave %e := tag_agree_mk $$ []
        · isplitl []
          · iexact Ht
          · iexact Ht'
        subst e
        simp only [decAt_inr, acyclicCandidate]
        ihave %hn := HX $$ Hc
        exact (hn hj').elim
      · ipureintro; exact hj
    | both q j => exact true_intro
  iintro ⟨#Hc, HL⟩
  ihave HL := key $$ HL
  ihave %hn := HL $$ Hc
  exact (hn hi).elim

/-- A name registered with its own lookup has no lookup at the least interpretation. -/
theorem lookupLfp_self_cycle :
    Registry.tag (r, i) ⟨r, .inr (.lookup i)⟩ ∗ lookupLfp (B := B) r (.lookup i) ⊢ False :=
  (sep_mono_left lookupCycle_self).trans (lookupLfp_cycle rfl)

/-- Two names registered with each other's lookups have no lookup at the least interpretation. -/
theorem lookupLfp_two_cycle :
    Registry.tag (r, i) ⟨r, .inr (.lookup j)⟩ ∗ Registry.tag (r, j) ⟨r, .inr (.lookup i)⟩ ∗
      lookupLfp (B := B) r (.lookup i) ⊢ False :=
  sep_assoc.2.trans <| (sep_mono_left lookupCycle_two).trans (lookupLfp_cycle (Or.inl rfl))

/-! ## The greatest interpretation admits cycles -/

/-- The candidate backing a cycle through `C`: the lookup of a name of `C` holds by the cycle;
no other label is claimed. It is a post-fixed point of the operator (`lookupGfp_of_cycle`). -/
def cycleCandidate (r : I) (C : Name → Prop) :
    LookupU (Carrier B (Over LookupU RegF) r) → IProp I B (Over LookupU RegF)
  | .lookup j => iprop(⌜C j⌝ ∗ lookupCycle r C)
  | .both _ _ => iprop(False)

/-- The greatest interpretation admits a cycle backed by its (persistent, duplicable) tags. -/
theorem lookupGfp_of_cycle (hi : C i) : lookupCycle r C ⊢ lookupGfp (B := B) r (.lookup i) := by
  have key : cycleCandidate r C (.lookup i) ⊢ lookupGfp (B := B) r (.lookup i) := by
    refine blockGfp_coind lookupBlock (fun u => ?_) (.lookup i)
    cases u with
    | lookup j =>
      change iprop(⌜C j⌝ ∗ lookupCycle r C) ⊢ lookupBody r _ j
      unfold lookupBody
      iintro ⟨%hj, #Hc⟩
      ihave ⟨%j', %hj', #Ht⟩ := lookupCycle_next hj $$ Hc
      iexists .inr (.lookup j')
      isplitr
      · iexact Ht
      · simp only [decAt_inr, cycleCandidate]
        isplitr
        · ipureintro; exact hj'
        · iexact Hc
    | both q j => exact false_elim
  refine Entails.trans ?_ key
  change _ ⊢ iprop(⌜C i⌝ ∗ lookupCycle r C)
  iintro #Hc
  isplitr
  · ipureintro; exact hi
  · iexact Hc

/-- A name registered with its own lookup has a lookup at the greatest interpretation. -/
theorem lookupGfp_self_cycle :
    Registry.tag (r, i) ⟨r, .inr (.lookup i)⟩ ⊢ lookupGfp (B := B) r (.lookup i) :=
  lookupCycle_self.trans (lookupGfp_of_cycle rfl)

/-- Two names registered with each other's lookups have lookups at the greatest
interpretation. -/
theorem lookupGfp_two_cycle :
    Registry.tag (r, i) ⟨r, .inr (.lookup j)⟩ ∗ Registry.tag (r, j) ⟨r, .inr (.lookup i)⟩ ⊢
      lookupGfp (B := B) r (.lookup i) :=
  lookupCycle_two.trans (lookupGfp_of_cycle (Or.inl rfl))

/-! ## The two interpretations differ -/

/-- The valid world owning the tag of `(r, i)` with the label `x`. -/
theorem tag_holds_cell (r : I) (i : Name) (x : LabelAt B (Over LookupU RegF) LookupU r) :
    (Registry.tag (PROP := IProp I B (Over LookupU RegF)) (r, i) ⟨r, x⟩).holds
      (World.tagPoint r i x) :=
  tag_mk.2 _ tagAt_holds_point

/-- The greatest interpretation is not below the least one: at the valid world owning the tag of
`(r, i)` with the label `lookup i`, the greatest interpretation of `lookup i` holds, and the least
one would give `False`. -/
theorem lookupGfp_not_entails_lookupLfp (r : I) (i : Name) :
    ¬(lookupGfp (B := B) r (.lookup i) ⊢ lookupLfp r (.lookup i)) := by
  intro h
  have hT : Registry.tag (PROP := IProp I B (Over LookupU RegF)) (r, i)
      ⟨r, .inr (.lookup i)⟩ ⊢ False :=
    (and_intro .rfl (lookupGfp_self_cycle.trans h)).trans persistent_and_sep_mp |>.trans
      lookupLfp_self_cycle
  exact Pred.false_holds (hT _ (tag_holds_cell r i _))

/-! ## The strict gain over native storage -/

/-- The lookup of `(r, i)` holds somewhere, at every solution: at the world owning the tag of
`(r, i)` with a native label whose predicate holds everywhere. -/
theorem lookup_holds_somewhere
    {D : (r : I) → LookupU (Carrier B (Over LookupU RegF) r) → IProp I B (Over LookupU RegF)}
    [lookupBlock.IsFixedPoint D] (r : I) (i : Name) :
    ∃ w, (D r (.lookup i)).holds w := by
  let top : Carrier B (Over LookupU RegF) r := ofPred fun _ => True
  have hw : ✓ (World.tagPoint r i (.inl top) : World I B (Over LookupU RegF)) :=
    World.point_valid_iff.2 (GhostIn.valid_inj_iff.2 (RegF.single_valid_iff.2 (Cell.tag_valid _)))
  have hl : (lift r top).holds (World.tagPoint r i (.inl top)) :=
    lift_holds.mpr ⟨hw, _, ord_refl _, by simp [top]⟩
  exact ⟨_, (persistent_and_sep_mp.trans (lookup_intro (D := D) (.inl top))) _
    (Pred.and_holds.mpr ⟨tag_holds_cell r i _, hl⟩)⟩

/-- The lookup of `(r, i)` does not fit at `r`, at any solution: it owns a tag of rank `r`. -/
theorem not_fits_lookup
    {D : (r : I) → LookupU (Carrier B (Over LookupU RegF) r) → IProp I B (Over LookupU RegF)}
    [lookupBlock.IsFixedPoint D] (r : I) (i : Name) : ¬Fits r (D r (.lookup i)) := by
  obtain ⟨w, hw⟩ := lookup_holds_somewhere (D := D) r i
  have h : D r (.lookup i) ⊢ ∃ c, Registry.tag (r, i) c :=
    (lookup_eq (D := D) r i).1.trans (exists_mono fun _ => sep_elim_left)
  exact not_fits_of_entails_tag (k := (r, i)) h hw

/-- The strict gain of the block over native storage (note 2, §3): the meaning of the name
`lookup i` of rank `r` fits at `Rank.succ r` (it observes the tags of rank `r`) and at no rank
`s ≤ r`. So it is the decoding of no native label of any rank `s ≤ r`, at any decoder: native
storage of a proposition that reads the tags of rank `r` needs a rank above `r`. Yet it is the
decoding of the name `lookup i` of rank `r`, which is stored at an invariant name of rank `r`
(`invU N r (lookup i)`). -/
theorem lookup_strict_gain
    {D : (r : I) → LookupU (Carrier B (Over LookupU RegF) r) → IProp I B (Over LookupU RegF)}
    [lookupBlock.IsFixedPoint D] [Stratified D] (r : I) (i : Name) :
    Fits (Rank.succ r) (D r (.lookup i)) ∧
      (∀ s, s ≤ r → ¬Fits s (D r (.lookup i))) ∧
      (∀ (D' : (r : I) → LookupU (Carrier B (Over LookupU RegF) r) →
          IProp I B (Over LookupU RegF)) (s : I), s ≤ r →
        ∀ p : Carrier B (Over LookupU RegF) s, dec D' ⟨s, .inl p⟩ ≠ D r (.lookup i)) ∧
      dec D ⟨r, .inr (.lookup i)⟩ = D r (.lookup i) := by
  refine ⟨Stratified.fits r _, fun _ hs hF => not_fits_lookup r i (hF.mono hs),
    fun D' s hs p h => ?_, rfl⟩
  have hf : Fits s (dec D' ⟨s, .inl p⟩) := fits_lift s p
  rw [h] at hf
  exact not_fits_lookup r i (hf.mono hs)

end

/-! ## Use with the invariant library -/

section Invariants
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B]
  {D : (r : I) → LookupU (Carrier B (Over LookupU RegF) r) → IProp I B (Over LookupU RegF)}
  [lookupBlock.IsFixedPoint D] {S E : NSet (IName I)} {N N₀ N₁ : Name → Prop} {r : I}
  {P R : IProp I B (Over LookupU RegF)}

/-- The accessor through a chain of two lookups: `(r, i₁)` is registered with the lookup of
`(r, i₀)`, which is registered with the native label of `P`. Opening the lookup invariant of
`(r, i₁)` yields `P`, and closing it takes `P`. -/
theorem invU_lookup₂_acc [HasRank P r] {i₀ i₁ : Name} (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    Registry.tag (r, i₀) ⟨r, .inl (repr r P)⟩ ∗ Registry.tag (r, i₁) ⟨r, .inr (.lookup i₀)⟩ ∗
      invU N r (.lookup i₁) ⊢
      fupd S (dec D) E (NSet.diff E (nspace r N))
        iprop(P ∗ (P -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) := by
  iintro ⟨#Ht₀, #Ht₁, #Hinv⟩
  imod invU_acc (D := D) (.lookup i₁) hS hE $$ Hinv with ⟨HD, Hclose⟩
  -- the first link: `(r, i₁)` is registered with the lookup of `(r, i₀)`
  icases (lookup_eq (D := D) r i₁).1 $$ HD with ⟨%c₁, #Ht₁', Hc₁⟩
  ihave %e₁ := tag_agree $$ []
  · isplitl []
    · iexact Ht₁
    · iexact Ht₁'
  subst e₁
  rw [dec_inr]
  -- the second link: `(r, i₀)` is registered with the native label of `P`
  icases (lookup_eq (D := D) r i₀).1 $$ Hc₁ with ⟨%c₀, #Ht₀', Hc₀⟩
  ihave %e₀ := tag_agree $$ []
  · isplitl []
    · iexact Ht₀
    · iexact Ht₀'
  subst e₀
  rw [dec_invP_label]
  imodintro
  isplitl [Hc₀]
  · iexact Hc₀
  · iintro HP
    iapply Hclose
    iapply lookup_step (D := D) (.lookup i₀)
    isplitl []
    · iexact Ht₁
    · iapply lookup_base (D := D) (HasRank.fits (P := P))
      isplitl []
      · iexact Ht₀
      · iexact HP

/-- Store `P` under a fresh name `(r, i₀)` of `N₀` (the native label of an invariant), allocate
the lookup invariant of `(r, i₀)` from a second copy of `P`, open it, use `P`, close it. -/
example [HasRank P r] (hN₀ : NSet.Infinite N₀)
    (hN : NSet.Infinite N) (hS₀ : NSet.Subset (nspace r N₀) S)
    (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    P ∗ P ∗ (P -∗ P ∗ R) ⊢ fupd S (dec D) E E R := by
  iintro ⟨HP₀, HP, Huse⟩
  imod invP_alloc (D := D) (E := E) hN₀ hS₀ $$ HP₀ with #H₀
  icases invP_nspace.1 $$ H₀ with ⟨%i₀, %_, #Ht₀⟩
  ihave HD := lookup_base (D := D) (i := i₀) (HasRank.fits (P := P)) $$ [HP]
  · isplitl []
    · iexact Ht₀
    · iexact HP
  imod invU_alloc (D := D) (E := E) (.lookup i₀) hN hS $$ HD with #Hinv
  imod invU_lookup_acc (D := D) (P := P) hS hE $$ [] with ⟨HP, Hclose⟩
  · isplitl []
    · iexact Ht₀
    · iexact Hinv
  icases Huse $$ HP with ⟨HP, HR⟩
  imod Hclose $$ HP
  imodintro
  iexact HR

/-- The same through a chain of two lookups: `(r, i₀)` stores `P`, `(r, i₁)` is the lookup of
`(r, i₀)` (allocated from a second copy of `P`), and the lookup invariant of `(r, i₁)` is
allocated from a third copy. -/
example [HasRank P r] (hN₀ : NSet.Infinite N₀)
    (hN₁ : NSet.Infinite N₁) (hN : NSet.Infinite N)
    (hS₀ : NSet.Subset (nspace r N₀) S) (hS₁ : NSet.Subset (nspace r N₁) S)
    (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    P ∗ P ∗ P ∗ (P -∗ P ∗ R) ⊢ fupd S (dec D) E E R := by
  iintro ⟨HP₀, HP₁, HP, Huse⟩
  imod invP_alloc (D := D) (E := E) hN₀ hS₀ $$ HP₀ with #H₀
  icases invP_nspace.1 $$ H₀ with ⟨%i₀, %_, #Ht₀⟩
  ihave HD₀ := lookup_base (D := D) (i := i₀) (HasRank.fits (P := P)) $$ [HP₁]
  · isplitl []
    · iexact Ht₀
    · iexact HP₁
  imod invU_alloc (D := D) (E := E) (.lookup i₀) hN₁ hS₁ $$ HD₀ with #H₁
  icases (invU_nspace _).1 $$ H₁ with ⟨%i₁, %_, #Ht₁⟩
  ihave HD₁ := lookup_step (D := D) (i := i₁) (.lookup i₀) $$ [HP]
  · isplitl []
    · iexact Ht₁
    · iapply lookup_base (D := D) (HasRank.fits (P := P))
      isplitl []
      · iexact Ht₀
      · iexact HP
  imod invU_alloc (D := D) (E := E) (.lookup i₁) hN hS $$ HD₁ with #Hinv
  imod invU_lookup₂_acc (D := D) (P := P) hS hE $$ [] with ⟨HP, Hclose⟩
  · isplitl []
    · iexact Ht₀
    isplitl []
    · iexact Ht₁
    · iexact Hinv
  icases Huse $$ HP with ⟨HP, HR⟩
  imod Hclose $$ HP
  imodintro
  iexact HR

end Invariants

/-! ## Allocation and cycles -/

section Allocation
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {S E : NSet (IName I)} {N : Name → Prop}
  {r : I}

/-- At the greatest interpretation a self-referential name is allocated from nothing: a fresh name
`(r, i)` of `N` registered with the lookup of `(r, i)` itself. The name-dependent allocation
establishes the body `lookupGfp r (lookup i)` after the tag is known, from the tag alone
(`lookupGfp_self_cycle`). -/
theorem selfLookup_alloc_gfp (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) :
    ⊢ fupd S (dec (lookupGfp (B := B))) E E
      iprop(∃ i, ⌜N i⌝ ∗ Registry.tag (r, i) ⟨r, .inr (.lookup i)⟩) := by
  refine Entails.trans ?_ (invU_alloc_dep (D := lookupGfp) LookupU.lookup hN hS)
  iintro _ %i %_ #Ht
  iapply lookupGfp_self_cycle
  iexact Ht

/-- So at the least interpretation the premise of the self-referential allocation is derivable
from no valid ghost state: allocating with it, then opening the new name, gives a masked update to
`False`, which is refuted by adequacy (`fupd_soundness`). -/
theorem not_selfLookup_alloc_lfp {b : B} (hb : ✓ b) (hN : NSet.Infinite N) :
    ¬((ownBase b : IProp I B (Over LookupU RegF)) ⊢
      ∀ i, ⌜N i⌝ -∗ Registry.tag (r, i) ⟨r, .inr (.lookup i)⟩ -∗
        lookupLfp r (.lookup i)) := by
  intro h
  refine fupd_soundness (S := nspace r N) (d := dec lookupLfp) hb (φ := False) ?_
  refine h.trans ((invU_alloc_dep (D := lookupLfp) (S := nspace r N) (E := nspace r N)
    LookupU.lookup hN (NSet.Subset.refl _)).trans (fupd_elim ?_))
  iintro ⟨%i, %hi, #Ht⟩
  imod inv_acc_raw (S := nspace r N) (d := dec lookupLfp) (E := nspace r N) (k := (r, i))
    ⟨rfl, hi⟩ ⟨rfl, hi⟩ $$ Ht with ⟨HD, -⟩
  rw [dec_inr]
  iexfalso
  iapply lookupLfp_self_cycle
  isplitl []
  · iexact Ht
  · iexact HD

end Allocation

end LookupExamples
end NoStepIndex

end

end

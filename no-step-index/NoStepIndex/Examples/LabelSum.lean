import NoStepIndex.Tower.Saved
import NoStepIndex.Examples.Lookup

/-! # Two libraries at one decoder

Label signatures compose by sums (`NoStepIndex/Tower/Signature.lean`). This file uses two
libraries, each stated once against any ambient signature `U` and interpretation `D` that contain
its labels and solve its open block, at one decoder:

* **Saved propositions** (`NoStepIndex/Tower/Saved.lean`): the signature `SavedPropU` with its
  trivial open block `savedPropBlock`; from `[LabelIn SavedPropU U]` and
  `[savedPropBlock.Solves D]` instance search derives `SavedLabel U` and `SavedDec D`, so
  `savedProp_alloc` and `savedProp_agree` apply.
* **Lookups** (`NoStepIndex/Examples/Lookup.lean`), restated as an open block: the signature
  `LookupU` with the operator
  `lookup i ↦ ∃ x : LabelAt B U r, tag (r, i) ⟨r, x⟩ ∗ decAt r X x` (and `both p i` the parameter
  `p` next to it), which ranges over *all* the labels of rank `r` of the ambient signature, those
  of the other libraries included: a genuinely recursive open block (`lookupBlock`). Its laws
  (`lookup_eq`, `lookup_intro`, `lookup_elim`, `lookup_base`, `lookup_step`, `invU_lookup_acc`) are
  proved once for any `[LabelIn LookupU U] [lookupBlock.Solves D]`. At the ambient signature
  `LookupU` alone, its block is the lookup block of `NoStepIndex/Examples/Lookup.lean`
  (`lookupBlock_toBlock`, by `rfl`).

The program's ambient signature is the sum `SavedLookupU = LabelSum SavedPropU LookupU`, its
ambient block the sum `savedLookupBlock = savedPropBlock.sum lookupBlock`, and its decoder the
least or greatest solution (`savedLookupLfp`, `savedLookupGfp`), both stratified. Instance search
finds both libraries' hypotheses at either, and at any solution `D` with
`[savedLookupBlock.Ambient D]`. The two libraries meet in one statement:

* `savedProp_lookup`: the lookup of the name of a saved proposition holds, for free (the lookup
  library unfolds through the tag of the saved proposition, whose label the saved library decodes
  to `emp`);
* `savedProp_lookup_alloc`: one update allocates a saved proposition for `P` at a fresh name
  `(r, i)` and the lookup invariant of `(r, i)`, an invariant of the other library whose label
  names the first;
* `savedProp_lookup_acc`: opening that lookup invariant, the tag it finds is the tag of the saved
  proposition (agreement of tags), whose label the saved library decodes; closing it again uses
  `savedProp_lookup`;
* `savedProp_lookup_gfp`: at the greatest decoder, the meaning of a lookup label (which reads the
  tags of its rank, so fits at no rank `≤ r`) is itself saved, at rank `Rank.succ r`.

A sum of three signatures (`SavedPropU`, `SavedPredU A`, `LookupU`) checks instance search for all
three libraries at once. -/

noncomputable section

namespace NoStepIndex
namespace LabelSumExamples
open Iris Iris.BI Iris.ProofMode ORA Registry
open LookupExamples (LookupU)

universe u

/-! ## The lookup block, open in the ambient signature -/

section Lookup
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

/-- The lookup of the name `(r, i)` relative to a candidate interpretation `X` of the ambient
labels of rank `r`: the name is registered with some label `x` of rank `r`, and `x` holds,
decoded with `X`. The existential ranges over all the labels of rank `r` of the ambient
signature, those of the other libraries included. -/
def lookupBody (r : I) (X : U (Carrier B U r) → IProp I B U) (i : Name) : IProp I B U :=
  iprop(∃ x : LabelAt B U r, Registry.tag (r, i) ⟨r, x⟩ ∗ decAt r X x)

/-- The operator of the open lookup block at rank `r`. -/
def lookupOp (r : I) (X : U (Carrier B U r) → IProp I B U) :
    LookupU (Carrier B U r) → IProp I B U
  | .lookup i => lookupBody r X i
  | .both p i => iprop(lift r p ∗ lookupBody r X i)

variable {r : I}

/-- The lookup is monotone in the candidate: the tag does not depend on it. -/
theorem lookupBody_mono {X Y : U (Carrier B U r) → IProp I B U} (h : ∀ u, X u ⊢ Y u)
    (i : Name) : lookupBody r X i ⊢ lookupBody r Y i :=
  exists_mono fun x => sep_mono_right (decAt_mono h x)

/-- The monotonicity certificate of the open lookup block. -/
theorem lookupOp_mono (r : I) ⦃X Y : U (Carrier B U r) → IProp I B U⦄ (h : ∀ u, X u ⊢ Y u)
    (v : LookupU (Carrier B U r)) : lookupOp r X v ⊢ lookupOp r Y v := by
  cases v with
  | lookup i => exact lookupBody_mono h i
  | both p i => exact sep_mono_right (lookupBody_mono h i)

/-- The lookup fits at `Rank.succ r` if the candidate does. -/
theorem fits_lookupBody {X : U (Carrier B U r) → IProp I B U}
    (h : ∀ u, Fits (Rank.succ r) (X u)) (i : Name) : Fits (Rank.succ r) (lookupBody r X i) :=
  Fits.exists fun x => (fits_tag (Rank.lt_succ r)).sep (fits_decAt h x)

/-- The level certificate of the open lookup block. -/
theorem fits_lookupOp (r : I) (X : U (Carrier B U r) → IProp I B U)
    (h : ∀ u, Fits (Rank.succ r) (X u)) (v : LookupU (Carrier B U r)) :
    Fits (Rank.succ r) (lookupOp r X v) := by
  cases v with
  | lookup i => exact fits_lookupBody h i
  | both p i => exact ((fits_lift r p).mono (Rank.le_succ r)).sep (fits_lookupBody h i)

/-- The lookup block, open in the ambient signature `U`. -/
def lookupBlock : SubBlock I B U LookupU := ⟨lookupOp, lookupOp_mono, fits_lookupOp⟩

/-- At the ambient signature `LookupU` alone, the block of the open lookup block is the lookup
block of `NoStepIndex/Examples/Lookup.lean`. -/
theorem lookupBlock_toBlock :
    (lookupBlock (I := I) (B := B) (U := LookupU)).toBlock = LookupExamples.lookupBlock := by
  unfold SubBlock.toBlock lookupBlock LookupExamples.lookupBlock
  congr 1
  funext r X v
  cases v <;> rfl

/-! ### The laws of any solution -/

section Solution

variable [LabelIn LookupU U] {D : (r : I) → U (Carrier B U r) → IProp I B U}
  [(lookupBlock (I := I) (B := B) (U := U)).Solves D] {i : Name}

/-- A lookup label unfolds to the lookup. -/
theorem unfold_lookup (r : I) (i : Name) :
    D r (LabelIn.inj (LookupU.lookup i)) ⊣⊢ lookupBody r (D r) i :=
  SubBlock.Solves.unfold (F := lookupBlock) r (.lookup i)

/-- A label `both p i` is the parameter next to the lookup. -/
theorem unfold_both (r : I) (p : Carrier B U r) (i : Name) :
    D r (LabelIn.inj (LookupU.both p i)) ⊣⊢
      iprop(lift r p ∗ D r (LabelIn.inj (LookupU.lookup i))) :=
  (SubBlock.Solves.unfold (F := lookupBlock) r (.both p i)).trans
    (sep_congr_right (unfold_lookup r i).symm)

/-- The equation of the lookup in terms of the decoder: the lookup of `(r, i)` is "some label
`c` is registered at `(r, i)`, and `c` holds", for every label of the ambient signature. -/
theorem lookup_eq (r : I) (i : Name) :
    D r (LabelIn.inj (LookupU.lookup i)) ⊣⊢
      iprop(∃ c : Label I B U, Registry.tag (r, i) c ∗ dec D c) := by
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
`(r, i)` gives the decoding of `x`. -/
theorem lookup_elim (x : LabelAt B U r) :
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
theorem lookup_intro (x : LabelAt B U r) :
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
theorem lookup_base {P : IProp I B U} (hP : Fits r P) :
    Registry.tag (r, i) ⟨r, .inl (repr r P)⟩ ∗ P ⊢ D r (LabelIn.inj (LookupU.lookup i)) := by
  have h := lookup_intro (D := D) (i := i) (.inl (repr r P))
  rwa [dec_native hP] at h

/-- A step of a lookup: `(r, i)` registered with an application label `u` of rank `r` (of any
library of the ambient signature), and the interpretation of `u`. -/
theorem lookup_step (u : U (Carrier B U r)) :
    Registry.tag (r, i) ⟨r, .inr u⟩ ∗ D r u ⊢ D r (LabelIn.inj (LookupU.lookup i)) :=
  lookup_intro (.inr u)

/-- The converse of the base: through the native tag of `P`, the lookup gives back `P`. -/
theorem lookup_open_native {P : IProp I B U} (hP : Fits r P) :
    Registry.tag (r, i) ⟨r, .inl (repr r P)⟩ ∗ D r (LabelIn.inj (LookupU.lookup i)) ⊢ P := by
  have h := lookup_elim (D := D) (i := i) (.inl (repr r P))
  rwa [dec_native hP] at h

/-- The converse of a step: through a tag with an application label `u`, the lookup gives back
the interpretation of `u`. -/
theorem lookup_open_step (u : U (Carrier B U r)) :
    Registry.tag (r, i) ⟨r, .inr u⟩ ∗ D r (LabelIn.inj (LookupU.lookup i)) ⊢ D r u :=
  lookup_elim (.inr u)

variable {S E : NSet (IName I)} {N : Name → Prop} {P : IProp I B U}

/-- The accessor of the lookup invariant of a name `(r, i₀)` registered with the native label of
`P`: opening it yields `P`, and closing it takes `P`. -/
theorem invU_lookup_acc [HasRank P r] {i₀ : Name} (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    Registry.tag (r, i₀) ⟨r, .inl (repr r P)⟩ ∗ invU N r (LabelIn.inj (LookupU.lookup i₀)) ⊢
      fupd S (dec D) E (NSet.diff E (nspace r N))
        iprop(P ∗ (P -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) := by
  iintro ⟨#Ht, #Hinv⟩
  imod invU_acc (D := D) (LabelIn.inj (LookupU.lookup i₀)) hS hE $$ Hinv with ⟨HD, Hclose⟩
  icases (lookup_eq r i₀).1 $$ HD with ⟨%c, #Ht', Hc⟩
  ihave %e := tag_agree $$ []
  · isplitl []
    · iexact Ht
    · iexact Ht'
  subst e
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

end Lookup

/-! ## Saved propositions and lookups at one decoder -/

section Combined
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B]

/-- The ambient signature of a program that uses saved propositions and lookups. -/
abbrev SavedLookupU : Type u → Type u := LabelSum SavedPropU LookupU

/-- The ambient open block: the sum of the open blocks of the two libraries. -/
abbrev savedLookupBlock : SubBlock I B SavedLookupU SavedLookupU :=
  savedPropBlock.sum lookupBlock

/-- The least decoder of the program. -/
abbrev savedLookupLfp : (r : I) → SavedLookupU (Carrier B SavedLookupU r) →
    IProp I B SavedLookupU :=
  blockLfp savedLookupBlock.toBlock

/-- The greatest decoder of the program. -/
abbrev savedLookupGfp : (r : I) → SavedLookupU (Carrier B SavedLookupU r) →
    IProp I B SavedLookupU :=
  blockGfp savedLookupBlock.toBlock

/-- Both decoders are stratified, and at both instance search finds the hypotheses of both
libraries: the saved labels decode trivially, and the lookup block is solved. -/
example : (Stratified (savedLookupLfp (I := I) (B := B)) ∧ SavedDec (savedLookupLfp (I := I)
      (B := B)) ∧ (lookupBlock (I := I) (B := B)).Solves savedLookupLfp) ∧
    (Stratified (savedLookupGfp (I := I) (B := B)) ∧ SavedDec (savedLookupGfp (I := I)
      (B := B)) ∧ (lookupBlock (I := I) (B := B)).Solves savedLookupGfp) :=
  ⟨⟨inferInstance, inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance, inferInstance⟩⟩

variable {D : (r : I) → SavedLookupU (Carrier B SavedLookupU r) → IProp I B SavedLookupU}
  [savedLookupBlock.Ambient D] {S E : NSet (IName I)} {N N₀ : Name → Prop} {r : I}
  {P Q : IProp I B SavedLookupU}

/-- Saved propositions agree at the program's labels. -/
example (k : IName I) [HasRank P r] [HasRank Q r] :
    savedProp k P ∗ savedProp k Q ⊢ ⌜P = Q⌝ :=
  savedProp_agree

/-- The lookup of the name of a saved proposition holds, for free: the lookup unfolds through the
tag of the saved proposition (the lookup library), whose label decodes to a proposition that
holds trivially (the saved library). -/
theorem savedProp_lookup [HasRank P r] {i : Name} :
    savedProp (r, i) P ⊢ D r (LabelIn.inj (LookupU.lookup i)) :=
  sep_emp.2.trans <| (sep_mono_right (SavedDec.dec_saved (D := D) r (repr r P))).trans <|
    lookup_step (D := D) _

/-- One update allocates a saved proposition for `P` at a fresh name `(r, i)` of `N₀`, and the
lookup invariant of `(r, i)` in `N`: the label of the second library names the first, in one
world. -/
theorem savedProp_lookup_alloc [HasRank P r] (hN₀ : ∀ l : List Name, ∃ i, i ∉ l ∧ N₀ i)
    (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hS₀ : NSet.Subset (nspace r N₀) S)
    (hS : NSet.Subset (nspace r N) S) :
    ⊢ fupd S (dec D) E E
      iprop(∃ i, savedProp (r, i) P ∗ invU N r (LabelIn.inj (LookupU.lookup i))) := by
  imod savedProp_alloc (D := D) (E := E) (P := P) hN₀ hS₀ with ⟨%k, %hk, #Hs⟩
  obtain ⟨s, i⟩ := k
  obtain ⟨hs, -⟩ := hk
  change s = r at hs
  subst s
  ihave HD := savedProp_lookup (D := D) (P := P) (i := i) $$ Hs
  imod invU_alloc (D := D) (E := E) (LabelIn.inj (LookupU.lookup i)) hN hS $$ HD with #Hinv
  imodintro
  iexists i
  isplitl []
  · iexact Hs
  · iexact Hinv

/-- The lookup invariant of the name of a saved proposition opens to the decoding of the saved
label, whatever was saved: opening it, agreeing with the saved proposition on the tag, and closing
it again. -/
theorem savedProp_lookup_acc [HasRank P r] {i : Name} (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    savedProp (r, i) P ∗ invU N r (LabelIn.inj (LookupU.lookup i)) ⊢
      fupd S (dec D) E E iprop(D r (SavedLabel.saved (repr r P))) := by
  iintro ⟨#Hs, #Hinv⟩
  imod invU_acc (D := D) (LabelIn.inj (LookupU.lookup i)) hS hE $$ Hinv with ⟨HD, Hclose⟩
  icases (lookup_eq (D := D) r i).1 $$ HD with ⟨%c, #Ht, Hc⟩
  ihave %e := tag_agree $$ []
  · isplitl []
    · unfold savedProp
      iexact Hs
    · iexact Ht
  subst e
  rw [dec_inr]
  ihave HD' := savedProp_lookup (D := D) (P := P) (i := i) $$ Hs
  imod Hclose $$ HD'
  imodintro
  iexact Hc

/-- At the greatest decoder, the meaning of a lookup label of rank `r` has rank `Rank.succ r`
(computed through `RankEq`): the decoder is stratified. -/
instance hasRank_savedLookupGfp_lookup {i : Name} {t : I} [e : RankEq (Rank.succ r) t] :
    HasRank (savedLookupGfp (B := B) r (LabelIn.inj (LookupU.lookup i))) t :=
  ⟨e.eq ▸ Stratified.fits r _⟩

/-- At the greatest decoder, the meaning of a lookup label is itself saved: it fits at
`Rank.succ r` (and at no rank `≤ r`, since it reads the tags of rank `r`), so a saved proposition
of rank `Rank.succ r` holds it. -/
theorem savedProp_lookup_gfp {i : Name}
    (hN₀ : ∀ l : List Name, ∃ i, i ∉ l ∧ N₀ i) (hS₀ : NSet.Subset (nspace (Rank.succ r) N₀) S) :
    ⊢ fupd S (dec (savedLookupGfp (B := B))) E E
      iprop(∃ k, ⌜nspace (Rank.succ r) N₀ k⌝ ∗
        savedProp k (savedLookupGfp (B := B) r (LabelIn.inj (LookupU.lookup i)))) :=
  savedProp_alloc hN₀ hS₀

end Combined

/-! ## Three libraries -/

section Three
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {A : Type u}

/-- The ambient signature of a program that uses saved propositions, saved predicates over `A`
and lookups. -/
abbrev ThreeU (A : Type u) : Type u → Type u :=
  LabelSum SavedPropU (LabelSum (SavedPredU A) LookupU)

/-- The ambient open block of the three libraries. -/
abbrev threeBlock (A : Type u) : SubBlock I B (ThreeU A) (ThreeU A) :=
  savedPropBlock.sum ((savedPredBlock A).sum lookupBlock)

/-- Instance search finds the hypotheses of all three libraries, at the least and at the greatest
decoder, and at any solution of the ambient block. -/
example (D : (r : I) → ThreeU A (Carrier B (ThreeU A) r) → IProp I B (ThreeU A))
    [(threeBlock A).Ambient D] :
    (SavedDec (blockGfp (threeBlock (I := I) (B := B) A).toBlock) ∧
      SavedPredDec A (blockGfp (threeBlock (I := I) (B := B) A).toBlock) ∧
      (lookupBlock (I := I) (B := B)).Solves (blockGfp (threeBlock A).toBlock) ∧
      Stratified (blockGfp (threeBlock (I := I) (B := B) A).toBlock)) ∧
    (SavedDec (blockLfp (threeBlock (I := I) (B := B) A).toBlock) ∧
      SavedPredDec A (blockLfp (threeBlock (I := I) (B := B) A).toBlock) ∧
      (lookupBlock (I := I) (B := B)).Solves (blockLfp (threeBlock A).toBlock) ∧
      Stratified (blockLfp (threeBlock (I := I) (B := B) A).toBlock)) ∧
    (SavedDec D ∧ SavedPredDec A D ∧ (lookupBlock (I := I) (B := B)).Solves D) :=
  ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance⟩⟩

/-- In the sum of three, the libraries' laws apply at one decoder: allocate a saved predicate
and a saved proposition, and close a lookup through the tag of the saved predicate. -/
example (D : (r : I) → ThreeU A (Carrier B (ThreeU A) r) → IProp I B (ThreeU A))
    [(threeBlock A).Ambient D] {S E : NSet (IName I)} {N : Name → Prop} {r : I}
    (Φ : A → IProp I B (ThreeU A)) [∀ a, HasRank (Φ a) r] (P : IProp I B (ThreeU A))
    [HasRank P r] (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hS : NSet.Subset (nspace r N) S) :
    ⊢ fupd S (dec D) E E iprop(∃ k k', savedPred k Φ ∗ savedProp k' P ∗
      ∃ i, ⌜k = (r, i)⌝ ∗ D r (LabelIn.inj (LookupU.lookup i))) := by
  imod savedPred_alloc (D := D) (E := E) (Φ := Φ) hN hS with ⟨%k, %hk, #HΦ⟩
  imod savedProp_alloc (D := D) (E := E) (P := P) hN hS with ⟨%k', %_, #HP⟩
  obtain ⟨s, i⟩ := k
  obtain ⟨hs, -⟩ := hk
  change s = r at hs
  subst s
  ihave HD := lookup_step (D := D) (i := i) (SavedPredLabel.savedPred fun a => repr r (Φ a))
    $$ [HΦ]
  · isplitl []
    · unfold savedPred
      iexact HΦ
    · iapply SavedPredDec.dec_savedPred (D := D) (A := A)
  imodintro
  iexists (r, i), k'
  isplitl []
  · iexact HΦ
  isplitl []
  · iexact HP
  iexists i
  isplitl []
  · ipureintro; rfl
  · iexact HD

end Three

end LabelSumExamples
end NoStepIndex

end

import NoStepIndex.Model.Saved.Saved
import NoStepIndex.Examples.Model.Labels.Lookup

/-! # Two libraries at one decoder

Label signatures compose by sums (`NoStepIndex/Model/Labels/Signature.lean`). This file uses two
libraries, each stated once against any ambient signature `U` and interpretation `D` that contain
its labels and solve its open block, at one decoder:

* **Saved propositions** (`NoStepIndex/Model/Labels/Saved.lean`): the signature `SavedPropU` with its
  trivial open block `savedPropBlock`; from `[LabelIn SavedPropU U]` and
  `[savedPropBlock.Solves D]` instance search derives `SavedDec D`, so
  `savedProp_alloc` and `savedProp_agree` apply.
* **Lookups** (`NoStepIndex/Examples/Model/Labels/Lookup.lean`), an open block: the signature `LookupU`
  with the operator `lookup i ↦ ∃ x : LabelAt B GF U r, tag (r, i) ⟨r, x⟩ ∗ decAt r X x` (and `both p
  i` the parameter `p` next to it), which ranges over *all* the labels of rank `r` of the ambient
  signature, those of the other libraries included: a genuinely recursive open block
  (`LookupExamples.lookupBlock`). Its laws (`lookup_eq`, `lookup_intro`, `lookup_elim`,
  `lookup_base`, `lookup_step`, `invU_lookup_acc`) are proved once for any
  `[LabelIn LookupU U] [lookupBlock.Solves D]`.

The program's ambient signature is the sum `SavedLookupU = LabelSum SavedPropU LookupU`, its
ambient block the sum `savedLookupBlock = savedPropBlock.sum lookupBlock`, and its decoder the
least or greatest solution (`savedLookupLfp`, `savedLookupGfp`), both stratified. Instance search
finds both libraries' hypotheses at either, and at any solution `D` with
`[savedLookupBlock.IsFixedPoint D]`. The two libraries meet in one statement:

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
open LookupExamples

universe u

/-! ## Saved propositions and lookups at one decoder -/

section Combined
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B]

/-- The ambient signature of a program that uses saved propositions and lookups. -/
abbrev SavedLookupU : Type u → Type u := LabelSum SavedPropU LookupU

/-- The ambient open block: the sum of the open blocks of the two libraries. -/
abbrev savedLookupBlock : SubBlock I B (Over SavedLookupU RegF) SavedLookupU SavedLookupU :=
  savedPropBlock.sum lookupBlock

/-- The least decoder of the program. -/
abbrev savedLookupLfp : (r : I) → SavedLookupU (Carrier B (Over SavedLookupU RegF) r) →
    IProp I B (Over SavedLookupU RegF) :=
  blockLfp savedLookupBlock

/-- The greatest decoder of the program. -/
abbrev savedLookupGfp : (r : I) → SavedLookupU (Carrier B (Over SavedLookupU RegF) r) →
    IProp I B (Over SavedLookupU RegF) :=
  blockGfp savedLookupBlock

/-- Both decoders are stratified, and at both instance search finds the hypotheses of both
libraries: the saved labels decode trivially, and the lookup block is solved. -/
example : (Stratified (savedLookupLfp (I := I) (B := B)) ∧ SavedDec (savedLookupLfp (I := I)
      (B := B)) ∧ (lookupBlock (I := I) (B := B)).Solves savedLookupLfp) ∧
    (Stratified (savedLookupGfp (I := I) (B := B)) ∧ SavedDec (savedLookupGfp (I := I)
      (B := B)) ∧ (lookupBlock (I := I) (B := B)).Solves savedLookupGfp) :=
  ⟨⟨inferInstance, inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance, inferInstance⟩⟩

variable {D : (r : I) → SavedLookupU (Carrier B (Over SavedLookupU RegF) r) → IProp I B (Over SavedLookupU RegF)}
  [savedLookupBlock.IsFixedPoint D] {S E : NSet (IName I)} {N N₀ : Name → Prop} {r : I}
  {P Q : IProp I B (Over SavedLookupU RegF)}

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
theorem savedProp_lookup_alloc [HasRank P r] (hN₀ : NSet.Infinite N₀)
    (hN : NSet.Infinite N) (hS₀ : NSet.Subset (nspace r N₀) S)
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
      fupd S (dec D) E E iprop(D r (LabelIn.inj (SavedPropU.saved (repr r P)))) := by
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
    (hN₀ : NSet.Infinite N₀) (hS₀ : NSet.Subset (nspace (Rank.succ r) N₀) S) :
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
abbrev threeBlock (A : Type u) : SubBlock I B (Over (ThreeU A) RegF) (ThreeU A) (ThreeU A) :=
  savedPropBlock.sum ((savedPredBlock A).sum lookupBlock)

/-- Instance search finds the hypotheses of all three libraries, at the least and at the greatest
decoder, and at any solution of the ambient block. -/
example (D : (r : I) → ThreeU A (Carrier B (Over (ThreeU A) RegF) r) → IProp I B (Over (ThreeU A) RegF))
    [(threeBlock A).IsFixedPoint D] :
    (SavedDec (blockGfp (threeBlock (I := I) (B := B) A)) ∧
      SavedPredDec A (blockGfp (threeBlock (I := I) (B := B) A)) ∧
      (lookupBlock (I := I) (B := B)).Solves (blockGfp (threeBlock A)) ∧
      Stratified (blockGfp (threeBlock (I := I) (B := B) A))) ∧
    (SavedDec (blockLfp (threeBlock (I := I) (B := B) A)) ∧
      SavedPredDec A (blockLfp (threeBlock (I := I) (B := B) A)) ∧
      (lookupBlock (I := I) (B := B)).Solves (blockLfp (threeBlock A)) ∧
      Stratified (blockLfp (threeBlock (I := I) (B := B) A))) ∧
    (SavedDec D ∧ SavedPredDec A D ∧ (lookupBlock (I := I) (B := B)).Solves D) :=
  ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance⟩⟩

/-- In the sum of three, the libraries' laws apply at one decoder: allocate a saved predicate
and a saved proposition, and close a lookup through the tag of the saved predicate. -/
example (D : (r : I) → ThreeU A (Carrier B (Over (ThreeU A) RegF) r) → IProp I B (Over (ThreeU A) RegF))
    [(threeBlock A).IsFixedPoint D] {S E : NSet (IName I)} {N : Name → Prop} {r : I}
    (Φ : A → IProp I B (Over (ThreeU A) RegF)) [∀ a, HasRank (Φ a) r] (P : IProp I B (Over (ThreeU A) RegF))
    [HasRank P r] (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) :
    ⊢ fupd S (dec D) E E iprop(∃ k k', savedPred k Φ ∗ savedProp k' P ∗
      ∃ i, ⌜k = (r, i)⌝ ∗ D r (LabelIn.inj (LookupU.lookup i))) := by
  imod savedPred_alloc (D := D) (E := E) (Φ := Φ) hN hS with ⟨%k, %hk, #HΦ⟩
  imod savedProp_alloc (D := D) (E := E) (P := P) hN hS with ⟨%k', %_, #HP⟩
  obtain ⟨s, i⟩ := k
  obtain ⟨hs, -⟩ := hk
  change s = r at hs
  subst s
  ihave HD := lookup_step (D := D) (i := i)
    (LabelIn.inj (SavedPredU.savedPred fun a => repr r (Φ a))) $$ [HΦ]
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

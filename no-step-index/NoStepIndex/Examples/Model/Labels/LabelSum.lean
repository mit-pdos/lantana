module

public import NoStepIndex.Model.Saved.Saved
public import NoStepIndex.Examples.Model.Labels.Lookup

/-! # Two libraries at one decoder

Signatures of names compose by sums (`NoStepIndex/Model/Labels/Signature.lean`). This file uses
two libraries of names, each stated once against any ambient signature `U` and interpretation `D`
that contain its names and solve its open block, at one decoder:

* **References to saved propositions**, a small open block defined here: the signature
  `SavedRefU`, whose name `ref γ` of rank `r` says that the ghost name `γ` of rank `r` saves a
  label (`∃ c, saved r γ c`, `NoStepIndex/Model/Saved/Saved.lean`). Its open block
  `savedRefBlock` does not read the candidate. Its laws (`unfold_ref`, `ref_of_savedProp`,
  `savedRef_alloc`) are proved once for any `[LabelIn SavedRefU U] [savedRefBlock.Solves D]`.
* **Lookups** (`NoStepIndex/Examples/Model/Labels/Lookup.lean`), an open block: the signature
  `LookupU` with the operator

      lookup i ↦ ∃ x : LabelAt B GF U r, tag (r, i) ⟨r, x⟩ ∗ decAt r X x

  (and `both p i` the parameter `p` next to it), which ranges over *all* the labels of rank `r` of
  the ambient signature, those of the other libraries included: a genuinely recursive open block
  (`LookupExamples.lookupBlock`). Its laws (`lookup_eq`, `lookup_intro`, `lookup_elim`,
  `lookup_base`, `lookup_step`, `invU_lookup_acc`) are proved once for any
  `[LabelIn LookupU U] [lookupBlock.Solves D]`.

The program's ambient signature is the sum `SavedLookupU = LabelSum SavedRefU LookupU`, its
ambient block the sum `savedLookupBlock = savedRefBlock.sum lookupBlock`, and its decoder the
least or greatest solution (`savedLookupLfp`, `savedLookupGfp`), both stratified. The world is any
`GF` that has invariants and saved propositions over `SavedLookupU` (`[InvIn GF SavedLookupU]`,
`[GhostIn (GNamed (Over SavedLookupU SavedF)) GF]`), for instance their product `SavedLookupGF`.
Instance search finds both libraries' hypotheses at either decoder, and at any solution `D` with
`[savedLookupBlock.IsFixedPoint D]`.

Saved propositions are ghost state of their own, not a library of names: `savedProp D r γ P` is
named by a rank `r` and a ghost name `γ`, has no signature and no invariant name, and reads the
decoder `D` of the program. The libraries meet in one statement:

* `savedProp_lookup`: the lookup of an invariant name `(r, i)` registered with the reference
  `ref γ` holds, for free, next to a saved proposition at `γ` (the lookup library unfolds through
  the tag, the reference library reads the saved proposition);
* `savedProp_lookup_alloc`: one update allocates a saved proposition for `P` at a fresh ghost name
  `γ`, an invariant name `(r, i)` registered with `ref γ`, and the lookup invariant of `(r, i)`,
  an invariant of the second library whose label names the first;
* `savedProp_lookup_acc`: opening that lookup invariant, the tag it finds is the tag of the
  reference (agreement of tags), which the reference library decodes; closing it again uses
  `savedProp_lookup`;
* `savedProp_lookup_name`: a saved proposition of rank `r` holds the meaning of the lookup name
  `lookup i` of rank `r`, at any decoder (`storable_name`). At a solution of the lookup block that
  meaning reads the tags of rank `r` and fits at no rank `≤ r` (`LookupExamples.lookup_strict_gain`,
  for the lookups alone), so it is stored by its name, not natively;
* `savedProp_lookup_gfp`: at the greatest decoder, the meaning of a lookup name of rank `r` has
  rank `Rank.succ r` (`hasRank_savedLookupGfp_lookup`), so it is also saved natively, at rank
  `Rank.succ r`.

A sum of three signatures (`SavedRefU`, `SavedPredRefU A`, `LookupU`) checks instance search for
all three libraries at once, in a world that has saved predicates as well. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace LabelSumExamples
open Iris Iris.BI Iris.ProofMode ORA Registry
open LookupExamples

universe u

/-! ## References to saved propositions and saved predicates -/

/-- The names of references to saved propositions: `ref γ` of rank `r` says that the ghost name
`γ` of rank `r` saves a label. -/
inductive SavedRefU (X : Type u) : Type u where
  /-- The ghost name `γ` of the rank of the name saves a label. -/
  | ref (γ : GName)

/-- The names of references to saved predicates over `A`: `refPred γ` of rank `r` says that the
ghost name `γ` of rank `r` saves a family of labels indexed by `A`. -/
inductive SavedPredRefU (A : Type u) (X : Type u) : Type u where
  /-- The ghost name `γ` of the rank of the name saves a family of labels. -/
  | refPred (γ : GName)

section Refs
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {GF : Type u → Type u}
  [∀ X, UCMRA (GF X)] {U : Type u → Type u}

section SavedRef
variable [GhostIn (GNamed (Over U SavedF)) GF]

/-- The operator of the references at rank `r`, open in the ambient signature `U`. It does not
read the candidate. -/
def savedRefOp (r : I) (_X : U (Carrier B GF r) → IProp I B GF) :
    SavedRefU (Carrier B GF r) → IProp I B GF
  | .ref γ => iprop(∃ c : LabelAt B GF U r, saved r γ c)

/-- The open block of the references: a saved label of rank `r` fits at `Rank.succ r`. -/
def savedRefBlock : SubBlock I B GF U SavedRefU where
  op := savedRefOp
  mono _ _ _ _ v := by cases v; exact .rfl
  fits r _ _ v := by
    cases v with
    | ref γ => exact Fits.exists fun c => fits_saved (Rank.lt_succ r) γ c

variable [LabelIn SavedRefU U] {D : (r : I) → U (Carrier B GF r) → IProp I B GF}
  [(savedRefBlock (I := I) (B := B) (GF := GF) (U := U)).Solves D]

/-- A reference unfolds to a saved label at its ghost name. -/
theorem unfold_ref (r : I) (γ : GName) :
    D r (LabelIn.inj (SavedRefU.ref γ)) ⊣⊢ iprop(∃ c : LabelAt B GF U r, saved r γ c) :=
  SubBlock.Solves.unfold (F := savedRefBlock) r (.ref γ)

/-- A saved proposition at `γ`, read by any decoder, gives the reference to `γ`. -/
theorem ref_of_savedProp {D' : (r : I) → U (Carrier B GF r) → IProp I B GF} {r : I} {γ : GName}
    {P : IProp I B GF} : savedProp D' r γ P ⊢ D r (LabelIn.inj (SavedRefU.ref γ)) := by
  unfold savedProp
  exact (exists_mono fun _ => and_elim_r).trans (unfold_ref r γ).2

/-- A reference holds after an update: allocate a saved label at a fresh ghost name. -/
theorem savedRef_alloc (r : I) : ⊢ |==> ∃ γ, D r (LabelIn.inj (SavedRefU.ref γ)) := by
  refine (saved_alloc (U := U) (r := r) (.inl (repr r iprop(True)))).trans (BIUpdate.mono ?_)
  exact exists_mono fun γ => (exists_intro_trans _ .rfl).trans (unfold_ref r γ).2

end SavedRef

section SavedPredRef
variable (A : Type u) [GhostIn (GNamed (Over U (SavedPredF A))) GF]

/-- The operator of the references to saved predicates at rank `r`. It does not read the
candidate. -/
def savedPredRefOp (r : I) (_X : U (Carrier B GF r) → IProp I B GF) :
    SavedPredRefU A (Carrier B GF r) → IProp I B GF
  | .refPred γ => iprop(∃ c : A → LabelAt B GF U r, savedFam r γ c)

/-- The open block of the references to saved predicates. -/
def savedPredRefBlock : SubBlock I B GF U (SavedPredRefU A) where
  op := savedPredRefOp A
  mono _ _ _ _ v := by cases v; exact .rfl
  fits r _ _ v := by
    cases v with
    | refPred γ =>
      exact Fits.exists fun _ => fits_own (F := Over U (SavedPredF A)) (Rank.lt_succ r) γ _

variable {A} [LabelIn (SavedPredRefU A) U] {D : (r : I) → U (Carrier B GF r) → IProp I B GF}
  [(savedPredRefBlock (I := I) (B := B) (GF := GF) (U := U) A).Solves D]

/-- A saved predicate at `γ`, read by any decoder, gives the reference to `γ`. -/
theorem refPred_of_savedPred {D' : (r : I) → U (Carrier B GF r) → IProp I B GF} {r : I}
    {γ : GName} {Φ : A → IProp I B GF} :
    savedPred D' r γ Φ ⊢ D r (LabelIn.inj (SavedPredRefU.refPred (A := A) γ)) := by
  unfold savedPred
  exact (exists_mono fun _ => and_elim_r).trans
    (SubBlock.Solves.unfold (F := savedPredRefBlock A) r (.refPred γ)).2

end SavedPredRef

end Refs

/-! ## References and lookups at one decoder -/

/-- The ambient signature of a program that uses references to saved propositions and
lookups. -/
abbrev SavedLookupU : Type u → Type u := LabelSum SavedRefU LookupU

/-- A world of such a program: invariants and saved propositions over its names. -/
abbrev SavedLookupGF : Type u → Type u :=
  GProd (Over SavedLookupU RegF) (GNamed (Over SavedLookupU SavedF))

/-- Instance search finds both components of the world. -/
example : InvIn SavedLookupGF.{u} SavedLookupU := inferInstance

example : GhostIn (GNamed (Over SavedLookupU SavedF)) SavedLookupGF.{u} := inferInstance

section Combined
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {GF : Type u → Type u}
  [∀ X, UCMRA (GF X)] [InvIn GF SavedLookupU] [GhostIn (GNamed (Over SavedLookupU SavedF)) GF]

/-- The ambient open block: the sum of the open blocks of the two libraries. -/
abbrev savedLookupBlock : SubBlock I B GF SavedLookupU SavedLookupU :=
  savedRefBlock.sum lookupBlock

/-- The least decoder of the program. -/
abbrev savedLookupLfp : (r : I) → SavedLookupU (Carrier B GF r) → IProp I B GF :=
  blockLfp savedLookupBlock

/-- The greatest decoder of the program. -/
abbrev savedLookupGfp : (r : I) → SavedLookupU (Carrier B GF r) → IProp I B GF :=
  blockGfp savedLookupBlock

/-- Both decoders are stratified, and at both instance search finds the hypotheses of both
libraries: both open blocks are solved. -/
example : (Stratified (savedLookupLfp (I := I) (B := B) (GF := GF)) ∧
      (savedRefBlock (I := I) (B := B) (GF := GF) (U := SavedLookupU)).Solves savedLookupLfp ∧
      (lookupBlock (I := I) (B := B) (GF := GF)).Solves savedLookupLfp) ∧
    (Stratified (savedLookupGfp (I := I) (B := B) (GF := GF)) ∧
      (savedRefBlock (I := I) (B := B) (GF := GF) (U := SavedLookupU)).Solves savedLookupGfp ∧
      (lookupBlock (I := I) (B := B) (GF := GF)).Solves savedLookupGfp) :=
  ⟨⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance⟩⟩

omit [InvIn GF SavedLookupU] in
/-- A saved proposition of rank `r` holds the meaning of the lookup name `lookup i` of rank `r`,
at any decoder: the meaning of a name of rank `r` can be stored at `r` (`storable_name`). At a
solution of the lookup block that meaning reads the tags of rank `r`, so it is not stored natively
at `r`. -/
theorem savedProp_lookup_name (D : (r : I) → SavedLookupU (Carrier B GF r) → IProp I B GF)
    (r : I) (i : Name) :
    ⊢ |==> ∃ γ, savedProp D r γ (D r (LabelIn.inj (LookupU.lookup i))) :=
  savedProp_alloc (storable_name _)

variable {D : (r : I) → SavedLookupU (Carrier B GF r) → IProp I B GF}
  [savedLookupBlock.IsFixedPoint D] {S E : NSet (IName I)} {N N₀ : Name → Prop} {r : I}
  {γ : GName} {P Q : IProp I B GF}

omit [InvIn GF SavedLookupU] [savedLookupBlock.IsFixedPoint D] in
/-- Saved propositions agree at the program's decoder. -/
example : savedProp D r γ P ∗ savedProp D r γ Q ⊢ ⌜P = Q⌝ :=
  savedProp_agree

/-- The lookup of an invariant name registered with the reference to a saved proposition holds,
for free: the lookup unfolds through the tag (the lookup library) to the reference, which holds
by the saved proposition (the reference library). -/
theorem savedProp_lookup {i : Name} :
    savedProp D r γ P ∗ Registry.tag (r, i) ⟨r, .inr (LabelIn.inj (SavedRefU.ref γ))⟩ ⊢
      D r (LabelIn.inj (LookupU.lookup i)) :=
  sep_comm.1.trans ((sep_mono_right (ref_of_savedProp (D := D))).trans (lookup_step (D := D) _))

/-- One update allocates a saved proposition for `P` at a fresh ghost name `γ` of rank `r`, a
fresh invariant name `(r, i)` of `N₀` registered with the reference to `γ`, and the lookup
invariant of `(r, i)` in `N`: the label of the second library names the first, in one world. -/
theorem savedProp_lookup_alloc [HasRank P r] (hN₀ : NSet.Infinite N₀)
    (hN : NSet.Infinite N) (hS₀ : NSet.Subset (nspace r N₀) S)
    (hS : NSet.Subset (nspace r N) S) :
    ⊢ fupd S (dec D) E E
      iprop(∃ γ i, savedProp D r γ P ∗
        Registry.tag (r, i) ⟨r, .inr (LabelIn.inj (SavedRefU.ref γ))⟩ ∗
        invU N r (LabelIn.inj (LookupU.lookup i))) := by
  imod savedProp_alloc_native (D := D) (P := P) (r := r) with ⟨%γ', #Hs⟩
  ihave HR := ref_of_savedProp (D := D) $$ Hs
  imod invU_alloc (D := D) (E := E) (LabelIn.inj (SavedRefU.ref γ')) hN₀ hS₀ $$ HR with #H₀
  icases (invU_nspace _).1 $$ H₀ with ⟨%i, %_, #Ht⟩
  ihave HD := savedProp_lookup (D := D) (P := P) (i := i) $$ [Hs Ht]
  · isplitl []
    · iexact Hs
    · iexact Ht
  imod invU_alloc (D := D) (E := E) (LabelIn.inj (LookupU.lookup i)) hN hS $$ HD with #Hinv
  imodintro
  iexists γ', i
  isplitl []
  · iexact Hs
  isplitl []
  · iexact Ht
  · iexact Hinv

/-- The lookup invariant of an invariant name registered with the reference to a saved
proposition opens to the decoding of the reference: opening it, agreeing with the tag of the
reference, and closing it again. -/
theorem savedProp_lookup_acc {i : Name} (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    savedProp D r γ P ∗ Registry.tag (r, i) ⟨r, .inr (LabelIn.inj (SavedRefU.ref γ))⟩ ∗
      invU N r (LabelIn.inj (LookupU.lookup i)) ⊢
      fupd S (dec D) E E iprop(D r (LabelIn.inj (SavedRefU.ref γ))) := by
  iintro ⟨#Hs, #Ht, #Hinv⟩
  imod invU_acc (D := D) (LabelIn.inj (LookupU.lookup i)) hS hE $$ Hinv with ⟨HD, Hclose⟩
  icases (lookup_eq (D := D) r i).1 $$ HD with ⟨%c, #Ht', Hc⟩
  ihave %e := tag_agree $$ []
  · isplitl []
    · iexact Ht
    · iexact Ht'
  subst e
  rw [dec_inr]
  ihave HD' := savedProp_lookup (D := D) (P := P) (i := i) $$ [Hs Ht]
  · isplitl []
    · iexact Hs
    · iexact Ht
  imod Hclose $$ HD'
  imodintro
  iexact Hc

/-- At the greatest decoder, the meaning of a lookup name of rank `r` has rank `Rank.succ r`
(computed through `RankEq`): the decoder is stratified. -/
instance hasRank_savedLookupGfp_lookup {i : Name} {t : I} [e : RankEq (Rank.succ r) t] :
    HasRank (savedLookupGfp (B := B) (GF := GF) r (LabelIn.inj (LookupU.lookup i))) t :=
  ⟨e.eq ▸ Stratified.fits r _⟩

/-- At the greatest decoder, the meaning of a lookup name is also saved natively: it fits at
`Rank.succ r` (and at no rank `≤ r`, since it reads the tags of rank `r`), so a saved proposition
of rank `Rank.succ r` holds it as a proposition of lower rank. -/
theorem savedProp_lookup_gfp {i : Name} :
    ⊢ |==> ∃ γ, savedProp (savedLookupGfp (B := B) (GF := GF)) (Rank.succ r) γ
      (savedLookupGfp (B := B) (GF := GF) r (LabelIn.inj (LookupU.lookup i))) :=
  savedProp_alloc_native

end Combined

/-! ## Three libraries -/

section Three
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {GF : Type u → Type u}
  [∀ X, UCMRA (GF X)] {A : Type u}

/-- The ambient signature of a program that uses references to saved propositions, references
to saved predicates over `A`, and lookups. -/
abbrev ThreeU (A : Type u) : Type u → Type u :=
  LabelSum SavedRefU (LabelSum (SavedPredRefU A) LookupU)

/-- The ambient open block of the three libraries. -/
abbrev threeBlock (A : Type u) [InvIn GF (ThreeU A)] [GhostIn (GNamed (Over (ThreeU A) SavedF)) GF]
    [GhostIn (GNamed (Over (ThreeU A) (SavedPredF A))) GF] :
    SubBlock I B GF (ThreeU A) (ThreeU A) :=
  savedRefBlock.sum ((savedPredRefBlock A).sum lookupBlock)

/-- A world with the three components: invariants, saved propositions and saved predicates, all
over `ThreeU A`. Instance search finds each. -/
example : InvIn (GProd (Over (ThreeU A) RegF)
    (GProd (GNamed (Over (ThreeU A) SavedF)) (GNamed (Over (ThreeU A) (SavedPredF A)))))
    (ThreeU A) := inferInstance

example : GhostIn (GNamed (Over (ThreeU A) (SavedPredF A))) (GProd (Over (ThreeU A) RegF)
    (GProd (GNamed (Over (ThreeU A) SavedF)) (GNamed (Over (ThreeU A) (SavedPredF A))))) :=
  inferInstance

variable [InvIn GF (ThreeU A)] [GhostIn (GNamed (Over (ThreeU A) SavedF)) GF]
  [GhostIn (GNamed (Over (ThreeU A) (SavedPredF A))) GF]

/-- Instance search finds the hypotheses of all three libraries, at the least and at the greatest
decoder, and at any solution of the ambient block. -/
example (D : (r : I) → ThreeU A (Carrier B GF r) → IProp I B GF)
    [(threeBlock A).IsFixedPoint D] :
    ((savedRefBlock (I := I) (B := B) (GF := GF) (U := ThreeU A)).Solves
        (blockGfp (threeBlock A)) ∧
      (savedPredRefBlock (I := I) (B := B) (GF := GF) (U := ThreeU A) A).Solves
        (blockGfp (threeBlock A)) ∧
      (lookupBlock (I := I) (B := B) (GF := GF) (U := ThreeU A)).Solves
        (blockGfp (threeBlock A)) ∧
      Stratified (blockGfp (threeBlock (I := I) (B := B) (GF := GF) A))) ∧
    ((savedRefBlock (I := I) (B := B) (GF := GF) (U := ThreeU A)).Solves
        (blockLfp (threeBlock A)) ∧
      (savedPredRefBlock (I := I) (B := B) (GF := GF) (U := ThreeU A) A).Solves
        (blockLfp (threeBlock A)) ∧
      (lookupBlock (I := I) (B := B) (GF := GF) (U := ThreeU A)).Solves
        (blockLfp (threeBlock A)) ∧
      Stratified (blockLfp (threeBlock (I := I) (B := B) (GF := GF) A))) ∧
    ((savedRefBlock (I := I) (B := B) (GF := GF) (U := ThreeU A)).Solves D ∧
      (savedPredRefBlock (I := I) (B := B) (GF := GF) (U := ThreeU A) A).Solves D ∧
      (lookupBlock (I := I) (B := B) (GF := GF) (U := ThreeU A)).Solves D) :=
  ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance⟩⟩

/-- In the sum of three, the libraries' laws apply at one decoder: allocate a saved predicate
and a saved proposition, register the reference to the saved predicate at an invariant name, and
close a lookup through its tag. -/
example (D : (r : I) → ThreeU A (Carrier B GF r) → IProp I B GF)
    [(threeBlock A).IsFixedPoint D] {S E : NSet (IName I)} {N : Name → Prop} {r : I}
    (Φ : A → IProp I B GF) [∀ a, HasRank (Φ a) r] (P : IProp I B GF)
    [HasRank P r] (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) :
    ⊢ fupd S (dec D) E E iprop(∃ γ γ', savedPred D r γ Φ ∗ savedProp D r γ' P ∗
      ∃ i, Registry.tag (r, i) ⟨r, .inr (LabelIn.inj (SavedPredRefU.refPred (A := A) γ))⟩ ∗
        D r (LabelIn.inj (LookupU.lookup i))) := by
  imod savedPred_alloc (D := D) (r := r) (Φ := Φ)
    (fun a => storable_of_fits (HasRank.fits (P := Φ a))) with ⟨%γ, #HΦ⟩
  imod savedProp_alloc_native (D := D) (P := P) (r := r) with ⟨%γ', #HP⟩
  ihave HR := refPred_of_savedPred (D := D) $$ HΦ
  imod invU_alloc (D := D) (E := E) (LabelIn.inj (SavedPredRefU.refPred (A := A) γ)) hN hS
    $$ HR with #H
  icases (invU_nspace _).1 $$ H with ⟨%i, %_, #Ht⟩
  ihave HD := lookup_step (D := D) (i := i)
    (LabelIn.inj (SavedPredRefU.refPred (A := A) γ)) $$ [HΦ]
  · isplitl []
    · iexact Ht
    · iapply refPred_of_savedPred (D := D)
      iexact HΦ
  imodintro
  iexists γ, γ'
  isplitl []
  · iexact HΦ
  isplitl []
  · iexact HP
  iexists i
  isplitl []
  · iexact Ht
  · iexact HD

end Three

end LabelSumExamples
end NoStepIndex

end

end

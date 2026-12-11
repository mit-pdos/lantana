import NoStepIndex.Tower.Decoder
import NoStepIndex.Tower.FitsFix
import NoStepIndex.Fixpoint.BIKnowledge

/-! # A positive recursive block of application labels at one rank

`docs/positive-recursion-and-wp-inside-invariants.md` ("note 2"), §3: at each rank `r` the
application labels `U (Carrier B U r)` form a predeclared family of names that are interpreted
together. The world, the registry and its atoms were built before (note 2, §3, item 1: "neither
the carrier nor its validity test calls the decoder"). A module then supplies, for each rank
`r`, an operator on the candidate interpretations of the labels of rank `r`,

    F r : (U (Carrier B U r) → IProp I B U) → (U (Carrier B U r) → IProp I B U),

with two certificates, packaged as a `Block` (an open block `SubBlock I B U V`, which defines the
labels of a signature `V` from the labels of the ambient signature `U`, at `V := U`; open blocks
combine by sums, `NoStepIndex/Tower/Signature.lean`):

* `SubBlock.mono`: `F r` is monotone for pointwise entailment (note 2, §3, item 2). This is the
  *monotonicity lemma at the recursive module boundary* of note 2, §3, last paragraph;
* `SubBlock.fits`: `F r` preserves fitting at `Rank.succ r`, the *level certificate*: the operator
  may observe the registries of rank up to `r` (in particular the tags of rank `r`, whose labels
  are the labels being interpreted), but none above.

The operator may mention the atoms of the registry, the lifts of the raw predicates of rank `r`
(the lower-level semantic parameters carried by the labels), and the candidate itself,
positively, for instance under an existential over all the labels of rank `r`: same-level
impredicative quantification (`NoStepIndex/Examples/Blocks/Lookup.lean`).

The block has a least and a greatest interpretation (`blockLfp`, `blockGfp`; note 2, §1, `μF`
and `νF` on the complete lattice of families of propositions on the already built world). Both
are `Stratified`, by `fits_lfp` and `fits_gfp` (`NoStepIndex/Tower/FitsFix.lean`), so either is a
decoder for world satisfaction over a cut, used throughout allocation, opening and closing
(note 2, §3, item 3). Both unfold exactly (`blockLfp_unfold`, `blockGfp_unfold`). The least
admits induction (`blockLfp_ind`, `blockLfp_ind_strong`), the greatest coinduction
(`blockGfp_coind`, `blockGfp_coind_strong`), and the least is below the greatest
(`blockLfp_le_blockGfp`).

`F.IsFixedPoint D` (`SubBlock.IsFixedPoint`) says that the interpretation `D` unfolds by `F` at
every rank; the block is an output of instance search, read off `D`. Both solutions are
instances, so a client proves the laws of its labels once, for any solution; every solution lies
between the two (`blockLfp_le_of_isFixedPoint`, `le_blockGfp_of_isFixedPoint`). -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}

variable (I B U) in
/-- A block for the labels of the signature `V`, open in the ambient signature `U`: for each rank
`r`, an operator that defines the meaning of the labels of `V` of rank `r` from a candidate
interpretation of all the labels of `U` of rank `r`, monotone and preserving fitting at
`Rank.succ r`. (Open blocks of several libraries combine by a sum,
`NoStepIndex/Tower/Signature.lean`; a block is an open block for all the labels, `Block`.) -/
structure SubBlock (V : Type (max u v) → Type (max u v)) where
  /-- The operator of rank `r`. -/
  op : (r : I) → (U (Carrier B U r) → IProp I B U) → V (Carrier B U r) → IProp I B U
  /-- The monotonicity certificate: each operator is monotone in the candidate, pointwise. -/
  mono : ∀ r ⦃X Y : U (Carrier B U r) → IProp I B U⦄, (∀ u, X u ⊢ Y u) →
    ∀ v, op r X v ⊢ op r Y v
  /-- The level certificate: each operator preserves fitting at the successor of its rank. -/
  fits : ∀ r (X : U (Carrier B U r) → IProp I B U), (∀ u, Fits (Rank.succ r) (X u)) →
    ∀ v, Fits (Rank.succ r) (op r X v)

variable (I B U) in
/-- A positive recursive block of application labels: an open block for all the labels of the
ambient signature. For each rank `r`, its operator `op r` is an operator on the candidate
interpretations of the application labels of rank `r`, monotone (`Mono (op r)`, `mono`) and
preserving fitting at `Rank.succ r` (`fits`). -/
abbrev Block := SubBlock I B U U

/-- The least interpretation of a block: at each rank, the least fixed point of its operator. -/
def blockLfp (F : Block I B U) (r : I) (u : U (Carrier B U r)) : IProp I B U :=
  lfp (F.op r) u

/-- The greatest interpretation of a block: at each rank, the greatest fixed point of its
operator. -/
def blockGfp (F : Block I B U) (r : I) (u : U (Carrier B U r)) : IProp I B U :=
  gfp (F.op r) u

/-- The interpretation `D` solves the block `H`: at every rank it unfolds by the operator. The
block is an output of instance search, read off `D` (`blockLfp H`, `blockGfp H`, or a hypothesis
`[H.IsFixedPoint D]`): this is how the libraries of a sum of open blocks find their laws at `D`
(`SubBlock.Solves.of_isFixedPoint`, `NoStepIndex/Tower/Signature.lean`). -/
class SubBlock.IsFixedPoint (H : outParam (SubBlock I B U U))
    (D : (r : I) → U (Carrier B U r) → IProp I B U) : Prop where
  /-- The unfolding at a label. -/
  unfold : ∀ r u, D r u ⊣⊢ H.op r (D r) u

variable (F : Block I B U) {r : I}

/-! ## Stratification -/

/-- The least interpretation is stratified: the least fixed point of an operator that preserves
fitting at `Rank.succ r` fits at `Rank.succ r`. -/
instance stratified_blockLfp : Stratified (blockLfp F) :=
  ⟨fun r u => fits_lfp (F.mono r) (F.fits r) u⟩

/-- The greatest interpretation is stratified. -/
instance stratified_blockGfp : Stratified (blockGfp F) :=
  ⟨fun r u => fits_gfp (F.mono r) (F.fits r) u⟩

/-! ## Unfolding -/

/-- The least interpretation unfolds exactly. -/
theorem blockLfp_unfold (r : I) (u : U (Carrier B U r)) :
    blockLfp F r u ⊣⊢ F.op r (blockLfp F r) u :=
  lfp_unfold (F.mono r) u

/-- The greatest interpretation unfolds exactly. -/
theorem blockGfp_unfold (r : I) (u : U (Carrier B U r)) :
    blockGfp F r u ⊣⊢ F.op r (blockGfp F r) u :=
  gfp_unfold (F.mono r) u

/-- **A block is the positive case of consistent knowledge.** The greatest interpretation of a
block at a rank is what is known for the operator of that rank (`known`,
`NoStepIndex/Fixpoint/BIKnowledge.lean`): the operator is monotone, so the knowledge is exact
and unfolds (`blockGfp_unfold`). -/
theorem blockGfp_eq_known (r : I) : blockGfp F r = known (F.op r) :=
  (known_eq_gfp (F.mono r)).symm

/-- The least interpretation solves the block. -/
instance isFixedPoint_blockLfp : F.IsFixedPoint (blockLfp F) := ⟨blockLfp_unfold F⟩

/-- The greatest interpretation solves the block. -/
instance isFixedPoint_blockGfp : F.IsFixedPoint (blockGfp F) := ⟨blockGfp_unfold F⟩

/-- The decoder of a solution reads an application label by unfolding the operator. -/
theorem SubBlock.IsFixedPoint.dec_unfold {D : (r : I) → U (Carrier B U r) → IProp I B U}
    [F.IsFixedPoint D] (u : U (Carrier B U r)) :
    dec D ⟨r, .inr u⟩ ⊣⊢ F.op r (D r) u :=
  IsFixedPoint.unfold r u

/-! ## Induction and coinduction -/

/-- Induction: the least interpretation of rank `r` is below every pre-fixed point of the
operator of rank `r`. -/
theorem blockLfp_ind {X : U (Carrier B U r) → IProp I B U} (h : ∀ u, F.op r X u ⊢ X u)
    (u : U (Carrier B U r)) : blockLfp F r u ⊢ X u :=
  lfp_ind h u

/-- Strong induction: the induction hypothesis comes with the least interpretation itself. -/
theorem blockLfp_ind_strong {X : U (Carrier B U r) → IProp I B U}
    (h : ∀ u, F.op r (fun u => iprop(X u ∧ blockLfp F r u)) u ⊢ X u) (u : U (Carrier B U r)) :
    blockLfp F r u ⊢ X u :=
  lfp_ind_strong (F.mono r) h u

/-- Coinduction: every post-fixed point of the operator of rank `r` is below the greatest
interpretation of rank `r`. -/
theorem blockGfp_coind {X : U (Carrier B U r) → IProp I B U} (h : ∀ u, X u ⊢ F.op r X u)
    (u : U (Carrier B U r)) : X u ⊢ blockGfp F r u :=
  gfp_coind h u

/-- Strong coinduction: the candidate may fall back on the greatest interpretation itself. -/
theorem blockGfp_coind_strong {X : U (Carrier B U r) → IProp I B U}
    (h : ∀ u, X u ⊢ F.op r (fun u => iprop(X u ∨ blockGfp F r u)) u) (u : U (Carrier B U r)) :
    X u ⊢ blockGfp F r u :=
  gfp_coind_strong (F.mono r) h u

/-- The least interpretation is below the greatest. -/
theorem blockLfp_le_blockGfp (r : I) (u : U (Carrier B U r)) :
    blockLfp F r u ⊢ blockGfp F r u :=
  lfp_le_gfp (F.mono r) u

/-- Every solution is above the least interpretation. -/
theorem blockLfp_le_of_isFixedPoint {D : (r : I) → U (Carrier B U r) → IProp I B U}
    [F.IsFixedPoint D] (r : I) (u : U (Carrier B U r)) : blockLfp F r u ⊢ D r u :=
  blockLfp_ind F (fun u => (SubBlock.IsFixedPoint.unfold r u).2) u

/-- Every solution is below the greatest interpretation. -/
theorem le_blockGfp_of_isFixedPoint {D : (r : I) → U (Carrier B U r) → IProp I B U}
    [F.IsFixedPoint D] (r : I) (u : U (Carrier B U r)) : D r u ⊢ blockGfp F r u :=
  blockGfp_coind F (fun u => (SubBlock.IsFixedPoint.unfold r u).1) u

/-- The decoder of the least interpretation is below the decoder of the greatest one, label by
label; so is world satisfaction (`wsat_mono`). -/
theorem dec_blockLfp_le_blockGfp (c : Label I B U) : dec (blockLfp F) c ⊢ dec (blockGfp F) c := by
  obtain ⟨r, p | u⟩ := c
  · exact .rfl
  · exact blockLfp_le_blockGfp F r u

end

end NoStepIndex

end

import NoStepIndex.Model.Ghost.Labels
import NoStepIndex.Model.Tower.FitsFix
import NoStepIndex.Model.Knowledge.Tower
import NoStepIndex.Model.Regimes.BIMonotone

/-! # A positive recursive block of names at one rank

`docs/positive-recursion-and-wp-inside-invariants.md` ("note 2"), §3: at each rank `r` the
names `U (Carrier B GF r)` of the signature `U` form a predeclared family that is interpreted
together. The world and its ghost state, the registry of invariants and its atoms included, were
built before (note 2, §3, item 1: "neither the carrier nor its validity test calls the
decoder"). A module then supplies, for each rank `r`, an operator on the candidate
interpretations of the names of rank `r`,

    F r : (U (Carrier B GF r) → IProp I B GF) → (U (Carrier B GF r) → IProp I B GF),

with two certificates, packaged as a `Block` (an open block `SubBlock I B GF U V`, which defines
the names of a signature `V` from the names of the ambient signature `U`, at `V := U`; open
blocks combine by sums, `NoStepIndex/Model/Labels/Signature.lean`):

* `SubBlock.mono`: `F r` is monotone for pointwise entailment (note 2, §3, item 2). This is the
  *monotonicity lemma at the recursive module boundary* of note 2, §3, last paragraph;
* `SubBlock.fits`: `F r` preserves fitting at `Rank.succ r`, the *level certificate*: the operator
  may observe the ghost state of rank up to `r` (in particular the tags of rank `r`, whose labels
  may be the names being interpreted), but none above.

The operator may mention ghost state (the atoms of the registry, for instance), the lifts of the
raw predicates of rank `r` (the lower-level semantic parameters carried by the names), and the
candidate itself, positively, for instance under an existential over all the names of rank `r`:
same-level impredicative quantification (`NoStepIndex/Examples/Model/Labels/Lookup.lean`).

**The interpretation at a cut.** A block is interpreted at a cut, as knowledge is
(`docs/consistent-knowledge.md`, §1.4 and §2.4). A cut (`Block.Cut`) gives at every rank a
candidate interpretation that the operator maps into itself (`Block.Cut.closed`) and that fits
at the successor of the rank (`Block.Cut.fits`). The interpretation at the cut (`blockAt`) is,
at each rank, what is known for the operator in the world closed at the cut (`knownAt`,
`NoStepIndex/Model/Knowledge/BIKnowledge.lean`). Its laws are instances of knowledge at a cut and
of the monotone regime (`NoStepIndex/Model/Regimes/BIMonotone.lean`). It is `Stratified`, by
storage (`stratified_blockAt`, from `fits_knownAt`, `NoStepIndex/Model/Knowledge/Tower.lean`), so
it is a decoder for world satisfaction over a cut, used throughout allocation, opening and
closing (note 2, §3, item 3). It unfolds exactly, because the cut is closed (`blockAt_unfold`,
from `knownAt_unfold`), so it solves the block (`isFixedPoint_blockAt`). It is inside the cut,
and it is the greatest solution there (`blockAt_le`, `blockAt_coind`).

**The two extreme cuts.** The open world (`Block.Cut.top`) and the least closed cut, the least
fixed point of the operator (`Block.Cut.least`: closed by `lfp_fold`, fitting by `fits_lfp`),
give the greatest and the least interpretation (`blockGfp`, `blockLfp`; note 2, §1, `νF` and `μF`
on the complete lattice of families of propositions on the already built world). They are the
greatest and the least fixed point of the operator (`blockGfp_eq_gfp`, `blockLfp_eq_lfp`), and
the greatest is what is known for the operator (`blockGfp_eq_known`). Both are stratified and
unfold exactly (`blockLfp_unfold`, `blockGfp_unfold`). The least admits induction
(`blockLfp_ind`, `blockLfp_ind_strong`), the greatest coinduction (`blockGfp_coind`,
`blockGfp_coind_strong`); induction and strong coinduction come from the order base, through the
two equations. The least is below the greatest (`blockLfp_le_blockGfp`).

**What it costs.** `blockLfp` and `blockGfp` are defined as knowledge at a cut, so they no longer
unfold to `lfp` and `gfp` by definition: they unfold to a quantifier over the knowledges that the
operator generates in the closed world, and the definitions by `lfp` and `gfp` are the two
equations. A client uses the laws of this file and does not unfold the definitions. What is
gained is one proof of storage and one of unfolding for every closed cut that fits, and a third
kind of interpretation, `blockAt` at any such cut.

`F.IsFixedPoint D` (`SubBlock.IsFixedPoint`) says that the interpretation `D` unfolds by `F` at
every rank; the block is an output of instance search, read off `D`. Both solutions are
instances, so a client proves the laws of its names once, for any solution; every solution lies
between the two (`blockLfp_le_of_isFixedPoint`, `le_blockGfp_of_isFixedPoint`). -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)}

variable (I B GF U) in
/-- A block for the names of the signature `V`, open in the ambient signature `U`: for each rank
`r`, an operator that defines the meaning of the names of `V` of rank `r` from a candidate
interpretation of all the names of `U` of rank `r`, monotone and preserving fitting at
`Rank.succ r`. (Open blocks of several libraries combine by a sum,
`NoStepIndex/Model/Labels/Signature.lean`; a block is an open block for all the names, `Block`.) -/
structure SubBlock (V : Type (max u v) → Type (max u v)) where
  /-- The operator of rank `r`. -/
  op : (r : I) → (U (Carrier B GF r) → IProp I B GF) → V (Carrier B GF r) → IProp I B GF
  /-- The monotonicity certificate: each operator is monotone in the candidate, pointwise. -/
  mono : ∀ r ⦃X Y : U (Carrier B GF r) → IProp I B GF⦄, (∀ u, X u ⊢ Y u) →
    ∀ v, op r X v ⊢ op r Y v
  /-- The level certificate: each operator preserves fitting at the successor of its rank. -/
  fits : ∀ r (X : U (Carrier B GF r) → IProp I B GF), (∀ u, Fits (Rank.succ r) (X u)) →
    ∀ v, Fits (Rank.succ r) (op r X v)

variable (I B GF U) in
/-- A positive recursive block of names: an open block for all the names of the ambient
signature. For each rank `r`, its operator `op r` is an operator on the candidate
interpretations of the names of rank `r`, monotone (`Mono (op r)`, `mono`) and
preserving fitting at `Rank.succ r` (`fits`). -/
abbrev Block := SubBlock I B GF U U

/-- The interpretation `D` solves the block `H`: at every rank it unfolds by the operator. The
block is an output of instance search, read off `D` (`blockLfp H`, `blockGfp H`, or a hypothesis
`[H.IsFixedPoint D]`): this is how the libraries of a sum of open blocks find their laws at `D`
(`SubBlock.Solves.of_isFixedPoint`, `NoStepIndex/Model/Labels/Signature.lean`). -/
class SubBlock.IsFixedPoint (H : outParam (SubBlock I B GF U U))
    (D : (r : I) → U (Carrier B GF r) → IProp I B GF) : Prop where
  /-- The unfolding at a name. -/
  unfold : ∀ r u, D r u ⊣⊢ H.op r (D r) u

variable (F : Block I B GF U) {r : I}

/-! ## The interpretation at a cut -/

/-- A cut of a block: at every rank a candidate interpretation that the operator maps into
itself and that fits at the successor of the rank. -/
structure Block.Cut (F : Block I B GF U) where
  /-- The cut of rank `r`. -/
  cut : (r : I) → U (Carrier B GF r) → IProp I B GF
  /-- The cut is closed under the operator. -/
  closed : ∀ r u, F.op r (cut r) u ⊢ cut r u
  /-- The cut fits. -/
  fits : ∀ r u, Fits (Rank.succ r) (cut r u)

/-- The interpretation of a block at a cut: at each rank, what is known for the operator in
the world closed at the cut. -/
def blockAt (c : F.Cut) (r : I) (u : U (Carrier B GF r)) : IProp I B GF :=
  knownAt (c.cut r) (F.op r) u

/-- It is stratified, by the storage theorem of knowledge. -/
instance stratified_blockAt (c : F.Cut) : Stratified (blockAt F c) :=
  ⟨fun r u => fits_knownAt (c.fits r) (F.fits r) u⟩

/-- It unfolds exactly, because the cut is closed. -/
theorem blockAt_unfold (c : F.Cut) (r : I) (u : U (Carrier B GF r)) :
    blockAt F c r u ⊣⊢ F.op r (blockAt F c r) u :=
  knownAt_unfold (F.mono r) (c.closed r) u

/-- It solves the block. -/
instance isFixedPoint_blockAt (c : F.Cut) : F.IsFixedPoint (blockAt F c) :=
  ⟨blockAt_unfold F c⟩

/-- It is inside the cut. -/
theorem blockAt_le (c : F.Cut) (r : I) (u : U (Carrier B GF r)) : blockAt F c r u ⊢ c.cut r u :=
  knownAt_le u

/-- Coinduction below the cut: it is the greatest solution inside the cut. -/
theorem blockAt_coind (c : F.Cut) {X : U (Carrier B GF r) → IProp I B GF}
    (h : ∀ u, X u ⊢ F.op r X u) (hc : ∀ u, X u ⊢ c.cut r u) (u : U (Carrier B GF r)) :
    X u ⊢ blockAt F c r u :=
  knownAt_coind_mono (F.mono r) h hc u

/-! ## The two extreme cuts -/

/-- The open world. -/
def Block.Cut.top : F.Cut where
  cut _ := ⊤
  closed r u :=
    (Lattice.le_top _ : F.op r ⊤ ≤ (⊤ : U (Carrier B GF r) → IProp I B GF)) u
  fits _ := FitsAll.sInf (s := fun _ => False) fun _ h => h.elim

/-- The least closed cut, which is the least fixed point of the operator. -/
def Block.Cut.least : F.Cut where
  cut r := lfp (F.op r)
  closed r u := lfp_fold (F.mono r) u
  fits r u := fits_lfp (F.mono r) (F.fits r) u

/-- The least interpretation of a block: its interpretation at the least closed cut. -/
def blockLfp (F : Block I B GF U) (r : I) (u : U (Carrier B GF r)) : IProp I B GF :=
  blockAt F (Block.Cut.least F) r u

/-- The greatest interpretation of a block: its interpretation in the open world. -/
def blockGfp (F : Block I B GF U) (r : I) (u : U (Carrier B GF r)) : IProp I B GF :=
  blockAt F (Block.Cut.top F) r u

/-- The least interpretation is, at each rank, the least fixed point of the operator. -/
theorem blockLfp_eq_lfp (r : I) : blockLfp F r = lfp (F.op r) :=
  knownAt_lfp (F.mono r)

/-- The greatest interpretation is, at each rank, the greatest fixed point of the operator. -/
theorem blockGfp_eq_gfp (r : I) : blockGfp F r = gfp (F.op r) :=
  knownAt_top_eq_gfp (F.mono r)

/-- The greatest interpretation is, at each rank, what is known for the operator. -/
theorem blockGfp_eq_known (r : I) : blockGfp F r = known (F.op r) :=
  knownAt_top

/-! ## Stratification -/

/-- The least interpretation is stratified. -/
instance stratified_blockLfp : Stratified (blockLfp F) :=
  stratified_blockAt F (Block.Cut.least F)

/-- The greatest interpretation is stratified. -/
instance stratified_blockGfp : Stratified (blockGfp F) :=
  stratified_blockAt F (Block.Cut.top F)

/-! ## Unfolding -/

/-- The least interpretation unfolds exactly. -/
theorem blockLfp_unfold (r : I) (u : U (Carrier B GF r)) :
    blockLfp F r u ⊣⊢ F.op r (blockLfp F r) u :=
  blockAt_unfold F (Block.Cut.least F) r u

/-- The greatest interpretation unfolds exactly. -/
theorem blockGfp_unfold (r : I) (u : U (Carrier B GF r)) :
    blockGfp F r u ⊣⊢ F.op r (blockGfp F r) u :=
  blockAt_unfold F (Block.Cut.top F) r u

/-- The least interpretation solves the block. -/
instance isFixedPoint_blockLfp : F.IsFixedPoint (blockLfp F) := ⟨blockLfp_unfold F⟩

/-- The greatest interpretation solves the block. -/
instance isFixedPoint_blockGfp : F.IsFixedPoint (blockGfp F) := ⟨blockGfp_unfold F⟩

/-! ## Induction and coinduction -/

/-- Induction: the least interpretation of rank `r` is below every pre-fixed point of the
operator of rank `r`. -/
theorem blockLfp_ind {X : U (Carrier B GF r) → IProp I B GF} (h : ∀ u, F.op r X u ⊢ X u)
    (u : U (Carrier B GF r)) : blockLfp F r u ⊢ X u := by
  rw [blockLfp_eq_lfp]; exact lfp_ind h u

/-- Strong induction: the induction hypothesis comes with the least interpretation itself. -/
theorem blockLfp_ind_strong {X : U (Carrier B GF r) → IProp I B GF}
    (h : ∀ u, F.op r (fun u => iprop(X u ∧ blockLfp F r u)) u ⊢ X u) (u : U (Carrier B GF r)) :
    blockLfp F r u ⊢ X u := by
  rw [blockLfp_eq_lfp] at h ⊢; exact lfp_ind_strong (F.mono r) h u

/-- Coinduction: every post-fixed point of the operator of rank `r` is below the greatest
interpretation of rank `r`. It is coinduction below the cut of the open world. -/
theorem blockGfp_coind {X : U (Carrier B GF r) → IProp I B GF} (h : ∀ u, X u ⊢ F.op r X u)
    (u : U (Carrier B GF r)) : X u ⊢ blockGfp F r u :=
  blockAt_coind F (Block.Cut.top F) h (Lattice.le_top X) u

/-- Strong coinduction: the candidate may fall back on the greatest interpretation itself. -/
theorem blockGfp_coind_strong {X : U (Carrier B GF r) → IProp I B GF}
    (h : ∀ u, X u ⊢ F.op r (fun u => iprop(X u ∨ blockGfp F r u)) u) (u : U (Carrier B GF r)) :
    X u ⊢ blockGfp F r u := by
  rw [blockGfp_eq_gfp] at h ⊢; exact gfp_coind_strong (F.mono r) h u

/-- The least interpretation is below the greatest. -/
theorem blockLfp_le_blockGfp (r : I) (u : U (Carrier B GF r)) :
    blockLfp F r u ⊢ blockGfp F r u :=
  blockGfp_coind F (fun u => (blockLfp_unfold F r u).1) u

/-- The decoder of a solution reads a name by unfolding the operator. -/
theorem SubBlock.IsFixedPoint.dec_unfold {D : (r : I) → U (Carrier B GF r) → IProp I B GF}
    [F.IsFixedPoint D] (u : U (Carrier B GF r)) :
    dec D ⟨r, .inr u⟩ ⊣⊢ F.op r (D r) u :=
  IsFixedPoint.unfold r u

/-- Every solution is above the least interpretation. -/
theorem blockLfp_le_of_isFixedPoint {D : (r : I) → U (Carrier B GF r) → IProp I B GF}
    [F.IsFixedPoint D] (r : I) (u : U (Carrier B GF r)) : blockLfp F r u ⊢ D r u :=
  blockLfp_ind F (fun u => (SubBlock.IsFixedPoint.unfold r u).2) u

/-- Every solution is below the greatest interpretation. -/
theorem le_blockGfp_of_isFixedPoint {D : (r : I) → U (Carrier B GF r) → IProp I B GF}
    [F.IsFixedPoint D] (r : I) (u : U (Carrier B GF r)) : D r u ⊢ blockGfp F r u :=
  blockGfp_coind F (fun u => (SubBlock.IsFixedPoint.unfold r u).1) u

/-- The decoder of the least interpretation is below the decoder of the greatest one, label by
label; so is world satisfaction (`wsat_mono`). -/
theorem dec_blockLfp_le_blockGfp (c : Label I B GF U) : dec (blockLfp F) c ⊢ dec (blockGfp F) c := by
  obtain ⟨r, p | u⟩ := c
  · exact .rfl
  · exact blockLfp_le_blockGfp F r u

end

end NoStepIndex

end

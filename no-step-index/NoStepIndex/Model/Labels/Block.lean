module

public import NoStepIndex.Model.Ghost.Labels

/-! # A positive recursive block of names at one rank: its contract

`docs/positive-recursion-and-wp-inside-invariants.md` ("note 2"), §3: at each rank `r` the
names `U (Carrier B GF r)` of the signature `U` form a predeclared family that is interpreted
together. The world and its ghost state, the registry of invariants and its atoms included, were
built before (note 2, §3, item 1: "neither the carrier nor its validity test calls the
decoder"). A module then supplies, for each rank `r`, an operator on the candidate
interpretations of the names of rank `r`,

    F r : (U (Carrier B GF r) → IProp I B GF) → (U (Carrier B GF r) → IProp I B GF),

with two certificates, packaged as a `Block` (an open block `SubBlock I B GF U V`, which defines
the names of a signature `V` from the names of the ambient signature `U`, at `V := U`; open
blocks combine by sums, `NoStepIndex/Model/Labels/OpenBlock.lean`):

* `SubBlock.mono`: `F r` is monotone for pointwise entailment (note 2, §3, item 2). This is the
  *monotonicity lemma at the recursive module boundary* of note 2, §3, last paragraph;
* `SubBlock.fits`: `F r` preserves fitting at `Rank.succ r`, the *level certificate*: the operator
  may observe the ghost state of rank up to `r` (in particular the tags of rank `r`, whose labels
  may be the names being interpreted), but none above.

The operator may mention ghost state (the atoms of the registry, for instance), the lifts of the
raw predicates of rank `r` (the lower-level semantic parameters carried by the names), and the
candidate itself, positively, for instance under an existential over all the names of rank `r`:
same-level impredicative quantification (`NoStepIndex/Examples/Model/Labels/Lookup.lean`).

`F.IsFixedPoint D` (`SubBlock.IsFixedPoint`) says that the interpretation `D` unfolds by `F` at
every rank, so that its decoder reads a name by unfolding the operator
(`SubBlock.IsFixedPoint.dec_unfold`); the block is an output of instance search, read off `D`. A
client proves the laws of its names once, for any solution.

A cut of a block (`Block.Cut`) gives at every rank a candidate interpretation that the operator
maps into itself (`Block.Cut.closed`) and that fits at the successor of the rank
(`Block.Cut.fits`). The solutions of a block are its interpretations at the cuts, the least and
the greatest among them (`blockAt`, `blockLfp`, `blockGfp`): they are knowledge at a cut, stored
in the tower, and they are in `NoStepIndex/Model/Combined/Block.lean`. -/

@[expose] public noncomputable section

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
`NoStepIndex/Model/Labels/OpenBlock.lean`; a block is an open block for all the names, `Block`.) -/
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
(`SubBlock.Solves.of_isFixedPoint`, `NoStepIndex/Model/Labels/OpenBlock.lean`). -/
class SubBlock.IsFixedPoint (H : outParam (SubBlock I B GF U U))
    (D : (r : I) → U (Carrier B GF r) → IProp I B GF) : Prop where
  /-- The unfolding at a name. -/
  unfold : ∀ r u, D r u ⊣⊢ H.op r (D r) u

variable (F : Block I B GF U) {r : I}

/-- The decoder of a solution reads a name by unfolding the operator. -/
theorem SubBlock.IsFixedPoint.dec_unfold {D : (r : I) → U (Carrier B GF r) → IProp I B GF}
    [F.IsFixedPoint D] (u : U (Carrier B GF r)) :
    dec D ⟨r, .inr u⟩ ⊣⊢ F.op r (D r) u :=
  IsFixedPoint.unfold r u

/-! ## Cuts -/

/-- A cut of a block: at every rank a candidate interpretation that the operator maps into
itself and that fits at the successor of the rank. -/
structure Block.Cut (F : Block I B GF U) where
  /-- The cut of rank `r`. -/
  cut : (r : I) → U (Carrier B GF r) → IProp I B GF
  /-- The cut is closed under the operator. -/
  closed : ∀ r u, F.op r (cut r) u ⊢ cut r u
  /-- The cut fits. -/
  fits : ∀ r u, Fits (Rank.succ r) (cut r u)

end

end NoStepIndex

end

end

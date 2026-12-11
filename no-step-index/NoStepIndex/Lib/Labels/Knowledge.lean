import NoStepIndex.Lib.Knowledge.BIKnowledge
import NoStepIndex.Lib.Labels.Block

/-! # A block of labels is a consistent knowledge

A recursive block of labels (`NoStepIndex/Lib/Labels/Block.lean`) solves an equation of
self-reference exactly, in the monotone regime of consistent knowledge
(`NoStepIndex/Lib/Knowledge/Knowledge.lean`): the greatest interpretation of the block is what is
known for its operator (`blockGfp_eq_known`). The block is not built on the general
construction, which would add a quantifier over knowledges and give nothing: for a monotone
validity what is known is the greatest fixed point (`known_eq_gfp`), and the block has that
fixed point with its unfolding and its rank. This file is the statement that the two agree. -/

namespace NoStepIndex

open Iris Iris.BI

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}

variable (F : Block I B U)

/-- **A block is the positive case of consistent knowledge.** The greatest interpretation of a
block at a rank is what is known for the operator of that rank (`known`,
`NoStepIndex/Lib/Knowledge/BIKnowledge.lean`): the operator is monotone, so the knowledge is exact
and unfolds (`blockGfp_unfold`). -/
theorem blockGfp_eq_known (r : I) : blockGfp F r = known (F.op r) :=
  (known_eq_gfp (F.mono r)).symm

end NoStepIndex

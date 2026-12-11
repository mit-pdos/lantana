import NoStepIndex.Lib.Knowledge.BIKnowledge
import NoStepIndex.Lib.Contracts.Antitone
import NoStepIndex.Lib.Labels.Block

/-! # The other libraries as consistent knowledge

A library that solves an equation of self-reference exactly gives a consistent knowledge in the
sense of `NoStepIndex/Lib/Knowledge/Knowledge.lean`, in a regime where the general construction
is exact or of no use:

* a recursive block of labels (`NoStepIndex/Lib/Labels/Block.lean`) is the monotone regime: its
  greatest interpretation is what is known for its operator (`blockGfp_eq_known`);
* an anchored fixed point (`NoStepIndex/Lib/Contracts/Antitone.lean`) is the antitone regime: it
  is a consistent knowledge (`Lattice.Anchored.consistent`) that contains what is known
  (`Lattice.Anchored.known_le`), which in that regime is only what is valid at every knowledge.

Neither library is built on the other, and neither is built on this one: each depends on the
core alone. This file is the only place where they meet. (That consistency of a knowledge of
claims is an implementation of an interface, the bridge to linking, is
`Claims.Consistent.impl`, `NoStepIndex/Lib/Knowledge/Claims.lean`.) -/

namespace NoStepIndex

namespace Lattice

variable {L : Type _} [CompleteLattice L] {A : L → Prop} {V : L → L}

/-- **An anchored knowledge is consistent.** The internal compatibility of an anchored fixed
point (`NoStepIndex/Lib/Contracts/Antitone.lean`, note 3) is consistency: the exact solutions of an
antitone validity above a set of tests are consistent knowledges obtained without the robust
quantifier. -/
theorem Anchored.consistent {t d : L} (h : Anchored V t d) : Consistent V d := h.compatible

/-- **An anchored knowledge contains what is known.** For an antitone validity what is known
is below `V ⊤`, what is valid at every knowledge, and an anchored knowledge contains everything
that passes its tests. So the robust construction is of no use for negative self-reference,
and an anchored fixed point is not robust in general: it is consistent because it is exact. -/
theorem Anchored.known_le {t d : L} (hV : Antitone V) (hA : A ⊤) (h : Anchored V t d) :
    known A V ≤ d :=
  le_trans (robust_known ⊤ hA (le_top _)) (le_trans (hV (le_top t)) h.sufficient)

end Lattice

open Iris Iris.BI

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}

variable (F : Block I B U)

/-- **A block is the positive case of consistent knowledge.** The greatest interpretation of a
block at a rank is what is known for the operator of that rank (`known`,
`NoStepIndex/Lib/Knowledge/BIKnowledge.lean`): the operator is monotone, so the knowledge is exact
and unfolds (`blockGfp_unfold`). -/
theorem blockGfp_eq_known (r : I) : blockGfp F r = known (F.op r) :=
  (known_eq_gfp (F.mono r)).symm

end

end NoStepIndex

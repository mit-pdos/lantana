import NoStepIndex.Lib.Knowledge.Knowledge
import NoStepIndex.Lib.Contracts.Antitone

/-! # An anchored fixed point is a consistent knowledge

An anchored fixed point (`NoStepIndex/Lib/Contracts/Antitone.lean`) solves an equation of
self-reference exactly, in the antitone regime of consistent knowledge
(`NoStepIndex/Lib/Knowledge/Knowledge.lean`). It is a consistent knowledge
(`Lattice.Anchored.consistent`) that contains what is known (`Lattice.Anchored.known_le`). In
that regime what is known is only what is valid at every knowledge (`Lattice.known_of_antitone`),
so the general construction is of no use for negative self-reference, and the anchored fixed
point is not built on it: it is consistent because it is exact, not because it is robust. -/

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

end NoStepIndex

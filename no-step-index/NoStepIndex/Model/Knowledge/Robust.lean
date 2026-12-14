import NoStepIndex.Model.Knowledge.Knowledge

/-! # Why this knowledge: the characterization of what is known

What is known (`known`, `Model/Knowledge/Knowledge.lean`) is the greatest robust knowledge for
the generated class, and no other class of admissible knowledges knows more
(`docs/two-foundations.md` §3, "Why this knowledge and not another"; `docs/consistent-knowledge.md`,
§1.4).

* `Robust A V x`: `x ≤ V y` at every admissible `y` (`A y`) above `x`. The robust knowledges are
  the post-fixed points of the *robust form* `robust A V x = ⨅ {V y | A y, x ≤ y}`, which is
  monotone whatever `V` is (`robust_monotone`, `robust_iff`).
* What is known among `A`, `knownAmong A V`, is the greatest fixed point of the robust form: the
  greatest robust knowledge (`robust_knownAmong`, `Robust.le_knownAmong`).
* `known V` is robust among the generated knowledges (`robust_known`) and is what is known among
  them (`knownAmong_generated`); no class of admissible knowledges that is closed under `V` and
  under meets knows more (`knownAmong_le_known`). -/

namespace NoStepIndex
namespace Lattice

/-! ## Robust knowledge -/

section Robust
variable {L : Type _} [CompleteLattice L] {A : L → Prop} {V : L → L} {x y z : L}

/-- The knowledge `x` is *robust* for `V` among the admissible knowledges `A`: it is valid at
every admissible knowledge above it. -/
def Robust (A : L → Prop) (V : L → L) (x : L) : Prop := ∀ y, A y → x ≤ y → x ≤ V y

/-- The *robust form* of `V`: at `x`, the meet of the values of `V` at the admissible knowledges
above `x`. The knowledge `x` occurs only as a lower bound, so the robust form is monotone
whatever `V` is. -/
def robust (A : L → Prop) (V : L → L) (x : L) : L := sInf fun z => ∃ y, A y ∧ x ≤ y ∧ V y = z

theorem robust_le_apply (hy : A y) (h : x ≤ y) : robust A V x ≤ V y := sInf_le ⟨y, hy, h, rfl⟩

theorem le_robust (h : ∀ y, A y → x ≤ y → z ≤ V y) : z ≤ robust A V x :=
  le_sInf fun _ ⟨y, hy, hxy, e⟩ => e ▸ h y hy hxy

/-- The robust form is monotone, with no law of `V`. -/
theorem robust_monotone (A : L → Prop) (V : L → L) : Monotone (robust A V) :=
  fun _ _ h => le_robust fun _ hy hxy => robust_le_apply hy (le_trans h hxy)

/-- A knowledge is robust exactly when it is a post-fixed point of the robust form. -/
theorem robust_iff : Robust A V x ↔ x ≤ robust A V x :=
  ⟨fun h => le_robust h, fun h _ hy hxy => le_trans h (robust_le_apply hy hxy)⟩

/-! ## The greatest robust knowledge -/

/-- What is *known among* the admissible knowledges `A`: the greatest robust knowledge, the
greatest fixed point of the robust form. -/
def knownAmong (A : L → Prop) (V : L → L) : L := gfp (robust A V)

/-- What is known among `A` is a fixed point of the robust form. -/
theorem knownAmong_unfold : knownAmong A V = robust A V (knownAmong A V) :=
  gfp_unfold (robust_monotone A V)

/-- What is known among `A` is robust. -/
theorem robust_knownAmong : Robust A V (knownAmong A V) :=
  robust_iff.2 (le_of_eq knownAmong_unfold)

/-- Every robust knowledge is known among `A`. -/
theorem Robust.le_knownAmong (h : Robust A V x) : x ≤ knownAmong A V := gfp_coind (robust_iff.1 h)

/-! ## What is known is the greatest robust knowledge for the generated class -/

/-- What is known is robust among the generated knowledges. -/
theorem robust_known : Robust (Generated V) V (known V) := fun _ hy _ => hy.known_le_apply

/-- **No class knows more.** What is known among a class of admissible knowledges that is closed
under meets and under `V` is known: the class contains the generated knowledges, so what is
known among it is valid at each of them. -/
theorem knownAmong_le_known (hS : ∀ s : L → Prop, (∀ x, s x → A x) → A (sInf s))
    (hV : ∀ y, A y → A (V y)) : knownAmong A V ≤ known V :=
  known_coind fun y hy hxy => robust_knownAmong y (hy.mem hS hV) hxy

/-- **What is known is the greatest robust knowledge** for the generated class. -/
theorem knownAmong_generated : knownAmong (Generated V) V = known V :=
  le_antisymm (knownAmong_le_known (fun _ h => .sInf h) fun _ h => .apply h)
    robust_known.le_knownAmong

end Robust

end Lattice
end NoStepIndex

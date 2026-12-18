module

public import NoStepIndex.Model.Knowledge.Knowledge

/-! # Why this knowledge: the characterization of what is known

What is known is the greatest robust knowledge for the generated class, and no other class of
admissible knowledges knows more (`docs/consistent-knowledge.md` §1.4). `Robust A V x`: `x ≤ V y`
at every admissible `y` above `x`. The robust knowledges are the post-fixed points of the robust
form `robust A V`, which is monotone whatever `V` is, and `knownAmong A V` is its greatest fixed
point. With every knowledge admissible the robust form is the monotone envelope `env V`, whose
greatest fixed point need not be a fixed point of `V`. The file says why the definition of what is
known is this one (Theorem 3); of the core only knowledge along a well-founded order
(`Model/Knowledge/Strata.lean`) rests on it. -/

@[expose] public section

namespace NoStepIndex
namespace Lattice
open Std (le_refl le_trans le_antisymm le_of_eq)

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

theorem robust_monotone (A : L → Prop) (V : L → L) : Monotone (robust A V) :=
  fun _ _ h => le_robust fun _ hy hxy => robust_le_apply hy (le_trans h hxy)

theorem robust_iff : Robust A V x ↔ x ≤ robust A V x :=
  ⟨fun h => le_robust h, fun h _ hy hxy => le_trans h (robust_le_apply hy hxy)⟩

/-! ## The greatest robust knowledge -/

/-- What is *known among* the admissible knowledges `A`: the greatest robust knowledge, the
greatest fixed point of the robust form. -/
def knownAmong (A : L → Prop) (V : L → L) : L := gfp (robust A V)

theorem knownAmong_unfold : knownAmong A V = robust A V (knownAmong A V) :=
  gfp_unfold (robust_monotone A V)

theorem robust_knownAmong : Robust A V (knownAmong A V) :=
  robust_iff.2 (le_of_eq knownAmong_unfold)

theorem Robust.le_knownAmong (h : Robust A V x) : x ≤ knownAmong A V := gfp_coind (robust_iff.1 h)

theorem knownAmong_consistent (h : A (knownAmong A V)) : Consistent V (knownAmong A V) :=
  robust_knownAmong _ h (le_refl _)

theorem knownAmong_const (x : L) : knownAmong (fun _ => True) (fun _ => x) = x :=
  le_antisymm (le_trans (le_of_eq knownAmong_unfold) (robust_le_apply trivial (le_top _)))
    (Robust.le_knownAmong fun _ _ _ => le_refl x)

/-! ## What is known is the greatest robust knowledge for the generated class -/

theorem robust_known : Robust (Generated V) V (known V) := fun _ hy _ => hy.known_le_apply

/-- No class of admissible knowledges closed under meets and under `V` knows more than what is
known. -/
theorem knownAmong_le_known (hS : ∀ s : L → Prop, (∀ x, s x → A x) → A (sInf s))
    (hV : ∀ y, A y → A (V y)) : knownAmong A V ≤ known V :=
  known_coind fun y hy hxy => robust_knownAmong y (hy.mem hS hV) hxy

/-- What is known is the greatest robust knowledge for the generated class. -/
theorem knownAmong_generated : knownAmong (Generated V) V = known V :=
  le_antisymm (knownAmong_le_known (fun _ h => .sInf h) fun _ h => .apply h)
    robust_known.le_knownAmong

end Robust

/-! ## Every knowledge admissible: the monotone envelope

The envelope `env F x = ⋀_{y ≥ x} F y` is the greatest monotone operator below `F`
(`docs/consistent-knowledge.md` §1.4, "Necessity"). -/

section Envelope
variable {L L' : Type _} [CompleteLattice L] [CompleteLattice L']

/-- The monotone envelope of an arbitrary `F`: the meet of the `F y` for `y ≥ x`. -/
def env (F : L → L') (x : L) : L' := sInf fun z => ∃ y, x ≤ y ∧ F y = z

theorem env_le_apply (F : L → L') {x y : L} (h : x ≤ y) : env F x ≤ F y := sInf_le ⟨y, h, rfl⟩

theorem le_env {F : L → L'} {x : L} {z : L'} (h : ∀ y, x ≤ y → z ≤ F y) : z ≤ env F x :=
  le_sInf fun _ ⟨y, hy, he⟩ => he ▸ h y hy

theorem env_monotone (F : L → L') : Monotone (env F) :=
  fun _ _ hx => le_env fun _ hy => env_le_apply F (le_trans hx hy)

theorem env_le (F : L → L') (x : L) : env F x ≤ F x := env_le_apply F (le_refl x)

theorem le_env_of_monotone {F F' : L → L'} (hF' : Monotone F') (h : ∀ x, F' x ≤ F x) (x : L) :
    F' x ≤ env F x :=
  le_env fun y hy => le_trans (hF' hy) (h y)

theorem env_not : env Not = fun _ => False :=
  funext fun _ => le_antisymm (le_trans (env_le_apply Not (y := True) fun _ => trivial)
    fun h => h trivial) False.elim

theorem gfp_env_not : gfp (env Not) = False := by
  rw [env_not]; exact gfp_const False

/-- The greatest fixed point of the envelope need not be a fixed point: for Boolean negation it
is `False`, while `¬ False` is `True`. -/
theorem exists_gfp_env_ne : ∃ F : Prop → Prop, gfp (env F) ≠ F (gfp (env F)) :=
  ⟨Not, fun h => by rw [gfp_env_not] at h; exact h.mpr id⟩

end Envelope

end Lattice
end NoStepIndex

end

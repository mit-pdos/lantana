module

public import NoStepIndex.Model.Knowledge.Knowledge

/-! # Robust knowledge

The order-theoretic content of `docs/consistent-knowledge.md`, §1.4, over an arbitrary class of
admissible knowledges: a complete lattice `L` of knowledges, an operator `V : L → L` with no law,
and a set `A` of *admissible* knowledges. It characterizes what is known (`known`,
`NoStepIndex/Model/Knowledge/Knowledge.lean`) as the greatest robust knowledge for the generated
class.

* `Robust A V x`: `x ≤ V y` at every admissible `y` above `x`. Robust knowledges are closed
  under arbitrary joins with no law of `V` (`Robust.sSup`, `Robust.sup`: knowledges that are
  justified separately are justified together), so there is a greatest one, what is known among
  `A`, `knownAmong A V` (`robust_knownAmong`, `Robust.le_knownAmong`, `knownAmong_eq_sSup`). It
  is the greatest fixed point of the *robust form* `robust A V x = ⨅ {V y | A y, x ≤ y}`, which
  is monotone whatever `V` is (`robust_monotone`, `knownAmong_unfold`); with every knowledge
  admissible the robust form is the monotone envelope `env V` of
  `NoStepIndex/Model/Order/Lattice.lean` (`robust_true`).
* A *global knowledge* (`Global A V y`) is an admissible knowledge above `knownAmong A V`. What
  is known among `A` is what is valid at every global knowledge (`knownAmong_eq_sInf`):
  `knownAmong A V ≤ V y` for every global `y` (`Global.knownAmong_le_apply`), and
  `z ≤ knownAmong A V` when `z ≤ V y` for every global `y` (`le_knownAmong`); coinduction lets
  the candidate assume itself (`knownAmong_coind`). If `knownAmong A V` is admissible it is the
  least global knowledge (`Global.self`) and it is consistent (`knownAmong_consistent`). It is
  admissible when the admissible knowledges are closed under meets and `V` preserves them
  (`knownAmong_mem`). It is a fixed point of `V` as soon as `V` is monotone on the global
  knowledges (`knownAmong_eq_apply`); in general it is not (`exists_gfp_env_ne`). It grows when
  fewer knowledges are admissible and validity is weaker (`knownAmong_mono`).
* What is known is the greatest robust knowledge for the generated class: `known V` is robust
  among the generated knowledges (`robust_known`), it is what is known among them
  (`knownAmong_generated`), and each of them is global (`Generated.global`). No class of
  admissible knowledges that is closed under `V` and under meets knows more
  (`knownAmong_le_known`): nothing is gained from another choice of the class. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Lattice

/-! ## Robust knowledge -/

section Robust
variable {L : Type _} [CompleteLattice L] {A A' : L → Prop} {V V' : L → L} {x y z : L}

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

/-- With every knowledge admissible the robust form is the monotone envelope. -/
theorem robust_true (V : L → L) : robust (fun _ => True) V = env V :=
  funext fun _ => le_antisymm (le_env fun _ h => robust_le_apply trivial h)
    (le_robust fun _ _ h => env_le_apply V h)

/-- A robust knowledge that is admissible is consistent. -/
theorem Robust.consistent (h : Robust A V x) (hx : A x) : Consistent V x := h x hx (le_refl x)

/-- Modularity: a join of robust knowledges is robust, with no law of `V`. -/
theorem Robust.sSup {s : L → Prop} (h : ∀ x, s x → Robust A V x) : Robust A V (sSup s) :=
  fun y hy hsy => sSup_le fun x hx => h x hx y hy (le_trans (le_sSup hx) hsy)

/-- Modularity, for two knowledges. -/
theorem Robust.sup (hx : Robust A V x) (hz : Robust A V z) : Robust A V (x ⊔ z) :=
  fun y hy h => sup_le (hx y hy (le_trans le_sup_left h)) (hz y hy (le_trans le_sup_right h))

/-- The empty knowledge is robust. -/
theorem Robust.bot : Robust A V (⊥ : L) := fun _ _ _ => bot_le _

/-- Fewer admissible knowledges: more is robust. -/
theorem Robust.mono_adm (h : Robust A V x) (hA : ∀ y, A' y → A y) : Robust A' V x :=
  fun y hy hxy => h y (hA y hy) hxy

/-- A weaker validity: more is robust. -/
theorem Robust.mono_valid (h : Robust A V x) (hV : ∀ y, A y → V y ≤ V' y) : Robust A V' x :=
  fun y hy hxy => le_trans (h y hy hxy) (hV y hy)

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

/-- What is known among `A` is the join of the robust knowledges. -/
theorem knownAmong_eq_sSup : knownAmong A V = sSup (Robust A V) :=
  congrArg sSup (funext fun _ => propext robust_iff.symm)

/-- A *global knowledge*: an admissible knowledge above what is known among the admissible
knowledges. -/
structure Global (A : L → Prop) (V : L → L) (y : L) : Prop where
  /-- A global knowledge is admissible. -/
  adm : A y
  /-- A global knowledge contains what is known among the admissible knowledges. -/
  knownAmong_le : knownAmong A V ≤ y

/-- Elimination: what is known among `A` is valid at every global knowledge. -/
theorem Global.knownAmong_le_apply (h : Global A V y) : knownAmong A V ≤ V y :=
  robust_knownAmong y h.adm h.knownAmong_le

/-- Introduction: what is valid at every global knowledge is known among `A`. -/
theorem le_knownAmong (h : ∀ y, Global A V y → z ≤ V y) : z ≤ knownAmong A V :=
  le_trans (le_robust fun y hy hxy => h y ⟨hy, hxy⟩) (ge_of_eq knownAmong_unfold)

/-- Coinduction: a knowledge is known among `A` if it is valid at every global knowledge that
contains it. -/
theorem knownAmong_coind (h : ∀ y, Global A V y → x ≤ y → x ≤ V y) : x ≤ knownAmong A V :=
  gfp_coind_strong (robust_monotone A V) <| le_robust fun y hy hxy =>
    h y ⟨hy, le_trans le_sup_right hxy⟩ (le_trans le_sup_left hxy)

/-- What is known among `A` is what is valid at every global knowledge. -/
theorem knownAmong_eq_sInf : knownAmong A V = sInf fun z => ∃ y, Global A V y ∧ V y = z :=
  le_antisymm (le_sInf fun _ ⟨_, hy, e⟩ => e ▸ hy.knownAmong_le_apply)
    (le_knownAmong fun y hy => sInf_le ⟨y, hy, rfl⟩)

/-- If what is known among `A` is admissible, it is the least global knowledge. -/
theorem Global.self (h : A (knownAmong A V)) : Global A V (knownAmong A V) := ⟨h, le_refl _⟩

/-- If what is known among `A` is admissible, it is consistent. -/
theorem knownAmong_consistent (h : A (knownAmong A V)) : Consistent V (knownAmong A V) :=
  (Global.self h).knownAmong_le_apply

/-- The robust form has every property that is closed under meets and that `V` has at the
admissible knowledges. -/
theorem robust_mem {S : L → Prop} (hS : ∀ s : L → Prop, (∀ x, s x → S x) → S (sInf s))
    (hV : ∀ y, A y → S (V y)) (x : L) : S (robust A V x) :=
  hS _ fun _ ⟨y, hy, _, e⟩ => e ▸ hV y hy

/-- What is known among `A` has every property that is closed under meets and that `V` has at
the admissible knowledges. With `S := A`: if the admissible knowledges are closed under meets
and `V` preserves them, what is known among them is admissible. -/
theorem knownAmong_mem {S : L → Prop} (hS : ∀ s : L → Prop, (∀ x, s x → S x) → S (sInf s))
    (hV : ∀ y, A y → S (V y)) : S (knownAmong A V) := by
  rw [knownAmong_unfold]; exact robust_mem hS hV _

/-- What is known grows when fewer knowledges are admissible and validity is weaker. -/
theorem knownAmong_mono (hA : ∀ y, A' y → A y) (hV : ∀ y, A' y → V y ≤ V' y) :
    knownAmong A V ≤ knownAmong A' V' :=
  (robust_knownAmong.mono_adm hA).mono_valid hV |>.le_knownAmong

/-- What is known among `A` is a fixed point of `V` as soon as it is admissible and `V` is
monotone on the global knowledges. -/
theorem knownAmong_eq_apply (hA : A (knownAmong A V))
    (hV : ∀ y, Global A V y → V (knownAmong A V) ≤ V y) :
    knownAmong A V = V (knownAmong A V) :=
  le_antisymm (knownAmong_consistent hA) (le_knownAmong hV)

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

/-- Among the generated knowledges every one is global. -/
theorem Generated.global (h : Generated V y) : Global (Generated V) V y :=
  ⟨h, le_trans (le_of_eq knownAmong_generated) h.known_le⟩

end Robust

end Lattice
end NoStepIndex

end

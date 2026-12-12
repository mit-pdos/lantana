import NoStepIndex.Model.Order.Lattice

/-! # Consistent knowledge

The order-theoretic content of `docs/consistent-knowledge.md`, §1.1 to §1.3: how a specification
that refers to itself is given a meaning when the reference is not monotone. Nothing here
mentions a logic or a program, and nothing assumes a law of the validity. With knowledge at a
cut (`NoStepIndex/Model/Knowledge/Cut.lean`) it is the part of the core that is about
self-reference; what holds only for a monotone, an antitone, a stratified or a measured validity
is in the libraries of `NoStepIndex/Model/Regimes/`.

A complete lattice `L` of *knowledges*, an operator `V : L → L` with no law (`V y`: what is
*valid at* the knowledge `y`), and a set `A` of *admissible* knowledges.

* `Consistent V x`, `x ≤ V x`: everything in `x` is valid at `x`. Consistent knowledges have no
  join in general (`exists_consistent_no_upper_bound`), and `V` need not have a fixed point.
* `Robust A V x`: `x ≤ V y` at every admissible `y` above `x`. Robust knowledges are closed
  under arbitrary joins with no law of `V` (`Robust.sSup`, `Robust.sup`: knowledges that were
  justified separately are justified together), so there is a greatest one, `known A V`
  (`robust_known`, `Robust.le_known`, `known_eq_sSup`). It is the greatest fixed point of the
  *robust form* `robust A V x = ⨅ {V y | A y, x ≤ y}`, which is monotone whatever `V` is
  (`robust_monotone`); with every knowledge admissible the robust form is the monotone envelope
  `env V` of `NoStepIndex/Model/Order/Lattice.lean` (`robust_true`).
* A *global knowledge* (`Global A V y`) is an admissible knowledge above `known A V`. What is
  known is what is valid at every global knowledge (`known_eq_sInf`): `known A V ≤ V y` for
  every global `y` (`Global.known_le_apply`), and `z ≤ known A V` when `z ≤ V y` for every
  global `y` (`le_known`); coinduction lets the candidate assume itself (`known_coind`). If
  `known A V` is admissible it is the least global knowledge (`Global.self`) and it is
  consistent (`known_consistent`). It is admissible when the admissible knowledges are closed
  under meets and `V` preserves them (`known_mem`). It is a fixed point of `V` as soon as `V` is
  monotone on the global knowledges (`known_eq_apply`); in general it is not
  (`exists_gfp_env_ne`).
* The *generated* knowledges (`Generated V`), the least class that is closed under `V` and
  under meets, are the canonical class of admissible knowledges; `⊤` is one of them, the empty
  meet (`generated_top`). Among them every knowledge is global (`Generated.global`), and what is
  known is the least of them (`known_generated_eq_sInf`), so it is consistent with no hypothesis
  (`known_generated_consistent`). A generated knowledge has every property that `V` and meets
  preserve (`Generated.mem`), and among the classes that are closed under `V` and meets the
  generated one knows the most (`known_le_known_generated`). The logic uses this class and has
  no parameter for it (`NoStepIndex/Model/Knowledge/BIKnowledge.lean`).
* A proposition under a hypothesis of the meta-logic (`guard`), with which a measured validity
  is written (`NoStepIndex/Model/Regimes/Measure.lean`) and which fits where its proposition
  fits (`fits_guard`, `NoStepIndex/Model/Knowledge/Tower.lean`).

What is known here is knowledge in the open world: `knownAt ⊤ V` of
`NoStepIndex/Model/Knowledge/Cut.lean` (`knownAt_top`). The closing by a guard, which lets a proof
of a claim use the claims of its own knowledge after a step of a program, is not in the model; it
is in the core of the program logic (`Consistent.sound`,
`NoStepIndex/ProgramLogic/Coinduction/Closing.lean`). -/

namespace NoStepIndex
namespace Lattice

/-! ## Robust knowledge -/

section Robust
variable {L : Type _} [CompleteLattice L] {A A' : L → Prop} {V V' : L → L} {x y z : L}

/-- The knowledge `x` is *consistent* for the validity `V`: everything in `x` is valid at `x`
(a post-fixed point; `V` has no law). -/
def Consistent (V : L → L) (x : L) : Prop := x ≤ V x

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

/-- What is *known*: the greatest robust knowledge, the greatest fixed point of the robust
form. -/
def known (A : L → Prop) (V : L → L) : L := gfp (robust A V)

/-- What is known is a fixed point of the robust form. -/
theorem known_unfold : known A V = robust A V (known A V) := gfp_unfold (robust_monotone A V)

/-- What is known is robust. -/
theorem robust_known : Robust A V (known A V) := robust_iff.2 (le_of_eq known_unfold)

/-- Every robust knowledge is known. -/
theorem Robust.le_known (h : Robust A V x) : x ≤ known A V := gfp_coind (robust_iff.1 h)

/-- What is known is the join of the robust knowledges. -/
theorem known_eq_sSup : known A V = sSup (Robust A V) :=
  congrArg sSup (funext fun _ => propext robust_iff.symm)

/-- A *global knowledge*: an admissible knowledge above what is known. -/
structure Global (A : L → Prop) (V : L → L) (y : L) : Prop where
  /-- A global knowledge is admissible. -/
  adm : A y
  /-- A global knowledge contains what is known. -/
  known_le : known A V ≤ y

/-- Elimination: what is known is valid at every global knowledge. -/
theorem Global.known_le_apply (h : Global A V y) : known A V ≤ V y :=
  robust_known y h.adm h.known_le

/-- Introduction: what is valid at every global knowledge is known. -/
theorem le_known (h : ∀ y, Global A V y → z ≤ V y) : z ≤ known A V :=
  le_trans (le_robust fun y hy hxy => h y ⟨hy, hxy⟩) (ge_of_eq known_unfold)

/-- Coinduction: a knowledge is known if it is valid at every global knowledge that contains
it. -/
theorem known_coind (h : ∀ y, Global A V y → x ≤ y → x ≤ V y) : x ≤ known A V :=
  gfp_coind_strong (robust_monotone A V) <| le_robust fun y hy hxy =>
    h y ⟨hy, le_trans le_sup_right hxy⟩ (le_trans le_sup_left hxy)

/-- What is known is what is valid at every global knowledge. -/
theorem known_eq_sInf : known A V = sInf fun z => ∃ y, Global A V y ∧ V y = z :=
  le_antisymm (le_sInf fun _ ⟨_, hy, e⟩ => e ▸ hy.known_le_apply)
    (le_known fun y hy => sInf_le ⟨y, hy, rfl⟩)

/-- If what is known is admissible, it is the least global knowledge. -/
theorem Global.self (h : A (known A V)) : Global A V (known A V) := ⟨h, le_refl _⟩

/-- If what is known is admissible, it is consistent. -/
theorem known_consistent (h : A (known A V)) : Consistent V (known A V) :=
  (Global.self h).known_le_apply

/-- The robust form has every property that is closed under meets and that `V` has at the
admissible knowledges. -/
theorem robust_mem {S : L → Prop} (hS : ∀ s : L → Prop, (∀ x, s x → S x) → S (sInf s))
    (hV : ∀ y, A y → S (V y)) (x : L) : S (robust A V x) :=
  hS _ fun _ ⟨y, hy, _, e⟩ => e ▸ hV y hy

/-- What is known has every property that is closed under meets and that `V` has at the
admissible knowledges. With `S := A`: if the admissible knowledges are closed under meets and
`V` preserves them, what is known is admissible. -/
theorem known_mem {S : L → Prop} (hS : ∀ s : L → Prop, (∀ x, s x → S x) → S (sInf s))
    (hV : ∀ y, A y → S (V y)) : S (known A V) := by
  rw [known_unfold]; exact robust_mem hS hV _

/-- What is known grows when fewer knowledges are admissible and validity is weaker. -/
theorem known_mono (hA : ∀ y, A' y → A y) (hV : ∀ y, A' y → V y ≤ V' y) :
    known A V ≤ known A' V' :=
  (robust_known.mono_adm hA).mono_valid hV |>.le_known

/-! ## The generated knowledges: the canonical admissible class -/

/-- The knowledges *generated* by `V`: the least class that is closed under `V` and under
arbitrary meets (it contains `⊤`, the empty meet). It is the least class of admissible
knowledges for which `known_mem` shows that what is known is admissible. -/
inductive Generated (V : L → L) : L → Prop
  /-- What is valid at a generated knowledge is generated. -/
  | apply {y : L} : Generated V y → Generated V (V y)
  /-- A meet of generated knowledges is generated. -/
  | sInf {s : L → Prop} : (∀ y, s y → Generated V y) → Generated V (sInf s)

/-- Every generated knowledge contains what is known among the generated knowledges. -/
theorem Generated.known_le (h : Generated V y) : known (Generated V) V ≤ y := by
  induction h with
  | apply hy ih => exact robust_known _ hy ih
  | sInf _ ih => exact le_sInf ih

/-- Among the generated knowledges every one is global: the global knowledges are the generated
ones. -/
theorem Generated.global (h : Generated V y) : Global (Generated V) V y := ⟨h, h.known_le⟩

/-- What is known among the generated knowledges is valid at each of them. -/
theorem Generated.known_le_apply (h : Generated V y) : known (Generated V) V ≤ V y :=
  h.global.known_le_apply

/-- What is known among the generated knowledges is generated. -/
theorem generated_known : Generated V (known (Generated V) V) :=
  known_mem (fun _ h => .sInf h) fun _ h => .apply h

/-- What is known among the generated knowledges is the least of them: the meet of the class. -/
theorem known_generated_eq_sInf : known (Generated V) V = sInf (Generated V) :=
  le_antisymm (le_sInf fun _ h => h.known_le) (sInf_le generated_known)

/-- **What is known among the generated knowledges is consistent**, with no hypothesis. -/
theorem known_generated_consistent : Consistent V (known (Generated V) V) :=
  known_consistent generated_known

/-- A class that is closed under meets and under `V` contains the generated knowledges: a
property that meets and `V` preserve holds of every generated knowledge. -/
theorem Generated.mem (hS : ∀ s : L → Prop, (∀ x, s x → A x) → A (Lattice.sInf s))
    (hV : ∀ y, A y → A (V y)) (h : Generated V y) : A y := by
  induction h with
  | apply _ ih => exact hV _ ih
  | sInf _ ih => exact hS _ ih

/-- **The generated knowledges know the most.** Among the classes of admissible knowledges that
are closed under meets and under `V`, the generated one has the greatest knowledge. -/
theorem known_le_known_generated (hS : ∀ s : L → Prop, (∀ x, s x → A x) → A (sInf s))
    (hV : ∀ y, A y → A (V y)) : known A V ≤ known (Generated V) V :=
  known_mono (fun _ h => h.mem hS hV) fun _ _ => le_refl _

/-- What is known is a fixed point of `V` as soon as `V` is monotone on the global
knowledges. -/
theorem known_eq_apply (hA : A (known A V))
    (hV : ∀ y, Global A V y → V (known A V) ≤ V y) : known A V = V (known A V) :=
  le_antisymm (known_consistent hA) (le_known hV)

/-- The greatest knowledge is generated: the empty meet. -/
theorem generated_top : Generated V ⊤ := .sInf (s := fun _ => False) fun _ h => h.elim

end Robust

/-! ## Consistent knowledges have no join

On the sets of Booleans let `b` be valid at `y` when the other Boolean is not in `y`. Each
singleton is consistent and no knowledge that contains both is: there is no greatest consistent
knowledge, and consistency of the parts says nothing of the whole. Robustness is the notion
that is closed under joins. -/

/-- Two consistent knowledges with no consistent upper bound. -/
theorem exists_consistent_no_upper_bound :
    ∃ (V : (Bool → Prop) → Bool → Prop) (x y : Bool → Prop),
      Consistent V x ∧ Consistent V y ∧ ∀ z, x ≤ z → y ≤ z → ¬Consistent V z := by
  refine ⟨fun y b => ¬y (!b), (· = true), (· = false), ?_, ?_, ?_⟩
  · intro b hb; subst hb; simp
  · intro b hb; subst hb; simp
  · intro z hx hy hz
    exact hz true (hx true rfl) (hy false rfl)

/-! ## A hypothesis of the meta-logic -/

section Guard
variable {M : Type _} [CompleteLattice M]

/-- `x` under the hypothesis `φ`: `x` if `φ` holds, and `⊤` otherwise. -/
def guard (φ : Prop) (x : M) : M := sInf fun z => φ ∧ z = x

theorem guard_le {φ : Prop} (h : φ) (x : M) : guard φ x ≤ x := sInf_le ⟨h, rfl⟩

theorem le_guard {φ : Prop} {x z : M} (h : φ → z ≤ x) : z ≤ guard φ x :=
  le_sInf fun _ ⟨hφ, e⟩ => e ▸ h hφ

end Guard

end Lattice
end NoStepIndex

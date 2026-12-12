module

public import NoStepIndex.Model.Order.Lattice

/-! # Consistent knowledge

The order-theoretic content of `docs/consistent-knowledge.md`, §1.1 and §1.2: how a specification
that refers to itself is given a meaning when the reference is not monotone. Nothing here
mentions a logic or a program, and nothing assumes a law of the validity. With knowledge at a
cut (`NoStepIndex/Model/Knowledge/Cut.lean`) it is the part of the core that is about
self-reference. The theory of robust knowledge over an arbitrary class of admissible knowledges
(§1.4), which characterizes what is known here, is in `NoStepIndex/Model/Knowledge/Robust.lean`;
what holds only for a monotone, an antitone, a stratified or a measured validity is in the
libraries of `NoStepIndex/Model/Regimes/`.

A complete lattice `L` of *knowledges* and an operator `V : L → L` with no law (`V y`: what is
*valid at* the knowledge `y`).

* `Consistent V x`, `x ≤ V x`: everything in `x` is valid at `x`. Consistent knowledges have no
  join in general (`exists_consistent_no_upper_bound`), and `V` need not have a fixed point.
* The knowledges *generated* by `V` (`Generated V`) are the least class that is closed under `V`
  and under meets; `⊤` is one of them, the empty meet (`generated_top`). A generated knowledge
  has every property that `V` and meets preserve (`Generated.mem`: induction on the
  generation). The generated knowledges are the *global knowledges*, against which a claim is
  proved.
* What is *known*, `known V`, is the meet of the generated knowledges. It is one of them, the
  least (`generated_known`, `Generated.known_le`), so it is valid at each of them
  (`Generated.known_le_apply`) and in particular it is consistent, with no hypothesis
  (`known_consistent`).
* Introduction is induction on the generation, and it lets the candidate assume itself: a
  knowledge is known if it is valid at every generated knowledge that contains it
  (`known_coind`). So what is known is what is valid at every generated knowledge (`le_known`,
  `known_eq_sInf`), and it has every property that is closed under meets and that `V y` has at
  every generated `y` (`known_mem`). It is a fixed point of `V` as soon as `V` is monotone on
  the generated knowledges (`known_eq_apply`).
* What is known depends on `V` only at the generated knowledges: two validities that agree there
  generate the same knowledges (`same_generated`) and know the same (`same_known`).
* A proposition under a hypothesis of the meta-logic (`guard`), with which a measured validity
  is written (`NoStepIndex/Model/Regimes/Measure.lean`) and which fits where its proposition
  fits (`fits_guard`, `NoStepIndex/Model/Combined/Support.lean`).

What is known here is knowledge in the open world: `knownAt ⊤ V` of
`NoStepIndex/Model/Knowledge/Cut.lean` (`knownAt_top`). The closing by a guard, which lets a proof
of a claim use the claims of its own knowledge after a step of a program, is not in the model; it
is in the core of the program logic (`Consistent.sound`,
`NoStepIndex/ProgramLogic/Coinduction/Closing.lean`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Lattice

/-! ## The generated knowledges and what is known -/

section Known
variable {L : Type _} [CompleteLattice L] {A : L → Prop} {V W : L → L} {x y z : L}

/-- The knowledge `x` is *consistent* for the validity `V`: everything in `x` is valid at `x`
(a post-fixed point; `V` has no law). -/
def Consistent (V : L → L) (x : L) : Prop := x ≤ V x

/-- The knowledges *generated* by `V`: the least class that is closed under `V` and under
arbitrary meets (it contains `⊤`, the empty meet). -/
inductive Generated (V : L → L) : L → Prop
  /-- What is valid at a generated knowledge is generated. -/
  | apply {y : L} : Generated V y → Generated V (V y)
  /-- A meet of generated knowledges is generated. -/
  | sInf {s : L → Prop} : (∀ y, s y → Generated V y) → Generated V (sInf s)

/-- What is *known* for the validity `V`: the meet of the knowledges that `V` generates. -/
def known (V : L → L) : L := sInf (Generated V)

/-- What is known is generated: the meet of the class. -/
theorem generated_known : Generated V (known V) := .sInf fun _ h => h

/-- Every generated knowledge contains what is known: what is known is the least generated
knowledge. -/
theorem Generated.known_le (h : Generated V y) : known V ≤ y := sInf_le h

/-- **Elimination.** What is known is valid at every generated knowledge. -/
theorem Generated.known_le_apply (h : Generated V y) : known V ≤ V y := h.apply.known_le

/-- **What is known is consistent**, with no hypothesis. -/
theorem known_consistent : Consistent V (known V) := generated_known.known_le_apply

/-- A class that is closed under meets and under `V` contains the generated knowledges: a
property that meets and `V` preserve holds of every generated knowledge. -/
theorem Generated.mem (hS : ∀ s : L → Prop, (∀ x, s x → A x) → A (Lattice.sInf s))
    (hV : ∀ y, A y → A (V y)) (h : Generated V y) : A y := by
  induction h with
  | apply _ ih => exact hV _ ih
  | sInf _ ih => exact hS _ ih

/-- The greatest knowledge is generated: the empty meet. -/
theorem generated_top : Generated V ⊤ := .sInf (s := fun _ => False) fun _ h => h.elim

/-- **Coinduction.** A knowledge is known if it is valid at every generated knowledge that
contains it: by induction on the generation, it is contained in every generated knowledge. -/
theorem known_coind (h : ∀ y, Generated V y → x ≤ y → x ≤ V y) : x ≤ known V :=
  le_sInf fun _ hy => by
    induction hy with
    | apply hy ih => exact h _ hy ih
    | sInf _ ih => exact le_sInf ih

/-- **Introduction.** What is valid at every generated knowledge is known. -/
theorem le_known (h : ∀ y, Generated V y → z ≤ V y) : z ≤ known V :=
  known_coind fun y hy _ => h y hy

/-- What is known is what is valid at every generated knowledge. -/
theorem known_eq_sInf : known V = sInf fun z => ∃ y, Generated V y ∧ V y = z :=
  le_antisymm (le_sInf fun _ ⟨_, hy, e⟩ => e ▸ hy.known_le_apply)
    (le_known fun y hy => sInf_le ⟨y, hy, rfl⟩)

/-- What is known has every property that is closed under meets and that `V y` has at every
generated knowledge `y`. -/
theorem known_mem {S : L → Prop} (hS : ∀ s : L → Prop, (∀ x, s x → S x) → S (sInf s))
    (hV : ∀ y, Generated V y → S (V y)) : S (known V) := by
  rw [known_eq_sInf]; exact hS _ fun _ ⟨y, hy, e⟩ => e ▸ hV y hy

/-- What is known is a fixed point of `V` as soon as `V` is monotone on the generated
knowledges. -/
theorem known_eq_apply (hV : ∀ y, Generated V y → V (known V) ≤ V y) : known V = V (known V) :=
  le_antisymm known_consistent (le_known hV)

/-- **Invariance under a change of validity.** Two validities that agree at the knowledges that
the first generates generate the same knowledges: by induction on its generation, a knowledge
that the first generates is generated by the second, and the class of the first is closed under
the second. -/
theorem same_generated (h : ∀ x, Generated V x → V x = W x) : Generated V = Generated W := by
  funext x
  apply propext
  constructor
  · intro hx
    induction hx with
    | @apply y hy ih =>
      rw [h y hy]
      exact .apply ih
    | sInf _ ih => exact .sInf ih
  · exact Generated.mem (A := Generated V) (fun _ => Generated.sInf)
      (fun y hy => by rw [← h y hy]; exact .apply hy)

/-- Two validities that agree at the knowledges that the first generates know the same: what is
known depends on the validity only at its generated knowledges. -/
theorem same_known (h : ∀ x, Generated V x → V x = W x) : known V = known W := by
  unfold known; rw [same_generated h]

end Known

/-! ## Consistent knowledges have no join

On the sets of Booleans let `b` be valid at `y` when the other Boolean is not in `y`. Each
singleton is consistent and no knowledge that contains both is: there is no greatest consistent
knowledge, and consistency of the parts says nothing of the whole. Robustness
(`NoStepIndex/Model/Knowledge/Robust.lean`) is the notion that is closed under joins. -/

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

end

module

public import NoStepIndex.Model.Order.Lattice

/-! # Consistent knowledge

The order-theoretic content of `docs/consistent-knowledge.md` §1.1–1.2: how a specification that
refers to itself is given a meaning when the reference is not monotone. Nothing here mentions a
logic or a program, and nothing assumes a law of the validity. On a complete lattice `L` of
knowledges, an operator `V : L → L` with no law gives what is valid at each knowledge. The
knowledges *generated* by `V` are the least class closed under `V` and under meets, and what is
*known*, `known V`, is their meet: it is generated, the least of them, so it is valid at each and
consistent with no hypothesis. Introduction is induction on the generation and lets the candidate
assume itself. Consistent knowledges have no join in general
(`exists_consistent_no_upper_bound`), and `V` need not have a fixed point.
On the families `C → PROP` of a logic these are the rules of what is known, claim by claim; the
closing by a guard, after a step of a program, is not in the model, which has no step. The
characterization as the greatest robust knowledge is in `Model/Knowledge/Robust.lean`.

## Main statements

`known_consistent`, `known_coind`, `same_known` -/

@[expose] public section

namespace NoStepIndex
namespace Lattice
open Std (le_antisymm)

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

theorem generated_known : Generated V (known V) := .sInf fun _ h => h

theorem Generated.known_le (h : Generated V y) : known V ≤ y := sInf_le h

theorem Generated.known_le_apply (h : Generated V y) : known V ≤ V y := h.apply.known_le

/-- What is known is consistent, with no hypothesis. -/
theorem known_consistent : Consistent V (known V) := generated_known.known_le_apply

theorem Generated.mem (hS : ∀ s : L → Prop, (∀ x, s x → A x) → A (Lattice.sInf s))
    (hV : ∀ y, A y → A (V y)) (h : Generated V y) : A y := by
  induction h with
  | apply _ ih => exact hV _ ih
  | sInf _ ih => exact hS _ ih

theorem generated_top : Generated V ⊤ := .sInf (s := fun _ => False) fun _ h => h.elim

/-- Coinduction: a knowledge is known if it is valid at every generated knowledge that contains
it. -/
theorem known_coind (h : ∀ y, Generated V y → x ≤ y → x ≤ V y) : x ≤ known V :=
  le_sInf fun _ hy => by
    induction hy with
    | apply hy ih => exact h _ hy ih
    | sInf _ ih => exact le_sInf ih

theorem le_known (h : ∀ y, Generated V y → z ≤ V y) : z ≤ known V :=
  known_coind fun y hy _ => h y hy

theorem known_eq_sInf : known V = sInf fun z => ∃ y, Generated V y ∧ V y = z :=
  le_antisymm (le_sInf fun _ ⟨_, hy, e⟩ => e ▸ hy.known_le_apply)
    (le_known fun y hy => sInf_le ⟨y, hy, rfl⟩)

theorem known_mem {S : L → Prop} (hS : ∀ s : L → Prop, (∀ x, s x → S x) → S (sInf s))
    (hV : ∀ y, Generated V y → S (V y)) : S (known V) := by
  rw [known_eq_sInf]; exact hS _ fun _ ⟨y, hy, e⟩ => e ▸ hV y hy

theorem known_eq_apply (hV : ∀ y, Generated V y → V (known V) ≤ V y) : known V = V (known V) :=
  le_antisymm known_consistent (le_known hV)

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

/-- What is known depends on the validity only at its generated knowledges. -/
theorem same_known (h : ∀ x, Generated V x → V x = W x) : known V = known W := by
  unfold known; rw [same_generated h]

end Known

/-- Generation along a map of the claims: a generated family along the map is generated, when the
two validities commute with the map. -/
theorem Generated.comp {L : Type _} [CompleteLattice L] {C C' : Type _}
    {V : (C → L) → C → L} {W : (C' → L) → C' → L} (ι : C' → C)
    (hV : ∀ G, (fun c => V G (ι c)) = W fun c => G (ι c)) {G : C → L}
    (hG : Generated V G) : Generated W fun c => G (ι c) := by
  induction hG with
  | apply _ ih => rw [hV]; exact .apply ih
  | sInf _ ih =>
    rw [sInf_comp]
    exact .sInf fun _ ⟨G, hG, e⟩ => e ▸ ih G hG

/-- What is known along a map of the claims with a two-sided inverse: when the two validities
commute with the map, reindexing carries what is known to what is known. -/
theorem known_comp {L : Type _} [CompleteLattice L] {C C' : Type _}
    {V : (C → L) → C → L} {W : (C' → L) → C' → L} {ι : C' → C} {κ : C → C'}
    (hl : Function.LeftInverse κ ι) (hr : Function.RightInverse κ ι)
    (hV : ∀ G, (fun c => V G (ι c)) = W fun c => G (ι c)) :
    (fun c => known V (ι c)) = known W := by
  have hW : ∀ H, (fun c => W H (κ c)) = V fun c => H (κ c) := fun H => funext fun c => by
    have e := congrFun (hV fun c => H (κ c)) (κ c)
    simp only [hr c, hl _] at e
    exact e.symm
  refine le_antisymm (fun c => ?_) (Generated.comp ι hV generated_known).known_le
  have h := (Generated.comp κ hW generated_known).known_le (ι c)
  rwa [hl c] at h

/-! ## Consistent knowledges have no join -/

/-- Two consistent knowledges with no consistent upper bound, on the sets of Booleans: there is
no greatest consistent knowledge (`docs/two-foundations.md` §3). -/
theorem exists_consistent_no_upper_bound :
    ∃ (V : (Bool → Prop) → Bool → Prop) (x y : Bool → Prop),
      Consistent V x ∧ Consistent V y ∧ ∀ z, x ≤ z → y ≤ z → ¬Consistent V z := by
  refine ⟨fun y b => ¬y (!b), (· = true), (· = false), ?_, ?_, ?_⟩
  · intro b hb; subst hb; simp
  · intro b hb; subst hb; simp
  · intro z hx hy hz
    exact hz true (hx true rfl) (hy false rfl)

end Lattice
end NoStepIndex

end

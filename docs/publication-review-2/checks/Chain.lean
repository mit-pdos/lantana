import NoStepIndex

/-! # Review check: the deflationary chain as the class of knowledges

`Lattice.Generated V` is closed under `V` and under meets. The class below is closed under
`y ↦ y ⊓ V y` and under meets: the knowledges that the deflationary iteration from `⊤` visits.
Everything here is a statement of the review (`docs/publication-review-2/`), not of the package. -/

namespace NoStepIndex.Review
open NoStepIndex Lattice
open Std (le_antisymm le_trans le_refl)

section
variable {L : Type _} [CompleteLattice L] {V : L → L} {x y : L}

/-- The chain of `V`: the least class closed under `y ↦ y ⊓ V y` and under arbitrary meets. -/
inductive Chain (V : L → L) : L → Prop
  | step {y : L} : Chain V y → Chain V (y ⊓ V y)
  | sInf {s : L → Prop} : (∀ y, s y → Chain V y) → Chain V (sInf s)

/-- The limit of the chain. -/
def knownC (V : L → L) : L := sInf (Chain V)

theorem chain_top : Chain V ⊤ := .sInf (s := fun _ => False) fun _ h => h.elim

theorem chain_knownC : Chain V (knownC V) := .sInf fun _ h => h

theorem Chain.knownC_le (h : Chain V y) : knownC V ≤ y := sInf_le h

/-- Elimination, as `Lattice.Generated.known_le_apply`. -/
theorem Chain.knownC_le_apply (h : Chain V y) : knownC V ≤ V y :=
  le_trans h.step.knownC_le inf_le_right

/-- Consistency, as `Lattice.known_consistent`. -/
theorem knownC_consistent : Consistent V (knownC V) := chain_knownC.knownC_le_apply

/-- Coinduction, as `Lattice.known_coind`, against the smaller class. -/
theorem knownC_coind (h : ∀ y, Chain V y → x ≤ y → x ≤ V y) : x ≤ knownC V :=
  le_sInf fun _ hy => by
    induction hy with
    | step hy ih => exact le_inf ih (h _ hy ih)
    | sInf _ ih => exact le_sInf ih

/-- Every knowledge of the chain is generated: a proof at every generated knowledge is one at every
knowledge of the chain, and whatever `V` and meets preserve holds along the chain. -/
theorem Chain.generated (h : Chain V y) : Generated V y := by
  induction h with
  | step _ ih =>
    refine .sInf fun z hz => ?_
    cases hz with
    | inl e => exact e ▸ ih
    | inr e => exact e ▸ ih.apply
  | sInf _ ih => exact .sInf ih

/-- So the limit of the chain knows at least what is known. -/
theorem known_le_knownC : known V ≤ knownC V := chain_knownC.generated.known_le

/-- For a monotone validity both are the greatest fixed point. -/
theorem knownC_eq_gfp (hV : Monotone V) : knownC V = gfp V :=
  le_antisymm (gfp_coind knownC_consistent) <| knownC_coind fun _ _ h =>
    le_trans (gfp_unfold_le hV) (hV h)

/-- Introduction, as `Lattice.le_known`: what is valid at every knowledge of the chain. -/
theorem le_knownC {z : L} (h : ∀ y, Chain V y → z ≤ V y) : z ≤ knownC V :=
  knownC_coind fun y hy _ => h y hy

/-- Induction over the chain, as `Lattice.Generated.mem`, with a weaker closure hypothesis. -/
theorem Chain.mem {A : L → Prop} (hS : ∀ s : L → Prop, (∀ x, s x → A x) → A (Lattice.sInf s))
    (hV : ∀ y, A y → A (y ⊓ V y)) (h : Chain V y) : A y := by
  induction h with
  | step _ ih => exact hV _ ih
  | sInf _ ih => exact hS _ ih

/-- In the terms of `Extensions/Model/Knowledge/Robust.lean`: the limit of the chain is what is known
among the chain. -/
theorem knownAmong_chain : knownAmong (Chain V) V = knownC V :=
  le_antisymm (knownC_coind fun y hy hxy => robust_knownAmong y hy hxy)
    (Robust.le_knownAmong fun _ hy _ => hy.knownC_le_apply)

/-- Optimality with a weaker hypothesis than `Lattice.knownAmong_le_known`: the class need only be
closed under meets and under `y ↦ y ⊓ V y` (a class closed under `V` and meets is). -/
theorem knownAmong_le_knownC {A : L → Prop}
    (hS : ∀ s : L → Prop, (∀ x, s x → A x) → A (Lattice.sInf s))
    (hV : ∀ y, A y → A (y ⊓ V y)) : knownAmong A V ≤ knownC V :=
  knownC_coind fun y hy hxy => robust_knownAmong y (hy.mem hS hV) hxy

/-- So the generated class is not an extreme choice: what is known among it is below what is known
among the chain. -/
theorem knownAmong_generated_le : knownAmong (Generated V) V ≤ knownAmong (Chain V) V := by
  rw [knownAmong_chain, knownAmong_generated]; exact known_le_knownC
end

/-! ## A validity at which the chain knows strictly more

Three claims `a b c` (`0 1 2`). With `c` known, only `a` is valid; with `b` and not `c`, nothing;
with `a` alone, `a` and `b`; with none of them, everything. The iteration from `⊤` gives `{a}`, which
is consistent. But `V {a} = {a, b}` is generated and `V {a, b} = ∅`, so nothing is known. -/

section example_
variable {A : Type _}

theorem mem_sInf {s : (A → Prop) → Prop} {a : A} : sInf s a ↔ ∀ f, s f → f a :=
  ⟨fun h f hf => h _ ⟨f, hf, rfl⟩, fun h _ ⟨f, hf, e⟩ => e ▸ h f hf⟩

theorem mem_top (a : A) : (⊤ : A → Prop) a := mem_sInf.2 fun _ h => h.elim

theorem mem_inf {x y : A → Prop} {a : A} : (x ⊓ y) a ↔ x a ∧ y a :=
  ⟨fun h => ⟨mem_sInf.1 h _ (.inl rfl), mem_sInf.1 h _ (.inr rfl)⟩, fun h => mem_sInf.2 fun f hf => by
    cases hf with
    | inl e => exact e ▸ h.1
    | inr e => exact e ▸ h.2⟩

open Classical in
/-- The validity of the example. -/
noncomputable def V₀ (S : Fin 3 → Prop) : Fin 3 → Prop := fun i =>
  if S 2 then i = 0 else if S 1 then False else if S 0 then i = 0 ∨ i = 1 else True

theorem V₀_of_two {S : Fin 3 → Prop} (h : S 2) (i : Fin 3) : V₀ S i ↔ i = 0 := by simp [V₀, h]

theorem V₀_of_one {S : Fin 3 → Prop} (h2 : ¬ S 2) (h1 : S 1) (i : Fin 3) : ¬ V₀ S i := by
  simp [V₀, h2, h1]

theorem V₀_of_zero {S : Fin 3 → Prop} (h2 : ¬ S 2) (h1 : ¬ S 1) (h0 : S 0) (i : Fin 3) :
    V₀ S i ↔ i = 0 ∨ i = 1 := by simp [V₀, h2, h1, h0]

/-- Nothing is known: `⊤`, `{a}`, `{a, b}` and `∅` are generated. -/
theorem known_V₀ (i : Fin 3) : ¬ known V₀ i := by
  intro h
  have g1 : Generated V₀ (V₀ ⊤) := generated_top.apply
  have g2 : Generated V₀ (V₀ (V₀ ⊤)) := g1.apply
  have g3 : Generated V₀ (V₀ (V₀ (V₀ ⊤))) := g2.apply
  have e1 : ∀ j, V₀ ⊤ j ↔ j = 0 := V₀_of_two (mem_top 2)
  have n12 : ¬ V₀ ⊤ 2 := fun h => by have := (e1 2).1 h; simp at this
  have n11 : ¬ V₀ ⊤ 1 := fun h => by have := (e1 1).1 h; simp at this
  have e2 : ∀ j, V₀ (V₀ ⊤) j ↔ j = 0 ∨ j = 1 := V₀_of_zero n12 n11 ((e1 0).2 rfl)
  have n22 : ¬ V₀ (V₀ ⊤) 2 := fun h => by have := (e2 2).1 h; simp at this
  exact V₀_of_one n22 ((e2 1).2 (.inr rfl)) i (g3.known_le i h)

/-- Along the chain `a` is kept, and `b` is there only with `c`. -/
theorem chain_V₀ {y : Fin 3 → Prop} (hy : Chain V₀ y) : y 0 ∧ (y 1 → y 2) := by
  induction hy with
  | @step y _ ih =>
    obtain ⟨h0, h12⟩ := ih
    by_cases h2 : y 2
    · exact ⟨mem_inf.2 ⟨h0, (V₀_of_two h2 0).2 rfl⟩, fun h => by
        have := (V₀_of_two h2 1).1 (mem_inf.1 h).2; simp at this⟩
    · have h1 : ¬ y 1 := fun h => h2 (h12 h)
      exact ⟨mem_inf.2 ⟨h0, (V₀_of_zero h2 h1 h0 0).2 (.inl rfl)⟩, fun h => absurd (mem_inf.1 h).1 h1⟩
  | @sInf s _ ih =>
    exact ⟨mem_sInf.2 fun f hf => (ih f hf).1, fun h => mem_sInf.2 fun f hf =>
      (ih f hf).2 (mem_sInf.1 h f hf)⟩

/-- The limit of the chain is `{a}`. -/
theorem knownC_V₀ (i : Fin 3) : knownC V₀ i ↔ i = 0 := by
  constructor
  · intro hi
    have h1 : Chain V₀ (⊤ ⊓ V₀ ⊤) := chain_top.step
    exact (V₀_of_two (mem_top 2) i).1 (mem_inf.1 (h1.knownC_le i hi)).2
  · intro hi
    subst hi
    exact mem_sInf.2 fun f hf => (chain_V₀ hf).1

/-- The chain knows the claim `a`, which is not known. -/
theorem known_lt_knownC : known V₀ ≤ knownC V₀ ∧ knownC V₀ 0 ∧ ¬ known V₀ 0 :=
  ⟨known_le_knownC, (knownC_V₀ 0).2 rfl, known_V₀ 0⟩

end example_

end NoStepIndex.Review

#print axioms NoStepIndex.Review.known_lt_knownC
#print axioms NoStepIndex.Review.knownC_coind
#print axioms NoStepIndex.Review.knownC_eq_gfp
#print axioms NoStepIndex.Review.knownAmong_chain
#print axioms NoStepIndex.Review.knownAmong_le_knownC

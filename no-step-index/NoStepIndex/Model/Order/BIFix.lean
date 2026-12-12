module

public import NoStepIndex.Model.Order.Lattice

/-! # Least and greatest fixed points of monotone operators on families of propositions

For a separation logic `PROP` and an index type `A`, the families `A → PROP` form a complete
lattice under pointwise entailment (`Lattice.instPi` over `Lattice.instBI`). An operator `F` on
them that is monotone *externally* (as a function between lattices; `Mono F`) has a least and a
greatest fixed point, by Knaster–Tarski
(`docs/positive-recursion-and-wp-inside-invariants.md`, §1):

    lfp F = the meet of the pre-fixed points      gfp F = the join of the post-fixed points

Here they are stated directly in the logic, as quantifiers over the candidate families, the
result included; no later modality and no Löb rule is involved. They are the fixed points of the
lattice of families (`lfp_eq_lattice_lfp`, `gfp_eq_lattice_gfp`, for every operator), and their
laws are those of `NoStepIndex/Model/Order/Lattice.lean` read pointwise: both unfold exactly
(`lfp_unfold`, `gfp_unfold`), with induction, coinduction and their strong forms. The weakest
preconditions (`ProgramLogic/Judgment/`) and the recursive decoders (`Examples/`) are instances. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI

variable {PROP : Type _} [BI PROP] {A : Type _}

/-- External monotonicity of an operator on families, for pointwise entailment. -/
def Mono (F : (A → PROP) → (A → PROP)) : Prop :=
  ∀ ⦃X Y : A → PROP⦄, (∀ a, X a ⊢ Y a) → ∀ a, F X a ⊢ F Y a

/-- The least fixed point: the meet of all pre-fixed points. -/
def lfp (F : (A → PROP) → (A → PROP)) (a : A) : PROP :=
  iprop(∀ X : A → PROP, ⌜∀ a, F X a ⊢ X a⌝ → X a)

/-- The greatest fixed point: the join of all post-fixed points. -/
def gfp (F : (A → PROP) → (A → PROP)) (a : A) : PROP :=
  iprop(∃ X : A → PROP, ⌜∀ a, X a ⊢ F X a⌝ ∧ X a)

/-! ## The fixed points of the lattice of families -/

section Lattice
variable {F : (A → PROP) → (A → PROP)}

/-- External monotonicity of an operator on families is monotonicity for the lattice order. -/
theorem mono_iff_monotone : Mono F ↔ Lattice.Monotone F := .rfl

/-- The least fixed point is the least fixed point of the lattice of families: both are the meet
of the pre-fixed points. No monotonicity is needed. -/
theorem lfp_eq_lattice_lfp (F : (A → PROP) → (A → PROP)) : lfp F = Lattice.lfp F :=
  Lattice.le_antisymm
    (Lattice.le_sInf fun X hX _ => (forall_elim X).trans (pure_imp_elim hX))
    (fun a => forall_intro fun X => imp_intro <| pure_elim_right fun hX =>
      Lattice.pi_le_iff_entails.1 (Lattice.lfp_ind (F := F) (x := X) hX) a)

/-- The greatest fixed point is the greatest fixed point of the lattice of families: both are the
join of the post-fixed points. No monotonicity is needed. -/
theorem gfp_eq_lattice_gfp (F : (A → PROP) → (A → PROP)) : gfp F = Lattice.gfp F :=
  Lattice.le_antisymm
    (fun a => exists_elim fun X => pure_elim_left fun hX =>
      Lattice.pi_le_iff_entails.1 (Lattice.gfp_coind (F := F) (x := X) hX) a)
    (Lattice.sSup_le fun X hX a => (and_intro (pure_intro (φ := ∀ a, X a ⊢ F X a) hX) .rfl).trans
      (exists_intro (Ψ := fun X => iprop(⌜∀ a, X a ⊢ F X a⌝ ∧ X a)) X))

end Lattice

section lfp
variable {F : (A → PROP) → (A → PROP)}

/-- Induction: the least fixed point is below every pre-fixed point. -/
theorem lfp_ind {X : A → PROP} (h : ∀ a, F X a ⊢ X a) (a : A) : lfp F a ⊢ X a := by
  rw [lfp_eq_lattice_lfp]; exact Lattice.pi_le_iff_entails.1 (Lattice.lfp_ind (F := F) h) a

theorem lfp_fold (hF : Mono F) (a : A) : F (lfp F) a ⊢ lfp F a := by
  rw [lfp_eq_lattice_lfp]; exact Lattice.pi_le_iff_entails.1 (Lattice.lfp_fold hF) a

/-- The least fixed point is a fixed point. -/
theorem lfp_unfold (hF : Mono F) (a : A) : lfp F a ⊣⊢ F (lfp F) a := by
  rw [lfp_eq_lattice_lfp]; exact .of_eq (congrFun (Lattice.lfp_unfold hF) a)

theorem lfp_unfold_1 (hF : Mono F) (a : A) : lfp F a ⊢ F (lfp F) a := (lfp_unfold hF a).1

/-- Strong induction: the induction hypothesis comes together with the fixed point itself. -/
theorem lfp_ind_strong (hF : Mono F) {X : A → PROP}
    (h : ∀ a, F (fun a => iprop(X a ∧ lfp F a)) a ⊢ X a) (a : A) : lfp F a ⊢ X a := by
  rw [lfp_eq_lattice_lfp] at h ⊢
  exact Lattice.pi_le_iff_entails.1
    (Lattice.lfp_ind_strong (x := X) hF (by rw [Lattice.pi_inf_eq]; exact h)) a

/-- The least fixed point is monotone in the operator. -/
theorem lfp_mono {G : (A → PROP) → (A → PROP)} (h : ∀ X a, F X a ⊢ G X a) (a : A) :
    lfp F a ⊢ lfp G a := by
  rw [lfp_eq_lattice_lfp, lfp_eq_lattice_lfp]
  exact Lattice.pi_le_iff_entails.1 (Lattice.lfp_mono fun X => h X) a

end lfp

section gfp
variable {F : (A → PROP) → (A → PROP)}

/-- Coinduction: the greatest fixed point is above every post-fixed point. -/
theorem gfp_coind {X : A → PROP} (h : ∀ a, X a ⊢ F X a) (a : A) : X a ⊢ gfp F a := by
  rw [gfp_eq_lattice_gfp]; exact Lattice.pi_le_iff_entails.1 (Lattice.gfp_coind (F := F) h) a

/-- The greatest fixed point is a fixed point. -/
theorem gfp_unfold (hF : Mono F) (a : A) : gfp F a ⊣⊢ F (gfp F) a := by
  rw [gfp_eq_lattice_gfp]; exact .of_eq (congrFun (Lattice.gfp_unfold hF) a)

theorem gfp_unfold_1 (hF : Mono F) (a : A) : gfp F a ⊢ F (gfp F) a := (gfp_unfold hF a).1

theorem gfp_fold (hF : Mono F) (a : A) : F (gfp F) a ⊢ gfp F a := (gfp_unfold hF a).2

/-- Strong coinduction: the candidate may fall back on the fixed point itself. -/
theorem gfp_coind_strong (hF : Mono F) {X : A → PROP}
    (h : ∀ a, X a ⊢ F (fun a => iprop(X a ∨ gfp F a)) a) (a : A) : X a ⊢ gfp F a := by
  rw [gfp_eq_lattice_gfp] at h ⊢
  exact Lattice.pi_le_iff_entails.1
    (Lattice.gfp_coind_strong (x := X) hF (by rw [Lattice.pi_sup_eq]; exact h)) a

/-- The greatest fixed point is monotone in the operator. -/
theorem gfp_mono {G : (A → PROP) → (A → PROP)} (h : ∀ X a, F X a ⊢ G X a) (a : A) :
    gfp F a ⊢ gfp G a := by
  rw [gfp_eq_lattice_gfp, gfp_eq_lattice_gfp]
  exact Lattice.pi_le_iff_entails.1 (Lattice.gfp_mono fun X => h X) a

/-- The least fixed point is below the greatest. -/
theorem lfp_le_gfp (hF : Mono F) (a : A) : lfp F a ⊢ gfp F a := by
  rw [lfp_eq_lattice_lfp, gfp_eq_lattice_gfp]
  exact Lattice.pi_le_iff_entails.1 (Lattice.lfp_le_gfp hF) a

end gfp

end NoStepIndex

end

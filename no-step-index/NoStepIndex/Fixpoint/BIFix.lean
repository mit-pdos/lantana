/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.BI

/-! # Least and greatest fixed points of monotone operators on families of propositions

For a separation logic `PROP` and an index type `A`, the families `A → PROP` form a complete
lattice under pointwise entailment. An operator `F` on them that is monotone *externally* (as a
function between lattices; `Mono F`) has a least and a greatest fixed point, by Knaster–Tarski
(`docs/positive-recursion-and-wp-inside-invariants.md`, §1):

    lfp F = the meet of the pre-fixed points      gfp F = the join of the post-fixed points

Both unfold exactly (`lfp_unfold`, `gfp_unfold`). The definitions quantify over all candidate
families, the result included; no later modality and no Löb rule is involved. The weakest
preconditions (`Program/`) and the recursive decoders (`Examples/`) are instances. -/

@[expose] public section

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

section lfp
variable {F : (A → PROP) → (A → PROP)}

/-- Induction: the least fixed point is below every pre-fixed point. -/
theorem lfp_ind {X : A → PROP} (h : ∀ a, F X a ⊢ X a) (a : A) : lfp F a ⊢ X a :=
  (forall_elim X).trans (pure_imp_elim h)

theorem lfp_fold (hF : Mono F) (a : A) : F (lfp F) a ⊢ lfp F a :=
  forall_intro fun _ => imp_intro <| pure_elim_right fun h =>
    (hF (fun a => lfp_ind h a) a).trans (h a)

theorem lfp_unfold_1 (hF : Mono F) (a : A) : lfp F a ⊢ F (lfp F) a :=
  lfp_ind (X := F (lfp F)) (fun a => hF (fun a => lfp_fold hF a) a) a

/-- The least fixed point is a fixed point. -/
theorem lfp_unfold (hF : Mono F) (a : A) : lfp F a ⊣⊢ F (lfp F) a :=
  ⟨lfp_unfold_1 hF a, lfp_fold hF a⟩

/-- Strong induction: the induction hypothesis comes together with the fixed point itself. -/
theorem lfp_ind_strong (hF : Mono F) {X : A → PROP}
    (h : ∀ a, F (fun a => iprop(X a ∧ lfp F a)) a ⊢ X a) (a : A) : lfp F a ⊢ X a := by
  have key : ∀ a, lfp F a ⊢ iprop(X a ∧ lfp F a) :=
    lfp_ind (X := fun a => iprop(X a ∧ lfp F a)) fun a =>
      and_intro (h a) ((hF (fun _ => and_elim_r) a).trans (lfp_fold hF a))
  exact (key a).trans and_elim_l

/-- The least fixed point is monotone in the operator. -/
theorem lfp_mono {G : (A → PROP) → (A → PROP)} (hG : Mono G)
    (h : ∀ X a, F X a ⊢ G X a) (a : A) : lfp F a ⊢ lfp G a :=
  lfp_ind (fun a => (h _ a).trans (lfp_fold hG a)) a

end lfp

section gfp
variable {F : (A → PROP) → (A → PROP)}

/-- Coinduction: the greatest fixed point is above every post-fixed point. -/
theorem gfp_coind {X : A → PROP} (h : ∀ a, X a ⊢ F X a) (a : A) : X a ⊢ gfp F a :=
  (and_intro (pure_intro h) .rfl).trans
    (exists_intro (Ψ := fun X => iprop(⌜∀ a, X a ⊢ F X a⌝ ∧ X a)) X)

theorem gfp_unfold_1 (hF : Mono F) (a : A) : gfp F a ⊢ F (gfp F) a :=
  exists_elim fun _ => pure_elim_left fun h =>
    (h a).trans (hF (fun a => gfp_coind h a) a)

theorem gfp_fold (hF : Mono F) (a : A) : F (gfp F) a ⊢ gfp F a :=
  gfp_coind (X := F (gfp F)) (fun a => hF (fun a => gfp_unfold_1 hF a) a) a

/-- The greatest fixed point is a fixed point. -/
theorem gfp_unfold (hF : Mono F) (a : A) : gfp F a ⊣⊢ F (gfp F) a :=
  ⟨gfp_unfold_1 hF a, gfp_fold hF a⟩

/-- Strong coinduction: the candidate may fall back on the fixed point itself. -/
theorem gfp_coind_strong (hF : Mono F) {X : A → PROP}
    (h : ∀ a, X a ⊢ F (fun a => iprop(X a ∨ gfp F a)) a) (a : A) : X a ⊢ gfp F a := by
  have key : ∀ a, iprop(X a ∨ gfp F a) ⊢ gfp F a :=
    gfp_coind (X := fun a => iprop(X a ∨ gfp F a)) fun a =>
      or_elim (h a) ((gfp_unfold_1 hF a).trans (hF (fun _ => or_intro_r) a))
  exact or_intro_l.trans (key a)

/-- The greatest fixed point is monotone in the operator. -/
theorem gfp_mono {G : (A → PROP) → (A → PROP)} (hF : Mono F)
    (h : ∀ X a, F X a ⊢ G X a) (a : A) : gfp F a ⊢ gfp G a :=
  gfp_coind (fun a => (gfp_unfold_1 hF a).trans (h _ a)) a

/-- The least fixed point is below the greatest. -/
theorem lfp_le_gfp (hF : Mono F) (a : A) : lfp F a ⊢ gfp F a :=
  lfp_ind (fun a => gfp_fold hF a) a

end gfp

end NoStepIndex

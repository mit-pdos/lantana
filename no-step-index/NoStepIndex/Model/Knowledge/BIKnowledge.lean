import NoStepIndex.Model.Knowledge.Knowledge

/-! # Consistent knowledge, in the logic

Consistent knowledge on the complete lattice of families `G : C → PROP` of propositions over a
type `C` of claims, ordered by pointwise entailment (`docs/consistent-knowledge.md` §2.1);
`V G c` says that the claim `c` is valid at `G`. Nothing is asked of `V`: it may use `G` on both
sides of a wand, so `G c ⊣⊢ V G c` need not have a solution
(`Examples/Model/Limits/NegativeFixpoint.lean`). The rules of `Model/Knowledge/Knowledge.lean`
hold at each claim; this file has those that say more in the logic.

## Main statements
`Lattice.known_intro`, `Lattice.known_cofix_map`, `Lattice.known_elim_true` -/

namespace NoStepIndex
open Iris BI

export Lattice (Generated)

variable {PROP : Type _} [BI PROP] {C : Type _} {V : (C → PROP) → C → PROP}

theorem Lattice.generated_true : Generated V fun _ => iprop(True) :=
  Lattice.pi_top_eq (PROP := PROP) (A := C) ▸ Lattice.generated_top

/-- What is known is valid at the knowledge where every claim is `True`, a generated knowledge: a
proof of a claim is also given where the claims of the knowledge say nothing. -/
theorem Lattice.known_elim_true (c : C) : Lattice.known V c ⊢ V (fun _ => iprop(True)) c :=
  Lattice.generated_true.known_le_apply c

/-- Coinduction along a map of claims: how a library proves its claims inside any type of claims
that has its own as a part. -/
theorem Lattice.known_cofix_map {C' : Type _} (ι : C' → C) {P : C' → PROP}
    (h : ∀ G, Generated V G → (∀ c', P c' ⊢ G (ι c')) → ∀ c', P c' ⊢ V G (ι c')) (c' : C') :
    P c' ⊢ Lattice.known V (ι c') :=
  have hin : ∀ c', P c' ⊢ iprop(∃ c'', ⌜ι c'' = ι c'⌝ ∧ P c'') := fun c' =>
    (and_intro (pure_intro rfl) .rfl).trans
      (exists_intro (Ψ := fun c'' => iprop(⌜ι c'' = ι c'⌝ ∧ P c'')) c')
  (hin c').trans <|
    Lattice.known_coind (x := fun c => iprop(∃ c', ⌜ι c' = c⌝ ∧ P c'))
      (fun G hG hP _ => exists_elim fun c' => pure_elim_left fun e => e ▸
        h G hG (fun c' => (hin c').trans (hP _)) c')
      (ι c')

/-- Introduction: what is valid at every generated knowledge is known. -/
theorem Lattice.known_intro {P : PROP} {c : C} (h : ∀ G, Generated V G → P ⊢ V G c) :
    P ⊢ Lattice.known V c :=
  Lattice.known_cofix_map (C' := Unit) (fun _ => c) (P := fun _ => P) (fun G hG _ _ => h G hG) ()

theorem Lattice.known_cofix {P : PROP} {c : C} (h : ∀ G, Generated V G → (P ⊢ G c) → P ⊢ V G c) :
    P ⊢ Lattice.known V c :=
  Lattice.known_cofix_map (C' := Unit) (fun _ => c) (P := fun _ => P)
    (fun G hG hP _ => h G hG (hP ())) ()

theorem Lattice.known_equiv_forall (c : C) :
    Lattice.known V c ⊣⊢ iprop(∀ G, ⌜Generated V G⌝ → V G c) :=
  ⟨forall_intro fun _ => imp_intro <| pure_elim_right fun hG => hG.known_le_apply c,
    Lattice.known_intro fun G hG => (forall_elim G).trans (pure_imp_elim hG)⟩

end NoStepIndex

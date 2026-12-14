import NoStepIndex.Model.Knowledge.Knowledge

/-! # Consistent knowledge, in the logic

Consistent knowledge (`Model/Knowledge/Knowledge.lean`) on the lattice of families of
propositions (`docs/consistent-knowledge.md`, §2.1). A *knowledge* is a family `G : C → PROP`
over a type `C` of claims, and `V G c` says that the claim `c` is *valid at* `G`. Nothing is
asked of `V`: it may use `G` on both sides of a wand, as a weakest precondition uses the decoder
of world satisfaction, so the equation `G c ⊣⊢ V G c` need not have a solution
(`no_negative_fixpoint`, `Examples/Model/Limits/NegativeFixpoint.lean`).

The families form a complete lattice ordered by pointwise entailment. So what is known is
`Lattice.known V`, the global knowledges are the knowledges that `V` generates (`Generated V G`),
and the rules of the lattice are the rules in the logic, at each claim: a global knowledge
contains what is known (`Lattice.Generated.known_le`), what is known is valid at it
(`Lattice.Generated.known_le_apply`), it is consistent (`Lattice.known_consistent`), coinduction
(`Lattice.known_coind`) and induction on the generation (`Lattice.Generated.mem`). This file has
the rules that say more in the logic:

* *introduction*, `known_intro`: a proposition that entails `V G c` at every global knowledge `G`
  entails `Lattice.known V c`. A proof of a claim is parametric in the knowledge. With
  elimination, what is known is what is valid at every global knowledge (`known_iff`).
* coinduction for one claim (`known_fix`), and along a map of claims (`known_coind_map`), which
  is how a library proves its claims inside a larger type of claims;
* what is known is valid at the knowledge where every claim is `True` (`known_elim_true`). -/

namespace NoStepIndex
open Iris BI

export Lattice (Generated)

variable {PROP : Type _} [BI PROP] {C : Type _} {V : (C → PROP) → C → PROP}

/-- What is known is valid at the knowledge where every claim is `True`: it is a global knowledge,
the meet of nothing (`Lattice.generated_top`). So a proof of a claim, given at every global
knowledge, is also given at that one, where the claims of the knowledge say nothing. -/
theorem known_elim_true (c : C) : Lattice.known V c ⊢ V (fun _ => iprop(True)) c :=
  (Lattice.pi_top_eq (PROP := PROP) (A := C) ▸ Lattice.generated_top :
    Generated V fun _ => iprop(True)).known_le_apply c

/-- **Coinduction along a map of claims**: a family over `C'` whose claims, read in `C` along `ι`,
are valid at every global knowledge that contains the family. A library proves its claims in
this form, inside any type of claims that has its own as a part. -/
theorem known_coind_map {C' : Type _} (ι : C' → C) {X : C' → PROP}
    (h : ∀ G, Generated V G → (∀ c', X c' ⊢ G (ι c')) → ∀ c', X c' ⊢ V G (ι c')) (c' : C') :
    X c' ⊢ Lattice.known V (ι c') :=
  have hin : ∀ c', X c' ⊢ iprop(∃ c'', ⌜ι c'' = ι c'⌝ ∧ X c'') := fun c' =>
    (and_intro (pure_intro rfl) .rfl).trans
      (exists_intro (Ψ := fun c'' => iprop(⌜ι c'' = ι c'⌝ ∧ X c'')) c')
  (hin c').trans <|
    Lattice.known_coind (x := fun c => iprop(∃ c', ⌜ι c' = c⌝ ∧ X c'))
      (fun G hG hX _ => exists_elim fun c' => pure_elim_left fun e => e ▸
        h G hG (fun c' => (hin c').trans (hX _)) c')
      (ι c')

/-- **Introduction.** What is valid at every global knowledge is known. -/
theorem known_intro {P : PROP} {c : C} (h : ∀ G, Generated V G → P ⊢ V G c) :
    P ⊢ Lattice.known V c :=
  known_coind_map (C' := Unit) (fun _ => c) (X := fun _ => P) (fun G hG _ _ => h G hG) ()

/-- **Coinduction for one claim**: a proposition entails a claim if it entails its validity at
every global knowledge of which it entails that claim. -/
theorem known_fix {P : PROP} {c : C} (h : ∀ G, Generated V G → (P ⊢ G c) → P ⊢ V G c) :
    P ⊢ Lattice.known V c :=
  known_coind_map (C' := Unit) (fun _ => c) (X := fun _ => P) (fun G hG hX _ => h G hG (hX ())) ()

/-- What is known is what is valid at every global knowledge. -/
theorem known_iff (c : C) : Lattice.known V c ⊣⊢ iprop(∀ G, ⌜Generated V G⌝ → V G c) :=
  ⟨forall_intro fun _ => imp_intro <| pure_elim_right fun hG => hG.known_le_apply c,
    known_intro fun G hG => (forall_elim G).trans (pure_imp_elim hG)⟩

end NoStepIndex

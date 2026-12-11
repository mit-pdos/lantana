import NoStepIndex.Core.Fixpoint.BIFix
import NoStepIndex.Lib.Knowledge.Knowledge

/-! # Consistent knowledge, in the logic

`NoStepIndex/Lib/Knowledge/Knowledge.lean` on the lattice of families of propositions, with its laws
stated as entailments (`docs/consistent-knowledge.md`, §2).

A *knowledge* is a family `G : C → PROP` over a type `C` of claims, and `V G c` says that the
claim `c` is *valid at* `G`. Nothing is asked of `V`: it may use `G` on both sides of a wand, as
a weakest precondition uses the decoder of world satisfaction, so the equation `G c ⊣⊢ V G c`
need not have a solution (`no_negative_fixpoint`,
`NoStepIndex/Examples/Basics/NegativeFixpoint.lean`).

`known V` is what is known for `V` among the knowledges that `V` generates
(`Lattice.Generated`: the least class closed under `V` and under meets). They are the *global
knowledges*: each of them contains what is known (`Generated.le`), and what is known is one of
them (`generated_known`). There are two rules and they are converse to each other
(`known_iff`):

* *elimination*, `Generated.known_elim : known V c ⊢ V G c` at every global knowledge `G`; in
  particular at `known V`: what is known is consistent, with no hypothesis (`known_elim`);
* *introduction*, `known_intro`: a proposition that entails `V G c` at every global knowledge
  `G` entails `known V c`. A proof of a claim is parametric in the knowledge.

Coinduction proves a family of claims together, each of them at the global knowledges that
contain the family (`known_coind`; for one claim, `known_fix`; along a map of claims,
`known_coind_map`, which is how a library proves its claims inside a larger type of claims).
Only the inclusion `known ≤ V known` holds in general (`Lattice.exists_gfp_env_ne`); it is an
equivalence where `V` is monotone on the global knowledges (`known_exact`), and `known` is the
greatest fixed point of a monotone `V` (`known_eq_gfp`).

What a proof of a claim knows of the knowledge `G` it is proved against is that it is generated:
it contains what is known, and it has every property that `V` and meets preserve
(`generated_mem`: induction on the generation). In the tower such a property is that the
knowledge fits at a rank (`NoStepIndex/Lib/Knowledge/ClaimsTower.lean`). The generated class is the
least class of admissible knowledges that is closed under `V` and meets, and its knowledge is the
greatest (`le_known`): nothing is gained from another choice, so the logic has no parameter for
it. -/

namespace NoStepIndex
open Iris BI

export Lattice (Generated)

variable {PROP : Type _} [BI PROP] {C : Type _}

/-- What is known for the validity `V`: the greatest knowledge whose claims are valid at every
knowledge above it that `V` generates (`Lattice.known` on the lattice of families of
propositions, among `Lattice.Generated V`). -/
def known (V : (C → PROP) → C → PROP) : C → PROP := Lattice.known (Generated V) V

variable {V : (C → PROP) → C → PROP} {G : C → PROP}

/-- A global knowledge contains what is known. -/
theorem Lattice.Generated.le (h : Generated V G) (c : C) : NoStepIndex.known V c ⊢ G c :=
  h.known_le c

/-- **Elimination.** What is known is valid at every global knowledge. -/
theorem Lattice.Generated.known_elim (h : Generated V G) (c : C) :
    NoStepIndex.known V c ⊢ V G c :=
  h.known_le_apply c

/-- What is known is a global knowledge: the least one. -/
theorem generated_known : Generated V (known V) := Lattice.generated_known

/-- **What is known is consistent**: its claims are valid at it. -/
theorem known_elim (c : C) : known V c ⊢ V (known V) c := generated_known.known_elim c

/-- **Induction on the generation.** A global knowledge has every property that meets of
families and `V` preserve. -/
theorem generated_mem {S : (C → PROP) → Prop}
    (hS : ∀ s : (C → PROP) → Prop, (∀ X, s X → S X) → S (Lattice.sInf s))
    (hV : ∀ G, S G → S (V G)) (h : Generated V G) : S G :=
  h.mem hS hV

/-- **Coinduction.** A family `X` of claims is known if each of them is valid at every global
knowledge that contains `X`: the proof of a claim uses the claims of `X`, its own included, as
claims of the knowledge it is proved against. -/
theorem known_coind {X : C → PROP}
    (h : ∀ G, Generated V G → (∀ c, X c ⊢ G c) → ∀ c, X c ⊢ V G c) (c : C) : X c ⊢ known V c :=
  Lattice.known_coind (x := X) (fun G hG hX => h G hG.adm hX) c

/-- Coinduction along a map of claims: a family over `C'` whose claims, read in `C` along `ι`,
are valid at every global knowledge that contains the family. A library proves its claims in
this form, inside any type of claims that has its own as a part. -/
theorem known_coind_map {C' : Type _} (ι : C' → C) {X : C' → PROP}
    (h : ∀ G, Generated V G → (∀ c', X c' ⊢ G (ι c')) → ∀ c', X c' ⊢ V G (ι c')) (c' : C') :
    X c' ⊢ known V (ι c') :=
  have hin : ∀ c', X c' ⊢ iprop(∃ c'', ⌜ι c'' = ι c'⌝ ∧ X c'') := fun c' =>
    (and_intro (pure_intro rfl) .rfl).trans
      (exists_intro (Ψ := fun c'' => iprop(⌜ι c'' = ι c'⌝ ∧ X c'')) c')
  (hin c').trans <|
    known_coind (X := fun c => iprop(∃ c', ⌜ι c' = c⌝ ∧ X c'))
      (fun G hG hX _ => exists_elim fun c' => pure_elim_left fun e => e ▸
        h G hG (fun c' => (hin c').trans (hX _)) c')
      (ι c')

/-- **Introduction.** What is valid at every global knowledge is known. -/
theorem known_intro {P : PROP} {c : C} (h : ∀ G, Generated V G → P ⊢ V G c) : P ⊢ known V c :=
  known_coind_map (C' := Unit) (fun _ => c) (X := fun _ => P) (fun G hG _ _ => h G hG) ()

/-- Coinduction for one claim: a proposition entails a claim if it entails its validity at every
global knowledge of which it entails that claim. -/
theorem known_fix {P : PROP} {c : C} (h : ∀ G, Generated V G → (P ⊢ G c) → P ⊢ V G c) :
    P ⊢ known V c :=
  known_coind_map (C' := Unit) (fun _ => c) (X := fun _ => P) (fun G hG hX _ => h G hG (hX ())) ()

/-- What is known is what is valid at every global knowledge. -/
theorem known_iff (c : C) : known V c ⊣⊢ iprop(∀ G, ⌜Generated V G⌝ → V G c) :=
  ⟨forall_intro fun _ => imp_intro <| pure_elim_right fun hG => hG.known_elim c,
    known_intro fun G hG => (forall_elim G).trans (pure_imp_elim hG)⟩

/-- Where `V` is monotone on the global knowledges, what is known is a fixed point. -/
theorem known_exact (hV : ∀ G, Generated V G → ∀ c, V (known V) c ⊢ V G c) (c : C) :
    known V c ⊣⊢ V (known V) c :=
  ⟨known_elim c, known_intro fun G hG => hV G hG c⟩

/-- For a monotone validity, what is known is the greatest fixed point. -/
theorem known_eq_gfp (hV : Mono V) : known V = gfp V := by
  rw [known, Lattice.known_generated_eq_gfp hV, gfp_eq_lattice_gfp]

/-- **Nothing is gained from another class of admissible knowledges.** What is known among a
class that is closed under meets of families and under `V` is known. -/
theorem le_known {adm : (C → PROP) → Prop}
    (hS : ∀ s : (C → PROP) → Prop, (∀ X, s X → adm X) → adm (Lattice.sInf s))
    (hV : ∀ G, adm G → adm (V G)) (c : C) : Lattice.known adm V c ⊢ known V c :=
  Lattice.known_le_known_generated hS hV c

end NoStepIndex

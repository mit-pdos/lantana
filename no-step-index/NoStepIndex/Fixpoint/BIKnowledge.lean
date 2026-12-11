import NoStepIndex.Fixpoint.BIFix
import NoStepIndex.Fixpoint.Knowledge

/-! # Consistent knowledge, in the logic

`NoStepIndex/Fixpoint/Knowledge.lean` on the lattice of families of propositions, with its laws
stated as entailments (`docs/consistent-knowledge.md`, §2).

A *knowledge* is a family `G : C → PROP` over a type `C` of claims, and `V G c` says that the
claim `c` is *valid at* `G`. Nothing is asked of `V`: it may use `G` on both sides of a wand, as
a weakest precondition uses the decoder of world satisfaction, so the equation `G c ⊣⊢ V G c`
need not have a solution (`no_negative_fixpoint`,
`NoStepIndex/Examples/Basics/NegativeFixpoint.lean`).

`known adm V` is what is known for `V` among the admissible knowledges `adm`
(`Lattice.known`). A *global knowledge* (`Global adm V G`, `Lattice.Global`) is an admissible
knowledge above it. There are two rules and they are converse to each other (`known_iff`):

* *elimination*, `Global.known_elim : known adm V c ⊢ V G c` at every global knowledge `G`; if
  `known adm V` is admissible it is a global knowledge (`Global.self`), so it is consistent
  (`known_elim`);
* *introduction*, `known_intro`: a proposition that entails `V G c` at every global knowledge
  `G` entails `known adm V c`. A proof of a claim is parametric in the knowledge.

Coinduction proves a family of claims together, each of them at the global knowledges that
contain the family (`known_coind`; along a map of claims, `known_coind_map`, which is how a
library proves its claims inside a larger type of claims). Only the inclusion
`known ≤ V known` holds in general (`Lattice.exists_gfp_env_ne`); it is an equivalence where
`V` is monotone on the global knowledges (`known_exact`), and `known` is the greatest fixed
point of a monotone `V` (`known_eq_gfp`).

The class `adm` is the interface between the two sides. A proof of a claim knows of the knowledge
`G` it is proved against only that it is global, so the more `adm` says the more can be proved;
`adm` must hold of `known adm V` for its claims to be used at it. In the tower it says that the
knowledge fits at a rank (`NoStepIndex/Tower/Claims.lean`). -/

namespace NoStepIndex
open Iris BI

export Lattice (Global)

variable {PROP : Type _} [BI PROP] {C : Type _}

/-- What is known for the validity `V` among the admissible knowledges `adm`: the greatest
knowledge whose claims are valid at every admissible knowledge above it (`Lattice.known` on the
lattice of families of propositions). -/
def known (adm : (C → PROP) → Prop) (V : (C → PROP) → C → PROP) : C → PROP := Lattice.known adm V

variable {adm : (C → PROP) → Prop} {V : (C → PROP) → C → PROP} {G : C → PROP}

/-- A global knowledge contains what is known. -/
theorem Lattice.Global.le (h : Global adm V G) (c : C) : known adm V c ⊢ G c := h.known_le c

/-- An admissible knowledge above what is known is a global knowledge. -/
theorem Global.of_le (hG : adm G) (h : ∀ c, known adm V c ⊢ G c) : Global adm V G := ⟨hG, h⟩

/-- **Elimination.** What is known is valid at every global knowledge. -/
theorem Lattice.Global.known_elim (h : Global adm V G) (c : C) : known adm V c ⊢ V G c :=
  h.known_le_apply c

/-- If what is known is admissible, it is a global knowledge. -/
theorem Global.self (h : adm (known adm V)) : Global adm V (known adm V) := Lattice.Global.self h

/-- If what is known is admissible, its claims are valid at it: it is consistent. -/
theorem known_elim (h : adm (known adm V)) (c : C) : known adm V c ⊢ V (known adm V) c :=
  (Global.self h).known_elim c

/-- **Coinduction.** A family `X` of claims is known if each of them is valid at every global
knowledge that contains `X`: the proof of a claim uses the claims of `X`, its own included, as
claims of the knowledge it is proved against. -/
theorem known_coind {X : C → PROP}
    (h : ∀ G, Global adm V G → (∀ c, X c ⊢ G c) → ∀ c, X c ⊢ V G c) (c : C) :
    X c ⊢ known adm V c :=
  Lattice.known_coind (x := X) (fun G hG hX => h G hG hX) c

/-- Coinduction along a map of claims: a family over `C'` whose claims, read in `C` along `ι`,
are valid at every global knowledge that contains the family. A library proves its claims in
this form, inside any type of claims that has its own as a part. -/
theorem known_coind_map {C' : Type _} (ι : C' → C) {X : C' → PROP}
    (h : ∀ G, Global adm V G → (∀ c', X c' ⊢ G (ι c')) → ∀ c', X c' ⊢ V G (ι c')) (c' : C') :
    X c' ⊢ known adm V (ι c') :=
  have hin : ∀ c', X c' ⊢ iprop(∃ c'', ⌜ι c'' = ι c'⌝ ∧ X c'') := fun c' =>
    (and_intro (pure_intro rfl) .rfl).trans
      (exists_intro (Ψ := fun c'' => iprop(⌜ι c'' = ι c'⌝ ∧ X c'')) c')
  (hin c').trans <|
    known_coind (X := fun c => iprop(∃ c', ⌜ι c' = c⌝ ∧ X c'))
      (fun G hG hX _ => exists_elim fun c' => pure_elim_left fun e => e ▸
        h G hG (fun c' => (hin c').trans (hX _)) c')
      (ι c')

/-- **Introduction.** What is valid at every global knowledge is known. -/
theorem known_intro {P : PROP} {c : C} (h : ∀ G, Global adm V G → P ⊢ V G c) :
    P ⊢ known adm V c :=
  known_coind_map (C' := Unit) (fun _ => c) (X := fun _ => P) (fun G hG _ _ => h G hG) ()

/-- What is known is what is valid at every global knowledge. -/
theorem known_iff (c : C) : known adm V c ⊣⊢ iprop(∀ G, ⌜Global adm V G⌝ → V G c) :=
  ⟨forall_intro fun _ => imp_intro <| pure_elim_right fun hG => hG.known_elim c,
    known_intro fun G hG => (forall_elim G).trans (pure_imp_elim hG)⟩

/-- Where `V` is monotone on the global knowledges, what is known is a fixed point. -/
theorem known_exact (hA : adm (known adm V))
    (hV : ∀ G, Global adm V G → ∀ c, V (known adm V) c ⊢ V G c) (c : C) :
    known adm V c ⊣⊢ V (known adm V) c :=
  ⟨known_elim hA c, known_intro fun G hG => hV G hG c⟩

/-- For a monotone validity with every knowledge admissible, what is known is the greatest
fixed point. -/
theorem known_eq_gfp (hV : Mono V) : known (fun _ => True) V = gfp V := by
  rw [known, Lattice.known_eq_gfp hV, gfp_eq_lattice_gfp]

/-- What is known grows when fewer knowledges are admissible and validity is weaker. -/
theorem known_mono {adm' : (C → PROP) → Prop} {V' : (C → PROP) → C → PROP}
    (hA : ∀ G, adm' G → adm G) (hV : ∀ G, adm' G → ∀ c, V G c ⊢ V' G c) (c : C) :
    known adm V c ⊢ known adm' V' c :=
  Lattice.known_mono hA hV c

/-- What is known has every property that is closed under meets of families and that `V` has at
the admissible knowledges. -/
theorem known_mem {S : (C → PROP) → Prop}
    (hS : ∀ s : (C → PROP) → Prop, (∀ X, s X → S X) → S (Lattice.sInf s))
    (hV : ∀ G, adm G → S (V G)) : S (known adm V) :=
  Lattice.known_mem hS hV

end NoStepIndex

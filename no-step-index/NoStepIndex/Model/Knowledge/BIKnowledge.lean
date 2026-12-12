module

public import NoStepIndex.Model.Order.BIFix
public import NoStepIndex.Model.Knowledge.Cut
public import NoStepIndex.Model.Knowledge.Robust

/-! # Consistent knowledge, in the logic

`NoStepIndex/Model/Knowledge/Knowledge.lean` and `NoStepIndex/Model/Knowledge/Cut.lean` on the
lattice of families of propositions, with their laws stated as entailments
(`docs/consistent-knowledge.md`, §2.1).

A *knowledge* is a family `G : C → PROP` over a type `C` of claims, and `V G c` says that the
claim `c` is *valid at* `G`. Nothing is asked of `V`: it may use `G` on both sides of a wand, as
a weakest precondition uses the decoder of world satisfaction, so the equation `G c ⊣⊢ V G c`
need not have a solution (`no_negative_fixpoint`,
`NoStepIndex/Examples/Model/Basics/NegativeFixpoint.lean`).

`known V`, what is known for `V` in the open world, is the meet of the knowledges that `V`
generates (`Lattice.known`; `Lattice.Generated`: the least class closed under `V` and under
meets). They are the *global knowledges*: each of them contains what is known
(`Generated.le`), and what is known is one of them (`generated_known`). There are two rules and
they are converse to each other (`known_iff`):

* *elimination*, `Generated.known_elim : known V c ⊢ V G c` at every global knowledge `G`; in
  particular at `known V`: what is known is consistent, with no hypothesis (`known_elim`); and at
  the knowledge where every claim is `True`, the meet of nothing (`known_elim_true`);
* *introduction*, `known_intro`: a proposition that entails `V G c` at every global knowledge
  `G` entails `known V c`. A proof of a claim is parametric in the knowledge.

Coinduction proves a family of claims together, each of them at the global knowledges that
contain the family (`known_coind`; for one claim, `known_fix`; along a map of claims,
`known_coind_map`, which is how a library proves its claims inside a larger type of claims).
Only the inclusion `known ≤ V known` holds in general, since `V` need not have a fixed point; it
is an equivalence where `V` is monotone on the global knowledges (`known_exact`). For a monotone
`V`, `known` is the greatest fixed point (`known_eq_gfp`,
`NoStepIndex/Model/Regimes/BIMonotone.lean`).

What a proof of a claim knows of the knowledge `G` it is proved against is that it is generated:
it contains what is known, and it has every property that `V` and meets preserve
(`generated_mem`: induction on the generation). In the tower such a property is that the
knowledge fits at a rank (`NoStepIndex/Model/Combined/Support.lean`). What is known among any
class of admissible knowledges that is closed under `V` and under meets (`Lattice.knownAmong`,
`NoStepIndex/Model/Knowledge/Robust.lean`) is known (`le_known`): nothing is gained from another
choice of the class, so the logic has no parameter for it.

`knownAt u V` is what is known for `V` in the world closed at the cut `u` (`Lattice.knownAt`). Its
rules are those of Theorem 2 of the note (§1.3): it is in the cut (`knownAt_le`); it is
consistent, so its claims unfold (`knownAt_elim`); a family inside the cut is known if each of its
claims is valid at every global knowledge of the closed world that contains the family, read below
the cut (`knownAt_coind`); a consistent knowledge is what is known in the world closed at itself
(`knownAt_self`); the open world is `known` (`knownAt_top`); and it unfolds exactly as soon as its
validity entails it (`knownAt_exact`). Storage at a rank, the rule that needs the tower, is
`fits_knownAt` (`NoStepIndex/Model/Combined/Support.lean`); what it is for a monotone validity,
`NoStepIndex/Model/Regimes/BIMonotone.lean`. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI

export Lattice (Generated)

variable {PROP : Type _} [BI PROP] {C : Type _}

/-- What is known for the validity `V`: the meet of the knowledges that `V` generates
(`Lattice.known` on the lattice of families of propositions). -/
def known (V : (C → PROP) → C → PROP) : C → PROP := Lattice.known V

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

/-- What is known is valid at the knowledge where every claim is `True`: it is a global knowledge,
the meet of nothing (`Lattice.generated_top`). So a proof of a claim, given at every global
knowledge, is also given at that one, where the claims of the knowledge say nothing. -/
theorem known_elim_true (c : C) : known V c ⊢ V (fun _ => iprop(True)) c :=
  (Lattice.pi_top_eq (PROP := PROP) (A := C) ▸ Lattice.generated_top :
    Generated V fun _ => iprop(True)).known_elim c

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
  Lattice.known_coind (x := X) h c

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

/-- **Nothing is gained from another class of admissible knowledges.** What is known among a
class that is closed under meets of families and under `V` (`Lattice.knownAmong`) is known. -/
theorem le_known {adm : (C → PROP) → Prop}
    (hS : ∀ s : (C → PROP) → Prop, (∀ X, s X → adm X) → adm (Lattice.sInf s))
    (hV : ∀ G, adm G → adm (V G)) (c : C) : Lattice.knownAmong adm V c ⊢ known V c :=
  Lattice.knownAmong_le_known hS hV c

end NoStepIndex

namespace NoStepIndex
open Iris BI

variable {PROP : Type _} [BI PROP] {C : Type _}

/-- What is known for the validity `V` in the world closed at the cut `u`
(`Lattice.knownAt` on the lattice of families of propositions). -/
def knownAt (u : C → PROP) (V : (C → PROP) → C → PROP) : C → PROP := Lattice.knownAt u V

variable {u : C → PROP} {V : (C → PROP) → C → PROP}

/-- What is known in the world closed at `u` is in `u`. -/
theorem knownAt_le (c : C) : knownAt u V c ⊢ u c :=
  (Lattice.knownAt_le : Lattice.knownAt u V ≤ u) c

/-- **Elimination.** What is known in a closed world is consistent for `V`: its claims are
valid at it. -/
theorem knownAt_elim (c : C) : knownAt u V c ⊢ V (knownAt u V) c :=
  (Lattice.knownAt_consistent : Lattice.knownAt u V ≤ V (Lattice.knownAt u V)) c

/-- **Coinduction.** A family `X` of claims inside the cut is known in the closed world if
each of them is valid at every global knowledge of the closed world that contains `X`. -/
theorem knownAt_coind {X : C → PROP} (hu : ∀ c, X c ⊢ u c)
    (h : ∀ G, Generated (Lattice.cutAt u V) G → (∀ c, X c ⊢ G c) →
      ∀ c, X c ⊢ V (fun c => iprop(G c ∧ u c)) c) (c : C) : X c ⊢ knownAt u V c :=
  Lattice.le_knownAt (x := X) hu
    (fun G hG hX => by rw [Lattice.pi_inf_eq]; exact h G hG hX) c

/-- **Completeness.** A consistent knowledge is what is known in the world closed at it. -/
theorem knownAt_self {X : C → PROP} (h : ∀ c, X c ⊢ V X c) : knownAt X V = X :=
  Lattice.knownAt_self h

/-- What is known is what is known in the open world. -/
theorem knownAt_top : knownAt (⊤ : C → PROP) V = known V := Lattice.knownAt_top

/-- **Exactness.** What is known in a closed world unfolds exactly as soon as its validity
entails it. -/
theorem knownAt_exact (h : ∀ c, V (knownAt u V) c ⊢ knownAt u V c) (c : C) :
    knownAt u V c ⊣⊢ V (knownAt u V) c :=
  ⟨knownAt_elim c, h c⟩

end NoStepIndex

end

import NoStepIndex.Fixpoint.BIFix

/-! # Robust validity: a parameter in place of a recursive occurrence of mixed variance

A *knowledge* is a family `G : C → PROP` over a type `C` of claims, and `V G c` says that the
claim `c` is *valid at* `G`. Nothing is asked of `V`: it may use `G` on both sides of a wand, as
a weakest precondition uses the decoder of world satisfaction, so the equation `G c ⊣⊢ V G c`
need not have a solution (`no_negative_fixpoint`,
`NoStepIndex/Examples/Basics/NegativeFixpoint.lean`), and `V` has no fixed point to take.

The construction of Hur, Dreyer, Neis and Vafeiadis ("The marriage of bisimulations and Kripke
logical relations", POPL 2012, §§3–4 and §9; "A logical step forward in parametric
bisimulations", 2014, §3) does not solve that equation. It asks for the one inclusion that
soundness uses, `G c ⊢ V G c` (a knowledge that is *consistent*), and makes it compose by
asking it of every larger knowledge: `robust adm V X c` is the validity of `c` at every
admissible knowledge above `X`,

    robust adm V X c  =  ∀ G, ⌜adm G ∧ X ≤ G⌝ → V G c.

It is monotone in `X` whatever `V` is (`robust_mono`), since a larger `X` leaves fewer knowledges
to quantify over: it is the monotone envelope of `V` (`Lattice.env`,
`NoStepIndex/Fixpoint/Lattice.lean`, `docs/positive-recursion-and-wp-inside-invariants.md` §5),
relative to a class `adm` of admissible knowledges and stated in the logic. So it has a greatest
fixed point `robustGfp adm V`, the greatest knowledge whose claims are robustly valid:

* it unfolds (`robustGfp_unfold`);
* *use*: if it is admissible, its claims are valid at it (`robustGfp_elim`), and they are valid
  at every admissible knowledge above it (`robustGfp_elim_of_le`);
* *introduction*: a claim that is valid at every admissible knowledge above it is in it
  (`robustGfp_intro`); a family of claims, each valid at every admissible knowledge above the
  family and it, is in it (`robustGfp_coind`: the proof of a claim may use the claims of the
  family, its own included, as claims of the knowledge it is proved against).

What is given up is the other inclusion: a claim that is valid at `robustGfp adm V` only need not
be in it (`Lattice.exists_gfp_env_ne`). If `V` is monotone on the admissible knowledges nothing is
given up (`robust_eq_of_mono`).

The class `adm` is the interface between the two sides. A proof of a claim knows of the knowledge
`G` it is proved against only that it is admissible and above the fixed point, so the more `adm`
says the more can be proved; `adm` must hold of the fixed point itself for the claims to be used
(`robustGfp_elim`). In the tower it says that the knowledge fits at a rank. -/

namespace NoStepIndex
open Iris BI

variable {PROP : Type _} [BI PROP] {C : Type _}

/-- The robust form of the validity `V`: the claim `c` is valid at every admissible knowledge
above `X`. -/
def robust (adm : (C → PROP) → Prop) (V : (C → PROP) → C → PROP) (X : C → PROP) (c : C) : PROP :=
  iprop(∀ G : C → PROP, ⌜adm G ∧ ∀ c, X c ⊢ G c⌝ → V G c)

variable {adm : (C → PROP) → Prop} {V : (C → PROP) → C → PROP}

/-- The robust form is monotone in the knowledge, whatever `V` is. -/
theorem robust_mono (adm : (C → PROP) → Prop) (V : (C → PROP) → C → PROP) :
    Mono (robust adm V) := fun _ _ hXY _ =>
  forall_mono fun _ => imp_mono (pure_mono fun h => ⟨h.1, fun c => (hXY c).trans (h.2 c)⟩) .rfl

/-- The robust form at `X` gives validity at every admissible knowledge above `X`. -/
theorem robust_elim {X G : C → PROP} (hG : adm G) (hX : ∀ c, X c ⊢ G c) (c : C) :
    robust adm V X c ⊢ V G c :=
  (forall_elim G).trans (pure_imp_elim ⟨hG, hX⟩)

/-- The robust form at `X` holds of what is valid at every admissible knowledge above `X`. -/
theorem robust_intro {P : PROP} {X : C → PROP} {c : C}
    (h : ∀ G, adm G → (∀ c, X c ⊢ G c) → P ⊢ V G c) : P ⊢ robust adm V X c :=
  forall_intro fun G => imp_intro <| pure_elim_right fun hG => h G hG.1 hG.2

/-- Where `V` is monotone on the admissible knowledges, the robust form at an admissible
knowledge is `V` itself. -/
theorem robust_eq_of_mono {X : C → PROP} (hX : adm X)
    (hV : ∀ G, adm G → (∀ c, X c ⊢ G c) → ∀ c, V X c ⊢ V G c) (c : C) :
    robust adm V X c ⊣⊢ V X c :=
  ⟨robust_elim hX (fun _ => .rfl) c, robust_intro fun G hG hle => hV G hG hle c⟩

/-- The greatest knowledge whose claims are robustly valid. -/
def robustGfp (adm : (C → PROP) → Prop) (V : (C → PROP) → C → PROP) : C → PROP :=
  gfp (robust adm V)

/-- The greatest robust knowledge unfolds. -/
theorem robustGfp_unfold (c : C) :
    robustGfp adm V c ⊣⊢ robust adm V (robustGfp adm V) c :=
  gfp_unfold (robust_mono adm V) c

/-- The claims of the greatest robust knowledge are valid at every admissible knowledge above
it. -/
theorem robustGfp_elim_of_le {G : C → PROP} (hG : adm G)
    (hle : ∀ c, robustGfp adm V c ⊢ G c) (c : C) : robustGfp adm V c ⊢ V G c :=
  (robustGfp_unfold c).1.trans (robust_elim hG hle c)

/-- **Use.** If the greatest robust knowledge is admissible, its claims are valid at it: it is
consistent. -/
theorem robustGfp_elim (h : adm (robustGfp adm V)) (c : C) :
    robustGfp adm V c ⊢ V (robustGfp adm V) c :=
  robustGfp_elim_of_le h (fun _ => .rfl) c

/-- **Introduction.** A claim that is valid at every admissible knowledge above the greatest
robust knowledge is in it. -/
theorem robustGfp_intro {P : PROP} {c : C}
    (h : ∀ G, adm G → (∀ c, robustGfp adm V c ⊢ G c) → P ⊢ V G c) : P ⊢ robustGfp adm V c :=
  (robust_intro h).trans (robustGfp_unfold c).2

/-- **Coinduction.** A family `X` of claims is in the greatest robust knowledge if each of them
is valid at every admissible knowledge above `X` and above the greatest robust knowledge: the
proof of a claim uses the claims of `X`, its own included, as claims of the knowledge it is
proved against. -/
theorem robustGfp_coind {X : C → PROP}
    (h : ∀ G, adm G → (∀ c, X c ⊢ G c) → (∀ c, robustGfp adm V c ⊢ G c) → ∀ c, X c ⊢ V G c)
    (c : C) : X c ⊢ robustGfp adm V c :=
  gfp_coind_strong (robust_mono adm V)
    (fun c => robust_intro fun G hG hle =>
      h G hG (fun c => or_intro_l.trans (hle c)) (fun c => or_intro_r.trans (hle c)) c) c

/-- Every consistent knowledge that stays consistent under the admissible knowledges above it is
below the greatest robust knowledge. -/
theorem le_robustGfp {X : C → PROP}
    (h : ∀ G, adm G → (∀ c, X c ⊢ G c) → ∀ c, X c ⊢ V G c) (c : C) : X c ⊢ robustGfp adm V c :=
  robustGfp_coind (fun G hG hX _ => h G hG hX) c

end NoStepIndex

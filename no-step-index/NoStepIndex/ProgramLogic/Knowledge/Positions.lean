import NoStepIndex.ProgramLogic.Knowledge.Claims

/-! # Positions of a claim: plain weakest preconditions, and claims under a wand

The rules of a known claim (`ProgramLogic/Knowledge/Claims.lean`) where it occurs
in a proposition: alone (a *positive* position), on the left of a wand (a *negative* position),
or on both sides of one (a *mixed* position). They are rules of any family of claims `A` over
any domain `S`, against any ambient call specification `J`: no syntax of propositions is needed.

* **A plain weakest precondition.** The plain weakest precondition of the claim `c` at the
  knowledge `G` (`A.plain S J G c`) is the weakest precondition of its expression, at its mask
  and at its postcondition at `G`, over the decoder at `G`, against the ambient call
  specification alone: it runs no claim. It unfolds to one step of the judgment against `J`
  (`pwp_unfold`), into plain weakest preconditions, each of which is one against the call
  specification relative to `G` (`gwp_mono_iface`). So it is valid at `G`
  (`Claims.valid_of_plain`): a step is taken before the licence of the knowledge is used, which
  is the guard of validity. A plain weakest precondition at every global knowledge gives a known
  claim (`Claims.known_of_plain`), and so does one over a smaller world that every global world
  extends (`Claims.known_of_subWorld`): a claim proved in a lower world is known in this one.
* **When the two are equivalent.** A known claim gives the plain weakest precondition at what is
  known (`Claims.known_pwp`). Conversely, the plain weakest precondition at what is known gives
  the known claim when the world at what is known is extended by the world at every global
  knowledge and the postcondition at what is known entails the one at every global knowledge
  (`Claims.stable_call`). In general they differ: a global knowledge may hold more than what is
  known, the decoder and the postcondition read the claims they mention at the knowledge, and a
  weakest precondition is neither monotone nor antitone in the decoder.

**The positions.** Write `K := A.known S J` for what is known, `W c := A.plain S J K c` for the
plain weakest precondition at what is known, and `P`, `D`, `F` for any propositions.
*Introducing* a proposition is establishing it, for instance to store it in an invariant;
*eliminating* it is using it, once it is taken out.

| Position | Proposition | Introduction | Elimination |
|---|---|---|---|
| positive | `K c` | `known_intro`, `known_of_plain` | `known_pwp` |
| negative | `K c -∗ P` | a wand: `K c` runs (`known_pwp`) | `negative_elim` |
| mixed | `K a -∗ K b` | `mixed_intro` | `mixed_elim` |

| Rule | Statement |
|---|---|
| `known_intro` | `P ⊢ K c` if `P` gives the validity of `c` at every global knowledge |
| `known_of_plain` | `P ⊢ K c` if `P` gives the plain weakest precondition at every one |
| `known_pwp` | `K c ⊢ W c`: a known claim runs |
| `negative_elim` | `(K c -∗ P) ⊢ (D -∗ P)` if `D ⊢ K c` |
| `mixed_intro` | `F ⊢ K a -∗ K b` if `F ∗ G a` gives the validity of `b` at each global `G` |
| `mixed_elim` | `(K a -∗ K b) ⊢ (D -∗ W b)` if `D ⊢ K a` |

The converse of `known_pwp`, `W c ⊢ K c`, is a *bridge*: it fails in general
(`Examples/ProgramLogic/Formula/PlainNotKnown.lean`). Each rule avoids it. A positive position
is introduced by a plain weakest precondition at every global knowledge, not at what is known
alone. A negative position keeps its input abstract: anything that gives the known claim. A
mixed position is introduced by proving the validity of `b` directly, with `G a` as a claim of
the global knowledge `G` (`Lattice.Generated.known_le`), and eliminated by giving its input, its
output running (`known_pwp`). A whole predicate of the knowledge is moved between `K` and `W` by
replacement (`ProgramLogic/Knowledge/Replacement.lean`), with a bridge at the claims of one
sign. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

namespace Claims

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {C : Type _} (A : Claims PROP Nm K Expr Val C)

/-! ## Plain weakest preconditions -/

/-- The *plain weakest precondition* of the claim `c` at the knowledge `G` over the domain `S`
against the ambient call specification `J`: the weakest precondition of its expression, at its
mask and its postcondition at `G`, over the decoder at `G`, against `J` alone (it runs no
claim). -/
abbrev plain (S : NSet Nm) (J : CallSpec PROP Nm Expr Val) (G : C → PROP) (c : C) : PROP :=
  pwp S (A.dec G) J ⊥ (A.mask c) (A.expr c) (A.post G c)

variable {A} {S : NSet Nm} {J : CallSpec PROP Nm Expr Val} {G : C → PROP} {c : C}

/-- **A plain weakest precondition is valid.** It is one step of the judgment against the ambient
call specification into plain weakest preconditions (`pwp_unfold`), each of which is one against
the call specification relative to the knowledge (`gwp_mono_iface`): a step is taken before the
licence of `G` is used. -/
theorem valid_of_plain : A.plain S J G c ⊢ A.valid S J G c :=
  pwp_unfold.1.trans (wpStep_monotone (fun _ => gwp_mono_iface CallSpec.le_union_right) _)

/-- **Introduction by a plain weakest precondition.** A claim whose plain weakest precondition
holds at every global knowledge is known (`known_intro`, `valid_of_plain`). -/
theorem known_of_plain {P : PROP} (h : ∀ G, A.Global S J G → P ⊢ A.plain S J G c) :
    P ⊢ A.known S J c :=
  known_intro fun G hG => (h G hG).trans valid_of_plain

variable (A) in
/-- **Introduction from a smaller world.** A plain weakest precondition of the expression of `c`
over a smaller world `(S₀, d)`, at a smaller mask and a stronger postcondition, gives the known
claim `c` if every global world extends `(S₀, d)` and the postcondition entails that of `c` at
every global knowledge: the decoders at the global knowledges may disagree on the invariants
outside `S₀`. It is `Claims.valid_of_subWorld` with the first step against `J`. (The family is
explicit, as for `Claims.gwp_run`.) -/
theorem known_of_subWorld {S₀ E : NSet Nm} {d : K → PROP} {Φ : Val → PROP}
    (hw : ∀ G, A.Global S J G → SubWorld S₀ d S (A.dec G))
    (hE : NSet.Subset E (A.mask c))
    (hq : ∀ G, A.Global S J G → ∀ v, Φ v ⊢ A.post G c v) :
    pwp S₀ d J ⊥ E (A.expr c) Φ ⊢ A.known S J c :=
  known_intro fun G hG => pwp_unfold.1.trans <| A.valid_of_subWorld (hw G hG)
    CallSpec.le_union_right CallSpec.le_union_right hE (hq G hG)

/-- **When a plain weakest precondition and a known claim are equivalent.** If every global world
extends the world at what is known, and the postcondition of `c` at what is known entails the
one at every global knowledge, the plain weakest precondition at what is known is the known
claim (`known_of_plain`; conversely `known_pwp`). -/
theorem stable_call
    (hw : ∀ G, A.Global S J G → SubWorld S (A.dec (A.known S J)) S (A.dec G))
    (hq : ∀ G, A.Global S J G → ∀ v, A.post (A.known S J) c v ⊢ A.post G c v) :
    A.plain S J (A.known S J) c ⊣⊢ A.known S J c :=
  ⟨known_of_plain fun G hG => (pwp_mono (hq G hG)).trans
      (pwp_weaken (hw G hG) (CallSpec.le_refl _) (NSet.Subset.refl _)),
    known_pwp⟩

/-! ## A claim in a negative position -/

/-- **Elimination in a negative position.** A proposition that takes a known claim takes anything
that entails it: the input is kept abstract, and no bridge is needed. -/
theorem negative_elim (P : PROP) {D : PROP} (h : D ⊢ A.known S J c) :
    (A.known S J c -∗ P) ⊢ (D -∗ P) :=
  wand_mono_left h

/-! ## A claim in a mixed position -/

/-- **Introduction in a mixed position.** `F` gives a wand from the known claim `a` to the known
claim `b` if, at every global knowledge `G`, `F` with `G a` gives the validity of `b` at `G`:
the input is a claim of `G` (`Lattice.Generated.known_le`), and `b` is introduced as a known claim
(`known_intro`). No plain weakest precondition of `b` is needed. -/
theorem mixed_intro {a b : C} {F : PROP}
    (h : ∀ G, A.Global S J G → F ∗ G a ⊢ A.valid S J G b) :
    F ⊢ A.known S J a -∗ A.known S J b :=
  wand_intro <| known_intro fun G hG => (sep_mono_right (hG.known_le a)).trans (h G hG)

/-- **Elimination in a mixed position.** A wand between known claims, given anything that entails
its input, gives the plain weakest precondition of its output at what is known (`known_pwp`). -/
theorem mixed_elim {a b : C} {D : PROP} (h : D ⊢ A.known S J a) :
    (A.known S J a -∗ A.known S J b) ⊢ (D -∗ A.plain S J (A.known S J) b) :=
  (wand_mono_left h).trans (wand_mono_right known_pwp)

end Claims

end NoStepIndex

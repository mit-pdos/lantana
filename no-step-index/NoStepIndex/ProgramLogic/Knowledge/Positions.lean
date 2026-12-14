import NoStepIndex.ProgramLogic.Knowledge.Claims

/-! # Positions of a claim: plain weakest preconditions, and claims under a wand

The rules of a known claim (`ProgramLogic/Knowledge/Claims.lean`) where it occurs
in a proposition: alone (a *positive* position), on the left of a wand (a *negative* position),
or on both sides of one (a *mixed* position). They are rules of any family of claims `A` over
any domain `S`: no syntax of propositions is needed. They are stated against the empty interface
where a plain weakest precondition occurs, and against any ambient interface `J` otherwise.

* **A plain weakest precondition.** The plain weakest precondition of the claim `c` at the
  knowledge `G` (`A.plain S G c`) is the weakest precondition of its expression, at its mask and
  at its postcondition at `G`, over the decoder at `G`, against the empty interface: it may run
  no claim. It unfolds to one move of the program (`pwp_empty_fp`): the expression returns, or
  takes a step into plain weakest preconditions, and a plain weakest precondition is one against
  every interface, the licence of `G` included (`gwp_of_empty`). So it is valid at `G`
  (`Claims.valid_of_plain`): a real step is taken before the licence of the knowledge is used,
  which is the guard of validity. A plain weakest precondition at every global knowledge gives a
  known claim (`Claims.known_of_plain`), and so does one over a smaller world that every global
  world extends (`Claims.known_of_subWorld`): a claim proved in a lower world is known in this
  one.
* **When the two are equivalent.** A known claim is a plain weakest precondition at what is
  known (`Claims.known_pwp`). Conversely, the plain weakest precondition at what is known gives
  the known claim when the world at what is known is extended by the world at every global
  knowledge and the postcondition at what is known entails the one at every global knowledge
  (`Claims.stable_call`), in particular when decoder and postcondition are the same at every
  global knowledge (`Claims.fixed_call`). In general they differ: a global knowledge may hold
  more than what is known, the decoder and the postcondition read the claims they mention at the
  knowledge, and a weakest precondition is neither monotone nor antitone in the decoder.
* **Consequence.** A known claim gives the known claim about the same expression at the same
  mask whose postcondition is weaker at every global knowledge (`Claims.known_consequence`): its
  validity at each global knowledge is weakened there. The postconditions are compared at every
  global knowledge, not at what is known alone, since a postcondition may read claims at the
  knowledge (`Examples/ProgramLogic/Formula/Decorator.lean`, a claim in the postcondition of a
  claim).

**The positions.** Write `K := A.known S J` for what is known, `W c := A.plain S K c` for the
plain weakest precondition at what is known (with `J = ∅`), and `P`, `D`, `F` for any
propositions. *Introducing* a proposition is establishing it, for instance to store it in an
invariant; *eliminating* it is using it, once it is taken out.

| Position | Proposition | Introduction | Elimination |
|---|---|---|---|
| positive | `K c` | `known_intro`, `known_of_plain` | `known_pwp` |
| negative | `K c -∗ P` | `negative_intro` | `negative_elim`, `negative_elim_subWorld` |
| mixed | `K a -∗ K b` | `mixed_intro`, `mixed_intro_plain` | `mixed_elim` |

| Rule | Statement |
|---|---|
| `known_intro` | `P ⊢ K c` if `P` gives the validity of `c` at every global knowledge |
| `known_of_plain` | `P ⊢ K c` if `P` gives the plain weakest precondition at every one |
| `known_pwp` | `K c ⊢ W c` |
| `known_consequence` | `K c ⊢ K c'` if `c'` weakens the postcondition of `c` at every global `G` |
| `negative_intro` | `(W c -∗ P) ⊢ (K c -∗ P)` |
| `negative_elim` | `(K c -∗ P) ⊢ (D -∗ P)` if `D ⊢ K c` |
| `negative_elim_subWorld` | the same, `D` a plain weakest precondition over a smaller world |
| `mixed_intro` | `F ⊢ K a -∗ K b` if `F ∗ G a` gives the validity of `b` at every global `G` |
| `mixed_intro_plain` | `(W a -∗ W b) ⊢ (K a -∗ K b)` if `W b ⊢ K b` |
| `mixed_elim` | `(K a -∗ K b) ⊢ (D -∗ W b)` if `D ⊢ K a` |

A negative position is introduced from a plain weakest precondition for free (the known claim
runs), and a mixed position is eliminated in the same way on its right. The other two directions
need a bridge from a plain weakest precondition to a known claim: on the input of a negative
position the provider of the input gives it (`D ⊢ K c`), and on the output of a mixed position
`mixed_intro` avoids it by proving the validity of `b` directly, with `G a` as a claim of the
global knowledge `G` (`Lattice.Generated.known_le`). -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

namespace Claims

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {C : Type _} (A : Claims PROP Nm K Expr Val C)

/-! ## Plain weakest preconditions -/

/-- The *plain weakest precondition* of the claim `c` at the knowledge `G` over the domain `S`:
the weakest precondition of its expression, at its mask and its postcondition at `G`, over the
decoder at `G`, against the empty interface (it runs no claim). -/
abbrev plain (S : NSet Nm) (G : C → PROP) (c : C) : PROP :=
  pwp S (A.dec G) ∅ ⊥ (A.mask c) (A.expr c) (A.post G c)

variable {A} {S : NSet Nm} {J : Iface PROP Nm Expr Val} {G : C → PROP} {c : C}

/-- **A plain weakest precondition is valid.** It is one step of the program into plain weakest
preconditions (`pwp_empty_fp`), each of which is one against the interface of the knowledge
(`gwp_of_empty`): a real step is taken before the licence of `G` is used. -/
theorem valid_of_plain : A.plain S G c ⊢ A.valid S ∅ G c := by
  refine (pwp_empty_fp (S := S) (d := A.dec G) (A.mask c, A.expr c, A.post G c)).1.trans ?_
  refine Entails.trans ?_ fupd_intro
  exact wpPre_mono (fun _ => gwp_of_empty) _

/-- **Introduction by a plain weakest precondition.** A claim whose plain weakest precondition
holds at every global knowledge is known (`known_intro`, `valid_of_plain`). -/
theorem known_of_plain {P : PROP} (h : ∀ G, A.Global S ∅ G → P ⊢ A.plain S G c) :
    P ⊢ A.known S ∅ c :=
  known_intro fun G hG => (h G hG).trans valid_of_plain

variable (A) in
/-- **Introduction from a smaller world.** A plain weakest precondition of the expression of `c`
over a smaller world `(S₀, d)`, at a smaller mask and a stronger postcondition, gives the known
claim `c` if every global world extends `(S₀, d)` and the postcondition entails that of `c` at
every global knowledge: the decoders at the global knowledges may disagree on the invariants
outside `S₀`. (The family is explicit, as for `Claims.gwp_run`.) -/
theorem known_of_subWorld {S₀ E : NSet Nm} {d : K → PROP} {Φ : Val → PROP}
    (hw : ∀ G, A.Global S ∅ G → SubWorld S₀ d S (A.dec G))
    (hE : NSet.Subset E (A.mask c))
    (hq : ∀ G, A.Global S ∅ G → ∀ v, Φ v ⊢ A.post G c v) :
    pwp S₀ d ∅ ⊥ E (A.expr c) Φ ⊢ A.known S ∅ c :=
  known_of_plain fun G hG =>
    (pwp_mono (hq G hG)).trans (pwp_weaken (hw G hG) (Iface.le_refl _) hE)

/-- **When a plain weakest precondition and a known claim are equivalent.** If every global
world extends the world at what is known, and the postcondition of `c` at what is known entails
the one at every global knowledge, the plain weakest precondition at what is known is the known
claim (`known_of_plain`; conversely `known_pwp`). -/
theorem stable_call
    (hw : ∀ G, A.Global S ∅ G → SubWorld S (A.dec (A.known S ∅)) S (A.dec G))
    (hq : ∀ G, A.Global S ∅ G → ∀ v, A.post (A.known S ∅) c v ⊢ A.post G c v) :
    A.plain S (A.known S ∅) c ⊣⊢ A.known S ∅ c :=
  ⟨known_of_plain fun G hG => (pwp_mono (hq G hG)).trans
      (pwp_weaken (hw G hG) (Iface.le_refl _) (NSet.Subset.refl _)),
    known_pwp⟩

/-- `stable_call` when the decoder and the postcondition of `c` are the same at every global
knowledge as at what is known. -/
theorem fixed_call
    (hw : ∀ G, A.Global S ∅ G → A.dec G = A.dec (A.known S ∅))
    (hq : ∀ G, A.Global S ∅ G → A.post G c = A.post (A.known S ∅) c) :
    A.plain S (A.known S ∅) c ⊣⊢ A.known S ∅ c :=
  stable_call (fun G hG => hw G hG ▸ SubWorld.refl _ _) fun G hG _ => hq G hG ▸ .rfl

/-- **Consequence.** A known claim gives the known claim `c'` about the same expression at the
same mask whose postcondition is weaker at every global knowledge: the validity of `c` at each
global knowledge (`Lattice.Generated.known_le_apply`) gives the validity of `c'` there
(`known_intro`). -/
theorem known_consequence {c' : C} (he : A.expr c' = A.expr c) (hE : A.mask c' = A.mask c)
    (hq : ∀ G, A.Global S J G → ∀ v, A.post G c v ⊢ A.post G c' v) :
    A.known S J c ⊢ A.known S J c' := by
  refine known_intro fun G hG => (hG.known_le_apply c).trans ?_
  unfold valid
  rw [he, hE]
  exact fupd_mono (wpPre_mono_world_post (fun _ _ _ => .rfl) (NSet.Subset.refl _) (hq G hG)
    (fun _ => pwp_mono (hq G hG)) (fun _ _ => .rfl))

/-! ## A claim in a negative position -/

/-- **Introduction in a negative position.** A proposition that takes the plain weakest
precondition at what is known takes the known claim, which gives it (`known_pwp`). -/
theorem negative_intro (P : PROP) :
    (A.plain S (A.known S ∅) c -∗ P) ⊢ (A.known S ∅ c -∗ P) :=
  wand_mono_left known_pwp

/-- **Elimination in a negative position.** A proposition that takes a known claim takes anything
that entails it. -/
theorem negative_elim (P : PROP) {D : PROP} (h : D ⊢ A.known S J c) :
    (A.known S J c -∗ P) ⊢ (D -∗ P) :=
  wand_mono_left h

variable (A) in
/-- **Elimination in a negative position, by a smaller world.** A proposition that takes the
known claim `c` takes a plain weakest precondition of its expression over a smaller world that
every global world extends (`negative_elim`, `known_of_subWorld`). -/
theorem negative_elim_subWorld (P : PROP) {S₀ E : NSet Nm} {d : K → PROP} {Φ : Val → PROP}
    (hw : ∀ G, A.Global S ∅ G → SubWorld S₀ d S (A.dec G))
    (hE : NSet.Subset E (A.mask c))
    (hq : ∀ G, A.Global S ∅ G → ∀ v, Φ v ⊢ A.post G c v) :
    (A.known S ∅ c -∗ P) ⊢ (pwp S₀ d ∅ ⊥ E (A.expr c) Φ -∗ P) :=
  negative_elim P (known_of_subWorld A hw hE hq)

/-! ## A claim in a mixed position -/

/-- **Introduction in a mixed position.** `F` gives a wand from the known claim `a` to the known
claim `b` if, at every global knowledge `G`, `F` with `G a` gives the validity of `b` at `G`:
the input is a claim of `G` (`Lattice.Generated.known_le`), and `b` is introduced as a known claim
(`known_intro`). No plain weakest precondition of `b` is needed. -/
theorem mixed_intro {a b : C} {F : PROP}
    (h : ∀ G, A.Global S J G → F ∗ G a ⊢ A.valid S J G b) :
    F ⊢ A.known S J a -∗ A.known S J b :=
  wand_intro <| known_intro fun G hG => (sep_mono_right (hG.known_le a)).trans (h G hG)

/-- **Introduction in a mixed position, from plain weakest preconditions.** A wand between plain
weakest preconditions at what is known gives one between the known claims, given a bridge on its
output (for instance `stable_call`); the input is free (`known_pwp`). -/
theorem mixed_intro_plain {a b : C} (h : A.plain S (A.known S ∅) b ⊢ A.known S ∅ b) :
    (A.plain S (A.known S ∅) a -∗ A.plain S (A.known S ∅) b) ⊢
      (A.known S ∅ a -∗ A.known S ∅ b) :=
  (wand_mono_left known_pwp).trans (wand_mono_right h)

/-- **Elimination in a mixed position.** A wand between known claims, given anything that
entails its input, gives the plain weakest precondition of its output at what is known
(`known_pwp`). -/
theorem mixed_elim {a b : C} {D : PROP} (h : D ⊢ A.known S ∅ a) :
    (A.known S ∅ a -∗ A.known S ∅ b) ⊢ (D -∗ A.plain S (A.known S ∅) b) :=
  (wand_mono_left h).trans (wand_mono_right known_pwp)

end Claims

end NoStepIndex

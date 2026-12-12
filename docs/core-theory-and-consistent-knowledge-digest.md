# The prototype without step-indexing in two parts, the model and the program logic: a digest

This digest explains the prototype of the logic without step-indexing on the branch
`agent/no-step-index-theory`. It is organized by a view that differs from the branch's own
presentation. The theory has two parts, a *model* and a *program logic*, and the theory of
self-reference, which is what replaces the impredicativity that the later gives Iris, belongs to
the model. §1 states the view and how it corresponds to the branch's presentation. A proposal to
reorganize the package by this view is `docs/prototype-redesign-model-and-program-logic.md`.

**On this branch.** This digest was written on the branch `agent/no-step-index-port` and was
brought here from its commit `50da628`. Below this note its text is unchanged, so it speaks from
that branch: "that branch" is this one, and "this branch" and "the port" are that one. It
describes the package at `f1673f4`, before the redesign that it led to. The package has since
been reorganized by its view (the proposal it cites, carried out on 2026-12-12): the paths
below are the old ones, the block and the anchored fixed point are now derived from knowledge
at a cut, and the two examples that §7 says are missing are written
(`Examples/Model/Knowledge/StoredUpdate.lean`, `MeasuredUpdate.lean`). To read a source as it
is described here, use the commit and not the branch:

    git show f1673f4:no-step-index/NoStepIndex/Lib/Knowledge/Knowledge.lean

The account of the package as it is now is `no-step-index/README.md`,
`docs/consistent-knowledge.md` and `docs/no-step-index-review-guide.md`.
`docs/port-without-step-indexing.md`, which §14 cites, is on the other branch only.

The reader is assumed to know Iris and the stratified model
(`docs/stratified-model-and-anchored-fixed-points-digest.md`).

**What is described.** The package `no-step-index/` of that branch at commit `f1673f4`. Names in
`code font` are definitions and theorems there, and paths are relative to
`no-step-index/NoStepIndex/`. They are not names of this branch, whose `no-step-index/` is an
earlier state of the package. To read a source from here:

    git show agent/no-step-index-theory:no-step-index/NoStepIndex/Lib/Knowledge/Knowledge.lean

The full account is that branch's `no-step-index/README.md`, `docs/consistent-knowledge.md`
("note 4") and `docs/no-step-index-review-guide.md`. The sources contain no `sorry` and no
`axiom` (checked by search); the package was not built for this digest.

**Relation to the port.** The port on this branch already has the floor, interfaces with
linking by simulation, and the coinduction rule, under its own names
(`docs/port-without-step-indexing.md`). It has no consistent knowledge and no claims. It is
already divided as this digest divides the prototype: `Lantana/BaseLogic/` is the model and
`Lantana/ProgramLogic/` is the program logic.

## 1. The view

In Iris the later modality belongs to the base logic, and it does two jobs there.

- *Storage.* The type of propositions is solved only up to a later, so an invariant holds `▷ P`
  and using what is stored costs a step.
- *Self-reference.* A definition that mentions itself under a later has a unique solution, and
  Löb induction proves facts about it. This is what lets the body of an invariant mention the
  invariant, and it is how the weakest precondition itself is defined.

The program logic of Iris is a definition on top of that. A logic with no later has to do both
jobs again, and both are still questions about propositions and the state. Neither is a
question about programs.

| Part | Question | Answer |
|---|---|---|
| I, the model | Where does a stored proposition live? | Stratification: a tower of worlds, `Fits`, the floor (§3) |
| I, the model | What does a proposition mean that refers to itself at its own rank? | The state stores names. Their meaning is an equation on a decoder. Consistent knowledge gives it a meaning whatever its variance, and the meaning is exact where the variance allows (§4 to §7) |
| II, the program logic | What is a specification of a program that calls code verified elsewhere? | One judgment relative to hypotheses and an interface, and one closing theorem (§8, §9) |
| II, the program logic | How is code specified that is stored where it can reach itself? | The knowledge of Part I, at a validity that is the judgment against a licence. A step of the program guards the closing (§11) |

**How the branch presents it.** The branch names two core techniques, stratification and "the
judgment relative to assumptions", and says that the second gives a self-referential definition
its meaning. Consistent knowledge is a library, because it is derived from Knaster–Tarski and
used through the closing theorem. The mathematics is the same. This digest differs on what is
fundamental.

- The judgment relative to assumptions is a definition of the weakest precondition by
  parameterized coinduction, and one theorem about fixed points of that form. It says nothing
  about propositions other than judgments about running code.
- What gives a self-referential definition a meaning is order theory with no program in it. It
  says that a meaning exists for any validity, that it is consistent, and that it can be stored
  at the rank it speaks of (§5, §7). This is consistent knowledge, and it is the one theory of
  self-reference: the exact solutions are its regimes (§6).
- The judgment is the monotone case of that theory with a proof calculus (§8). What the program
  logic adds to the model is one thing, a guard: a step of the program, which lets a proof use a
  stored claim of its own knowledge (§9, §11).

**Where the two parts are in the package today.** Imports decide the last column: a file is in
the model when neither it nor anything it imports mentions a language.

| Here | On the branch | No language |
|---|---|---|
| §2 propositions, invariants | `Core/Logic/`, `Core/Algebra/`, `Core/Inv/` | yes |
| §3 stratified storage | `Core/Tower/` | yes |
| §4 to §7 self-reference | `Core/Fixpoint/Lattice.lean`, `Core/Fixpoint/BIFix.lean`, `Lib/Labels/`, `Lib/Contracts/`, `Lib/Knowledge/Knowledge.lean`, `Lib/Knowledge/BIKnowledge.lean`, the first section of `Lib/Knowledge/ClaimsTower.lean` | yes, but for the last, which is in a file of the program logic |
| §7 names at run time, the heap | `Lib/Tokens/` but for `Table.lean` and `Adequacy.lean`; `Lang/Heap.lean`, `Lang/HeapCam.lean`, `Lang/HeapTower.lean` | yes |
| §8, §9 the judgment | `Core/Fixpoint/GPaco.lean`, `Core/Fixpoint/Simulation.lean`, `Core/Program/` | the two files of order theory only |
| §10 the judgment in the model | `Core/Level/`, `Lib/Stored/` | no |
| §11, §12 claims, tables, scopes | the rest of `Lib/Knowledge/`, `Lib/Tokens/Table.lean`, `Lib/Scoped/` | no |
| HeapLang, an instance and not part of the theory | the rest of `Lang/`, `Lib/Tokens/Adequacy.lean` | no |

By this table, outside the examples, the model is 44 files and about 11,500 lines, the program
logic is 28 files and about 8,200 lines, and HeapLang is 9 files and about 1,500 lines. The
theory is general in the object language: no file of it mentions HeapLang.

# Part I. The model

## 2. Propositions, invariants and worlds

- **Propositions.** `Pred M` is an upward-closed predicate on a resource algebra `M`. It is an
  affine separation logic with the basic update, and the proof mode of Iris-Lean works at it.
  There is no step index, so there is no later.
- **Invariants** are written against an abstract registry of names and a *decoder*
  `d : K → PROP` from labels to propositions. World satisfaction `wsat S d` says that each
  registered name of the domain `S` is either open or closed with the proposition that its
  label decodes to. The masked update is `fupd S d E₁ E₂ P`. Opening an invariant returns the
  decoded body as it is (`inv_alloc`, `inv_acc`).
- **A world** is the pair `(S, d)`. Everything later is parametric in it.

The point to keep is that the state stores labels, which are names, and the decoder gives them
a meaning. The two are chosen separately.

## 3. Stratified storage

Fix a well-founded linear order of ranks `I`, a base algebra `B` and a constructor `U` of
application labels. By recursion on the rank `r`:

    H r       = B × ((s : I) → s < r → Name → Cell (LabelAt s))     the world below r
    Carrier r = H r → Prop                                          predicates on it
    LabelAt r = Carrier r ⊕ U (Carrier r)                           the labels of rank r
    World     = B × ((r : I) → Name → Cell (LabelAt r))
    iProp     = Pred World

A label of rank `r` is *native*, a predicate on the world below `r`, or an *application label*
(§4). The meaning of a native label is defined by recursion on the rank. It is exact, and no
equation is solved.

- **`Fits r P`**: `P` looks only at the world below `r`. This is what lets `P` be the body of an
  invariant of rank `r`, and opening the invariant returns `P` itself (`invP_alloc`,
  `invP_acc`).
- **`floor s P`**: the largest proposition below `P` that fits at `s`; in the model, `P`
  evaluated on the world truncated below `s`. An invariant of rank `s` stores `floor s Q` for
  any `Q`. Where Iris stores `▷ Q` and pays a step to use it, the floor is eliminated for free
  (`floor_elim : floor s P ⊢ P`) and the price is paid at the introduction: the proof may use
  only hypotheses that fit at `s` (`floor_intro : Fits s Γ → (Γ ⊢ P) → Γ ⊢ floor s P`).
- **`cut b`**: the invariant names of rank below `b`. World satisfaction over the cut at `b`
  fits at `b` (`fits_wsat`).
- **The limit.** The handle of an invariant of rank `r` does not fit at `r`: its floor there is
  `False` (`floor_invP`, `not_fits_invP`). What is stored natively at rank `r` cannot mention
  the invariant that stores it. Native storage is predicative.

## 4. Self-reference at one rank

**Where it enters the model.** The application labels of rank `r` are a family of names declared
in advance. The decoder of the tower, `dec D`, reads a native label as its predicate and an
application label `u` of rank `r` as `D r u`, for an interpretation `D` that is supplied after
the tower is built. The interpretation of a label of rank `r` must fit at the successor of `r`
(`Stratified D`). So it may speak of the invariants of rank `r`, the one that holds it included.

The model is not circular: the world was built first and never calls the decoder. The
definition of `D` is circular. It is an equation

    D r = V (D r)

where `V` says what each label of rank `r` means, given a candidate meaning for all of them.

**The example to keep in mind.** An invariant protects a cell that holds a function, and the
function reads the cell and calls what it finds (Landin's knot). The body of the invariant must
say that the stored function is safe to call, and calling it opens the invariant. So the body
mentions a weakest precondition that mentions the body.

**How the equation can be solved** depends on how `V` uses its argument.

| `V` uses `X` | Solution | Exact |
|---|---|---|
| only at lower ranks | recursion on the rank: native storage | yes |
| monotonically | Knaster–Tarski | yes |
| antitonically | an anchored fixed point above chosen tests | yes |
| both ways at once | none in general; keep only `X ≤ V(X)` | no |

A weakest precondition uses the meaning of an invariant both ways: opening the invariant gives
its body, and closing it asks for the body back. So the example is in the last row. A
step-indexed logic writes the equation with a later and solves it by contractiveness. Without a
later there is no solution in general: no proposition is equivalent to the persistent statement
that it implies falsity (`no_negative_fixpoint`).

The table is not four theories. §5 gives the one that asks nothing of `V`, and §6 shows that
the first three rows are what it gives when `V` has a variance.

## 5. Consistent knowledge: the theory of self-reference

This is order theory (`Lib/Knowledge/Knowledge.lean`). Take a complete lattice of *knowledges*
and any map `V`, with no law. Read `x ≤ y` as "`y` knows at least what `x` knows" and `V y` as
"what is valid when the knowledge is `y`".

**Consistency is not enough.** A knowledge `x` is *consistent* when `x ≤ V x`. Soundness needs
only this inclusion. But consistent knowledges do not combine. On the subsets of `{a, b}` let
`V y` contain `a` when `b ∉ y` and `b` when `a ∉ y`. Then `{a}` and `{b}` are consistent, and no
knowledge that contains both is (`Lattice.exists_consistent_no_upper_bound`). A consistent
knowledge is justified as a whole: adding to it may invalidate what was there.

**Robust knowledge.** Fix a class of *admissible* knowledges. A knowledge `x` is *robust* when
`x ≤ V y` for every admissible `y ≥ x`: it is justified whatever else turns out to be known.
Robust knowledges are closed under joins for any `V` (`Lattice.Robust.sSup`).

**Why it works.** The *robust form* of `V` is

    V̂ x = ⋀ { V y | y admissible, y ≥ x }

and `x` is robust exactly when `x ≤ V̂ x`. In `V̂` the knowledge `x` occurs only as a lower
bound: a larger `x` leaves fewer `y` to take the meet over. So `V̂` is monotone whatever `V` is,
and Knaster–Tarski applies to it. The unknown is not solved for; every occurrence of it in `V`
is replaced by a parameter `y`, and the unknown returns only as the bound `x ≤ y`.

**What is known.** `K` is the greatest fixed point of `V̂` (`Lattice.known`), the greatest robust
knowledge. A *global* knowledge is an admissible knowledge above `K`, and

    K = ⋀ { V y | y global }                                    (Lattice.known_eq_sInf)

So a claim is known exactly when it is valid at every global knowledge.

**The admissible class** is the least class closed under `V` and under meets
(`Lattice.Generated`). With it:

- every admissible knowledge is global, and `K` is the least of them;
- `K` is consistent, with no side condition (`Lattice.known_generated_consistent`);
- a property that `V` and meets preserve holds of every global knowledge
  (`Lattice.Generated.mem`).

**What `K` is.** `K` is not a solution of `X = V(X)` in general
(`Lattice.exists_gfp_env_ne`). It is one where `V` is monotone, and §6 says what it is in
each regime.

**Strata.** If the validity of a lower component does not mention a higher one, the lower
knowledge is closed first and the higher is taken at it (`Lattice.knownStrat`). A rank mentions
the ranks below it exactly, and itself robustly. So the stratification of the tower is not
replaced: it confines the quantifier over global knowledges to one rank.

**Related work.** With every knowledge admissible, `K` is the global knowledge of relation
transition systems (Hur, Dreyer, Neis, Vafeiadis, POPL 2012). With the generated class it is
the derivability of Nola (Matsushita, Tsukada, PLDI 2025). The note shows that they are one
construction.

## 6. The exact solutions are its regimes

Every solution of `X = V(X)` is a consistent knowledge, and consistency is all that soundness
asks. What is known is the one consistent knowledge that needs no choice. Where `V` has a
variance there are others, and they are exact. They are kept beside `known` because each gives
something that it does not.

- **Monotone, the greatest solution.** This is `known` itself
  (`Lattice.known_generated_eq_gfp`), so nothing is added. In the tower it is a *block of
  labels* (`Lib/Labels/Block.lean`): a module gives, for each rank, a monotone operator on the
  interpretations of the labels of that rank that preserves fitting at the successor
  (`SubBlock.mono`, `SubBlock.fits`). The greatest solution `blockGfp` is what is known for the
  operator (`blockGfp_eq_known`). The operator may quantify over all the labels of its rank,
  its own included (`Examples/Labels/Lookup.lean`).
- **Monotone, the least solution.** `blockLfp` is a smaller consistent knowledge, and `known`
  cannot give it, since `known` is a greatest construction. It is wanted for induction and for
  termination: the total judgment is a least fixed point (§12).
- **Antitone.** Here `known` is `V ⊤`, what is valid at every knowledge, which is of no use
  (`Lattice.known_of_antitone`). An *anchored fixed point* is larger: for contracts that are
  also the tests of contracts, a fixed point `d = C d` above a chosen set of tests `t`
  (`Lattice.Anchored`: `t ≤ d`, `d ≤ C d`, `C t ≤ d`; `Lib/Contracts/Antitone.lean`). It is
  consistent and contains what is known (`Lattice.Anchored.consistent`,
  `Lattice.Anchored.known_le`). It needs a choice, the tests, and two choices need not agree:
  the two knowledges of the counterexample of §5 are fixed points of an antitone map. So this
  regime is exact and not modular.
- **Lower ranks only.** If no stratum mentions itself, the stratified knowledge is the unique
  solution (`Lattice.knownStrat_eq_of_const`). This is recursion on the rank, which is native
  storage (§3).

All of them fit: the propositions that fit are a complete sublattice (`fits_gfp`, `fits_lfp`,
`Core/Tower/FitsFix.lean`). Least and greatest fixed points are defined inside the logic, with
their laws as entailments, because the logic is a complete lattice and a proposition may
quantify over all propositions (`Core/Fixpoint/BIFix.lean`).

**One construction.** The regimes are one construction with one parameter. It is not in the
package yet: the owner decided on 2026-12-11 to add it, as `knownAt`, and to make it the core
theory of self-reference, with the exact techniques as libraries derived from it
(`docs/prototype-redesign-model-and-program-logic.md`, §7). The plan was checked in Lean
against the package: on lattices, in the logic, in the tower, for blocks of labels, for
anchored fixed points and for the two judgments. The source is the appendix of that document.
Close the world at a knowledge `u`: knowledge is read below `u`, and only what is below `u` is
valid.

    V_u y = V (y ⊓ u) ⊓ u            K_u = what is known for V_u

- For any `V` and any `u`, `K_u` is below `u` and it is consistent for `V` itself.
- Every consistent knowledge `x` is `K_x`. So the consistent knowledges are exactly the `K_u`.
- At `u = ⊤` the world is open and `K_u` is `K`.
- Monotone `V`: `K_u` is the greatest consistent knowledge below `u`. At `⊤` it is the greatest
  fixed point, and at the least fixed point it is the least fixed point.
- Antitone `V`: `K_u` is `V u ⊓ u`. At an anchored fixed point `d` it is `d`.

So what is known is knowledge in an open world, where anything may still become known, and an
exact solution is knowledge in a world closed at a chosen cut. The construction is one. What
the exact techniques add is the choice of the cut, the proof that the result is a fixed point,
and the proof principle of the regime (induction for the least fixed point).

## 7. What the model gives, and where it stops

**In the logic** (`Lib/Knowledge/BIKnowledge.lean`). A knowledge is a family `G : C → PROP` over
a type of *claims*, and a validity is any `V : (C → PROP) → C → PROP`. Then `known V` is a
family of propositions with two rules that are converse to each other (`known_iff`).

    known V c ⊢ V G c    for every global G, in particular for known V itself    (known_elim)
    (∀ G global, P ⊢ V G c)  →  P ⊢ known V c                                    (known_intro)

A proof of a claim is parametric in the global knowledge. Coinduction proves a family of claims
together: each is proved at the global knowledges that contain the family (`known_coind`).

**It can be stored at its own rank.** In the tower, if `V` maps the knowledges that fit at `b`
to knowledges that fit at `b`, what is known fits at `b` (`fits_known`, by induction on the
generation). Take `b` the successor of `r`. Then `known V c` is a legitimate meaning for an
application label of rank `r`, while `V` speaks of the invariants of rank `r`. This is the
impredicativity that the model has: a proposition stored at the rank that it refers to, for any
validity that preserves fitting. It mentions no program.

**Where it stops.** A proof of a claim holds for every global `G`. When it finds `G c'` in an
invariant, it can keep it or put it back. It cannot use it, because the elimination rule is for
`known V` and the proof is not at `known V`. Outside the proofs of claims this does not matter:
there the knowledge is `known V`, and every claim unfolds. Inside, there are two ways to use a
claim of the knowledge being proved.

- *A measure.* Validity is taken under the hypothesis that the claims below, in a well-founded
  order, are valid, and induction closes (`Lattice.measured`, `Lattice.le_of_le_measured`).
  This is order theory and belongs to the model.
- *A guard.* A step of a program. This is what the program logic adds (§9, §11).

**The example without a program: a fancy update stored at its own rank.** Let `b` be the
successor of `r`. Take a claim `c` whose validity is a masked update over the world of rank
`r`, with the labels of rank `r` read by the knowledge.

    V G c = fupd (cut b) (dec G) E₁ E₂ (Q c)

The update takes world satisfaction and gives it back, so the decoder occurs on both sides.
Such an update is neither monotone nor antitone in its world
(`Examples/Labels/WorldUpdate.lean`). This is the mixed regime, and the answer has three parts.

1. *It can be stored.* For masks and a postcondition that fit at `b`, `V` preserves fitting at
   `b` (`fits_fupd`), so `known V c` fits at `b` (`fits_known`). It is the meaning of a label
   of rank `r`, and an invariant of rank `r` may hold it, though the update opens the
   invariants of rank `r`, that one included.
2. *Whoever takes it out can run it.* Outside the proofs of claims the decoder is the one of
   `known V`. There `known_elim` turns the stored `known V c` into the update itself, in the
   world that the client is in. There is no condition on the client.
3. *The condition is on the proof that puts it in.* By `known_intro` the update is proved for
   every global `G`. The proof receives world satisfaction at `dec G` and returns it, and it
   may open any invariant of rank `r`. What it finds under a native label has a fixed meaning
   and is used freely. What it finds under a label of rank `r` is some `G c'`, which it
   cannot unfold: it may keep it, move it and put it back, and it may not run it.

So one thing cannot be had: an update stored at rank `r` whose own proof runs a stored update
of rank `r` that it finds in an invariant. The update that runs itself is the first case.

- *With a measure it can.* Order the claims by a well-founded relation and take
  `Lattice.measured` of `V` as the validity. Then the proof at `c` may assume `G c' ⊢ V G c'`
  for every `c'` below `c`, so it may run the stored updates below `c`. Induction closes
  (`Lattice.le_of_le_measured`).
- *Without a measure it is refused, and it has to be.* An update has no step. A stored update
  that runs itself is a circular proof with nothing between the assumption and its use. The
  paradoxes of invariants that are opened without a later are of this kind.

An update that opens only invariants of lower rank needs none of this. It fits at `r` and is
stored natively (§3).

The package has the lemmas named here. It has no example whose validity is built from updates
alone; the proposal lists the two that are missing, and they are not written.

**World satisfaction itself** is easier. `wsat S d` uses the decoder only positively
(`wsat_mono`). So an invariant of rank `r` whose body is world satisfaction over names of rank
`r` is a monotone equation on the decoder, and it fits at the successor of `r`
(`fits_wsat_of`). It is in the regime with an exact solution (§6). World satisfaction splits
over disjoint domains (`wsat_union`), so the stored part is for a domain disjoint from the one
the invariant lives in. The package has these lemmas and no example, and the construction was
not carried out for this digest.

**Names at run time.** What is known is one proposition, fixed before the program runs. A
knowledge can also grow at run time, and then ghost state names its members.

- Saved propositions: ghost names for propositions of a lower rank, with exact agreement
  (`savedProp_agree`, `Lib/Labels/Saved.lean`).
- Tokens: a persistent token `tok γ h` of rank zero for an instance `h`, and one invariant
  `invFam N γ P` that holds `P h` for every registered `h` (`invFam_acc`, `invFam_register`,
  `Lib/Tokens/InvFam.lean`).

No table of propositions of a level contains them all (`exists_not_entry`).

# Part II. The program logic

## 8. The judgment

There is one weakest precondition, over any language, any registry and any decoder.

    gwp S d J r g E e Φ      := gpaco (wpStep S d J) (wpClo S d) r g (E, e, Φ)
    wpStep S d J W (E, e, Φ)  = fupd S d E E (wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ))
    wpClo S d W               = bindClo W ∨ weakenClo S d W ∨ fupdClo S d W
    pwp S d J X              := gwp S d J ⊥ X

It is the greatest fixed point of "a step of the program, or an operation of the interface `J`",
taken relative to two kinds of assumptions.

- **Hypotheses.** `r` is a family of configurations assumed now, and `g` one assumed once a step
  has been taken. The rule of coinduction, `gwp_cofix`, adds the family being proved to `g`.
  This is Löb induction with the later moved out of the propositions and into the judgment.
- **An interface `J`.** The operations that the program calls and does not implement. `J W a`
  reads: the configuration `a` is at an operation, its precondition holds, and the program
  continues in the family `W`. The empty interface gives the closed judgment, the only one
  adequacy speaks of.

`gpaco F clo r g` is generalized parameterized coinduction: a proof of membership in the
greatest fixed point of `F` that may use `r` now and `g` after a step, up to the closure `clo`
(`Core/Fixpoint/GPaco.lean`). Bind, consequence and the masked update are in the closure, so
their rules hold at any hypotheses and against any interface.

**The judgment is a knowledge.** Take the configurations as the claims and one step as the
validity. The step is monotone, so what is known is exact: it is the greatest fixed point, which
is the judgment with no hypothesis.

    stored S d J := known (wpStep S d J)        stored S d J (E, e, Φ) = pwp S d J ⊥ E e Φ

(`stored`, and `stored_eq_pwp` for a composable interface; `Lib/Stored/Judgment.lean`.) So the
judgment is not a second foundation beside the model. It is the monotone regime of §6, and the
hypotheses `r` and `g` are the proof calculus of that regime.

**Consistent knowledge is not tied to `gpaco`.** What it asks of a judgment, to store the
judgment at its own rank and to use it from inside, is less.

- For the meaning and the storage: nothing but that validity preserves fitting.
- For use from inside by a guard: that the judgment is a greatest fixed point of a step. The
  closing has a plain form on greatest fixed points (`Lattice.gfp_le_gfp_of_apply_le`), which
  asks that a licensed step be exactly one plain step. The form with `gpaco`
  (`Lattice.Consistent.sound`) lets it be any proof of the calculus: several steps, with
  hypotheses, under an evaluation context. A call needs that, so the package uses this form.
- For use from inside by a measure: nothing. The total judgment `twp` is a least fixed point,
  not defined with `gpaco`, and claims work for it (§12).

## 9. Interfaces and the closing theorem

One theorem discharges assumptions. On complete lattices, for a left adjoint `ρ` that maps the
closure `clo₁` into `clo₂` (`Lattice.gpaco_bot_sim`, in its simplest form):

    P := gpaco F₁ clo₁ ⊥ ⊥
    (∀ g' ≥ ρ P,  ρ (F₁ P) ≤ gpaco F₂ clo₂ ⊥ g')   →   ρ P ≤ gpaco F₂ clo₂ ⊥ ⊥

In words: if one step of the source judgment, taken from the source judgment itself, is a target
judgment that may assume the whole source judgment after a step, then the source judgment is a
target judgment. The assumption is available only after a step. That is the guard.

The theorem has two readings.

- **`ρ` changes the world**: frame the handles of a library, enlarge the domain of names. This
  is linking (`pwp_bot_sim`, `pwp_link`). The hypothesis says that every operation of `J`,
  called from client code, is implemented by code over the larger world that may continue as
  the client.
- **`ρ` is the identity**, and the source step is the plain step with extra licensed moves
  (`Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`). This removes the licence of a knowledge.

**The licence of a knowledge** `G : H → PROP` is the interface "an operation of the instance
`h`, for some `h` whose `G h` is given" (`Iface.family`, `CallSpec.family`,
`Lib/Knowledge/Licence.lean`). It is how a knowledge of Part I is used by a program: holding
`G h` licenses a call. Implementations of the instances implement the family
(`CallSpec.Implements.family`), and the closing theorem, in one of its two readings, removes
it.

A second simulation theorem, from any hypotheses (`gpaco_sim`), gives the monotonicity of the
judgment in the world, the interface, the hypotheses and the mask at once (`gwp_mono_world`).

## 10. The judgment in the model

`Core/Program/` does not know the tower, and `Core/Tower/` does not know programs.
`Core/Level/` joins them.

- **A level.** `pwpAt b J X E e Φ` is the judgment over the cut at `b`, at the decoder of the
  development. A specification has two coordinates, a level and an interface.
- **It fits.** One step over the cut at `b` preserves fitting at `b` (`fits_wpStep`), and so do
  meets. So the judgment over the cut at `b` fits at `b`, by the induction that every
  knowledge admits (`fits_storedAt`; also `fits_pwp_bot`). A judgment is kept in an invariant
  over a cut, or at any level as a floor (`storedAt_floor`, `pwpAt_floor`).
- **Adequacy.** A judgment at a level, against the empty interface and with no hypothesis,
  gives that no reachable thread is stuck and that results satisfy the postcondition
  (`pwp_adequacy`, `pwpAt_adequacy`).

## 11. Claims: stored code that reaches itself

`Lib/Knowledge/Claims.lean`. A claim `c` names an expression, a mask and a postcondition. The
decoder is a function of the knowledge: the body of an invariant holds `G c` where it would
hold the weakest precondition of `c`. Validity is the judgment against the licence.

    valid S J G c := fupd S (dec G) (mask c) (mask c)
                       (wpPre S (dec G) (pwp S (dec G) (run G ∪ J) ⊥) (mask c, expr c, post G c))

    known S J c  ⊢   pwp S (dec (known S J)) J ⊥ (mask c) (expr c) (post (known S J) c)

(`Claims.valid`, `Claims.known_pwp`.) The validity is of mixed variance, because the world
`dec G` depends on the knowledge. So `known` is the knowledge of §5 and §7, and what the
program logic supplies is the validity and the closing.

- **The licence `run G`** (`Claims.runSpec`): from `G c`, the expression of `c` returns values
  that satisfy its postcondition. This is the use from inside that the model lacks (§7).
- **The guard** is the step of the program in `valid` (the `wpPre`). Without it every claim
  would be valid by running itself (`Claims.pwp_of_claim`).
- **The closing.** Over a consistent knowledge, a licensed run is replaced by the step that
  validity provides, and its context continues under the guarded hypothesis (the licence law,
  `Claims.Consistent.wpStep_iface`). The closing theorem at the identity then removes the
  licence (`Claims.Consistent.pwp_close`). Outside the proofs of claims no licence is seen.
- **Storage.** Validity over the cut at `b` preserves fitting at `b`, so what is known fits at
  `b` by the model's theorem (`Claims.AtLevel.fits_known`, from `fits_generated`). Code is
  stored at the rank that it opens, which neither native storage nor a floor can do
  (`StoredTask.knot_isTask`, `StoredTask.main_safe`).

**Example** (`Examples/Knowledge/KnotFactorial.lean`). A cell holds a function with its claims
at every argument; a claim `(f, n)` says that `f #n` returns the factorial of `n`. The function

    fact = λ n, if n = #0 then #1 else n * (!#l) (n - #1)

calls whatever the cell holds. Its claim at every `n` is proved with no induction on `n`
(`fact_isFact`): after the β-step, the proof reads the cell, finds some `f'` with its claims at
`G`, runs the claim `(f', n - 1)` by the licence, and multiplies. The recursion is in the
closing theorem, not in the proof of the claim. The program that stores `fact` in a fresh cell
and calls the cell at `#5` returns `#120` if it returns (`main_result`).

Levels are strata: the knowledge of a level is closed with no reference to the levels above it,
and a higher level uses it exactly (`Examples/Knowledge/TwoLevels.lean`). Soundness of claims
needs no rank at all (`StoredTaskFlat.main_safe`).

## 12. Termination, tables and scopes

- **Termination** (`Lib/Knowledge/ClaimsTotal.lean`). The total judgment `twp` is a least fixed
  point, and for it there is no closing by a guard, and there must not be: Landin's knot is
  consistent and diverges. The closing is the model's measure (§7): a claim runs only the
  claims below it in a well-founded order, and a known claim is then a total weakest
  precondition (`Claims.tknown_twp`). The factorial terminates by the same proof
  (`fact_isFactT`, `main_total`).
- **Tables of tokens** (`Lib/Tokens/Table.lean`). The interface of a library whose instances
  are created at run time is the licence of its tokens. A table whose handles implement their
  calls implements it (`CallSpec.Implements.invFam`), and linking removes it.
- **Scopes** (`Lib/Scoped/Instance.lean`). The judgment at the monotone predicates over a
  preorder of scopes, a second model of it.

`Lang/HeapLang/` is the object language of the examples. It is not a technique.

## 13. What is given up

- Only `K ≤ V(K)` holds. A claim that is valid at `K` and not robustly is not known.
- Claims are indices of a first-order type fixed with the decoder, as labels are: one shape of
  specification per constructor.
- A proof of a claim is parametric in the knowledge, so every lemma it uses about the invariants
  that hold claims is stated at an arbitrary global knowledge.
- Use from inside needs a measure or a step of a program. A stored view shift cannot be applied
  by the proof of a claim of its own knowledge.
- For total correctness the stored code that a claim runs must decrease a measure. What it opens
  and stores is not constrained.

## 14. Where to read

| Statement | Lean | File |
|---|---|---|
| **Part I** | | |
| invariants over a registry and a decoder | `wsat`, `fupd`, `inv_alloc`, `inv_acc` | `Core/Inv/WSat.lean`, `Core/Inv/FUpd.lean`, `Core/Inv/Invariants.lean` |
| fitting; the floor | `Fits`; `floor`, `floor_intro`, `floor_elim` | `Core/Tower/Fits.lean`, `Core/Tower/Floor.lean` |
| invariants in the tower; the limit | `invP_alloc`, `invP_acc`; `floor_invP`, `not_fits_invP` | `Core/Tower/Invariants.lean` |
| application labels and their decoder | `dec`, `Stratified` | `Core/Tower/Decoder.lean` |
| fixed points in the logic; they fit | `gfp_unfold`, `gfp_coind`; `fits_gfp`, `fits_lfp` | `Core/Fixpoint/BIFix.lean`, `Core/Tower/FitsFix.lean` |
| blocks of labels | `SubBlock`, `blockGfp`, `blockLfp` | `Lib/Labels/Block.lean` |
| anchored fixed points | `Lattice.Anchored` | `Lib/Contracts/Antitone.lean` |
| consistent, robust, what is known | `Lattice.Consistent`, `Lattice.Robust`, `Lattice.robust`, `Lattice.Robust.sSup`, `Lattice.known`, `Lattice.known_eq_sInf` | `Lib/Knowledge/Knowledge.lean` |
| the generated class | `Lattice.Generated`, `Lattice.known_generated_consistent`, `Lattice.Generated.mem` | `Lib/Knowledge/Knowledge.lean` |
| regimes, strata, the measure | `Lattice.known_generated_eq_gfp`, `Lattice.known_of_antitone`, `Lattice.knownStrat`, `Lattice.le_of_le_measured` | `Lib/Knowledge/Knowledge.lean` |
| what is known, in the logic | `known`, `known_elim`, `known_intro`, `known_coind`, `known_iff` | `Lib/Knowledge/BIKnowledge.lean` |
| what is known fits | `fits_generated`, `fits_known` | `Lib/Knowledge/ClaimsTower.lean` |
| a block and an anchored fixed point as knowledge | `blockGfp_eq_known`; `Lattice.Anchored.consistent` | `Lib/Labels/Knowledge.lean`; `Lib/Contracts/Knowledge.lean` |
| recursion on the rank as knowledge | `Lattice.knownStrat_eq_of_const` | `Lib/Knowledge/Knowledge.lean` |
| world satisfaction is positive in the decoder, and splits | `wsat_mono`, `wsat_union` | `Core/Inv/WSat.lean` |
| no fixed point of mixed variance; no universal table | `no_negative_fixpoint`; `exists_not_entry` | `Examples/Basics/NegativeFixpoint.lean`; `Examples/Static/NoUniversalTable.lean` |
| **Part II** | | |
| parameterized coinduction; the closing theorem, and its plain form | `Lattice.gpaco`, `Lattice.gpaco_cofix`; `Lattice.gpaco_bot_sim`, `Lattice.gfp_le_gfp_of_apply_le` | `Core/Fixpoint/GPaco.lean`; `Core/Fixpoint/Simulation.lean` |
| the step and the closure | `wpStep`, `wpClo` | `Core/Program/Closure.lean` |
| the judgment, coinduction | `gwp`, `pwp`, `gwp_cofix` | `Core/Program/Judgment.lean` |
| the judgment is a knowledge; it fits | `stored`, `stored_eq_pwp`; `fits_storedAt` | `Lib/Stored/Judgment.lean` |
| interfaces; simulation; linking | `Iface`; `pwp_bot_sim`, `gwp_mono_world`; `pwp_link` | `Core/Program/Iface.lean`; `Core/Program/World.lean`; `Core/Program/Link.lean` |
| the licence of a knowledge | `Iface.family`, `CallSpec.family`, `CallSpec.Implements.family` | `Lib/Knowledge/Licence.lean` |
| the judgment at a level; adequacy | `pwpAt`, `pwpAt_adequacy`; `pwp_adequacy` | `Core/Level/Level.lean`; `Core/Level/Adequacy.lean` |
| claims, validity, the closing | `Claims`, `Claims.valid`, `Claims.Consistent.pwp_close`, `Claims.known_pwp` | `Lib/Knowledge/Claims.lean` |
| the closing on a lattice | `Lattice.Consistent.sound` | `Lib/Knowledge/Knowledge.lean` |
| claims at a level; total correctness | `Claims.AtLevel.fits_known`; `Claims.tknown_twp` | `Lib/Knowledge/ClaimsTower.lean`; `Lib/Knowledge/ClaimsTotal.lean` |
| a table of tokens implements its licence | `CallSpec.Implements.invFam` | `Lib/Tokens/Table.lean` |
| a task stored in the invariant it opens | `knot_isTask`, `storeSelf_isTask`, `main_safe` | `Examples/Knowledge/StoredTask.lean` |
| the knot that computes the factorial | `fact_isFact`, `main_result`, `fact_isFactT`, `main_total` | `Examples/Knowledge/KnotFactorial.lean` |

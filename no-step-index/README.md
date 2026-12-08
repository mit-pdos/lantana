# A separation logic without step-indexing: a test development

This package tests the two proposals in Lantana's `docs/`:

* `ordinal-semantic-levels-for-higher-order-separation-logic.md` ("note 1"): higher-order ghost
  state and invariants from a tower of resource worlds indexed by ordinal ranks, with no later
  modality.
* `positive-recursion-and-wp-inside-invariants.md` ("note 2"): restricted impredicativity at one
  rank, from fixed points of monotone operators on an already built world.

It is separate from Lantana (nothing in `Lantana/` imports it, and it imports nothing from
there). It depends on Transfinite Iris-Lean at the revision Lantana pins, for the resource
algebras, the `BI` interface and the proof mode, and uses none of its step-indexed models.

Build: `cd no-step-index && lake build` (the dependencies are read from `../.lake/packages`).

## Design

**The logic** (`Logic/`). `Pred M` is the type of upward-closed predicates on the valid elements
of a discrete unital resource algebra `M`. It is a `BI` with a basic update and ownership, so
the Iris proof mode applies. The later modality of the `BI` interface is interpreted as `True`
and is used nowhere.

**The tower** (`Tower/`). Fix a well-founded linear order of ranks `I`, a base algebra `B`
(first-order ghost state and the physical state), and a type constructor `U : Type → Type` of
application labels. By well-founded recursion on the rank `r`,

    H r       = B × ((s : I) → s < r → Name → Cell (LabelAt s))     the world below r
    Carrier r = H r → Prop                                          predicates on it
    LabelAt r = Carrier r ⊕ U (Carrier r)                           the labels of rank r
    World     = B × ((r : I) → Name → Cell (LabelAt r))
    iProp     = Pred World

`Cell K` is the registry cell of one invariant name: a one-shot label in `K` (pending, then
agreed for ever), a disabled token and an enabled token. `iProp` is the one type of
propositions that a user sees, and it carries no rank. `Fits r P` says that `P` only observes
the world below `r` (it is constant on the fibres of the projection `World → H r`); it is a
property of `P`, proved by instance search (`HasRank P r`), and is what permits storing `P` at
rank `r`. The connectives preserve it.

**Labels and decoders** (`Inv/`). A registered name carries a *label*, which is raw data: at rank
`r` either a predicate on the world below `r` (native storage, note 1) or an application label
in `U (Carrier r)` (note 2, §3), which may itself carry predicates on the world below `r` (lower
semantic parameters, e.g. `U X = Val → X`). The recursion is on the rank alone, so `U` needs no
structure (no functor laws, no positivity). World satisfaction is parameterized by a *decoder* `d`
from labels to propositions; in the tower it reads a native label as its predicate and an
application label `u` of rank `r` by a client interpretation `D r u` (`Tower/Decoder.lean`). The
invariant library is developed once, over an abstract registry (`Inv/Registry.lean`) and an
arbitrary decoder; the registry's atoms and laws never mention the decoder, so a decoder may be
defined afterwards as the least or greatest fixed point of a monotone operator that mentions the
atoms, or even the program logic at the candidate decoder.

**Cuts.** World satisfaction ranges over a *domain* of names, and domains compose. The domain of
the names of rank below `b` is the cut at `b`. A masked update or a weakest precondition over
the cut at `b` fits at rank `b`, so it can be stored in an invariant of rank `b` or more, and it
is reused over any larger domain.

**Saved propositions** (`Tower/Saved.lean`). Since an application label of rank `r` may carry
predicates of rank `r`, a saved proposition is a registered name whose label carries the
representative of a proposition and whose decoded body is trivial (`savedProp k P`, persistent,
of rank one above its content). Allocation needs no body and no mask condition, and agreement is
exact, `savedProp k P ∗ savedProp k Q ⊢ ⌜P = Q⌝`, with no later; the same holds for saved
predicates. Mutable higher-order ghost state is derived by indirection, a first-order pointer to
the name of a saved proposition (`Examples/Saved.lean`).

**Recursive blocks** (`Tower/Block.lean`, note 2, §3). The application labels of one rank may be
interpreted together by a monotone operator that preserves fitting at the successor rank (a
`Block`: the monotonicity lemma at the module boundary next to the level certificate). Its least
and greatest interpretations are stratified decoders and unfold exactly. The operator may read the
tags of its own rank and quantify over all the labels of that rank, its own included
(same-level impredicative quantification). `Examples/Lookup.lean` is the note's lookup block: the
least interpretation is exactly the finite lookup chains ending in a native label and refutes
cycles, the greatest admits cycles backed by the persistent tags, the two differ, the meaning of a
lookup label of rank `r` fits at no rank `≤ r` (a strict gain over native storage), and it is used
through invariants. A name-dependent allocation (`inv_alloc_dep`, `invU_alloc_dep`) establishes
the body after the fresh name and its tag are known: a self-referential lookup is allocated from
nothing at the greatest interpretation, and is refuted at the least.

**Fixed points** (`Fixpoint/`). Knaster–Tarski on a complete lattice, parameterized coinduction,
the monotone envelope of note 2 §5, and the calculations of note 2 on lattices of sets.

## Layout

| Directory | Contents |
|---|---|
| `Logic/` | `Pred M`: the `BI` instance, ownership, basic update, soundness |
| `Algebra/` | the registry cell |
| `Tower/` | carriers, the world, projections; `Fits`; the registry model; saved propositions |
| `Inv/` | registry interface, world satisfaction, masked updates, invariants |
| `Fixpoint/` | lattice fixed points and the calculations of note 2 |
| `Program/` | weakest preconditions and adequacy |
| `Examples/` | the examples of both notes |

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

**Recursive invariant-protected data** (`Examples/NodeInvariants.lean`). An application label
`node l φ` names a HeapLang node `l ↦ (payload, next)` whose interpretation holds the invariant
handle of its successor, a label of the same rank. Nodes for any payload predicate of rank `r`
are allocated, read, updated and traversed (by parameterized coinduction, `wp_pcoind`, with no
measure and no Löb induction), and two of them are tied into a cycle of invariants at one rank;
from the empty heap the program, with one thread or two, never gets stuck (`wp_adequacy`).
Native storage cannot do this: along a cycle the ranks of the bodies would descend for ever.

**Fixed points** (`Fixpoint/`). Knaster–Tarski on a complete lattice, parameterized coinduction,
the monotone envelope of note 2 §5, and the calculations of note 2 on lattices of sets. In the
logic, `lfp` and `gfp` of a monotone operator on families of propositions are defined by the
impredicative quantifiers of the `BI` (`Fixpoint/BIFix.lean`); they unfold exactly, with no
later.

**The program logic** (`Program/`). Over any language of Iris-Lean (`Language`), any registry and
any decoder. The step functional `wpPre S d` is that of Iris with the laters removed. The partial
weakest precondition `wp` is its greatest fixed point (proofs of loops are by coinduction,
`wp_coind`, or by parameterized coinduction, `pwp` and `wp_pcoind`, whose hypothesis names only
the loop heads), the total one `twp` is its least (induction, `twp_ind`); `twp ⊢ wp`. Both are
relative to a domain `S` of names and a decoder `d`; a forked thread runs at the mask `S`; a
weakest precondition over a domain is one over any larger domain (`wp_lift_domain`). Adequacy has
two halves. The half inside the logic is generic (`Program/Adequacy.lean`: preservation along
steps, progress, postconditions). The half in the model is in the tower (`Tower/Adequacy.lean`):
from ownership of a valid base, `wp_adequacy` gives that no reachable thread is stuck and that the
result satisfies the postcondition, the invariance corollaries give facts about reachable states,
and `twp_total` gives that the thread pool is strongly normalizing (every execution is finite,
forked threads included). No step counting, credits or laters occur.

The heap is an interface (`HeapG`, `Program/Heap.lean`) with a model in the base of the tower
(`Tower/Heap.lean`), whose atoms have rank zero. `Program/HeapLang.lean` instantiates the logic
at Iris-Lean's HeapLang, with the laws of the heap operations and of `fork` for `wp` and `twp`
and tactics to step through a program (`hl_pures`, `hl_rec`, `hl_bind`, `hl_value`).

## What is confirmed

All of the following is proved with no `sorry` and no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`.

| Claim | Where |
|---|---|
| **Note 1.** One type of propositions; the rank is found by instance search, also under binders and at limit ranks | `Tower/HasRank.lean` (tests at `Nat` and at the ordinals, rank `ω`) |
| Native storage: opening an invariant yields its body, with no later | `invP_alloc`, `invP_acc` (`Tower/Invariants.lean`) |
| Exact agreement of stored propositions | `tag_native_agree`, `savedProp_agree`, `savedPred_agree` |
| Masked updates and weakest preconditions over a cut fit at the cut, and are reused above it | `fits_wsat`, `fits_fupd`, `fits_wp`, `fits_twp`, `wp_cut_mono` (`Tower/Cut.lean`) |
| Nested invariants; a weakest precondition stored in an invariant; the predicativity boundary | `Examples/Nested.lean`, `nspace_not_subset_cut` |
| Soundness and adequacy by evaluation at a valid world | `fupd_soundness`, `wp_adequacy`, `twp_total` |
| **Note 2, §1.** Least and greatest fixed points; the quantifier collapse | `Fixpoint/BIFix.lean`, `Fixpoint/Lattice.lean` (`forall_bientails_apply_false`, `exists_bientails_apply_true`) |
| **§2.** The same-invariant weakest precondition, with the real `twp` of HeapLang: the contract is exactly membership, the operator's only fixed point is the even numbers, the body containing a `twp` over its own decoder unfolds exactly, a client uses only the unfolding | `Examples/SameInvariantWP.lean` (`wspec_iff_imp`, `cellF_fixed_iff`, `cellDec_even_unfold`, `client_wp`) |
| The read–modify–write contract is neither monotone nor antitone | `vspec_iff`, `not_monotone_vspec`, `not_antitone_vspec` (real logic); `not_monotone_updateSpec` (abstract) |
| **§3.** A recursive block at one rank; labels with lower semantic parameters; same-level impredicative quantification; least against greatest interpretation | `Tower/Block.lean`, `Examples/Lookup.lean` (`lookup_eq`, `lookupLfp_iff_chain`, `lookupLfp_cycle`, `lookupGfp_of_cycle`, `lookupGfp_not_entails_lookupLfp`, `lookup_strict_gain`) |
| Cyclic invariant-protected data at one rank, with no later and no fixed point; safety of a one-thread and a two-thread client from the empty heap | `Examples/NodeInvariants.lean` (`isNode_acc`, `traverse_spec`, `knot_safe`, `knotPar_safe`, `not_forall_succ_rank_le`) |
| **§4.** Invariants are not covariant in their body | `Examples/InvNotCovariant.lean` (`not_invP_entails_invP`, `not_inv_covariant`) |
| A world-relative update is neither monotone nor antitone in the world | `Examples/WorldUpdate.lean` |
| **§5.** The monotone envelope and what the uniform certificate demands | `env_monotone`, `env_le`, `le_env_of_monotone`, `gfp_env_le`, `forall_le_updateSpec_iff` |
| **§6.** Least against greatest solution of the job protocol; parameterized coinduction | `lfp_jobBody`, `gfp_jobBody`, `pgfp_unfold`, `le_pgfp_iff` |

## What the tests showed

*Expressivity.*

* Three forms of restricted impredicativity are available and useful. (1) Native storage at
  ranks: any proposition below a rank, including invariants, updates and weakest preconditions
  over a lower cut. (2) Application labels, which are data: an invariant of rank `r` may contain
  handles of invariants of the same rank, so recursive and cyclic invariant-protected structures
  live at one rank. (3) Interpretations of the labels of one rank by a least or greatest fixed
  point, or by any decoder for which the wanted equation is proved by hand (§2: a body with a
  weakest precondition that opens the same invariant).
* What is not available: an invariant whose body is an arbitrary proposition of its own rank or
  above (`nspace_not_subset_cut`), weakening of an invariant's body (`not_inv_covariant`), and a
  uniform variance rule for a decoder that occurs in a world satisfaction (`not_monotone_vspec`).
* Propositions that entail each other are equal in this model, so agreement on stored
  propositions is equality and the bi-entailment rule for invariant bodies is trivial.

*Usability.*

* No later: opening gives the body, loads and stores use the points-to directly, there is no
  timelessness and no later stripping. Coinduction for `wp` replaces Löb induction. With plain
  coinduction the candidate has to cover every intermediate expression, since one unfolding is one
  step; parameterized coinduction (`wp_pcoind`) removes that, but its hypothesis still spells out
  the substituted loop body.
* Ranks need no annotation in the common cases. Manual steps remain where the rank of a body
  depends on a bound variable, for the side conditions on masks (decided at `Nat`, proved by hand
  from the order laws at the ordinals), and for a `def` that hides a connective.
* The logic's parameters (the domain, the decoder, sometimes the label constructor) are not
  inferred at the adequacy theorems and at some accessor lemmas and must be written out. There
  is no notation for masked updates and weakest preconditions yet.
* The proof mode does not see through definitions: a decoder defined by pattern matching should
  be an `abbrev`, or be unfolded by a rewriting lemma before `icases`.

## Layout

| Directory | Contents |
|---|---|
| `Logic/` | `Pred M`: the `BI` instance, ownership, basic update, soundness |
| `Algebra/` | the registry cell; the heap algebra |
| `Fixpoint/` | fixed points in the logic (`BIFix`); lattice fixed points, the envelope, parameterized coinduction (`Lattice`); the calculations of note 2 (`Calculations`) |
| `Inv/` | registry interface, world satisfaction, masked updates, invariants |
| `Program/` | weakest preconditions (`wp`, `twp`), the generic half of adequacy (`Adequacy`; for termination, the total weakest precondition of a thread pool, `TotalAdequacy`), the heap interface, HeapLang |
| `Tower/` | ranks, carriers, the world and its projections (`Rank`, `World`, `IProp`); the registry model and soundness (`Registry`); `Fits` and rank inference (`Fits`, `HasRank`, `FitsFix`); decoders, cuts, invariants (`Decoder`, `Cut`, `Invariants`); saved propositions (`Saved`); recursive blocks (`Block`); the heap model and adequacy (`Heap`, `Adequacy`) |
| `Examples/` | `Nested`, `HeapLangBasic`, `Saved`, `SameInvariantWP`, `Lookup`, `NodeInvariants`, `InvNotCovariant`, `WorldUpdate` |

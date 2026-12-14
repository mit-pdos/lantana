# A separation logic without step-indexing: a test development

This package tests three proposals in Lantana's `docs/`:

* `ordinal-semantic-levels-for-higher-order-separation-logic.md` ("note 1"): higher-order ghost
  state and invariants from a tower of resource worlds indexed by ordinal ranks, with no later
  modality.
* `positive-recursion-and-wp-inside-invariants.md` ("note 2"): restricted impredicativity at one
  rank, from fixed points of monotone operators on an already built world.
* `fixed-points-of-relational-tests.md` ("note 3"): exact solutions of antitone equations
  ("the objects that pass every test in the class itself") above a chosen family of tests, with
  the example `xv6-switch-poc.md`. The report
  `docs/self-referential-contracts-without-step-indexing.md` discusses how it combines with the
  logic.

A fourth document came out of the package: `consistent-knowledge.md` ("note 4"), on
self-reference with no law, by a knowledge that is a parameter of the logic and is fixed
afterwards (the global knowledge of relation transition systems, the derivability of Nola).
Told at a cut, it is the one theory of self-reference of the package: the exact constructions
of notes 2 and 3 are its regimes, and the ways in which this package refers to stored code are
instances of one scheme (*One scheme*, under *Design*). Its order theory is `Model/Knowledge/`.

The theory has two parts, and the package is divided by them. **Part I, the model**
(`Model/`), is the logic, stratified storage and higher-order ghost state (note 1), and the
theory of self-reference at one rank. Ghost state of any kind is held at a rank, and
invariants, saved propositions, tokens and the heap are libraries of it. Its theory of
self-reference is knowledge at a cut (note 4): for any validity, with
no law, and any cut, a consistent knowledge inside the cut, which can be stored at the rank
that it speaks of. Blocks of labels (note 2), anchored fixed points (note 3), strata and
measures are libraries derived from it, one for each kind of validity. **Part II, the
program logic** (`ProgramLogic/`), is one judgment taken relative to assumptions (coinduction
hypotheses and an interface), interfaces with one closing theorem, and the use of Part I for
stored code: stored judgments and claims are knowledge of Part I, and tables of tokens and
scopes name the members of a knowledge that grows at run time. It adds one thing that the
model cannot have, a guard: a step of a program, discharged by the closing theorem. One layer
above the combination of the two foundations, it has an open formula language for the contracts
of a rank, which libraries verified apart share: fragments of syntax, each read by an algebra
that a level installs, and codes that carry their meaning. Both parts are general in the object
language. HeapLang is an instance (`HeapLang/`), and the examples are divided as the theory is
(`Examples/Model/`, `Examples/ProgramLogic/`). *The theory in two parts*, under *Design*, says
what each part holds and how each library is derived.

Across the two parts the theory has two foundations, and the source keeps them apart.
*Stratification* says where a stored proposition lives (`Model/Tower/`); it is not a theory of
self-reference. *Consistent knowledge* says what a proposition means that refers to itself
(`Model/Knowledge/`). Each reaches a useful result without the other, and a module that uses
both is in `Model/Combined/` or `ProgramLogic/Combined/`, or in the formula language one layer
above them, `ProgramLogic/Formula/` (*The two foundations*, under *How to read this*).

A reader should start from `docs/two-foundations.md`: the two foundations and how they combine,
what to expect from the code, and which files matter. A reviewer then follows
`docs/no-step-index-review-guide.md`: how to check the package, and the files bottom-up, with a
brief on each. The division in two parts and the theory at a
cut are the plan of `docs/prototype-redesign-model-and-program-logic.md`, which follows the view
of `docs/core-theory-and-consistent-knowledge-digest.md`; both describe the package as it was
before. `docs/prototype-redesign-review-guide.md` lists the 27 files that the plan created or
changed, bottom-up, each with a remark. The world over any ghost state, with invariants and
saved propositions as applications of it, is the theory of
`docs/stratified-higher-order-ghost-state.md`. The separation of the two foundations is argued
in `docs/separate-foundations/separating-lantana-foundations.md`, which describes the package
as it was before the separation. The formula language serves the proposal
`docs/syntax/lantana-two-foundations-proposal.md`, contracts of one rank shared by libraries
verified apart; its design is the plan `docs/syntax/cris-syntax-plan.md`, which evaluates the
proposal `docs/syntax/lantana-cris-syntax.md`: an open language on the pattern of the extensible
syntax of CRIS.

For a short explanation of the model and of note 3's theory, read
`docs/stratified-model-and-anchored-fixed-points-digest.md` first.

It is separate from Lantana (nothing in `Lantana/` imports it, and it imports nothing from
there). It depends on Transfinite Iris-Lean at the revision Lantana pins, for the resource
algebras, the `BI` interface and the proof mode, and uses none of its step-indexed models.

Build: `cd no-step-index && lake build` (the dependencies are read from `../.lake/packages`).
Every check in one command: `scripts/check-all.sh` (the build, the layering, the citations, the
linters, the axioms).

## How to read this

**What is here.** A model of a higher-order concurrent separation logic with no later modality
and no step index, with higher-order ghost state of any kind at ranks, libraries of ghost state
over it (invariants, saved propositions, tokens, the heap), and the theory of self-reference
that takes the place of step-indexing where a definition refers to itself; a program logic with one
judgment over the model; HeapLang as an instance; and examples that take each mechanism to a
closed theorem. Everything is proved in Lean with no `sorry` and no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`. The package is about safety (and termination, for `twp`):
it has no fairness and no liveness.

**The parts.** The package has five parts: the two parts of the theory, the instance, and the
examples of each part of the theory. `python3 scripts/check-layers.py` (from the package
directory) checks what each may reach through its imports, by the rules R1 to R6 stated in its
header.

| Part | What it holds | What it may reach |
|---|---|---|
| `Model/` | Part I: the logic, the stratified model and its higher-order ghost state, labels and decoders, knowledge at a cut and the libraries derived from it, the libraries of ghost state (saved propositions, invariants over a registry and a decoder, and what names things at run time: tokens, the heap, scopes), and knowledge in the tower | Iris-Lean, but no program logic and no language (R1) |
| `ProgramLogic/` | Part II: coinduction up to a closure and the closing theorem, the judgment over any language, the judgment in the model, and its libraries (stored judgments, claims and the replacement of the knowledge in a predicate, tables of tokens, scopes, claims and stored judgments in the tower, and above them the formula language) | `Model/` and Iris-Lean's interface of a language, but no object language (R2) |
| `HeapLang/` | the instance: the judgment at Iris-Lean's HeapLang, its laws, its tactics and adequacy from the empty heap | the theory and Iris-Lean's HeapLang, which each of its files reaches (R3) |
| `Examples/Model/` | tests of the model with no program (see "Layout") | everything but a language (R4) |
| `Examples/ProgramLogic/` | tests of the program logic, on HeapLang or on a machine of their own | everything; each reaches a language (R4) |

R2 also asks that every module of `ProgramLogic/` but those of `ProgramLogic/Coinduction/`
reach Iris-Lean's interface of a language, so nothing that could be in the model is left in the
program logic; with R1 and R3, a file of the theory mentions HeapLang exactly when it is in
`HeapLang/`. `ProgramLogic/Coinduction/` is order theory. It is in the program logic because its
subject is a judgment with steps, hypotheses and a guard, and the model contains no notion of a
step.

**The layers.** Inside the theory the directories are layers, and each is *core*, a *library*
or the *instance*. A directory imports only itself and the directories of its row. A core
directory of the model imports only core directories of the model; a core directory of the
program logic imports only core directories and the two directories of invariants,
`Model/Inv/` and `Model/InvTower/`, the one library of the model that the program logic is
built on; and no declaration of `Model/Knowledge/` assumes that a validity is monotone or
antitone (R5). Every directory also has a foundation, the third column (R6, *The two
foundations* below).

| Directory | Tier | Foundation | Imports |
|---|---|---|---|
| `Model/Order/`, `Model/Logic/` | core | common | nothing of the package |
| `Model/Tower/` | core | ranks | `Model/Order/`, `Model/Logic/` |
| `Model/Ghost/` | core | ranks | `Model/Tower/` |
| `Model/Knowledge/` | core | knowledge | `Model/Order/` |
| `Model/Regimes/` | library | knowledge | `Model/Knowledge/` |
| `Model/Contracts/` | library | knowledge | `Model/Order/`, `Model/Regimes/` |
| `Model/Labels/` | library | ranks | `Model/Ghost/` |
| `Model/Saved/` | library | ranks | `Model/Ghost/` |
| `Model/Inv/` | library | common | `Model/Logic/` |
| `Model/InvTower/` | library | ranks | `Model/Inv/`, `Model/Tower/`, `Model/Ghost/` |
| `Model/Heap/` | library | ranks | `Model/Tower/`, `Model/Ghost/` |
| `Model/Tokens/` | library | ranks | `Model/Ghost/`, `Model/Heap/`, `Model/InvTower/` |
| `Model/Scoped/` | library | common | `Model/Inv/`, `Model/Heap/` |
| `Model/Combined/` | library | combined | `Model/Tower/`, `Model/Ghost/`, `Model/Knowledge/`, `Model/Regimes/`, `Model/Labels/`, `Model/Contracts/` |
| `ProgramLogic/Coinduction/` | core | common | `Model/Order/`; `Model/Knowledge/` in `Closing.lean` only |
| `ProgramLogic/Judgment/` | core | common | `ProgramLogic/Coinduction/`, `Model/Order/`, `Model/Inv/` |
| `ProgramLogic/Level/` | core | ranks | `ProgramLogic/Judgment/`, `Model/Tower/`, `Model/Ghost/`, `Model/InvTower/` |
| `ProgramLogic/Stored/` | library | knowledge | `ProgramLogic/Judgment/`, `Model/Regimes/` |
| `ProgramLogic/Knowledge/` | library | knowledge | `ProgramLogic/Coinduction/`, `ProgramLogic/Judgment/`, `Model/Knowledge/`, `Model/Regimes/` |
| `ProgramLogic/Tokens/` | library | ranks | `ProgramLogic/Judgment/`, `Model/Tokens/` |
| `ProgramLogic/Scoped/` | library | common | `ProgramLogic/Judgment/`, `Model/Scoped/`, `Model/Inv/` |
| `ProgramLogic/Combined/` | library | combined | `ProgramLogic/Level/`, `ProgramLogic/Stored/`, `ProgramLogic/Knowledge/`, `Model/Combined/` |
| `ProgramLogic/Formula/` | library | combined | `ProgramLogic/Combined/`, `Model/InvTower/`, `ProgramLogic/Knowledge/` |
| `HeapLang/` | instance | ranks | `Model/Heap/`, `Model/Tokens/`, `ProgramLogic/Judgment/`, `ProgramLogic/Level/`, `ProgramLogic/Scoped/` |

The core of the model imports no library: `Model/Tower/` and `Model/Ghost/` reach neither
`Model/Inv/` nor `Model/InvTower/`, so not the algebra of the registry of invariants
(`Model/Inv/Cell.lean`). The judgment does not know the tower: `ProgramLogic/Judgment/` is
stated over a registry interface (`Model/Inv/Registry.lean`) and an arbitrary decoder. The
interface has two models, the tower (`Model/InvTower/`) and a flat world with no ranks
(`Model/Inv/Flat.lean`), and the monotone predicates over scopes lift it (`Model/Scoped/`); what
depends on ranks is in the directories of ranks and in the combined ones. The judgment does
not know knowledge either: in the core of the program logic only the closing theorem for a
knowledge (`ProgramLogic/Coinduction/Closing.lean`) imports `Model/Knowledge/`, and no core
directory imports the regimes. No file of the program logic mentions the heap: the heap and
the judgment meet in `HeapLang/`. `Model/Labels/` and `Model/Contracts/` do not import each
other. Each file starts with a module docstring that says what it holds and what it builds on;
`ProgramLogic/Judgment/WeakestPre.lean` and `ProgramLogic/Judgment/Compose.lean` only import the
parts of the judgment and give the overview.

**The two foundations.** A module uses *stratification* if it reaches `Model/Tower/Rank.lean`
through its imports, and *knowledge* if it reaches `Model/Knowledge/Knowledge.lean`. Every
directory of the theory has a foundation: in a *common* directory no module uses either, in a
directory of *ranks* none uses knowledge, in a directory of *knowledge* none uses
stratification, and in a *combined* directory every module uses both (R6). So a module of the
theory that uses both is in `Model/Combined/` or `ProgramLogic/Combined/`, or in the formula
language above them, `ProgramLogic/Formula/`. One module has a
foundation of its own: the closing theorem for a knowledge
(`ProgramLogic/Coinduction/Closing.lean`) uses knowledge in a common directory. The foundation
of a directory of ranks or of knowledge is a bound, and some of its modules use neither (the
algebra of the heap in `Model/Heap/`, the signatures of names in `Model/Labels/`). Of the 109
modules of the theory, 46 use neither foundation, 32 stratification alone, 19 knowledge alone
and 12 both, seven of them the formula language; `python3 scripts/check-layers.py` prints these
numbers for each directory. The examples may use both, except those of the listed directories,
the two `Foundations/` and `Examples/ProgramLogic/Modules/`: each of their modules uses exactly
the foundation that the script lists for it (*Each foundation by itself*, below; *A language for
the contracts of a rank*, under *Design*).

**The statements that carry the development**, in the order in which to check them.

*Part I, the model.*

1. *The model is sound.* `fupd_soundness` (`Model/InvTower/Registry.lean`): a pure fact under a
   masked update from a valid base holds. `Fits` is preserved by every connective
   (`Model/Tower/Fits.lean`).
2. *Higher-order ghost state has no later.* `ownAt_updV`, `own_alloc` and `not_fits_ownAt`
   (`Model/Ghost/`): ghost state of a rank is updated and allocated as in Iris, and owning it
   fits above its rank and not at it. `dec_native`, `storable_name` and `storable_iff`
   (`Model/Ghost/Labels.lean`): a proposition that fits at a rank is stored there exactly, and so
   is the meaning of a name, and a rank stores nothing else. `savedProp_agree`
   (`Model/Saved/Saved.lean`): agreement of saved propositions is exact, with no invariant.
   `instRegistry` (`Model/InvTower/Registry.lean`): the registry of invariants is ghost state of
   a component, and its laws hold in every world that has it. `Flat.instRegistry`
   (`Model/Inv/Flat.lean`): the registry also has a model with no ranks.
3. *Invariants have no later.* `invP_alloc`, `invP_acc` (`Model/InvTower/Invariants.lean`): an
   invariant of rank `r` stores any proposition that fits at `r` and opens to the proposition
   itself. `floor_intro`, `floor_elim` (`Model/Tower/Floor.lean`): any proposition is stored as
   its floor.
4. *Self-reference with no law, at a cut.* `Lattice.known_consistent` and `Lattice.known_coind`
   (`Model/Knowledge/Knowledge.lean`): what is known, the meet of the knowledges that the
   validity generates, is consistent whatever the validity is, and a proof of a claim is
   parametric in the generated knowledge. `Lattice.knownAt_consistent` and
   `Lattice.knownAt_self` (`Model/Knowledge/Cut.lean`): at any cut what is known is consistent,
   and every consistent knowledge is knowledge at a cut. `Lattice.Robust.sSup` and
   `Lattice.knownAmong_generated` (`Model/Knowledge/Robust.lean`): robust knowledge is closed
   under joins whatever the validity is, and what is known is the greatest robust knowledge for
   the generated class.
5. *The exact solutions are knowledge at a cut.* `knownAt_unfold`, `knownAt_top_eq_gfp` and
   `knownAt_lfp` (`Model/Regimes/BIMonotone.lean`): for a monotone validity what is known at a
   closed cut unfolds exactly, and the two extreme cuts give the greatest and the least fixed
   point. `blockLfp_eq_lfp`, `blockGfp_eq_gfp` (`Model/Combined/Block.lean`) and
   `Lattice.anchored_iff_knownAt` (`Model/Contracts/Antitone.lean`): blocks of labels and
   anchored fixed points are knowledge at a cut.
6. *The two foundations meet in one place.* `fits_generated` and `fits_knownAt`
   (`Model/Combined/Support.lean`): for a validity that preserves fitting, every generated
   knowledge fits, by induction on the generation, so what is known at a cut that fits is stored
   at the rank that it speaks of. `same_on_support`: a change of validity that is invisible at
   the knowledges that fit does not change what is known. `two_routes`: the body at what is known
   is the meaning of a name of rank `r` and is stored natively one rank up.
7. *The model alone.* `StoredUpdate.slot_run` and `StoredUpdate.main_adequate`
   (`Examples/Model/Knowledge/StoredUpdate.lean`): a masked update stored at the rank that it
   opens is run by whoever takes it out. `MeasuredUpdate.pre_stored` and
   `MeasuredUpdate.client_nat` (`Examples/Model/Knowledge/MeasuredUpdate.lean`): with a measure
   the proof of a claim runs a stored claim below it, and a known claim entails its update
   (`known_measured_le`, `Model/Regimes/BIMeasure.lean`).

*Part II, the program logic.*

8. *The judgment.* `gwp_cofix` (coinduction), `wpClo_wcompatible` and `pwp_eq_gfp` (against a
   composable interface the judgment is a plain greatest fixed point), `gwp_mono_world`
   (monotone in every parameter at once), `pwp_link` and `CallSpec.pwp_link_call` (linking),
   in `ProgramLogic/Judgment/`.
9. *The judgment is a knowledge.* `stored_eq_pwp`, `stored_eq_knownAt` and `twp_eq_knownAt`
   (`ProgramLogic/Stored/Judgment.lean`): the stored judgment is what is known for the step in
   the open world, and the total judgment is what is known at the least closed cut.
10. *The guard.* `Lattice.Consistent.sound` (`ProgramLogic/Coinduction/Closing.lean`): a
    judgment relative to a consistent knowledge whose licence law holds is a plain judgment.
    `Claims.known_pwp` (`ProgramLogic/Knowledge/Claims.lean`): a claim that is known is a weakest
    precondition. `Claims.AtLevel.fits_known` (`ProgramLogic/Combined/Claims.lean`): it is stored
    at the rank that it opens.
11. *Adequacy.* `pwp_adequacy` and `twp_total` (`ProgramLogic/Level/Adequacy.lean`),
    `pwpAt_adequacy` (`ProgramLogic/Level/Level.lean`): a judgment against the empty interface
    gives a safe program. On the flat world, `Flat.fupd_soundness_mask` (`Model/Inv/Flat.lean`)
    and `CallbackFlat.flat_safety` (`Examples/ProgramLogic/Foundations/CallbackFlat.lean`).
12. *Closed programs.* `TaskQueue.main_safe` (Lantana's task queue and its reentrant client),
    `Closures.knot_safe`, `OneShot.mainO_safe`, `OrdinalHeap.counterProg_safe`,
    `Kernel.coop_safe`, `Kernel.preempt_safe`, `Kernel.fork_safe`, `Kernel.LockSched.lock_safe`,
    `StoredTask.main_safe`, `StoredTaskTotal.mainT_total`, `KnotFactorial.main_result`,
    `TwoLevels.main2_safe`, `TaskQueueKnown.main_safe` (a queue whose tasks own its handle); one
    proof of a callback that stores itself, closed with no rank (`CallbackFlat.demo_safe`) and on
    the tower (`CallbackTower.demo_safe`).
13. *Positions and replacement, with no syntax.* `Claims.known_of_plain` and
    `Claims.mixed_intro` (`ProgramLogic/Knowledge/Positions.lean`): the rules of a claim by its
    position. `Moves.wand`, `Moves.comp`, `Claims.withdraw`, `Claims.deposit` and
    `Claims.Global.positive` (`ProgramLogic/Knowledge/Replacement.lean`): which knowledge may
    replace another in a predicate of the knowledge, by the positions of its claims.

*Above the combination.*

14. *An open language for the contracts of a rank.* `Formula.Level.fits_eval`,
    `Formula.Level.reduce`, `Formula.Level.read_call` and `Formula.Level.run`
    (`ProgramLogic/Formula/Formula.lean`): the reading of a formula fits at the successor of its
    rank, a node of an installed fragment reads by its algebra (the local reduction law), at a
    global knowledge a call leaf reads as the claim, and a known claim runs.
    `Formula.Encoded.execute` (`ProgramLogic/Formula/Code.lean`) and `Formula.Encoded.inv_acc`
    (`ProgramLogic/Formula/Invariants.lean`): a claim whose postcondition is a family of codes
    runs with their meanings, and the invariant of a code opens to its meaning.
    `Formula.Encoded.moves_inv`, `Formula.Encoded.move_read`, `Formula.Level.withdraw` and
    `Formula.Level.deposit` (`ProgramLogic/Formula/Replacement.lean`): replacement at the
    meanings of codes, where the handle moves whatever its child.
    `Formula.Level.Above.import_plain` (`ProgramLogic/Formula/Import.lean`): a level above
    imports a closed world.
15. *Libraries verified apart, and the limits.* `FormulaClient.exchange_safe` and
    `FormulaLink.safety`: a library proved once at an abstract signature, and linked by
    instantiation at a second assembly. `Modules.Queue.application_safe` and
    `Modules.Mailbox.application_safe`: one client proof, from contracts that name no rank and no
    knowledge, linked on two backends. `FormulaWorld.PlainNotKnown.not_known_of_plain`,
    `FormulaWorld.NoSameRankImport.not_subWorld_top` and
    `FormulaWorld.NoRewriteUnderHandle.equal_reading_distinct_tags`: the plain weakest
    precondition at what is known is not a known claim, a closed world is not imported within one
    rank, and two formulas that read alike are two formulas under a handle.

**An hour's reading.**

1. `Examples/ProgramLogic/Library/TaskQueueCode.lean`: the module docstring and `taskWp` (5 minutes).
2. `Examples/ProgramLogic/Library/Lock.lean`: `lockCalls`, `Lock.implements`, `Lock.callable`, `Lock.client_safe` (10).
3. `Examples/ProgramLogic/Library/LockedQueue.lean`: `put_spec`, `take_spec`, `not_fits_isQueue` (5).
4. `Examples/ProgramLogic/Library/TaskQueue.lean`: the module docstring, `queueCalls`, `queue_implements`,
   `queue_link` (15).
5. `Examples/ProgramLogic/Library/TaskQueueClient.lean`: `decr_spec`, `main_of_kit`, `main_safe` (10).
6. `Examples/ProgramLogic/Stored/StoredCodeFloor.lean`: the module docstring, `isFun`, `isFun_intro`, `isTask`,
   `recv_spec` (10).
7. `Examples/ProgramLogic/Tokens/TokenQueue.lean`: the module docstring (5).

For higher-order ghost state, a quarter of an hour more: `Model/Ghost/Own.lean` (the module
docstring, `ownAt`, `fits_ownAt`, `not_fits_ownAt`); `Model/Ghost/In.lean` (`GhostIn`, `ownIn`);
`Model/Ghost/Named.lean` (`own`, `own_alloc`); `Model/Ghost/Labels.lean` (the module docstring,
`dec`, `Stratified`, `Storable`); `Model/Saved/Saved.lean` (`savedProp`, `savedProp_alloc`,
`savedProp_agree`); `Examples/Model/Ghost/SavedSelf.lean`; `Examples/Model/Ghost/Worlds.lean`.

For self-reference with no law, half an hour more: note 4, Part 1; `Model/Knowledge/Knowledge.lean`
(the module docstring, `Generated`, `known`, `known_consistent`, `known_coind`);
`Model/Knowledge/Cut.lean` (the module docstring, `knownAt_consistent`, `knownAt_self`);
`Model/Knowledge/Robust.lean` (the module docstring, `Robust.sSup`, `knownAmong_generated`);
`Examples/Model/Knowledge/StoredUpdate.lean` (the module docstring, `slot_run`, `finish_update`);
`ProgramLogic/Knowledge/Claims.lean` (`valid`, `Consistent.wpStep_iface`, `known_pwp`);
`Examples/ProgramLogic/Knowledge/KnotFactorial.lean` (the module docstring, `fact_isFact`, `fact_isFactT`).

For the formula language, half an hour more: `docs/two-foundations.md`, §5;
`ProgramLogic/Formula/Formula.lean` (the module docstring, `Level.eval`, `Level.reduce`,
`Level.read_call`, `Level.run`); `ProgramLogic/Formula/Code.lean` (the module docstring,
`Encoded`); the tables of `ProgramLogic/Knowledge/Positions.lean` and
`ProgramLogic/Knowledge/Replacement.lean`; `Examples/ProgramLogic/Formula/Client.lean` and
`Examples/ProgramLogic/Formula/Link.lean` (the module docstrings);
`Examples/ProgramLogic/Modules/Contracts.lean`, `Registration.lean`, `Application.lean`,
`Queue.lean` (the module docstrings).

**Each foundation by itself**, then the two together, in half an hour. Read the module
docstrings; each file is short.

1. `Examples/Model/Foundations/Storage.lean`: stratification alone. A rank stores exactly what
   fits at it, and the receipt of a save is stored one rank up and not at the rank
   (`receipt_rank`, `save_twice`). No name, no invariant, no knowledge.
2. `Examples/Model/Foundations/TwoClaims.lean`: knowledge alone, on a lattice. Two claims, one
   valid always and one valid exactly when the knowledge omits it: the equation has no exact
   solution, and what is known is the first claim and not the second (`valid`, `first_known`,
   `second_not_known`, `no_solution`). No rank and no logic.
3. `Model/Combined/Support.lean`: where the two meet. A validity that preserves fitting has
   knowledge that fits (`fits_generated`), a change of validity that is invisible at the
   knowledges that fit changes nothing (`same_on_support`), and the body at what is known is
   stored by a name and natively one rank up (`two_routes`).
4. `Examples/ProgramLogic/Foundations/Callback.lean`: one proof of a callback that stores
   itself and runs the previous occupant, by knowledge alone, against an interface that asks
   for the decoder's equation at the generated knowledges (`Layout`, `Layout.Realizes`,
   `Realizes.exchange_task`, `Realizes.demo_closed`).
5. `Examples/ProgramLogic/Foundations/CallbackFlat.lean`: that proof on the flat world of
   `Model/Inv/Flat.lean`, where the equation holds by `rfl`; safe from the empty heap, with no
   rank anywhere (`flat_safety`, `realizes`, `demo_safe`).
6. `Examples/ProgramLogic/Foundations/CallbackTower.lean`: the same proof on the tower, and a
   client that keeps an arbitrary private proposition next to a task in a native invariant one
   rank up (`level`, `read_supported`, `realizes`, `demo_safe`, `both_routes`, `save_both`,
   `outer_alloc`, `outer_run`).
7. `Examples/ProgramLogic/Foundations/CallbackDecoder.lean`: at rank `0` the decoder with no
   floor selects the same tasks, and at the tasks it is stratified (`same_decoder`,
   `same_tasks`, `simple_stratified`).

**Where each mechanism is shown**, first file first.

| Mechanism | Read |
|---|---|
| ghost state of a rank, components, names | `Examples/Model/Ghost/Worlds.lean` (worlds with two and three components), `Examples/Model/Ghost/BaseNames.lean` (the base with named components) |
| saved propositions | `Examples/Model/Ghost/Saved.lean` (allocation, agreement, the discipline of ranks, a higher-order ghost variable), `Examples/Model/Ghost/SavedSelf.lean` (a saved proposition about its own cell), `Examples/Model/Labels/LabelSum.lean` (one that holds a lookup name) |
| native storage at ranks | `Examples/Model/Foundations/Storage.lean` (with no name and no invariant), `Examples/ProgramLogic/Basics/Nested.lean`, `Examples/ProgramLogic/Basics/OrdinalHeap.lean`, `Examples/ProgramLogic/Basics/InvNotCovariant.lean` |
| a judgment over a cut, stored with `Fits` | `Examples/ProgramLogic/Library/TaskQueueCode.lean`, `Examples/ProgramLogic/Library/TaskQueue.lean`, `Examples/ProgramLogic/Compose/TaskQueueWorlds.lean` |
| the floor | `Examples/ProgramLogic/Stored/StoredCodeFloor.lean`, `Examples/ProgramLogic/Stored/TaskQueueFloor.lean`, `Examples/ProgramLogic/Tokens/SavedFn.lean` |
| code tokens | `Examples/ProgramLogic/Tokens/TokenQueue.lean` (`Examples/ProgramLogic/Tokens/Closures.lean` for the table), `Examples/ProgramLogic/Tokens/TokenQueueClient.lean`, `Examples/ProgramLogic/Tokens/TokenQueueTwo.lean`; one-shot entries: `Examples/ProgramLogic/Tokens/OneShot.lean` |
| an interface per instance | `Examples/ProgramLogic/Library/Lock.lean`, `Examples/ProgramLogic/Library/TaskQueue.lean`, `Examples/ProgramLogic/Compose/TaskQueueLock.lean`, `Examples/ProgramLogic/Library/WithLock.lean`, `Examples/ProgramLogic/Library/ModifyOnWithLock.lean` |
| a static interface | `Examples/ProgramLogic/Static/TaskQueueStatic.lean`, `Examples/ProgramLogic/Static/TaskQueueStaticClient.lean`, `Examples/ProgramLogic/Static/LockStatic.lean`, `Examples/ProgramLogic/Static/TaskQueueLockStatic.lean` |
| handles | `Examples/ProgramLogic/Library/LockedQueue.lean`, `Examples/ProgramLogic/Static/LockStatic.lean` (section `AtHandle`), `Examples/ProgramLogic/Static/LockHandle.lean` |
| the logic of scopes | `Examples/ProgramLogic/Scoped/LockScoped.lean` |
| a kernel's context store | `Examples/ProgramLogic/Kernel/Store.lean` (the module docstring, `swtchSpec`, `slots_exchange`, `swtch_linked`), `Examples/ProgramLogic/Kernel/Sched.lean` (`yield_spec`), `Examples/ProgramLogic/Kernel/Boot.lean`, `Examples/ProgramLogic/Kernel/Coop.lean`, then `Preempt`, `Fork`, `LockSched`, `LockKernel` |
| recursive blocks (note 2) | `Examples/ProgramLogic/Labels/SameInvariantWP.lean` (`wspec_iff`), `Examples/Model/Labels/WorldUpdate.lean`, `Examples/Model/Labels/Lookup.lean` (`lookupGfp_not_entails_lookupLfp`), `Examples/ProgramLogic/Labels/NodeInvariants.lean` (`knot_spec`) |
| relational tests (note 3) | `Examples/Model/Contracts/PositiveCone.lean` (`anchored_nonneg`), `Examples/Model/Contracts/Continuation.lean` (`valid_eq_cwp`), `Examples/ProgramLogic/Contracts/ContinuationInvariant.lean`, `Examples/ProgramLogic/Contracts/SlotContract.lean` (`anchored_good`), `Examples/Model/Contracts/Switch/Hart.lean` (`code_pair_unique`), `Examples/Model/Contracts/Switch/Instance.lean`, `Examples/Model/Contracts/Switch/FixedHandler.lean` |
| knowledge with no program (note 4) | `Examples/Model/Foundations/TwoClaims.lean` (with no rank and no logic), `Examples/Model/Knowledge/StoredUpdate.lean` (the module docstring, `fits_update`, `slot_run`, `finish_update`, `update_valid_true`), `Examples/Model/Knowledge/MeasuredUpdate.lean` (`pre_stored`, `stored_run`, `fits_stored`) |
| claims of a knowledge (note 4) | `Examples/ProgramLogic/Knowledge/StoredTask.lean` (the module docstring, `knot_isTask`, `storeSelf_isTask`, `main_safe`), `Examples/ProgramLogic/Knowledge/KnotFactorial.lean`, `Examples/ProgramLogic/Knowledge/TwoLevels.lean`, `Examples/ProgramLogic/Knowledge/StoredTaskTotal.lean`, `Examples/ProgramLogic/Library/TaskQueueKnown.lean` (a queue of claims) |
| the formula language: contracts as codes | `Examples/ProgramLogic/Formula/World.lean`, `Examples/ProgramLogic/Formula/Cells.lean`, `Examples/ProgramLogic/Formula/Nested.lean`, `Examples/ProgramLogic/Formula/CellList.lean` (a code by recursion); an invariant written as a code: `Examples/ProgramLogic/Modules/Queue.lean` (`bodyCode`) |
| a library at an abstract signature, linked by instantiation | `Examples/ProgramLogic/Formula/Client.lean`, then `Examples/ProgramLogic/Formula/Cells.lean` and `Examples/ProgramLogic/Formula/Link.lean` (a fragment and a type constructor of a third party) |
| a claim in a positive, negative and mixed position; replacement along a polarity | `Examples/ProgramLogic/Formula/Positions.lean`, `Examples/ProgramLogic/Formula/Slot.lean`, `Examples/ProgramLogic/Formula/Decorator.lean`, `Examples/ProgramLogic/Formula/CellList.lean` |
| libraries verified apart | `Examples/ProgramLogic/Modules/Contracts.lean`, then `Registration`, `Application`, `Providers`, `RelayPair`, `QueueLink`, `MailboxLink`, `MailboxLimit` |
| the limits of the weakest precondition at what is known and of rewriting; the level above | `Examples/ProgramLogic/Formula/PlainNotKnown.lean`, `Examples/ProgramLogic/Formula/PlainNotKnownCall.lean`, `Examples/ProgramLogic/Formula/NoSameRankImport.lean`, `Examples/ProgramLogic/Formula/NoRewriteUnderHandle.lean`; `Examples/ProgramLogic/Formula/PrivateReader.lean`, `Examples/ProgramLogic/Formula/ImportReader.lean` |
| the two foundations, apart and together | `Examples/Model/Foundations/Storage.lean`, `Examples/Model/Foundations/TwoClaims.lean`, `Model/Combined/Support.lean`, `Examples/ProgramLogic/Foundations/Callback.lean` (one proof against an interface), `Examples/ProgramLogic/Foundations/CallbackFlat.lean` (with no rank), `Examples/ProgramLogic/Foundations/CallbackTower.lean` (on the tower), `Examples/ProgramLogic/Foundations/CallbackDecoder.lean` |

**Conventions.** Names follow Iris-Lean and Mathlib (`docs/naming.md`). A rule of the program
logic is stated once, for `gwp` at any hypotheses and against any interface; `pwp` is its
instance at the empty hypothesis and has no rules of its own. Two closed theorems with the
same statement in different files are two routes to it, kept on purpose: `main_safe` and
`main_static_safe` (the queue linked per instance, and as a static library); `main3_safe`,
`main3_safe_labels` and `main3S_safe`; `decr_spec` and `decr_spec_coind` (induction and
coinduction); `mainT_safe` and `mainS_safe` (a table written out, and the table of saved
predicates); `FormulaWorld.Cells.exchange_safe` and `Foundations.CallbackFlat.demo_safe`, and
`FormulaWorld.Cells.factorial_result` and `KnotFactorial.main_result` (on codes in one world,
and on a decoder of their own). So are `wrapper_run_plain` and `wrapper_run_known`, in one file
(by negative introduction, and by mixed elimination). Sets, relations and tests of the lattice
theory are definitions into `Prop` with lower-case names (`passes`, `preimage`, `goodProc`), as
Mathlib names sets; so are the orders of claims (`taskLt`) and a set of names (`slotNames`).

## Design

### The theory in two parts

A logic whose ghost state holds propositions (invariants, saved propositions, stored code) has
to answer, without a step index, the two questions that the later answers in Iris. Neither is a
question about programs, and both are answered in the model.

1. *Where does a proposition live that is stored in the state?* **Stratification.** Ghost
   state of rank `r` holds propositions about the world below `r`, so the meaning of what is
   stored is defined by recursion on the rank and is exact: no equation is solved
   (`Model/Tower/`: the world, `Fits`, the floor; `Model/Ghost/`: ownership at a rank,
   components, names). Stratification gives no meaning to a proposition that refers to itself
   at its own rank: ghost state holds such a proposition by a name, which a decoder given after
   the world is built reads (`Model/Ghost/Labels.lean`).
2. *What does a proposition mean that refers to itself at its own rank?* **Knowledge at a
   cut.** For any validity, with no law, and any cut there is a consistent knowledge inside the
   cut. Whoever holds a claim of it may unfold the claim, and a proof of a claim is parametric
   in it (`Model/Knowledge/`); where the validity preserves fitting it is stored at the rank
   that it speaks of (`Model/Combined/Support.lean`). The exact solutions are what it is for a
   validity with a variance, a stratification or a measure. It gives a name its meaning when
   that meaning is recursive.

The two answers are independent, and the source keeps them apart (R6; *The two foundations*,
under *How to read this*). Stratification reaches higher-order storage with no knowledge: a
rank stores exactly what fits at it and the meanings of its names (`storable_iff`), and the
receipt of a save is stored one rank up (`Examples/Model/Foundations/Storage.lean`). Knowledge
reaches a closed program theorem on a world with no ranks: a callback that stores itself is
proved once, against an interface that asks for the decoder's equation at the generated
knowledges (`Examples/ProgramLogic/Foundations/Callback.lean`), and the proof is closed on the
flat model of invariants (`Model/Inv/Flat.lean`), where the equation holds by definition
(`Examples/ProgramLogic/Foundations/CallbackFlat.lean`). They meet in the two `Combined/`
directories, by one induction: a validity that preserves support has supported knowledge. The
knowledges that fit at a rank are closed under meets, and a generated knowledge is built by
meets and the validity, so every generated knowledge fits (`fits_generated`, by
`generated_mem`). So what is known is stored at the rank that it speaks of; a change of the
validity that is invisible at the knowledges that fit changes nothing that is known
(`same_on_support`); and the same proof of the callback is closed on the tower
(`Examples/ProgramLogic/Foundations/CallbackTower.lean`).

Invariants, saved propositions, tokens and the heap are libraries of ghost state in the model.
Invariants are one of them, the one that the program logic is built on. The program logic is a
judgment built on the model. The table lists the parts and their main statements.

| | Chapter | Main statements | Where |
|---|---|---|---|
| I | Propositions: the logic of a resource algebra | `Pred`, `ownM`, `bupd_soundness` | `Model/Logic/` |
| I | Stratified storage | `Fits`, `HasRank`, `Fits.iff_exists_lift`, `floor_intro`, `floor_elim` | `Model/Tower/` |
| I | Higher-order ghost state: ownership at a rank, components, names; the base alike | `ownAt`, `not_fits_ownAt`, `GhostIn`, `own_alloc`; `BaseIn`, `ownBaseNamed_alloc` | `Model/Ghost/` |
| I | Labels and decoders: a proposition of the same rank, held by a name; what a rank stores | `dec`, `Stratified`, `Storable`, `dec_native`, `storable_iff`, `native_exact` | `Model/Ghost/Labels.lean` |
| I | What is known: the meet of the generated knowledges, with elimination, coinduction, induction and invariance; knowledge at a cut, the one theory of self-reference | `Lattice.Generated`, `Lattice.known`, `Lattice.known_consistent`, `Lattice.known_coind`, `Lattice.Generated.mem`, `Lattice.same_known`, `Lattice.knownAt`; `knownAt_elim`, `knownAt_coind`, `knownAt_self`, `knownAt_exact` | `Model/Knowledge/Knowledge.lean`, `Model/Knowledge/Cut.lean`, `Model/Knowledge/BIKnowledge.lean` |
| I | Robust knowledge: why what is known is this knowledge | `Lattice.Robust.sSup`, `Lattice.knownAmong`, `Lattice.knownAmong_generated`, `Lattice.knownAmong_le_known` | `Model/Knowledge/Robust.lean` |
| I | Library: the regimes of a validity | `knownAt_unfold`, `knownAt_top_eq_gfp`, `knownAt_lfp`; `Lattice.knownAt_of_antitone`; `Lattice.knownStratAt_consistent`; `Lattice.le_of_le_measured` | `Model/Regimes/` |
| I | Libraries: contracts; the contract of a block of labels, open blocks and signatures of names | `Lattice.anchored_iff_knownAt`; `Block`, `SubBlock.sum`, `SubBlock.Solves`, `LabelIn` | `Model/Contracts/`, `Model/Labels/` |
| I | Library: saved propositions | `savedProp_alloc`, `savedProp_agree`, `savedPred_agree` | `Model/Saved/` |
| I | Library: invariants over a registry and a decoder, and their instance in the tower | `inv_alloc`, `inv_acc`; `instRegistry`, `invP_alloc`, `invP_acc`; the limit `not_fits_invP` | `Model/Inv/`, `Model/InvTower/` |
| I | Library: the flat model of the registry, with no ranks | `Flat.instRegistry`, `Flat.fupd_soundness_mask` | `Model/Inv/Flat.lean` |
| I | Libraries of the base, and names at run time | `instHeapG`, `instTokenG`; `invFam_acc`, `invFam_register` | `Model/Heap/`, `Model/Tokens/` |
| I | The two foundations together: what is known is stored at its own rank; invariance at supported knowledges; a name and native storage | `fits_generated`, `fits_known`, `fits_knownAt`, `fits_measured`, `same_on_support`, `two_routes` | `Model/Combined/Support.lean` |
| I | The two foundations together: the solutions of a block; descent in the tower | `blockAt`, `blockAt_unfold`, `blockLfp_ind`; `Lattice.Anchored.fits` | `Model/Combined/Block.lean`, `Model/Combined/Descent.lean` |
| II | The judgment; it is a knowledge | `gwp`, `gwp_cofix`; `stored_eq_pwp`, `stored_eq_knownAt`, `twp_eq_knownAt` | `ProgramLogic/Judgment/`, `ProgramLogic/Stored/` |
| II | Interfaces, the closing theorem, linking | `Lattice.gpaco_bot_sim`, `pwp_link`; `CallSpec.Implements.family` | `ProgramLogic/Coinduction/`, `ProgramLogic/Judgment/` |
| II | The judgment in the model | `pwpAt`, `pwpAt_floor`, `pwpAt_adequacy` | `ProgramLogic/Level/` |
| II | Claims; the rules of a claim by its position; replacement of the knowledge in a predicate | `Claims.valid`, `Claims.Consistent.pwp_close`, `Claims.known_pwp`; `Claims.known_of_plain`, `Claims.negative_intro`, `Claims.mixed_intro`; `Moves`, `Claims.withdraw`, `Claims.deposit` | `ProgramLogic/Knowledge/` |
| II | Termination, tables, scopes | `Claims.tknown_twp`, `CallSpec.Implements.invFam` | `ProgramLogic/Knowledge/ClaimsTotal.lean`, `ProgramLogic/Tokens/`, `ProgramLogic/Scoped/` |
| II | The two foundations together: claims and stored judgments in the tower | `Claims.AtLevel.fits_known`, `Claims.AtLevel.fits_tknown`; `fits_storedAt`, `storedAt_floor` | `ProgramLogic/Combined/` |
| II | Above the combination: an open language for the contracts of a rank; codes; the connectives, binder codes and handles as libraries of fragments; the level above; replacement for codes | `Formula.Level.eval`, `Formula.Level.reduce`, `Formula.Level.read_call`, `Formula.Level.run`; `Formula.Encoded`, `Formula.Encoded.execute`; `Formula.Connectives`, `Formula.Ty`, `Formula.Handles`; `Formula.Level.Above.import_plain`; `Formula.Encoded.move_read`, `Formula.Level.withdraw` | `ProgramLogic/Formula/` |

The judgment is the greatest fixed point of a step of the program, taken relative to what is
assumed: *hypotheses*, configurations assumed to be in the judgment (parameterized coinduction
up to a closure, `ProgramLogic/Coinduction/GPaco.lean`), and an *interface*, operations assumed
to be implemented (`ProgramLogic/Judgment/Iface.lean`). One theorem discharges assumptions: if
one step of the relative judgment from itself is a plain judgment that may assume the relative
one under a guard, the relative judgment is a plain one. On a lattice it is simulation
(`Lattice.gpaco_bot_sim`; at the identity, `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`); in the
program logic it is linking (`pwp_link`); for a knowledge it is the closing of its licence
(`Lattice.Consistent.sound`).

Part II takes three things from Part I: the world `(S, d)`, the theorem that what is known
exists and fits, and the measure. It adds one thing that Part I cannot have, a guard. A proof of
a claim is parametric in the knowledge and cannot use a claim that it finds stored, except below
a measure. A step of a program lets it: the claim licenses a call, and the closing theorem
removes the licence afterwards. So the judgment is not a second theory of self-reference beside
the model. It is the monotone regime of Part I with a guard: the stored judgment is knowledge
in the open world (`stored_eq_knownAt`), and the hypotheses and the interface are the proof
calculus of that regime. Consistent knowledge does not depend on how the judgment is defined:
the total judgment `twp` is a least fixed point with no `gpaco`, and claims work for it by the
measure.

#### The core and the libraries

In each part some directories are the *core* and the others are *libraries*; `HeapLang/` is the
*instance*. A core directory of the model imports only core directories of the model, a core
directory of the program logic imports core directories and the library of invariants, and a
library imports the core and the libraries that its row of the table of the layers lists (R5).
Across this division runs the one of the foundations (R6): the libraries of the two
`Combined/` directories, and the formula language one layer above them (`ProgramLogic/Formula/`),
are those that use both.

| Part | Core | Libraries |
|---|---|---|
| I, the model | `Model/Order/`, `Model/Logic/`, `Model/Tower/`, `Model/Ghost/`, `Model/Knowledge/` | of self-reference: `Model/Regimes/`, `Model/Contracts/`; of names: `Model/Labels/`; of ghost state: `Model/Saved/`, `Model/Inv/`, `Model/InvTower/`; of the base and of names at run time: `Model/Heap/`, `Model/Tokens/`, `Model/Scoped/`; of the two foundations together: `Model/Combined/` |
| II, the program logic | `ProgramLogic/Coinduction/`, `ProgramLogic/Judgment/`, `ProgramLogic/Level/` | `ProgramLogic/Stored/`, `ProgramLogic/Knowledge/`, `ProgramLogic/Tokens/`, `ProgramLogic/Scoped/`, `ProgramLogic/Combined/`; above the combination, `ProgramLogic/Formula/` |

The core is all of these core directories. `Model/Knowledge/`, four files, is the part of it
that is about self-reference: a declaration is there when it holds for every validity, and one
that assumes a variance, a stratification or a measure is in a library. It is built on the
order base alone. The tower is the other foundation, and the three together, joined in
`Model/Combined/`, give every law of self-reference that a library uses.

| Part of the core | What it gives |
|---|---|
| The order base, `Model/Order/` | complete lattices, and the greatest and the least fixed point of a monotone operator, with coinduction and induction, on a lattice and in the logic. What is known is a meet in its lattices, and robust knowledge a greatest fixed point |
| What is known, and knowledge at a cut, `Model/Knowledge/` | for any validity, the generated knowledges and their meet, what is known, with its elimination, coinduction, induction on the generation and invariance; a consistent knowledge at any cut, and the criterion of exactness; robust knowledge, which characterizes what is known |
| The tower, `Model/Tower/` | the propositions themselves, by recursion on the rank; that fixed points fit (`fits_gfp`, `fits_lfp`); that a meet of propositions that fit does, from which storage of knowledge is proved (`Model/Combined/Support.lean`) |

The three are layers and not three theories. Knowledge is defined on the order base and stored
by the tower, so it cannot contain them; it does not import the tower, and the two meet only in
`Model/Combined/`. In the other direction the fixed points of the
order base are instances of knowledge: the greatest is knowledge in the open world, the least
is knowledge at the least closed cut, and induction is the statement that the least fixed point
is inside every closed cut (`Lattice.lfp_le_knownAt` with `Lattice.knownAt_le`). Recursion on
the rank is the one construction that knowledge does not cover, because it builds the lattice
on which knowledge is defined; `Lattice.knownStrat_eq_of_const` relates the two.

The rest of the core of the model is not about self-reference, and every library of ghost state
uses it: the ghost state of the tower (`Model/Ghost/`), with ownership at a rank and its rank,
components and names, in the ghost state of the ranks and in the base; and labels and decoders
(`Model/Ghost/Labels.lean`), the general technique by which ghost state of a rank holds a
proposition about its own rank, by a name. Knowledge at a cut gives such a name its meaning, and
it is stated for any family of propositions: `Model/Knowledge/` imports neither `Model/Ghost/`
nor `Model/Tower/`, and the two meet where what is known becomes the meaning of a name
(`two_routes`, `Model/Combined/Support.lean`).

Invariants are a library of the model and an application of higher-order ghost state: the
library over an interface of ghost state (`Model/Inv/`), its instance in the tower
(`Model/InvTower/`), and a second instance on a flat world with no ranks
(`Model/Inv/Flat.lean`). They are the one library that the core of the program logic is built on.
The judgment is defined with the masked update, so `ProgramLogic/Judgment/` imports `Model/Inv/`,
and the judgment in the model, `ProgramLogic/Level/`, imports `Model/InvTower/` (R5). Iris is
the same: its program logic is built on its library of invariants.

Three things are left, and none of them is a law of self-reference that a library proves on its
own.

* *Choices.* Which cut, with the proof that it is closed or that tests anchor it, and which
  measure. A theory cannot supply them: a library or a client brings them.
* *The guard.* A proof of a claim cannot run a claim that it finds stored, except below a
  measure. A step of a program allows more, and that is the closing theorem, core in the
  program logic (`ProgramLogic/Coinduction/`). It is outside the model by design: the model has
  no step.
* *What is not self-reference.* Ghost state, and the libraries that name things with it: saved
  propositions, tokens, the heap, scopes.

The libraries differ in how a consistent knowledge is obtained.

| Library | The knowledge | How it is obtained | Regime |
|---|---|---|---|
| `Model/Regimes/` | any | what is known at a cut, for a validity with a variance, a stratification or a measure | monotone: exact at a closed cut; antitone: what passes the cut; stratified: rank by rank; measured: it entails the judgment |
| `Model/Labels/`, `Model/Combined/Block.lean` | the interpretation of the names of one rank | **defined as** what is known for the operator of the block at a closed cut that fits (`blockAt`); the least and the greatest interpretations are the two extreme cuts | monotone, so exact (`blockAt_unfold`; `blockLfp_eq_lfp`, `blockGfp_eq_gfp`) |
| `Model/Contracts/` | a set of contracts that are also the tests | an anchored fixed point, recognized by three inequalities; it is what is known at the cut of what passes the tests (`Lattice.anchored_iff_knownAt`) | antitone, exact above the tests |
| `ProgramLogic/Stored/` | the configurations of the judgment | **defined as** `known` of the step of the program (`stored`), what is known in the open world (`stored_eq_knownAt`); the total judgment is what is known at the least closed cut (`twp_eq_knownAt`) | monotone, so exact: it is the judgment (`stored_eq_pwp`), and it fits at its cut because the judgment does (`fits_storedAt` of `ProgramLogic/Combined/Stored.lean`, by `fits_pwp_iface`) |
| `ProgramLogic/Knowledge/` | any family; for claims about code, a family of propositions that stands where a judgment would | *statically, as what is known*, for the judgment against the licence of the knowledge; it exists for any validity | mixed: one inclusion only (`known_elim`, `Claims.known_consistent`), closed by the guard (`Claims.Consistent.pwp_close`) or, for `twp`, by a measure (`Claims.tknown_twp`) |
| `Model/Tokens/`, `ProgramLogic/Tokens/` | the tokens handed out so far | *at run time, inside the logic*: first-order ghost state names the instances, one invariant holds what each token promises, and registration extends it | no fixed point. A table whose handles implement their calls implements its licence (`CallSpec.Implements.invFam`, `ProgramLogic/Tokens/Table.lean`), and linking removes it |
| `Model/Scoped/`, `ProgramLogic/Scoped/` | the instances of a scope | *at run time, outside the logic*: propositions are monotone in the scope, and the interpretation in the base logic keeps a real instance for each member | none: a second model of the judgment |

`Model/Heap/` and `Model/Saved/` are not in the table. The heap is the ghost state of the
physical state, a component of the base stated over any types of locations and values, and the
instance uses it. A saved proposition obtains no knowledge: it holds a label, which the decoder
that it is stated at reads. `ProgramLogic/Formula/` is not in it either: its knowledge is that of
`ProgramLogic/Knowledge/`, for the claims whose decoder reads formulas.

Three remarks on the table.

* *What changed, and what it costs.* The package used to argue the opposite design. A block of
  labels was defined by `lfp` and `gfp` of its operator and related to knowledge afterwards, by
  a file of one theorem, because building it on the general construction "would add a
  quantifier over knowledges and give nothing"; and the anchored fixed point was not built on
  it, because for an antitone validity what is known is only `V ⊤`. The second objection is
  about the open world, and the cut answers it: at the cut of what passes the tests, knowledge
  is the anchored fixed point. `Lattice.Anchored` is not redefined, so this costs nothing. For
  blocks the cost is real and small. `blockLfp` and `blockGfp` are now defined as the
  interpretations at the two extreme cuts, so they no longer unfold to `lfp` and `gfp` by
  definition: they unfold to a quantifier over generated knowledges, and the old definitions
  are the theorems `blockLfp_eq_lfp` and `blockGfp_eq_gfp`. No client unfolds them. What is
  gained is a block at any closed cut that fits, with one proof of storage and one of unfolding
  for all of them, and a least interpretation with a stated relation to knowledge, which it did
  not have.
* *Why tokens and scopes are not `known`.* What is known is one proposition, fixed before the
  program runs, and it is entailed only by a proof of validity at every knowledge. A token is
  allocated by a ghost update for an instance chosen at run time, with nothing to prove at
  that moment, and it has rank zero whatever it promises; `knows l P` of a scope is not a
  proposition of the base logic at all. They are *names* for the members of a knowledge that
  grows. What they share with the static case is the licence and its closing, which is one
  definition and one theorem for all three (`CallSpec.family`, `CallSpec.Implements.family`,
  `pwp_link`): the licence of the claims is the family over the knowledge of the specifications
  of single runs (`Claims.runSpec`), and the interface of a table of tokens is the family over
  its tokens.
* *The judgment does not depend on claims or on knowledge.* `ProgramLogic/Judgment/` has
  interfaces, implementations and linking, and the licence of a knowledge as families over
  tokens, with the tokens as a parameter and nothing of the theory of knowledge
  (`ProgramLogic/Judgment/Licence.lean`, a module of the common foundation). The closing theorem
  for a knowledge is the one file of the core of the program logic that imports
  `Model/Knowledge/` (`ProgramLogic/Coinduction/Closing.lean`).

`HeapLang/` is not a technique. It is the object language of the examples, an instance of
Iris-Lean's interface of a language, and its state is the heap of the model.

#### One scheme

Every way in which a resource of this package refers to code, or to itself, is a knowledge
with a validity, a way to obtain a consistent knowledge, and a closing. The first five rows are
the model, the others the program logic.

| Device | The knowledge | Validity | Variance | A consistent knowledge by | Closing |
|---|---|---|---|---|---|
| native storage, the floor | none: the rank | | lower ranks only | recursion on the rank, exact | none |
| a recursive block of labels (`SubBlock`) | the interpretation of the names of one rank | the operator of the block | monotone | what is known at a closed cut, exact; the least and the greatest interpretations are the extreme cuts (`blockAt`, `blockGfp_eq_known`) | none: adequacy holds at every decoder |
| contracts (note 3) | a set of contracts, which are also the tests | passing every test | antitone | what is known at the cut of what passes the tests, exact (`Lattice.anchored_iff_knownAt`) | none |
| invariants | the registry, which grows at run time | world satisfaction | (dynamic) | allocation | adequacy, from the empty registry |
| a stored update (`Examples/Model/Knowledge/`) | a family `C → PROP` | a masked update over the decoder at the knowledge | mixed | what is known: the inclusion only (`known_elim`) | none outside the proofs of claims; inside them, a measure (`Lattice.le_of_le_measured`) |
| the hypotheses `r`, `g` of `gwp` | configurations assumed to be in the judgment | a step of the program | monotone | parameterized coinduction, accumulation (`gwp_cofix`) | the step releases a hypothesis |
| an interface (`Iface`, `CallSpec`) | operations implemented elsewhere | each operation takes a step into the client's judgment (`CallSpec.Impl`) | monotone | an implementation; unions of implementations | linking (`pwp_link`) |
| tokens (`tok`, `fnTok`) | a ghost table of code that grows at run time | the invariant of the table holds the judgment of each entry, against the interface of the table | monotone | registration | linking of the table |
| claims (below) | a family `C → PROP` | a step into the judgment over the decoder at the knowledge, against its licence (`Claims.valid`) | mixed | what is known: the inclusion only (`Claims.known_consistent`) | the closing theorem at the identity (`Claims.Consistent.pwp_close`), or a measure (`Claims.TConsistent.twp`) |

The interface of a library, the interface of a table of tokens and the licence of a knowledge
are removed by one theorem, the closing theorem of the program logic: under a change of world it
is linking (`pwp_link`), and at the identity it is the closing of a knowledge
(`Claims.Consistent.pwp_close`). What a knowledge of claims adds to an interface is that the
world, the decoder of the invariants, depends on it too; that is why its consistency cannot be
had from Knaster–Tarski. A stored update and a claim are the same theory at two validities, and
the claim has one closing more, the guard.

### Part I: the model

#### The logic

*Where:* `Model/Logic/`.

`Pred M` is the type of upward-closed predicates on the valid elements
of a unital resource algebra `M`, for its validity and its order without an index. It is a `BI`
with a basic update and ownership, so the Iris proof mode applies. The later modality of the
`BI` interface is interpreted as `True` and is used nowhere.

#### The tower

*Where:* `Model/Tower/`.

Fix a well-founded linear order of ranks `I` with a least element and a successor (`Rank`), a
base algebra `B` (first-order ghost state and the physical state), and a constructor `GF` that
gives a unital resource algebra `GF X` for every type `X`, the higher-order ghost state. By
well-founded recursion on the rank `r`,

    Hlt r     = B × ((s : {s // s < r}) → GF (Carrier s))     the world below r
    Carrier r = Hlt r → Prop                                   predicates on it
    World     = B × ((r : I) → GF (Carrier r))
    IProp     = Pred World

At every rank the world holds the ghost state `GF` at the propositions of lower rank, and below
all ranks it holds the base. `GF` needs no law: no equation is solved, the recursion is on the
rank, and `GF` is only applied. The projection of a world below a rank (`proj r`) forgets the
ghost state of the ranks not below `r` and never transports a carrier, so no functor is needed
either. The world is a unital resource algebra by instance search, componentwise. `IProp I B GF`
is the one type of propositions that a user sees, and it carries no rank. `Fits r P` says that
`P` only observes the world below `r` (it is constant on the fibres of `proj r`); it is a
property of `P`, proved by instance search (`HasRank P r`), and is what permits storing `P` at
rank `r`. The connectives, the basic update and fixed points preserve it.

The carrier of rank `r` is exactly the propositions that fit at `r`: every element of it is a
proposition (`lift`), every proposition has a representative in it (`repr`), and the two are
inverse on what fits (`Fits.iff_exists_lift`, `lift_repr`, `repr_inj`). So ghost state of rank
`r` holds a proposition that fits at `r` by value, and gives it back exactly, with no later.

The ranks and the base have their own universes (`I : Type u`, `B : Type v`, and the carriers
and the ghost state in `Type (max u v)`), so ranks may be ordinals (in `Type 1`) over the heap
of HeapLang (in `Type`): `Examples/ProgramLogic/Basics/OrdinalHeap.lean` verifies a HeapLang
program against an invariant of the limit rank `ω` and closes it by adequacy
(`counterProg_safe`).

#### Labels and decoders

*Where:* `Model/Ghost/Labels.lean`; note 2, §3.

Ghost state of rank `r` is built over the carrier of rank `r`, and owning ghost state of rank
`r` does not fit at `r` (*Ghost state*, below). So ghost state cannot hold, by value, a
proposition about ghost state of its own rank: an invariant whose body opens an invariant of the
same rank, a saved proposition about the cell that saves it, a recursive structure. This is
what keeps the model well founded. Labels and decoders are the second way to hold a
proposition: by a *name*, whose meaning is given after the world is built. They are the general
technique by which the stratified model has higher-order ghost state, a layer of the core, and
they mention no library.

* A *signature* `U` is a type constructor, and a name of rank `r` is an element of
  `U (Carrier r)`: it may carry propositions of lower rank as parameters (lower semantic
  parameters, e.g. `U X = Val → X`). The recursion is on the rank alone, so `U` needs no
  structure (no functor laws, no positivity).
* A *label* of rank `r` is a proposition of lower rank (a native label, note 1) or a name:
  `LabelAt r = Carrier r ⊕ U (Carrier r)`.
* An *interpretation* `D` gives every name a proposition, and the *decoder* `dec D` reads both
  kinds of label: a native label as the lift of its predicate, which the tower fixes, and a name
  `u` of rank `r` as `D r u`. The world is built without `D`, so `D r u` may be any proposition
  that fits at `Rank.succ r` (`Stratified D`): it may speak of the ghost state of rank `r`, the
  cell that holds `u` included. Then every decoded label fits at the successor of its rank
  (`fits_dec`).

What ghost state of rank `r` can hold is then one notion for every library: `Storable D r P`,
some label of rank `r` decodes to `P`. A proposition that fits at `r` can be stored at any
decoder, and the label of its representative gives it back exactly (`storable_of_fits`,
`dec_native`); the meaning of a name can be stored (`storable_name`); nothing else can, so a
rank stores exactly what fits at it and the meanings of its names (`storable_iff`), and with no
names exactly what fits at it (`native_exact`); and what can be stored fits at `Rank.succ r`
(`Storable.fits`). A native label costs a rank, since its proposition is of
lower rank; a name costs a name in the signature and, when its meaning is recursive, an
equation for `D`, which knowledge at a cut solves (*Recursive blocks at a cut*). A library that
holds propositions is written for a type of labels and is placed in the world over labels,
`Over U F X = F (X ⊕ U X)`.

#### Ghost state

*Where:* `Model/Ghost/Own.lean`, `Model/Ghost/In.lean`, `Model/Ghost/Names.lean`,
`Model/Ghost/Named.lean`, `Model/Ghost/Base.lean`; `Examples/Model/Ghost/`.

*Ownership.* `ownBase b` owns an element of the base, `ownAt r a` an element
`a : GF (Carrier r)` of the ghost state of rank `r`, and `ownGhost f` a family at all ranks at
once, for a resource spread over all ranks, as a mask of invariant names is. They have the rules
of ghost state in Iris (`ownAt_op`, `ownAt_valid`, `ownAt_updV`). An update is stated for the
validity without an index (`UpdV`), which is the update of a logic with no step-index and asks
nothing of the algebra; a frame-preserving update of Iris-Lean is one (`UpdV.of_update`).

*The rank of ownership.* Owning ghost state of rank `r` fits at every rank above `r`
(`fits_ownAt`) and, unless it owns nothing, not at `r` (`not_fits_ownAt`); rank inference gives
it the rank `Rank.succ r` (`HasRank.ownAt`). Higher-order ghost state is predicative, and labels
(above) are how it holds a proposition of its own rank.

*Components and names.* A library does not choose the ghost state of the world. It asks that
its constructor `F` be a component of `GF` (`GhostIn F GF`): an injection that preserves
composition, the unit, updates and the elements that are their own core, preserves and reflects
validity, and reflects the order. A constructor is a component of itself and of a product that
has it on either side (`GhostIn.refl`, `GhostIn.left`, `GhostIn.right`), so the world of a
development is the product of the constructors of its libraries (`GProd`), and instance search
finds each of them (`Examples/Model/Ghost/Worlds.lean`). `ownIn r a` owns an element of a
component, and `ownGhostIn f` a family, with the same rules (`ownIn_updV`, `not_fits_ownIn`,
`ownGhostIn_split`). With names, `GNamed F` is the finite maps from ghost names to elements of
`F` (Iris-Lean's `GenMap`), and `own r γ a` owns `a` under the name `γ` at rank `r`, with the
rules of `own` in Iris and a rank. Allocation is a theorem (`own_alloc`): a frame is a finite
map, so it leaves a name free.

*The two halves of the world.* The base holds no proposition, and owning it fits at every rank,
the least included (`fits_ownBase`). First-order state that code of every rank holds, as a
points-to assertion or a token, is therefore in the base, kept apart from `GF`. The base has the
structure of the ghost state of the ranks.

| | First-order, in the base | Higher-order, at a rank |
|---|---|---|
| A component | `BaseIn A B` | `GhostIn F GF` |
| The world of a development | a product `B₁ × B₂` | a product `GProd G₁ G₂` |
| Ownership | `ownBaseIn a` | `ownIn r a` |
| With names | `BNamed A`, `ownBaseNamed γ a` | `GNamed F`, `own r γ a` |
| Allocation | `ownBaseNamed_alloc` | `own_alloc` |
| Where it fits | at every rank | above `r`, and not at `r` |
| What it may hold | elements of an algebra | elements of an algebra over labels of rank `r` |

A library whose interface reads types off the type of propositions declares its component by a
class of its own that extends the general one, as Lean requires: `InvIn GF U` for invariants,
`HeapIn Loc Val B` for the heap, `TokenIn H B` for tokens. `Examples/Model/Ghost/BaseNames.lean`
has a base with two components and names.

*Invariants are an application.* The library of invariants (`Model/Inv/`) is developed once,
over an interface of ghost state, the registry (`Model/Inv/Registry.lean`), and an arbitrary
decoder: world satisfaction, the masked update and the handle of an invariant. The registry's
atoms and laws never mention the decoder, so a decoder may be defined afterwards as the least or
greatest fixed point of a monotone operator that mentions the atoms, or even the program logic
at the candidate decoder. The instance in the tower (`Model/InvTower/`) is ghost state of a
component: `RegF K` gives every name of one rank a cell for the labels `K` (a one-shot label, a
disabled token and an enabled token, `Model/Inv/Cell.lean`), and a world has invariants
when it has this component over labels (`InvIn GF U`, a `GhostIn (Over U RegF) GF`). The atoms
are ownership in it, by `ownIn` and `ownGhostIn`, and the eleven laws of the interface hold with
no condition on the rest of the world (`instRegistry`), as does the model half of adequacy
(`fupd_soundness`). Only the label of a cell is higher-order. Saved propositions are another
application, with no invariant (*Saved propositions*, below).

The interface has a second model, with no tower (`Model/Inv/Flat.lean`): the flat world
`B × (Nat → Cell K)`, a base and a cell for every natural number, over a type of labels `K` given
before the world. Every atom owns cells, the eleven laws hold (`Flat.instRegistry`), and so does
the model half of adequacy (`Flat.fupd_soundness_mask`). The decoder is a parameter of world
satisfaction, as in the tower, so the rules of invariants and adequacy hold at every decoder.
What the flat world gives up is native storage: a label is first-order data, and an invariant
holds only what the decoder gives its label. It is the world on which knowledge reaches a closed
program with no rank (`Examples/ProgramLogic/Foundations/CallbackFlat.lean`).

#### Cuts

*Where:* `Model/InvTower/Cut.lean`.

World satisfaction ranges over a *domain* of names, and domains compose. The domain of
the names of rank below `b` is the cut at `b`. A masked update or a weakest precondition over
the cut at `b` fits at rank `b`, so it can be stored in an invariant of rank `b` or more, and it
is reused over any larger domain. Since it fits at `b`, any ghost state of rank `b` or more can
hold it (`storable_of_fits`), not only an invariant.

#### The floor

*Where:* `Model/Tower/Floor.lean`, `Model/Tower/RankLe.lean`; the floor of a handle in
`Model/InvTower/Cut.lean` and `Model/InvTower/Invariants.lean`, of a judgment in
`ProgramLogic/Level/Level.lean` and `ProgramLogic/Combined/Stored.lean`.

`floor s P` is the
greatest proposition below `P` that fits at the rank `s`. In the model it is `P` evaluated at the
world truncated below `s` (`floor_holds_sect`). It is an interior operator (`floor_elim`,
`floor_mono`, `floor_idem`), the identity on what fits (`floor_of_fits`), and it commutes with
`∧`, `∨`, `∀`, `∃`, `∗` and `□`, and with `-∗` in one direction only. Its rule of introduction,
`floor_intro : Fits s Γ → (Γ ⊢ P) → Γ ⊢ floor s P`, has the shape of the rule for `□` with "fits
at `s`" in place of "persistent", and in the proof mode `floor s` is a modality: `imodintro`
succeeds when every hypothesis of the context has a rank at most `s`, found by instance search
(`FitsBelow`, from `HasRank` and the comparison class `RankLe`), and a hypothesis `floor s P` is
used as `P`. The floor is the storage operation of the tower: an invariant of rank `s` stores
`floor s Q` for *any* `Q`, in particular a judgment at the ambient domain, with no condition on
its interface, mask or postcondition. Where Iris stores `▷ Q` and pays a step to use it, here
the floor is eliminated for free and the price is paid at the introduction: the proof of the
stored proposition assumes only what fits at `s`, so not the handle of the invariant that stores
it. `floor s Q` is `∃ P, ⌜Fits s P ∧ (P ⊢ Q)⌝ ∗ P` (`floor_iff_exists`): a resource that fits,
with a closed entailment. A judgment over the cut at `s` entails the floor at `s` of the judgment
over every larger domain (`pwpAt_floor`); the converse fails, since code under a floor may
allocate and open invariants of rank `s` and above while it runs (*Stored judgments as
knowledge*, in Part II).

#### Fixed points on a lattice and in the logic

*Where:* `Model/Order/`.

Knaster–Tarski on a complete lattice, parameterized coinduction,
the monotone envelope of note 2 §5, and the calculations of note 2 on lattices of sets. In the
logic, `lfp` and `gfp` of a monotone operator on families of propositions are defined by the
impredicative quantifiers of the `BI` (`Model/Order/BIFix.lean`); they unfold exactly, with no
later. Coinduction up to a closure (`gpaco`), whose subject is a judgment, is in the program
logic (`ProgramLogic/Coinduction/GPaco.lean`).

#### Knowledge at a cut: the theory of self-reference

*Where:* `Model/Knowledge/Knowledge.lean` (what is known, on a lattice),
`Model/Knowledge/Cut.lean` (at a cut), `Model/Knowledge/Robust.lean` (robust knowledge),
`Model/Knowledge/BIKnowledge.lean` (in the logic); storage in the tower in
`Model/Combined/Support.lean`; `docs/consistent-knowledge.md` ("note 4").

A specification that refers to itself is an equation `x = V x` on a lattice of *knowledges*
(`V y`: what is *valid at* the knowledge `y`). Where `V` has no law the equation need not have a
solution: no proposition is equivalent to the persistent statement that it entails falsity
(`no_negative_fixpoint`). One inclusion is kept. A knowledge `x` is *consistent* when
`x ≤ V x`, and soundness uses only this inclusion. Consistent knowledges do not combine: two of
them need not have a consistent upper bound (`Lattice.exists_consistent_no_upper_bound`), so a
consistent knowledge is justified as a whole.

**What is known.** The knowledges that `V` *generates* are the least class that is closed under
`V` and under meets (`Lattice.Generated`); `⊤`, the empty meet, is one of them
(`Lattice.generated_top`). They are the *global knowledges*, against which a claim is proved.
What is *known*, `Lattice.known V`, is their meet, and it is one of them, the least
(`Lattice.generated_known`, `Lattice.Generated.known_le`). None of what follows asks a law of
`V`.

* *Elimination.* What is known is valid at every generated knowledge
  (`Lattice.Generated.known_le_apply`), in particular at itself: it is consistent,
  `known V ≤ V (known V)`, with no hypothesis (`Lattice.known_consistent`).
* *Coinduction.* A knowledge is known if it is valid at every generated knowledge that contains
  it (`Lattice.known_coind`): the proof of a claim may assume the knowledge that it is proved
  against. So what is known is what is valid at every generated knowledge (`Lattice.le_known`,
  `Lattice.known_eq_sInf`), and it is a fixed point of `V` as soon as `V` is monotone on the
  generated knowledges (`Lattice.known_eq_apply`).
* *Induction.* A generated knowledge has every property that `V` and meets preserve
  (`Lattice.Generated.mem`), and so does what is known. This is how a property of the tower,
  fitting at a rank, reaches what is known (*Storage*, below).
* *Invariance.* What is known depends on `V` only at its generated knowledges: two validities
  that agree there generate the same knowledges and know the same (`Lattice.same_generated`,
  `Lattice.same_known`).

**At a cut.** The theory has one construction, with one parameter, the *cut* `u`
(`Lattice.cutAt`, `Lattice.knownAt`):

    cutAt u V y = V (y ⊓ u) ⊓ u
    knownAt u V = known (cutAt u V)

`cutAt u V` is the validity in the world closed at `u`: knowledge is read below `u`, and only
what is below `u` is valid. `knownAt u V` is what is known there. In the logic a knowledge is a
family `C → PROP`, and the theory is seven rules; the last, storage, uses the tower, and it is
in `Model/Combined/Support.lean`.

    knownAt u V c ⊢ u c                                                 knownAt_le
    knownAt u V c ⊢ V (knownAt u V) c                                   knownAt_elim
    X c ⊢ knownAt u V c                                                 knownAt_coind
        if X c ⊢ u c for all c, and X c ⊢ V (G ∧ u) c for all c
        and all G generated by cutAt u V with X c ⊢ G c for all c
    knownAt X V = X             if X c ⊢ V X c for all c                knownAt_self
    knownAt ⊤ V = known V                                               knownAt_top
    knownAt u V c ⊣⊢ V (knownAt u V) c                                  knownAt_exact
        if V (knownAt u V) c ⊢ knownAt u V c for all c
    FitsAll b (knownAt u V)                                             fits_knownAt
        if FitsAll b u, and FitsAll b (V G) for all G with FitsAll b G

| Rule | What it says |
|---|---|
| `knownAt_elim`, `knownAt_le` | **Existence.** For any validity and any cut there is a consistent knowledge inside the cut. Whoever holds a claim of it may unfold the claim. |
| `knownAt_coind` | **Introduction.** A proof of a claim is parametric in the knowledge: it is given at every global knowledge of the closed world. |
| `knownAt_self` | **Completeness.** Every consistent knowledge is knowledge at a cut, the cut at itself (`Lattice.consistent_iff_exists_knownAt`). The construction loses nothing. |
| `knownAt_top` | **The open world.** `known` is the cut at `⊤`, the one that needs no choice. |
| `knownAt_exact` | **Exactness.** The criterion for an exact solution of `x = V x`. |
| `fits_knownAt` | **Storage.** What is known at a cut that fits can be stored at the rank that it speaks of. |

On a lattice the rules are `Lattice.knownAt_le`, `Lattice.knownAt_consistent`,
`Lattice.le_knownAt`, `Lattice.knownAt_self`, `Lattice.knownAt_top` and
`Lattice.knownAt_eq_apply` (`Model/Knowledge/Cut.lean`). At one cut, knowledges justified
separately are justified together (`Lattice.Robust.sSup`, `Lattice.knownAmong_eq_sSup`, below).
Across cuts they are not: two consistent knowledges need not have a consistent upper bound. So a
cut is a choice, and the theory says where the choice is made. The open world is the cut that
every client can share.

**Why this knowledge.** What is known is taken against the generated class, and robust
knowledge says why that class (`Model/Knowledge/Robust.lean`). For any class `A` of
*admissible* knowledges, a knowledge `x` is *robust* when `x ≤ V y` at every admissible `y`
above `x` (`Lattice.Robust`). Robust knowledges are closed under joins whatever `V` is
(`Lattice.Robust.sSup`: knowledges that were justified separately are justified together), so
there is a greatest one, what is known among `A`, `Lattice.knownAmong A V`. It is the greatest
fixed point of the *robust form* of `V`, which is monotone whatever `V` is
(`Lattice.robust_monotone`); it is what is valid at every *global* knowledge, an admissible
knowledge above it (`Lattice.knownAmong_eq_sInf`); and it is consistent when it is admissible
(`Lattice.knownAmong_consistent`). For the generated class it is what is known
(`Lattice.knownAmong_generated`), and every generated knowledge is global
(`Lattice.Generated.global`); and no class that is closed under `V` and under meets knows more
(`Lattice.knownAmong_le_known`). So nothing is gained from another choice of the class, and the
logic has no parameter for it. The global knowledge of relation transition systems (Hur, Dreyer,
Neis, Vafeiadis, POPL 2012) is this construction with every knowledge admissible; the
derivability of Nola (Matsushita, Tsukada, PLDI 2025) is it with the generated class (note 4,
§3).

In the open world the rules are those of `known V` (`Model/Knowledge/BIKnowledge.lean`), two of
which are converse to each other (`known_iff`): it is valid at every global knowledge
(`Generated.known_elim`; at itself, `known_elim`; at the knowledge where every claim is `True`,
`known_elim_true`), and what is valid at every global knowledge is known (`known_intro`; by
coinduction on the knowledge, `known_coind`, `known_fix`, `known_coind_map`).

*Storage* (`Model/Combined/Support.lean`), where the two foundations meet. The knowledges that
fit at a rank `b` are closed under meets (`FitsAll.sInf`, `FitsAll.inf`). So if the validity
maps the knowledges that fit at `b` to knowledges that fit at `b`, every global knowledge fits
at `b` (`fits_generated`, by induction on the generation, `generated_mem`), and so does what is
known (`fits_known`), and what is known at a cut that fits (`fits_knownAt`). At
`b = Rank.succ r` it is a legitimate meaning for a name of rank `r` (`Stratified`), while the
validity speaks of the ghost state of rank `r`, its invariants included: the body at what is
known is the meaning of a name of rank `r`, and it is also stored natively one rank up
(`two_routes`). This is the impredicativity that the model has: a proposition stored at the rank
that it refers to, for any validity that preserves fitting. It mentions no program. By
invariance, a change of the validity that is invisible at the knowledges that fit does not
change what is known (`same_on_support`); so a decoder may drop floors that those knowledges
do not see and select the same knowledge
(`Examples/ProgramLogic/Foundations/CallbackDecoder.lean`).

No declaration of `Model/Knowledge/` assumes a variance (R5), and none uses the tower (R6). What
each kind of validity gives is the next subsection.

#### The regimes of a validity

*Where:* `Model/Regimes/`: `Monotone.lean` and, in the logic, `BIMonotone.lean`;
`Antitone.lean`, `Strata.lean`; `Measure.lean` and, in the logic, `BIMeasure.lean`.

Each file says what knowledge at a cut is for one kind of validity. On lattices:

    monotone V, x ≤ V x, x ≤ u      x ≤ knownAt u V                  le_knownAt_of_monotone
    monotone V, V u ≤ u             knownAt u V = V (knownAt u V)    knownAt_eq_apply_of_monotone
    monotone V, u ≤ u'              knownAt u V ≤ knownAt u' V       knownAt_mono_cut
    monotone V                      knownAt ⊤ V = gfp V              knownAt_top_of_monotone
    monotone V                      knownAt (lfp V) V = lfp V        knownAt_lfp
    monotone V                      lfp V = ⨅ of knownAt u V         lfp_eq_sInf_knownAt
                                      over the cuts with V u ≤ u

    antitone V                      knownAt u V = V u ⊓ u            knownAt_of_antitone
    antitone C, C t ≤ C (C t)       knownAt (C t) C = C t            knownAt_tests
      and t ≤ C t                   and it is a fixed point of C     knownAt_tests_eq_apply

    any V r and u r                 knownStratAt at r is knownAt     knownStratAt_eq
                                      (u r below) (V r below)
                                    it is consistent at every r      knownStratAt_consistent

    lt well-founded, any T, u       knownAt u (measured lt T) ≤      knownAt_measured_le
                                      T (knownAt u (measured lt T))

* *Monotone.* A cut is *closed* when `V u ≤ u`. What is known at a closed cut is an exact
  solution, the greatest one inside the cut. The two extreme closed cuts are `⊤` and the least
  fixed point, and they give the greatest and the least solution; the least solution is also
  what is known in every closed world. In the open world this is the statement that what is
  known for a monotone `V` is the greatest fixed point (`Lattice.known_generated_eq_gfp`; among
  all knowledges, `Lattice.knownAmong_eq_gfp`). In the logic, at a closed cut what is known
  unfolds exactly (`knownAt_unfold`) and a family valid at itself inside the cut is known there
  (`knownAt_coind_mono`); the open world gives the greatest fixed point (`knownAt_top_eq_gfp`,
  `known_eq_gfp`) and the least closed cut the least one (`knownAt_lfp`). For a `V` of mixed
  variance what is known among all knowledges contains the greatest fixed point of the
  approximation that replaces only the negative occurrences, strictly in general
  (`Lattice.gfp_le_knownAmong_of_mixed`, `Lattice.exists_gfp_ne_knownAmong_of_mixed`). In
  general it is not a fixed point (`Lattice.exists_gfp_env_ne`).
* *Antitone.* What is known at a cut is what passes the cut, within the cut. In the open world
  that is only `V ⊤`, what is valid at every knowledge (`Lattice.known_generated_of_antitone`;
  among all knowledges, `Lattice.knownAmong_of_antitone`), which is of no use for negative
  self-reference. At the cut of what passes a set of tests it is that
  set, and it is an exact solution when the tests pass themselves: the anchored fixed points of
  *Relational tests*, below. The cut is what the open world lacks.
* *Stratified.* For a validity in which a lower component does not mention a higher one, the
  lower knowledge is closed first and the higher is taken at it; the result is consistent
  (`Lattice.tri_consistent`; along a well-founded order, `Lattice.knownStrat`,
  `Lattice.knownStrat_generated_consistent`). With every knowledge admissible it contains what
  is known for the product, strictly in general (`Lattice.knownAmong_tri_snd_le`,
  `Lattice.exists_knownAmong_tri_snd_ne`); with the generated classes the two are not comparable
  (`Lattice.exists_known_generated_tri_snd_not_le`,
  `Lattice.exists_known_generated_tri_snd_not_ge`). A rank mentions the lower ranks exactly and
  itself robustly: the stratification of the tower is not replaced, it confines the quantifier
  to one rank, and a level is closed without reference to the levels above it.
  `Lattice.knownStratAt` is the same with a cut at every rank. If no stratum mentions itself the
  stratified knowledge is the unique solution (`Lattice.knownStrat_eq_of_const`): recursion on
  the rank.
* *Measured.* `Lattice.measured lt T` is a validity that guards each claim by the claims below
  it in a well-founded order: a claim is valid when its judgment `T` holds under the hypothesis
  that the claims below it entail theirs. A knowledge that is consistent for it entails the
  judgment, by induction on the order and with no law of `T` (`Lattice.le_of_le_measured`), and
  so does what is known for it at any cut (`Lattice.knownAt_measured_le`). This is the use from
  inside that the model has: a proof of a claim may run the claims of its own knowledge that are
  below it. It is also what closes a judgment that is a least fixed point, for which there is no
  closing by a guard. In the logic a proposition entails the measured validity of a claim if it
  entails its judgment whenever the claims below it entail theirs (`measured_intro`), a known
  claim entails its judgment at what is known (`known_measured_le`), and the measured validity
  preserves fitting where the judgment does (`fits_measured`, `Model/Combined/Support.lean`), so
  what is known for it can be stored.

#### Recursive blocks at a cut

*Where:* `Model/Labels/Block.lean` (the contract of a block), `Model/Combined/Block.lean` (its
interpretations); note 2, §3.

The names of one rank may be
interpreted together by a monotone operator that preserves fitting at the successor rank (a
`Block`: the monotonicity lemma at the module boundary next to the level certificate). The
contract mentions no knowledge, and an interpretation, which uses both foundations, is knowledge
at a cut. A cut of the block (`Block.Cut`) is, at every rank, a
candidate interpretation that the operator maps into itself and that fits at the successor rank,
and the interpretation at the cut (`blockAt`) is, at each rank, what is known for the operator
in the world closed at the cut. Every interpretation at a cut is a stratified decoder
(`stratified_blockAt`, by `fits_knownAt`), unfolds exactly (`blockAt_unfold`, by
`knownAt_unfold`) and is the greatest solution inside its cut (`blockAt_le`, `blockAt_coind`).
The least and the greatest interpretations are the two extreme cuts: `blockLfp` is the
interpretation at the least closed cut, the least fixed point of the operator
(`Block.Cut.least`), and `blockGfp` the interpretation in the open world (`Block.Cut.top`). That
they are the least and the greatest fixed point, and that the greatest is what is known for the
operator, are theorems (`blockLfp_eq_lfp`, `blockGfp_eq_gfp`, `blockGfp_eq_known`), and through
them the least has induction and the greatest strong coinduction (`blockLfp_ind`,
`blockLfp_ind_strong`, `blockGfp_coind_strong`). The operator may read the
tags of its own rank and quantify over all the labels of that rank, its own included
(same-level impredicative quantification). `Examples/Model/Labels/Lookup.lean` is the note's lookup block: the
least interpretation is exactly the finite lookup chains ending in a native label and refutes
cycles, the greatest admits cycles backed by the persistent tags, the two differ, the meaning of a
lookup name of rank `r` fits at no rank `≤ r` (a strict gain over native storage), and it is used
through invariants. A name-dependent allocation (`inv_alloc_dep`, `invU_alloc_dep`) establishes
the body after the fresh name and its tag are known: a self-referential lookup is allocated from
nothing at the greatest interpretation, and is refuted at the least.

#### Recursive invariant-protected data

*Where:* `Examples/ProgramLogic/Labels/NodeInvariants.lean`.

A name
`node l φ` stands for a HeapLang node `l ↦ (payload, next)` whose interpretation holds the invariant
handle of its successor, a label of the same rank. Nodes for any payload predicate of rank `r`
are allocated, read, updated and traversed (by parameterized coinduction, `pwp_pcoind`, with no
measure and no Löb induction), and two of them are tied into a cycle of invariants at one rank;
from the empty heap the program, with one thread or two, never gets stuck (`pwp_adequacy`).
Native storage cannot do this: along a cycle the ranks of the bodies would descend for ever.

#### Saved propositions

*Where:* `Model/Saved/Saved.lean`; `Examples/Model/Ghost/Saved.lean`,
`Examples/Model/Ghost/SavedSelf.lean`.

A saved proposition is ghost state of its own: an agreement on a label under a ghost name
(`SavedF`), in a world that has the component `GNamed (Over U SavedF)`. `saved r γ c` says that
the ghost name `γ` of rank `r` holds the label `c`, and `savedProp D r γ P` that it holds a label
that the decoder `dec D` reads as `P`. It is persistent, it fits above `r` (`fits_savedProp`),
and rank inference gives it the rank `Rank.succ r`. Agreement is equality of the propositions,
`savedProp D r γ P ∗ savedProp D r γ Q ⊢ ⌜P = Q⌝`, with no later (`savedProp_agree`).
Allocation is a basic update, for any proposition that can be stored at `r` (`savedProp_alloc`,
from `Storable D r P`; `savedProp_alloc_native` for a rank found by instance search): there is no
invariant, no world satisfaction, no mask and no hypothesis on the decoder. The same holds for
saved predicates (`savedPred`, `savedPred_agree`).

A name may mean a proposition about the ghost state of its own rank, so a saved proposition may
speak of the cell that saves it, with no invariant. In `Examples/Model/Ghost/SavedSelf.lean` the
name `γ` of rank `r` means that the ghost name `γ` of rank `r` holds the name `γ`; a cell that
holds its own meaning is allocated (`exists_savedProp_self`), and that meaning does not fit at
`r` (`not_fits_selfD`), so no cell of rank `r` holds it by value. Mutable higher-order ghost
state is derived by indirection, a first-order pointer in the base to the rank and the ghost
name of a saved proposition (`Examples/Model/Ghost/Saved.lean`).

#### Relational tests

*Where:* `Model/Contracts/Antitone.lean` and the files around it; note 3.

For an antitone
`C` on a partial order, `Anchored C t d` collects the hypotheses of the note's Theorem 1: the
tests are members (`t ≤ d`), members pass members (`d ≤ C d`), and whoever passes the tests is a
member (`C t ≤ d`). Then `d = C d = C t`, and `d` is the only fixed point of `C` above `t`. The
candidate usually is a greatest fixed point of a monotone operator (Corollary 2); two roles are
one antitone map on a product; a contract of mixed variance that lies between `d` and `C d` is
`d` (the sandwich). Descent along a projection (`Model/Contracts/Descent.lean`) is what the tower does:
`Fits r` is constancy on the fibres of `proj r`, and a solution selected by Theorem 1 whose test
image fits at `r` is stored at rank `r` (`Model/Combined/Descent.lean`). In the logic the two inclusions
of `d = C d` are *deposit* (the invariant accepts a caller's opaque contract) and *resumption*
(the contract is recovered from the stored body), and the body is returned with no later.

*As knowledge at a cut* (`Model/Contracts/Antitone.lean`). On a complete lattice,
for an antitone `C`, `Anchored C t d` holds exactly when the tests are members (`t ≤ d`), what
passes the tests passes itself (`C t ≤ C (C t)`), and `d` is what is known at the cut of what
passes the tests, `d = knownAt (C t) C` (`Lattice.anchored_iff_knownAt`,
`Lattice.Anchored.eq_knownAt`). When the tests also
pass themselves that knowledge is anchored (`Lattice.Anchored.knownAt_tests`), and an anchored
fixed point is what is known at its own cut (`Lattice.Anchored.knownAt_eq`). It is consistent
and contains what is known in the open world (`Lattice.Anchored.consistent`,
`Lattice.Anchored.known_le`), which is only `C ⊤`. So Theorem 1 is not a second theory. It
constructs nothing: it takes no meet and no join and uses no fixed-point theorem, which is why
it holds on any partial order. It recognizes a given candidate, and on a complete lattice the
candidate is the value of the construction at the cut `C t`. `Lattice.Anchored` stays a
structure of three conditions on a partial order, because Theorem 1 is used on orders that are
not complete lattices (`Lattice.chainRev_limit`, `Lattice.Anchored.cross_self`,
`Examples/Model/Contracts/RelationalTests.lean`). What the library adds is the choice of the
tests and their transport: crossing, passing and preimages, descent, reflection.

#### What the model gives without a program, and where it stops

*Where:* `Examples/Model/Knowledge/StoredUpdate.lean`, `Examples/Model/Knowledge/MeasuredUpdate.lean`;
`Examples/Model/Foundations/TwoClaims.lean`; the negative side in
`Examples/Model/Labels/WorldUpdate.lean` and `Examples/Model/Basics/NegativeFixpoint.lean`.

Two examples test the theory of self-reference with no program: their imports reach the logic,
the invariants, the tower and knowledge, and no language (R4). A third uses knowledge alone, with
no logic and no rank (`TwoClaims.lean`): of two claims, one valid always and one valid exactly
when the knowledge omits it, the first is known and the second is not, though the equation has
no exact solution (`first_known`, `second_not_known`, `no_solution`).

*A stored update* (`StoredUpdate.lean`). Let `b = Rank.succ r`. The validity of a claim is a
masked update over the cut at `b`, at the decoder of the knowledge, with the whole cut as its
mask, so it may open every invariant of rank `r`. World satisfaction at that decoder is on both
sides of its wand, so the validity is of mixed variance, and no variance of it is used. The
stored updates `update r` are what is known for it.

1. *It can be stored.* At a knowledge that fits at `b` the decoder is stratified, so the validity
   fits at `b` (`fits_valid`, by `fits_fupd`), and so does what is known (`fits_update`, by
   `fits_known`). An invariant of rank `r` holds a stored update (`dec_slot_update`), and the update
   opens that invariant when it runs.
2. *Whoever takes it out runs it.* Outside the proofs of claims the decoder is that of what is
   known: a client opens the invariant, takes the claim, closes the invariant, unfolds the claim
   by `known_elim` and runs it (`slot_run`). The closed statement, at `I := Nat` and `r := 0`,
   goes from a pending token to a shot one (`main`, `main_adequate`). The same holds at any cut
   that fits (`fits_updateAt`, `slot_runAt`, by `fits_knownAt` and `knownAt_elim`).
3. *The proof that puts it in cannot run what it finds.* By `known_intro` the update is proved
   at every global knowledge `G`. It opens the invariant that stores it and finds a claim of `G`,
   which it may keep, move and put back (`finish_update`, `copy_update`), and not run: the knowledge
   at which every claim is `True` is global, so a stored claim gives a proof of a claim nothing
   to run (`update_valid_true`, by `known_elim_true`).

*A stored update with a measure* (`MeasuredUpdate.lean`). The claims are the natural numbers,
ordered by `<`, and the validity is the measured validity (`Lattice.measured`) of a masked update
that opens the slots below the claim, invariants of rank `r` that each hold a claim or its
result. The proof of the claim `n + 1` opens the slot `n`, finds the claim `n` of the knowledge
that it is proved against, and runs it by the hypothesis of the measure (`pre_update`,
`pre_stored`, by `measured_intro`). A known claim entails its update (`stored_run`, by
`known_measured_le` of `Model/Regimes/BIMeasure.lean`), a client runs the chain of stored
updates (`client`, `client_nat`), and the stored updates fit at the rank that they open
(`fits_stored`, by `fits_measured`; `slotDec_stored`).

So the model stops at one place. An update stored at rank `r` whose own proof runs a stored
update of rank `r` with no smaller measure, the update that runs itself first of all, is not
available, and it should not be: an update has no step, and such a proof is circular, with
nothing between the assumption and its use, as the paradoxes of invariants opened without a
later are. A step of a program is the guard that admits it, and that is what the program logic
adds (*A claim of a knowledge that is fixed afterwards*). No negative theorem is proved;
`no_negative_fixpoint` and `Examples/Model/Labels/WorldUpdate.lean` (an update relative to a
world is neither monotone nor antitone in it) are the negative side of the same tests.

#### Names at run time: tokens, the heap, scopes

*Where:* `Model/Tokens/`, `Model/Heap/`, `Model/Scoped/Instance.lean`; saved propositions above.

What is known is one proposition, fixed before the program runs. A knowledge can also grow at
run time, and then ghost state names its members. These libraries are not about self-reference;
the program logic uses them in *Static interfaces* and *Instances known in a scope*. Tokens and
the heap are first-order ghost state, components of the base (*Ghost state*, above): they hold
no proposition, and they fit at every rank, so code of every rank holds them.

* *Tokens.* A registry of first-order instance data (`Model/Tokens/RegCam.lean`, the interface
  `TokenG`). `tok γ h` says that `h` is registered in the registry `γ`. It is persistent ghost
  state of rank zero, so it fits at every rank and is stored anywhere; `tokAuth γ hs` is the
  authority and `tokFree` the initial resource of a run. The model
  (`Model/Tokens/TokensTower.lean`, `instTokenG`) is given for any base that has the registry
  algebra as a component (`TokenIn H B`: the algebra itself, or a product that has it on either
  side) and any ghost state `GF`.
* *Invariant families* (`invFam N γ P`). One invariant holds the bodies of all the registered
  instances of a static family `P : H → IProp`. With the token of `h` it opens exactly as
  `invP N (P h)` does (`invFam_acc`); an instance is added at run time (`invFam_register`); for a
  persistent family the token gives the body (`invFam_lookup`). The token has the part of
  Iris's `inv N P`, the handle of the family the part of `wsat`. In the tower the library uses
  both halves of the world: a token, in the base, and an invariant, ghost state of a rank.
* *The heap* is an interface of fractional points-to assertions (`HeapG`, `Model/Heap/Heap.lean`:
  `l ↦{q} v`, with `l ↦ v` the fraction `1`; two fractions of a location agree on the value and
  add up, a load needs any fraction, a store the whole) with a model for any base that has the
  heap algebra as a component (`HeapIn Loc Val B`, `instHeapG`, `Model/Heap/HeapTower.lean`),
  whose atoms have rank zero. It is stated over any types of locations and values; HeapLang is
  its instance.
* *Scopes.* The registry, the heap and the decoder lifted to the logic of monotone predicates
  over a preorder of scopes, with world satisfaction and the masked update computed pointwise
  (`registryMonPred`, `heapGMonPred`, `liftDec`, `wsat_liftDec`, `monPred_at_fupd_liftDec`).

### Part II: the program logic

#### The judgment

*Where:* `ProgramLogic/Judgment/Core.lean` (the step), `ProgramLogic/Judgment/Iface.lean`, `ProgramLogic/Judgment/Closure.lean`,
`ProgramLogic/Judgment/Judgment.lean`; `ProgramLogic/Judgment/WeakestPre.lean` imports them and gives the overview.

Over any language of Iris-Lean (`Language`), any registry and
any decoder. The step functional `wpPre S d` is that of Iris with the laters removed. There is one
partial weakest precondition. Besides the mask, the expression and the postcondition it has a
*world* (a domain `S` of invariant names and a decoder `d` from labels to propositions), an
*interface* `J` (`Iface`: a monotone operator on families of configurations, the specification of
the operations that the program uses and does not implement, those of the components it is
linked with later), and two *hypotheses*, families of configurations: `r`, which may be assumed
at once, and `g`, which may be assumed after a step.

    gwp S d J r g E e Φ := gpaco (wpStep S d J) (wpClo S d) r g (E, e, Φ)
    wpStep S d J W (E, e, Φ) = fupd S d E E (wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ))
    wpClo S d W = bindClo W ∨ weakenClo S d W ∨ fupdClo S d W
    pwp S d J X E e Φ := gwp S d J ⊥ X E e Φ

It is the greatest fixed point of "a step of the program, or an operation of `J`", *up to* the
closure of bind, consequence (with the mask) and masked update, by generalized parameterized
coinduction (`ProgramLogic/Coinduction/GPaco.lean`). Since the three constructions are in the closure, their
rules hold at any hypotheses and against any interface, with no law asked of the interface
(`gwp_bind`, `gwp_strong_mono`, `gwp_wand`, `gwp_frame_left`, `gwp_mask_mono`, `fupd_gwp`). A
step of the program and a call of an operation both release the guarded hypothesis: their
continuations are at `gwp S d J g g` (`wpPre_gwp`, `iface_gwp`). Coinduction is a Lean-level
rule, `gwp_cofix`: a family is in the judgment at the guarded hypothesis `g` if it is at every
guarded hypothesis `g'` that contains `g` and the family. After a step the family is usable
under any evaluation context, so a recursive call need not be in tail position. The hypotheses
and the interface are one mechanism (`gwp_iff_pwp_const`: a hypothesis usable at once is a
constant interface). A plain specification is `pwp S d J ⊥ E e Φ`; it is usable under every
hypothesis (`pwp_of_bot`). The empty interface `∅` gives the closed weakest precondition, the
only one adequacy speaks of.

An interface is *composable* (`Iface.Composable`) when its operations may be issued under an
evaluation context with a frame and it is monotone in the mask (`Iface.MaskMono`). That makes
the closure compatible with the step (`wpClo_wcompatible`), so the judgment at the empty
hypotheses is the plain greatest fixed point (`pwp_eq_gfp`): it unfolds (`pwp_unfold`), over a
cut it fits at the cut (`fits_pwp_bot`), and it has the bind whose continuation is in the
guarded hypothesis (`gwp_bind_guarded`). The inversion at a value (`pwp_value_inv`) asks in
addition that the interface has no operation at a value (`Iface.NotValue`). The empty
interface has both properties, a union of interfaces that have them has them, and so does the
interface `CallSpec.iface` of a specification of calls. Nothing else needs either.

*Simulation* (`ProgramLogic/Coinduction/Simulation.lean`). Let `ρ` be a map with a right adjoint from the
families of one judgment to those of another that sends the closure into the closure.
`gpaco_sim`: if the image of a step from *any* family is a judgment of the target whose guarded
hypothesis is the image of the family, then `ρ` maps judgments to judgments at all hypotheses.
With no condition on the interface it gives the monotonicity of the judgment in the world, the
interface, the hypotheses and the mask at once (`gwp_mono_world`) and the change of interface
under a persistent proposition (`gwp_mono_iface_pers`). `gpaco_bot_sim`: for the judgment at
the empty hypotheses it is enough to simulate one step *from that judgment*, and no
compatibility of the closure with the step is used (`pwp_bot_sim`). It gives linking.

*Linking* turns a `pwp` against `J` over `S`, with persistent handles `R` of invariants named
in a set `T`, into one against a residual interface over `S ∪ T` at the same mask, once every
operation of `J` is implemented there by a judgment whose guarded hypothesis is the client's
judgment with the handles. `pwp_link_frame` holds for every interface, with no law: the
operations are implemented at every mask at which the interface offers them. `pwp_link` asks
the implementation only at the masks that contain `T`, for an interface that is monotone in
the mask (without that it is false: an operation offered only at the empty mask), and
`CallSpec.pwp_link_call` is its form for calls, with an obligation per call that mentions no
evaluation context. Nothing relates `S` and `T`: when `T ⊆ S` the link stays in the same world.
The implementation hands control back to client code in tail position (`linked_intro`) or runs
it under its own evaluation context (`linked_intro_ctx`). The total `twp` is the least fixed
point of the step functional (induction, `twp_ind`); `twp ⊢ pwp`. A forked thread runs at the
mask `S`. Against the empty interface with no hypothesis the judgment is a fixed point of the
step functional itself (`pwp_empty_fp`), which is what adequacy unfolds: there is no second,
closed judgment.

#### Composition

*Where:* `ProgramLogic/Judgment/World.lean`, `ProgramLogic/Judgment/CallSpec.lean`, `ProgramLogic/Judgment/Call.lean`, `ProgramLogic/Judgment/Link.lean`,
`ProgramLogic/Judgment/Implements.lean` (`ProgramLogic/Judgment/Compose.lean` imports them and gives the overview),
`Model/Inv/WorldOrder.lean`, `Model/Labels/Signature.lean`, `Model/Labels/OpenBlock.lean`.

Each
parameter of `pwp` has an order, and `pwp` is monotone in all of them at once.

* *Interfaces* form a lattice (`∅`, `∪`, `≤`; containment in a union is found by instance search,
  `Iface.Sub`). Specifications of calls have `∅` and `∪` too, and the interface
  `CallSpec.iface` of a specification of calls is composable. Bind, consequence and framing hold
  against every interface; composability is asked only where a judgment is unfolded, stored
  over a cut, or continued by a guarded hypothesis under a bind.
* *Worlds* are ordered by extension (`SubWorld S d S' d'`): the domain grows and every masked
  update of the smaller world is one of the larger. Two facts give extensions: inclusion of
  domains, and *locality of the decoder* (world satisfaction over `S` reads the decoder only at
  the labels that names of `S` admit, `Registry.tag_admits`; so decoders that agree there,
  `DecAgree`, give the same world). Worlds with compatible decoders have a common extension over
  the union of their domains (`SubWorld.exists_join`).
* *One theorem* (`pwp_mono_world`; `pwp_weaken`, `pwp_sub` in the form clients use): a
  specification proved in a world, at a mask, holds in every larger world, against every larger
  interface, at every larger mask, with no disjointness condition and no condition on the
  interface. A library states its specifications once, in the smallest world.
* *Implementations* compose (`CallSpec.Implements`): the implementations of a union of call
  specifications are the unions of implementations (`Implements.union`); a library whose
  operations are closed programs implements its specification against every residual interface
  (`Implements.of_closed`); a first-order specification (no callback, `CallSpec.FirstOrder`)
  passes through the link of another library untouched (`Implements.pass`), and one with
  callbacks passes as its shift (`CallSpec.Shift`). Hence partial linking
  (`CallSpec.pwp_link_residual`, `CallSpec.Impl.of_shift`) and the simultaneous linking of
  libraries whose callbacks call each other (`CallSpec.pwp_link_union`). An implementation may
  run a client's callback under its own evaluation context, between two pieces of its own code
  (`linked_intro_ctx`). A handle that is an existential, or carries a pure fact, implements what
  its components implement (`Implements.exists_handle`, `Implements.pure_handle`).
* *By interface or by handle.* A proof of code that calls the operations of `C` needs one rule,
  the rule of a call (`CallSpec.gwp_call`). `C.Callable S d J T R` is that rule over `S` against
  `J`, from a persistent handle `R`, at the masks that contain the names `T`. An interface that
  contains `C.iface` gives it (`Callable.of_sub`); so does the handle of a library whose calls
  are closed programs (`Callable.of_closed`, `Lock.callable`), or of one that has its own
  rule from the handle (`WithLock.callable`, an operation that runs a callback). A
  library built on another states its operations once, from `Callable` of the lower one. By
  interface the lower library stays in the residual interface and is linked later: the way for
  code that cannot hold its handle (code at the rank of the lower library's invariant, or
  stored there). By handle the two are one library with one link, and the upper one needs no
  interface for the lower. The task queue is the lock library's client in this way
  (`Examples/ProgramLogic/Library/LockedQueue.lean`: `gwp_put`, `gwp_take` from a callable lock, for any element;
  `Examples/ProgramLogic/Library/TaskQueue.lean`: `put_spec_of_callable`, `take_spec_of_callable`, then
  `queue_implements` by handle and `queue_implements_iface`, `queue_link_two` by interface), and
  `modify` on `withLock` on a lock is one library, where the lower library runs a wrapper of
  the upper one that runs the client's function (`Examples/ProgramLogic/Library/ModifyOnWithLock.lean`).
* *Decoders of separate libraries* combine by a sum of signatures of names, in the style of
  "data types à la carte" (`LabelIn`, `SubBlock`, `SubBlock.sum`, `SubBlock.Solves`): a library
  is stated against any ambient signature that contains its names and any decoder that solves
  its block, and a program takes a solution of the sum. Their ghost state combines by a product
  of components (`GProd`, *Ghost state*).
* *What it does not give.* `pwp` is not monotone in the decoder alone (the decoder occurs on
  both sides of every masked update): the rule is agreement on the labels that the names of the
  domain admit, for every interface and hypothesis (`gwp_congr_dec`). An implementation is
  stated for one client domain; a client over a smaller domain is weakened to it first, and a
  closed program is lifted after linking. Libraries that store callbacks at the same rank are
  linked at once, not one after the other. The total `twp` has no interface.

#### The parameters of `pwp`, and the layer that fixes two of them

*Where:* `ProgramLogic/Level/Level.lean` (the class `LabelGS` is in `Model/Ghost/Labels.lean`).

Of the
world `(S, d)` and the interface `J`, a proof author chooses one.

* The *decoder* is never chosen in a proof. It is a constant of the development, assembled from
  the libraries of names the program uses. The class `LabelGS I B GF U` fixes it: a stratified
  interpretation of the names of the development, found from the type of propositions. It is
  not a class of invariants, and a saved proposition reads the same interpretation. The world
  is a parameter of the development as `Σ` is in Iris: a statement asks for the components it
  uses, `[InvIn GF U]` for invariants (as `invGS` in Iris) and `[HeapIn Loc Val B]` for the
  heap.
* The *domain* is only ever a cut: a *level* `b`, the rank below which the code may open
  invariants. The level matters when a specification is itself stored at rank `b`; otherwise any
  level above the invariants the code uses will do, and the level may be raised (`pwpAt_mono`).
* The *interface* is the real parameter. It is empty for code that only calls libraries below
  its level, and non-empty exactly when code at level `b` calls an operation that is implemented
  with invariants of rank `b` or more: a reentrant callback, the context switch.

So a specification has two coordinates, a level and an interface: `pwpAt b J X E e Φ` is
`pwp (cut b) (dec LabelGS.interp) J X E e Φ`. In this form the layer has monotonicity in the level,
the interface and the mask (`pwpAt_mono`, `pwpAt_sub`), fitting at the level (`fits_pwpAt`),
invariants at a level (`invP_alloc_level`, `invP_acc_level`), implementations at a rank
(`CallSpec.ImplementsAt`), the linking of a library of rank `r` into every level above it
(`CallSpec.pwpAt_link`, `pwpAt_link_union`, `pwpAt_link_same_level`) and adequacy
(`pwpAt_adequacy`). The queue and lock tests are stated in it. The generic `pwp S d J X` stays
underneath: the order on worlds and the locality of the decoder are the metatheory that
justifies the layer, and one test (`Examples/ProgramLogic/Compose/TaskQueueWorlds.lean`) still uses them directly, to
move a specification between two decoders.

#### Adequacy

*Where:* `ProgramLogic/Judgment/Adequacy.lean`, `ProgramLogic/Judgment/Total/Adequacy.lean`
(inside the logic), `ProgramLogic/Level/Adequacy.lean` (in the model).

Adequacy has two halves. The half inside the logic is generic (`ProgramLogic/Judgment/Adequacy.lean`: preservation along
steps, progress, postconditions). The half in the model is in the tower (`ProgramLogic/Level/Adequacy.lean`):
from ownership of a valid base, `pwp_adequacy` gives that no reachable thread is stuck and that the
result satisfies the postcondition, the invariance corollaries give facts about reachable states,
and `twp_total` gives that the thread pool is strongly normalizing (every execution is finite,
forked threads included). No step counting, credits or laters occur. The half in the model also
holds on the flat world of `Model/Inv/Flat.lean`, with no rank (`Flat.fupd_soundness_mask`);
with the generic half it makes a closed judgment over all names safe from the empty heap, at
any decoder (`CallbackFlat.flat_safety`).

#### Stored judgments as knowledge

*Where:* `ProgramLogic/Stored/Judgment.lean` (the stored judgment),
`ProgramLogic/Combined/Stored.lean` (over a cut in the tower).

The judgment that is stored is defined as what is known for the step of the program,
`stored S d J := known (wpStep S d J)`: the claims are the configurations, and a configuration
is valid at a knowledge when it takes a step of the program into configurations of that
knowledge. The step is monotone, so this is the regime in which what is known is exact: the
stored judgment is the greatest fixed point of the step (`stored_eq_gfp`), so the judgment at the
empty hypotheses against a composable interface (`stored_eq_pwp`). It fits at its cut because
it is the judgment and the judgment fits (`fits_storedAt`, by `fits_pwp_iface`). It is knowledge
in the open world, and the total judgment is knowledge at the least closed cut.

    stored S d J  =  knownAt ⊤ (wpStep S d J)                          stored_eq_knownAt
    twp S d       =  knownAt (lfp (wpPre S d)) (wpPre S d)             twp_eq_knownAt

So the two judgments are the two extreme cuts of one validity each, as the two interpretations
of a block are: partial correctness is knowledge in the open world, and total correctness is
knowledge at the least closed cut. The definitions of `gwp` and `twp` do not depend on this:
they are in the core of the program logic, which does not import the regimes, and these are
theorems about them. Over a cut in the tower, which uses both foundations
(`ProgramLogic/Combined/Stored.lean`), a stored judgment is kept at a rank
(`storedAt_eq_pwpAt`) or as a floor (`storedAt_floor`; the floor of the judgment itself,
`pwpAt_floor`, is in `ProgramLogic/Level/Level.lean` and uses no knowledge; *The floor*,
above). The same induction on the generation, at a validity of mixed variance, stores a claim
(`Claims.AtLevel.fits_known`, below).

#### Static interfaces

*Where:* `ProgramLogic/Judgment/Licence.lean` (families over tokens, from an instance to its family),
`Model/Tokens/Tokens.lean`, `Model/Tokens/InvFam.lean`.

An
interface that mentions a run-time value (the interface of the one queue `q`) fixes the instances
of a library when the program is linked. An interface need not: instances are created *through*
a fixed interface, as invariants are allocated through world satisfaction in Iris.

* *Tokens and invariant families* (*Names at run time*, in Part I). `tok γ h` is a persistent
  token of rank zero for a registered instance `h`, and `invFam N γ P` one invariant that holds
  the body `P h` of every registered instance (`invFam_acc`, `invFam_register`).
* *Families of call specifications.* `CallSpec.family tok C` is "a call of `C h`, for some `h`
  whose token is given". Implementations of the instances, with a lookup from a token to the
  handle of its instance, implement the family (`Implements.family`); the same holds for
  interfaces that are not specifications of calls (`Iface.family`, linked by `pwp_link` like any interface). Creation
  is one more call of the library: its implementation allocates the invariant of the new
  instance and registers it.
* *Clients.* Under the token of `h`, a judgment against the interface of the instance `h` is a
  judgment against the family (`gwp_of_instance`): a persistent proposition is carried into
  every step, forked thread and callback (`Iface.PersFrame`, `gwp_mono_iface_pers`). So the
  client lemmas stated per instance are used as they are.
* *What is static.* Per development, as `Σ` is in Iris: the libraries, the shape of their
  specifications, and the tables of propositions that instances are indexed by. *What is
  allocated at run time:* the instances; code passed through a call, with any specification at
  the client's level; and, through a table of saved predicates, specifications that are the
  floors, at a rank below the level, of arbitrary propositions. A proposition of the level `b` itself is not
  instance data chosen at run time (the handle of a saved proposition of rank `b` has rank
  `Rank.succ b`): it comes from a table.

Three libraries are in this form. The *task queue* (`Examples/ProgramLogic/Static/TaskQueueStatic.lean`): `init`,
with its fork, is the creation operation, the handle of the library is one master invariant
allocated before the program starts, and a program that creates queues and uses them is one
proof against one interface, linked once; the number of queues need not be known at linking.
*Closures* (`Examples/ProgramLogic/Tokens/Closures.lean`): one interface with two operations, the creation of a
closure at an entry of a specification table and the call of a registered closure through its
token; the body of a function is proved once and may assume the function's own token, so
recursion goes through the token with no later, and recursion through the store (Landin's knot)
needs only an invariant of rank zero. The table also has *one-shot* entries (`fnCreateOnce`,
`fnCallOnce`): the slot of a one-shot key holds the body's judgment, not under `□`, or the
entry's exclusive *ticket* (`TicketG`, handed out once with the token), and a call exchanges
them, as the kernel's store exchanges a record and a token; token and ticket have rank zero
whatever the body owns. `Examples/ProgramLogic/Tokens/OneShot.lean` is a queue of one-shot tasks whose tasks own
judgments of the table's level while the queue stays at rank zero (`submit_spec` for every
resource, `mainO_safe`); a used entry is not armed again (a new closure is a new entry). The
*lock*, whose protected resource is an entry of a
table (`Examples/ProgramLogic/Static/LockStatic.lean`), composed with the queue.

#### How a resource refers to code

*Where:* `Examples/Model/Basics/NegativeFixpoint.lean`, `Examples/ProgramLogic/Library/LockedQueue.lean`, `Examples/ProgramLogic/Tokens/TokenQueue.lean`, `Examples/ProgramLogic/Tokens/TokenQueueClient.lean`, `Examples/ProgramLogic/Tokens/TokenQueueTwo.lean`.

A resource that holds a
judgment against an interface (the content of the storing queue holds `taskWp r J f a`) fixes
that interface when its invariant is allocated, since the body of an invariant never changes.
Two constraints follow, both on order. Everything a stored task calls through an interface must
be nameable when the store is created: two storing queues whose tasks put into each other link
(`queue_link_union`), and cannot both come from `init`. And a stored task cannot take, through an
interface, the lock whose resource holds it: the resource would occur to the left of a wand in
its own definition, and no definition closes that circle. A proposition equivalent to the
persistent statement that it entails `Q` proves `Q` (`curry`), so no proposition is equivalent
to the persistent statement that it entails falsity (`no_negative_fixpoint`); a step-indexed
logic writes the same equation with a later and solves it by contractiveness. Here a resource
refers to code in one of three ways, each monotone (a fourth, a claim of a knowledge that is
fixed afterwards, is the next subsection, and the formula language of the subsection after it
gives the claims of a rank one shared language; the table of *One scheme* reads the four, and
the other devices, as one scheme):

* as a *floor* (`floor r Q`), when the code uses only what has a rank at most that of the
  store: no interface and no table (`Examples/ProgramLogic/Stored/StoredCodeFloor.lean`, `TaskQueueFloor.lean`);
* through the family of an *interface*, which occurs only positively: the code calls an
  operation and does not hold the resource of its implementation; the interface is fixed when
  the store is created (`Examples/ProgramLogic/Library/TaskQueue.lean`);
* as a *token* of a code table, with the first-order precondition of the call: the resource
  holds a name of the code, and the one table (the closures table, a static interface) holds
  the judgments.

The task queue shows them side by side. Its programs never look at an element, so `put`
and `take` are proved once, for any element predicate `T`, from a callable lock whose resource
is the content `∃ ts, c ↦ ts ∗ [∗list] t ∈ ts, T t` (`LockedQueue.gwp_put`, `gwp_take`; the
handle `LockedQueue.isQueue r N q T`, its allocation and `init`). The four queues of the
examples are this queue at four element predicates: a judgment (`TaskQueue.taskRes r J`), a
floor of a judgment (`TaskQueueFloor.taskResF`), a token with its precondition
(`TokenQueue.taskTok γ Pre`), and a claim of a knowledge (`TaskQueueKnown.element`, next
subsection). They differ in the rule for running an element, and in what has to exist before
the queue.

With tokens a queue of tasks is a first-order data structure used by its handle,

    taskTok γ Pre t    :=  ∃ f a x, ⌜t = (f, a)⌝ ∗ fnTok γ f x ∗ Pre x a
    isTQ s N γ Pre q   :=  ∃ l c, ⌜q = (#l, #c)⌝ ∗ isLock s N #l (∃ ts, c ↦ ts ∗ [∗list] t ∈ ts, taskTok γ Pre t)

with the programs of the storing queue unchanged. Its content has the rank of the
preconditions whatever code the tokens name; it has no interface of its own, no implementation
statement and no link. `put` and `take` hold against every interface at any hypotheses
(`put_spec`, `take_spec`); `runTask`, the worker and `init` call a token, so they ask that the
interface contain the table's (`runTask_spec`, `worker_spec`, `init_spec`). The handle mentions
no interface, so a queue is created before or after anything its tasks call: a stored closure
takes a lock created after the queue and its running worker, and puts itself back by its own
token, taking the lock that protects the queue that stores it (`mainT_safe`); two queues are
created by `init` one after the other and their tasks put into each other (`mainTwo_safe`). The
costs: code is registered where a closure expression is evaluated, which a proof must step to
exactly (`hl_pures_to_closure`); the table stores bodies persistently, so a task that owns
resources carries them in its precondition; and the table's parameters are given at each use.

#### A claim of a knowledge that is fixed afterwards

*Where:* `ProgramLogic/Knowledge/Claims.lean`, `ProgramLogic/Knowledge/ClaimsTotal.lean`, `ProgramLogic/Combined/Claims.lean`, `Examples/ProgramLogic/Knowledge/StoredTask.lean`, `Examples/ProgramLogic/Knowledge/StoredTaskTotal.lean`, `Examples/ProgramLogic/Knowledge/TwoLevels.lean`, `Examples/ProgramLogic/Knowledge/KnotFactorial.lean`; with no rank, and then on the tower, `Examples/ProgramLogic/Foundations/`; the closing in `ProgramLogic/Coinduction/Closing.lean`; the theory in `Model/Knowledge/` and note 4.

A fourth way puts a proposition where the judgment would be, and no table: consistent knowledge
(*Knowledge at a cut*, in Part I) at the judgment. A family of *claims* is indexed by a type `C`: the
claim `c` is about an expression, a mask and a postcondition. A *knowledge* is a family
`G : C → PROP`, and the decoder is a function of it: the body of an invariant holds `G c` where
it would hold the weakest precondition of `c`. For a fixed `G` nothing is circular. The claim
`c` is *valid at* `G` (`Claims.valid`) when its expression takes a step of the program into
`pwp`, over the decoder at `G`, against the *licence* of `G` ("run a claim": from `G c`, the
expression of `c` returns values that satisfy its postcondition; the "external call" of
relation transition systems) joined with an ambient interface `J` of operations that are linked
later. Validity is of mixed variance in `G`, so the equation `G = valid G` is not solved.
`A.known S J` is what is known for this validity. It has no parameter and no side condition:

    A.known S J c   ⊣⊢   ∀ G, ⌜A.Global S J G⌝ → A.valid S J G c
    A.known S J c   ⊢    pwp S (A.dec (A.known S J)) J ⊥ (A.mask c) (A.expr c) (A.post (A.known S J) c)

(`known_iff`, `Claims.known_pwp`). The second line is the closing. Over a consistent knowledge a
run of a claim takes the step of its validity and continues as client code, so one step of the
relative judgment is a plain judgment (the licence law, `Claims.Consistent.wpStep_iface`), and
the closing theorem removes the licence (`Claims.Consistent.pwp_close`), against any ambient
interface. This is the guard, the one thing that the program logic adds to the theory of Part I:
the judgment relative to a consistent knowledge whose licence law holds is a plain judgment
(`Lattice.Consistent.sound`, an instance of the closing theorem at the identity,
`Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`). Consistency is also an
implementation of the licence in the sense of linking, with no handle and no new name
(`Claims.Consistent.impl`), so linking removes the licence together with the interfaces of
other libraries. The step in the definition of validity is needed: without it every claim is
valid by running itself (`Claims.pwp_of_claim`), as the consistency of relation transition
systems asks that related functions beta-reduce to related expressions. Outside the proofs of
claims no licence is seen: a claim that is known is run at any hypotheses, against any
interface that contains `J` (`Claims.known_gwp_run`).

A claim is established by a proof that is parametric in the global knowledge
(`Claims.known_intro`, `Claims.known_intro_pure_step`; by coinduction on the knowledge,
`Claims.known_coind`, `Claims.known_fix`). Against `G`, a claim found in an invariant can be run
(`Claims.gwp_run`) and can be deposited in an invariant, and nothing else is known of it; a
claim that is known is a claim of `G` (`Claims.Global.le`); and `G` has whatever validity and
meets preserve.

The tower contributes one such property, and nothing else (`ProgramLogic/Combined/Claims.lean`). For a family of
claims at a level `b` (`Claims.AtLevel`), validity over the cut at `b` maps the knowledges that
fit at `b` to knowledges that fit at `b` (`Claims.AtLevel.fits_valid`), and they are closed
under meets, so every global knowledge fits at `b` and so does what is known
(`Claims.AtLevel.fits_global`, `Claims.AtLevel.fits_known`, by `fits_generated` and
`fits_known` of the model). At `b = Rank.succ r` what is known
is the body of a label of rank `r`, and its weakest preconditions are over the cut at
`Rank.succ r`: an invariant of rank `r` holds weakest preconditions that open the invariants of
rank `r`, that invariant included.

In `Examples/ProgramLogic/Knowledge/StoredTask.lean` a cell of rank `r` holds a value `t` with `□ isTask r t`,
where `isTask r` is what is known at the level `Rank.succ r` and `isTask r t` gives the closed
`pwp` of `t #()` over the cut at `Rank.succ r` (`isTask_pwp`). The knot `λ _, (!l) #()` is a
task, from the handle of the cell and whatever the cell holds (`knot_isTask`); the task
`rec f _ := l ← f` stores itself, by coinduction on the knowledge (`storeSelf_isTask`); a
program that stores the knot in the cell and runs the cell is safe from the empty heap
(`main_safe`), also next to a thread that stores tasks for ever (`mainPar_safe`). The handle of
the cell has the rank `Rank.succ r` and its floor at `r` is `False` (`floor_cellInv`), so
neither native storage nor a floor stores the specification of the knot at the rank of the
cell.

In `Examples/ProgramLogic/Knowledge/KnotFactorial.lean` a claim has an argument and says what is returned. A
claim is a pair `(f, n)`, about the call `f #n`, with the postcondition that the value is the
factorial of `n`; the cell holds a function with its claims at every argument. The function
`λ n, if n = #0 then #1 else n * (!#l) (n - #1)` computes the factorial by calling whatever the
cell holds: Landin's knot. From the handle of the cell it has its claim at every `n`, with no
induction on `n` (`fact_isFact`): against a global knowledge, after the β-step, the proof reads
the cell, runs the claim `(f', n - 1)` of what it finds by the licence, and multiplies. The
recursive call is not a claim that was established before; it is a claim of the knowledge that
the proof is parametric in, and the step makes the circle sound. The program that stores the
function in a fresh cell and calls the content of the cell at `#5` returns `#120` if it returns,
from the empty heap (`main_result`); the invariant of the cell is allocated after the store,
from a body that uses its own handle (`invU_alloc_self`). The knot `λ n, (!#l) n` has the same
claims (`knot_isFact`): this is partial correctness. With the claims ordered by their argument,
the same family and the same proof, with the hypothesis that the claims below run in place of
the licence, give total correctness (`fact_isFactT`), and the program terminates (`main_total`).
The order excludes the knot, which runs the claim at its own argument.

In `Examples/ProgramLogic/Library/TaskQueueKnown.lean` the task queue holds claims. An element is
a task `(f, a)` with a claim of the knowledge about the call `f a` (`TaskQueueKnown.element`), for
any family of claims whose decoder reads the name of the queue's invariant, at every global
knowledge, as the lock over such elements (a layout). The body of the invariant holds claims of
the knowledge, not propositions of the rank of the queue, so the claim of a task is proved from
the handle of its queue, and **a task owns the handle of its own queue** (`Layout.forever`,
`Layout.counter`), which no queue of judgments or floors allows
(`LockedQueue.not_fits_isQueue`); the closed program is safe from the empty heap
(`TaskQueueKnown.main_safe`). The lock is not proved again: `acquire` and `release` are proved
once for every accessor of the lock (`Lock.Access`), and the invariant of a name that the decoder
reads as the body of the lock is one (`Lock.Access.of_invU`), beside the lock invariant itself
(`Lock.Access.of_invP`).

Levels are strata (*The regimes of a validity*, in Part I). A claim that is known at a level is a weakest precondition
in every larger world, a larger cut at a decoder that agrees below the smaller one, against
every interface and with no licence (`Claims.known_gwp_weaken`), so it is a claim of every
family of claims over such a world (`Claims.known_le_known`). In
`Examples/ProgramLogic/Knowledge/TwoLevels.lean` a low cell has the rank `r` and a high cell the rank
`Rank.succ r`. The knowledge of the low level is `StoredTask.isTask r`, closed in `StoredTask`
with no reference to a higher level. The decoder of the high level reads the low cells by
`isTask r`, a constant, and the high cells by the knowledge `G₂` that a proof is parametric in
(`cellDec2`); `isTask2 r` is what is known for it at the level `Rank.succ (Rank.succ r)`, and
the pair is the stratified knowledge of the theory (`isTask_tri_consistent`). *Exact across
levels:* at every `G₂` the low cell holds a task of the low level (`cellDec2_isTask`), which a
proof of the high level runs as a closed specification (`isTask_gwp2`, `gwp_run_low`); it
stores into the low cell with the theorems of the low level as they are (`storeKnot_isTask2`
uses `StoredTask.knot_isTask`), and a task of the low level is a task of the high level
(`isTask2_of_isTask`). *Robust within a level:* the content of the high cell is a claim of
`G₂`, and it is run by the licence (`gwp_run_high`). The task that runs the low cell and then
the high cell, stored in the high cell, is a knot of the high level over a knot of the low
level (`runBoth_isTask2`), and the closed program is safe from the empty heap (`main2_safe`).
With one knowledge for both cells, a proof would know of the content of the low cell only that
it can be run, and the theorems of `StoredTask` would be about another knowledge.

For total correctness the coinductive closing is not available, and it must not be: the knot is
a consistent claim and it diverges. The claims then carry a well-founded order, and a claim runs
only the claims below it (`ProgramLogic/Knowledge/ClaimsTotal.lean`): `Claims.tvalid` is the measured validity
(`Lattice.measured`) for `twp`, the `twp` of `c` over the decoder at `G` under the hypothesis
that the claims of `G` below `c` entail the `twp` of their expressions (`Claims.RunsBelow`; no
interface is needed), and a claim that is known is a `twp` by induction on the order
(`Claims.tknown_twp`; it fits at its level, `Claims.AtLevel.fits_tknown`). The order constrains
which stored code a stored judgment runs, not which invariants it opens. In
`Examples/ProgramLogic/Knowledge/StoredTaskTotal.lean` the cell holds tasks of measure `0`; the task that
stores itself has measure `0`, is stored in the cell and overwrites the cell
(`storeSelf_isTaskT`); the task that runs the cell has measure `1` (`runCell_isTaskT`) and is
not stored in the cell; the program terminates from the empty heap (`mainT_total`).

What the ranks are for here. Soundness does not need them: the rules of an invariant of a name
hold at any decoder (`invU_alloc` and `invU_acc` do not ask for `Stratified`), `Claims.known_pwp`
has no hypothesis, and adequacy holds at any decoder. The examples of
`Examples/ProgramLogic/Foundations/` show it in four steps.

1. *One proof, against an interface* (`Callback.lean`). A callback that stores itself in a cell
   and runs the previous occupant is a task (`Realizes.exchange_task`), and a closed program that
   uses it has a closed judgment (`Realizes.demo_closed`), in any logic with a registry of
   invariants and a heap, for any layout of names, labels and decoder that realizes the
   interface: at the global knowledges the decoder gives the label of a cell its body
   (`Layout.Realizes`). The proof never mentions a rank.
2. *With no rank* (`CallbackFlat.lean`). On the flat world of `Model/Inv/Flat.lean` the label of
   a cell is its location and the decoder at a knowledge is the body, so the layout realizes the
   interface by `rfl` (`CallbackFlat.realizes`), and the program is safe from the empty heap
   (`CallbackFlat.demo_safe`). This is a closed program theorem by consistent knowledge with no
   rank anywhere.
3. *On the tower* (`CallbackTower.lean`). The same proof is closed at a level of the tower. The
   decoder reads the knowledge through a floor at the rank of each cell, so it is stratified at
   every knowledge; every global knowledge fits at the level (`fits_generated` in
   `Model/Combined/Support.lean`), so there the floors disappear and the layout realizes the
   interface (`CallbackTower.realizes`, `CallbackTower.demo_safe`). What the ranks add is native
   storage next to the names: a client keeps an arbitrary private proposition next to a task in a
   native invariant one rank up (`CallbackTower.outer_alloc`, `CallbackTower.outer_run`), and the
   body at what is known is stored both ways (`CallbackTower.both_routes`,
   `CallbackTower.save_both`).
4. *The floors are not seen* (`CallbackDecoder.lean`). At rank `0` the validity with the floors
   and the validity with none agree at the knowledges that fit, so they select the same tasks
   (`CallbackDecoder.same_tasks`, by `same_on_support`), and the decoder with no floor is
   stratified at the tasks (`CallbackDecoder.simple_stratified`). The comparison is on one
   carrier and at the first rank.

The floor in the decoder and the fact that what is known fits are what keep the decoder
stratified, so that world satisfaction still fits (`fits_wsat`), judgments over the same decoder
are still stored natively or as floors, and a claim is a proposition of a known rank. In the
tower the rank of a stored judgment does two jobs: native storage, and ordering a stored
judgment below the invariants that it opens. The knowledge does the second for claims and
leaves the first as it is.

The costs. Only the inclusion `known ≤ valid known` holds: a claim that is valid at `known`
and not at the global knowledges above it is not in `known` (on a lattice,
`exists_gfp_env_ne`). A claim is an index of a first-order type with one shape of
specification, fixed with the decoder as the labels are (no table of propositions contains
every proposition, `exists_not_entry`). A proof against `G` is as a proof against an
interface, and the lemmas that it uses about the invariants that hold claims are stated at an
arbitrary global knowledge. The licence is for running code: there is no closing by a guard for
a stored view shift, which has no step to guard it, and in the model a proof of a claim runs a
stored update only below a measure (*What the model gives without a program*). Compared with a token: no ghost table, no
registration where a closure is evaluated, a claim may own resources (`Claims.known_intro`
holds for any `P`), and the total form has no counterpart with tokens, since `twp` has no
interface.

#### A language for the contracts of a rank

*Where:* `ProgramLogic/Formula/` (`Formula.lean`, `Code.lean`, `Logic.lean`, `Binders.lean`,
`Invariants.lean`, `Import.lean`, `Replacement.lean`), `ProgramLogic/Knowledge/Positions.lean`,
`ProgramLogic/Knowledge/Replacement.lean`; `Examples/ProgramLogic/Formula/`,
`Examples/ProgramLogic/Modules/`; the plan in `docs/syntax/cris-syntax-plan.md`.

A claim stored at the rank `r`, about code that opens the invariants of the rank `r`, needs a
name of the rank `r` and a decoder that reads it at every knowledge. The examples of the previous
subsection each write their own. Libraries verified apart need one: a queue stores a contract
that the author of a callback and a client must read. The formula language is that one
signature, one layer above the combination of the two foundations. Its directory is combined
(R6); it is not a third foundation, it has no flat realization, and everything in it is proved
from the model and the claims. It is open: a world chooses the operations that it has, and a
library is proved without knowing the others. The pattern of its fragments, of their membership
in a signature and of the local reduction law follows the extensible syntax of CRIS, as the
repository's `NOTICE` says.

*Fragments and formulas* (`Formula.lean`). A *fragment* (`Fragment`) is a type of operations
with, for each operation, the positions of its children; a *signature* (`Signature`) is a family
of fragments over a small type of slots. A *formula* (`Form`) over the carrier of a rank has
three kinds of nodes:

    native p        a proposition of the rank, an element of its carrier, stored as it is
    call E e Q      a claim about `e`, at the mask code `E`, with the postcondition formula `Q`
    node i o kids   the operation `o` of the fragment at the slot `i`, a formula at each position

A claim (`Claim`) is a mask code, an expression and a postcondition formula; the names of every
rank are formulas, and a knowledge is a family over the claims. A fragment is in a signature
(`FragmentIn`) when it is the fragment at one of its slots; its nodes are then formed without
naming the slot (`Form.put`).

*Levels and the local reduction law.* A *level* (`Level`) at the rank `r` gives one *algebra*
per slot (`Algebra`): the meaning of an operation from the formulas at its positions and their
meanings, which fits at `Rank.succ r` when the meanings do. It also says what a mask code means
(a set of names below `Rank.succ r`) and how the names of the other ranks read. The reading at a
knowledge `G` (`Level.eval`) lifts a native leaf, reads a call leaf `c` as
`floor (Rank.succ r) (G c)`, and reads a node by the algebra of its slot; it fits at
`Rank.succ r` at every `G` (`Level.fits_eval`), so the decoder of the names is stratified at
every knowledge (`Level.stratified`) with no proof by the user. An algebra never sees the
knowledge: a reading depends on it only at its call leaves. An algebra is *installed* at a level
(`AlgebraIn`) when it is the algebra of the level at the slot of its fragment, and then a node of
the fragment reads by it: the *local reduction law* (`Level.reduce`). A library proves its rules
from the law, at every level where its fragments are installed, and never unfolds the table of a
level. The claims of the level (`Level.claims`) are a family of claims at the decoder, at the
level `Rank.succ r` (`Level.atLevel`), so every global knowledge fits at `Rank.succ r` and there
the floor disappears (`Level.read_call`): this is the one use of the combination. A known claim
runs: it gives the weakest precondition at what is known, `pwp` over the cut at `Rank.succ r`,
at the decoder of what is known, with no interface (`Level.run`, `Level.wp`).

*Codes* (`Code.lean`). A *code* (`Encoded L`) is a formula (`form`), its *meaning* (`pred`, a
function of the knowledge), and its *reading*: the proof that the formula reads as the meaning at
every global knowledge (`read`). The meaning is a field, computed by the constructors, one per
kind of node (`Encoded.native`, `Encoded.call`, `Encoded.node`), so one definition gives the
formula and the meaning, and a meaning stated on its own is compared with the computed one by
`rfl` (`Encoded.stated`). A contract is written once, as the proposition it means, and only the
library sees its formula. A claim whose postcondition is a family of codes runs with their
meanings at what is known (`Encoded.claim`, `Encoded.execute`).

*Libraries of fragments.* The connectives are one fragment, over binder codes (`Logic.lean`:
`logic`, `logicAlgebra`, installed by `Connectives L El`): a fact, `∗`, `-∗`, `∨`, `□` and the
quantifiers over the elements of a binder code, each a constructor of codes whose meaning is the
connective of the meanings, by `rfl` (`Encoded.sep`, …), and derived codes (`Encoded.bigSep`,
`Encoded.nested`, `Encoded.lateChoice`, `Encoded.cell`). The binder codes are a parameter of
that fragment, and `Binders.lean` gives one library of them: any type of data, the types of data,
the carrier, functions, lists, and the type constructors that a development adds (`TyOps`,
`Ty`). Invariants are a library like the others (`Invariants.lean`). The invariant of a formula is
opened and allocated at every level and every knowledge, with the reading of the formula as its
body (`Level.inv_acc`, `Level.inv_alloc`, `Level.inv_alloc_self`), and that of a code at a
global knowledge `G` with its meaning at `G` (`Encoded.inv_acc`, `Encoded.inv_alloc`). The
fragment of the handles (`handles`, `handlesAlgebra`, installed by `Handles L`) puts the handle
of a code into a formula (`Encoded.inv`). Its algebra observes the formula of the child and
ignores its meaning, so the handle reads alike at every knowledge (`Encoded.eval_inv`).
`Level.ground` makes the level of a signature from its algebras.

*The level above* (`Import.lean`). A level at a higher rank whose names below `Rank.succ r` are
read by the final decoder of a level `L` (`Level.Above`; `Level.above` makes one from the
algebras at the higher rank) extends the world of what is known at `L`, at every knowledge
(`Level.subWorld`), so a plain weakest precondition at what is known at `L` is a known claim
above (`Level.Above.import_plain`). In `Examples/ProgramLogic/Formula/ImportReader.lean` a library
with a private invariant, which does not import the formula language (`PrivateReader.lean`), is
imported so, and the program returns `#42` from the empty heap
(`FormulaWorld.ImportReader.main_result`).

*Positions* need no syntax (`ProgramLogic/Knowledge/Positions.lean`, for any family of claims).
Write `K` for what is known and `W c` for the plain weakest precondition of `c` at what is known
(`Claims.plain`, against the empty interface). A plain weakest precondition at every global
knowledge gives a known claim (`Claims.known_of_plain`), and so does one over a smaller world that
every global world extends (`Claims.known_of_subWorld`). `K c ⊢ W c`, and the converse holds when
the decoder and the postcondition are stable over the global knowledges (`Claims.stable_call`). A
negative position `K c -∗ P` is introduced from `W c -∗ P` (`Claims.negative_intro`) and
eliminated by anything that gives `K c` (`Claims.negative_elim`); a mixed one, `K a -∗ K b`, is
introduced by the validity of `b` at every global knowledge (`Claims.mixed_intro`) and eliminated
into a weakest precondition (`Claims.mixed_elim`).

*Replacement* is a judgment of its own, outside the syntax
(`ProgramLogic/Knowledge/Replacement.lean`, in the knowledge foundation): for any predicate of
the knowledge `P : (C → PROP) → PROP`, which knowledge may replace another in it. A *polarity*
(`Polarity`) gives the claims in a positive and in a negative position; `P` *moves along* it
(`Moves`) when two knowledges related along it under a persistent context (`Polarity.Rel`) give
`P` from `P`. There is one rule per connective, the left of a wand along the flipped polarity
(`Moves.wand`), and one for a predicate of predicates (`Moves.comp`). At a family of claims,
what is known is *withdrawn* into the plain weakest preconditions at it given a *bridge*
`W c ⊢ K c` at every negative claim (`Claims.withdraw`), and they are *deposited* back given one
at every positive claim (`Claims.deposit`); a predicate of one sign needs no bridge
(`Claims.positive`, `Claims.negative`, `Claims.Global.positive`). The rules of positions are its
cases at one claim and at a wand between two. Interpretation, replacement and the right to
establish a claim are separate: moving a predicate does not prove it, the bridges are
hypotheses, and a known claim is introduced by its own rules. For codes
(`ProgramLogic/Formula/Replacement.lean`) the meaning of each constructor moves where its
children do, and a call leaf where its claim is positive (`Encoded.moves_wand`,
`Encoded.moves_call`, …); the handle moves along every polarity whatever its child
(`Encoded.moves_inv`). So the reading of a code moves between global knowledges
(`Encoded.move_read`), and the meaning of a code is withdrawn and deposited at a level
(`Level.withdraw`, `Level.deposit`). Replacement does not walk into the postcondition of a call
leaf: a claim is replaced as a whole, and a claim that it returns is replaced by a second move,
after the run (`Examples/ProgramLogic/Formula/Decorator.lean`).

*What a user gets.* A contract is a code at a level, stated on the proposition that it means;
the proofs open the invariant of a code to that proposition and never unfold its formula. A
library states the fragments that it needs by their installation and is proved once, at an
abstract signature; linking is instantiation, when a world fixes its signature.
`Examples/ProgramLogic/Formula/Client.lean` proves the callback that stores itself at every
level of the rank `0` over any signature with the connectives (`FormulaClient.exchange_safe`),
and it is linked at the world of the examples (`FormulaWorld.Cells.exchange_safe`) and at a
second assembly with a fragment and a type constructor of a third party (`FormulaLink.safety`,
`Examples/ProgramLogic/Formula/Link.lean`).

*Libraries verified apart* (`Examples/ProgramLogic/Modules/`). The contracts of a task queue
(`Start`, `Send`, `Poll`, `Call`) and of three jobs are ordinary specifications over an abstract
weakest precondition, queue handle and task predicate (`Contracts.lean`). A client is proved from
them by the ordinary rules (`Modules.application_wp`). The author of a callback proves its body
at an abstract instance of the program logic, and a registration rule makes it a task
(`Modules.Registration`; for callbacks that need each other, `Modules.GroupRegistration`). None
of these modules sees a rank or a knowledge, and R6 checks it, module by module. The queue whose
tasks are known claims, at the HeapLang world of the formula examples, gives the contracts at the
weakest precondition at what is known and proves the indexed rule by the coinduction of what is
known (`Queue.lean`, `QueueRegistration.lean`); the body of its invariant is a code. A second
backend, the mailbox, uses ranks alone: it links the same client proof
(`Modules.Mailbox.application_safe`) and admits no registration
(`Modules.Mailbox.no_registration`).

*Limits.* The plain weakest precondition at what is known does not give the known claim, for a
load (`FormulaWorld.PlainNotKnown.not_known_of_plain`) and for an application of a value with a
native postcondition (`FormulaWorld.PlainNotKnownCall.not_known_of_plain_call`): a known claim
is valid at the top knowledge, which is global and reads every claim as `True`. So a negative
position is not eliminated, nor a mixed one introduced, from plain weakest preconditions;
whether an application of a value with the postcondition `True` behaves otherwise is open. The
world at the top knowledge does not extend the world at what is known
(`FormulaWorld.NoSameRankImport.not_subWorld_top`), so the import is from a rank below. Two
formulas that read alike at every knowledge are two formulas, with distinct registry tags
(`FormulaWorld.NoRewriteUnderHandle.equal_reading_distinct_tags`): under an operation that
observes the formulas of its children, as the handle does, a child is not replaced by a formula
with the same meaning, though a decoded goal is rewritten by the meaning of a code. No theorem
relates the worlds of two signatures: a library is reused by instantiation, and the names of one
world are not moved into another. Registration quantifies over every decoder, so it does not
admit a body that opens an invariant of its own: such a callback is a known claim, proved against
the global knowledge directly, and put in by `Send` (`Modules.Queue.scheduleExchange`). The
claims of a level are of partial correctness. The examples of claims (`StoredTask`,
`KnotFactorial`, `TwoLevels`, the callbacks of `Examples/ProgramLogic/Foundations/`) keep their
own signatures and decoders; `Examples/ProgramLogic/Formula/Client.lean` and `Cells.lean` prove
the callback that stores itself and the factorial again on codes.

#### Functions with their own specification

*Where:* `Examples/ProgramLogic/Tokens/SavedFn.lean`, `Examples/ProgramLogic/Tokens/TokenQueueSaved.lean`, `Examples/ProgramLogic/Tokens/Submit.lean`.

With the table of saved predicates a
program writes no table of preconditions. An entry names two saved predicates, each the floor
at a rank `s` below the level of an arbitrary predicate, chosen when the closure is created:

    isFn s γ f Φ Ψ  :=  ∃ k₁ k₂, fnTok γ f (savedEntry (s, k₁) (s, k₂)) ∗
                                 savedPred noLabelDec s k₁ (λ b, floor s (Φ b)) ∗
                                 savedPred noLabelDec s k₂ (λ b, floor s (Ψ b))

for any `Φ Ψ : Val → IProp`. It is the persistent triple `{floor s (Φ a)} f a {v. floor s (Ψ (a, v))}`,
of rank `s + 1` whatever the code of `f` and whatever `Φ` and `Ψ` (`isFn_create`, `isFn_call`,
`hasRank_isFn`). A data structure that stores tokens at the preconditions `savedPre s₀` takes
every such function with `s < s₀` (`savedPre_intro`, `put_fn`). The program of
`TokenQueueClient.lean` is proved again with each task declaring its precondition where its
closure is created, and neither creation lemma mentions the other task (`mainS_safe`); a
library above the queue wraps a client's function and stores the wrapper, for every `Φ` and `Ψ`
the client declared (`Submit.spec`, `mainSub_safe`). The floor costs nothing in a client: a
hypothesis `floor s P` is used as `P`, a hypothesis that fits at `s` proves its own floor, and a
goal `floor s P` is built as `P` is (`fromExists_floor`, `fromSep_floor`, `fromAnd_floor`,
`fromOr_floor`, `fromPure_floor` in `Model/Tower/Floor.lean`).

A code table need not start empty (`fn_link_alloc_of`, `fn_adequacy_init`, from
`TokenG.tokAuth_alloc_list` and `invFam_alloc_of`): functions written as values in the program
text are registered when the table is linked, their bodies proved under the tokens of all of
them (`fnBody_intro`, `staticSpin_safe`). Such a body is proved before the program runs, so it
holds no handle created by the program; a task that needs the handle of the queue that stores
it is a closure created after the queue (the handle is used in the proof of its body), or it
calls the queue through an interface.

#### Handles indexed by propositions

*Where:* `ProgramLogic/Judgment/Licence.lean` (handles), `Examples/ProgramLogic/Static/LockStatic.lean`, `Examples/ProgramLogic/Static/LockHandle.lean`.

A client lemma about an instance is stated once, per instance:
against every interface that contains the interface of that instance (`lockIface l P`), for an
arbitrary proposition `P`. How the instance was obtained decides only how that interface is
removed, and there are three ways, with the same shape `handle ∗ pwp (lockIface l P ∪ J) ⊢ pwp J`:

* *At a link* (`CallSpec.pwpAt_link`). `P` is any proposition of the rank of the library. The
  instance exists before the link, and everything linked knows it.
* *A direct handle*, when the rank of `P` is below the level of the code that uses the
  instance. No interface is needed: any code at that level allocates the invariant
  `isLock s N l P` at run time, for an arbitrary `P`, and the handle is persistent and fits at
  the level. It removes the interface by linking the lock in place (`pwp_of_isLock`).
* *A table handle*, when `P` has the rank of the code that uses the instance (the resource
  holds judgments of that level): `isLockAt γ Res l P := ∃ x, tok γ (l, x) ∗ ⌜Res x ⊣⊢ P⌝`.
  It is persistent and of rank zero, it is created at run time by a call of the static library,
  and its rules name no entry of the table (`pwp_newLock_at`, `pwp_acquire_at`,
  `pwp_release_at`, `pwp_of_lock_at`). At creation `P` must be an entry of the table up to
  equivalence (`InTable Res P`, found by instance search); tables compose by sums. The general
  form is the handle of an instance of a family presented by a specification
  (`CallSpec.handle`, `CallSpec.gwp_of_handle`).

One combination is not available in the tower: a handle created at run time, that fits at the
level of its users, for a proposition of that level outside every table. A table cannot be made
universal (`exists_not_entry`, `Examples/Model/Tokens/NoUniversalTable.lean`: for every table some proposition
of rank zero is equivalent to none of its entries). Ghost state of a rank refers only to
propositions of lower ranks, which is what the tower has in place of the later, so a handle that
carries `P` sits one rank above `P`. In none of the three forms can the resource of an instance
contain code that uses that instance: with a table or at a link the definition would be circular,
and code inside a resource of rank `s` is at a level that does not open a lock of rank `s`. A
claim of a knowledge can: the lock of the queue of
`Examples/ProgramLogic/Library/TaskQueueKnown.lean` protects claims of tasks that take that lock,
through a name that the decoder reads at every global knowledge (*A claim of a knowledge that is
fixed afterwards*).

#### Instances known in a scope

*Where:* `Model/Scoped/Instance.lean` (the registry, the heap and the decoder), `ProgramLogic/Scoped/Instance.lean` (the judgment), `HeapLang/Scoped.lean`, `Examples/ProgramLogic/Scoped/LockScoped.lean`.

The missing
handle exists one logic up, with nothing added to the judgment. The judgment is generic in its
logic, so it is instantiated at the *monotone predicates over scopes* (`MonPred` of Iris-Lean,
over a preorder `I` of scopes): the registry, the heap and the program interface lift by
embedding every atom, and world satisfaction, the masked update and the step functional are
computed pointwise (`wsat_liftDec`, `monPred_at_fupd_liftDec`). A scope is the list of the
instances created so far, with the proposition each one protects; `knows l P` holds at the
scopes that contain `(l, P)`. It is persistent, it is not a proposition of the tower, and `P` is
arbitrary of the rank of the library. One static interface serves every lock:

    ⎡P⎤ ∗ (∀ l, knows l P -∗ Φ l)   ⊢ pwp … (newLock #()) Φ          (Fits s P)
    knows l P ∗ (⎡P⎤ -∗ Φ #())      ⊢ pwp … (acquire l) Φ
    knows l P ∗ ⎡P⎤ ∗ Φ #()         ⊢ pwp … (release l) Φ

with the ordinary bind, frame, fork and coinduction, so a function that creates a lock has an
ordinary specification and is called under an evaluation context. The interpretation in the base
logic extends the scope at each creation with a real lock invariant (`pwp_scoped_link`); closed
lifted judgments are closed base judgments (`monPred_at_pwp_closed`). The boundary is
objectivity: `knows l P` flows to the continuation and to forked threads, and cannot be put in
an invariant or a stored task (`not_objective_knows`), as in the view-indexed logics for weak
memory. Knowledge that must cross storage goes through a static interface with tokens.

### HeapLang, the instance

*Where:* `HeapLang/`.

`HeapLang/HeapLang.lean` instantiates the program logic at Iris-Lean's HeapLang, over the heap of
the model (`Model/Heap/`), with the laws of the heap operations and of `fork` for `gwp` (at any
hypotheses) and `twp` (`HeapLang/Laws.lean`, `HeapLang/Total.lean`) and tactics to step through a
program (`hl_pures`, `hl_rec`, `hl_bind`, `hl_value`; `hl_pures_to_closure` stops before a
closure expression that a table of closures registers; `HeapLang/Tactics.lean`). Adequacy from
the empty heap is stated once (`HeapLang/Adequacy.lean`), also from the free registries of tokens
(`HeapLang/TokensAdequacy.lean`), and the judgment over monotone predicates applies to HeapLang
programs (`liftsProgramG_heapLang`, `HeapLang/Scoped.lean`). It is not a technique: no file of the
theory mentions HeapLang (R1, R2).

Adequacy is stated at a base that holds the heap beside any other first-order ghost state,
`HeapCam Loc (Option Val) × G`, and at any world that has invariants (`pwp_adequacy_heap`,
`pwpAt_adequacy_heap`). The examples that other examples use as libraries take their base as a
variable `B`, with the components that they use: `[HeapIn Loc (Option Val) B]`, and
`[TokenIn Val B]` where they use tokens, in `Examples/ProgramLogic/Library/`, `Compose/`,
`Static/`, `Stored/`, `Scoped/`, `Tokens/` and `Knowledge/`, and `[HeapIn MCell Nat B]` in
`Examples/ProgramLogic/Kernel/`. Their closed developments fix the base where they apply
adequacy (`QBase`, `FBase`, `TBase`, `KBase`). An example that no other example imports fixes
its base, and so does the HeapLang world of the formula language
(`Examples/ProgramLogic/Formula/World.lean`, the heap alone): the examples that import it are at
that one world. The client of `Examples/ProgramLogic/Formula/Client.lean` takes any base with the
heap, and its closed theorem the heap next to any other component.

## What is confirmed

All of the following is proved with no `sorry` and no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`.

| Claim | Where |
|---|---|
| **Note 1.** One type of propositions; the rank is found by instance search, also under binders and at limit ranks | `Model/Tower/HasRank.lean` (tests at `Nat` and at the ordinals, rank `ω`) |
| Native storage: opening an invariant yields its body, with no later | `invP_alloc`, `invP_acc` (`Model/InvTower/Invariants.lean`) |
| Exact agreement of stored propositions | `tag_native_agree`, `savedProp_agree`, `savedPred_agree` |
| Masked updates and weakest preconditions over a cut fit at the cut, and are reused above it | `fits_wsat`, `fits_fupd` (`Model/InvTower/Cut.lean`), `fits_pwp_bot`, `fits_twp`, `gwp_cut_mono` (`ProgramLogic/Level/WeakestPre.lean`) |
| Nested invariants, also at ordinal ranks; a weakest precondition stored in an invariant; the predicativity boundary; a HeapLang program at ordinal ranks | `Examples/ProgramLogic/Basics/Nested.lean`, `nspace_not_subset_cut` (`Model/InvTower/Invariants.lean`), `Examples/ProgramLogic/Basics/OrdinalHeap.lean` (`counterProg_spec`, `counterProg_safe`) |
| Soundness and adequacy by evaluation at a valid world | `fupd_soundness`, `pwp_adequacy`, `twp_total` |
| **Higher-order ghost state.** The world over any constructor of ghost state, with no law on it; the carrier of a rank is exactly the propositions that fit at it, so ghost state of a rank holds such a proposition by value and gives it back exactly; ownership at a rank has the rules of ghost state in Iris with no later, fits above its rank and not at it; the components of a world are found by instance search, and ghost names come with allocation; first-order ghost state in the base has the same structure and fits at every rank | `Model/Tower/Fits.lean` (`Fits.iff_exists_lift`, `lift_repr`, `repr_inj`), `Model/Ghost/Own.lean` (`ownAt_op`, `ownAt_valid`, `ownAt_updV`, `UpdV.of_update`, `fits_ownAt`, `not_fits_ownAt`, `fits_ownBase`), `Model/Ghost/In.lean` (`GhostIn.refl`, `GhostIn.left`, `GhostIn.right`, `ownIn_updV`, `not_fits_ownIn`, `ownGhostIn_split`), `Model/Ghost/Named.lean` (`own_alloc`, `own_update`, `not_fits_own`), `Model/Ghost/Base.lean` (`ownBaseIn_updV`, `ownBaseNamed_alloc`, `fits_ownBaseNamed`), `Examples/Model/Ghost/Worlds.lean`, `Examples/Model/Ghost/BaseNames.lean` (`tok_alloc`) |
| **Labels and decoders, a layer of the core.** A label is a proposition of lower rank or a name; at a stratified interpretation every decoded label fits at the successor of its rank; what ghost state of a rank can hold is one notion for every library: what fits there, given back exactly, and the meaning of any name of the rank, and nothing else | `Model/Ghost/Labels.lean` (`fits_dec`, `Storable`, `storable_of_fits`, `dec_native`, `storable_name`, `storable_iff`, `native_exact`, `Storable.fits`, `LabelGS`) |
| **Invariants are an application of ghost state.** The registry in the tower is ownership in a component of the world, cells of labels under names; its laws and the model half of adequacy hold whatever the rest of the world is. The same laws and the model half of adequacy hold on a flat world with no ranks, a base and a cell for every natural number | `Model/InvTower/Registry.lean` (`InvIn`, `instRegistry`, `fupd_soundness`), `Model/Inv/Cell.lean` (`Cell`), `Model/Inv/Flat.lean` (`Flat.instRegistry`, `Flat.fupd_soundness_mask`), `Examples/Model/Ghost/Worlds.lean` |
| **Saved propositions are ghost state, with no invariant.** Agreement with no later; allocation by a basic update, for anything that can be stored, with no world satisfaction, no mask and no hypothesis on the decoder; saved predicates; a saved proposition about the cell that saves it, a meaning that no cell of its rank holds by value; mutable higher-order ghost state by a first-order pointer | `Model/Saved/Saved.lean` (`savedProp_agree`, `savedProp_alloc`, `savedProp_alloc_native`, `fits_savedProp`, `not_fits_savedProp`, `savedPred_agree`, `savedPred_alloc`), `Examples/Model/Ghost/SavedSelf.lean` (`stratified_selfD`, `exists_savedProp_self`, `not_fits_selfD`), `Examples/Model/Ghost/Saved.lean` |
| **The heap and tokens are components of the base.** Their models hold at any base that has their algebra as a component and at any ghost state; their atoms fit at every rank; the initial resource of a run | `Model/Heap/HeapTower.lean` (`HeapIn`, `instHeapG`, `ownBaseIn_heapInit`, `exists_heap_init`), `Model/Tokens/TokensTower.lean` (`TokenIn`, `instTokenG`, `fits_tok`, `ownBase_heapInit_tokFree`) |
| **Note 2, §1.** Least and greatest fixed points; the quantifier collapse | `Model/Order/BIFix.lean`, `Model/Order/Lattice.lean` (`forall_bientails_apply_false`, `exists_bientails_apply_true`) |
| **§2.** The same-invariant weakest precondition, with the real `twp` of HeapLang: the contract is exactly membership, the operator's only fixed point is the even numbers, the body containing a `twp` over its own decoder unfolds exactly, a client uses only the unfolding | `Examples/ProgramLogic/Labels/SameInvariantWP.lean` (`wspec_iff_imp`, `cellF_fixed_iff`, `cellDec_even_unfold`, `client_pwp`) |
| The read–modify–write contract is neither monotone nor antitone | `vspec_iff`, `not_monotone_vspec`, `not_antitone_vspec` (real logic); `not_monotone_updateSpec` (abstract) |
| **§3.** A recursive block at one rank; labels with lower semantic parameters; same-level impredicative quantification; least against greatest interpretation | `Model/Labels/Block.lean` (`Block`), `Model/Combined/Block.lean` (`blockLfp`, `blockGfp`), `Examples/Model/Labels/Lookup.lean` (`lookup_eq`, `lookupLfp_iff_chain`, `lookupLfp_cycle`, `lookupGfp_of_cycle`, `lookupGfp_not_entails_lookupLfp`, `lookup_strict_gain`) |
| Cyclic invariant-protected data at one rank, with no later and no fixed point; safety of a one-thread and a two-thread client from the empty heap | `Examples/ProgramLogic/Labels/NodeInvariants.lean` (`isNode_acc`, `traverse_spec`, `knot_safe`, `knotPar_safe`, `not_forall_succ_rank_le`) |
| **§4.** Invariants are not covariant in their body | `Examples/ProgramLogic/Basics/InvNotCovariant.lean` (`not_invP_entails_invP`, `not_inv_covariant`) |
| A world-relative update is neither monotone nor antitone in the world | `Examples/Model/Labels/WorldUpdate.lean` |
| **§5.** The monotone envelope and what the uniform certificate demands | `env_monotone`, `env_le`, `le_env_of_monotone`, `gfp_env_le`, `forall_le_updateSpec_iff` |
| **§6.** Least against greatest solution of the job protocol; parameterized coinduction | `lfp_jobBody`, `gfp_jobBody`, `pgfp_unfold`, `le_pgfp_iff` |
| **Note 3, §1.1.** Theorem 1: an exact fixed point of an antitone map above a lower bound, greatest and unique; on a complete lattice, what is known at the cut of what passes the tests; its limit | `Anchored.eq_apply`, `Anchored.eq_apply_anchor`, `Anchored.le_of_le_apply`, `Anchored.eq_of_eq_apply`, `Lattice.anchored_iff_knownAt` (`Model/Contracts/Antitone.lean`); `chainRev_limit` |
| **§1.2.** The relational operator: unions to intersections and the converse; fixed points are the kernels of the failure graph; no kernel for the triangle, two for the two-cycle | `Examples/Model/Contracts/RelationalTests.lean` (`passes_sSup`, `MapsSSupToSInf.eq_passes`, `isKernel_iff_eq_passes`, `not_isKernel_triangle`, `isKernel_twoCycle_iff`) |
| **§2.1–§2.2.** Composition and testing; Corollary 2; nested fixed points; coinductive composition | `anchored_passes_iff`, `anchored_gfp`, `gfp_lfp_eq_apply`, `map_gfp_le_gfp` |
| **§2.3.** The positive cone, on finitely supported integer sequences (no real analysis here): self-dual, unique above the coordinate vectors, a greatest fixed point; no finite family of tests suffices | `Examples/Model/Contracts/PositiveCone.lean` (`anchored_nonneg`, `eq_nonneg`, `nonneg_eq_gfp`, `passes_ne_nonneg`) |
| **§2.4.** Parameterized coinduction: the mutual two-piece rule | `sup_le_pgfp_of_le_pgfp`, `anchored_gfp_of_mutual` |
| **§2.5.** Two roles; the Galois connection of a relation; squaring does not give the diagonal | `Anchored.pair_unique`, `galoisAnti_passes`, `eq_cross_not_iff`, `Anchored.eq_of_eq_cross_self` |
| **§2.6.** Well-founded dependence gives the unique solution; descent along a projection: the exact criterion and the positive transfer; the tower as the instance | `Model/Contracts/Descent.lean` (`exists_eq_passes_unique`, `evens_ne_odds`, `fibreConst_passes_preimage_iff`), `Model/Order/Lattice.lean` (`gfp_eq_map`), `Model/Combined/Descent.lean` (`Fits.iff_fibreConst`, `Anchored.fits`, `Anchored.eq_lift_repr`, `gfp_eq_liftPred`) |
| **§2.7.** The continuation contract: `W = C(W) = C({b})`; a peer that only steps privately is not a sufficient test | `Examples/Model/Contracts/Continuation.lean` (`anchored_valid`, `valid_eq_cwp`, `toy_cwp_spin_ne_valid`) |
| The contract in the invariant it can open: native storage at one rank, deposit and resumption through a HeapLang exchange, two relay loops safe from the initial heap | `Examples/ProgramLogic/Contracts/ContinuationInvariant.lean` (`slotBody_iff_cwp`, `pwp_switch`, `relayPar_safe`, `relayPar_slot_valid`) |
| The logic's own `pwp` as the contract, on a family of continuation closures: the body of the invariant is the `pwp` of the stored closure under that very invariant | `Examples/ProgramLogic/Contracts/SlotContract.lean` (`anchored_good`, `rel_good_eq_good`, `slotBody_good_unfold`, `pwp_switch`, `client_safe`, `not_monotone_rel`, `not_antitone_rel`) |
| **The xv6 switch.** Test reflection; upper resumption wand `⟺` lower saved record; any upper solution above the two anchors is the lifted lower pair; the greatest fixed point selects the vacuous pair; a fixed installed handler has no lower representation | `Model/Contracts/Reflection.lean` (`test_reflection`, `Anchored.of_descent`), `Examples/Model/Contracts/Switch/` (`hart_wp_prepared`, `exact_wand`, `full_pair_unique_from_tests`, `process_deposit_resume`, `Switch.Boundary.exchange_with_opaque_caller`, `gfpPair_code`, `fixed_handler_not_representable`) |
| **Note 4. Knowledge at a cut: self-reference with no law.** On a complete lattice, for an arbitrary validity: what is known is the meet of the knowledges that the validity generates and is one of them, the least; it is valid at every generated knowledge, so consistent with no hypothesis; a knowledge valid at every generated knowledge that contains it is known (coinduction); a generated knowledge has every property that the validity and meets preserve (induction); two validities that agree at the generated knowledges know the same; two consistent knowledges need not have a consistent upper bound. At any cut, what is known in the world closed at the cut is inside the cut and consistent for the validity itself; every consistent knowledge is what is known at a cut; the open world is the cut at the top. Robust knowledges are closed under joins; among the generated class the greatest is what is known, and no class closed under the validity and meets knows more. In the logic, the rules of elimination, introduction by coinduction, completeness and exactness. No declaration assumes a variance or uses the tower | `Model/Knowledge/Knowledge.lean` (`Lattice.Generated`, `Lattice.known`, `Lattice.generated_known`, `Lattice.Generated.known_le`, `Lattice.Generated.known_le_apply`, `Lattice.known_consistent`, `Lattice.known_coind`, `Lattice.known_eq_sInf`, `Lattice.Generated.mem`, `Lattice.same_generated`, `Lattice.same_known`, `Lattice.exists_consistent_no_upper_bound`), `Model/Knowledge/Cut.lean` (`Lattice.cutAt`, `Lattice.knownAt`, `Lattice.knownAt_le`, `Lattice.knownAt_consistent`, `Lattice.le_knownAt`, `Lattice.knownAt_self`, `Lattice.consistent_iff_exists_knownAt`, `Lattice.knownAt_top`, `Lattice.knownAt_eq_apply`), `Model/Knowledge/Robust.lean` (`Lattice.Robust.sSup`, `Lattice.knownAmong`, `Lattice.knownAmong_eq_sInf`, `Lattice.knownAmong_generated`, `Lattice.Generated.global`, `Lattice.knownAmong_le_known`), `Model/Knowledge/BIKnowledge.lean` (`known_iff`, `known_elim`, `known_coind`, `known_fix`, `known_coind_map`, `le_known`, `knownAt_elim`, `knownAt_coind`, `knownAt_self`, `knownAt_exact`) |
| **The two foundations are independent, and they meet in one place.** Stratification alone: a rank stores exactly what fits at it, and the receipt of a save is stored one rank up and not at the rank. Knowledge alone: of two claims whose equation has no exact solution, what is known is the first and not the second. In the model, together: a validity that preserves fitting has generated knowledges that fit, so what is known, also at a cut that fits, is stored at the rank that it speaks of; a change of the validity invisible at the knowledges that fit changes nothing that is known; the body at what is known is the meaning of a name and is stored natively one rank up. In the program logic: one proof of a callback that stores itself, against an interface, is closed on the flat world with no rank and on the tower, where a client keeps a private proposition next to a task in a native invariant one rank up; at rank `0` the decoder with no floor selects the same tasks | `Examples/Model/Foundations/Storage.lean` (`receipt_rank`, `save_twice`), `Examples/Model/Foundations/TwoClaims.lean` (`first_known`, `second_not_known`, `no_solution`), `Model/Combined/Support.lean` (`FitsAll.sInf`, `fits_generated`, `fits_known`, `fits_knownAt`, `same_on_support`, `two_routes`), `Examples/ProgramLogic/Foundations/Callback.lean` (`Layout.Realizes`, `Realizes.exchange_task`, `Realizes.demo_closed`), `Examples/ProgramLogic/Foundations/CallbackFlat.lean` (`flat_safety`, `CallbackFlat.realizes`, `CallbackFlat.demo_safe`), `Examples/ProgramLogic/Foundations/CallbackTower.lean` (`CallbackTower.realizes`, `CallbackTower.demo_safe`, `outer_alloc`, `outer_run`, `save_both`), `Examples/ProgramLogic/Foundations/CallbackDecoder.lean` (`same_tasks`, `simple_stratified`) |
| **The regimes of a validity.** Monotone: what is known at a closed cut is an exact solution and the greatest inside the cut; the open world gives the greatest fixed point, the least closed cut the least, and the least fixed point is what is known in every closed world; for a mixed validity what is known contains the polarized approximation, strictly in general. Antitone: what is known at a cut is what passes it, the value at the top in the open world, and what passes the tests at their cut. Stratified: a triangular validity is closed stratum by stratum, also with a cut at every rank, and is the unique solution when no stratum mentions itself. Measured: a consistent knowledge, and what is known at any cut, entails the judgment, by induction on the order; in the logic, a known claim entails its judgment, and the measured validity preserves fitting | `Model/Regimes/Monotone.lean` (`Lattice.known_generated_eq_gfp`, `Lattice.knownAt_eq_apply_of_monotone`, `Lattice.le_knownAt_of_monotone`, `Lattice.knownAt_top_of_monotone`, `Lattice.knownAt_lfp`, `Lattice.lfp_eq_sInf_knownAt`, `Lattice.gfp_le_knownAmong_of_mixed`, `Lattice.exists_gfp_ne_knownAmong_of_mixed`), `Model/Regimes/BIMonotone.lean` (`known_eq_gfp`, `knownAt_unfold`, `knownAt_coind_mono`, `knownAt_top_eq_gfp`, `knownAt_lfp`), `Model/Regimes/Antitone.lean` (`Lattice.known_generated_of_antitone`, `Lattice.knownAt_of_antitone`, `Lattice.knownAt_tests`, `Lattice.knownAt_tests_eq_apply`), `Model/Regimes/Strata.lean` (`Lattice.tri_consistent`, `Lattice.knownAmong_tri_snd_le`, `Lattice.exists_known_generated_tri_snd_not_le`, `Lattice.knownStrat`, `Lattice.knownStrat_eq_of_const`, `Lattice.knownStratAt`, `Lattice.knownStratAt_consistent`), `Model/Regimes/Measure.lean` (`Lattice.measured`, `Lattice.le_of_le_measured`, `Lattice.knownAt_measured_le`), `Model/Regimes/BIMeasure.lean` (`measured_intro`, `known_measured_le`), `Model/Combined/Support.lean` (`fits_measured`) |
| **Blocks of labels and anchored fixed points are knowledge at a cut.** A block is interpreted at any closed cut that fits: the interpretation is stratified, unfolds exactly and is the greatest solution inside the cut; its least and greatest interpretations are the two extreme cuts, and they are the least and the greatest fixed point and what is known. An anchored fixed point of an antitone map on a complete lattice is what is known at the cut of what passes its tests, and at its own cut; it is consistent and contains what is known | `Model/Labels/Block.lean` (`Block.Cut`), `Model/Combined/Block.lean` (`blockAt`, `stratified_blockAt`, `blockAt_unfold`, `blockAt_le`, `blockAt_coind`, `blockLfp_eq_lfp`, `blockGfp_eq_gfp`, `blockGfp_eq_known`), `Model/Contracts/Antitone.lean` (`Lattice.anchored_iff_knownAt`, `Lattice.Anchored.knownAt_tests`, `Lattice.Anchored.knownAt_eq`, `Lattice.Anchored.consistent`, `Lattice.Anchored.known_le`) |
| **The model alone: a stored update, with and without a measure.** No program is mentioned. A masked update over the cut at the successor of `r`, at the decoder of the knowledge, opens every invariant of rank `r` and is of mixed variance; what is known for it fits at the successor and is held by an invariant of rank `r`; a client that takes it out runs it; the proof that puts it in keeps, moves and puts back the claims that it finds, and at the global knowledge where every claim is `True` a stored claim gives it nothing to run; closed at `Nat`; the same at any cut that fits. With the claims ordered by `<` and the measured validity, the proof of the claim `n + 1` runs the claim `n` that it finds in an invariant of rank `r`; a known claim entails its update; a client runs the chain; the stored updates fit at the rank that they open | `Examples/Model/Knowledge/StoredUpdate.lean` (`fits_valid`, `fits_update`, `dec_slot_update`, `slot_run`, `finish_update`, `copy_update`, `update_valid_true`, `main`, `main_adequate`, `fits_updateAt`, `slot_runAt`), `Examples/Model/Knowledge/MeasuredUpdate.lean` (`pre_update`, `pre_stored`, `stored_run`, `client`, `client_nat`, `not_stored_entails_false`, `fits_stored`, `slotDec_stored`) |
| **One weakest precondition, against an interface.** `pwp S d J X` is the weakest precondition of the development: over a world `(S, d)`, against an interface `J` (bundled with its monotonicity), with a coinduction hypothesis `X`; a plain specification has the empty hypothesis `⊥`. It is `gwp S d J ⊥ X`, where `gwp S d J r g` is the greatest fixed point of steps and operations up to the closure of bind, consequence and masked update, with a hypothesis usable at once and one usable after a step. Rules at any hypotheses and against every interface, with no law on the interface (values, masked updates, steps, operations, bind, consequence, framing, masks, weakening of the interface and of the hypotheses); coinduction as a Lean-level rule, so that a recursive call under an evaluation context is closed by the hypothesis; a hypothesis usable at once is a constant interface; against a composable interface the judgment at the empty hypotheses is the plain greatest fixed point, unfolds, and over the cut at `b` fits at `b` when the interface preserves fitting; a specification of calls in the usual form is an interface (closed under evaluation contexts) | `ProgramLogic/Coinduction/GPaco.lean` (`gpaco`, `gpaco_cofix`, `WCompatible`), `ProgramLogic/Judgment/Iface.lean` (`Iface`), `ProgramLogic/Judgment/CallSpec.lean` (`CallSpec`), `ProgramLogic/Judgment/Closure.lean` (`wpClo`, `wpClo_wcompatible`), `ProgramLogic/Judgment/Judgment.lean` (`gwp`, `pwp`, `gwp_bind`, `gwp_strong_mono`, `gwp_frame_left`, `gwp_mask_mono`, `iface_gwp`, `gwp_cofix`, `gwp_cofix_indexed`, `pwp_eq_gfp`, `pwp_unfold`, `gwp_bind_guarded`, `pwp_pcoind`, `pwp_acc`, `pwp_of_bot`, `pwp_empty_fp`), `ProgramLogic/Judgment/World.lean` (`gwp_iff_pwp_const`), `ProgramLogic/Judgment/Call.lean` (`CallSpec.pwp_call`), `HeapLang/Reshape.lean` (`gwp_bind_reshape`, `gwp_rec_reshape`), `ProgramLogic/Level/WeakestPre.lean` (`fits_pwp_bot`, `fits_callSpec_iface`), `ProgramLogic/Level/Adequacy.lean` (`pwp_adequacy`) |
| **Simulation and linking.** Three lattice theorems about a left adjoint that sends a closure into a closure: between plain greatest fixed points; between judgments up to closures at any hypotheses, when a step from every family is simulated; and from the judgment at the empty hypotheses, when a step from that judgment is simulated, with no compatibility of the closure. The second gives joint monotonicity and the change of interface under a persistent proposition, with no condition on the interface. The third gives linking: against every interface when the operations are implemented at every mask at which they are offered; under monotonicity in the mask alone when they are implemented at the masks that contain the library's names (false without it); for a specification of calls, with an obligation per call that mentions no evaluation context | `ProgramLogic/Coinduction/Simulation.lean` (`gfp_sim`, `gpaco_sim`, `gpaco_bot_le_rclo_step`, `gpaco_bot_sim`), `ProgramLogic/Judgment/Iface.lean` (`Iface.MaskMono`), `ProgramLogic/Judgment/World.lean` (`gwp_sim`, `pwp_bot_sim`, `gwp_mono_world`, `gwp_mono_iface_pers`), `ProgramLogic/Judgment/Link.lean` (`pwp_link_frame`, `linkMap`, `pwp_link`, `pwp_link_mask_union`, `CallSpec.pwp_link_call`) |
| **Composition in all the parameters of `pwp`.** *Interfaces*: a lattice; the composable ones (closed under evaluation contexts with a frame, monotone in the mask) contain `∅` and the interface of every specification of calls, and are closed under `∪` (the context store of the kernels is composable and is not a specification of calls). *Worlds*: `(S, d)` ordered by extension; inclusion of domains and locality of the decoder give extensions; compatible worlds have a join. *One theorem*: `pwp` is monotone in the world, the interface, the hypothesis and the mask at once, with no disjointness condition and no condition on the interface. *Implementations* compose: those of a union are unions, first-order specifications pass through a link and specifications with callbacks pass as their shift; partial and simultaneous linking; an implementation may run a callback under its own evaluation context. *Decoders* of separate libraries combine by a sum of signatures of names, with the laws of each library found by instance search | `ProgramLogic/Judgment/Iface.lean` (`Iface.Composable`, `Iface.composable_union`), `ProgramLogic/Judgment/CallSpec.lean` (`CallSpec.composable_iface`), `ProgramLogic/Judgment/Judgment.lean` (`pwp_bind`, `pwp_wand`, `gwp_mask_mono`), `ProgramLogic/Judgment/World.lean` (`pwp_mono_world`, `pwp_mono_domain`), `ProgramLogic/Judgment/Iface.lean` (`Iface.Sub`), `ProgramLogic/Judgment/CallSpec.lean` (`CallSpec.FirstOrder`), `ProgramLogic/Judgment/World.lean` (`pwp_weaken`, `pwp_weaken_hyp`, `pwp_sub`, `pwp_sub_iface`, `gwp_congr_dec`), `ProgramLogic/Judgment/Call.lean` (`CallSpec.pwp_call_sub`), `ProgramLogic/Judgment/Implements.lean` (`CallSpec.Implements`, `Implements.union`, `Implements.pass`, `Implements.of_closed`, `CallSpec.Shift`, `CallSpec.pwp_link_implements`, `pwp_link_residual`, `CallSpec.Impl.of_shift`, `pwp_link_union`), `Model/Inv/WorldOrder.lean` (`SubWorld`, `SubWorld.of_subset_decAgree`, `SubWorld.exists_join`), `Model/Inv/WSat.lean` (`DecAgree`, `wsat_congr_on`), `Model/InvTower/WorldOrder.lean` (`subWorld_cut`, `decAgree_dec`), `ProgramLogic/Level/Compose.lean` (`pwp_weaken_cut`), `ProgramLogic/Level/WeakestPre.lean` (`Iface.FitsAt`, `fits_pwp_iface`), `Model/Labels/Block.lean` (`SubBlock`), `Model/Labels/Signature.lean` (`LabelIn`), `Model/Labels/OpenBlock.lean` (`SubBlock.sum`, `SubBlock.Solves`, `Solves.sum_iff`), `Examples/Model/Labels/LabelSum.lean` (`savedProp_lookup_alloc`) |
| **A specification has a level and an interface.** The decoder of a development is fixed by a class and the domain of a specification is a cut, so the judgment that clients write shows a level and an interface only. Monotonicity in the level, the interface and the mask; fitting at the level; invariants at a level; implementations at a rank, linked into every level above it; adequacy at a level. The queue and lock tests are stated in this form | `ProgramLogic/Level/Level.lean` (`pwpAt`, `pwpAt_mono`, `pwpAt_sub`, `fits_pwpAt`, `CallSpec.ImplementsAt`, `CallSpec.pwpAt_link`, `pwpAt_link_union`, `pwpAt_link_same_level`, `pwpAt_adequacy`), `Model/Ghost/Labels.lean` (`LabelGS`), `Model/InvTower/Invariants.lean` (`invP_alloc_level`, `invP_acc_level`) |
| **Lantana's task queue with reentrant tasks, as a client of that mechanism.** The queue is an interface with two calls, `put` and `runTask`; a task is specified by its `pwp` over the cut at the queue's rank against an ambient interface that contains the queue's, which fits at that rank, so the lock invariant stores it as it is and no task carries the handle (which does not fit). The queue's content is the resource of a lock of the lock library, and the queue is that library's client: `put` and `take` are proved once from a callable lock, and the implementation is stated once, for every ambient interface (`queue_implements`, a `CallSpec.Implements`, by the lock's handle; `queue_implements_iface` with the lock in the residual interface, linked in a second step, `queue_link_two`); its obligation for `runTask` runs the task taken out by handing its stored `pwp` back to the linking theorem. The invariant mentions the ambient interface, so `init` creates a queue at the host once every library its tasks call exists: its worker is linked at the creation (`init_spec_of_worker`, `isQueue_alloc`). A task that puts itself back for ever (coinduction of `pwp`), helpers that call `runTask`, also outside tail position, and the reentrant `decr` (induction or coinduction) are in one queue, safe from the empty heap; `main` creates the queue at the host and the rest of it is linked (`queue_link`, one queue); its proof uses the queue through a kit (a persistent handle, creation with a worker, the link) and never unfolds the handle (`QueueKit`, `main_of_kit`). Two queues whose tasks call each other: the tasks are specified per instance, against the union of the two interfaces (a task specification reused from the one-queue world by `pwp_sub_iface`), and the two implementations link at once (`queue_link_union`, from `queue_implements` twice). `init` does not create two such queues per instance (the worker of the first is forked before the second exists), so the closed program is one proof against the static library, to which the per-instance part is moved by the bridge; it is safe from the empty heap. Nothing in the example is a fixed point of its own (an earlier version used a class of tasks defined as a greatest fixed point). The design for Lantana's own files is in `docs/task-queue-without-step-indexing.md` | `Examples/ProgramLogic/Library/TaskQueueCode.lean` (the programs, `taskWp`, `fits_taskWp`), `Examples/ProgramLogic/Library/LockedQueue.lean` (`content`, `takePost`, `gwp_put`, `gwp_take`, `isQueue`, `isQueue_alloc`, `put_spec`, `take_spec`, `init_spec_of_worker`: the queue over any element predicate), `Examples/ProgramLogic/Library/TaskQueue.lean` (`queueCalls`, `pwp_put`, `pwp_runTask`, `pwp_worker`, `isQueue_alloc`, `init_spec_of_worker`, `put_spec_of_callable`, `take_spec_of_callable`, `put_spec`, `take_spec`, `queue_implements_of_callable`, `queue_implements`, `queue_implements_iface`, `queue_link`, `queue_link_two`, `runTask_spec`, `init_spec`, `QueueKit`, `queueKit`, `not_fits_isQueue`), `Examples/ProgramLogic/Library/TaskQueueClient.lean` (`decr_spec`, `decr_spec_coind`, `forever_spec`, `helper_spec`, `helper2_spec`, their `_sub` forms, `main_of_kit`, `main_spec`, `main_safe`), `Examples/ProgramLogic/Static/TaskQueueCompose.lean` (`ping_spec`, `pong_spec`, `queue_link_union`, `main2_spec`, `main2_spec_cut`, `main2_safe`) |
| **Two libraries in one program: a lock, and the queue with tasks that take the lock.** The lock is a first-order specification of calls (`acquire` returns the protected resource, `release` takes it), with client rules against any interface that contains it and one implementation for every client interface and every residual interface (three lines from `Implements.of_closed`, since its operations are closed programs). A program that puts lock-taking tasks into the queue is verified once, against the union of the two interfaces; the specification of the tasks is the lock library's theorem about its client, reused. The same proof is linked in two ways, with no new proof about either library: the queue first, with the lock passing through as the residual interface, then the lock; or both at once. A lock whose invariant is below the client's level is linked in the same world. The closed program is lifted to every larger cut, does not depend on the decoder above the ranks it uses, and runs in the same world as a saved proposition, at a decoder assembled from two libraries of names by a sum; it is safe from the empty heap in both worlds | `Examples/ProgramLogic/Library/Lock.lean` (`lockCalls`, `pwp_acquire`, `pwp_release`, `pwp_incr`, `Lock.implements`, `Lock.pass_link`, `link_same_world`, `Lock.client_safe`), `Examples/ProgramLogic/Compose/TaskQueueLock.lean` (`client3_spec`, `incr_taskWp`, `link_seq`, `link_union`, `main3_spec_cut`, `main3_spec_dec`, `main3_labels`, `main3_safe`, `main3_safe_labels`) |
| **A specification moved between worlds.** A component is verified once, in a small world: over the cut at a lower rank, at one decoder, against the lock's interface alone, with an invariant of rank zero of its own. One application of the monotonicity theorem makes it a task of a queue of a higher rank: the domain, the decoder, the interface and the mask all change. It is stored in the queue and also called directly, outside tail position. In the closed program the cuts are at 1 and 2 and the two decoders differ at rank 1 | `Examples/ProgramLogic/Compose/TaskQueueWorlds.lean` (`tick_spec`, `tick_taskWp`, `client4_spec`, `truncDec_savedLookupGfp_ne`, `main4_safe`) |
| **An implementation that runs a client's callback between two pieces of its own code.** `withLock l f` acquires, runs the callback, releases, and returns the callback's result. The guarded hypothesis of the linking theorem is the linked family (client code with the handles), and bind holds at any hypotheses, so the implementation runs client code under its own evaluation context and the continuation after a callback may run callbacks again. The algebra of implementations is stated over this family, so `withLock` is an implementation like the others: it is combined with the lock's own operations (same handle, same names) and with the queue, whose stored tasks call `withLock`, all linked at once from the three existing implementations. From the handle of its lock `withLock` has a specification against every interface, at all hypotheses, with any property of the callback's result (`WithLock.spec`), from which the implementation follows; a library built on it calls it by that handle, with no interface for `withLock` and one link (`modify`, whose wrapper runs its client's function). Safe from the empty heap | `ProgramLogic/Judgment/Link.lean` (`linked`, `linked_intro`, `linked_intro_ctx`, `pwp_link`, `CallSpec.pwp_link_call`), `ProgramLogic/Judgment/Implements.lean` (`CallSpec.Impl`, `Implements.union_shared`), `ProgramLogic/Judgment/Call.lean` (`CallSpec.Callable`, `Callable.of_sub`, `Callable.of_closed`, `Callable.union`), `ProgramLogic/Judgment/Implements.lean` (`Implements.exists_handle`, `Implements.pure_handle`), `Examples/ProgramLogic/Library/Lock.lean` (`gwp_acquire`, `gwp_release`, `Lock.callable`), `Examples/ProgramLogic/Library/WithLock.lean` (`withLockCalls`, `pwp_withLock`, `WithLock.spec`, `WithLock.callable`, `WithLock.implements`, `WithLock.safe`), `Examples/ProgramLogic/Library/ModifyOnWithLock.lean` (`modCalls`, `modify_implements`, `modify_link`, `modify_safe`), `Examples/ProgramLogic/Compose/TaskQueueWithLock.lean` (`lockedTask_taskWp`, `client5_spec`, `lockLib_implements`, `link5`, `main5_safe`) |
| **Static interfaces: instances are allocated at run time through a fixed interface.** A registry of instance data in the base, with persistent tokens of rank zero. An invariant family holds the bodies of all registered instances of a static family; with a token it opens as the invariant of that instance does. The call specification of a family over tokens is implemented by the implementations of the instances and a lookup from a token to the handle of its instance, also for interfaces that are not specifications of calls. Under the token of an instance, a judgment against the interface of that instance is one against the family, so client lemmas stated per instance are reused | `Model/Tokens/RegCam.lean` (`RegCam.auth_update_tok`, `RegCam.mem_of_valid_auth_op_tok`, `RegCam.free_eq_op_auth`), `Model/Tokens/Tokens.lean` (`TokenG`), `Model/Tokens/TokensTower.lean` (`TokenIn`, `instTokenG`, `fits_tok`, `ownBase_heapInit_tokFree`), `Model/Tokens/InvFam.lean` (`invFam`, `invFam_alloc`, `invFam_register`, `invFam_acc`, `invFam_lookup`), `ProgramLogic/Judgment/Licence.lean` (`Iface.family`, `CallSpec.family`, `gwp_of_instance`, `CallSpec.gwp_of_instance`, `Implements.family`), `ProgramLogic/Judgment/CallSpec.lean` (`CallSpec.PersFrame`), `ProgramLogic/Judgment/Iface.lean` (`Iface.PersFrame`), `ProgramLogic/Judgment/World.lean` (`gwp_mono_iface_pers`), `ProgramLogic/Judgment/Link.lean` (`linked_mono_handle`), `HeapLang/Laws.lean` (`gwp_fork_ctx`), `HeapLang/Reshape.lean` (`pwp_fork_hyp_reshape`), `ProgramLogic/Level/Level.lean` (`CallSpec.pwpAt_link_names`, `pwpAt_adequacy_init`) |
| **The task queue as a static library.** One interface, fixed before the program runs: `init` (the fork of its worker included) is the creation operation and returns a queue with its token; `put` and `runTask` take the token. The code of the queue is unchanged. The handle of the library is one master invariant holding the handles of all registered queues, allocated before the program starts. The implementation is the per-instance one through the family theorem, plus creation, whose forked worker is a client thread handed to the linked family. The original `main` is one proof against the library's interface, with its task lemmas moved by one-line applications of the bridge, and has the closed statement it had; a task that creates a new queue each time it runs (the number of queues is unbounded and unknown at linking) and two queues with a task that holds both tokens are safe from the empty heap | `Examples/ProgramLogic/Static/TaskQueueStatic.lean` (`initCalls`, `queueLib`, `pwp_init`, `pwp_put_tok`, `pwp_runTask_tok`, `pwp_worker_tok`, `queueFam`, `initCalls_implements`, `queueLib_implements`, `queueLib_link`, `queueLib_closed`, `pwp_of_queue`), `Examples/ProgramLogic/Static/TaskQueueStaticClient.lean` (`main_static_spec`, `main_static_safe`, `decr_spec_tok`, `spawn_spec`, `mainSpawn_safe`, `ping_spec`, `mainPing_safe`; for any persistent family of tokens: `forever_spec_family`, `helper2_spec_family`) |
| **Closures: function specifications allocated at run time.** A development fixes a specification table (a precondition and a postcondition per entry, indexed by a value). The interface has two operations: the evaluation of a closure expression, which registers the closure at an entry from a persistent proof of its body that may assume the token of the function itself; and the call of a registered closure, from its token and the precondition. The master invariant, of the rank of the level, stores the bodies' judgments, which fit there; the implementation of a call takes the β-step and hands the body to the linked family. A recursive function calls itself through its token, with no later and no induction; Landin's knot is one proof with an invariant of rank zero (`∃ f, l ↦ f ∗ fnTok γ f #()`); counters are registered at entries chosen at run time; with the table of saved predicates the specification of a closure is any pair of predicates, stored as their floors at a rank below the level, allocated at run time; packed as a persistent triple, a function carries its own specification, a queue of tokens takes any such function, and a library above the queue is generic in its client's specification. A table may start with functions written as values in the program text. All closed programs are safe from the empty heap | `Examples/ProgramLogic/Tokens/ClosuresSpec.lean` (`fnCalls`, `pwp_fn_create`, `pwp_fn_call`, `savedPre`, `savedPost`, `tableFits_saved`, `pwpAt_fn_create_saved`, `pwp_fn_call_saved`), `Examples/ProgramLogic/Tokens/Closures.lean` (`fnBody`, `fits_fnBody`, `fnFam`, `fn_implements`, `fn_link_alloc`, `fn_link_alloc_of`, `fnBody_intro`, `fn_adequacy`, `fn_adequacy_init`), `Examples/ProgramLogic/Tokens/ClosuresClient.lean` (`spin_safe`, `staticSpin_safe`, `knot_spec`, `knot_safe`, `counters_safe`), `Examples/ProgramLogic/Tokens/SavedFn.lean` (`isFn`, `isFn_create`, `isFn_call`, `hasRank_isFn`, `savedPre_mono`, `savedPre_intro`, `fn_adequacy_saved`), `Examples/ProgramLogic/Tokens/TokenQueueSaved.lean` (`put_fn`, `decr_create`, `helper_create`, `mainS_spec`, `mainS_safe`), `Examples/ProgramLogic/Tokens/Submit.lean` (`wrap_create`, `Submit.spec`, `mainSub_safe`), `Model/Tokens/InvFam.lean` (`invFam_alloc_of`), `Model/Tokens/Tokens.lean` (`TokenG.tokAuth_alloc_list`) |
| **The lock as a static library, and two static libraries in one program.** The resource a lock protects is a proposition, so an instance is a lock value and an entry of a table of resources fixed by the development; the entry is chosen at run time. Creation consumes the resource of the entry and returns the lock with its token; `acquire` and `release` take the token. The master invariant holds the handles of all registered locks; the implementation is the per-instance one through the family theorem, plus creation, which runs no client code. With the queue: one client proof against the union of the two static interfaces, over two registries, both implementations linked at once; the tasks, proved per instance, are moved by the bridges of both libraries | `Examples/ProgramLogic/Static/LockStatic.lean` (`lockLib`, `pwp_newLock`, `pwp_acquire_tok`, `pwp_release_tok`, `pwp_of_lock`, `lockFam`, `lockLib_implements`, `lockLib_link`, `lockLib_closed`), `Examples/ProgramLogic/Static/TaskQueueLockStatic.lean` (`qlLibIface`, `counterTab`, `incr_taskWp_tok`, `main3S_spec`, `client3_static`, `qlLib_link`, `qlLib_closed`, `main3S_safe`), `ProgramLogic/Level/Level.lean` (`CallSpec.pwpAt_link_union_names`) |
| **Handles indexed by propositions: the per-instance client rules, with instances created at run time.** The handle of an instance of a family presented by a specification, and its bridge. For the lock: a persistent handle of rank zero indexed by the protected proposition, with rules for creation, `acquire` and `release` that name no entry of the table; at creation the proposition is an entry up to equivalence, found by instance search over tables built by sums. A lock below the level of its client is used through its invariant handle, created at run time for an arbitrary proposition, which removes the per-instance interface by a link in place; the residual interface must frame persistent propositions and keep the names of the lock at its callbacks. One client lemma (a critical section) is used unchanged with a table handle, with a direct handle and at a link. A lock at the rank of the queue whose resource holds a task of the level of the code that uses it: a task creates a cell and such a lock each time it runs and gives the handle to two tasks it puts into the queue; one proof, generic in the table, safe from the empty heap; the same proof at a sum of two tables, in a program with both kinds of lock | `ProgramLogic/Judgment/Licence.lean` (`CallSpec.handle`, `CallSpec.handle_intro`, `CallSpec.gwp_of_handle`, `CallSpec.pwp_call_handle`), `ProgramLogic/Judgment/Implements.lean` (`Iface.KeepsNames`, `CallSpec.pwp_link_residual_names`), `Examples/ProgramLogic/Static/LockStatic.lean` (`isLockAt`, `hasRank_isLockAt`, `InTable`, `pwp_newLock_at`, `pwp_acquire_at`, `pwp_release_at`, `pwp_of_lock_at`, `Table.ofLoc`, `Table.sum`, `inTable_sum_left`, `hasRank_sum`), `Examples/ProgramLogic/Static/LockHandle.lean` (`pwp_of_isLock`, `keepsNames_queueLib`, `crit_spec`, `crit_at`, `crit_isLock`, `crit_linked`, `newCrit_spec`, `slotRes`, `swap_spec`, `maker_spec`, `mainSlot_spec`, `mainSlot_safe`, `bothTab`, `mainBoth_spec`, `mainBoth_safe`) |
| **No table of propositions is universal.** For every table indexed by the keys of a registry there is a proposition of rank zero that is equivalent to none of its entries (Cantor's argument: "some key whose token does not entail its own entry is registered"). So the propositions that index the instances of a static library are those of a table chosen by the development; a larger table does not remove the choice | `Examples/Model/Tokens/NoUniversalTable.lean` (`diagProp`, `pure_of_tok_entails`, `not_entry_diagProp`, `exists_not_entry`) |
| **Code tokens: stored code that re-enters the structure that stores it.** A queue whose content is a list of tokens of the closures table with their preconditions, behind a lock used by its handle: `put` and `take` against every interface, `runTask`, the worker and `init` against every interface that contains the table's. A closure created after the queue and its worker takes a lock created later still and puts itself back into the queue that stores it; two queues from `init`, one after the other, whose tasks put into each other (what the storing queue does not have as a closed program created at run time). The boundary: a proposition equivalent to the persistent statement that it entails `Q` proves `Q`, so a resource cannot hold a judgment that assumes that resource. All closed programs are safe from the empty heap | `Examples/Model/Basics/NegativeFixpoint.lean` (`curry`, `no_negative_fixpoint`), `Examples/ProgramLogic/Tokens/TokenQueue.lean` (`taskTok`, `tqContent`, `isTQ`, `hasRank_tqContent`, `put_spec`, `take_spec`, `runTask_spec`, `worker_spec`, `init_spec`, `taskWp_of_tok`), `Examples/ProgramLogic/Tokens/TokenQueueClient.lean` (`decr_create`, `helper_create`, `mainT_spec`, `mainT_safe`), `Examples/ProgramLogic/Tokens/TokenQueueTwo.lean` (`ping_create`, `mainTwo_spec`, `mainTwo_safe`), `HeapLang/Tactics.lean` (`hl_closure_guard`, `hl_pures_to_closure`) |
| **A context switch with an opaque caller: an interface and a context store.** Thread code is verified by `pwp` against the interface of the store (not a specification of calls, but composable: an operation is a machine instruction or a ghost exchange, with the caller's continuation as an opaque wand). On a two-hart machine with `swtch`, interrupts and a trap vector, the *context store* is one invariant of rank `b` that holds, for each context, its parked continuation (a wand into that `pwp`) or a token. The switch operation takes the caller's continuation as an opaque wand, a token for the target and a payload, and assumes nothing about the target's code; a second operation parks the continuation of a new context, a third takes the record of a context that will not be resumed back out. The interface is stated over a predicate `Sw` of *switch points*: the switch operation says that the hart is at an address with `Sw`, and what code is there is the business of an implementation of the switch (`SwtchLinked`, the one part of linking that depends on that code; the deposit and the withdrawal are implemented for every `Sw`). There are two: the `swtch` instruction (`swtch_linked`, at `IsSwtch P`) and a routine of three ordinary instructions (`routine_linked`, the logical exchange at its load); they share the exchange on the slots (`slots_exchange`). A scheduler, `yield` for any caller and the processes are verified separately against the interface, and four kernels are safe from their initial states: a cooperative one, with two processes that migrate between the harts; a preemptive one, where processes run with interrupts on and a timer handler saves the registers, yields and returns (the handler's contract is a lemma, and an interruptible instruction is proved by coinduction); and one where a process creates another at run time by a deposit. The client lemmas take the switch point as a parameter (`yieldCode sw`, `hSw : Sw sw`) and do not mention the instruction; the cooperative kernel is proved once for every program that contains its code and every implemented switch (`CoopCode.safe`), and is closed for the instruction and for the routine, on a program with no `swtch` instruction. The fourth kernel holds a lock across the switch, as xv6 holds `p->lock`: the lock of a process is an invariant of rank zero whose resource is the process's state cell, with the token of its context while it is runnable; `yield` acquires it and switches to the scheduler, which releases it, and the scheduler acquires it and switches to the process, which releases it, on its first run in `forkret`. The lock holds the token, not the parked continuation, and the resource of the held lock travels in the payloads of the switch, so the store is used as it is. `acquire` (a spin loop, closed by coinduction whatever the hypotheses), the release, `yield` and the scheduler are each specified once, with the continuation at the guarded hypothesis usable at once and the conclusion at all hypotheses, which serves a process at its loop head, the scheduler at its loop head and a first run with no hypothesis; the kernel is proved for every implemented switch and closed on both. The scheduler releases the lock of the process it dispatched. A payload depends on the resumed context and the hart, not on who resumes it, so the scheduler's payload cannot name that process; the cell that names the running process of the hart (xv6's `c->proc`) ties the two: the scheduler keeps half of it across the switch, in the frame of its parked continuation, the process holds the other half (enough to read it, as `myproc()` does), and a resumer gives back a half with the lock's resource, whose value the kept half fixes (fractional points-to, `HeapG.pointsTo_split`, `HeapG.pointsTo_combine` of `Model/Heap/Heap.lean`; `curHalf`, `lockProcRun`, `sched_spec` of `LockSched.lean`). No kernel uses the third operation. The interface is composable (the switch is at any mask that contains the cut), so thread code verified over the cut holds over any larger domain and mask | `ProgramLogic/Judgment/Judgment.lean` (`pwp_acc`), `ProgramLogic/Judgment/Link.lean` (`pwp_link`), `ProgramLogic/Level/WeakestPre.lean` (`fits_pwp_bot`), `Examples/ProgramLogic/Kernel/Machine.lean`, `Rules.lean` (`step_instr`, `step_swtch_fupd_exists`, `step_instr_trap`, `step_load_frac`, `pwp_bot_hstep`), `Boot.lean` (`boot_wp`, `safe_of_wp`), `Smoke.lean` (`count_safe`, `trap_safe`), `Store.lean` (`swtchSpec`, `depositSpec`, `fits_storeIface`, `SwtchLinked`, `slots_exchange`, `swtch_linked`, `deposit_linked`, `withdraw_linked`, `store_wp`, `store_wp_swtch`, `composable_storeIface`, `kwp_mono_world`), `SwtchRoutine.lean` (`routineCode`, `RoutineAt`, `routine_linked`, `store_wp_routine`), `Sched.lean` (`yield_spec`, `sched_spec`, `resume_of_kwp`), `Coop.lean` (`procA_spec`, `procB_spec`, `CoopCode.safe`, `coop_safe`), `CoopRoutine.lean` (`coopRoutine_safe`), `LockSched.lean` (`lockInv`, `lockProcPay`, `lockSchedPay`, `acquire_spec`, `release_spec`, `yield_spec`, `try_spec`, `sched_spec`, with `gwp_hstep` of `Rules.lean` and `gwp_hsw` of `Store.lean`), `LockKernel.lean` (`LockCode.safe`, `lock_safe`, `lockRoutine_safe`), `Preempt.lean` (`handler_spec`, `step_instr_user_trap`, `step_user`, `preempt_safe`), `Fork.lean` (`fork_spec`, `child_spec`, `parent_spec`, `fork_safe`) |
| **The floor as the storage modality.** Evaluation at the truncated world; the laws with the connectives (equivalences for `∧`, `∨`, `∀`, `∃`, `∗`, `□`; one direction for `-∗`, the converse refuted); the floor is "a resource that fits with a closed entailment"; a proof-mode modality whose introduction checks the ranks of the context by instance search. A queue whose invariant stores the floor of the task's judgment at the ambient level: no fitting lemma, no condition on the interface, client and implementation at one level; tasks stored by `imodintro` from contexts with private resources and persistent handles; a task that allocates an invariant of the queue's own rank and opens it; the handle of the queue does not fit and its floor is `False`; safe from the empty heap | `Model/Tower/Floor.lean` (`floor_holds_sect`, `floor_intro`, `floor_elim`, `floor_sep`, `floor_wand`, `floor_wand_converse_fails`, `floor_iff_exists`, `modalityFloor`, `fromAssumption_into_floor`), `Model/Tower/RankLe.lean` (`RankLe`, `FitsBelow`), `ProgramLogic/Level/Level.lean` (`pwpAt_floor`), `Examples/ProgramLogic/Stored/TaskQueueFloor.lean` (`queueCallsF`, `storedTask`, `isQueueF`, `queue_implementsF`, `queue_linkF`, `decr_specF`, `incr_spec`, `oneShot_spec`, `main_safeF`, `not_fits_isQueueF`, `floor_isQueueF`) |
| **Stored code as floors: nested triples and one-shot tasks.** The specification of a function value as a proposition, `isFun r b J f Pre Post := floor r (□ ∀ a, Pre a -∗ judgment of f a at the level b)`, for arbitrary `Pre` and `Post`: persistent, of rank `r` by instance search, monotone in the rank, with consequence, introduction from a persistent context of rank at most `r` (also by coinduction, for a recursive function, whose recursive call may be under an evaluation context) and the call at any coinduction hypothesis. A higher-order function, a recursive closure, a function that is not tail recursive, closures that capture a location or the handle of an invariant, a closure in a cell that one thread replaces while another calls it. A one-shot task `floor r (judgment)` with a private resource, passed through a slot from a sender to a receiver; the task's proof is an ordinary lemma at the ambient level. What a floor cannot hold: the floor at `r` of the handle of an invariant of rank `r` is `False`, and the handle does not fit at `r`, so recursion through the storing cell (Landin's knot) goes through an interface, or the closure is specified one rank higher. Both closed programs are safe from the empty heap | `Examples/ProgramLogic/Stored/StoredCodeFloor.lean` (`isFun`, `isFun_intro`, `isFun_intro_coind`, `isFun_call`, `isFun_weaken`, `isFun_le`, `twice_spec`, `repeat_spec`, `sumTo_spec`, `mkCounter_spec`, `mkCounterInv_spec`, `set_spec`, `call_spec`, `mkCaller_spec`, `storeCaller_spec`, `mainA_safe`, `isTask`, `isTask_run`, `send_spec`, `recv_spec`, `task_spec`, `mainB_safe`), `Model/InvTower/Invariants.lean` (`floor_invP`, `not_fits_invP`), `Model/InvTower/Cut.lean` (`floor_of_entails_exists_tag`) |
| **A claim of a knowledge that is fixed afterwards: a weakest precondition in the invariant that it opens.** The decoder, the licence "run a claim" and the validity of a claim as functions of a knowledge `G`, against an ambient interface; what is known is consistent with no side condition; a consistent knowledge satisfies the licence law, so the closing theorem closes it (the guard), with no law of the ambient interface, and a claim that is known is a `pwp` against the ambient interface, run at any hypotheses. Without the step in validity every claim is valid. In the tower every global knowledge of a level fits at the level, so what is known over the cut at `Rank.succ r` is stored in a label of rank `r`. On HeapLang: the knot and a task that stores itself are tasks from the handle of the cell; closed programs, also with a thread that stores tasks for ever, are safe from the empty heap; no rank is needed for soundness. Claims with an argument and a result: Landin's knot computes the factorial. A claim that is known is a weakest precondition in every larger world and a claim of every family over it. Two levels: the knowledge of the lower level is closed first, and the higher level uses its claims as closed specifications and its theorems as they are. For total correctness: the claims carry a well-founded order and a claim runs only claims below it; a claim that is known is a `twp`; a task stored in a cell opens and overwrites that cell and the program terminates from the empty heap; the knot that computes the factorial terminates, by the order of the arguments | `ProgramLogic/Knowledge/Claims.lean` (`Claims.Consistent.impl`, `Claims.Consistent.pwp_close`, `Claims.known_pwp`, `Claims.known_gwp_run`, `Claims.known_gwp_weaken`, `Claims.known_le_known`, `Claims.known_intro_pure_step`, `Claims.known_fix`, `Claims.pwp_of_claim`), `ProgramLogic/Knowledge/ClaimsTotal.lean` (`Claims.TConsistent.twp`, `Claims.tknown_twp`), `ProgramLogic/Coinduction/Closing.lean` (`Lattice.Consistent.sound`), `ProgramLogic/Combined/Claims.lean` (`Claims.AtLevel.fits_valid`, `Claims.AtLevel.fits_global`, `Claims.AtLevel.fits_known`, `Claims.AtLevel.fits_tknown`), `Examples/ProgramLogic/Knowledge/StoredTask.lean` (`isTask_pwp`, `knot_isTask`, `storeSelf_isTask`, `main_safe`, `mainPar_safe`, `floor_cellInv`), `Examples/ProgramLogic/Knowledge/StoredTaskTotal.lean` (`isTaskT_twp`, `storeSelf_isTaskT`, `runCell_isTaskT`, `mainT_total`), `Examples/ProgramLogic/Knowledge/KnotFactorial.lean` (`fact_isFact`, `knot_isFact`, `main_result`, `fact_isFactT`, `main_total`), `Examples/ProgramLogic/Knowledge/TwoLevels.lean` (`isTask_tri_consistent`, `isTask_gwp2`, `isTask2_of_isTask`, `gwp_run_low`, `gwp_run_high`, `runBoth_isTask2`, `storeKnot_isTask2`, `main2_safe`) |
| **The rules of a claim by its position, with no syntax.** For any family of claims: a plain weakest precondition, against the empty interface, at every global knowledge, or over a smaller world that every global world extends, gives a known claim; a known claim gives the plain weakest precondition at what is known, and the converse holds when the decoder and the postcondition are stable over the global knowledges; a negative position is introduced from a plain weakest precondition and eliminated by anything that gives the known claim; a wand between two claims is introduced by validity at every global knowledge and eliminated into a weakest precondition | `ProgramLogic/Knowledge/Positions.lean` (`Claims.plain`, `Claims.valid_of_plain`, `Claims.known_of_plain`, `Claims.known_of_subWorld`, `Claims.stable_call`, `Claims.fixed_call`, `Claims.negative_intro`, `Claims.negative_elim`, `Claims.negative_elim_subWorld`, `Claims.mixed_intro`, `Claims.mixed_intro_plain`, `Claims.mixed_elim`) |
| **Replacement of the knowledge in a predicate, with no syntax.** For any BI and any type of claims: a polarity gives the positive and the negative claims of a predicate of the knowledge, and flips on the left of a wand; a predicate moves along a polarity when knowledges related along it give it from itself, under any persistent context; one rule per connective, and one for a predicate of predicates. At a family of claims: what is known is withdrawn into the plain weakest preconditions at it given a bridge at every negative claim, and deposited back given one at every positive claim; a predicate with no negative claim is withdrawn with no bridge and is monotone from what is known to every global knowledge, and one with no positive claim is deposited with no bridge. The rules of a claim by its position are its cases at one claim and at a wand between two | `ProgramLogic/Knowledge/Replacement.lean` (`Polarity`, `Polarity.flip`, `Polarity.Rel`, `Moves`, `Moves.claim`, `Moves.sep`, `Moves.wand`, `Moves.forall`, `Moves.comp`, `Moves.weaken`, `Moves.elim`, `Claims.withdraw`, `Claims.deposit`, `Claims.rel_withdraw`, `Claims.rel_deposit`, `Claims.positive`, `Claims.negative`, `Claims.Global.positive`, `Claims.Global.negative`) |
| **An open language for the contracts of a rank, one layer above the combination.** Fragments of operations and signatures over slots; formulas with native leaves, call leaves and nodes of the fragments; a level installs an algebra per slot, and a node of an installed fragment reads by its algebra (the local reduction law), so a library is proved at an abstract signature without unfolding the table of a level; the reading fits at the successor of the rank at every knowledge, so the decoder is stratified; at a global knowledge a call leaf reads as the claim; a known claim runs. A code carries its meaning as a field, with its reading at every global knowledge; its invariant opens to its meaning. The connectives over open binder codes, and the handles of invariants, are libraries of fragments; the handle observes the formula of its child, so its reading does not depend on the knowledge. A level above imports the closed world of a level below. Replacement for codes: one rule per constructor, the handle whatever its child; the reading moves between global knowledges; withdraw and deposit the meaning of a code at a level. On HeapLang: the callback that stores itself, proved once at every signature with the connectives and linked at the world of the examples and at an assembly with a fragment and a type constructor of a third party; Landin's factorial through the same code of a cell; a claim in the postcondition of a claim; a wrapper with its claims in every position, and a slot withdrawn once; a decorator moved along a polarity; a code by recursion on a list; a library with a private invariant, imported once by the level above. All closed programs are safe from the empty heap | `ProgramLogic/Formula/Formula.lean` (`Formula.Fragment`, `Formula.Signature`, `Formula.FragmentIn`, `Formula.Level.eval`, `Formula.Level.fits_eval`, `Formula.AlgebraIn`, `Formula.Level.reduce`, `Formula.Level.stratified`, `Formula.Level.atLevel`, `Formula.Level.read_call`, `Formula.Level.run`, `Formula.Level.subWorld`), `ProgramLogic/Formula/Code.lean` (`Formula.Encoded.node`, `Formula.Encoded.stated`, `Formula.Encoded.read_known`, `Formula.Encoded.claim`, `Formula.Encoded.execute`), `ProgramLogic/Formula/Logic.lean` (`Formula.logicAlgebra`, `Formula.Connectives`, `Formula.Encoded.sep_pred`, `Formula.Encoded.bigSep`, `Formula.Encoded.cell`), `ProgramLogic/Formula/Binders.lean` (`Formula.TyOps`, `Formula.Ty`, `Formula.Encoded.existsData`), `ProgramLogic/Formula/Invariants.lean` (`Formula.Level.inv_acc`, `Formula.Level.inv_alloc`, `Formula.Encoded.inv_acc`, `Formula.Encoded.inv_alloc`, `Formula.handlesAlgebra`, `Formula.Encoded.eval_inv`, `Formula.Level.ground`), `ProgramLogic/Formula/Import.lean` (`Formula.Level.Above.import_plain`, `Formula.Level.Above.import_known`, `Formula.Level.above`), `ProgramLogic/Formula/Replacement.lean` (`Formula.Encoded.moves_wand`, `Formula.Encoded.moves_inv`, `Formula.Encoded.move_read`, `Formula.Level.withdraw`, `Formula.Level.deposit`, `Formula.Level.positive`), `Examples/ProgramLogic/Formula/` (`FormulaClient.exchange_safe`, `Cells.exchange_safe`, `FormulaLink.safety`, `Cells.factorial_result`, `Nested.twice_result`, `Positions.wrapper_known`, `Slot.take_wand`, `Decorator.moves_contract`, `Decorator.withdraw_known_input`, `CellList.withdraw_cells`, `ImportReader.main_result`) |
| **Libraries verified apart.** The contracts of a task queue and of its jobs are ordinary specifications over an abstract weakest precondition, queue handle and task predicate; a client, a facade, the bodies of callbacks and the providers are proved from them and use neither foundation (R6); a registration rule, also for callbacks that need each other, makes a callback a task when its body is safe at every instance of the program logic. The queue whose tasks are known claims gives the contracts and proves the rule by the coinduction of what is known, and links the client, a registered client of the jobs, a pair of callbacks that need each other, and a callback that opens its own invariant. A second backend with ranks and no knowledge links the same client proof and admits no registration | `Examples/ProgramLogic/Modules/` (`Modules.application_wp`, `Modules.packageJobs`, `Modules.GroupRegistration.registration`, `Modules.importSend`, `Modules.Relay.schedule`, `Modules.Queue.groupRegistration`, `Modules.Queue.application_safe`, `Modules.Queue.scheduleExchange`, `Modules.Mailbox.application_safe`, `Modules.Mailbox.no_registration`) |
| **The limits of the weakest precondition at what is known, and of rewriting.** It does not give the known claim, for a load and for an application of a value with a native postcondition, so neither negative elimination nor mixed introduction holds from plain weakest preconditions; the world at the top knowledge does not extend the world at what is known, and their decoders disagree at rank `0`. Two formulas that read alike at every knowledge have distinct registry tags, so a child under the handle is not replaced by a formula with the same meaning; the handle of a code whose reading changes with the knowledge reads alike at every knowledge, and its allocation owes the meaning of the child | `Examples/ProgramLogic/Formula/PlainNotKnown.lean` (`not_known_of_plain`, `not_negative_elim_plain`, `not_mixed_intro_plain`), `Examples/ProgramLogic/Formula/PlainNotKnownCall.lean` (`not_known_of_plain_call`), `Examples/ProgramLogic/Formula/NoSameRankImport.lean` (`not_subWorld_top`, `not_decAgree_top`), `Examples/ProgramLogic/Formula/NoRewriteUnderHandle.lean` (`equal_reading_distinct_tags`, `eval_inv_wandCode`, `wandCode_inv_alloc`) |
| **A task queue whose tasks are known claims; the lock over its accessor.** The body of the queue's invariant holds claims of the knowledge, so a task owns the handle of its own queue; `put` and `take` are those of the queue on a lock, and `acquire` and `release` are proved once for every accessor of the lock, the invariant of a name read as the lock's body among them; safe from the empty heap | `Examples/ProgramLogic/Library/TaskQueueKnown.lean` (`TaskQueueKnown.element`, `Layout.forever`, `Layout.counter`, `TaskQueueKnown.main_safe`), `Examples/ProgramLogic/Library/Lock.lean` (`Lock.Access`, `Lock.Access.acquire_spec`, `Lock.Access.of_invP`, `Lock.Access.of_invU`) |
| **The program logic uses the knowledge of the model.** The stored judgment is defined as what is known for the step of the program; it is the greatest fixed point of the step, so the judgment against a composable interface, and over a cut it fits at the cut because the judgment does; it is what is known in the open world, and the total judgment is what is known at the least closed cut. The licence of a knowledge is one definition, the family over the knowledge of the specifications of its members: the licence of the claims is the family of the specifications of single runs, and the interface of a table of tokens is the family over its tokens. An invariant family of persistent handles that implement their calls implements the family over its tokens. Tokens and scopes are not what is known for a validity: their knowledge grows at run time | `ProgramLogic/Stored/Judgment.lean` (`stored`, `stored_eq_gfp`, `stored_eq_pwp`, `stored_eq_knownAt`, `twp_eq_knownAt`), `ProgramLogic/Combined/Stored.lean` (`storedAt_eq_pwpAt`, `fits_storedAt`, `storedAt_floor`), `ProgramLogic/Judgment/Licence.lean` (`CallSpec.family`, `CallSpec.Implements.family`), `ProgramLogic/Knowledge/Claims.lean` (`Claims.runOne`, `Claims.runSpec`, `Claims.Consistent.impl`), `ProgramLogic/Tokens/Table.lean` (`CallSpec.Implements.invFam`), `Examples/ProgramLogic/Static/TaskQueueStatic.lean` (`queueLib_implements`) |
| **Instances known in a scope: the judgment at the logic of monotone predicates.** The registry, the heap and the program interface lifted to `MonPred` over a preorder; world satisfaction and the masked update pointwise; closed judgments agree with the base logic. Locks created at run time for arbitrary propositions of the library's rank, with ordinary specifications: a function that creates a lock called twice under bind, a lock given to forked threads, unboundedly many locks by coinduction; the interpretation in the base logic and closed safety; knowledge is not objective | `Model/Scoped/Instance.lean` (`registryMonPred`, `liftDec`, `wsat_liftDec`, `monPred_at_fupd_liftDec`), `ProgramLogic/Scoped/Instance.lean` (`monPred_at_pwp_closed`, `pwp_embed_closed`), `HeapLang/Scoped.lean` (`liftsProgramG_heapLang`), `Examples/ProgramLogic/Scoped/LockScoped.lean` (`knows`, `not_objective_knows`, `real`, `lockScopedCalls`, `pwp_newLock_scoped`, `pwp_acquire_scoped`, `pwp_release_scoped`, `twoCounters_spec`, `mainFork_spec`, `spawner_spec`, `pwp_scoped_link`, `mainFork_safe`, `mainSpawn_safe`) |
| Linking through a weakest precondition that is inductive in its steps and coinductive at named points (abstractly, a mixed fixed point), when an interface operation ends at a named point, or when it hands control to a stored inductive segment without interface operations, so that the operation itself stays in the inductive part; such a fixed point fits at a rank when its operators preserve fitting, and with the step functional as its step operator, over the cut at `b`, it fits at `b`. Lattice statements and one fitting theorem: no weakest precondition of this kind, and no adequacy theorem for one, is built | `Examples/Model/Order/MixedFixpoint.lean` (`mixedFix_link`, `lfp_seg_link`, `mixedFix_link_seg`, `gfp_gfp_diag`, `fits_mixedFix_of`), `Examples/ProgramLogic/Compose/MixedFixpoint.lean` (`fits_mixedFix_wpPre`) |

## What the tests showed

*Expressivity.*

* Three forms of restricted impredicativity are available and useful. (1) Native storage at
  ranks: any proposition below a rank, including invariants, updates and weakest preconditions
  over a lower cut. (2) Names, which are data that a decoder reads: an invariant of rank `r` may
  contain handles of invariants of the same rank, so recursive and cyclic invariant-protected
  structures live at one rank, and a saved proposition may speak of the cell that saves it.
  (3) Interpretations of the names of one rank by knowledge at a closed cut
  (the least and the greatest fixed point are its two extreme cuts), or by any decoder for which
  the wanted equation is proved by hand (§2: a body with a weakest precondition that opens the
  same invariant).
* A fourth form, from note 3: a contract that refers to its own class negatively ("safe against
  every valid peer") is stored through an independently described lower-level class that
  Theorem 1 proves equal to it. This costs three proofs per contract (admissible tests,
  composition, testing). It is not automatic: for closures that may resume their peer in
  non-tail position composition fails (`not_pwp_nonTail_relay_zero`), and a contract that depends
  on a fixed part of the forgotten world has no lower-level description
  (`fixed_handler_not_representable`).
* A fifth form, by an interface: what an invariant of rank `r` cannot hold as a
  proposition (the handle of a library of rank `r`, the specification of a function that
  opens it), code of the level `r` holds as a token of rank zero, and reaches through an
  operation of a fixed interface. Instances of a library and specifications of closures are
  allocated at run time this way; the libraries, the shape of their specifications and the
  tables that instances are indexed by are fixed per development.
* A sixth form, by the floor: an invariant of rank `r` holds `floor r Q` for any `Q`, in
  particular code verified at the ambient level that allocates and opens invariants of rank `r`
  and above. The restriction is on the proof of the stored proposition (a context of rank at
  most `r`), not on what the stored code does.
* A seventh form, by scopes: a handle for an instance created at run time whose resource has
  the rank of its users is a proposition of the logic of monotone predicates over scopes, not
  of the tower; it is persistent and not objective, so it is passed to continuations and forked
  threads and is not stored.
* An eighth form, by a knowledge (note 4): an invariant of rank `r` holds a *claim* that code is
  safe at the level `Rank.succ r`, the level that opens that invariant, with a postcondition.
  The claim is a proposition of a knowledge that the proofs are parametric in and that is fixed
  afterwards. Only the inclusion of what is known in what is valid at it holds, and soundness
  uses only that. Recursion through the store is proved with no induction (the knot that
  computes the factorial), and terminates when the claims carry a well-founded order. The
  claims and the shape of their specifications are fixed per development. The form is the
  model's before it is the program logic's: with no program, an invariant of rank `r` holds a
  masked update that opens the invariants of rank `r` (`Examples/Model/Knowledge/`).
* The eight forms are instances of one scheme: a knowledge, a validity, a way to a consistent
  knowledge, and a closing (the table of *One scheme*). They are the regimes of knowledge at a
  cut. Monotone validity is solved exactly at a closed cut (blocks, interfaces, tokens),
  validity over lower ranks by recursion on the rank (native storage, floors), antitone
  validity exactly at the cut of what passes a set of tests (contracts), and validity with no
  law by an inclusion, in the open world (claims).
* One language serves the contracts of a rank across libraries verified apart. With formulas
  whose call leaves are claims, a contract that mentions claims of its own rank is stored with no
  decoder written by its author, and it is written once, as a code of the proposition that it
  means. The language is open: a library states the fragments that it needs, is proved once by
  the local reduction law, and is linked by instantiation at a world that adds fragments and
  type constructors of its own (`Examples/ProgramLogic/Formula/Link.lean`). Replacement needs no
  syntax: it is a judgment on the meaning, in the knowledge foundation, and a code is moved by one
  rule per constructor. A client of a queue and the authors of its callbacks are verified against
  ordinary specifications and a registration rule, with no rank and no knowledge (R6), and the
  same client proof links with the queue by knowledge and with a backend that uses ranks alone.
  A claim in the queue's invariant may own the handle of its own queue
  (`Examples/ProgramLogic/Library/TaskQueueKnown.lean`), which no queue of judgments or floors
  allows.
* The limits are results. The plain weakest precondition at what is known is not a known claim:
  a known claim is valid at every global knowledge, the top one included, and for a load and for
  an application of a value with a native postcondition the top knowledge separates the two
  (`not_known_of_plain`, `not_known_of_plain_call`). So a negative position is not eliminated,
  nor a mixed one introduced, from plain weakest preconditions; for an application of a value
  with the postcondition `True` the question is open. The world at the top knowledge does not
  extend the world at what is known (`not_subWorld_top`), so a closed world is imported only by a
  level of a higher rank (`Level.Above.import_plain`). A formula is more than its meaning: two
  formulas that read alike have distinct registry tags (`equal_reading_distinct_tags`), so a
  child under the handle, which observes formulas, is not rewritten by its meaning. A client that
  only schedules named jobs asks less of a queue than an author of new callbacks: the mailbox
  gives every job and admits no registration (`no_registration`). Registration quantifies over
  every decoder, so it does not admit a body that opens an invariant of its own; such a callback
  is proved as a known claim directly.
* The theory has two parts, and self-reference is in the first. The model holds the logic,
  stratified storage, higher-order ghost state and knowledge at a cut, and reaches no program
  logic and no language
  (`scripts/check-layers.py`, R1). Knowledge at a cut is the one theory of self-reference: a
  block of labels is defined as knowledge at a closed cut, an anchored fixed point is knowledge
  at the cut of what passes its tests, and strata and measures are regimes of it, each a library
  that imports it. The program logic is the monotone regime with a guard: the stored
  judgment is knowledge in the open world and the total judgment knowledge at the least closed
  cut, claims are knowledge at a validity of mixed variance, and the closing theorem removes the
  licence of a knowledge as it links an interface. The families over tokens are the licence of
  a knowledge, one definition for the claims and for a table of tokens. Tokens and scopes are not
  what is known, and cannot be: they name the members of a knowledge that grows at run time
  (*The core and the libraries*, under *Design*). The closing of claims does not go through
  linking: it is the closing theorem at the identity, and asks nothing of the ambient interface.
* The two foundations are independent, and each reaches a useful result alone (R6).
  Stratification gives higher-order storage with no knowledge: a rank stores exactly what fits
  at it and the meanings of its names (`storable_iff`), and the floor examples use the level of
  the program logic and no knowledge (`Examples/ProgramLogic/Stored/StoredCodeFloor.lean`,
  `Examples/ProgramLogic/Stored/TaskQueueFloor.lean`). Knowledge gives a closed program theorem
  with no rank: a callback that stores itself, proved once against an interface, is safe from
  the empty heap on the flat world (`Examples/ProgramLogic/Foundations/CallbackFlat.lean`).
  They meet in one induction, that a validity that preserves fitting has generated knowledges
  that fit (`fits_generated`), and the same proof of the callback is closed on the tower, where
  a client keeps a private proposition next to a task in a native invariant one rank up
  (`Examples/ProgramLogic/Foundations/CallbackTower.lean`). What the ranks add to claims is
  native storage next to the names; soundness does not need them.
* The model gives impredicativity with no program, and it stops where a step is needed. A masked
  update that opens the invariants of rank `r` is what is known for its validity, is stored in an
  invariant of rank `r`, and is run by whoever takes it out
  (`Examples/Model/Knowledge/StoredUpdate.lean`). The proof that puts it in is parametric in the
  knowledge: it keeps, moves and puts back the claims that it finds, and does not run them. With
  a measure it runs those below it (`Examples/Model/Knowledge/MeasuredUpdate.lean`). An update
  whose proof runs a stored update of its own rank and of no smaller measure, the update that
  runs itself first of all, is not available (no negative theorem is proved), and it should not
  be: an update has no step, and such a proof is circular. The program logic admits it after a step of the program, the guard,
  which is the one thing that it adds to the model; the closing theorem discharges it.
* Where the judgment of stored code sits decides what must exist first. Stored as a judgment
  against an interface, everything the code calls is fixed when the store is created (two
  storing queues whose tasks put into each other link, and do not both come from `init`).
  Stored as a token of a code table, the store is a first-order structure created at any time,
  and the code is a closure created after what the proof of its body holds. Stored as a floor,
  the code uses what has a rank at most that of the store. Stored as a claim, the store holds
  a proposition of a knowledge that is fixed afterwards, and the code is proved against every
  global knowledge. None of them closes the circle exactly: a resource cannot hold a judgment
  that assumes that resource (`curry`, `no_negative_fixpoint`); a claim keeps one inclusion.
* What is not available: an invariant whose body is an arbitrary proposition of its own rank or
  above (`nspace_not_subset_cut`), weakening of an invariant's body (`not_inv_covariant`), and a
  uniform variance rule for a decoder that occurs in a world satisfaction (`not_monotone_vspec`).
* Propositions that entail each other are equal in this model, so agreement on stored
  propositions is equality and the bi-entailment rule for invariant bodies is trivial.

*Usability.*

* No later: opening gives the body, loads and stores use the points-to directly, there is no
  timelessness and no later stripping. Coinduction for `pwp` replaces Löb induction. With plain
  coinduction the candidate has to cover every intermediate expression, since one unfolding is one
  step; parameterized coinduction removes that. `pwp_pcoind` names the loop heads as a family;
  `gwp_cofix_indexed` takes the loop's specification itself as the candidate, and the recursive
  call is closed by the hypothesis also under an evaluation context.
* Ranks need no annotation in the common cases. Manual steps remain where the rank of a body
  depends on a bound variable, for the side conditions on masks (decided at `Nat`, proved by hand
  from the order laws at the ordinals), and for a `def` that hides a connective.
* The logic's parameters (the domain, the decoder, sometimes the signature of names) are not
  inferred at the adequacy theorems and at some accessor lemmas and must be written out, and a
  closed theorem names its world, as `(GF := Over NoLabels RegF)` or `(GF := Over TU RegF)`
  in `Examples/ProgramLogic/Knowledge/KnotFactorial.lean`. There is no
  notation for masked updates and weakest preconditions yet.
* The world of a development is a product of the components of its libraries, and instance
  search finds each of them (`Examples/Model/Ghost/Worlds.lean`). A library whose interface
  reads types off the type of propositions needs a class of its own for its component, with
  those types as out-parameters (*Ghost state*): a world has one registry of invariants and one
  heap.
* The rules of a static library do not determine the library's parameters (its rank, its
  registry, its table) from the expression of the call, so they are written out at each use;
  and a master invariant sits one rank above the handles it holds, so a library in static
  form is linked one level higher than one of its instances alone.
* Instance search does not find that a union of three interfaces of call specifications is
  composable within its default size bound; the proofs step to a smaller union or give the
  instance by hand.
* What is stated over what it does not depend on is what gets reused. The kernel's store over
  a predicate of switch points serves two implementations of the switch, and a kernel proved
  for every program that contains its code is closed on each in a few lines; operations proved
  from a callable lower library serve the link by handle and the link by interface; a program
  proved over a kit of a queue is not proved again for another queue; `put` and `take` proved
  over an element predicate serve the four queues; and `acquire` and `release` proved over an
  accessor of the lock serve the lock invariant and the invariant of a name read as the lock's
  body (`Lock.Access`). A client proved over contracts with an abstract weakest precondition and
  task predicate links with two backends (`Examples/ProgramLogic/Modules/`).
* A specification with its continuation at the guarded hypothesis usable at once and its
  conclusion at all hypotheses (`gwp … g g` to `gwp … r g`) may contain a loop and serves every
  caller: a loop head under coinduction, a caller with no hypothesis, an implementation in a
  linking context. The pair of families of the machine rules has it as an instance
  (`gwp_hstep`, `gwp_hsw`), and cannot itself hold a loop.
* `hl_pures` takes the pure step of a closure expression, so a creation of a code table is
  passed without an error; `hl_pures_to_closure` stops there. A call into a guarded hypothesis
  needs the last pure step before it taken by `gwp_pure_reshape`, not by `hl_pures`.
* The proof mode does not see through definitions: a decoder defined by pattern matching should
  be an `abbrev`, or be unfolded by a rewriting lemma before `icases`.
* A proof of a claim reads as a proof against an interface. A family of claims should be an
  `abbrev` (the proof mode must see its projections), and it is given explicitly where a claim
  is run (`(tasks b).gwp_run_post`); a claim that is a pair is named there (`(c := (f, n))`). A
  claim of partial correctness is introduced after a pure step given as a `PureExec` term
  (`Claims.known_intro_pure_step`), where a claim of total correctness is a `twp` goal on which
  `hl_rec` works. Lemmas about the invariants that hold claims are stated at an arbitrary
  knowledge, once, and serve every proof of a claim (`gwp_load_cell`).
* A contract written as a code is stated on the proposition that it means, and its proofs never
  unfold the formula: the invariant of a code opens to that proposition. The meaning is a field
  that the constructors compute, so a code is written once and its meaning, stated in the form
  its users destructure, is checked by `rfl` (`Encoded.stated`); a code defined by recursion has
  its equations by computation (`CellList.cells_cons`). A library proved at an abstract
  signature is linked by instantiation in one line (`FormulaWorld.Cells.exchange_safe`). That a
  contract moves along a polarity is proved by its rules, one per constructor, and the bridges of
  a withdrawal or a deposit are read off the polarity (`Decorator.moves_contract`).

## For the port revision

This package is safety only: it has no obligations, fuel, measures, layers or trace
guarantees. `docs/simplifying-the-port.md` is the proposal for the port and reports five
trials on a copy of it, liveness through an interface among them. This section says what to
take as the model for each part. `docs/studying-the-prototype.md` is the handoff for the
agent of that revision: the setup, an order of study with what to check at each step, and the
correspondence between this package's notions and the port's. The two are divided alike:
`Model/` is the part that the port has in `Lantana/BaseLogic/`, and `ProgramLogic/` the part
in `Lantana/ProgramLogic/`.

**What to copy, in dependency order.**

1. The step functional with its laws stated for any fixed point or pre-fixed point
   (`ProgramLogic/Judgment/Core.lean`: `wpPre`, the `wpPre_fp_*` lemmas), so that every rule is proved once
   and holds for each judgment built on it (`gwp`, `twp`).
2. Interfaces as a lattice (`ProgramLogic/Judgment/Iface.lean`: `∅`, `∪`, `≤`, `Iface.Sub`; families over
   tokens are in `ProgramLogic/Judgment/Licence.lean`) with
   laws asked only where they are used: `Iface.MaskMono` for linking at masks,
   `Iface.PersFrame` for a change of interface under a persistent proposition,
   `Iface.Composable` for unfolding and fitting, `Iface.NotValue` for inversion at a value.
3. Specifications of calls (`ProgramLogic/Judgment/CallSpec.lean`) and their algebra: an operation is a call
   with a precondition and a continuation from its postcondition.
4. The judgment as a greatest fixed point up to a closure (`ProgramLogic/Coinduction/GPaco.lean`,
   `ProgramLogic/Judgment/Closure.lean`, `ProgramLogic/Judgment/Judgment.lean`: `gpaco`, `wpStep`, `wpClo`, `gwp`): the rules of bind, consequence, frame
   and update hold at all hypotheses because the three constructions are in the closure.
   State every rule for `gwp … r g`.
5. Simulation (`ProgramLogic/Coinduction/Simulation.lean`: `gpaco_sim`, `gpaco_bot_sim`), which gives the
   monotonicity of the judgment in all its parameters (`gwp_mono_world`) and linking
   (`pwp_bot_sim`) from one argument each (`ProgramLogic/Judgment/World.lean`).
6. The call rule and what makes a library usable (`ProgramLogic/Judgment/Call.lean`): `CallSpec.Callable`
   (from the interface, or from a closed implementation), handles, `gwp_of_instance`.
7. Linking and implementations (`ProgramLogic/Judgment/Link.lean`, `ProgramLogic/Judgment/Implements.lean`): `linked`,
   `pwp_link`, the obligation of one call (`CallSpec.pwp_link_call`), `CallSpec.Implements`
   with its algebra (`union`, `pass`, `mono`, `of_closed`, `family`).
8. Adequacy over the judgment against the empty interface (`pwp_empty_fp` in
   `ProgramLogic/Judgment/Judgment.lean`; `ProgramLogic/Judgment/Adequacy.lean`); there is no
   separate closed judgment.
9. The rank layer (`Model/Tower/`, `ProgramLogic/Level/`): `Fits` and rank inference
   (`HasRank`), cuts (`Model/InvTower/Cut.lean`), the fitting of a judgment over a cut
   (`fits_pwp_bot`, `ProgramLogic/Level/WeakestPre.lean`), the level form `pwpAt` with
   `pwpAt_mono`, `fits_pwpAt`, `pwpAt_link_names`, `pwpAt_adequacy`
   (`ProgramLogic/Level/Level.lean`); floors (`Model/Tower/Floor.lean`, `pwpAt_floor` in
   `ProgramLogic/Level/Level.lean`); families of invariants and tokens
   (`Model/Tokens/InvFam.lean`, `Model/Tokens/Tokens.lean`, `Model/Tokens/TokensTower.lean`).
10. The HeapLang instance (`HeapLang/`): heap rules at all hypotheses (`Laws`), the
    reshaping class (`Reshape`) and the `hl_*` tactics (`Tactics`); the closed-world setup
    once (`HeapLang/Adequacy.lean`).
11. Only where an invariant must hold the judgment of code that opens it: knowledge at a cut
    (`Model/Knowledge/`, which depends on `Model/Order/` alone; of the regimes in
    `Model/Regimes/`, those that are used), storage of what is known
    (`Model/Combined/Support.lean`), the closing theorem for a knowledge
    (`ProgramLogic/Coinduction/Closing.lean`, on top of 5) and claims
    (`ProgramLogic/Knowledge/Claims.lean` on top of 7; `ProgramLogic/Knowledge/ClaimsTotal.lean`;
    `ProgramLogic/Combined/Claims.lean`, which adds only that validity preserves fitting).
12. Only where libraries verified apart share contracts of one rank: the rules of a claim by its
    position and replacement (`ProgramLogic/Knowledge/Positions.lean`,
    `ProgramLogic/Knowledge/Replacement.lean`) and the formula language
    (`ProgramLogic/Formula/`, on top of 11), with the contracts and the registration rule of
    `Examples/ProgramLogic/Modules/` as the pattern of the public interface.

Items 1 to 8 and the claims of 11 use no rank (R6), so here they hold on the flat world of
`Model/Inv/Flat.lean` as well as on the tower. `Examples/ProgramLogic/Foundations/Callback.lean`
is the pattern for a proof that should not depend on the world: claims proved against an
interface that asks for the equation of the decoder at the global knowledges
(`Layout.Realizes`), closed on the flat world by `rfl` and on the tower by `fits_generated`.

**The world over any ghost state.** The port's world is this package's world at the ghost state
of invariants alone: `World I B (Over U RegF)` is, by `rfl`, a base and at every rank a cell of
labels for every name (`Examples/Model/Ghost/Worlds.lean`), the world of
`NoStepIndex/Tower/World.lean` on `agent/no-step-index-port`. The port's other ghost state is
first-order and sits in the base (`iOwn γ a`, over the algebras of a `WorldSig`), which is here a
component of the base with names (`BaseIn`, `BNamed`, `ownBaseNamed`). Taking the world over
any `GF` changes statements, not proofs: propositions are `IProp I B GF`, the signature of names
is read off the component of invariants (`InvIn GF U`), and the class that fixes the decoder is
`LabelGS`, which is not a class of invariants. The judgment does not mention `GF`
(`ProgramLogic/Judgment/` and `ProgramLogic/Coinduction/` are over any registry and decoder);
the level layer and adequacy take the world as a parameter. What the port gains: saved
propositions as ghost state with no invariant and no mask (the port has them as invariant names
with a trivial body, `NoStepIndex/Tower/Saved.lean` there), and ghost state of a rank, which
holds propositions, for those of Lantana's libraries that need more than first-order ghost
state.

**What depends on the judgment being a greatest fixed point.** A liveness judgment mixes least
and greatest fixed points, so these need a second look in the port: the unfolding
`pwp_eq_gfp`/`pwp_unfold` and the guarded bind `gwp_bind_guarded`; fitting over a cut
(`fits_pwp_bot`, from `fits_gfp_of`, and through it `fits_storedAt`; the least-fixed-point
analogue is `fits_twp_of`);
linking (`pwp_link`, `pwp_link_frame`, `CallSpec.pwp_link_call`, all from `pwp_bot_sim`); the
coinductive closing of claims, which is the same theorem at the identity
(`Claims.Consistent.pwp_close`, by `Lattice.Consistent.sound`; the closing by
a measure, `Claims.TConsistent.twp`, uses no law of the judgment); and
the two hypotheses `r`/`g` in `Callable` and `Implements`. The trials on the port
(`Lantana/ProgramLogic/Interface.lean` on `agent/no-step-index-port-trials`) carry linking
over to `lWP` as a second judgment `lwpI`.

**The model for each of Lantana's examples.**

| Lantana | Closest file here | What this file does not cover |
|---|---|---|
| Handoff (a receiver that spins on an inbox) | `Examples/ProgramLogic/Stored/StoredCodeFloor.lean`, part B: `isTask` (the floor of a judgment, not persistent), `send_spec`, `recv_spec` (a spin on `xchg` by `pwp_pcoind`), `mainB_safe` | the inbox obligations, the moves of fuel, the guarantee; `send` overwrites (the client sends once) |
| Task queue with its reentrant client | `Examples/ProgramLogic/Library/TaskQueue.lean`, `Examples/ProgramLogic/Library/LockedQueue.lean`, `Examples/ProgramLogic/Library/TaskQueueClient.lean` (`decr_spec`, `main_safe`); variants: `Examples/ProgramLogic/Stored/TaskQueueFloor.lean` (floors), `Examples/ProgramLogic/Tokens/TokenQueue.lean` (closures created after the queue), `Examples/ProgramLogic/Static/TaskQueueStatic.lean` (queues created at run time), `Examples/ProgramLogic/Library/TaskQueueKnown.lean` (tasks that are known claims and own the handle of their queue); its public contracts, clients and callbacks verified apart: `Examples/ProgramLogic/Modules/` | "every task runs", the worker's inbox, Lantana's queue library (here a list in one cell behind a spin lock) |
| Flag | `Examples/ProgramLogic/Library/TaskQueueClient.lean`: `flagInv`, `wait_spec` (an invariant of rank zero; the wait by coinduction); used by `Examples/ProgramLogic/Tokens/Submit.lean` | the protocol `0 until 1` and its obligation, fair termination of `wait`, "stays 1" |
| Ticket lock | no file; closest `Examples/ProgramLogic/Library/Lock.lean` (a spin lock on `xchg`: `lockCalls`, `isLock`, `Lock.implements`, `Lock.callable`); for locks created at run time `Examples/ProgramLogic/Static/LockStatic.lean` (`isLockAt`) and `Examples/ProgramLogic/Scoped/LockScoped.lean` | tickets by `FAA`, ghost maps and variables, deallocation, fairness |
| The toy machine with harts and a scheduler | `Examples/ProgramLogic/Kernel/`: `Machine`, `Rules`, `Store`, `Sched`, `Boot`, `Coop`, then `Preempt`, `Fork`, `LockSched`, `LockKernel` | two harts and two processes, fixed; no sleep and wakeup, no exit, no process table, no devices, no crash, no privilege modes; `Preempt` and `Fork` are closed on the `swtch` instruction only; judgments are stored over a cut with `Fits`, not as floors |

**Known restrictions of the prototype.**

* The kernels are written for two harts and two processes.
* A used one-shot entry of the closures table is not armed again, and a stored body opens
  only invariants below the table's level (`Examples/ProgramLogic/Tokens/OneShot.lean`, "What one-shot entries
  cannot do").
* A static library indexes its instances by first-order data, and what an instance is
  specified with is an entry of a table fixed by the development; no table contains every
  proposition (`Examples/Model/Tokens/NoUniversalTable.lean`). The sections "Functions with their own
  specification" and "Instances known in a scope" above say what is done about it.

## Layout

`docs/no-step-index-review-guide.md` lists every file bottom-up, with a brief on each. In short,
the 226 files of `NoStepIndex/` (`NoStepIndex.lean` imports them all), in the order of the layers,
with the foundation of each directory of the theory (R6):

    Model/                                 Part I, the model (60 files)
      Order/          core     common      complete lattices, Knaster–Tarski, parameterized
                                           coinduction, the monotone envelope; least and greatest
                                           fixed points in a BI
      Logic/          core     common      the base logic Pred M, upward-closed predicates on a
                                           resource algebra, and its soundness
      Tower/          core     ranks       the stratified model over any ghost state: ranks, the
                                           world, Fits and rank inference, exact storage, the
                                           floor, fixed points that fit
      Ghost/          core     ranks       higher-order ghost state: ownership at a rank,
                                           components, ghost names, the base; labels, decoders and
                                           Storable
      Knowledge/      core     knowledge   what is known, the meet of the generated knowledges;
                                           knowledge at a cut; robust knowledge; on a lattice and
                                           in the logic (note 4)
      Regimes/        library  knowledge   knowledge at a cut for a monotone, an antitone, a
                                           stratified and a measured validity
      Contracts/      library  knowledge   anchored fixed points, descent, reflection (note 3)
      Labels/         library  ranks       signatures of names, the contract of a block of labels,
                                           open blocks and their sums (note 2)
      Saved/          library  ranks       saved propositions and saved predicates
      Inv/            library  common      world satisfaction, the masked update and invariants
                                           over an abstract registry and any decoder; the order on
                                           worlds; the cell of a name; the flat model of the
                                           registry, with no ranks
      InvTower/       library  ranks       invariants in the tower: the registry as a component of
                                           ghost state, cuts, invariants at a level
      Heap/           library  ranks       the heap: its interface, its algebra, its model in the
                                           base
      Tokens/         library  ranks       the registry of tokens in the base, invariant families
      Scoped/         library  common      the registry, the heap and the decoder over monotone
                                           predicates
      Combined/       library  combined    what is known is stored at its own rank; the
                                           interpretations of a block; descent in the tower
    ProgramLogic/                          Part II, the program logic (39 files)
      Coinduction/    core     common      coinduction up to a closure, simulation, the closing
                                           theorem; its form for a knowledge (knowledge)
      Judgment/       core     common      the judgment relative to assumptions, gwp/pwp, over any
                                           language, registry and decoder: interfaces,
                                           specifications of calls, linking, adequacy inside the
                                           logic, families over tokens and handles; twp (Total/)
      Level/          core     ranks       the judgment in the model: pwpAt, its floor, linking
                                           across levels, families at a rank, adequacy
      Stored/         library  knowledge   stored judgments as knowledge
      Knowledge/      library  knowledge   claims of a knowledge (also total); the rules of a
                                           claim by its position; replacement of the knowledge
                                           in a predicate, along a polarity
      Tokens/         library  ranks       a table of tokens implements its licence
      Scoped/         library  common      the judgment over monotone predicates
      Combined/       library  combined    claims and stored judgments in the tower
      Formula/        library  combined    one layer above the combination: an open language of
                                           fragments, levels and the local reduction law;
                                           codes; the connectives, binder codes and handles as
                                           libraries of fragments; the level above; replacement
                                           for codes
    HeapLang/         instance             HeapLang: laws, tactics, adequacy (10 files)
    Examples/Model/                        tests of the model with no program (23 files)
      Basics/                              no negative fixed point; checks of the proof mode
      Foundations/                         stratification alone, and knowledge alone
      Order/                               mixed fixed points on a lattice, and fitting
      Ghost/                               worlds of several components, names in the base,
                                           saved propositions (one about its own cell), mutable
                                           higher-order ghost state
      Labels/                              the calculations of note 2, the lookup block, sums of
                                           signatures of names, the world-relative update
      Contracts/                           relational tests, the positive cone, the continuation
                                           contract; Switch/, the xv6 switch
      Knowledge/                           a stored update, and a stored update with a measure
      Tokens/                              no table of propositions is universal
    Examples/ProgramLogic/                 tests of the program logic (94 files)
      Basics/                              HeapLang programs, nested invariants, ordinal ranks,
                                           invariants that are not covariant
      Foundations/                         one proof of a callback against an interface, closed
                                           with no rank and on the tower; the decoder with no floor
      Library/                             the lock and the task queue as libraries; the queue
                                           whose tasks are known claims
      Compose/                             a specification moved between worlds, two libraries in
                                           one program, a callback under a lock; a mixed fixed
                                           point of the step functional that fits
      Labels/                              recursive invariant-protected data; a weakest
                                           precondition in the invariant it opens
      Contracts/                           contracts in invariants, on HeapLang
      Stored/                              stored code as floors, and the queue of floors
      Knowledge/                           claims of a knowledge
      Formula/                             the formula language at one HeapLang world; a client
                                           at an abstract signature, linked at a second
                                           assembly; replacement; its limits; a library
                                           imported by the level above
      Modules/                             a task queue, its clients and the authors of its
                                           callbacks, verified apart; two backends
      Tokens/                              code tokens and tables of closures
      Static/                              the static libraries, which use tokens and the licence
      Scoped/                              locks known in a scope
      Kernel/                              a small machine and kernels on it

No example of the model imports another group. Among the examples of the program logic,
`Basics`, `Library`, `Knowledge`, `Kernel` and `Foundations` import no other group; `Labels`
imports `Examples/Model/Labels/` and `Contracts` imports `Examples/Model/Contracts/`; `Compose`
imports `Library`, `Examples/Model/Labels/` and `Examples/Model/Order/`; `Static` imports
`Compose` and `Library`; `Tokens`, `Stored` and `Scoped` import `Library`; `Formula` imports
`Foundations` and `Knowledge`; `Modules` imports `Library` and `Formula`. A module of
`Foundations` or of `Modules` uses exactly the foundation that `scripts/check-layers.py` lists
for it.

Checks, from the package directory (`scripts/check-all.sh` runs them all): `lake build` (no
warning, no `sorry`);
`python3 scripts/check-layers.py` (the rules R1 to R6, the table of the layers and the
foundations); `python3 scripts/check-citations.py` (the names cited in comments, against the
environment that `scripts/AllNames.lean` dumps; it prints the citations that match no Lean
declaration, which are 93 and all intended: names of the Rocq proof of concept in the
comparison tables of note 3's files, two names of Lantana, two labels of instruction variants,
one expression cited twice, and four names of CRIS in `ProgramLogic/Formula/Formula.lean`).
`lake env lean scripts/LintAll.lean` runs Batteries' linters (unused arguments, definitions
without a docstring, and five more); it reports the five definitions whose instance of
`HasRank` only fixes the rank (`invP`, `NodeInvariants.isNode`, and `SavedExamples.ExclPtr.mprop`,
`SavedExamples.AuthPtr.mpropAuth`, `SavedExamples.AuthPtr.mprop` in
`Examples/Model/Ghost/Saved.lean`).
`lake env lean scripts/Axioms.lean` prints the axioms: none is declared, and the 97 closed
theorems and the 54 main theorems depend on `propext`, `Classical.choice` and `Quot.sound` only.
The main theorems are those of the model (ghost state and what a rank stores, what is known and
its characterization by robust knowledge, saved propositions, invariants as an instance of ghost
state in the tower and on a flat world, where the two foundations meet, the heap and tokens as
components of the base), the rules of a claim by its position and the replacement of the
knowledge in a predicate, the formula language above the combination (with the local reduction
law, the handle and replacement for codes), and the refutations that bound it.
`python3 scripts/check-guide.py` checks that the review guide lists every file once, with its
number of lines. The repository's naming lint (`scripts/naming/lint.py`, over a dump of this
package's declarations) reports 83 names, each named by the conventions of "How to read this":
the lower-case sets, relations and tests of the lattice theory, the orders of claims, the set of
names `MeasuredUpdate.slotNames` and the predicate on values `PrivateReader.answer`; the pairs of
theorems that are two routes to one statement; the two statements that what is known is
generated (`Lattice.generated_known`, `Claims.global_known`, beside the lemmas
`Generated.known_le` and `Claims.Global.known_valid` about a generated knowledge);
`Claims.Consistent.impl`, whose last word is the definition `CallSpec.Impl`; and the type `Name`
and the sets `PositiveCone.Nonneg` and `PositiveCone.Nonpos`, in UpperCamelCase as definitions
into `Type` and `Prop` are (`docs/naming.md`), which the lint takes for namespace constants.

# Cleaning the prototype for review: the plan

This is the plan for cleaning `no-step-index/` and its documents before a review. Nothing in it
has been carried out. It rests on a read-only investigation of the tree at `8a4f3bca`
(`agent/no-step-index-theory`): an import graph, a survey of which declaration uses which, the
history of each file, and ten readings that covered every file of the package and every document.
The per-file verdicts and the lists of declarations are in
[`no-step-index-cleanup-inventory.md`](no-step-index-cleanup-inventory.md). The owner decided on
2026-12-14 (§9), and [`no-step-index-cleanup-handoff.md`](no-step-index-cleanup-handoff.md) is the
starting point for carrying the plan out.

Paths are relative to `no-step-index/NoStepIndex/` unless they start with `docs/`, `scripts/` or
`no-step-index/`. Line numbers are those of `8a4f3bca`. Sizes after the cleanup are estimates.

## 1. Summary

| | Now | After |
|---|---|---|
| Theory | 109 files, 25,582 lines | about 77 files, 16,300 lines |
| Examples | 117 files, 39,786 lines | about 49 files, 8,900 lines |
| Package | 226 files, 65,368 lines | about 126 files, 25,200 lines |
| `no-step-index/README.md` | 2,498 lines | about 200 lines |
| Documents of the prototype in `docs/` | 24 documents, `docs/ghost-state-check/` (34 files), 4 archives | 3 current documents, and the records you choose to keep |

What goes:

- **Legacy theory**, about 6,200 lines in 31 files: the linking layer of the judgment, the old
  level layer (`pwpAt`), the stored judgment, tokens and tables, scopes, anchored contracts with
  descent and reflection, blocks and label signatures, and the regimes built on the robust
  definition.
- **Legacy and unused declarations inside the files that stay**, about 3,000 lines: about 300
  declarations that nothing uses, the leftovers of superseded routes, and tests that sit in
  theory files (these move to examples).
- **Examples**, 67 files with 29,900 lines: every example that tests only a dropped library or
  the first prototype's designs, and the variants of a kept example.
- **Text**: the README's test reports and design history, the notes' vocabulary in comments, the
  "What was awkward" sections, and 14 record documents.

What stays is the theory as `docs/two-foundations.md` tells it (the shared base, the two
foundations, their combination, the formula language, the HeapLang instance), the usability
developments of §5 below, and one small example for each statement and each stated limit.

Of the gate's 54 main theorems, 53 stay (`instTokenG` goes with the tokens). No main theorem and
no stated limit loses its only test.

## 2. The criterion

Each file and each declaration has one of three classes.

- **Current.** The design of `docs/two-foundations.md` uses it: the theory, an interface a user
  meets, or the shortest test of a statement.
- **Legacy.** It exists because of an earlier design, and the current design does the same job
  another way or has no such job. Legacy code goes.
- **Current but peripheral.** It is consistent with the current design but no statement of the
  theory needs it: a library beside the theory, a second variant, a generality nothing
  instantiates. Each such item has a recommendation in §9, and the decision is yours.

The earlier designs, for dating:

| Round | Design | Entered |
|---|---|---|
| R0 | the first prototype: tests of notes 1 to 3, interfaces and linking, tokens, scopes | 2026-12-08 to 12-11 |
| R1 | the model and the program logic; knowledge at a cut; the robust definition | 2026-12-11 to 12-12 |
| R2 | ghost state over any `GF` | 2026-12-12 |
| R3 | two separate foundations, `Combined/` | 2026-12-12 |
| R4 | the closed formula language | 2026-12-14 |
| R5 | the open formula language (current) | 2026-12-14 |

150 of the 226 files entered in R0. 85 files were last changed by the mechanical port of R2, so a
late date does not make a file current.

Two rules settle most single declarations.

- **A family is judged as a whole.** One lemma or instance per connective, constructor or heap
  operation is an interface: the `HasRank` instances, the `_pred` and `moves_` lemmas of the
  codes, the `Reshape` instances, the heap laws, the proof-mode instances. A family stays whole
  even where one member has no user.
- **A lone lemma that nothing uses goes**, unless a document states it as a result.

An example stays if it is the shortest test of a statement of the theory or of a stated limit, or
the demonstration of a usability development. One example per statement.

## 3. The layout as it is

### 3.1 Theory

| Directory | Files | Lines | What it holds | Class |
|---|---|---|---|---|
| `Model/Order` | 2 | 904 | lattices, fixed points, paco | current; about 230 lines serve only dropped libraries and examples |
| `Model/Logic` | 3 | 539 | the logic of predicates over a resource algebra | current |
| `Model/Tower` | 8 | 2,403 | ranks, the world, `Fits`, rank inference, the floor | current; about 375 lines are tests |
| `Model/Ghost` | 6 | 1,057 | ownership, components, names, labels and decoders | current |
| `Model/Inv` | 9 | 1,997 | the abstract registry of invariants, updates, the flat world | current |
| `Model/InvTower` | 4 | 1,225 | invariants in the tower | current |
| `Model/Heap` | 3 | 842 | the heap algebra, its interface, its place in the tower | current |
| `Model/Saved` | 1 | 230 | saved propositions | current |
| `Model/Knowledge` | 4 | 646 | consistency, what is known, the cut, the robust characterization | current; most of `Robust.lean` is legacy (R1) |
| `Model/Regimes` | 6 | 604 | what knowledge is for a monotone, antitone, measured or stratified validity | two small parts current, the rest legacy or peripheral |
| `Model/Combined` | 3 | 662 | `Support.lean`: the combination. `Block.lean`, `Descent.lean`: libraries | `Support` current; `Block` peripheral; `Descent` legacy |
| `Model/Contracts` | 3 | 995 | anchored fixed points, descent, reflection (note 3) | legacy (R0) |
| `Model/Labels` | 3 | 395 | label signatures and recursive blocks (note 2) | peripheral |
| `Model/Tokens` | 4 | 1,007 | tokens and tables for instances made at run time | legacy (R0) |
| `Model/Scoped` | 1 | 178 | names known in a scope | legacy (R0) |
| `ProgramLogic/Coinduction` | 3 | 460 | generalized paco, simulation, the closing argument | current; 12 declarations legacy |
| `ProgramLogic/Judgment` | 15 | 5,296 | the judgment; interfaces; call specifications; linking | the judgment current; linking (about 2,000 lines) legacy (R0) |
| `ProgramLogic/Level` | 5 | 983 | fitting at a rank and adequacy; `pwpAt`; linking at a level | two files current, three legacy (R0) |
| `ProgramLogic/Knowledge` | 4 | 1,222 | claims, positions, replacement, total claims | current |
| `ProgramLogic/Combined` | 2 | 231 | `Claims.lean`: claims at a level. `Stored.lean` | `Claims` current; `Stored` legacy |
| `ProgramLogic/Stored` | 1 | 108 | the stored judgment | legacy (R0/R1) |
| `ProgramLogic/Tokens` | 1 | 63 | a table of tokens implements its licence | legacy (R0) |
| `ProgramLogic/Scoped` | 1 | 249 | the judgment over scopes | legacy (R0) |
| `ProgramLogic/Formula` | 7 | 1,694 | the open formula language | current |
| `HeapLang` | 10 | 1,592 | the instance: laws, contexts, tactics, adequacy | current; two files legacy |

By imports, the formula language needs 62 of the 109 theory modules (16,755 lines), and the
formula language together with HeapLang need 88 (21,828 lines). Nine modules are needed by none of
the formula language, HeapLang and `Combined/`.

### 3.2 Examples

| Directory | Files | Lines | What it tests | Class |
|---|---|---|---|---|
| `Examples/Model/Foundations` | 2 | 103 | each foundation alone, in the model | current |
| `Examples/Model/Basics`, `Ghost`, `Knowledge` | 8 | 1,966 | limits, ghost state, the combination in the model | mostly current |
| `Examples/Model/Labels`, `Order`, `Tokens` | 6 | 2,054 | blocks, note-2 calculations, a limit of tables | one file current, the rest legacy or peripheral |
| `Examples/Model/Contracts` | 7 | 3,435 | anchored fixed points; the Rocq switch proof of concept | legacy |
| `Examples/ProgramLogic/Foundations` | 4 | 630 | one callback proof on each foundation and on both | current |
| `Examples/ProgramLogic/Basics`, `Knowledge` | 8 | 2,965 | the instance, ranks on programs, claims | mostly current |
| `Examples/ProgramLogic/Formula` | 15 | 2,816 | the formula language and its limits | current |
| `Examples/ProgramLogic/Modules` | 19 | 1,910 | modules verified separately, two backends | current |
| `Examples/ProgramLogic/Library` | 8 | 4,005 | a lock and task queues | about 1,100 lines current (the queue backend), the rest legacy |
| `Examples/ProgramLogic/Compose`, `Static`, `Tokens`, `Scoped`, `Stored`, `Labels`, `Contracts` | 27 | 13,517 | linking, tokens, scopes, the floor, notes 2 and 3 on programs | legacy; five files peripheral |
| `Examples/ProgramLogic/Kernel` | 13 | 6,385 | a toy machine and four kernels | peripheral; it rests on the legacy linking |

70 of the 117 examples (32,000 lines) entered in R0, and 35 (5,200 lines) with the two formula
rounds.

### 3.3 Around the code

- `no-step-index/README.md` is three documents in one: a report on the first prototype's tests,
  a design document of R1, and a restatement of `docs/two-foundations.md`. About a third of its
  words are legacy.
- `NoStepIndex.lean` imports theory and examples together and groups them by R1's "core" and
  "libraries". It puts claims and replacement beside tokens and scopes as libraries.
- `scripts/check-layers.py` still checks R1's core and library tiers. Two of the gate's six steps
  cannot fail (lint and axioms only print).
- `docs/` holds three current documents of the prototype, 21 records of the earlier rounds, an
  overlay that nothing builds (`docs/ghost-state-check/`) and four archives.

## 4. What is legacy

Each block names what supersedes it and what has to be cut before it can go.

**A. The linking layer** (R0; about 2,000 lines).
`Judgment/Link.lean`, `Implements.lean`, `Compose.lean`, `Licence.lean` except
`CallSpec.family`, the hub `Judgment/WeakestPre.lean`, `CallSpec.Callable` in `Call.lean`,
containment of interfaces by instance search (`Iface.Sub`), the algebra of call specifications
(`∅`, `∪`, `FirstOrder`, `PersFrame`), `Level/Compose.lean` except `pwp_weaken_cut`.
A client was linked with an implementation into a judgment against the residual interface.
The current design links by applying a theorem to the proofs an implementation gives
(`Examples/ProgramLogic/Modules/Contracts.lean`, `Formula/Client.lean` with `Formula/Link.lean`)
and closes self-reference by knowledge (`Claims.Consistent.pwp_close`). No file of
`Knowledge/`, `Combined/` or `Formula/` uses linking, except the theorem
`Claims.Consistent.impl`, which nothing uses.
Interfaces themselves stay: the judgment is against an interface, and the licence of a knowledge
is one.

**B. The old level layer** (R0). `Level/Level.lean` (`pwpAt`, a judgment at "the decoder of the
development", the class `LabelGS`), `Level/Licence.lean`, the wrappers `pwpAt_adequacy_heap` and
`pwpAt_adequacy_noLabels`, the two `_level` invariant rules. The formula language's `Level` and
`Claims.AtLevel` fix the decoder in the current design, and every current closed theorem uses
`pwp_adequacy_heap`. `docs/two-foundations.md:550` and the review guide name `pwpAt_adequacy`,
which nothing uses, as what a closed theorem says.

**C. The stored judgment** (R0/R1). `ProgramLogic/Stored/Judgment.lean` and
`ProgramLogic/Combined/Stored.lean`. Nothing uses them, and their own docstring says the stored
judgment is `pwp ⊥`. The claims supersede them.

**D. Tokens, tables and handles** (R0). `Model/Tokens/`, `ProgramLogic/Tokens/Table.lean`,
`HeapLang/TokensAdequacy.lean`, the handle part of `Licence.lean`, with the examples in
`Static/` and `Tokens/`. They answer how an instance made at run time gets a stored
specification when what is stored is fixed before the program runs. In the current design the
handle of such an instance is the invariant of a name whose body is a code
(`Examples/ProgramLogic/Modules/Queue.lean`).

**E. Scopes** (R0). `Model/Scoped/`, `ProgramLogic/Scoped/`, `HeapLang/Scoped.lean`: a second
model of the judgment, 455 lines, for one example (`Scoped/LockScoped.lean`, 1,060 lines).

**F. Anchored contracts, descent and reflection** (R0, note 3). `Model/Contracts/`,
`Model/Combined/Descent.lean`, with `Examples/Model/Contracts/` and
`Examples/ProgramLogic/Contracts/`. They give exact solutions, which the current design does not
seek (`docs/two-foundations.md:591`); `anchored_iff_knownAt` shows an anchored fixed point is a
case of knowledge at a cut. `Combined/Descent.lean` has no importer.

**G. The robust definition and the regimes on it** (R1). Most of `Model/Knowledge/Robust.lean`
(the `knownAmong` interface), `Regimes/Strata.lean`, `Regimes/Antitone.lean`, and five
declarations of `Regimes/Monotone.lean`. What is known is defined as the meet of the generated
class since R3; levels are ranks (`Claims.AtLevel`, `Formula.Level`, `Level.above`).

**H. Blocks and label signatures** (R0, note 2; restated at a cut in R1). `Model/Labels/`,
`Model/Combined/Block.lean`, `Regimes/BIMonotone.lean`. Peripheral rather than legacy: sums of
signatures are superseded by fragments and algebras, and recursive data protected by an invariant
is written with `Encoded.inv_alloc_self`; the exact least and greatest solutions of a block have
no counterpart, and the current design does not seek them.

**I. Smaller leftovers inside files that stay.**

- The discreteness route for updates, superseded by `UpdV` (R0 to R2): in `Tower/World.lean`,
  `Logic/Own.lean`, `Ghost/Own.lean`, `Ghost/Base.lean`.
- 13 step-indexed variants (`validN`, `ordN`) in `Tower/World.lean`.
- Note-2 calculations in `Order/Lattice.lean` and `Tower/Fits.lean`; `instBILoeb`; `ownGhost`;
  `IsInteriorOperator`.
- The "allocate open" rules of invariants (four declarations, about 110 lines), superseded by
  `invU_alloc_self`; the join of worlds (`Inv/WorldOrder.lean:98-157`).
- Generality ported from paco that the judgment does not use: nine declarations of
  `Coinduction/GPaco.lean`, `gfp_sim` and `gfp_sim_param`.
- Leftovers of the closed formula language: `Encoded.nested`, `Encoded.lateChoice`,
  `Encoded.cell` with their `_pred` and `moves_` lemmas.
- Coinduction entry points with no current user: `gwp_coind`, `pwp_coind_bot_strong`, `pwp_idem`.
- The tactic `hl_pures_to_closure`, used only by the token examples.

**J. Examples of the earlier designs.** The interface queue (`Library/TaskQueue.lean`,
`TaskQueueClient.lean`), `Compose/`, `Static/`, `Tokens/`, `Scoped/`, `Stored/TaskQueueFloor.lean`,
`Labels/SameInvariantWP.lean`, `Contracts/`, `Examples/Model/Contracts/`,
`Examples/Model/Labels/Calculations.lean`, `Order/MixedFixpoint.lean` with
`Compose/MixedFixpoint.lean`, `Basics/ProofMode.lean`.

## 5. What is worth keeping beyond the bare theory

These developments are not needed to state the theory. They are what a user of it meets, and they
stay. "Tidy" names the work §6 and the inventory list for it.

| # | Development | Where | What a user gains | Shortest demonstration | Action |
|---|---|---|---|---|---|
| 1 | Proof-carrying codes: `Formula.Encoded` holds a formula, its meaning and the proof that the formula reads as the meaning. Constructors `native`, `call`, `node`, `stated`, `fact`, `sep`, `wand`, `disj`, `box`, `forall`, `exists`, `bigSep`, `existsData`, `forallData`, `inv`; one `_pred` and one `moves_` lemma each | `Formula/Code.lean`, `Logic.lean`, `Binders.lean`, `Invariants.lean`, `Replacement.lean` (about 970 lines) | Without codes, a contract is a formula and a proposition defined apart, and the reading is proved at every node. With codes, `(Encoded.native R hR).sep (Encoded.call c)` has the meaning `R ∗ G c` by `rfl`, and `p.inv_acc` gives `p.pred G` directly | `Examples/…/Formula/CellList.lean` (102 lines); `Modules/Queue.lean:110-114`; `Formula/Client.lean` | keep and tidy |
| 2 | Fragments and algebras found by instance search: `FragmentIn`, `AlgebraIn`, `Connectives`, `Handles` | `Formula/Formula.lean:147,241`, `Logic.lean:120`, `Invariants.lean:154` | `p.sep q` finds its slot and algebra. A third party adds a fragment in about 25 lines | `Formula/World.lean`; `Formula/Link.lean:82-135` | keep as it is |
| 3 | A level in one line: `Level.ground`, `MaskAt`, `Level.above`; `Level.atLevel` discharges the fit obligations of `Claims.AtLevel` once for all formula levels | `Formula/Invariants.lean:191-202`, `Import.lean:169`, `Formula.lean:335` | The user never names a generated class, a cut or a floor, and proves no fit | `Formula/World.lean:116`; `Formula/ImportReader.lean:92` | keep as it is |
| 4 | Replacement by composition: `Moves` with one rule per connective, `withdraw`, `deposit` | `Knowledge/Replacement.lean:124-242`, `Formula/Replacement.lean` | The variance of a contract is one line of constructor lemmas instead of a proof by hand for each predicate | `Formula/Decorator.lean:109` | keep; move three in-file tests out |
| 5 | Rank inference: `HasRank` with an instance for every connective and every atom, `RankEq`, `RankLe`, `MaskBelow`, `ProgramRank` | `Tower/HasRank.lean`, `RankLe.lean`, `InvTower/Cut.lean:184-222`, `Level/WeakestPre.lean:242-299` | `invP N P` and `savedProp_alloc_native` find the rank; the formula language's side condition `RankLe s (succ r)` is found; HeapLang users never prove that the heap fits | `Examples/…/Basics/Nested.lean`; the tests inside `HasRank.lean` | keep every instance; the tests move to an example |
| 6 | The floor as a modality of the proof mode | `Tower/Floor.lean:278-374` | `imodintro`, `icases`, `iexists` under a floor, with the ranks of the hypotheses checked by instance search, instead of `floor_intro` with a `Fits` proof of the context | `FloorTest` (`Floor.lean:376-487`) | keep; the test moves to an example |
| 7 | Components by instance search: `GhostIn`, `BaseIn`, `InvIn`, `HeapIn`; named ownership `own`, `ownBaseNamed` | `Ghost/In.lean`, `Base.lean`, `Names.lean`, `Named.lean` | A library is stated once for any world that contains its component | `Examples/Model/Ghost/Worlds.lean`, `BaseNames.lean` | keep and tidy |
| 8 | The invariant rules in the user's form and the proof-mode instances for `fupd` | `Inv/Invariants.lean`, `InvTower/Invariants.lean`, `Inv/FUpd.lean:266-312` | `imod invP_acc … with ⟨HP, Hclose⟩` as in Iris; `imod`, `isplit`, `iexists` on update goals | `Basics/Nested.lean:330` | keep; drop the "allocate open" forms |
| 9 | Proof-carrying call specifications: `CallSpec` with four `Prop` fields, `CallSpec.iface`, `CallSpec.family`; the classes `Composable`, `MaskMono`, `NotValue` found by instance search | `Judgment/CallSpec.lean`, `Iface.lean`, `Licence.lean:152-173` | The precondition of a call is written once (`Claims.runOne`, four one-line obligations); the side conditions of `pwp_unfold` and `pwp_value_inv` are found | `Knowledge/Claims.lean:100-124` | keep and tidy |
| 10 | The rules of the judgment in the user's form: the `pwp` rules, `elimModal_fupd_gwp`, coinduction (`gwp_cofix`, `gwp_cofix_indexed`, `pwp_pcoind`) | `Judgment/Judgment.lean:379-680,801` | `imod` opens an invariant around an atomic step on a `gwp` goal; a loop or a server is proved in one step | `Modules/MailboxRun.lean` | keep; three unused entry points go |
| 11 | Evaluation contexts by instance search (`Reshape`), the `hl_*` tactics, the notation `↦` | `HeapLang/Reshape.lean`, `Tactics.lean`, `Basic.lean:62-67` | A proof of a program reads as a sequence of steps; no context or `PureExec` is written by hand | any `Formula/` or `Modules/` example | keep; `hl_pures_to_closure` goes |
| 12 | Heap laws proved once for any pre-fixed point, instantiated for `gwp` and `twp` | `HeapLang/Laws.lean`, `Total.lean` | One proof per heap operation serves both judgments | — | keep as it is |
| 13 | Adequacy closed at the instance: `pwp_adequacy_heap`, `twp_total_heap`, `fupd_soundness`, `exists_heap_init` | `HeapLang/Adequacy.lean`, `InvTower/Registry.lean`, `Inv/Flat.lean` | A closed theorem is one line and mentions no model | `Formula/Cells.lean:207` | keep; the `pwpAt` wrappers go |
| 14 | The rules of knowledge and of claims as proof-mode rules; the import rules of the level above | `Knowledge/BIKnowledge.lean:81-125`, `ProgramLogic/Knowledge/Claims.lean:387-425`, `Formula/Import.lean:119-149` | Rules stated as entailments, not as lattice inequalities; a closed result of a lower level becomes a known claim above in one step | `Formula/ImportReader.lean` | keep and tidy |
| 15 | Patterns in the examples that are the model of use: `Callback.Layout` and `Realizes` (one proof realized on both foundations), the assembly of a world (`Formula/World.lean:63-142`), contracts as structures of `Prop` with `Registration` (`Modules/`), `TaskQueueKnown.Layout`, `Lock.Access` | examples | A client and a callback author see no knowledge and no rank; a link is the application of a theorem | `Modules/QueueLink.lean:65-76`; `Foundations/CallbackFlat.lean:83` | keep |

Not worth keeping, because a development above does the same job: containment of interfaces by
instance search (`Iface.Sub`), `Callable`, the algebra of implementations and handles, handles
indexed by propositions with `InTable`, `TableFits`, the logic of scopes, the three copies of a
one-shot algebra in the examples.

The reasons for developments 1 and 2 are written down only in records that this plan drops or
moves (§7): why the meaning of a code is a field and not an index, why a code is built together
with its reading proof, what a library owes for each kind of extension, and the four roles of
users. They move into `docs/two-foundations.md` §5 before the records go. `HasRank` and `RankLe`
are in neither theory document today; §2 of that document gains a paragraph on them.

Four gaps showed up and are not part of a cleanup. They are listed so that you can decide:
no example uses `Encoded.moves_inv`, `Level.negative` or `Claims.Global.negative`; the
postcondition of a claim of codes is read at a global knowledge by hand in four examples;
`existsData` and `forallData` exist in one universe arrangement only; nothing finds `Moves` by
instance search.

## 6. What is reorganized

### 6.1 The target layout

```
NoStepIndex/
  Model/
    Order/        Lattice  BIFix                                             base
    Logic/        Pred  BI  Own                                              base
    Inv/          NSet  Registry  Cell  Slots  WSat  FUpd  Invariants
                  Soundness  WorldOrder  Flat                                base
    Heap/         HeapCam  Heap  HeapTower                                   base, ranks
    Tower/        Rank  World  IProp  Fits  HasRank  Floor  FitsFix          ranks
    Ghost/        Own  In  Base  Named  Labels  Saved                        ranks
    InvTower/     Registry  Below  WorldOrder  Invariants                    ranks
    Knowledge/    Knowledge  Cut  Robust  BIKnowledge  Monotone  Measure     knowledge
    Combined/     Support                                                    both
  ProgramLogic/
    Coinduction/  GPaco  Simulation  Closing                                 base, knowledge
    Judgment/     Core  Iface  CallSpec  Call  Closure  Judgment  World
                  Adequacy  Total/Judgment  Total/Adequacy                   base
    Ranks/        WeakestPre  Adequacy                                       ranks
    Knowledge/    Claims  ClaimsTotal  Positions  Replacement                knowledge
    Combined/     Claims                                                     both
    Formula/      Formula  Code  Logic  Binders  Invariants  Import
                  Replacement                                                the formula language
  HeapLang/       Basic  Laws  Reshape  Total  Tactics  Exec  Adequacy
                  HeapLang
  Examples/
    Model/
      Limits/       NegativeFixpoint  WorldUpdate
      Foundations/  Storage  TwoClaims  StoredUpdate
      Ghost/        BaseNames  Saved  Worlds  OneShot
      Ranks/        RankInference  FloorProofMode
    ProgramLogic/
      Basics/       HeapLangBasic  Nested  OrdinalHeap
      Foundations/  Callback  CallbackFlat  CallbackTower  CallbackDecoder
      Knowledge/    StoredTask  KnotFactorial
      Formula/      World  Client  Link  Factorial  Positions  Decorator
                    CellList  PrivateReader  ImportReader  PlainNotKnown
                    PlainNotKnownCall  NoSameRankImport  NoRewriteUnderHandle
      Modules/      Contracts  Registration  Application  Facade  Providers
                    Mailbox  MailboxRun  MailboxLink  MailboxLimit
                    Queue  QueueRegistration  QueueLink
                    QueueLibrary/  Code  Lock  LockedQueue  TaskQueue
```

The top level stays the model and the program logic, as the documents tell the theory in two
parts. Inside each part the directories come in the same order: base, ranks, knowledge, combined.

### 6.2 Files and directories

| Change | Reason |
|---|---|
| `Model/Regimes/` goes. `Monotone.lean` (five theorems, about 45 lines) and `Measure.lean` move into `Model/Knowledge/` | The monotone case says what consistent knowledge is for an ordinary coinductive definition; the measure is the base of the total claims. The other regimes are dropped |
| `ProgramLogic/Level/` becomes `ProgramLogic/Ranks/` | After `Level/Level.lean` goes it holds fitting at a rank and adequacy in the tower. "Level" then means only a level of formulas and `Claims.AtLevel` |
| `Model/Tower/RankLe.lean` merges into `HasRank.lean` (the class, the generic instances) and `Floor.lean` (`FitsBelow`) | One file for rank inference |
| `Model/Ghost/Names.lean`, `Named.lean` and the `BNamed` section of `Base.lean` merge into `Ghost/Named.lean` | Three files for one notion |
| `Model/Saved/Saved.lean` becomes `Model/Ghost/Saved.lean` | A directory for one file; saved propositions are ghost state |
| `Model/Inv/Slots.lean` is split off: the slot algebra that `Inv/Flat.lean` and `InvTower/Registry.lean` each define | About 120 lines are written twice |
| `Model/Inv/Plain.lean` becomes `Soundness.lean` | It holds the model half of adequacy; "Plain" suggests Iris's unrelated `Plain` |
| `Model/Logic/Instance.lean` becomes `BI.lean` | The name says nothing |
| `Model/InvTower/Cut.lean` becomes `Below.lean`, and the mask `cut b` becomes `below b` (decision 14) | "Cut" is the central notion of the knowledge foundation in §3 and the glossary; the mask of names below a rank is a different thing |
| `Judgment/WeakestPre.lean` and `Judgment/Compose.lean` go; the overview text of the first moves into the module docstring of `Judgment.lean` | Two files that declare nothing; the first makes every importer depend on linking |
| `CallSpec.family` moves from `Licence.lean` to `CallSpec.lean`; `pwp_weaken_cut` from `Level/Compose.lean` to `Ranks/WeakestPre.lean`; `twp_gwp` to the total side | The parts of dropped files that the theory uses |
| `UpdV` moves from `Ghost/Own.lean` to `Logic/Own.lean` | It is a notion of the logic, and it restates a lemma there |
| `Level.plainWp` moves from `Formula/Replacement.lean` to `Formula/Formula.lean`; `Level.run` and the import rules are stated with it | One concept has three spellings today |
| Tests leave theory files: `HasRankTest`, the tests of `RankLe.lean` and `Floor.lean`, three `example`s of `Knowledge/Replacement.lean` | About 400 lines; they become `Examples/Model/Ranks/RankInference.lean` and `FloorProofMode.lean` |
| `Examples/ProgramLogic/Library/` becomes `Modules/QueueLibrary/`, with the four trimmed files the queue backend needs | The other four files are legacy |
| `Examples/Model/Basics`, `Labels`, `Order`, `Tokens`, `Knowledge` go as directories; what stays is in `Limits/`, `Foundations/`, `Ghost/`, `Ranks/` | Three of the names collide with theory directories that the examples do not test |
| `NoStepIndex/Theory.lean` imports the theory in the order of the review guide; `NoStepIndex.lean` imports it and the examples | The theory builds alone with `lake build NoStepIndex.Theory`; `lakefile.toml` does not change |

### 6.3 Names

- `NoLabels` and `noLabelDec` become `NoNames` and `noNamesDec`: by the glossary a label is a
  native proposition or a name, and this is the world with no names (110 occurrences in the
  kept files).
- `cut b` becomes `below b` (431 occurrences in 28 kept files), see decision 14.
- `LabelGS` goes with the old level layer; its three users in kept code take an explicit
  stratified decoder.
- `Lattice.Generated.le` and `Lattice.Generated.known_elim` in `BIKnowledge.lean` are statements
  of the logic and leave the `Lattice` namespace. BI `le_known` (the bridge to the robust
  definition) goes, which ends its clash with `Lattice.le_known`.
- `move_read` becomes `moves_read`, beside the `moves_` family.
- Example namespaces follow one scheme, `<Directory>.<File>`. No example declares into a theory
  namespace, with one exception that is the pattern for a third party's fragment
  (`Formula/Link.lean` declares `Formula.Encoded.and`), which its docstring states.
- Comments cite paths in one form, relative to `NoStepIndex/`.
- About 12 findings of the naming lint remain in the theory; they go into an allow-list with a
  reason each, and the lint becomes a step of the gate.

### 6.4 Inside the files

- One namespace per file, with sections, where a file reopens its namespace and repeats its
  variables: `BIKnowledge.lean` (2 blocks), `Combined/Support.lean` (4), `Monotone.lean` (3),
  `Measure.lean` (2).
- One set of notations for the formula language, defined once in `Formula/Formula.lean`, in place
  of the 13 blocks under `set_option hygiene false` in six files and the five in three examples.
- `GhostIn` and `BaseIn` share their instances (about 35 lines are copies); the four-line update
  proof that appears four times in `Model/Ghost` is stated once.
- Generic lemmas go to the base: `inf_eq_left'` and `inf_eq_right'` from `Knowledge/Cut.lean` to
  `Order/Lattice.lean`; three `bigSepL` lemmas from `Inv/WSat.lean` to `Model/Logic/`.
- Module docstrings are brought in line with their files: each lists declarations that go, and a
  few are long (`Floor.lean:5-44`).
- Comments cite `docs/two-foundations.md` or `docs/consistent-knowledge.md` in place of
  "note 1", "note 2 §n", the Rocq proof of concept and the comparison tables. 13 such citations
  are in files that stay.
- The five "What was awkward" sections in kept examples go, and with them the remarks that tell
  history (`Formula/Client.lean:28-33`, `NoRewriteUnderHandle.lean:9-10`,
  `Library/TaskQueueKnown.lean:11`, `Basics/NegativeFixpoint.lean:23-34`).

### 6.5 Duplicates in the examples

| What | Copies now | After |
|---|---|---|
| the one-shot algebra | `WorldUpdate.Token`, `MeasuredUpdate.Token`, `RCell` in `Model/Tokens/RegCam.lean` | `Examples/Model/Ghost/OneShot.lean` |
| a cell of claims | `World.makeCell`, `FormulaClient.taskCell`, `CellList.cell`, the theory's unused `Encoded.cell` | one generic cell in `Formula/World.lean`, one at the abstract signature in `Client.lean` |
| the claim "call `f a` at the full mask, postcondition `True`" | six definitions | one in `World.lean`, one in `Client.lean` |
| the callback proved at the world | `Cells.lean` repeats `Client.lean` theorem by theorem | `Cells.lean` keeps `exchange_known`, `exchange_safe` and the factorial, and is named `Factorial.lean` |
| the three callback bodies | `PumpBody`, `CounterBody`, `AdapterBody`, `Providers` | `Providers.lean` |
| the same statement proved by two routes | 8 groups | 3 groups, each with a sentence that says why: `Positions.wrapper_run_plain` and `wrapper_run_known`; the callback and the factorial on claims and on codes |

### 6.6 The gate and the scripts

- `check-layers.py`: the core and library tiers (rule R5) go; the foundation of each directory
  (R6), the rule on variance and R1 to R4 stay. The table is printed by the script and no longer
  copied into the README and the script's header.
- `check-citations.py`: the tagging of Lantana names and the Rocq aliases go with the comparison
  tables. The step for comments becomes gating, with no finding expected.
- `LintAll.lean` and `Axioms.lean` fail the gate: the first on any finding outside an exact list,
  the second on a declared axiom or a theorem with an axiom outside the three standard ones.
- `Axioms.lean`: `mainTheorems` loses `instTokenG` and is the README's list of main theorems.
- `check-guide.py` and the review guide are regenerated last.

## 7. Documents

| Document | Now | After |
|---|---|---|
| `no-step-index/README.md` | 2,498 lines | about 200: what the package is; where to read; the layout (printed by the script); the main theorems; a section "Using the logic" made of §5 above, each point with its shortest example; the limits; how to check; conventions |
| `docs/two-foundations.md` | 643 lines | about 600. The pointer at `:22` to the R2 design goes. §2 gains the statements of ghost state (about 40 lines, from `docs/stratified-higher-order-ghost-state.md` §4 to §8) and a paragraph on rank inference. §5 gains "Writing a contract" (about 30 lines: codes carry their reading, membership by instance search, the extension table, what is not automated). §6 is recomputed; it names `pwp_adequacy_heap`; its lists of derived libraries shrink to what stays. The glossary loses "level (of a judgment)" and gains "interface", "call specification", "licence" |
| `docs/consistent-knowledge.md` | 464 lines, 15,000 words | about 350 lines, 10,000 words. §1.4 keeps the characterization; §1.6 (strata), §1.8 and the rows on tokens, blocks and anchored contracts go; "What it costs" and "The layout" in §2.6 go; "§3" for the formula language becomes `two-foundations.md` §5; the table of §4 is regenerated |
| `docs/no-step-index-review-guide.md` | 666 lines | about 350, regenerated; its pointers go only to the two documents above; "What is not here" is kept in one place |
| `docs/ghost-state-check/` | 34 files that nothing builds: 9 copies of package files, 15 older versions, 2 orphans | dropped |
| 11 agent-written plans, handoffs, digests and reports of R0 to R5; 3 port-lane documents | about 7,300 lines; 10 are byte-identical on `agent/no-step-index-port` | dropped here (decision 16); the content the current documents need is merged first from `stratified-higher-order-ghost-state.md` and `syntax/cris-syntax-plan.md` |
| Your notes 1 to 3, the xv6 proof of concept, your proposals for R3, R4 and R5 | 7 documents, 4 archives | records in `docs/history/no-step-index/` with a short index; the archives are dropped (decision 16) |
| This plan and its inventory | `docs/cleanup/` | dropped when the cleanup is done |

## 8. The order of work

Every step ends with a build, and every phase with the full gate
(`no-step-index/scripts/check-all.sh`). All of it is on `agent/no-step-index-theory`; `8a4f3bca`
is the state before the cleanup. Proof edits in parallel use the three prover lanes, a different
one per task, merged one at a time.

| Phase | What | Changes proofs? | Parallel |
|---|---|---|---|
| 0 | Record the baseline: the gate's output, the survey of uses, a name for `8a4f3bca` | no | — |
| 1 | Drop the examples that go. First cut two imports: `Library/TaskQueueKnown` → `TaskQueueClient` (three one-line programs, or drop its example tasks) and `Modules/QueueLink` → `BatchProvider`, `RelayPair`. Then delete 67 files, update the root file, the table of `check-layers.py` and the documents that cite them | almost none | one lane |
| 2 | Drop the legacy theory. Nine kept modules import a module that goes (the inventory's §6); cut these imports in this order: (a) dissolve the hub `Judgment/WeakestPre.lean` (four importers); (b) `Knowledge/Claims.lean`: drop `Consistent.impl`, move `CallSpec.family`; (c) `HeapLang/Adequacy.lean`: drop the `pwpAt` wrappers; port `OrdinalHeap` and `StoredUpdate` to an explicit decoder and `pwp_adequacy_heap`; (d) the lock: state `gwp_acquire` and `gwp_release` on the accessor, so that `Callable` goes (if that is not short, `Callable` and `Callable.of_closed`, about 20 lines, stay); (e) `RCell` to the examples; `QBase` loses its registry component; (f) `pwp_weaken_cut` and `twp_gwp` move. Then delete 31 files and trim `Regimes/Monotone.lean` into `Model/Knowledge/` | some, small | up to three lanes after (a) |
| 3 | Trim the files that stay, by the lists of the inventory. After each directory, rerun the survey: a declaration whose last user went is dropped in the same pass | deletions; a few restatements | three lanes: `Model/` base and ranks; `Model/` invariants, heap, knowledge; `ProgramLogic/` and `HeapLang/` |
| 4 | Reorganize: merges, moves, the shared slot algebra, one `plainWp`, one set of notations, one namespace per file, tests out of theory files; then the renames, by script | restatements, no new mathematics | merges in three lanes; renames alone, last |
| 5 | Tidy the examples that stay: trims, merges, one cell and one task claim, namespaces, docstrings | small | two lanes: `Formula/`; `Modules/` and the rest |
| 6 | Documents, README, root files, the scripts of the gate, the review guide | no | two lanes: the README and the gate; the two theory documents |
| 7 | Final check and report (§10) | no | — |

Phases 1 and 2 remove 98 files and about 36,000 lines and need few proof changes. Phases 3 and 4
are where care is needed.

## 9. Decisions that are yours

**Decided by the owner on 2026-12-14: all seventeen as recommended.** The column "If you decide
otherwise" records the alternatives and is not to be done.

Decisions 1 to 7 fix what the package contains; 8 to 17 are smaller.

| # | Question | Recommendation | If you decide otherwise |
|---|---|---|---|
| 1 | Is the linking layer (`pwp_link`, `Implements`, `Callable`, the algebra of call specifications, `Iface.Sub`) part of the theory? | No. Drop it; interfaces, `CallSpec`, `CallSpec.family` and the rule of a call stay. `Claims.Consistent.impl` goes with it | Keep `Link.lean` and `Implements.lean` trimmed (about 600 lines) and `Library/WithLock.lean` as its one test |
| 2 | Keep `pwpAt` and `LabelGS`? | No. The documents name `pwp_adequacy_heap`; the two `_level` invariant rules take an explicit decoder | Keep `Level/Level.lean` without its linking part (about 120 lines) |
| 3 | Tokens and scopes, the two libraries for instances made at run time | Drop both, with `Static/`, `Tokens/` and `Scoped/` (17 files of examples, 8,100 lines; about 1,700 lines of theory). `Modules/Queue.lean` creates its queue at run time in the current design | Keep tokens trimmed (about 900 lines of theory) with the closures examples (three files, 1,900 lines) |
| 4 | The libraries of exact solutions: anchored contracts with descent and reflection, blocks with label signatures, the regimes `Strata`, `Antitone`, `BIMonotone`, `BIMeasure` | Drop them (about 2,750 lines of theory, about 8,000 of examples). Keep the monotone case and the measure in `Model/Knowledge/`. `Knowledge/TwoLevels.lean` goes with `Strata` (the level above is `Formula/ImportReader.lean`), and `MeasuredUpdate.lean` with `BIMeasure` | Keep blocks with `Model/Labels/` and `Examples/Model/Labels/Lookup.lean` (about 700 lines of theory, 800 of example) if the exact solutions of a block belong in the review |
| 5 | The stored judgment (`ProgramLogic/Stored/`, `Combined/Stored.lean`) | Drop; nothing uses it | — |
| 6 | Total correctness (`Total/Judgment`, `Total/Adequacy`, `ClaimsTotal`, the measure, `HeapLang/Total`; about 950 lines) | Keep, trimmed. It is current, and §6 of the frame promises termination. `KnotFactorial.main_total` is its one test; `StoredTaskTotal.lean` goes | Drop the block; the frame then says partial correctness only |
| 7 | The kernel case study (13 files, 6,385 lines) | Drop. It tests the judgment at a second language and uses the linking of decision 1 | Keep `Machine`, `Rules` and `Smoke` (about 1,550 lines) as a second instance of the judgment; or, with linking kept, the core case study (about 3,450 lines) |
| 8 | The floor's proof mode and laws (`Floor.lean:131-374`) | Keep the proof mode and the laws it uses, as development 6. `Stored/StoredCodeFloor.lean` (1,020 lines) goes; the stated limit `not_fits_invP` keeps a test of a few lines in `FloorProofMode.lean` | Keep part A of `StoredCodeFloor.lean` (about 780 lines) as the floor on programs |
| 9 | Rule sets that are complete but partly unused | Keep the families of §2 whole: instances, the heap laws, `Reshape`, the `_pred` and `moves_` lemmas, the rows of the positions table. Drop lone unused lemmas, among them the generic `twp` and `gwp` frame and lift rules | Trim every unused member |
| 10 | Robust knowledge and the cut | Keep the cut (`Knowledge/Cut.lean`, `knownAt`), which §3 states. Trim `Robust.lean` to the characterization of what is known (about 80 of 196 lines) | Drop `Robust.lean` with its paragraph in §3 |
| 11 | The library under the queue backend (a spin lock, a locked queue; about 1,000 lines after trimming) | Keep, as `Modules/QueueLibrary/`. The queue backend is the one module on both foundations and holds the limit `scheduleExchange` of §5 | — |
| 12 | `Modules/`: the batch and the relay (four files, 348 lines) | Drop both; no statement of §5 needs them. The group rule of registration stays, since the queue proves it | Keep the relay (219 lines) as the one client of mutual registration |
| 13 | `Formula/`: `Nested.lean`, `Slot.lean`; the two witnesses of "the plain weakest precondition is not a known claim"; the leftovers `Encoded.nested`, `lateChoice`, `cell` | Drop `Nested` (contained in `Decorator`) and `Slot` (two theorems move to `Positions`). Keep both witnesses; §5 states the refinement. Drop the three leftovers; the data cell is defined once in `World.lean` | — |
| 14 | Renames: `cut b` to `below b`; `NoLabels` to `NoNames`; `ProgramLogic/Level/` to `Ranks/`; the files of §6.2 | Do them, last, by script | Rename the files only and keep the declarations |
| 15 | The top-level layout | Keep `Model/` and `ProgramLogic/`; drop the core and library tier; add the root file `Theory.lean` | Lay the package out by foundation (`Base/`, `Ranks/`, `Knowledge/`, `Combined/`, `Formula/`); every import path changes |
| 16 | The records | Your notes 1 to 3, the xv6 note and your three proposals move to `docs/history/no-step-index/`. The four archives and the agent-written records are dropped; they stay in git history, and ten of them are identical on `agent/no-step-index-port`. One archive holds xv6-licensed files that `NOTICE` does not mention. The three current documents stay where they are | Keep everything in `docs/history/`; or move the current documents to `no-step-index/docs/` (27 citations and two paths of the gate change) |
| 17 | Small points | `ownBaseNamed` stays, with `Examples/Model/Ghost/BaseNames.lean`. `Basics/InvNotCovariant.lean` and `Tokens/NoUniversalTable.lean` go (limits of invariants and of tables, which the frame does not state). `Basics/HeapLangBasic.lean` stays as the tour of the instance. Lean files get no copyright header unless you want one (none has one today) | — |

## 10. How the result is checked

- **Each removal is confirmed by the build.** The survey of uses reads the compiled environment
  and has three blind spots: anonymous `example` blocks (198 in the package), `rfl` lemmas used
  through `simp`, and instances reached only by instance search. So a name is first searched in
  the sources, and the build decides. Families of instances are not removed on the survey's word.
- **The survey is rerun after phases 2, 3 and 5.** The final report lists every theory
  declaration that nothing uses, each with its reason for staying (a member of a family, or a
  result a document states).
- **The gate is green at the end of every phase**: build with no warning, layering, citations,
  the review guide, the lint, the axioms. From phase 6 on, all six steps can fail.
- **The statements are compared.** The 53 main theorems keep their statements; the final report
  lists the closed theorems before and after. About 20 of the 97 closed theorems stay; the others
  are those of the dropped examples and the `pwpAt` wrappers.
- **No `sorry` and no axiom** at any commit; any that appears is reported.
- **The words are checked**: no "note 1" to "note 4" outside the README's provenance paragraph,
  no "What was awkward", no history words in comments, no citation of a file that is gone.

## 11. Risks

- **Proof repairs in phase 2.** The lock's two rules, `OrdinalHeap`, `StoredUpdate` and the
  queue's base type are restated. Each has a fallback that keeps a few lines of the old
  declaration.
- **Hidden uses.** An instance or a `simp` lemma that looked unused breaks a proof elsewhere.
  The build shows it at once, and the declaration stays.
- **The port lane.** Documents on `agent/no-step-index-port` cite prototype files that this plan
  drops (`Stored/`, `Tokens/`, the first task queue). Those files stay at `8a4f3bca`; that
  branch has its own copy of the prototype and is not touched.
- **The documents and the gate move together.** The gate checks every declaration that four
  documents cite, so each drop edits the documents in the same commit, or the citation step is
  relaxed during phases 1 to 5 and restored in phase 6. The plan takes the second way and says so
  in the commit that relaxes it.

# Review guide: the prototype without step-indexing

This guide lists every file of the package `no-step-index/` (lake library `NoStepIndex`, branch
`agent/no-step-index-theory`) bottom-up, in the order of the imports, with one line on each.

Read `docs/two-foundations.md` first. It explains the two ideas that the package is built on,
stratification and consistent knowledge, and how they combine. The design in full is
`no-step-index/README.md`, and the proofs on paper are `docs/consistent-knowledge.md` and
`docs/stratified-higher-order-ghost-state.md`.

**How to use this guide.**

- The 20 files marked ★ carry the design, in about 5,000 lines. Read them first, in the order
  below. The rest are libraries and tests, to read on demand.
- Every file starts with a module docstring that says what it holds and what it builds on. For a
  file, read the docstring, then the statements that its line here names. Read a proof only
  where a statement surprises.
- Under each directory of the theory, the first line gives its tier (*core*, *library* or
  *instance*) and its foundation: *common* (neither), *ranks*, *knowledge*, or *combined*
  (both). A directory imports only directories that are listed before it.
- Paths are relative to `no-step-index/NoStepIndex/`. The number is the length of the file in
  lines.

## How to check

From `no-step-index/`:

    scripts/check-all.sh

It takes about a minute and ends with `all checks passed`. It runs six checks.

| Check | What it establishes |
|---|---|
| `lake build` | everything compiles, with no warning and no `sorry` |
| `scripts/check-layers.py` | the layering, rules R1 to R6 of its header: the model reaches no program logic, a directory imports only what its row allows, and the two foundations are separate |
| `scripts/check-citations.py` | every declaration and file cited in the README, in `docs/consistent-knowledge.md`, in `docs/two-foundations.md` and in this guide exists |
| `scripts/check-guide.py` | this guide lists every file once, with its length |
| `scripts/LintAll.lean` | Batteries' linters: five findings, all intended (an instance argument that only fixes a rank) |
| `scripts/Axioms.lean` | no axiom is declared, and the 90 closed theorems and 27 main theorems depend only on `propext`, `Classical.choice` and `Quot.sound` |

What is trusted beyond Lean is Iris-Lean, at the revision that Lantana pins: its resource
algebras, the `BI` interface, the proof mode and the definition of a language. None of its
step-indexed models is used. To see what a closed theorem says, read the statement of
`pwpAt_adequacy` in `ProgramLogic/Level/Level.lean`. The main theorems are listed by name in
`scripts/Axioms.lean` (`mainTheorems`).

## 1. The model

`Model/` (60 files) is the logic, the tower, ghost state and knowledge, with the libraries on
them. It has no notion of a program. The first five directories are its core.

### `Model/Order/` (2 files, 916 lines)

*core, common.* Order theory, used everywhere.

| File | Lines | What it holds |
|---|---|---|
| `Lattice.lean` | 780 | Complete lattices, Knaster–Tarski (`Lattice.lfp`, `Lattice.gfp`), closure operators, and the lattices used later: `Prop`, functions, families of propositions. |
| `BIFix.lean` | 136 | `lfp` and `gfp` of a monotone operator on families `A → PROP`, with the laws as entailments (`gfp_unfold`, `gfp_coind`). |

### `Model/Logic/` (3 files, 557 lines)

*core, common.* The base logic.

| File | Lines | What it holds |
|---|---|---|
| `Pred.lean` | 258 | `Pred M`: a proposition is an upward-closed predicate on a resource algebra `M`. There is no step index, so no later. |
| `Instance.lean` | 170 | `Pred M` is a separation logic (the `BI` instance, with the basic update), so the proof mode of Iris-Lean applies. |
| `Own.lean` | 129 | The laws of ownership and of updates, and the soundness of the base logic (`pure_soundness`, `bupd_soundness`). |

### `Model/Tower/` (8 files, 2451 lines)

*core, ranks.* The stratified world and the test for storage.

| File | Lines | What it holds |
|---|---|---|
| `Rank.lean` | 210 | `Rank`: a well-founded linear order with a least rank and successors. The naturals and the ordinals are instances. |
| `World.lean` | 577 | ★ The tower, by recursion on the rank: `Carrier B GF r`, the predicates on the world below `r`, and `World I B GF`, a base and the ghost state `GF` at every rank. |
| `IProp.lean` | 40 | `IProp I B GF`: the one type of propositions, predicates on the whole world. It carries no rank. |
| `Fits.lean` | 416 | ★ The test for storage, `Fits r P`: `P` observes only the world below `r`. Storage is exact (`Fits.iff_exists_lift`, `lift_repr`). |
| `HasRank.lean` | 421 | `HasRank P r`: a rank at which `P` fits, found by instance search on the syntax of `P`. |
| `RankLe.lean` | 176 | `RankLe a b`: comparison of ranks by instance search, the side condition of storing. |
| `Floor.lean` | 497 | `floor s P`: the greatest proposition below `P` that fits at `s`, a modality (`floor_intro`, `floor_elim`). |
| `FitsFix.lean` | 114 | The propositions that fit are a complete sublattice, so fixed points of operators that preserve fitting fit (`fits_gfp`, `fits_lfp`). |

### `Model/Ghost/` (6 files, 1093 lines)

*core, ranks.* Higher-order ghost state: ownership at a rank, names, labels and their decoder.

| File | Lines | What it holds |
|---|---|---|
| `Own.lean` | 234 | Ownership of the base and of the ghost state of a rank (`ownBase`, `ownAt`), with updates. Owning rank `r` does not fit at `r` (`not_fits_ownAt`). |
| `In.lean` | 247 | Components: `GhostIn F GF` puts a ghost state `F` in the world's `GF`, by instance search, so a world is a product of libraries (`ownIn`, `ownIn_updV`). |
| `Names.lean` | 107 | Ghost names (`GName`) and the allocation of a fresh one in a finite map. |
| `Named.lean` | 81 | Named ghost state at a rank: `own r γ a`, with the rules of `own` in Iris and a rank (`own_alloc`). |
| `Base.lean` | 231 | First-order ghost state, in the base (`BaseIn`, `ownBaseIn`, `ownBaseNamed_alloc`). It fits at every rank. |
| `Labels.lean` | 193 | ★ Labels and decoders. A label is a proposition that fits or a name; `dec D` reads it; `Stratified D`; what a rank stores (`Storable`, `storable_iff`). |

### `Model/Knowledge/` (4 files, 670 lines)

*core, knowledge.* The theory of self-reference. It assumes no law of the validity.

| File | Lines | What it holds |
|---|---|---|
| `Knowledge.lean` | 184 | ★ Read it whole. `Lattice.Consistent`, `Lattice.Generated`, `Lattice.known`, and its rules: `Lattice.known_consistent`, `Lattice.known_coind`, `Lattice.Generated.mem`, `Lattice.same_known`. |
| `Cut.lean` | 89 | ★ Knowledge at a cut, `Lattice.knownAt u V`: consistent and inside the cut for every `V` and `u`, and every consistent knowledge is one (`Lattice.knownAt_self`). |
| `Robust.lean` | 202 | Why this knowledge. Robust knowledge over a class of admissible knowledges (`Lattice.knownAmong`); what is known is the greatest for the generated class (`Lattice.knownAmong_generated`, `Lattice.knownAmong_le_known`). |
| `BIKnowledge.lean` | 195 | ★ The same in the logic, on families `C → PROP`: `known`, `knownAt`, with the rules as entailments (`known_elim`, `known_intro`, `known_coind`). |

### `Model/Regimes/` (6 files, 640 lines)

*library, knowledge.* What knowledge is for a validity with a law.

| File | Lines | What it holds |
|---|---|---|
| `Monotone.lean` | 152 | A monotone validity: what is known is the greatest fixed point, a closed cut gives an exact solution, and the least closed cut gives the least fixed point. |
| `BIMonotone.lean` | 57 | The same in the logic (`knownAt_unfold`, `knownAt_top_eq_gfp`, `knownAt_lfp`). |
| `Antitone.lean` | 83 | An antitone validity: in the open world only `V ⊤` is known; at a cut, what passes the cut (`Lattice.knownAt_of_antitone`). |
| `Strata.lean` | 235 | A validity whose lower strata do not mention the higher ones: knowledge by recursion on the stratum (`Lattice.knownStrat`). |
| `Measure.lean` | 62 | The measured validity: a claim may use the claims below it in a well-founded order (`Lattice.measured`, `Lattice.le_of_le_measured`). |
| `BIMeasure.lean` | 51 | The same in the logic (`measured_intro`, `known_measured_le`). |

### `Model/Contracts/` (3 files, 1013 lines)

*library, knowledge.* Anchored fixed points: exact solutions of antitone specifications.

| File | Lines | What it holds |
|---|---|---|
| `Antitone.lean` | 314 | Anchored fixed points of an antitone map (`Lattice.Anchored`). They are knowledge at the cut of what passes their tests (`Lattice.anchored_iff_knownAt`). |
| `Reflection.lean` | 236 | Reflection of tests; pairs of fixed points. |
| `Descent.lean` | 463 | Stratification, and descent along a projection. |

### `Model/Labels/` (3 files, 413 lines)

*library, ranks.* Names that libraries declare, and their recursive definitions.

| File | Lines | What it holds |
|---|---|---|
| `Signature.lean` | 90 | Signatures of names that sum (`LabelSum`), and their containment by instance search (`LabelIn`). |
| `Block.lean` | 113 | The contract of a recursive block of names at one rank: a monotone operator that preserves fitting (`Block`, `SubBlock`), and what it is to solve it (`SubBlock.IsFixedPoint`). |
| `OpenBlock.lean` | 210 | Open blocks that sum, so that libraries declare their names separately and one decoder reads them all (`SubBlock.sum`, `SubBlock.Solves`). |

### `Model/Saved/` (1 file, 236 lines)

*library, ranks.* The first application of ghost state.

| File | Lines | What it holds |
|---|---|---|
| `Saved.lean` | 236 | ★ Saved propositions, `savedProp D r γ P`. Allocation is a basic update, and agreement is equality, with no later (`savedProp_alloc`, `savedProp_agree`). |

### `Model/Inv/` (9 files, 2051 lines)

*library, common.* Invariants over an abstract registry, with no rank.

| File | Lines | What it holds |
|---|---|---|
| `Registry.lean` | 95 | Sets of names (`NSet`) and the interface `Registry PROP Nm K` that invariants are written against. It has two models: the tower and the flat world. |
| `NSet.lean` | 179 | Lemmas on sets of names. |
| `WSat.lean` | 424 | World satisfaction `wsat S d`, over a domain `S` of names and at a decoder `d`. |
| `FUpd.lean` | 349 | The masked update `fupd S d E₁ E₂ P` and its laws. |
| `Invariants.lean` | 230 | `inv N c`: allocation and opening (`inv_alloc`, `inv_acc`). The body comes out as it is. |
| `Plain.lean` | 129 | Pure facts under updates: how adequacy takes a fact out of the logic. |
| `WorldOrder.lean` | 165 | The order on worlds `(S, d)`: a result moves to a larger domain, at a decoder that agrees on the smaller one. |
| `Cell.lean` | 138 | `Cell K`: the resource of one invariant name. Both models of the registry have a cell for every name. |
| `Flat.lean` | 342 | A model of the registry with no ranks: `FlatWorld B K = B × (Nat → Cell K)` (`Flat.instRegistry`, `Flat.fupd_soundness_mask`). |

### `Model/InvTower/` (4 files, 1249 lines)

*library, ranks.* Invariants as ghost state of the tower.

| File | Lines | What it holds |
|---|---|---|
| `Registry.lean` | 475 | The registry as ghost state (`RegF`), the worlds that have it (`InvIn`), and cuts of names (`cut b`). The model of the interface and its soundness (`instRegistry`, `fupd_soundness`). |
| `Cut.lean` | 237 | World satisfaction and masked updates over a cut fit at the cut (`fits_wsat`, `fits_fupd`). |
| `Invariants.lean` | 434 | ★ What a client writes: `invP N P` and `invU N r u`, with allocation and opening and no later (`invP_alloc`, `invP_acc`). A handle does not fit at the rank of its body (`not_fits_invP`). |
| `WorldOrder.lean` | 103 | The order on worlds at cuts: interpretations that agree below a rank give decoders that agree over the cut (`decAgree_dec`). |

### `Model/Heap/` (3 files, 862 lines)

*library, ranks.* The heap, first-order ghost state in the base.

| File | Lines | What it holds |
|---|---|---|
| `HeapCam.lean` | 435 | The heap algebra: fractional points-to with an authority. |
| `Heap.lean` | 162 | The heap interface `HeapG`, over any logic. |
| `HeapTower.lean` | 265 | Its model, for any base that has the heap algebra as a component (`instHeapG`). A points-to has rank zero. |

### `Model/Tokens/` (4 files, 1030 lines)

*library, ranks.* Instances of a library that are created at run time.

| File | Lines | What it holds |
|---|---|---|
| `RegCam.lean` | 327 | The resource algebra of a registry of first-order instance data. |
| `Tokens.lean` | 146 | The interface `TokenG`: persistent tokens, an authority, registration. |
| `TokensTower.lean` | 208 | Its model in the base (`instTokenG`). Tokens have rank zero. |
| `InvFam.lean` | 349 | `invFam N γ P`: one invariant that holds the bodies of all the registered instances of a family (`invFam_acc`, `invFam_register`). |

### `Model/Scoped/` (1 file, 184 lines)

*library, common.* Propositions that are monotone in a scope.

| File | Lines | What it holds |
|---|---|---|
| `Instance.lean` | 184 | The registry and the heap lifted to the monotone predicates over a preorder of scopes (`registryMonPred`, `heapGMonPred`). |

### `Model/Combined/` (3 files, 680 lines)

*library, combined.* Where knowledge meets the tower.

| File | Lines | What it holds |
|---|---|---|
| `Support.lean` | 168 | ★ Read it whole. The bridge: a validity that preserves fitting has knowledge that fits (`fits_generated`, `fits_known`, `fits_knownAt`). Then `same_on_support` and `two_routes`. |
| `Block.lean` | 249 | The solutions of a block, as knowledge at a cut (`blockAt`). The two extreme cuts give the least and the greatest solution (`blockLfp`, `blockGfp`). |
| `Descent.lean` | 263 | The tower is an instance of the descent of `Model/Contracts/Descent.lean`: an anchored fixed point whose tests fit fits (`Lattice.Anchored.fits`). |

## 2. The program logic

`ProgramLogic/` (30 files) is one weakest precondition, interfaces and linking, the guard, and
claims about stored code. It is general in the object language. The first three directories are
its core.

### `ProgramLogic/Coinduction/` (3 files, 478 lines)

*core, common*; `Closing.lean` alone uses knowledge. Order theory of a judgment with steps.

| File | Lines | What it holds |
|---|---|---|
| `GPaco.lean` | 248 | `Lattice.gpaco`: coinduction with a hypothesis usable at once and one usable after a step, up to a closure. |
| `Simulation.lean` | 177 | The closing theorem `Lattice.gpaco_bot_sim`, which discharges guarded hypotheses and interfaces. |
| `Closing.lean` | 53 | ★ The guard: the judgment relative to a consistent knowledge is a plain judgment (`Lattice.Consistent.sound`). |

### `ProgramLogic/Judgment/` (15 files, 5380 lines)

*core, common.* The weakest precondition, over a registry of invariants and any decoder.

| File | Lines | What it holds |
|---|---|---|
| `Core.lean` | 425 | The parameters of a program logic (`ProgramG`) and the step functional `wpPre`. |
| `Iface.lean` | 322 | `Iface`: the operations that a program uses and does not implement. Containment by instance search (`Iface.Sub`). |
| `CallSpec.lean` | 297 | `CallSpec`: an interface written as specifications of calls. |
| `Total/Judgment.lean` | 349 | `twp`: the least fixed point of the step, for total correctness. |
| `Closure.lean` | 436 | One step against an interface (`wpStep`), and the closure under bind, weakening and update (`wpClo`). |
| `Judgment.lean` | 819 | ★ The judgment `gwp S d J r g E e Φ`, and `pwp`, its form with a guarded hypothesis. The rules, coinduction among them (`gwp_cofix`). |
| `World.lean` | 388 | Simulation for the judgment, and monotonicity in the domain, the decoder and the interface at once (`gwp_mono_world`). |
| `Call.lean` | 192 | The rule of a call (`CallSpec.Callable`). |
| `Link.lean` | 459 | Linking (`pwp_link`): a client against an interface, with an implementation, is a judgment against the residual interface. |
| `WeakestPre.lean` | 173 | Declares nothing. It imports the files above, and its docstring is the overview of the judgment. |
| `Implements.lean` | 417 | The algebra of implementations (`CallSpec.Impl`, `CallSpec.Implements`). |
| `Licence.lean` | 475 | The licence of a knowledge `G`: the operations of an instance `h` for which `G h` is given (`CallSpec.family`, `CallSpec.Implements.family`). |
| `Compose.lean` | 153 | Declares nothing. Its docstring is the overview of composition. |
| `Adequacy.lean` | 214 | Adequacy inside the logic: judgments are preserved by steps; progress; the postcondition. |
| `Total/Adequacy.lean` | 261 | The same for total correctness. |

### `ProgramLogic/Level/` (5 files, 1013 lines)

*core, ranks.* The judgment in the tower.

| File | Lines | What it holds |
|---|---|---|
| `WeakestPre.lean` | 318 | A judgment over a cut fits at the cut (`fits_pwp_bot`). |
| `Adequacy.lean` | 224 | Adequacy in the model: no reachable thread is stuck (`pwp_adequacy`); termination (`twp_total`). |
| `Compose.lean` | 152 | The rules of composition at cuts (`CallSpec.FitsAt`). |
| `Level.lean` | 251 | ★ `pwpAt b J X E e Φ`: the judgment at a level `b`, the form in which specifications are written. Adequacy at a level (`pwpAt_adequacy`). |
| `Licence.lean` | 68 | The licence of a knowledge preserves fitting (`CallSpec.FitsAt.family`). |

### `ProgramLogic/Stored/` (1 file, 114 lines)

*library, knowledge.*

| File | Lines | What it holds |
|---|---|---|
| `Judgment.lean` | 114 | `stored`: what is known for the step of the program. The step is monotone, so it is the judgment (`stored_eq_pwp`). |

### `ProgramLogic/Knowledge/` (2 files, 680 lines)

*library, knowledge.* Claims about stored code.

| File | Lines | What it holds |
|---|---|---|
| `Claims.lean` | 503 | ★ `Claims.valid`: a step, then a judgment that may call the claims of the knowledge. What is known (`Claims.known`) is a plain judgment (`Claims.known_pwp`). |
| `ClaimsTotal.lean` | 177 | Claims of total correctness, with a measure (`Claims.tknown_twp`). |

### `ProgramLogic/Tokens/` (1 file, 69 lines)

*library, ranks.*

| File | Lines | What it holds |
|---|---|---|
| `Table.lean` | 69 | A table of tokens whose handles implement their calls implements its licence (`CallSpec.Implements.invFam`). |

### `ProgramLogic/Scoped/` (1 file, 255 lines)

*library, common.*

| File | Lines | What it holds |
|---|---|---|
| `Instance.lean` | 255 | The judgment at the monotone predicates over a preorder of scopes (`programGMonPred`). |

### `ProgramLogic/Combined/` (2 files, 243 lines)

*library, combined.* Where claims and stored judgments meet the tower.

| File | Lines | What it holds |
|---|---|---|
| `Claims.lean` | 138 | ★ Claims at a level of the tower: what is known fits, so a claim is stored at the rank that its code opens (`Claims.AtLevel.fits_known`). |
| `Stored.lean` | 105 | The stored judgment over a cut fits at the cut, so an invariant holds it (`fits_storedAt`, `storedAt_floor`). |

## 3. HeapLang

The instance. The theory above imports nothing of it.

### `HeapLang/` (10 files, 1631 lines)

*instance, ranks.*

| File | Lines | What it holds |
|---|---|---|
| `Basic.lean` | 77 | The logic at the HeapLang of Iris-Lean: the state interpretation and the notation. |
| `Laws.lean` | 471 | The laws of the heap operations and of `fork`. |
| `Reshape.lean` | 315 | Evaluation contexts by instance search. |
| `Exec.lean` | 79 | Concrete executions, for the examples that run a program. |
| `Total.lean` | 129 | The laws of the total judgment. |
| `Tactics.lean` | 247 | The tactics of the examples. |
| `HeapLang.lean` | 52 | Declares nothing: it imports the six files above. |
| `Adequacy.lean` | 116 | Adequacy of HeapLang programs from the empty heap (`pwpAt_adequacy_heap`, `twp_total_heap`). |
| `TokensAdequacy.lean` | 111 | The same with registries of tokens (`pwpAt_adequacy_tokFree`). |
| `Scoped.lean` | 34 | HeapLang at the logic of scopes (`liftsProgramG_heapLang`). |

## 4. The examples

`Examples/` (82 files) is three fifths of the package. Each file tests one mechanism, and a
closed program ends in a theorem of safety or termination. Start with the two directories
`Foundations/`, which show each foundation alone and then the two together. The examples of
`Examples/Model/` reach no language.

### `Examples/Model/Basics/` (2 files, 163 lines)

| File | Lines | What it shows |
|---|---|---|
| `ProofMode.lean` | 96 | The proof mode of Iris-Lean at `Pred M`. |
| `NegativeFixpoint.lean` | 67 | No proposition is a wand from itself (`no_negative_fixpoint`). |

### `Examples/Model/Foundations/` (2 files, 115 lines)

| File | Lines | What it shows |
|---|---|---|
| `Storage.lean` | 60 | ★ Stratification alone. A rank stores exactly what fits at it, and the receipt of a save is stored one rank up (`receipt_rank`, `save_twice`). |
| `TwoClaims.lean` | 55 | ★ Knowledge alone. Two claims with no exact solution: one is known, the other is not (`first_known`, `second_not_known`, `no_solution`). |

### `Examples/Model/Order/` (1 file, 208 lines)

| File | Lines | What it shows |
|---|---|---|
| `MixedFixpoint.lean` | 208 | A fixed point that is inductive in its steps and coinductive at named points (`mixedFix`). A note: no library imports it. |

### `Examples/Model/Ghost/` (4 files, 838 lines)

| File | Lines | What it shows |
|---|---|---|
| `Worlds.lean` | 167 | Worlds as products of components. A saved proposition is put in an invariant one rank up. |
| `BaseNames.lean` | 126 | Named first-order ghost state in the base (`BaseNames.tok_alloc`). |
| `Saved.lean` | 481 | Saved propositions and predicates in use: exact agreement, the discipline of ranks, mutable higher-order state. |
| `SavedSelf.lean` | 64 | A saved proposition about the cell that saves it, held by a name (`SavedSelf.exists_savedProp_self`). |

### `Examples/Model/Knowledge/` (2 files, 1013 lines)

| File | Lines | What it shows |
|---|---|---|
| `StoredUpdate.lean` | 426 | Both foundations, with no program: a masked update stored in an invariant of the rank that it opens (`StoredUpdate.fits_update`, `StoredUpdate.main_adequate`). |
| `MeasuredUpdate.lean` | 587 | The same with a measure: a stored update whose proof runs the stored update below it. |

### `Examples/Model/Labels/` (4 files, 1778 lines)

| File | Lines | What it shows |
|---|---|---|
| `Calculations.lean` | 337 | Calculations on lattices of sets, for the note on positive recursion. |
| `WorldUpdate.lean` | 236 | An update relative to a world is neither monotone nor antitone in the world. |
| `Lookup.lean` | 811 | Quantification over the labels of one rank, as a block. Its least and greatest solutions differ. |
| `LabelSum.lean` | 394 | Two libraries of names at one decoder, by a sum of signatures and of blocks. |

### `Examples/Model/Contracts/` (7 files, 3477 lines)

| File | Lines | What it shows |
|---|---|---|
| `RelationalTests.lean` | 916 | The order theory of anchored fixed points, with its counterexamples. |
| `PositiveCone.lean` | 378 | An anchored fixed point outside program logic (`anchored_nonneg`). |
| `Continuation.lean` | 541 | A continuation contract that is its own contextual weakest precondition (`valid_eq_cwp`). |
| `Switch/ReflectionRegistry.lean` | 232 | The registry of the switch example: certificates of handlers. |
| `Switch/Hart.lean` | 436 | One hart, between a process and the scheduler (`healthy_safe`). |
| `Switch/Instance.lean` | 831 | A resumption wand stored across a context switch. |
| `Switch/FixedHandler.lean` | 143 | A fixed installed handler: where the positive result stops (`dormant_safe`). |

### `Examples/Model/Tokens/` (1 file, 104 lines)

| File | Lines | What it shows |
|---|---|---|
| `NoUniversalTable.lean` | 104 | No table of propositions of a level contains them all (`exists_not_entry`). |

### `Examples/ProgramLogic/Basics/` (4 files, 1029 lines)

| File | Lines | What it shows |
|---|---|---|
| `Nested.lean` | 357 | Nested invariants, and a weakest precondition inside an invariant, at natural and at ordinal ranks. |
| `OrdinalHeap.lean` | 165 | A HeapLang program at ordinal ranks, closed by adequacy (`counterProg_safe`). |
| `HeapLangBasic.lean` | 216 | Small programs: the rules and the tactics in use. |
| `InvNotCovariant.lean` | 291 | An invariant of `P` is not an invariant of a weaker `Q` (`not_invCovariant`). |

### `Examples/ProgramLogic/Foundations/` (4 files, 654 lines)

| File | Lines | What it shows |
|---|---|---|
| `Callback.lean` | 228 | ★ Knowledge alone. A callback that stores itself and runs the previous occupant, proved once against an interface (`Layout.Realizes`, `Realizes.exchange_task`, `Realizes.demo_closed`). |
| `CallbackFlat.lean` | 106 | ★ That proof closed on the flat world, with no rank anywhere (`CallbackFlat.realizes`, `CallbackFlat.demo_safe`). |
| `CallbackTower.lean` | 225 | ★ Both foundations. The same proof on the tower (`CallbackTower.demo_safe`), then a client that keeps a private proposition next to a task one rank up (`CallbackTower.outer_run`). |
| `CallbackDecoder.lean` | 95 | ★ At rank `0` a decoder with no floor selects the same tasks (`CallbackDecoder.same_tasks`, by `same_on_support`). |

### `Examples/ProgramLogic/Library/` (7 files, 3450 lines)

| File | Lines | What it shows |
|---|---|---|
| `TaskQueueCode.lean` | 168 | The code of Lantana's task queue, and the setting of the examples. |
| `Lock.lean` | 668 | A spin lock as a library: its interface, its implementation, a linked client (`client_safe`). The smallest complete example of linking. |
| `LockedQueue.lean` | 381 | A queue on the lock. An element cannot own the handle of its queue (`not_fits_isQueue`). |
| `TaskQueue.lean` | 906 | The task queue, whose tasks put tasks into it, as an interface (`queue_implements`, `queue_link`). |
| `TaskQueueClient.lean` | 505 | A reentrant task, by induction and by coinduction, and the closed program (`main_safe`). |
| `WithLock.lean` | 483 | `withLock l f` runs a callback of the client between two pieces of library code. |
| `ModifyOnWithLock.lean` | 339 | A library on `withLock` whose wrapper runs its client's code (`modify_safe`). |

### `Examples/ProgramLogic/Compose/` (4 files, 1178 lines)

| File | Lines | What it shows |
|---|---|---|
| `TaskQueueLock.lean` | 461 | A task queue and a lock in one program, linked in two ways (`main3_safe`). |
| `TaskQueueWorlds.lean` | 351 | An open specification moved to a larger world (`main4_safe`). |
| `TaskQueueWithLock.lean` | 309 | A queue whose tasks run callbacks under a lock (`main5_safe`). |
| `MixedFixpoint.lean` | 57 | The mixed fixed point at the step of a program (`fits_mixedFix_wpPre`). A note. |

### `Examples/ProgramLogic/Knowledge/` (4 files, 1983 lines)

| File | Lines | What it shows |
|---|---|---|
| `StoredTask.lean` | 506 | A task stored in the invariant that it opens: Landin's knot (`knot_isTask`, `main_safe`). |
| `StoredTaskTotal.lean` | 375 | The same for total correctness, with a measure (`mainT_total`). |
| `KnotFactorial.lean` | 557 | Claims with an argument and a result: the knot computes the factorial and terminates (`main_result`, `main_total`). |
| `TwoLevels.lean` | 545 | Two levels of claims: the lower one is closed first and used exactly (`main2_safe`). |

### `Examples/ProgramLogic/Stored/` (2 files, 1708 lines)

| File | Lines | What it shows |
|---|---|---|
| `StoredCodeFloor.lean` | 1026 | Nested triples and one-shot tasks, as floors of judgments (`mainA_safe`, `mainB_safe`). |
| `TaskQueueFloor.lean` | 682 | The task queue storing floors (`main_safeF`). |

### `Examples/ProgramLogic/Labels/` (2 files, 1023 lines)

| File | Lines | What it shows |
|---|---|---|
| `SameInvariantWP.lean` | 430 | A weakest precondition stored in the invariant that it mentions, as the solution of a block (`wspec_iff`). |
| `NodeInvariants.lean` | 593 | Recursive data protected by invariants at one rank; Landin's knot with labels (`knot_safe`). |

### `Examples/ProgramLogic/Contracts/` (2 files, 1571 lines)

| File | Lines | What it shows |
|---|---|---|
| `ContinuationInvariant.lean` | 704 | The continuation contract, in the invariant that it can open (`relayPar_safe`). |
| `SlotContract.lean` | 867 | The weakest precondition of a continuation, stored in the slot that it resumes through (`client_safe`). |

### `Examples/ProgramLogic/Static/` (6 files, 3012 lines)

| File | Lines | What it shows |
|---|---|---|
| `TaskQueueStatic.lean` | 570 | The task queue as a static library (`queueLib_implements`). |
| `TaskQueueStaticClient.lean` | 391 | Its clients: queues created at run time (`main_static_safe`). |
| `TaskQueueCompose.lean` | 269 | Two queues whose tasks call each other (`main2_safe`). |
| `LockStatic.lean` | 729 | The lock as a static library (`lockLib_implements`). |
| `TaskQueueLockStatic.lean` | 368 | Both static libraries in one program (`main3S_safe`). |
| `LockHandle.lean` | 685 | Handles of locks, indexed by the protected proposition (`mainSlot_safe`). |

### `Examples/ProgramLogic/Tokens/` (10 files, 4121 lines)

| File | Lines | What it shows |
|---|---|---|
| `ClosuresSpec.lean` | 790 | A table of functions: its interface and the rules of its clients. |
| `Closures.lean` | 716 | Its implementation and linking (`fn_implements`, `fn_link`). |
| `ClosuresClient.lean` | 421 | Clients: recursion, Landin's knot, counters (`knot_safe`, `counters_safe`). |
| `OneShot.lean` | 453 | A queue of one-shot tasks, which own what they run (`mainO_safe`). |
| `TokenQueue.lean` | 294 | A queue of code tokens: no judgment in a resource. |
| `TokenQueueClient.lean` | 365 | A client: one table, one link (`mainT_safe`). |
| `TokenQueueTwo.lean` | 227 | Two token queues whose tasks put into each other (`mainTwo_safe`). |
| `SavedFn.lean` | 260 | Functions with their own specification, by saved predicates (`isFn`). |
| `TokenQueueSaved.lean` | 341 | The token queue at that table (`mainS_safe`). |
| `Submit.lean` | 254 | A library above the token queue, generic in the specification of its client (`mainSub_safe`). |

### `Examples/ProgramLogic/Scoped/` (1 file, 1066 lines)

| File | Lines | What it shows |
|---|---|---|
| `LockScoped.lean` | 1066 | Locks created at run time and known in a scope (`mainFork_safe`). |

### `Examples/ProgramLogic/Kernel/` (13 files, 6463 lines)

| File | Lines | What it shows |
|---|---|---|
| `Machine.lean` | 409 | The machine: harts, registers, memory, a timer interrupt, a context switch. |
| `Rules.lean` | 925 | Its proof rules (`gwp_hstep`). |
| `Smoke.lean` | 337 | Smoke tests (`count_safe`, `trap_safe`). |
| `Store.lean` | 743 | The context store and its interface (`swtchSpec`). |
| `SwtchRoutine.lean` | 143 | The switch as a routine. |
| `Sched.lean` | 716 | A scheduler for two harts and two processes (`yield_spec`). |
| `Boot.lean` | 253 | What the kernels share: contexts, boot, the closed world. |
| `Coop.lean` | 424 | A cooperative kernel (`coop_safe`). |
| `CoopRoutine.lean` | 78 | The same with the switch as a routine (`coopRoutine_safe`). |
| `Preempt.lean` | 899 | A preemptive kernel (`preempt_safe`). |
| `Fork.lean` | 375 | A kernel that creates a process at run time (`fork_safe`). |
| `LockSched.lean` | 714 | The lock `p->lock` of xv6, held across the switch: the scheduler. |
| `LockKernel.lean` | 447 | The kernel with that lock (`lock_safe`). |

## What is not here

- Fairness and liveness. The logic proves safety, and termination with the total judgment.
- A later or a step index. Nothing of Iris-Lean's model is used.
- Tokens and scopes as knowledge. What is known is fixed before the program runs, and a token
  names an instance that is created while it runs. What they share with claims is the licence
  and its closing (`CallSpec.family`, `CallSpec.Implements.family`).
- Anything built on the flat world (`Model/Inv/Flat.lean`) beyond the callback. It has no native
  storage, and it is there to show that knowledge closes a program with no rank.
- An example of a block at a cut other than its two extreme cuts (`blockAt`), or of stratified
  knowledge with a cut at every rank (`Lattice.knownStratAt`). Both are more general than any
  example needs.
- Invariant names as ghost names. An invariant name is allocated through the interface
  `Registry`, not as a ghost name is (`own_alloc`).

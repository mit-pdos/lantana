# Review guide: the prototype without step-indexing

This guide lists every file of the package `no-step-index/` (lake library `NoStepIndex`, branch
`agent/no-step-index-theory`) bottom-up, in the order of the imports, with one line on each.

Read `docs/two-foundations.md` first. It explains the two ideas that the package is built on,
stratification and consistent knowledge, how they combine, and the formula language one layer
above their combination. The design in full is `no-step-index/README.md`, and the proofs on
paper are `docs/consistent-knowledge.md` and `docs/stratified-higher-order-ghost-state.md`. The
formula language is the plan of `docs/syntax/cris-syntax-plan.md`, which evaluates the proposal
`docs/syntax/lantana-cris-syntax.md`.

**How to use this guide.**

- The 20 files marked ★ carry the design, in about 5,000 lines. Read them first, in the order
  below. The rest are libraries and tests, to read on demand.
- The formula language is read after them: the introduction of `ProgramLogic/Formula/` below,
  the module docstrings of `ProgramLogic/Formula/Formula.lean` and `Code.lean`, the tables of
  `ProgramLogic/Knowledge/Positions.lean` and `Replacement.lean`, then
  `Examples/ProgramLogic/Formula/Client.lean` and `Link.lean`, and
  `Examples/ProgramLogic/Modules/` (`Contracts.lean`, `Registration.lean`, `Application.lean`,
  `Queue.lean`).
- Every file starts with a module docstring that says what it holds and what it builds on. For a
  file, read the docstring, then the statements that its line here names. Read a proof only
  where a statement surprises.
- Under each directory of the theory, the first line gives its tier (*core*, *library* or
  *instance*) and its foundation: *common* (neither), *ranks*, *knowledge*, or *combined*
  (both). A directory imports only directories that are listed before it. Each module of the
  two `Foundations/` directories and of `Examples/ProgramLogic/Modules/` has a foundation of its
  own, given in its line or in the introduction of its directory.
- Paths are relative to `no-step-index/NoStepIndex/`. The number is the length of the file in
  lines.

## How to check

From `no-step-index/`:

    scripts/check-all.sh

It takes about a minute and ends with `all checks passed`. It runs six checks.

| Check | What it establishes |
|---|---|
| `lake build` | everything compiles, with no warning and no `sorry` |
| `scripts/check-layers.py` | the layering, rules R1 to R6 of its header: the model reaches no program logic, a directory imports only what its row allows, and the two foundations are separate; every module of the listed directories, the two `Foundations/` and `Examples/ProgramLogic/Modules/`, uses exactly the foundation listed for it |
| `scripts/check-citations.py` | every declaration and file cited in the README, in `docs/consistent-knowledge.md`, in `docs/two-foundations.md` and in this guide exists |
| `scripts/check-guide.py` | this guide lists every file once, with its length |
| `scripts/LintAll.lean` | Batteries' linters: five findings, all intended (an instance argument that only fixes a rank) |
| `scripts/Axioms.lean` | no axiom is declared, and the 97 closed theorems and 54 main theorems (of the model, of the rules of positions and of replacement, of the formula language, and the refutations that bound it) depend only on `propext`, `Classical.choice` and `Quot.sound` |

The layering check prints, for each directory, its row of the table and what it imports; then
the foundations that its modules use; then the listed directories. The lines for the formula
language, and the listed directories, are:

    ProgramLogic/Formula:       library  combined    7 modules  <- Model/InvTower, ProgramLogic/Combined, ProgramLogic/Knowledge
    ...
    ProgramLogic/Formula:       7 combined
    ...
    the listed directories, each module with its own foundation (R6):
    Examples/Model/Foundations:        1 ranks, 1 knowledge
    Examples/ProgramLogic/Foundations: 2 knowledge, 2 combined
    Examples/ProgramLogic/Modules:     12 common, 4 ranks, 3 combined

What is trusted beyond Lean is Iris-Lean, at the revision that Lantana pins: its resource
algebras, the `BI` interface, the proof mode and the definition of a language. None of its
step-indexed models is used. To see what a closed theorem says, read the statement of
`pwpAt_adequacy` in `ProgramLogic/Level/Level.lean`. The main theorems are listed by name in
`scripts/Axioms.lean` (`mainTheorems`).

## 1. The model

`Model/` (60 files) is the logic, the tower, ghost state and knowledge, with the libraries on
them. It has no notion of a program. The first five directories are its core.

### `Model/Order/` (2 files, 904 lines)

*core, common.* Order theory, used everywhere.

| File | Lines | What it holds |
|---|---|---|
| `Lattice.lean` | 774 | Complete lattices, Knaster–Tarski (`Lattice.lfp`, `Lattice.gfp`), closure operators, and the lattices used later: `Prop`, functions, families of propositions. |
| `BIFix.lean` | 130 | `lfp` and `gfp` of a monotone operator on families `A → PROP`, with the laws as entailments (`gfp_unfold`, `gfp_coind`). |

### `Model/Logic/` (3 files, 539 lines)

*core, common.* The base logic.

| File | Lines | What it holds |
|---|---|---|
| `Pred.lean` | 252 | `Pred M`: a proposition is an upward-closed predicate on a resource algebra `M`. There is no step index, so no later. |
| `Instance.lean` | 164 | `Pred M` is a separation logic (the `BI` instance, with the basic update), so the proof mode of Iris-Lean applies. |
| `Own.lean` | 123 | The laws of ownership and of updates, and the soundness of the base logic (`pure_soundness`, `bupd_soundness`). |

### `Model/Tower/` (8 files, 2403 lines)

*core, ranks.* The stratified world and the test for storage.

| File | Lines | What it holds |
|---|---|---|
| `Rank.lean` | 204 | `Rank`: a well-founded linear order with a least rank and successors. The naturals and the ordinals are instances. |
| `World.lean` | 571 | ★ The tower, by recursion on the rank: `Carrier B GF r`, the predicates on the world below `r`, and `World I B GF`, a base and the ghost state `GF` at every rank. |
| `IProp.lean` | 34 | `IProp I B GF`: the one type of propositions, predicates on the whole world. It carries no rank. |
| `Fits.lean` | 410 | ★ The test for storage, `Fits r P`: `P` observes only the world below `r`. Storage is exact (`Fits.iff_exists_lift`, `lift_repr`). |
| `HasRank.lean` | 415 | `HasRank P r`: a rank at which `P` fits, found by instance search on the syntax of `P`. |
| `RankLe.lean` | 170 | `RankLe a b`: comparison of ranks by instance search, the side condition of storing. |
| `Floor.lean` | 491 | `floor s P`: the greatest proposition below `P` that fits at `s`, a modality (`floor_intro`, `floor_elim`). |
| `FitsFix.lean` | 108 | The propositions that fit are a complete sublattice, so fixed points of operators that preserve fitting fit (`fits_gfp`, `fits_lfp`). |

### `Model/Ghost/` (6 files, 1057 lines)

*core, ranks.* Higher-order ghost state: ownership at a rank, names, labels and their decoder.

| File | Lines | What it holds |
|---|---|---|
| `Own.lean` | 228 | Ownership of the base and of the ghost state of a rank (`ownBase`, `ownAt`), with updates. Owning rank `r` does not fit at `r` (`not_fits_ownAt`). |
| `In.lean` | 241 | Components: `GhostIn F GF` puts a ghost state `F` in the world's `GF`, by instance search, so a world is a product of libraries (`ownIn`, `ownIn_updV`). |
| `Names.lean` | 101 | Ghost names (`GName`) and the allocation of a fresh one in a finite map. |
| `Named.lean` | 75 | Named ghost state at a rank: `own r γ a`, with the rules of `own` in Iris and a rank (`own_alloc`). |
| `Base.lean` | 225 | First-order ghost state, in the base (`BaseIn`, `ownBaseIn`, `ownBaseNamed_alloc`). It fits at every rank. |
| `Labels.lean` | 187 | ★ Labels and decoders. A label is a proposition that fits or a name; `dec D` reads it; `Stratified D`; what a rank stores (`Storable`, `storable_iff`). |

### `Model/Knowledge/` (4 files, 646 lines)

*core, knowledge.* The theory of self-reference. It assumes no law of the validity.

| File | Lines | What it holds |
|---|---|---|
| `Knowledge.lean` | 178 | ★ Read it whole. `Lattice.Consistent`, `Lattice.Generated`, `Lattice.known`, and its rules: `Lattice.known_consistent`, `Lattice.known_coind`, `Lattice.Generated.mem`, `Lattice.same_known`. |
| `Cut.lean` | 83 | ★ Knowledge at a cut, `Lattice.knownAt u V`: consistent and inside the cut for every `V` and `u`, and every consistent knowledge is one (`Lattice.knownAt_self`). |
| `Robust.lean` | 196 | Why this knowledge. Robust knowledge over a class of admissible knowledges (`Lattice.knownAmong`); what is known is the greatest for the generated class (`Lattice.knownAmong_generated`, `Lattice.knownAmong_le_known`). |
| `BIKnowledge.lean` | 189 | ★ The same in the logic, on families `C → PROP`: `known`, `knownAt`, with the rules as entailments (`known_elim`, `known_intro`, `known_coind`). |

### `Model/Regimes/` (6 files, 604 lines)

*library, knowledge.* What knowledge is for a validity with a law.

| File | Lines | What it holds |
|---|---|---|
| `Monotone.lean` | 146 | A monotone validity: what is known is the greatest fixed point, a closed cut gives an exact solution, and the least closed cut gives the least fixed point. |
| `BIMonotone.lean` | 51 | The same in the logic (`knownAt_unfold`, `knownAt_top_eq_gfp`, `knownAt_lfp`). |
| `Antitone.lean` | 77 | An antitone validity: in the open world only `V ⊤` is known; at a cut, what passes the cut (`Lattice.knownAt_of_antitone`). |
| `Strata.lean` | 229 | A validity whose lower strata do not mention the higher ones: knowledge by recursion on the stratum (`Lattice.knownStrat`). |
| `Measure.lean` | 56 | The measured validity: a claim may use the claims below it in a well-founded order (`Lattice.measured`, `Lattice.le_of_le_measured`). |
| `BIMeasure.lean` | 45 | The same in the logic (`measured_intro`, `known_measured_le`). |

### `Model/Contracts/` (3 files, 995 lines)

*library, knowledge.* Anchored fixed points: exact solutions of antitone specifications.

| File | Lines | What it holds |
|---|---|---|
| `Antitone.lean` | 308 | Anchored fixed points of an antitone map (`Lattice.Anchored`). They are knowledge at the cut of what passes their tests (`Lattice.anchored_iff_knownAt`). |
| `Reflection.lean` | 230 | Reflection of tests; pairs of fixed points. |
| `Descent.lean` | 457 | Stratification, and descent along a projection. |

### `Model/Labels/` (3 files, 395 lines)

*library, ranks.* Names that libraries declare, and their recursive definitions.

| File | Lines | What it holds |
|---|---|---|
| `Signature.lean` | 84 | Signatures of names that sum (`LabelSum`), and their containment by instance search (`LabelIn`). |
| `Block.lean` | 107 | The contract of a recursive block of names at one rank: a monotone operator that preserves fitting (`Block`, `SubBlock`), and what it is to solve it (`SubBlock.IsFixedPoint`). |
| `OpenBlock.lean` | 204 | Open blocks that sum, so that libraries declare their names separately and one decoder reads them all (`SubBlock.sum`, `SubBlock.Solves`). |

### `Model/Saved/` (1 file, 230 lines)

*library, ranks.* The first application of ghost state.

| File | Lines | What it holds |
|---|---|---|
| `Saved.lean` | 230 | ★ Saved propositions, `savedProp D r γ P`. Allocation is a basic update, and agreement is equality, with no later (`savedProp_alloc`, `savedProp_agree`). |

### `Model/Inv/` (9 files, 1997 lines)

*library, common.* Invariants over an abstract registry, with no rank.

| File | Lines | What it holds |
|---|---|---|
| `Registry.lean` | 89 | Sets of names (`NSet`) and the interface `Registry PROP Nm K` that invariants are written against. It has two models: the tower and the flat world. |
| `NSet.lean` | 173 | Lemmas on sets of names. |
| `WSat.lean` | 418 | World satisfaction `wsat S d`, over a domain `S` of names and at a decoder `d`. |
| `FUpd.lean` | 343 | The masked update `fupd S d E₁ E₂ P` and its laws. |
| `Invariants.lean` | 224 | `inv N c`: allocation and opening (`inv_alloc`, `inv_acc`). The body comes out as it is. |
| `Plain.lean` | 123 | Pure facts under updates: how adequacy takes a fact out of the logic. |
| `WorldOrder.lean` | 159 | The order on worlds `(S, d)`: a result moves to a larger domain, at a decoder that agrees on the smaller one. |
| `Cell.lean` | 132 | `Cell K`: the resource of one invariant name. Both models of the registry have a cell for every name. |
| `Flat.lean` | 336 | A model of the registry with no ranks: `FlatWorld B K = B × (Nat → Cell K)` (`Flat.instRegistry`, `Flat.fupd_soundness_mask`). |

### `Model/InvTower/` (4 files, 1225 lines)

*library, ranks.* Invariants as ghost state of the tower.

| File | Lines | What it holds |
|---|---|---|
| `Registry.lean` | 469 | The registry as ghost state (`RegF`), the worlds that have it (`InvIn`), and cuts of names (`cut b`). The model of the interface and its soundness (`instRegistry`, `fupd_soundness`). |
| `Cut.lean` | 231 | World satisfaction and masked updates over a cut fit at the cut (`fits_wsat`, `fits_fupd`). |
| `Invariants.lean` | 428 | ★ What a client writes: `invP N P` and `invU N r u`, with allocation and opening and no later (`invP_alloc`, `invP_acc`). A handle does not fit at the rank of its body (`not_fits_invP`). |
| `WorldOrder.lean` | 97 | The order on worlds at cuts: interpretations that agree below a rank give decoders that agree over the cut (`decAgree_dec`). |

### `Model/Heap/` (3 files, 842 lines)

*library, ranks.* The heap, first-order ghost state in the base.

| File | Lines | What it holds |
|---|---|---|
| `HeapCam.lean` | 427 | The heap algebra: fractional points-to with an authority. |
| `Heap.lean` | 156 | The heap interface `HeapG`, over any logic. |
| `HeapTower.lean` | 259 | Its model, for any base that has the heap algebra as a component (`instHeapG`). A points-to has rank zero. |

### `Model/Tokens/` (4 files, 1007 lines)

*library, ranks.* Instances of a library that are created at run time.

| File | Lines | What it holds |
|---|---|---|
| `RegCam.lean` | 322 | The resource algebra of a registry of first-order instance data. |
| `Tokens.lean` | 140 | The interface `TokenG`: persistent tokens, an authority, registration. |
| `TokensTower.lean` | 202 | Its model in the base (`instTokenG`). Tokens have rank zero. |
| `InvFam.lean` | 343 | `invFam N γ P`: one invariant that holds the bodies of all the registered instances of a family (`invFam_acc`, `invFam_register`). |

### `Model/Scoped/` (1 file, 178 lines)

*library, common.* Propositions that are monotone in a scope.

| File | Lines | What it holds |
|---|---|---|
| `Instance.lean` | 178 | The registry and the heap lifted to the monotone predicates over a preorder of scopes (`registryMonPred`, `heapGMonPred`). |

### `Model/Combined/` (3 files, 662 lines)

*library, combined.* Where knowledge meets the tower.

| File | Lines | What it holds |
|---|---|---|
| `Support.lean` | 162 | ★ Read it whole. The bridge: a validity that preserves fitting has knowledge that fits (`fits_generated`, `fits_known`, `fits_knownAt`). Then `same_on_support` and `two_routes`. |
| `Block.lean` | 243 | The solutions of a block, as knowledge at a cut (`blockAt`). The two extreme cuts give the least and the greatest solution (`blockLfp`, `blockGfp`). |
| `Descent.lean` | 257 | The tower is an instance of the descent of `Model/Contracts/Descent.lean`: an anchored fixed point whose tests fit fits (`Lattice.Anchored.fits`). |

## 2. The program logic

`ProgramLogic/` (39 files) is one weakest precondition, interfaces and linking, the guard,
claims about stored code and the replacement of the knowledge in a predicate, and the formula
language above the combination of the two foundations. It is general in the object language.
The first three directories are its core.

### `ProgramLogic/Coinduction/` (3 files, 460 lines)

*core, common*; `Closing.lean` alone uses knowledge. Order theory of a judgment with steps.

| File | Lines | What it holds |
|---|---|---|
| `GPaco.lean` | 242 | `Lattice.gpaco`: coinduction with a hypothesis usable at once and one usable after a step, up to a closure. |
| `Simulation.lean` | 171 | The closing theorem `Lattice.gpaco_bot_sim`, which discharges guarded hypotheses and interfaces. |
| `Closing.lean` | 47 | ★ The guard: the judgment relative to a consistent knowledge is a plain judgment (`Lattice.Consistent.sound`). |

### `ProgramLogic/Judgment/` (15 files, 5296 lines)

*core, common.* The weakest precondition, over a registry of invariants and any decoder.

| File | Lines | What it holds |
|---|---|---|
| `Core.lean` | 419 | The parameters of a program logic (`ProgramG`) and the step functional `wpPre`. |
| `Iface.lean` | 316 | `Iface`: the operations that a program uses and does not implement. Containment by instance search (`Iface.Sub`). |
| `CallSpec.lean` | 291 | `CallSpec`: an interface written as specifications of calls. |
| `Total/Judgment.lean` | 343 | `twp`: the least fixed point of the step, for total correctness. |
| `Closure.lean` | 430 | One step against an interface (`wpStep`), and the closure under bind, weakening and update (`wpClo`). |
| `Judgment.lean` | 813 | ★ The judgment `gwp S d J r g E e Φ`, and `pwp`, its form with a guarded hypothesis. The rules, coinduction among them (`gwp_cofix`). |
| `World.lean` | 382 | Simulation for the judgment, and monotonicity in the domain, the decoder and the interface at once (`gwp_mono_world`). |
| `Call.lean` | 186 | The rule of a call (`CallSpec.Callable`). |
| `Link.lean` | 453 | Linking (`pwp_link`): a client against an interface, with an implementation, is a judgment against the residual interface. |
| `WeakestPre.lean` | 170 | Declares nothing. It imports the files above, and its docstring is the overview of the judgment. |
| `Implements.lean` | 411 | The algebra of implementations (`CallSpec.Impl`, `CallSpec.Implements`). |
| `Licence.lean` | 469 | The licence of a knowledge `G`: the operations of an instance `h` for which `G h` is given (`CallSpec.family`, `CallSpec.Implements.family`). |
| `Compose.lean` | 150 | Declares nothing. Its docstring is the overview of composition. |
| `Adequacy.lean` | 208 | Adequacy inside the logic: judgments are preserved by steps; progress; the postcondition. |
| `Total/Adequacy.lean` | 255 | The same for total correctness. |

### `ProgramLogic/Level/` (5 files, 983 lines)

*core, ranks.* The judgment in the tower.

| File | Lines | What it holds |
|---|---|---|
| `WeakestPre.lean` | 312 | A judgment over a cut fits at the cut (`fits_pwp_bot`). |
| `Adequacy.lean` | 218 | Adequacy in the model: no reachable thread is stuck (`pwp_adequacy`); termination (`twp_total`). |
| `Compose.lean` | 146 | The rules of composition at cuts (`CallSpec.FitsAt`). |
| `Level.lean` | 245 | ★ `pwpAt b J X E e Φ`: the judgment at a level `b`, the form in which specifications are written. Adequacy at a level (`pwpAt_adequacy`). |
| `Licence.lean` | 62 | The licence of a knowledge preserves fitting (`CallSpec.FitsAt.family`). |

### `ProgramLogic/Stored/` (1 file, 108 lines)

*library, knowledge.*

| File | Lines | What it holds |
|---|---|---|
| `Judgment.lean` | 108 | `stored`: what is known for the step of the program. The step is monotone, so it is the judgment (`stored_eq_pwp`). |

### `ProgramLogic/Knowledge/` (4 files, 1222 lines)

*library, knowledge.* Claims about stored code; the rules of a claim by its position, and of a
whole predicate of the knowledge (replacement).

| File | Lines | What it holds |
|---|---|---|
| `Claims.lean` | 497 | ★ `Claims.valid`: a step, then a judgment that may call the claims of the knowledge. What is known (`Claims.known`) is a plain judgment (`Claims.known_pwp`). |
| `ClaimsTotal.lean` | 171 | Claims of total correctness, with a measure (`Claims.tknown_twp`). |
| `Positions.lean` | 202 | The rules of a claim by its position, for any family of claims, with no syntax. A plain weakest precondition (`Claims.plain`, against the empty interface) at every global knowledge, or over a smaller world, gives a known claim (`Claims.known_of_plain`, `Claims.known_of_subWorld`); when the two are equivalent (`Claims.stable_call`); the rules of a positive, negative and mixed position (`Claims.negative_intro`, `Claims.mixed_intro`, `Claims.mixed_elim`). |
| `Replacement.lean` | 352 | Which knowledge may replace another in a predicate of the knowledge `P : (C → PROP) → PROP`, with no syntax, no rank and no program. A polarity gives the positive and the negative claims (`Polarity`, `Polarity.flip`); `P` moves along it (`Moves`) when knowledges related along it (`Polarity.Rel`, under a persistent context) give `P` from `P`; one rule per connective, the left of a wand along the flipped polarity (`Moves.wand`), and one for a predicate of predicates (`Moves.comp`). At a family of claims, withdraw what is known into the plain weakest preconditions at it given a bridge at every negative claim (`Claims.withdraw`), deposit them back given one at every positive claim (`Claims.deposit`), and need no bridge for a predicate of one sign (`Claims.positive`, `Claims.negative`, `Claims.Global.positive`). The rules of `Positions.lean` are its cases at one claim and at a wand between two. A move proves nothing: it needs `P` at the knowledge it moves from, and the bridges are hypotheses. |

### `ProgramLogic/Tokens/` (1 file, 63 lines)

*library, ranks.*

| File | Lines | What it holds |
|---|---|---|
| `Table.lean` | 63 | A table of tokens whose handles implement their calls implements its licence (`CallSpec.Implements.invFam`). |

### `ProgramLogic/Scoped/` (1 file, 249 lines)

*library, common.*

| File | Lines | What it holds |
|---|---|---|
| `Instance.lean` | 249 | The judgment at the monotone predicates over a preorder of scopes (`programGMonPred`). |

### `ProgramLogic/Combined/` (2 files, 231 lines)

*library, combined.* Where claims and stored judgments meet the tower.

| File | Lines | What it holds |
|---|---|---|
| `Claims.lean` | 132 | ★ Claims at a level of the tower: what is known fits, so a claim is stored at the rank that its code opens (`Claims.AtLevel.fits_known`). |
| `Stored.lean` | 99 | The stored judgment over a cut fits at the cut, so an invariant holds it (`fits_storedAt`, `storedAt_floor`). |

### `ProgramLogic/Formula/` (7 files, 1694 lines)

*library, combined.* The formula language, one layer above the combination of the two
foundations: one open language for the contracts of a rank, shared by libraries verified apart.
It is not a third foundation and has no flat realization. Its operations are grouped in
fragments, on the pattern of CRIS (the repository's `NOTICE`), and the connectives and the
handles of invariants are two libraries of fragments among others. Four points carry it; check
them first.

- *The local reduction law* (`Level.reduce`). A level installs one algebra per slot of its
  signature, and a node of an installed fragment reads by that algebra. A library states the
  fragments it needs (`FragmentIn`, `AlgebraIn`) and reasons by the law, never by the table of
  a level, so it is proved once at an abstract signature and linked by instantiation.
- *A code and its `read`* (`Encoded`). The meaning of a code is a field, computed by its
  constructors; `read` is the one obligation, that the formula reads as the meaning at every
  global knowledge. A user works with meanings and does not see the formula.
- *The handle observes the formula* (`handlesAlgebra`). It reads the formula of its child and
  ignores its meaning, so its meaning does not depend on the knowledge (`Encoded.eval_inv`,
  `Encoded.moves_inv`), and a child under it is not rewritten by its meaning
  (`Examples/ProgramLogic/Formula/NoRewriteUnderHandle.lean`).
- *Replacement is outside the syntax.* Which knowledge may replace another is a judgment on the
  meaning (`Moves`, `ProgramLogic/Knowledge/Replacement.lean`), applied to codes by one rule per
  constructor. It does not walk into the postcondition of a call leaf.

| File | Lines | What it holds |
|---|---|---|
| `Formula.lean` | 372 | Fragments and signatures (`Fragment`, `Signature`, `FragmentIn`, `Form.put`); formulas with native leaves, call leaves and nodes, and claims (`Form`, `Claim`). A level: an algebra per slot, the masks and the other ranks (`Algebra`, `Level`). The reading fits at `Rank.succ r` (`Level.eval`, `Level.fits_eval`); an installed algebra reads its nodes (`AlgebraIn`, `Level.reduce`). What is known and a global knowledge (`Level.known`, `Level.Global`); at a global knowledge a call leaf reads as the claim (`Level.read_call`); a known claim runs (`Level.run`, `Level.wp`); a level above extends the world of a level below (`Level.subWorld`). |
| `Code.lean` | 173 | Codes: a formula, its meaning as a function of the knowledge, and its reading as the meaning at every global knowledge (`Encoded`, with `form`, `pred`, `read`). A native leaf, a call leaf, a node of an installed fragment, a code with its meaning stated (`Encoded.native`, `Encoded.call`, `Encoded.node`, `Encoded.stated`); the claim of a family of codes, and its run (`Encoded.claim`, `Encoded.execute`). |
| `Logic.lean` | 265 | The connectives as one fragment over binder codes (`logic`, `logicAlgebra`), installed at a level by `Connectives L El`. Their codes, each with its meaning by `rfl` (`Encoded.fact`, `Encoded.sep`, `Encoded.wand`, `Encoded.disj`, `Encoded.box`, `Encoded.forall`, `Encoded.exists`); derived codes (`Encoded.bigSep`, `Encoded.nested`, `Encoded.lateChoice`, `Encoded.cell`). |
| `Binders.lean` | 141 | Open binder codes for the quantifiers: any type of data, the types of data, the carrier, functions, lists, and the type constructors that a development adds (`TyOps`, `Ty`, `Ty.El`). Quantifiers over a type of data, with the meanings `∃ x : V, …` and `∀ x : V, …` (`Encoded.existsData`, `Encoded.forallData`). |
| `Invariants.lean` | 215 | The invariant of a formula, opened and allocated at every level and every knowledge (`Level.inv_acc`, `Level.inv_alloc`, `Level.inv_alloc_self`), and of a code, with its meaning as the body (`Encoded.handle`, `Encoded.inv_acc`, `Encoded.inv_alloc`). The fragment of the handles, whose algebra observes the formula of the child (`handles`, `handlesAlgebra`, `Handles L`, `Encoded.inv`, `Encoded.eval_inv`). The level made from the algebras of a signature (`MaskAt`, `Level.ground`). |
| `Import.lean` | 219 | A level above a level (`Level.Above`) imports the world of what is known below: the lower claim above (`Level.promote`); a plain weakest precondition at what is known, or a known claim, below is a known claim above (`Level.Above.import_plain`, `Level.Above.import_known`), which runs (`Level.Above.run`). The level above a level, made from algebras in one line (`Level.above`, `Level.above_above`). |
| `Replacement.lean` | 309 | Replacement for codes: the meaning of each constructor moves along a polarity where its children do, a call leaf where its claim is positive (`Encoded.moves_wand`, `Encoded.moves_call`, …), the handle along every polarity, whatever its child (`Encoded.moves_inv`); then the reading moves between global knowledges (`Encoded.move_read`). The plain weakest precondition at what is known (`Level.plainWp`); withdraw and deposit the meaning of a code with bridges (`Level.withdraw`, `Level.deposit`; under a persistent context, `Level.rel_withdraw`, `Level.rel_deposit`), and with none for a code of one sign (`Level.positive`, `Level.negative`). |

## 3. HeapLang

The instance. The theory above imports nothing of it.

### `HeapLang/` (10 files, 1592 lines)

*instance, ranks.*

| File | Lines | What it holds |
|---|---|---|
| `Basic.lean` | 71 | The logic at the HeapLang of Iris-Lean: the state interpretation and the notation. |
| `Laws.lean` | 465 | The laws of the heap operations and of `fork`. |
| `Reshape.lean` | 309 | Evaluation contexts by instance search. |
| `Exec.lean` | 73 | Concrete executions, for the examples that run a program. |
| `Total.lean` | 123 | The laws of the total judgment. |
| `Tactics.lean` | 241 | The tactics of the examples. |
| `HeapLang.lean` | 49 | Declares nothing: it imports the six files above. |
| `Adequacy.lean` | 128 | Adequacy of HeapLang programs from the empty heap (`pwpAt_adequacy_heap`, `twp_total_heap`). |
| `TokensAdequacy.lean` | 105 | The same with registries of tokens (`pwpAt_adequacy_tokFree`). |
| `Scoped.lean` | 28 | HeapLang at the logic of scopes (`liftsProgramG_heapLang`). |

## 4. The examples

`Examples/` (117 files) is three fifths of the package. Each file tests one mechanism, and a
closed program ends in a theorem of safety or termination. Start with the two directories
`Foundations/`, which show each foundation alone and then the two together. The examples of
`Examples/Model/` reach no language. The formula language is tested in
`Examples/ProgramLogic/Formula/` and used by libraries verified apart in
`Examples/ProgramLogic/Modules/`.

### `Examples/Model/Basics/` (2 files, 151 lines)

| File | Lines | What it shows |
|---|---|---|
| `ProofMode.lean` | 90 | The proof mode of Iris-Lean at `Pred M`. |
| `NegativeFixpoint.lean` | 61 | No proposition is a wand from itself (`no_negative_fixpoint`). |

### `Examples/Model/Foundations/` (2 files, 103 lines)

| File | Lines | What it shows |
|---|---|---|
| `Storage.lean` | 54 | ★ Stratification alone. A rank stores exactly what fits at it, and the receipt of a save is stored one rank up (`receipt_rank`, `save_twice`). |
| `TwoClaims.lean` | 49 | ★ Knowledge alone. Two claims with no exact solution: one is known, the other is not (`first_known`, `second_not_known`, `no_solution`). |

### `Examples/Model/Order/` (1 file, 202 lines)

| File | Lines | What it shows |
|---|---|---|
| `MixedFixpoint.lean` | 202 | A fixed point that is inductive in its steps and coinductive at named points (`mixedFix`). A note: no library imports it. |

### `Examples/Model/Ghost/` (4 files, 814 lines)

| File | Lines | What it shows |
|---|---|---|
| `Worlds.lean` | 161 | Worlds as products of components. A saved proposition is put in an invariant one rank up. |
| `BaseNames.lean` | 120 | Named first-order ghost state in the base (`BaseNames.tok_alloc`). |
| `Saved.lean` | 475 | Saved propositions and predicates in use: exact agreement, the discipline of ranks, mutable higher-order state. |
| `SavedSelf.lean` | 58 | A saved proposition about the cell that saves it, held by a name (`SavedSelf.exists_savedProp_self`). |

### `Examples/Model/Knowledge/` (2 files, 1001 lines)

| File | Lines | What it shows |
|---|---|---|
| `StoredUpdate.lean` | 420 | Both foundations, with no program: a masked update stored in an invariant of the rank that it opens (`StoredUpdate.fits_update`, `StoredUpdate.main_adequate`). |
| `MeasuredUpdate.lean` | 581 | The same with a measure: a stored update whose proof runs the stored update below it. |

### `Examples/Model/Labels/` (4 files, 1754 lines)

| File | Lines | What it shows |
|---|---|---|
| `Calculations.lean` | 331 | Calculations on lattices of sets, for the note on positive recursion. |
| `WorldUpdate.lean` | 230 | An update relative to a world is neither monotone nor antitone in the world. |
| `Lookup.lean` | 805 | Quantification over the labels of one rank, as a block. Its least and greatest solutions differ. |
| `LabelSum.lean` | 388 | Two libraries of names at one decoder, by a sum of signatures and of blocks. |

### `Examples/Model/Contracts/` (7 files, 3435 lines)

| File | Lines | What it shows |
|---|---|---|
| `RelationalTests.lean` | 910 | The order theory of anchored fixed points, with its counterexamples. |
| `PositiveCone.lean` | 372 | An anchored fixed point outside program logic (`anchored_nonneg`). |
| `Continuation.lean` | 535 | A continuation contract that is its own contextual weakest precondition (`valid_eq_cwp`). |
| `Switch/ReflectionRegistry.lean` | 226 | The registry of the switch example: certificates of handlers. |
| `Switch/Hart.lean` | 430 | One hart, between a process and the scheduler (`healthy_safe`). |
| `Switch/Instance.lean` | 825 | A resumption wand stored across a context switch. |
| `Switch/FixedHandler.lean` | 137 | A fixed installed handler: where the positive result stops (`dormant_safe`). |

### `Examples/Model/Tokens/` (1 file, 98 lines)

| File | Lines | What it shows |
|---|---|---|
| `NoUniversalTable.lean` | 98 | No table of propositions of a level contains them all (`exists_not_entry`). |

### `Examples/ProgramLogic/Basics/` (4 files, 1005 lines)

| File | Lines | What it shows |
|---|---|---|
| `Nested.lean` | 351 | Nested invariants, and a weakest precondition inside an invariant, at natural and at ordinal ranks. |
| `OrdinalHeap.lean` | 159 | A HeapLang program at ordinal ranks, closed by adequacy (`counterProg_safe`). |
| `HeapLangBasic.lean` | 210 | Small programs: the rules and the tactics in use. |
| `InvNotCovariant.lean` | 285 | An invariant of `P` is not an invariant of a weaker `Q` (`not_invCovariant`). |

### `Examples/ProgramLogic/Foundations/` (4 files, 630 lines)

| File | Lines | What it shows |
|---|---|---|
| `Callback.lean` | 222 | ★ Knowledge alone. A callback that stores itself and runs the previous occupant, proved once against an interface (`Layout.Realizes`, `Realizes.exchange_task`, `Realizes.demo_closed`). |
| `CallbackFlat.lean` | 100 | ★ That proof closed on the flat world, with no rank anywhere (`CallbackFlat.realizes`, `CallbackFlat.demo_safe`). |
| `CallbackTower.lean` | 219 | ★ Both foundations. The same proof on the tower (`CallbackTower.demo_safe`), then a client that keeps a private proposition next to a task one rank up (`CallbackTower.outer_run`). |
| `CallbackDecoder.lean` | 89 | ★ At rank `0` a decoder with no floor selects the same tasks (`CallbackDecoder.same_tasks`, by `same_on_support`). |

### `Examples/ProgramLogic/Library/` (8 files, 4005 lines)

| File | Lines | What it shows |
|---|---|---|
| `TaskQueueCode.lean` | 166 | The code of Lantana's task queue, and the setting of the examples, at ranks in any universe (the naturals, or the ordinals of the formula examples). |
| `Lock.lean` | 793 | A spin lock as a library: its interface, its implementation, a linked client (`client_safe`). The smallest complete example of linking. `acquire` and `release` are proved once for every accessor of the lock (`Lock.Access`): its invariant (`Access.of_invP`), or the invariant of a name that a decoder reads as the body of the lock (`Access.of_invU`). |
| `LockedQueue.lean` | 377 | A queue on the lock. An element cannot own the handle of its queue (`not_fits_isQueue`). |
| `TaskQueue.lean` | 900 | The task queue, whose tasks put tasks into it, as an interface (`queue_implements`, `queue_link`). |
| `TaskQueueClient.lean` | 499 | A reentrant task, by induction and by coinduction, and the closed program (`main_safe`). |
| `TaskQueueKnown.lean` | 460 | The task queue whose tasks are known claims, for any family of claims with a layout. A task owns the handle of its own queue (`Layout.forever`, `Layout.counter`), and the main program is safe (`main_safe`). |
| `WithLock.lean` | 477 | `withLock l f` runs a callback of the client between two pieces of library code. |
| `ModifyOnWithLock.lean` | 333 | A library on `withLock` whose wrapper runs its client's code (`modify_safe`). |

### `Examples/ProgramLogic/Compose/` (4 files, 1154 lines)

| File | Lines | What it shows |
|---|---|---|
| `TaskQueueLock.lean` | 455 | A task queue and a lock in one program, linked in two ways (`main3_safe`). |
| `TaskQueueWorlds.lean` | 345 | An open specification moved to a larger world (`main4_safe`). |
| `TaskQueueWithLock.lean` | 303 | A queue whose tasks run callbacks under a lock (`main5_safe`). |
| `MixedFixpoint.lean` | 51 | The mixed fixed point at the step of a program (`fits_mixedFix_wpPre`). A note. |

### `Examples/ProgramLogic/Knowledge/` (4 files, 1960 lines)

| File | Lines | What it shows |
|---|---|---|
| `StoredTask.lean` | 501 | A task stored in the invariant that it opens: Landin's knot (`knot_isTask`, `main_safe`). |
| `StoredTaskTotal.lean` | 369 | The same for total correctness, with a measure (`mainT_total`). |
| `KnotFactorial.lean` | 551 | Claims with an argument and a result: the knot computes the factorial and terminates (`main_result`, `main_total`). |
| `TwoLevels.lean` | 539 | Two levels of claims: the lower one is closed first and used exactly (`main2_safe`). |

### `Examples/ProgramLogic/Formula/` (15 files, 2816 lines)

The formula language at one HeapLang world, where every contract is a code; a client proved once
at an abstract signature and linked at a second assembly; replacement at work; then the limits,
and the import of a library with a private invariant by the level above.

| File | Lines | What it shows |
|---|---|---|
| `World.lean` | 158 | The HeapLang world of the formula examples: the ordinal ranks, a signature of two fragments (the handles, and the connectives over `Ty TyOps.none`), the level of the rank `0` made from their algebras (`level`, by `Level.ground`), what is known and the weakest precondition at it (`known`, `wp`), and the codes of a points-to and of a cell (`pt`, `makeCell`). |
| `Client.lean` | 230 | The callback that stores itself, proved once at every level of the rank `0` over any signature with the connectives (`Connectives L Ty.El`), by the local reduction law: a known task from the handle of its cell (`exchange_known`), and the program safe from the empty heap (`exchange_safe`). `Safe` mentions no syntax, knowledge or world. |
| `Cells.lean` | 235 | The client at the level of the world, one line each (`exchange_known`, `exchange_safe`); Landin's factorial through the same code of a cell, known at every argument from the handle (`factorial_known`), its cell allocated from a body that uses its own handle (`install_fact`), and the result `120` (`factorial_result`). |
| `Nested.lean` | 122 | A claim in the postcondition of a claim, as a call leaf: the outer claim runs with the known inner claim as its postcondition (`outer_run`), which runs after the first call returns; `(returner #()) #()` returns `#42` (`twice_result`). |
| `Positions.lean` | 153 | The rules of positions at work: a wrapper of a callback, proved once through claims (a mixed position, `wrapper_known`) and once through weakest preconditions at what is known (`wrapper_wp`); the code of a wand between two claims (`wandCode`), deposited into an invariant (`deposit`). |
| `Slot.lean` | 155 | A slot deposited into an invariant and withdrawn once by an atomic exchange, holding the wand between claims of the wrapper or the cell itself (`take_wand`, `take_cell`). |
| `Decorator.lean` | 285 | Replacement at a contract with a negative input and a returned call: it moves along the polarity with the outputs positive and the inputs negative (`moves_contract`); withdraw and deposit with bridges (`withdraw_wp`, `deposit_wp`); withdraw with a known input and no bridge (`withdraw_known_input`); the returned call runs by a second step (`withdraw_run`); `decorate` satisfies the contract (`contract_decorate`). |
| `CellList.lean` | 102 | A code by recursion on a list of cells: its equations by computation (`cells_nil`, `cells_cons`) and its reading (`cells_read`); every claim is positive (`moves_cells`), so it is withdrawn with no bridge (`withdraw_cells`) and is monotone from what is known to every global knowledge (`cells_global`). |
| `Link.lean` | 262 | Linking is instantiation: the client of `Client.lean` at a second assembly of three fragments, one a third party's conjunction (`conjunction`, `conjunctionAlgebra`, `Conjunction`, `Encoded.and`), with the binder codes extended by `Option` (`optionOps`). The closed theorem by instantiation (`safety`); the three fragments in one formula, read at a global knowledge (`read_handleAndClaim`). No theorem relates the two worlds. |
| `PlainNotKnown.lean` | 258 | A limit. For a load, the plain weakest precondition at what is known does not give the known claim (`not_known_of_plain`), so neither negative elimination nor mixed introduction holds from plain weakest preconditions (`not_negative_elim_plain`, `not_mixed_intro_plain`); the top knowledge separates the two. |
| `PlainNotKnownCall.lean` | 215 | The same refutation for an application of a value with a native postcondition (`not_known_of_plain_call`). Applications of values with the postcondition `True` stay open. |
| `NoSameRankImport.lean` | 127 | No import within one rank: the world at the top knowledge does not extend the world at what is known (`not_subWorld_top`), and their decoders disagree at rank `0` (`not_decAgree_top`). |
| `PrivateReader.lean` | 113 | A third party's library at any ranks, with a private invariant of the least rank, whose reader returns `#42` at every decoder (`read`). It does not import the formula language. |
| `ImportReader.lean` | 228 | The reader imported once by the level of the rank `1` above (`level1`, by `Level.above`; `Level.Above.import_plain`), saved in a cell there, loaded and called (`call_saved`); the program returns `#42` from the empty heap (`main_result`). |
| `NoRewriteUnderHandle.lean` | 173 | A limit. Two formulas that read alike at every knowledge have distinct registry tags (`equal_reading_distinct_tags`), so a child under a handle is not replaced by a formula with the same meaning. The handle of a code whose reading changes with the knowledge reads alike at every knowledge (`eval_inv_wandCode`), and its allocation owes the meaning of the child (`wandCode_inv_alloc`). |

### `Examples/ProgramLogic/Modules/` (19 files, 1910 lines)

A task queue, its clients and the authors of its callbacks, verified apart: a client sees
plain weakest preconditions, an author of a callback a registration rule, and neither sees a
knowledge. Every module uses exactly the foundation that `scripts/check-layers.py` lists for it
(R6). The contracts, the registration rule, the facade, the application, the bodies, the
providers and the relay pair use *neither*: they import the contracts, and these only the
tactics of HeapLang. The mailbox uses *ranks*. The queue by knowledge, its registration rule and
its links use *both*.

| File | Lines | What it shows |
|---|---|---|
| `Contracts.lean` | 159 | The public contracts, over an abstract weakest precondition, queue handle and task predicate: the queue (`Start`, `Send`, `Poll`, `Call`), the jobs (`Pump`, `Counter`, `Adapter`) and the facade `Jobs`; the plain weakest precondition of the package as an instance (`plainWp`). |
| `Registration.lean` | 108 | The rule that makes a callback a task when its body is safe at every instance of the program logic (`Registration`); its indexed form, for callbacks that need each other (`GroupRegistration`); the limit of the rule, a body that opens its own invariant. |
| `Facade.lean` | 65 | `Send` and the three providers give `Jobs` (`packageJobs`), by entailments alone. |
| `Application.lean` | 86 | The ordinary client returns `#37` from `Start`, `Jobs` and `Poll` alone (`application_wp`). |
| `PumpBody.lean` | 56 | The body of the pump, safe from `Poll` alone (`twiceBody_wp`). |
| `CounterBody.lean` | 77 | The body of the counter, which puts itself back, safe from `Send` alone (`repeatIncBody_wp`). |
| `AdapterBody.lean` | 53 | The body of the adapter, which calls code that it does not know, safe from `Call` alone (`throughBody_wp`). |
| `Providers.lean` | 58 | The pump, the counter and the adapter made tasks by registration, each with the proof of its body (`registerPump`, `registerCounter`, `registerAdapter`). |
| `BatchBody.lean` | 76 | The body of a callback that is a client of the jobs: it schedules a counter and a pump through `Jobs` (`batchBody_wp`). |
| `BatchProvider.lean` | 53 | That callback made a task by registration. `Send` is contravariant in its tasks (`importSend`), so the providers already made serve inside the instance (`registerBatch`). |
| `Relay.lean` | 134 | Two callbacks that hand a cell back and forth through the queue, each proved assuming that the other is a task (`leftBody_wp`, `rightBody_wp`). |
| `RelayPair.lean` | 85 | The two made tasks together by one use of the indexed rule (`ready`), and launched by an ordinary weakest precondition (`schedule`). |
| `Mailbox.lean` | 248 | A second backend, with ranks and no knowledge: one mailbox cell per queue, whose tasks are a closed grammar of jobs; `Start`, `Send` and the three providers (`start`, `send`, `pump`, `counter`, `adapter`). |
| `MailboxRun.lean` | 131 | `Poll` and `Call` of the mailbox, by induction on the job and coinduction of the weakest precondition (`poll`, `call`). |
| `MailboxLink.lean` | 40 | The same proofs of the facade and of the application, linked on the mailbox (`application_safe`). |
| `MailboxLimit.lean` | 87 | The mailbox admits no registration: it rejects the safe callback `skip` (`skip_unprovable`, `no_registration`). |
| `Queue.lean` | 207 | The queue by knowledge on the formula world. Its tasks are known claims, the body of the invariant of a queue is a code made from the library (`elementCode`, `contentCode`, `bodyCode`; `layout`), and the contracts hold at the weakest precondition at what is known (`send`, `poll`, `call`, `start`). |
| `QueueRegistration.lean` | 75 | The indexed registration rule for the queue by knowledge, by the coinduction of what is known (`groupRegistration`), and the single rule (`registration`). |
| `QueueLink.lean` | 112 | The links on the queue by knowledge: the same client proof (`application_safe`); the batch, the relay pair, and a callback that opens its own invariant, put in by `Send` (`scheduleBatch`, `relay`, `scheduleExchange`). |

### `Examples/ProgramLogic/Stored/` (2 files, 1696 lines)

| File | Lines | What it shows |
|---|---|---|
| `StoredCodeFloor.lean` | 1020 | Nested triples and one-shot tasks, as floors of judgments (`mainA_safe`, `mainB_safe`). |
| `TaskQueueFloor.lean` | 676 | The task queue storing floors (`main_safeF`). |

### `Examples/ProgramLogic/Labels/` (2 files, 1011 lines)

| File | Lines | What it shows |
|---|---|---|
| `SameInvariantWP.lean` | 424 | A weakest precondition stored in the invariant that it mentions, as the solution of a block (`wspec_iff`). |
| `NodeInvariants.lean` | 587 | Recursive data protected by invariants at one rank; Landin's knot with labels (`knot_safe`). |

### `Examples/ProgramLogic/Contracts/` (2 files, 1559 lines)

| File | Lines | What it shows |
|---|---|---|
| `ContinuationInvariant.lean` | 698 | The continuation contract, in the invariant that it can open (`relayPar_safe`). |
| `SlotContract.lean` | 861 | The weakest precondition of a continuation, stored in the slot that it resumes through (`client_safe`). |

### `Examples/ProgramLogic/Static/` (6 files, 2976 lines)

| File | Lines | What it shows |
|---|---|---|
| `TaskQueueStatic.lean` | 564 | The task queue as a static library (`queueLib_implements`). |
| `TaskQueueStaticClient.lean` | 385 | Its clients: queues created at run time (`main_static_safe`). |
| `TaskQueueCompose.lean` | 263 | Two queues whose tasks call each other (`main2_safe`). |
| `LockStatic.lean` | 723 | The lock as a static library (`lockLib_implements`). |
| `TaskQueueLockStatic.lean` | 362 | Both static libraries in one program (`main3S_safe`). |
| `LockHandle.lean` | 679 | Handles of locks, indexed by the protected proposition (`mainSlot_safe`). |

### `Examples/ProgramLogic/Tokens/` (10 files, 4061 lines)

| File | Lines | What it shows |
|---|---|---|
| `ClosuresSpec.lean` | 784 | A table of functions: its interface and the rules of its clients. |
| `Closures.lean` | 710 | Its implementation and linking (`fn_implements`, `fn_link`). |
| `ClosuresClient.lean` | 415 | Clients: recursion, Landin's knot, counters (`knot_safe`, `counters_safe`). |
| `OneShot.lean` | 447 | A queue of one-shot tasks, which own what they run (`mainO_safe`). |
| `TokenQueue.lean` | 288 | A queue of code tokens: no judgment in a resource. |
| `TokenQueueClient.lean` | 359 | A client: one table, one link (`mainT_safe`). |
| `TokenQueueTwo.lean` | 221 | Two token queues whose tasks put into each other (`mainTwo_safe`). |
| `SavedFn.lean` | 254 | Functions with their own specification, by saved predicates (`isFn`). |
| `TokenQueueSaved.lean` | 335 | The token queue at that table (`mainS_safe`). |
| `Submit.lean` | 248 | A library above the token queue, generic in the specification of its client (`mainSub_safe`). |

### `Examples/ProgramLogic/Scoped/` (1 file, 1060 lines)

| File | Lines | What it shows |
|---|---|---|
| `LockScoped.lean` | 1060 | Locks created at run time and known in a scope (`mainFork_safe`). |

### `Examples/ProgramLogic/Kernel/` (13 files, 6385 lines)

| File | Lines | What it shows |
|---|---|---|
| `Machine.lean` | 403 | The machine: harts, registers, memory, a timer interrupt, a context switch. |
| `Rules.lean` | 919 | Its proof rules (`gwp_hstep`). |
| `Smoke.lean` | 331 | Smoke tests (`count_safe`, `trap_safe`). |
| `Store.lean` | 737 | The context store and its interface (`swtchSpec`). |
| `SwtchRoutine.lean` | 137 | The switch as a routine. |
| `Sched.lean` | 710 | A scheduler for two harts and two processes (`yield_spec`). |
| `Boot.lean` | 247 | What the kernels share: contexts, boot, the closed world. |
| `Coop.lean` | 418 | A cooperative kernel (`coop_safe`). |
| `CoopRoutine.lean` | 72 | The same with the switch as a routine (`coopRoutine_safe`). |
| `Preempt.lean` | 893 | A preemptive kernel (`preempt_safe`). |
| `Fork.lean` | 369 | A kernel that creates a process at run time (`fork_safe`). |
| `LockSched.lean` | 708 | The lock `p->lock` of xv6, held across the switch: the scheduler. |
| `LockKernel.lean` | 441 | The kernel with that lock (`lock_safe`). |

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
- Formulas for the claims of total correctness. The claims of a level of the formula language are
  of partial correctness.
- The examples of claims on the formula language. `StoredTask`, `KnotFactorial`, `TwoLevels` and
  the callbacks of `Foundations/` keep their own signatures and decoders;
  `Examples/ProgramLogic/Formula/Client.lean` and `Cells.lean` prove two of them again on codes.
- A rule that makes the plain weakest precondition at what is known a known claim. It is false in
  general (`Examples/ProgramLogic/Formula/PlainNotKnown.lean`), and whether it holds for every
  application of a value with the postcondition `True` is open.
- Rewriting under an operation that observes the formulas of its children, such as the handle:
  formulas with the same meaning are not interchangeable there
  (`Examples/ProgramLogic/Formula/NoRewriteUnderHandle.lean`).
- A relation between the worlds of two signatures. A library is linked at a world by
  instantiation (`Examples/ProgramLogic/Formula/Link.lean`), and no theorem moves the names of
  one world into another.

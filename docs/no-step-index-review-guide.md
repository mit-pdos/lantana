# Review guide: the package without step-indexing

Every Lean file of `no-step-index/` (library `NoStepIndex`) once, bottom-up: a file is listed
after every file it imports, so a reviewer who takes the files in this order meets only what is
already read. A row gives the file, its length and, in at most two sentences, what the file is
for; the module docstring at the top of the file gives the full account and names its statements.

Read `no-step-index/README.md` first, then `docs/two-foundations.md`, the design, whose §7 is the
glossary; `docs/consistent-knowledge.md` gives the knowledge foundation in full.

- **Order.** The core, then the examples. In the core: the model, the program logic, the
  libraries `Lib/`, the instance `HeapLang/`, each from the directories that use neither
  foundation through ranks and knowledge to their combination and the formula layer, and last
  the root `Core.lean`; a directory imports only directories listed before it. Among the
  examples, three directories import one another: two of them have a second heading,
  "continued", with the file that needs what is listed between. `scripts/check-guide.py` checks
  the order against the imports.
- **Foundations.** Under each heading of the core, the foundation of the directory, which
  `scripts/check-layers.py` checks (R6): *common* (neither), *ranks*, *knowledge* or *combined*.
  Each module of the two `Foundations/` directories, of `Examples/ProgramLogic/Modules/` and of
  `Examples/ProgramLogic/QueueLibrary/` has its own, in its row or in the introduction of its
  directory.
- **The mark ★.** The files marked ★ carry the design: the definitions and rules of each
  foundation, the weakest precondition with its call specifications and their closing, claims,
  where the foundations meet, the formulas, theories and codes of the formula layer and the
  library of the calls, adequacy from the empty heap, and the seven examples of the two
  `Foundations/` directories. The others are libraries on them and tests. A reviewer with little
  time reads the marked files, in this order or in the order of `docs/two-foundations.md` §6.
- **Rows.** Paths are relative to `no-step-index/NoStepIndex/`, and a row's to its directory.
  Names drop `NoStepIndex.`, and `Formula.` in the formula layer; a declaration of an example is
  named with its directory and file (`Knowledge.StoredTask.main_safe`). For each file, read the
  module docstring, then the statements it names.

| Part | Files | Lines |
|---|---|---|
| the core | 82 | 13850 |
| the examples | 75 | 10649 |
| marked ★ | 29 | 5943 |

## How to check

From `no-step-index/`, `scripts/check-all.sh` builds the package and runs the checks below; it
ends with `all checks passed`.

| Step | What it establishes |
|---|---|
| `lake build` | everything compiles, with no warning and no `sorry`, so with no finding of the linters that `lakefile.toml` switches on |
| `scripts/check-layers.py` | the layering, the foundation of each directory and of each listed module (R6), the two root files (R7), and the module form of every file (R8) |
| `scripts/check-citations.py` | the declarations and the paths cited in the comments, in the README, in the two documents and in this guide exist |
| `scripts/check-guide.py` | this guide lists every file once, after the files it imports, with its length (`--fix` rewrites the numbers) |
| `scripts/LintAll.lean` | Batteries' linters: six findings, all intended: an instance argument `HasRank P r` that only fixes a rank (`invP`, `Ghost.Saved.AuthPtr.mpropAuth`, `Ghost.Saved.AuthPtr.mprop`), and an installation of the calls or of the stored updates (`Formula.Calls`, `Formula.Updates`) that only fixes the mask map and the ambient call specification (`Formula.Theory.wpAt`, `Formula.Theory.fupdAt`, `Formula.Theory.knownRuns`) |
| `scripts/Axioms.lean` | no axiom is declared, and no declaration of the package depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`; it counts the 35 closed theorems (a name that contains `safe`, `adequacy` or `soundness`) and the 76 main theorems (`mainTheorems`, the list of the README) |
| `scripts/naming-lint.sh` | the names follow the conventions, but for the findings of `scripts/naming-allow.txt`, each with its reason, and no declaration name contains a part of `scripts/naming-dropped.txt`, a word the terminology does not use |

## 1. The model

`Model/` is the logic, the tower, ghost state, invariants, knowledge, where knowledge meets the
tower, and the formula layer above them, with no notion of a program.

### `Prelude/` (1 file, 86 lines)

*common.* What the package needs of Iris-Lean's types and Iris-Lean does not have.

| File | Lines | What it is for |
|---|---|---|
| `Iris.lean` | 86 | Facts about Iris-Lean's types that Iris-Lean does not have, stated in its namespaces. They are the laws of a singleton of the finite maps of ghost names (`GenMap.singleton_valid_iff`, `GenMap.singleton_update`), the order of an equality, a big separating conjunction split by a filter, and an existential introduced under a basic update. |

### `Model/Order/` (2 files, 663 lines)

*common.* Complete lattices and their fixed points, and parameterized coinduction up to a
closure, with simulation and the closing theorem.

| File | Lines | What it is for |
|---|---|---|
| `Lattice.lean` | 280 | Complete lattices, monotone maps and Knaster–Tarski (`Lattice.lfp`, `Lattice.gfp`, `Lattice.gfp_coind`). Families of propositions form one under pointwise entailment, which the proof mode reads as entailment, and a family has an image along a map of its index (`Lattice.image_le_iff`). |
| `GPaco.lean` | 383 | ★ Generalized parameterized coinduction (`Lattice.gpaco`): a greatest fixed point with one hypothesis usable at once and one after a step, up to a closure. Its closing theorem `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le` asks no compatibility of the closure. |

### `Model/Logic/` (3 files, 646 lines)

*common.* The base logic, with no step index, and ownership through a component.

| File | Lines | What it is for |
|---|---|---|
| `Pred.lean` | 215 | Upward-closed predicates on a unital resource algebra, true only at valid elements, with the connectives, the basic update and ownership (`Pred`, `Pred.ownM`). Later files reason through one characterization per connective (`Pred.sep_holds`). |
| `BI.lean` | 179 | The predicates form a separation logic with a basic update (`Pred.instBI`), so the proof mode of Iris-Lean applies. It is sound: a valid pure proposition is true, also under a basic update, and false is not valid (`Pred.consistency`). |
| `Own.lean` | 252 | Components, algebras contained in another through an injection, with ownership through one and under a ghost name (`Component`, `ownOf`, `ownNamed`). The laws of ownership through a component are proved once, for every component. |

### `Model/Inv/` (9 files, 1127 lines)

*common.* Invariants over an abstract registry, with no rank. Its model in the core is the tower
(`Model/InvTower/`); the examples add a flat world (`Examples/Model/Inv/Flat.lean`).

| File | Lines | What it is for |
|---|---|---|
| `NSet.lean` | 95 | Sets of names as predicates, with the operations and laws by which masks and domains split and join (`NSet`). The freshness hypothesis of allocation is Iris-Lean's `PredInfinite`. |
| `Registry.lean` | 57 | The registry interface that invariants are written against: its atoms, the labels a name admits, and ten laws (`Registry`). A label is raw data, read by a decoder that is a parameter of world satisfaction and never of the registry. |
| `Cell.lean` | 81 | The resource of one invariant name: a one-shot label, a disabled and an enabled token (`Cell`). Its laws are all the registry needs, such as agreement of tags (`Cell.tag_agree`) and the update of a fresh cell to a tag. |
| `Cells.lean` | 112 | The cells of a registry, one for every name, shared by the flat world and the tower (`Cells`). The enabled tokens of a mask and the unregistered cells of a domain have the laws the registry asks (`Cells.en`, `Cells.pend`). |
| `WSat.lean` | 217 | World satisfaction over a domain at a decoder: each registered name is closed with its body or open (`wsat`). Opening yields the body with no later (`tag_open`), and only the labels its names admit are read (`wsat_congr_on`). |
| `FUpd.lean` | 289 | The masked update over a domain at a decoder, with the laws of Iris's fancy update and no except-zero (`fupd`). It extends to a disjoint larger domain and reads the decoder only at labels the domain admits (`fupd_lift`, `fupd_congr_on`). |
| `Invariants.lean` | 137 | Invariants over a registry: a name of a namespace registered with a label, whose body is what the decoder reads (`inv`). The label may depend on the fresh name, and opening yields the body itself (`inv_alloc_dep`, `inv_acc`). |
| `Soundness.lean` | 68 | The model half of adequacy, for any registry: a pure proposition under a masked update from the full mask is true (`fupd_soundness_of_holds`). Its premise `Initial` asks that the proposition hold in some world with the registry at its start. |
| `FUpdLe.lean` | 71 | Extension of a domain and a decoder: a larger domain whose masked updates include those of the smaller (`FUpdLe`). A decoder that agrees on the labels the smaller domain admits gives one (`FUpdLe.of_subset_decAgree`). |

### `Model/Tower/` (6 files, 1044 lines)

*ranks.* The stratified world, its propositions, the storage test and rank inference
(`docs/two-foundations.md`, "The first foundation: stratification").

| File | Lines | What it is for |
|---|---|---|
| `Rank.lean` | 80 | Ranks: a well-founded linear order with binary maxima, a successor above every rank and a least rank (`Rank`), on the order classes of core Lean. The ordinals are an instance, and the examples add the natural numbers. |
| `World.lean` | 325 | ★ The tower by well-founded recursion on the rank: upward-closed predicates on valid resources below a rank, and the world, a base with ghost state at every rank (`Carrier`, `World`). The storage test rests on the laws of projecting, sectioning and gluing worlds. |
| `Fits.lean` | 316 | ★ The one type of propositions, with no rank (`IProp`), and the storage test: a proposition fits at a rank when it observes only the world below it (`Fits`). What fits is exactly the lift of a unique carrier predicate (`fits_iff_exists_lift`, `lift_inj`), and fitting is closed under every connective. |
| `HasRank.lean` | 200 | Rank inference: a rank at which a proposition fits, an upper bound found by instance search, one instance per connective and atom (`HasRank`). Ranks are computed and compared through `RankEq` and `RankLe`. |
| `Floor.lean` | 56 | The floor at a rank, the greatest proposition below a given one that fits there, the identity exactly on what fits (`floor`, `fits_iff_floor_eq`). It characterises fitting and states limits, and is not an operation of proofs. |
| `FitsFix.lean` | 67 | Fixed points of a monotone operator that preserves fitting at a rank fit there (`fits_gfp`, `fits_lfp`). The program logic uses the form relative to a set of indices, as only some masks and postconditions fit (`fits_gfp_on`). |

### `Model/Ghost/` (5 files, 684 lines)

*ranks.* Ghost state in the tower: its two components, the base and the ghost state of a rank,
ghost names in them, families of labels and saved propositions. Every ownership is `ownOf` at a
component, with the laws of `Model/Logic/Own.lean`; what is proved here is where each fits.

| File | Lines | What it is for |
|---|---|---|
| `In.lean` | 172 | The ghost state of a rank as a component of the world (`Component.point`), and libraries of ghost state found in the world by instance search (`GhostIn`). Ownership at a rank fits above it and not at it (`not_fits_ownIn`). |
| `Base.lean` | 64 | First-order ghost state: the base as a component of the world, with ownership of the base and of a component of it (`Component.base`, `ownBaseIn`). It holds no proposition, so its ownership fits at every rank (`fits_ownBaseIn`). |
| `Named.lean` | 72 | Ownership under a ghost name in the tower: in the ghost state of a rank, where it fits above that rank and not at it, and in the base, where it fits at every rank (`own`, `not_fits_own`, `ownBaseNamed`). |
| `Labels.lean` | 212 | ★ Labels and decoders: a label of a rank lies in a family of labels at its carrier (`LabelAt`), and an interpretation is stratified when each meaning fits one rank up (`Stratified`). One that reads native labels stores all that fits (`storable_of_fits`). |
| `Saved.lean` | 164 | ★ Saved propositions and predicates: a label under a ghost name that an interpretation reads (`savedProp`, `savedPred`). Allocation is a basic update, agreement is equality with no later, and one of a rank does not fit at it (`not_fits_savedProp`). |

### `Model/InvTower/` (4 files, 742 lines)

*ranks.* The registry as ghost state of the tower, and invariants in the form a client writes.

| File | Lines | What it is for |
|---|---|---|
| `Registry.lean` | 317 | The registry as ghost state of the tower, the cells at each rank over its labels (`InvIn`, `instRegistry`), with the names below a rank. A name admits only labels of its own rank, and from a valid base masked updates are sound (`fupd_soundness`). |
| `Below.lean` | 136 | ★ What lives over the names below a rank fits at it: tags, invariants, world satisfaction at a decoder that fits below it, and masked updates (`fits_wsat`, `fits_fupd`). So such an update can be stored at that rank. |
| `Invariants.lean` | 224 | ★ The invariant at a label of a rank, as a client writes it, allocated and opened with no later at every family of labels and interpretation (`invAt`). Its native form is `invP`, and a handle does not fit at the rank of its body (`not_fits_invAt`). |
| `FUpdLe.lean` | 65 | Extensions in the tower: interpretations that agree below a rank give decoders that agree over the names below it (`decAgree_dec`). So a domain and a decoder extend to the names below a larger rank (`fupdLe_below_dec`). |

### `Model/Knowledge/` (8 files, 781 lines)

*knowledge.* Consistent knowledge, with no law of the validity (`docs/two-foundations.md`, "The
second foundation: consistent knowledge"; `docs/consistent-knowledge.md`, "Order theory"), and
the predicates of a knowledge that move along a polarity, which use neither foundation.

| File | Lines | What it is for |
|---|---|---|
| `Knowledge.lean` | 151 | ★ Consistent knowledge with no law of the validity: the generated knowledges and their meet, what is known, consistent and introduced by coinduction (`Lattice.known`, `Lattice.known_coind`). Consistent knowledges need not have a consistent upper bound. |
| `Cut.lean` | 74 | ★ Knowledge at a cut: what is known when knowledge is read below the cut and only what is below it is valid (`Lattice.knownAt`). The consistent knowledges are exactly those known at a cut (`Lattice.consistent_iff_exists_knownAt`). |
| `Robust.lean` | 127 | Why this knowledge: what is known is the greatest robust knowledge among the generated ones (`Lattice.knownAmong_generated`). No class of admissible knowledges closed under the validity and meets knows more (`Lattice.knownAmong_le_known`). |
| `Strata.lean` | 74 | Knowledge along a well-founded order, each stratum with its own lattice, read exactly at the strata below and robustly at its own (`Lattice.knownStrat`). It is consistent wherever it is admissible (`Lattice.knownStrat_consistent`). |
| `BIKnowledge.lean` | 56 | ★ Consistent knowledge on families of propositions over the claims, ordered by entailment claim by claim. Its rules in the logic are introduction and coinduction, also along a map of claims (`Lattice.known_intro`, `Lattice.known_cofix_map`). |
| `Polarity.lean` | 194 | Polarities, the claims in positive and in negative position, and the predicates of the knowledge that move along one, in any BI (`Polarity`, `Moves`). Each connective has a rule, and a wand flips the polarity on its left (`Moves.wand`). |
| `Monotone.lean` | 42 | Knowledge for a monotone validity, an ordinary coinductive definition: what is known is the greatest fixed point (`Lattice.known_generated_eq_gfp`). At the least closed cut it is the least fixed point (`Lattice.knownAt_lfp`). |
| `Measure.lean` | 63 | The measured validity, where a claim may use the claims below it in a well-founded order (`Lattice.measured`). A knowledge consistent for it is consistent for the validity, a closing with no step (`Lattice.le_of_le_measured`). |

### `Model/Combined/` (1 file, 112 lines)

*combined.* Where knowledge meets the tower (`docs/two-foundations.md`, "How they combine: one
induction").

| File | Lines | What it is for |
|---|---|---|
| `KnownFits.lean` | 112 | ★ Where knowledge meets the tower: if the validity preserves fitting at a rank, every generated knowledge and so what is known fit there (`fits_known`). Then a body read at what is known is stored under a label and fits one rank up (`storable_and_fits_known`). |

### `Model/Formula/` (10 files, 1570 lines)

*combined.* The formula layer, with no language (`docs/two-foundations.md` §5): formulas over
two open signatures, the nodes read by the algebras of a level and the asks answered by one
knowledge for the libraries of claims of a theory; it rests on the local laws (`Level.reduce`,
`Theory.valid_inject`), codes (`Code`), the handle (`handlesAlgebra`) and replacement on
meanings (`Moves`).

| File | Lines | What it is for |
|---|---|---|
| `Syntax.lean` | 338 | ★ Formulas over a signature of nodes and one of asks, with native leaves (`Form`), read at a level, an algebra per slot of the nodes (`Level.eval`). A node reads by its installed algebra (`Level.reduce`), an ask as the knowledge at its claim. |
| `Masks.lean` | 87 | Mask maps, reading the mask codes of a library as sets of names below the successor of the rank (`MaskMap`). An import asks one map to read each code as a larger set (`MaskMap.Le`), and the map above keeps a full mask full. |
| `Theory.lean` | 221 | ★ A validity of a fragment and a theory, a validity at each slot of the asks, with one knowledge for all its libraries (`Theory.known`). A library reasons through the dispatch law `Theory.valid_inject`, and preserving fitting gives `Theory.fits_known`. |
| `Single.lean` | 139 | One fragment alone: its signature and the theory of one installed validity (`Signature.single`, `Theory.single`). At one slot what is known restricts to what the installed validity knows on the local claims (`Theory.restrictLocal_known`). |
| `Code.lean` | 95 | ★ Codes: a formula with its meaning, a predicate of the knowledge, and a proof that the formula reads as that meaning at every knowledge (`Code`, `Code.read`). The constructors are reducible, so the proof mode and replacement see the meaning. |
| `Connectives.lean` | 162 | The connectives as one fragment of nodes over type codes, read as themselves (`connectives`, `connectivesAlgebra`). Where installed each is a reducible code meaning the connective, and finite separating conjunctions are derived (`Code.bigSepL`). |
| `Binders.lean` | 117 | Open type codes: data, the types of data, the carrier, functions, lists and the type constructors a development adds (`Ty`, `TyOps`). The quantifiers over data hide its lift to the universe of the carrier (`Code.existsData`). |
| `Invariants.lean` | 130 | The invariant of a formula and the handle of a code, opened and allocated at every level and knowledge (`Level.inv_acc`, `Code.handle`). The fragment of handles puts them into the syntax, as codes that ignore the knowledge (`Code.inv`). |
| `Replacement.lean` | 162 | Replacement at the claims of one fragment: a predicate that moves along a polarity goes to a knowledge with those claims replaced, and back (`replaceLocal`, `Moves.to_replaceLocal`). The bridges are needed only at the local claims. |
| `Above.lean` | 119 | A level above a level at a knowledge: a level of a higher rank that reads the formulas of the lower ranks as the lower one reads them there (`Level.Above`). Its domain and decoder extend those below, which an import uses (`Level.Above.fupdLe`). |

## 2. The program logic

`ProgramLogic/`, general in the object language, is one weakest precondition against a call
specification, the closing of a call specification, linking and adequacy, claims about stored
programs with their guard, and the library of the calls over the formula layer.

### `ProgramLogic/WeakestPre/` (10 files, 2710 lines)

*common.* The weakest precondition, over an abstract registry and any decoder, against any call
specification, the closing of a call specification, linking, adequacy, and the total weakest
precondition.

| File | Lines | What it is for |
|---|---|---|
| `Core.lean` | 362 | The program parameters and the step functional `wpPre` of the partial and total weakest preconditions, Iris's with every later modality dropped. Its bind law `wpPre_bind` moves a step under a context to a domain and decoder that extend the first. |
| `CallSpec.lean` | 248 | ★ Call specifications (`CallSpec`): the operations a program uses without implementing them, with the empty one and unions. A step of the weakest precondition may be a call in an evaluation context (`CallSpec.call`), and a licence is a `CallSpec.family`. |
| `Step.lean` | 339 | ★ One step against a call specification, of the program or a call (`wpStep`), and the up-to closure of bind, weakening and a masked update (`wpClo`). The closure is independent of the call specification and weakly compatible with the step (`wpClo_wcompatible`). |
| `WeakestPre.lean` | 421 | ★ The weakest precondition `gwp` against a call specification, coinduction of one step up to the closure with no later modality. Coinduction plays the part of Löb induction (`gwp_cofix`), and at the empty hypothesis it is the greatest fixed point of the step (`pwp_eq_gfp`). |
| `Simulation.lean` | 205 | Simulation of the weakest precondition along an adjunction (`gwp_sim`). At the identity it gives monotonicity in all its parameters at once, and the move to a domain and decoder that extend the first (`pwp_mono_fupdLe`). |
| `Call.lean` | 136 | ★ Closing a call specification (`CallSpec.pwp_close`): if each of its calls takes one step against the ambient one into the weakest precondition against both, that weakest precondition holds against the ambient alone. That step is the guard. |
| `Link.lean` | 283 | Linking with a library the client does not see (`CallSpec.pwp_link`): its call specification is closed, its handles framed and its invariant names added to every mask. The side condition is that the ambient calls keep the handles (`CallSpec.Frames`). |
| `Adequacy.lean` | 260 | Adequacy for any language: the weakest preconditions of a thread pool (`wptp`) are kept by its steps. From an initial premise, in a model with a registry, no reachable thread is stuck and the main thread's value satisfies its postcondition (`pwp_adequacy`). |
| `TotalWeakestPre.lean` | 201 | The total weakest precondition `twp`, the least fixed point of the step functional, with Knaster–Tarski induction (`twp_ind`) where Iris uses Löb induction. It is a weakest precondition against every call specification at all hypotheses (`twp_gwp`). |
| `TotalAdequacy.lean` | 255 | Termination: the total weakest precondition of a thread gives that of its thread pool (`twptp`), which is strongly normalizing under a masked update. From an initial premise a total weakest precondition terminates (`twp_total`). |

### `ProgramLogic/Ranks/` (1 file, 179 lines)

*ranks.* The weakest precondition in the tower.

| File | Lines | What it is for |
|---|---|---|
| `WeakestPre.lean` | 179 | Weakest preconditions at the empty hypothesis over the names below a rank fit at it (`fits_pwp`), against a call specification that preserves fitting (`CallSpec.PreservesFits`). Rank inference ranks one by its domain, program parameters and postcondition. |

### `ProgramLogic/Knowledge/` (4 files, 678 lines)

*knowledge.* Claims about stored programs (`docs/consistent-knowledge.md`, "Claims"), positions and
replacement (`docs/two-foundations.md`, "Positions and replacement").

| File | Lines | What it is for |
|---|---|---|
| `Claims.lean` | 389 | ★ Claims about stored programs (`Claims`), valid at a knowledge when the expression takes one step, the guard, into the weakest precondition relative to it. A consistent knowledge closes its licence (`Claims.Consistent.pwp_close`), so a known claim runs. |
| `TotalClaims.lean` | 100 | Claims of total correctness: a well-founded order on the claims takes the place of the guard, and a claim runs only the claims below it (`Claims.RunsBelow`). A known claim is a total weakest precondition (`Claims.tknown_total`). |
| `Positions.lean` | 91 | The rules of a known claim by its position, alone, left of a wand or on both sides of one, through the plain weakest precondition (`Claims.valid_of_plain`). None assumes the bridge back to the known claim, which fails in general. |
| `Replacement.lean` | 98 | Replacement at a family of claims: a predicate that moves along a polarity goes from what is known to the plain weakest preconditions at what is known and back (`Claims.withdraw`, `Claims.deposit`). Each asks a bridge at the claims of one sign only. |

### `ProgramLogic/Combined/` (1 file, 105 lines)

*combined.* Where claims meet the tower.

| File | Lines | What it is for |
|---|---|---|
| `AtRank.lean` | 105 | ★ Claims at a rank bound (`Claims.AtRank`): against a call specification that preserves fitting, their validity preserves fitting and what is known fits at the bound (`Claims.AtRank.fits_known`). A claim is thus stored at the rank that it opens. |

### `ProgramLogic/Formula/` (4 files, 826 lines)

*combined.* The library of the calls, the claims about programs, over the formula layer of
`Model/Formula/`: its validity is that of the claims of `ProgramLogic/Knowledge/` frozen at a
knowledge, and a known call runs by the consistency of the call part of what is known.

| File | Lines | What it is for |
|---|---|---|
| `Calls.lean` | 429 | ★ The calls, the library of claims about programs, whose validity freezes the call claims at a knowledge (`callsValidity`), and the weakest precondition of a theory. The call part of what is known is consistent (`Theory.callsClaims_consistent`), so a known call runs. |
| `CallsAlone.lean` | 100 | The calls alone: their ask signature and theory (`callsTheory`), and the calls as a family of claims (`callsView`), which knows what the theory knows on the call claims (`callsView_known`). So a library over a family of claims runs on the calls of a theory. |
| `Replacement.lean` | 131 | Replacement at the calls: what is known with each call claim replaced by its plain weakest precondition (`Theory.plainKnown`). A predicate that moves along a polarity is withdrawn to it and deposited back, with a bridge at the call claims of one sign (`Theory.withdraw`). |
| `Import.lean` | 166 | Importing call claims from a lower level (`Level.promoteCall`): a promoted claim reads as below and runs above. With the calls installed above at larger masks, a plain weakest precondition below gives the known promoted claim (`Level.Above.import_plain`). |

## 3. The libraries

`Lib/` holds libraries on the theory that no theorem of `Model/` or `ProgramLogic/` rests on:
the stored masked updates, a library of claims of the formula layer, and the heap.

### `Lib/` (1 file, 155 lines)

*combined.* The stored masked updates.

| File | Lines | What it is for |
|---|---|---|
| `Update.lean` | 155 | Stored masked updates, a library of claims with no language: each is valid when the masked update between its mask codes gives its postcondition (`updatesValidity`). The validity preserves fitting, and a known one runs at what is known (`Theory.storedUpdate_elim`). |

### `Lib/Heap/` (4 files, 510 lines)

*ranks*; `HeapCam.lean`, `Heap.lean` and `HeapPred.lean` use neither foundation. The heap, ghost
state in the base.

| File | Lines | What it is for |
|---|---|---|
| `HeapCam.lean` | 170 | The heap algebra, fractional points-to with an authority over any locations and values (`HeapCam`). A fragment agrees with the authority, and only a whole fragment changes the content (`HeapCam.auth_op_frag_update`). |
| `Heap.lean` | 118 | The heap interface over any logic with a basic update: the heap interpretation and fractional points-to, with their laws as fields (`HeapG`). Lookup, exclusivity, split and combine are derived (`HeapG.pointsTo_exclusive`). |
| `HeapPred.lean` | 44 | The heap interface modelled by ownership, in the predicates on any resource algebra with the heap algebra as a component (`HeapG.ofComponent`). The tower and the flat world of the examples take it at their bases. |
| `HeapTower.lean` | 178 | The heap interface modelled in the tower, for any base with the heap algebra as a component, all at rank zero (`HeapIn`, `instHeapG`). It gives the initial resources of a run (`exists_heap_init`). |

## 4. HeapLang, and the root of the core

### `HeapLang/` (7 files, 1117 lines)

*ranks*; six modules use neither foundation. The instance, Iris-Lean's HeapLang; the rest of the
core imports none of it.

| File | Lines | What it is for |
|---|---|---|
| `Basic.lean` | 80 | HeapLang's program parameters (`heapLangProgramG`): the heap interpretation of the state read as a function (`heapOf`), and True as the postcondition of forked threads. Beside them, the points-to notation. |
| `Laws.lean` | 352 | The laws of the heap operations and of fork, proved once for any pre-fixed point of the step and stated at any call specification and hypotheses (`gwp_load`). After a fork in a context the guarded hypothesis is usable at once (`gwp_fork_ctx`). |
| `Reshape.lean` | 302 | Evaluation contexts by instance search (`Reshape`): bind, pure steps and the β-step of a named function at the first redex. After the β-step the guarded hypothesis is usable at once, so a recursive call is closed by coinduction (`gwp_rec_reshape`). |
| `Total.lean` | 111 | The HeapLang laws for the total weakest precondition: the heap operations and fork, bind, pure steps and the β-step at the first redex, and sequencing (`twp_load`, `twp_bind_reshape`, `twp_seq`). |
| `Tactics.lean` | 163 | Proof-mode tactics for HeapLang goals of the three weakest preconditions alike: pure steps with normalisation (`hl_pure`), the β-step of a named function (`hl_rec`) and a focus on the next redex (`hl_bind`). After a step a guarded hypothesis is usable at once. |
| `HeapLang.lean` | 23 | HeapLang in the program logic as one import: the weakest preconditions and the five files above, with Iris-Lean's syntax, semantics and evaluation contexts reused as they are. It declares nothing. |
| `Adequacy.lean` | 86 | ★ Adequacy of HeapLang programs from the empty heap, over the heap and any first-order ghost state: safety (`pwp_adequacy_heap`) and termination (`twp_total_heap`). The program parameters fit at the least rank (`heapLangProgramRank`), as rank inference asks. |

### The root (1 file, 115 lines)

`Core.lean` imports the core, the files above. `NoStepIndex.lean`, beside the directory,
imports `Core.lean` and the examples.

| File | Lines | What it is for |
|---|---|---|
| `Core.lean` | 115 | The core as one import: the modules of the model, the program logic and HeapLang, grouped by foundation from the base through stratification, consistent knowledge and their combination to the formula layer and the instance. Its build leaves out the examples. |

## 5. The examples

Each file tests one mechanism; a closed program ends in a theorem of safety, termination or
result. `Examples/Model/` reaches no language. The two directories `Foundations/` use each
foundation alone, then both.

### `Examples/Model/Ranks/` (2 files, 341 lines)

The naturals as ranks, and rank inference in `example`s.

| File | Lines | What it is for |
|---|---|---|
| `Naturals.lean` | 42 | The natural numbers as ranks, for the examples that need no limit rank, with rank inference at their numerals (`RankLe.nat_zero`, `RankLe.nat_succ`). Its instances keep the namespaces of their classes. |
| `RankInference.lean` | 299 | Rank inference at the naturals and the ordinals, by hand only at ω for a body whose rank depends on its bound variable. The rank found is an upper bound, so a local bound changes the invariant a handle denotes (`Ranks.RankInference.defaultHandle_ne_weakenedHandle`). |

### `Examples/Model/Ghost/` (4 files, 655 lines)

Ghost state in use, native labels beside a family of labels, and the one-shot cell that other
examples share.

| File | Lines | What it is for |
|---|---|---|
| `Worlds.lean` | 242 | Worlds as products of components found by instance search, with two or three libraries of ghost state (`Ghost.Worlds.TwoGF`) or native labels beside a family (`Ghost.Worlds.SumGF`). Each opens an invariant and reads the rank of its name off adequacy. |
| `BaseNames.lean` | 108 | Named first-order ghost state in the base: exclusive tokens at fresh ghost names that fit at every rank (`Ghost.BaseNames.fits_tok`), so ghost state of any rank can store them. A base of two components is found by instance search. |
| `Saved.lean` | 226 | Saved propositions in the proof mode: one of rank 2 has rank 3, so ghost state of rank 3 saves it and ghost state of rank 2 cannot. A pointer in the base to its name makes a mutable higher-order ghost variable (`Ghost.Saved.AuthPtr.mprop_update`). |
| `OneShot.lean` | 79 | The one-shot cell (`Ghost.OneShot`): a resource algebra with an exclusive pending token, which may be shot (`Ghost.OneShot.pending_shot`), and a persistent shot token. Other examples use it as first-order ghost state. |

### `Examples/Model/Inv/` (2 files, 181 lines)

Invariants over any registry, in the proof mode, and the registry on a flat world.

| File | Lines | What it is for |
|---|---|---|
| `Opening.lean` | 54 | Invariants over any registry in the proof mode: one opened, its body used and closed again, and two nested ones, the inner handle kept in the outer body and opened while the outer one is open. |
| `Flat.lean` | 127 | The registry on a flat world, a base beside the cells over labels of a type given beforehand, with no rank (`Inv.Flat.instRegistry`). Its masked updates are sound, but no decoder reads every proposition of its own world. |

### `Examples/Model/Limits/` (4 files, 307 lines)

What a logic without step-indexing cannot have, what a decoder fixed in advance cannot read, and
what the floor of a handle at the rank of its label is.

| File | Lines | What it is for |
|---|---|---|
| `NegativeFixpoint.lean` | 48 | A limit: no proposition is equivalent to the persistent statement that it entails falsity (`Limits.NegativeFixpoint.no_negative_fixpoint`). So a specification that refers to itself negatively, as a lock holding a program that acquires it, has no solution in general. |
| `WorldUpdate.lean` | 108 | A limit: an update relative to a world is neither monotone nor antitone in the world (`Limits.WorldUpdate.not_monotone_worldUpd`, `Limits.WorldUpdate.not_antitone_worldUpd`). So an invariant that stores a program is an equation of mixed variance. |
| `FlatDecoder.lean` | 90 | A limit on the flat world: a decoder fixed in advance reads every proposition that does not depend on the cells, but none reads every proposition of its own world (`Limits.FlatDecoder.ne_diagonal`). Stratification removes this limit. |
| `FloorHandle.lean` | 61 | A limit: the floor at a rank of the handle of an invariant at a label of that rank is false (`Limits.FloorHandle.floor_invAt`). So native storage, with or without the floor, holds no body that owns a handle of its own rank. |

### `Examples/Model/Foundations/` (3 files, 461 lines)

The foundations in the model, with no program: each alone, then both.

| File | Lines | What it is for |
|---|---|---|
| `Storage.lean` | 125 | ★ Stratification alone, at three families of labels: with native labels only a rank stores what fits, a label may speak of its own cell, and with no label nothing is stored (`Foundations.Storage.not_storable_emptyInterp`). Native storage is a capability of a family. |
| `TwoClaims.lean` | 50 | ★ Knowledge alone, on the lattice of sets of two claims: the claim valid everywhere is known and the one that refers to itself negatively is not (`Foundations.TwoClaims.second_not_known`). No knowledge is an exact solution, yet what is known exists. |
| `StoredUpdate.lean` | 286 | ★ Both foundations in the model: a masked update, what is known for its validity, is stored at the rank it opens (`Foundations.StoredUpdate.fits_update`) and run by whoever takes it out. The closed instance is `Foundations.StoredUpdate.finish_adequate`. |

### `Examples/Model/Knowledge/` (1 file, 47 lines)

Knowledge along a well-founded order.

| File | Lines | What it is for |
|---|---|---|
| `Strata.lean` | 47 | Two strata of knowledge, the upper one referring to itself negatively: the upper knowledge is what is known for its validity at the lower one (`Knowledge.Strata.upper_eq`). By consistency at both it holds only 0. |

### `Examples/Model/Formula/` (5 files, 799 lines)

The formula layer with no program: small worlds, the stored updates, a third party's library of
claims beside them, and a limit of rewriting.

| File | Lines | What it is for |
|---|---|---|
| `SmallWorlds.lean` | 207 | The formula layer at small worlds: native label and registry by instance search, injections of a fragment that compute and are injective, and a toy theory (`Formula.SmallWorlds.toyTheory`) whose dispatch law holds by rfl and whose claims nest, and a code over data in `Type` at a level of any universe. |
| `UpdateWorld.lean` | 153 | The stored updates alone, at a world over the naturals with the one-shot cell, as a client writes it. From the pending token the stored update that allocates an invariant holding it is known and runs (`Formula.UpdateWorld.allocCell_run`). |
| `UpdateLimit.lean` | 120 | A limit: a stored update is eliminated at what is known and not at every generated knowledge, since where every claim is True the stored update of False would give False (`Formula.UpdateLimit.not_storedUpdate_elim_generated`). Its two masks are read in order. |
| `ThirdParty.lean` | 216 | A third party's library of claims, that a formula holds, written once for every theory where it is installed (`Formula.ThirdParty.Holds`). At a world beside the stored updates, the claims of the two libraries nest both ways. |
| `NoRewriteUnderHandle.lean` | 103 | A limit: two formulas that read alike at every knowledge have distinct registry tags (`Formula.NoRewriteUnderHandle.equal_reading_distinct_tags`). So a child under a handle is not rewritten by its meaning, and allocating a handle owes the meaning of its child. |

### `Examples/ProgramLogic/Basics/` (4 files, 641 lines)

The weakest precondition on small programs, HeapLang's and one rule over any language, and ranks
on programs.

| File | Lines | What it is for |
|---|---|---|
| `HeapLangBasic.lean` | 219 | Weakest preconditions of small HeapLang programs at any logic, among them a forked thread and an invariant whose label names its own name. A loop is safe by coinduction yet has no total weakest precondition (`Basics.HeapLangBasic.loop_twp_false`). |
| `Nested.lean` | 230 | Ranks on programs: nested invariants ranked by instance search, also across ω, and a weakest precondition stored in an invariant and used below a higher rank. The limit: a weakest precondition below a bound cannot open an invariant that stores it. |
| `OrdinalHeap.lean` | 135 | A HeapLang program at the ordinal ranks, whose invariant body holds the handle of an invariant of any finite rank and is ranked by hand at ω. Verified at the successor of ω, it is safe from the empty heap (`Basics.OrdinalHeap.counter_safe`). |
| `BackEdge.lean` | 57 | Over any language, a loop whose head is reached again right after its inner program returns satisfies every postcondition (`Basics.BackEdge.loop_pwp`). The conditional lemma shows the shape of the guarded bind rule, whose continuation may use the hypothesis at once. |

### `Examples/ProgramLogic/Foundations/` (4 files, 522 lines)

One callback that stores itself, proved once against an interface and closed on each foundation.

| File | Lines | What it is for |
|---|---|---|
| `Callback.lean` | 190 | ★ Knowledge alone: a callback that stores itself in a cell and runs the previous occupant is a task by coinduction for one claim (`Foundations.Callback.Layout.Realizes.exchange_isTask`). The interface asks the decoder to read a cell as its body at the generated knowledges only. |
| `CallbackFlat.lean` | 68 | ★ The callback on the flat world, with no rank: the decoder at a knowledge is the body of the cell, so the interface holds by definition. No equation between propositions is solved, and the program is safe (`Foundations.CallbackFlat.demo_safe`). |
| `CallbackTower.lean` | 187 | ★ The callback on the tower: its decoder reads the knowledge itself and fits below the bound at a knowledge that fits, and the program is safe (`Foundations.CallbackTower.demo_safe`). Native labels let a client keep a private proposition beside a task one rank up. |
| `CallbackDecoder.lean` | 77 | ★ At rank 0, an interpretation that floors the knowledge at the rank above each label is stratified at every knowledge and knows the same tasks as the tower (`Foundations.CallbackDecoder.same_tasks`). Above rank 0 the floors need not disappear. |

### `Examples/ProgramLogic/Knowledge/` (10 files, 1907 lines)

Claims about stored programs on HeapLang, with no formula language: stored tasks, an ambient
call specification, and the ways to link parts verified apart.

| File | Lines | What it is for |
|---|---|---|
| `StoredTask.lean` | 348 | Claims at a rank of the tower on HeapLang, with the cells as the only labels: a task is a known claim and fits one rank up. Landin's knot and a task that stores itself are tasks, safe from the empty heap (`Knowledge.StoredTask.main_safe`). |
| `KnotFactorial.lean` | 368 | Claims with an argument and a result: Landin's knot computes the factorial by the guard, with no induction (`Knowledge.KnotFactorial.main_safe`). Total claims ordered by the argument give termination (`Knowledge.KnotFactorial.main_total`). |
| `Replacement.lean` | 52 | The rules of one claim by its position, as cases of replacement, in three examples at any family of claims. A negative position is deposited with no bridge, and a wand between two claims with a bridge at its output only. |
| `Ambient.lean` | 155 | Claims against an ambient call specification: those of a stored program that calls an operation the knowledge does not implement are known from an ordinary weakest precondition. Implementing the operation closes the specification (`Knowledge.Ambient.client_safe`). |
| `Linking.lean` | 123 | A lower library verified against the specification of a callback from above: its claims are known above, where the known claims about the callback implement its calls. Closed at the increment, it is safe (`Knowledge.Linking.twice_safe`). |
| `HigherOrder.lean` | 183 | A call specification of a higher-order operation that uses the weakest preconditions it is given and states its own weakening, so it preserves fitting at a rank. A client whose callback calls it is safe (`Knowledge.HigherOrder.client_safe`). |
| `Mutual.lean` | 234 | Two parts that call each other, each proved against the calls of the other, linked as operations closed together and as claims of one family. Coinduction knows the family, and its program is safe (`Knowledge.Mutual.nine_safe`). |
| `Reentrant.lean` | 150 | A lower library that runs a callback which re-enters it: in the family above, a call of the callback is a run of the licence, with the step of the lower program as the guard. Coinduction knows both, and the program is safe (`Knowledge.Reentrant.four_safe`). |
| `UnguardedImport.lean` | 95 | A limit: without the guard, importing a weakest precondition whose first step may run the licence makes every claim about the calls of a callback known. Adequacy refutes this at a stuck call (`Knowledge.UnguardedImport.not_unguarded`). |
| `HiddenLibrary.lean` | 199 | A client linked with a library it does not see: a counter keeps its cell in a private invariant of the least rank, and the client sees its specification alone. Linked over the other names, the program is safe (`Knowledge.HiddenLibrary.main_safe`). |

### `Examples/ProgramLogic/QueueLibrary/` (4 files, 648 lines)

*ranks.* The task queue of `Examples/ProgramLogic/Modules/` as a library: its programs, a spin
lock, the queue on the lock, and the queue whose tasks own the handle of their queue.

| File | Lines | What it is for |
|---|---|---|
| `Programs.lean` | 96 | The HeapLang programs of the task queue, a spin lock and a list in a cell with a forked worker, and the setting of their proofs (`QueueLibrary.Programs.Spec`). The next files verify them once, at any ranks and any base with a heap. |
| `Lock.lean` | 203 | A spin lock opened by an accessor, with acquisition and release proved once per accessor against every call specification (`QueueLibrary.Lock.gwp_acquire`). An invariant at a label read as the lock body is an accessor, at any family of labels. |
| `LockedQueue.lean` | 153 | The queue on a lock, for any element predicate: putting and taking are proved once from an accessor of the lock whose resource is the content of the queue (`QueueLibrary.LockedQueue.gwp_take`). The programs never look at an element. |
| `TaskQueue.lean` | 196 | The task queue at a decoder and a task predicate: its handle is an invariant at a label read as the lock over the tasks, so a task may own its queue's handle. If every task runs, the worker runs for ever (`QueueLibrary.TaskQueue.Layout.worker_spec`). |

### `Examples/ProgramLogic/Formula/` (17 files, 2444 lines)

The formula layer at the HeapLang world of the calls (`World.lean`): its formulas as labels and
the readings of native leaves, a client proved once and linked at three worlds, positions and
replacement, the import by the level above, an ambient call specification, the limits, and the
calls and the stored updates in one world (`MixedWorld.lean`).

| File | Lines | What it is for |
|---|---|---|
| `World.lean` | 162 | The HeapLang world of the formula examples: ordinal ranks, the handles and connectives as nodes, the calls as the one ask, and the ground level of rank 0 (`Formula.World.level`). Its formulas are its labels, and its theory has the calls alone. |
| `NativeLeaves.lean` | 180 | The formulas as labels: a native leaf reads as its lift at every knowledge, at a level's rank, below a ground level, and between a level above and the level it imports. An ask or a node of a rank that the level does not read reads as False. |
| `Client.lean` | 181 | The callback on codes, proved once at every level of rank 0 with the connectives and every theory with the calls installed, by the local reduction law. Its safety names no syntax, knowledge or world (`Formula.Client.exchange_safe`). |
| `Link.lean` | 229 | Linking is instantiation: the client is closed at the world of the examples and at a second world with a third party's conjunction and type codes extended by Option (`Formula.Link.exchange_safe`). Nothing relates the two worlds. |
| `Factorial.lean` | 133 | Landin's factorial on codes: the cell is a code whose reading is its meaning, so its author proves no equation of the cell. From the empty heap the program returns 120 (`Formula.Factorial.factorial_safe`). |
| `Positions.lean` | 114 | A wrapper of a callback, whose claim follows from the callback's by a wand between known claims, a mixed position, and by one between plain weakest preconditions (`Formula.Positions.wrapper_known`). The routes meet at the output, and the converse needs a bridge. |
| `Decorator.lean` | 215 | Replacement at the meaning of a code: the contract of a decorator, with a negative input and a returned call, moves along a polarity (`Formula.Decorator.moves_contract`). Withdrawn, it needs a bridge unless its input stays known. |
| `CellList.lean` | 63 | A code by recursion on a list of cells, whose equations hold by computation. Every claim in it is positive, so it is withdrawn with no bridge and goes from what is known to every generated knowledge (`Formula.CellList.cells_generated`). |
| `PrivateReader.lean` | 91 | A third party's library in a world of its own: the reader of a cell under a private native invariant of the least rank returns 42 at every interpretation that reads the native labels (`Formula.PrivateReader.read`). It imports no formula language. |
| `ImportReader.lean` | 167 | The private reader at the formula world, used at every generated knowledge and imported once by the theory of the level above, at rank 1. A cell holds it next to its imported claim, and the program returns 42 (`Formula.ImportReader.main_safe`). |
| `ExactMasks.lean` | 85 | A limit: the mask map above reads every mask code with the names of the upper ranks, so none is read inside a mask without an upper namespace (`Formula.ExactMasks.not_mask_subset_diff`). Masks that are sets of names read exactly and serve the import. |
| `Ambient.lean` | 206 | An ambient operation in the formula language: known claims of a stored program, imported by the level above and closed by implementing it (`Formula.Ambient.main_safe`). A theory above that knows the operation imports them against the empty specification. |
| `PlainNotKnown.lean` | 187 | A limit: for a load, the plain weakest precondition at what is known does not give the known claim (`Formula.PlainNotKnown.not_known_of_plain`), nor through a wand. The generated top knowledge separates them, since the load is stuck on the empty heap. |
| `NoSameRankImport.lean` | 93 | A limit: within one rank the domain and decoder at the top knowledge do not extend those at what is known (`Formula.NoSameRankImport.not_fupdLe_top`). So an import needs a rank above. |
| `MixedWorld.lean` | 140 | The template of a world with two libraries of claims that do not know each other, the calls and the stored updates, at two slots of the asks with one mask map and one knowledge (`Formula.MixedWorld.theory`). Instance search finds the installations. |
| `Integration.lean` | 161 | Claims of the calls and of the stored updates that mention each other, with real resources, each known by introduction. The program runs at what is known by the two eliminations and returns 0 (`Formula.Integration.client_safe`). |
| `MixedLink.lean` | 37 | The callback that stores itself, at the world with the stored updates, by the proof terms that `Link.lean` uses at the world of the calls alone, in two examples. The proofs never mention the stored updates, so a second library leaves them as they are. |

### `Examples/ProgramLogic/Knowledge/`, continued (1 file, 113 lines)

A limit of linking, stated at the world of `Examples/ProgramLogic/Formula/World.lean`.

| File | Lines | What it is for |
|---|---|---|
| `LinkingLimit.lean` | 113 | A limit, over the formula world: for two claims the licence of what is known is closed but not included in the runs of the known claims at the top knowledge (`Knowledge.LinkingLimit.not_licence_le`). Including a licence above asks more than closing it. |

### `Examples/ProgramLogic/Modules/` (13 files, 1345 lines)

A task queue, its clients and the authors of its callbacks, verified apart, none of whom sees a
knowledge (`docs/two-foundations.md`, "What a user gets"). The contracts of the queue are safety
contracts: what runs is safe and, if the main thread returns, its value is as stated; a backend
that discards every task satisfies them. *common*: the first five files. *ranks*: the four
`Mailbox` files. *combined*: the three `Queue` files and
`RegistrationPair.lean`.

| File | Lines | What it is for |
|---|---|---|
| `Contracts.lean` | 129 | The public contracts of a task queue and its jobs, structures of Prop over an abstract weakest precondition, queue handle and task predicate (`Modules.Contracts.Jobs`). They name no rank, invariant or knowledge, so modules on them use neither foundation. |
| `Registration.lean` | 80 | The registration rule: a callback whose body is safe at every instance of the program logic where the queue's contracts hold is a task (`Modules.Registration`). Uniform in the registry, domain and decoder, the body cannot open an invariant it names. |
| `Facade.lean` | 58 | The facade of the jobs, from the contract of sending and the three providers by entailments alone (`Modules.Facade.packageJobs`). The same theorem packages the jobs of the queue by knowledge and those of the mailbox. |
| `Application.lean` | 81 | The ordinary client: a program that creates a queue, schedules a counter and a pump through the facade, runs the queue and returns 37 (`Modules.Application.application_wp`). It sees only the contracts, so both backends link this one proof. |
| `Providers.lean` | 135 | The pump, the counter and the adapter, each made a task by one use of the registration rule from its body proved at an abstract program logic (`Modules.Providers.registerCounter`). Each body uses one hypothesis: polling, sending or calling. |
| `Mailbox.lean` | 212 | A second backend of the contracts, on ranks with no knowledge: one mailbox per queue, whose tasks are a closed grammar of jobs (`Modules.Mailbox.Job`) under a stratified interpretation. It gives starting, sending and the providers. |
| `MailboxRun.lean` | 122 | Polling and calling on the mailbox: a task runs by induction on its job, and polling by the coinduction of the weakest precondition (`Modules.MailboxRun.poll`). No knowledge is used, since the loop lives in the proof of the operation only. |
| `MailboxLink.lean` | 36 | The facade and the application, proved once against the contracts, linked on the mailbox with no registration (`Modules.MailboxLink.application_safe`). From the empty heap no thread is stuck, and a value of the main thread is 37. |
| `MailboxLimit.lean` | 73 | A limit: the mailbox meets every contract of the queue and every job but rejects the safe callback that does nothing. So registration does not follow from the contracts of the jobs (`Modules.MailboxLimit.no_registration`). |
| `Queue.lean` | 167 | The queue by knowledge at every theory with the calls: a task is a claim, and the body of the queue's invariant is a code whose formula is its label (`Modules.Queue.layout`). The operations hold at every knowledge and give the contracts at what is known. |
| `QueueRegistration.lean` | 45 | The registration rule for the queue by knowledge, by the coinduction of what is known on the claims of the callbacks (`Modules.QueueRegistration.groupRegistration`). The pure step of each call is the guard of validity. |
| `QueueLink.lean` | 58 | The client proofs linked on the queue by knowledge with its registration rule, safe from the empty heap (`Modules.QueueLink.application_safe`). The queue also takes a task registration cannot admit, a callback opening the invariant of its cell. |
| `RegistrationPair.lean` | 149 | Two callbacks with different preconditions that put each other into the queue, so that a cell passes between them, registered together over Bool. On the queue by knowledge the program is safe (`Modules.RegistrationPair.main_safe`). |

### `Examples/ProgramLogic/Formula/`, continued (1 file, 238 lines)

A limit that uses the queue of `Examples/ProgramLogic/Modules/Queue.lean`.

| File | Lines | What it is for |
|---|---|---|
| `PlainNotKnownTask.lean` | 238 | The limit settled: at any theory with the calls, the plain weakest precondition of a full-mask call claim gives the claim exactly when the claim holds from nothing (`Formula.PlainNotKnownTask.plain_entails_iff`). So it fails for a task that steps on every heap. |

## What is not here

- A later or a step index: the later of the `BI` interface is `True`, and no rule eliminates it
  (Iris-Lean gives the resource algebras, the `BI` interface, the proof mode, the definition of a
  language and HeapLang, not a model); fairness and liveness; total correctness against a call
  specification (`docs/total-correctness-calls.md` gives a design).
- An exact solution of `X = V X` in general: what is known is consistent, and a fixed point when the
  validity at it is below its value at every generated knowledge (`Lattice.known_eq_apply`).
- Invariant names as ghost names (an invariant name is allocated through `Registry`, not by
  `ownNamed_alloc`); formulas for claims of total correctness.
- What the limits refute: a stored update eliminated at every generated knowledge
  (`Formula.UpdateLimit.not_storedUpdate_elim_generated`), a known claim from the plain weakest
  precondition at what is known, for a call claim at the full mask that does not hold from nothing
  (`Formula.PlainNotKnownTask.plain_entails_iff`), an import within one rank
  (`Formula.NoSameRankImport.not_fupdLe_top`), rewriting under a handle by meaning
  (`Formula.NoRewriteUnderHandle.equal_reading_distinct_tags`), a mask code above that leaves out an
  upper namespace (`Formula.ExactMasks.not_mask_subset_diff`), the import of a weakest precondition
  with no guard (`Knowledge.UnguardedImport.not_unguarded`), a decoder of the flat world that reads
  every proposition of its world (`Limits.FlatDecoder.ne_diagonal`).
- The known claims of a lower library inside a cycle (for a cycle the lower library exports its
  guarded weakest precondition, `Knowledge.Reentrant.count_spec`); linking with a hidden library
  under an ambient specification that runs a continuation at a mask without its names
  (`CallSpec.Frames`).
- A relation between the worlds of two signatures (linking is instantiation), and an example that
  moves the code of a handle (`Code.inv`, `Moves.const`) or uses `Claims.replaces_known_plain`,
  `Claims.replaces_plain_known`, `Claims.Generated.negative`, `Formula.Theory.negative`,
  `Formula.Theory.Generated.negative`, `Theory.known_inject_cofix_map`, `Theory.known_inject_cofix`,
  `Claims.tknown_cofix`, `invAt_alloc_dep`, `CallSpec.pwp_close_family`, `fupd_pure_keep` or the
  open allocation of an invariant (`inv_alloc_open`, `invAt_alloc_open`).

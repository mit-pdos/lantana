# Review guide: the package without step-indexing

This guide lists every Lean file under `no-step-index/NoStepIndex/` (library `NoStepIndex`) once,
bottom-up: a file comes after every file it imports, so a reviewer who takes the files in this
order meets only what is already read. A row gives the file, its length and, in at most two
sentences, what the file is for in the theory; the module docstring at the top of the file says
more and names its main statements.

Read `no-step-index/README.md` first, then the design, `docs/two-foundations.md`, whose §7 is the
glossary; `docs/consistent-knowledge.md` gives the knowledge foundation in full, with its proofs
on paper, and `docs/no-step-index-usage.md` says how to use the logic.

- **The critical path.** `Model/` (§2) and `ProgramLogic/` (§3) hold the essential theory and
  nothing else: the logic with no step index, the two foundations and where they meet, the
  formula layer above them, and one program logic, at the ordinals and at the tower's
  propositions, general in the language. The rest of the core
  is off that path: `Prelude/` (§1), what the model needs of Iris-Lean's types and Iris-Lean
  lacks; `Lib/` (§4), libraries on the theory, on which no theorem of `Model/` or `ProgramLogic/`
  rests; `HeapLang/` (§5), the instance at Iris-Lean's HeapLang. `Examples/` (§6) is outside the
  core: each file tests one mechanism or states one limit.
- **Order.** The core, then the examples. In the core: the prelude, the model, the program logic,
  the libraries, the instance, and last the root `Core.lean`; in the model, the directories that
  use neither foundation come first, then ranks, knowledge, their combination and the formula
  layer, and in the program logic its propositions, the weakest precondition, the claims and the
  calls. Within a
  directory a file comes after what it builds on and, where the imports allow, right before its
  first user. A directory imports only directories listed before it, in the core and among the
  examples; `scripts/check-guide.py` checks the order against the imports, and the limit of two
  sentences.
- **Foundations.** The two foundations are separate in the model. Under each heading of
  `Prelude/` and `Model/`, the foundation of the directory, which `scripts/check-layers.py` checks
  (R6): *common* (neither), *ranks*, *knowledge* or *combined*. The directories of the program
  logic, of the libraries, of the instance and of the examples have none, and a module there may
  use either or both; of the examples, each module of `Examples/Model/Foundations/` has its own,
  in its row.
- **The mark ★.** The files marked ★ carry the design: the definitions and rules of each
  foundation, the weakest precondition with its call specifications, their closing and its
  adequacy, claims, where the foundations meet, the formulas, theories and codes of the formula
  layer and the library of the calls, the three examples of `Examples/Model/Foundations/` and the
  callback that stores itself (`Examples/ProgramLogic/Knowledge/Callback.lean`). The others are
  results, conveniences and libraries on them, and tests. A reviewer with little time reads the
  marked files, in this order or in the order of `docs/two-foundations.md` §6, which says what to
  read in each.
- **Rows.** Paths are relative to `no-step-index/NoStepIndex/`, and a row's to its directory.
  Names drop `NoStepIndex.`, and `Formula.` in the formula layer; a declaration of an example is
  named with its directory and file (`Knowledge.StoredTask.main_safe`). For each file, read the
  module docstring, then the statements it names.

| Part | Files | Lines |
|---|---|---|
| the core | 84 | 15354 |
| the examples | 74 | 10378 |
| marked ★ | 27 | 6252 |

## How to check

From `no-step-index/`, `scripts/check-all.sh` runs the checks that the README lists under "How to
check"; it ends with `all checks passed`.

## 1. The prelude

`Prelude/` holds what the model and the libraries need of Iris-Lean's types and Iris-Lean does
not have, stated in Iris-Lean's namespaces, so that the theory states none of it.

### `Prelude/` (1 file, 137 lines)

*common.*

| File | Lines | What it is for |
|---|---|---|
| `Iris.lean` | 137 | The facts about Iris-Lean's types that the model and the libraries need and Iris-Lean lacks: the validity and the updates of a singleton of the finite maps of ghost names, on which ownership under a name and the ghost-state libraries rest (`GenMap.singleton_update`, `GenMap.singleton_updateP_valid`), that every positive is the image of a natural number, by which a namespace is a set of names (`Pos.ofNat_toNat_sub_one`), and laws used by the base logic, world satisfaction and the premise of adequacy. |

## 2. The model

`Model/` is the logic, the tower, ghost state, invariants, knowledge, where knowledge meets the
tower, and the formula layer above them, with no notion of a program.

### `Model/Order/` (2 files, 663 lines)

*common.* The order theory under knowledge and the weakest precondition: complete lattices and
their fixed points, and parameterized coinduction up to a closure.

| File | Lines | What it is for |
|---|---|---|
| `Lattice.lean` | 280 | The order theory on which knowledge (`Model/Knowledge/`), the weakest preconditions and the fixed points that fit (`Model/Tower/FitsFix.lean`) are built: a minimal class of complete lattices, as there is no Mathlib here, with Knaster–Tarski (`Lattice.lfp`, `Lattice.gfp`). Families of propositions form one under entailment, and a family has an image along a map of its index, at which coinduction along a map is stated (`Lattice.image_le_iff`). |
| `GPaco.lean` | 383 | ★ The coinduction of which the weakest precondition is an instance (`Lattice.gpaco`, after the Coq library paco): a greatest fixed point with one hypothesis usable at once and one after a step, up to a closure, carried along a map by simulation. Its closing theorem asks no compatibility of the closure, and is how a call specification is closed (`Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`). |

### `Model/Logic/` (3 files, 646 lines)

*common.* The base logic with no step index, of which the propositions of the tower are an
instance, and ownership through a component.

| File | Lines | What it is for |
|---|---|---|
| `Pred.lean` | 215 | The model of the logic with no step index, Iris-Lean's uniform predicates without the index: upward-closed predicates on a unital resource algebra, true only at valid elements, whose later modality is `True` (`Pred`). The propositions of the tower are an instance, and later files reason through one characterization per connective (`Pred.sep_holds`). |
| `BI.lean` | 179 | The predicates form a separation logic with a basic update (`Pred.instBI`), so the proof mode of Iris-Lean applies. It is sound: a valid pure proposition is true, also under a basic update, and false is not valid (`Pred.consistency`). |
| `Own.lean` | 252 | How a library owns ghost state in a world whose algebra it does not choose: its algebra is a component of the world's, owned through it (`Component`, `ownOf`) or under a ghost name (`ownNamed`). The laws are proved once for every component, and the ghost state of the tower (`Model/Ghost/`), the heap (`Lib/Heap/`) and the premise of adequacy use them. |

### `Model/Tower/` (6 files, 1069 lines)

*ranks.* The first foundation: the stratified world, its propositions, the storage test and rank
inference (`docs/two-foundations.md`, "The first foundation: stratification").

| File | Lines | What it is for |
|---|---|---|
| `Rank.lean` | 80 | The index of the tower, the parameter `I` of every file of stratification: a well-founded linear order with binary maxima, a successor above every rank and a least rank, on the order classes of core Lean (`Rank`). The ordinals are the instance at which the program logic is stated (`ProgramLogic/IProp.lean`); the examples of the model add the naturals (`Examples/Model/Ranks/Naturals.lean`). |
| `World.lean` | 345 | ★ The tower, which lets the ghost state of a rank hold propositions about the world below it: by well-founded recursion on the rank, the carrier predicates below a rank and the world, a base with ghost state at every rank (`Carrier`, `World`). The base holds what no stored proposition mentions, such as the heap, so owning it fits at every rank; the storage test rests on the laws of projecting, sectioning and gluing worlds. |
| `Fits.lean` | 320 | ★ The one type of propositions, with no rank (`IProp`), and the storage test that decides what the ghost state of a rank may hold: a proposition fits at a rank when it observes only the world below it (`Fits`). What fits is exactly the lift of a unique carrier predicate (`fits_iff_exists_lift`), and fitting is closed under every connective. |
| `Floor.lean` | 56 | The floor at a rank, the greatest proposition below a given one that fits there (`floor`), which characterises fitting (`fits_iff_floor_eq`) and states limits (`Examples/Model/Limits/FloorHandle.lean`). No rule of proofs uses it: a decoder is asked to fit only below the rank in question (`DecBelow`). |
| `FitsFix.lean` | 67 | What gives the weakest preconditions their rank (`ProgramLogic/WeakestPre/Fits.lean`): the fixed points of a monotone operator that preserves fitting at a rank fit there (`fits_gfp`, `fits_lfp`). The program logic uses the form relative to a set of indices, as only some postconditions fit (`fits_gfp_on`). |
| `HasRank.lean` | 201 | Rank inference, which spares a client the proofs of fitting: a rank at which a proposition fits, an upper bound found by instance search, with one instance per connective and that of each atom beside it (`HasRank`). Ranks are computed and compared by instance search too (`RankEq`, `RankLe`), and the numerals of each rank type by its own instances (`Model/Inv/Ordinals.lean` at the ordinals). |

### `Model/Ghost/` (5 files, 685 lines)

*ranks.* Ghost state in the tower: its two components, the base and the ghost state of a rank,
ghost names in them, families of labels and saved propositions. Every ownership is `ownOf` at a
component, with the laws of `Model/Logic/Own.lean`; what is proved here is where each fits.

| File | Lines | What it is for |
|---|---|---|
| `Base.lean` | 67 | Where first-order ghost state and the heap live: the base as a component of the world, whose components a library asks for (`Component.base`, `ownBaseIn`). It holds no proposition, so its ownership fits at every rank, the least included (`fits_ownBase`). |
| `In.lean` | 170 | Where higher-order ghost state lives: the ghost state of a rank as a component of the world (`Component.point`), in which a library finds its own constructor by instance search (`GhostIn`). Ownership at a rank fits above it and not at it (`not_fits_ownIn`). |
| `Named.lean` | 72 | Ownership under a ghost name in the tower, by which a library allocates instances of its ghost state: in the ghost state of a rank, where it fits above that rank and not at it (`own`), and in the base, where it fits at every rank (`ownBaseNamed`). |
| `Labels.lean` | 212 | ★ How a rank stores propositions, also about its own ghost state: by labels of a family the client chooses (`LabelAt`), read by an interpretation given after the tower is built, stratified when each meaning fits one rank up (`Stratified`). An interpretation that reads native labels stores all that fits (`storable_of_fits`), so native storage is a capability of a family. |
| `Saved.lean` | 164 | ★ Saved propositions and predicates, the first library that stores propositions, with no invariant: a label under a ghost name that an interpretation reads (`savedProp`, `savedPred`). Allocation is a basic update and agreement is equality, with no later (`savedProp_agree`), and one of a rank does not fit at it (`not_fits_savedProp`). |

### `Model/Inv/` (11 files, 2038 lines)

*ranks.* Invariants, a library over the tower and its ghost state, as Iris-Lean's is over
`IProp GF`: plain definitions in the logic of the tower and one class, `InvIn`, that a world has
the ghost state of invariants (`docs/two-foundations.md` §2). Every statement is under a bound;
the sets of cells under it are the inside of the library.

| File | Lines | What it is for |
|---|---|---|
| `Bound.lean` | 236 | ★ The words of the library: names, masks and namespaces as sets of names (`NSet`, `Name`), cells, and the bound that a statement is under, a rank or the top, whose cells are those of rank below it (`Bound`, `below`). The side conditions of the rules are classes found by instance search, that a bound contains a rank and that one bound is at least another (`RankIn`, `BoundLe`), and under the top every `RankIn` holds, so a closed proof writes no rank. |
| `Cells.lean` | 180 | The resource algebra of the cells, the ghost state of invariants at one rank: for each name a one-shot label and a disabled and an enabled token (`Cell`, `Cells`). The tower keeps the label and the disabled token of a cell at its rank and the enabled token of its name at the rank zero, and the enabled tokens of a mask and the unregistered cells of a set have the laws that the atoms need (`Cells.en`, `Cells.pend`). |
| `WSat.lean` | 417 | The ghost state of invariants as a component of the world (`InvIn`), its atoms with their laws (`tagAt`, `ownE`, `ownD`, `pend`), and world satisfaction over a set of cells at a decoder (`wsat`), which holds each registered cell closed with its body or open with the enabled token of its name. A label is raw data, read by a decoder that is a parameter of world satisfaction and not of the ghost state, so that the decoder is defined afterwards, by a fixed point that mentions the atoms. |
| `FUpd.lean` | 263 | The masked update under a bound at a decoder, Iris's fancy update with no except-zero (`fupd`), in which invariants are opened and the weakest precondition takes its steps; the full mask is `NSet.univ` under every bound. An update under a bound is one under every larger bound (`fupd_mono_bound`), which `imod` applies (`elimModal_fupd_bound`), and a pure fact proved from a resource is proved with the resource kept (`fupd_pure_keep`). |
| `Fits.lean` | 98 | ★ What lets a masked update be stored at a rank: under the bound `.rank b`, the atoms of the cells below `b`, the enabled tokens of every mask and world satisfaction at a decoder that fits below `b` fit at `b` (`DecBelow`, `fits_wsat`), and so masked updates at every mask fit at every rank from `b` up, above zero, at which their postcondition fits (`fits_fupd_of_le`, `fits_fupd`). Rank inference extends to these updates (`HasRank.fupd`). |
| `Invariants.lean` | 221 | ★ The invariants a client writes: the invariant at a label of a rank in a namespace (`invAt`), allocated from its body, from a body that uses its handle, or open, and opened to the body itself with no later, at every family of labels and interpretation, under every bound that contains its rank and from every mask that contains its namespace. Its native form is at a body whose rank is inferred (`invP`). |
| `FUpdLe.lean` | 118 | The order along which a proof moves to a larger bound and another decoder (`FUpdLe`), along which the weakest precondition is monotone (`ProgramLogic/WeakestPre/Simulation.lean`). A masked update reads its decoder only at the labels of the ranks that its bound contains (`fupd_congr_on`), so an interpretation changed above a rank gives an extension to a larger bound (`fupdLe_below_dec`), as the level above uses (`Model/Formula/Above.lean`). |
| `Soundness.lean` | 116 | The model half of adequacy: a pure fact under a masked update under a bound from the full mask is true, from a premise that holds in some world with the cells under the bound unregistered and every name enabled (`Initial`, `fupd_soundness_of_holds`). The decoder is chosen after a basic update, so it may read the ghost names allocated at the start, and the ownership of a valid base is such a premise (`fupd_soundness`). |
| `Limits.lean` | 147 | What fits at no rank: the handle of an invariant does not fit at the rank of its label (`not_fits_invAt`), so the proof of a proposition stored at a rank cannot assume the handle that stores it. A masked update under the top fits at no rank (`not_fits_fupd_top`), so what is stored is stated under a rank. |
| `Namespaces.lean` | 132 | Iris-Lean's namespaces as the namespaces of invariants: a namespace is read as a set of names (`nclose`, written `↑N`), with Iris-Lean's facts at names (`nclose_subset`, `ndot_ne_disjoint`) and the freshness of allocation as a class of which the full mask and every namespace are instances (`InfiniteNames`). The tactic `solve_ndisj` closes the side conditions on masks and namespaces, `↑N ⊆ E`, `↑N ⊆ E \ ↑N'` and `↑N ## ↑N'`. |
| `Ordinals.lean` | 110 | Rank inference at the ordinals, the ranks of the program logic: a finite ordinal written as a numeral, `Rank.zero` or a `Rank.succ` of one is read as the natural number it is and compared as one (`OrdNat`, `NatLe`), so that instance search finds that a finite rank is below another and that a bound that contains `ω` contains every finite rank (`RankLe.of_ordNat`, `RankIn.of_omega`). A finite rank is computed as a numeral (`RankEq.of_ordNat`). |

### `Model/Knowledge/` (8 files, 781 lines)

*knowledge.* The second foundation: consistent knowledge, with no law of the validity
(`docs/two-foundations.md`, "The second foundation: consistent knowledge";
`docs/consistent-knowledge.md`, "Order theory"), and the predicates of a knowledge that move along
a polarity, which use neither foundation.

| File | Lines | What it is for |
|---|---|---|
| `Knowledge.lean` | 151 | ★ The meaning of a specification that refers to itself when the reference is not monotone: what is known is the meet of the knowledges that the validity generates, consistent with no law of the validity (`Lattice.known`, `Lattice.known_consistent`). A claim is introduced by coinduction (`Lattice.known_coind`), while the validity need have no fixed point. |
| `Cut.lean` | 74 | ★ Knowledge at a cut, which accounts for every consistent knowledge: what is known when knowledge is read below the cut and only what is below it is valid (`Lattice.knownAt`), consistent for the validity itself (`Lattice.knownAt_consistent`). The consistent knowledges are exactly those known at a cut (`Lattice.consistent_iff_exists_knownAt`). |
| `Robust.lean` | 127 | Why what is known is defined so: it is the greatest robust knowledge for the generated class (`Lattice.knownAmong_generated`), and no class of admissible knowledges closed under the validity and meets knows more (`Lattice.knownAmong_le_known`). Of the core only knowledge along a well-founded order rests on it. |
| `Strata.lean` | 74 | The meaning of a specification given in strata along a well-founded order, a stratum reading those below exactly and itself robustly (`Lattice.knownStrat`), consistent wherever it is admissible (`Lattice.knownStrat_consistent`). It is a result of the theory on which no theorem of the core rests; `Examples/Model/Knowledge/Strata.lean` instantiates it. |
| `Monotone.lean` | 42 | The comparison with an ordinary coinductive definition: for a monotone validity what is known is the greatest fixed point (`Lattice.known_generated_eq_gfp`), and at the least closed cut the least (`Lattice.knownAt_lfp`). No theorem of the core rests on it, and it is set apart because the rest of the theory assumes no monotonicity. |
| `Measure.lean` | 63 | The closing that the model has, with no step: a knowledge consistent for the measured validity, where a claim uses the claims below it in a well-founded order (`Lattice.measured`), is consistent (`Lattice.le_of_le_measured`). The claims of total correctness rest on it (`ProgramLogic/Knowledge/TotalClaims.lean`). |
| `BIKnowledge.lean` | 56 | ★ Consistent knowledge in a logic, on families of propositions over the claims ordered by entailment claim by claim, which the claims about programs and the theories of the formula layer instantiate. Its rules are introduction and coinduction as entailments, also along a map of claims (`Lattice.known_intro`, `Lattice.known_cofix_map`). |
| `Polarity.lean` | 194 | The calculus by which a proof replaces the knowledge inside a proposition, such as the meaning of a code: a predicate of the knowledge moves along a polarity of its claims when a replacement along it, itself a proposition of the logic, preserves it (`Moves`, `Polarity.replaces`), with one rule per connective. Withdraw and deposit are its uses (`ProgramLogic/Knowledge/Replacement.lean`, `ProgramLogic/Formula/Replacement.lean`). |

### `Model/Combined/` (1 file, 112 lines)

*combined.* Where knowledge meets the tower (`docs/two-foundations.md`, "How they combine: one
induction"), in a directory of its own, as each directory has one foundation.

| File | Lines | What it is for |
|---|---|---|
| `KnownFits.lean` | 112 | ★ The theorem where the foundations meet: if the validity preserves fitting at a rank, every generated knowledge, and so what is known, fits there (`fits_known`). So a body read at what is known is stored at a rank by a label and fits one rank up (`storable_and_fits_known`). |

### `Model/Formula/` (10 files, 1842 lines)

*combined.* The formula layer, one layer above the combination, with no language
(`docs/two-foundations.md` §5): the contracts of a rank written as formulas over two open
signatures, to which libraries add ways of building an assertion (nodes) and kinds of claims
(asks), so that libraries verified apart share one knowledge.

| File | Lines | What it is for |
|---|---|---|
| `Syntax.lean` | 340 | ★ The labels of a formula world: formulas over a signature of nodes and one of asks, with native leaves (`Form`), read at a level at a knowledge (`Level.eval`). A library proves its rules from local laws, a node read by its installed algebra (`Level.reduce`) and an ask as the knowledge at its claim (`Level.eval_ofClaim`), and the reading fits with no proof by the author of a formula (`Level.fits_eval`). |
| `Theory.lean` | 232 | ★ One knowledge for libraries of claims that do not know each other: a theory has a validity at each slot of the asks, and what is known is one for all of them, consistent at the claims of every library at once (`Theory`, `Theory.known_consistent`). A library reasons by the dispatch law (`Theory.valid_inject`), and when every validity preserves fitting what is known fits (`Theory.fits_known`). |
| `Single.lean` | 142 | The theory of one library of claims alone, as in the world of the calls alone or of the stored updates alone (`Signature.single`, `Theory.single`). What is known there restricts to what the installed validity knows (`Theory.restrictLocal_known`), by which a library over a family of claims runs on the calls alone (`ProgramLogic/Formula/CallsAlone.lean`). |
| `Sum.lean` | 315 | The composition of the libraries of the formula layer, the counterpart for the syntax of the product of ghost state: the sum of two signatures (`Signature.sum`, `⊕ₛ`), in which instance search finds a fragment of either part, and the families of the algebras and of the validities of a part, with their sums, from which a level and a theory install each member (`Level.ground_algebraIn`, `Validities.theory_validityIn`). A theory of validities that preserve fitting preserves fitting (`Validities.theory_preservesFits`), and a client names a level and a theory by its signatures alone (`Level.declared`, `Theory.declared`). |
| `Code.lean` | 95 | ★ The form in which a user writes formulas and a library states its rules: a code is a formula with its meaning, a predicate of the knowledge, and the proof that the formula reads as that meaning at every knowledge (`Code`, `Code.read`). The constructors are reducible, so the proof mode and replacement see the meaning, and every formula is a code (`Code.ofForm`). |
| `Connectives.lean` | 174 | The connectives as one fragment of nodes over type codes, read as themselves (`connectives`, `connectivesAlgebra`), so that a contract is written with them; where installed each is a reducible code meaning the connective. It is a fragment for clients: no theorem of the core rests on it. |
| `Binders.lean` | 117 | The type codes over which the quantifiers of the connectives range (`Ty`), open to the type constructors a development adds (`TyOps`), so that a formula quantifies over data, propositions, functions and lists. It is a library for clients, on which no theorem of the core rests; the quantifiers over data hide their lift to the universe of the carrier (`Code.existsData`). |
| `Invariants.lean` | 138 | The invariants of formulas, by which a contract that mentions claims of its own rank is stored: the handle of a code, opened and allocated at every level and knowledge with its meaning as body (`Code.handle`, `Level.inv_acc`). The fragment of handles puts them into the syntax, as codes that ignore the knowledge (`Code.inv`). |
| `Replacement.lean` | 162 | How a library replaces its own claims inside a predicate of the knowledge and leaves the others: a predicate that moves along a polarity goes to a knowledge with the claims of one fragment replaced, and back (`replaceLocal`, `Moves.to_replaceLocal`). The bridges are asked only at the local claims; the calls replace theirs by their plain weakest preconditions (`ProgramLogic/Formula/Replacement.lean`). |
| `Above.lean` | 127 | The level above a level at a knowledge, on which the import of a lower library rests: a level of a higher rank that reads the formulas of the lower ranks as the lower level reads them there (`Level.Above`). Its bound and decoder extend those below (`Level.Above.fupdLe`), which the import of call claims uses (`ProgramLogic/Formula/Import.lean`). |

## 3. The program logic

`ProgramLogic/`, at the ordinals and at the tower's propositions over a base and a ghost state,
`iProp B GF`, and general in the object language, is one weakest precondition against a call
specification, the closing of a call specification, linking and adequacy, claims about stored
programs with their guard, and the libraries of the calls and of the total calls over the formula
layer.

### `ProgramLogic/` (1 file, 38 lines)

The propositions at which the program logic is stated.

| File | Lines | What it is for |
|---|---|---|
| `IProp.lean` | 38 | The propositions of the program logic, `iProp B GF`, the tower's at the ordinals, at which `ProgramLogic/`, `Lib/` and `HeapLang/` state everything, as Iris states its program logic at `iProp Σ`. The ordinals have the limit ranks, and the other types of the model are written at them (`Bound Ordinal.{0}`). |

### `ProgramLogic/WeakestPre/` (11 files, 2930 lines)

The weakest precondition in the tower, over any language, under a bound, at any decoder and
against any call specification; the closing of a call specification, linking, adequacy, the total
weakest precondition, and what fits under a rank.

| File | Lines | What it is for |
|---|---|---|
| `Core.lean` | 367 | The step functional shared by the partial and the total weakest precondition (`wpPre`), Iris's with every later dropped and its masked updates under a bound, so that a rule proved here for any fixed point holds of both. It acts on families over configurations, a mask, an expression and a postcondition (`Conf`), at the program parameters of a language (`ProgramG`). |
| `CallSpec.lean` | 250 | ★ What the weakest precondition is stated against: a call specification gives the operations a program uses without implementing them (`CallSpec`), ordered by inclusion, with the empty one and unions. A step of the weakest precondition may be a call in an evaluation context (`CallSpec.call`), and the licence of a knowledge is a family of them (`CallSpec.family`). |
| `Step.lean` | 339 | ★ The step of which the weakest precondition is the coinduction (`wpStep`): a step of the program or a call of the call specification, and the up-to closure of bind, weakening and a masked update (`wpClo`). The closure does not depend on the call specification and is weakly compatible with the step (`wpClo_wcompatible`), as `gwp` needs. |
| `WeakestPre.lean` | 418 | ★ The weakest precondition of partial correctness with no step index: `gwp`, the generalized parameterized coinduction of one step against a call specification up to the closure, and `pwp` at the empty hypothesis. Coinduction plays the part of Löb induction (`gwp_cofix`), and at the empty hypothesis the weakest precondition is the greatest fixed point of the step (`pwp_eq_gfp`). |
| `TotalWeakestPre.lean` | 203 | Total correctness: the total weakest precondition `twp`, the least fixed point of the step functional, proved by Knaster–Tarski induction (`twp_ind`) where Iris uses Löb induction. It has no call specification of its own, and gives the weakest precondition against every call specification at all hypotheses (`twp_gwp`). |
| `Call.lean` | 139 | ★ How the operations a program calls are implemented, by closing a call specification (`CallSpec.pwp_close`): if each call takes one step against the ambient one into the weakest precondition against both, that weakest precondition holds against the ambient one alone. That step is the guard, and parts that call each other are closed together (`CallSpec.pwp_close_union`). |
| `Simulation.lean` | 226 | Simulation of the weakest precondition along an adjunction (`gwp_sim`), the one proof behind its monotonicity in every parameter at once, the move to a larger bound and another decoder (`pwp_mono_fupdLe`), by which what is stated under a rank is used under every larger bound (`gwp_mono_bound`), and linking. Under a persistent proposition the call specification may change (`gwp_mono_callSpec_persistent`), and so linking frames the handles of a library. |
| `Link.lean` | 285 | Linking with a library the client does not see (`CallSpec.pwp_link`): its call specification is closed, its handles framed and the names of its invariants added to the mask of the client, under the same bound. The side condition is that the ambient calls keep the handles (`CallSpec.Frames`). |
| `Adequacy.lean` | 266 | ★ What a weakest precondition proves about executions, for any language: from an initial premise, under every bound, no reachable thread is stuck and a result of the main thread satisfies its postcondition (`Adequate`, `pwp_adequacy`). The weakest preconditions of a thread pool are kept by its steps (`wptp`), inside the logic. |
| `TotalAdequacy.lean` | 261 | Termination: the total weakest precondition of a thread gives that of its thread pool (`twptp`), which is strongly normalizing under a masked update. From an initial premise a total weakest precondition terminates (`twp_total`). |
| `Fits.lean` | 176 | What lets a weakest precondition be stored in an invariant: under the bound `.rank b`, at a decoder that fits below `b`, the weakest precondition at the empty hypothesis and the total one fit at every rank from `b` up, above zero, at which their program parameters, postcondition and call specification do (`CallSpec.PreservesFits`), at every mask (`fits_pwp`, `fits_twp`). Rank inference ranks one by its bound, program parameters and postcondition (`HasRank.pwp`). |

### `ProgramLogic/Knowledge/` (5 files, 802 lines)

Claims about stored programs (`docs/consistent-knowledge.md`, "Claims"), positions and replacement
(`docs/two-foundations.md`, "Positions and replacement"), claims of total correctness, and claims
at a rank of the tower, which fit there.

| File | Lines | What it is for |
|---|---|---|
| `Claims.lean` | 400 | ★ How a stored program that opens the invariant holding it is specified with no step index: claims about stored programs (`Claims`), valid at a knowledge when the expression takes one step, the guard, into the weakest precondition relative to it. A consistent knowledge closes its licence (`Claims.Consistent.pwp_close`), so a known claim is a weakest precondition against the ambient call specification alone (`Claims.known_plain`). |
| `Positions.lean` | 94 | The rules a client uses for a known claim by its position, alone, left of a wand or on both sides of one, through the plain weakest precondition (`Claims.plain`). None assumes the bridge back to the known claim, which fails in general (`Examples/ProgramLogic/Formula/PlainNotKnown.lean`). |
| `Replacement.lean` | 100 | Replacement at a family of claims, by which a proof exchanges what is known and the plain weakest preconditions inside a proposition: a predicate that moves along a polarity goes from one to the other and back (`Claims.withdraw`, `Claims.deposit`). Each asks a bridge at the claims of one sign only. |
| `TotalClaims.lean` | 102 | Claims of total correctness, where a well-founded order on the claims takes the place of the guard: a claim runs only the claims below it (`Claims.RunsBelow`), and the measured validity closes them (`Model/Knowledge/Measure.lean`). A known claim is a total weakest precondition (`Claims.tknown_total`). |
| `AtRank.lean` | 106 | ★ Where claims meet the tower, so that a claim is stored at the rank whose invariants it opens: for claims at a rank, whose decoder fits below it and whose postconditions fit at it at every knowledge that fits there (`Claims.AtRank`), under the bound of that rank and at every mask, against a call specification that preserves fitting, the validity preserves fitting and what is known fits at the rank (`Claims.AtRank.fits_known`). |

### `ProgramLogic/Formula/` (5 files, 1112 lines)

The library of the calls, the claims about programs, over the formula layer of
`Model/Formula/`: its validity is that of the claims of `ProgramLogic/Knowledge/` frozen at a
knowledge, and a known call runs by the consistency of the call part of what is known. The total
calls are a library beside it.

| File | Lines | What it is for |
|---|---|---|
| `Calls.lean` | 587 | ★ The claims about programs as a library of the formula layer, so that a stored contract may mention them: the calls, whose validity freezes the call claims at a knowledge (`callsValidity`), with the weakest preconditions of a theory (`Theory.gwpAt`, `Theory.wp`). The call part of what is known is consistent, so a known call claim runs as its plain weakest precondition (`Theory.known_plain`), and one guarded rule introduces a call claim from runs of known claims or under another bound and decoder (`Theory.Generated.valid_of_fupdLe`). |
| `TotalCalls.lean` | 195 | The claims of total correctness about programs, a library beside the calls: a total call claim of a measure is valid when it gives its total weakest precondition if the claims of smaller measures give theirs (`totalCallsValidity`). A known one terminates as its total weakest precondition (`Theory.known_total`), and one is introduced with its measure (`Theory.known_of_twp`). |
| `CallsAlone.lean` | 92 | The theory of the calls alone (`callsTheory`), that of the formula world of the examples, where the calls are a family of claims of `ProgramLogic/Knowledge/` that knows what the theory knows (`callsView`, `callsView_known`). So a library written over a family of claims runs on the calls alone. |
| `Replacement.lean` | 129 | Replacement at the call claims of a theory, as at a family of claims: a predicate that moves along a polarity is withdrawn from what is known to what is known with each call claim replaced by its plain weakest precondition (`Theory.plainKnown`, `Theory.withdraw`), and deposited back (`Theory.deposit`). Each asks a bridge at the call claims of one sign. |
| `Import.lean` | 109 | How a library verified at a lower rank is used above: a call claim of the lower level is promoted to the level above, where it reads as below and runs (`Level.promoteCall`). With the calls installed above against a larger call specification, a plain weakest precondition below gives the known promoted claim, at the same mask (`Level.Above.import_plain`). |

## 4. The libraries

`Lib/` holds libraries on the theory, off the critical path: no theorem of `Model/` or
`ProgramLogic/` rests on them. They are the stored masked updates, a second library of claims of
the formula layer, Iris's first-order ghost state, and the heap, which HeapLang and the examples
use.

### `Lib/` (5 files, 814 lines)

The stored masked updates, and Iris-Lean's libraries of first-order ghost state in the base, each
on Iris-Lean's algebra, with Iris-Lean's names and notation.

| File | Lines | What it is for |
|---|---|---|
| `Update.lean` | 161 | A second library of claims beside the calls, with no language, for a masked update stored for later: a stored update is valid when the masked update between its two masks gives its postcondition (`updatesValidity`). A known one runs at what is known (`Theory.storedUpdate_elim`), and not at every generated knowledge (`Examples/Model/Formula/UpdateLimit.lean`). |
| `Token.lean` | 54 | Iris-Lean's tokens at `iProp B GF`, in the base where the finite maps from ghost names to the exclusive unit are a component: a token is allocated at a fresh name and is exclusive (`token_alloc`, `token_exclusive`). It has the rank zero, so an invariant of any rank stores it. |
| `GhostVar.lean` | 151 | Iris-Lean's ghost variables at `iProp B GF`, in the base: fractions of a variable agree on its value, split and combine, and the whole one writes it (`ghostVar_agree`, `ghostVar_update`), with Iris-Lean's notation `γ ↪VAR{dq} a` and its instances of the proof mode. A variable has the rank zero, so an invariant of any rank stores it. |
| `GhostMap.lean` | 303 | Iris-Lean's ghost maps at `iProp B GF`, in the base, found by a class that reads the type of the finite maps off the base (`GhostMapIn`): an authority, the map, and its elements, each of which is in the map (`ghostMap_lookup`) and which the whole authority inserts, deletes and writes (`ghostMap_insert`, `ghostMap_update`). Its propositions have the rank zero. |
| `MonoNat.lean` | 145 | Iris-Lean's monotone natural numbers at `iProp B GF`, in the base: the authority over a number that only grows and its persistent lower bounds (`MonoNat.authOwn_lbOwn_valid`, `MonoNat.own_update`). They have the rank zero. |

### `Lib/Heap/` (2 files, 442 lines)

The heap, ghost state in the base, on an algebra over Iris-Lean's `Auth`.

| File | Lines | What it is for |
|---|---|---|
| `HeapCam.lean` | 170 | The algebra of the heap, on Iris-Lean's authoritative algebra: at every location an authority and fractional points-to fragments of an agreed value (`HeapCam`). A fragment agrees with the authority, and only the whole fragment changes the content (`HeapCam.auth_op_frag_update`). |
| `Heap.lean` | 272 | The heap that HeapLang's program logic is stated with, in the base of every world whose base has the heap algebra as a component (`HeapIn`): the heap interpretation and the points-to assertions are ownership of the algebra at `iProp B GF` (`heapInterp`, `pointsTo`), so their laws are those of the algebra, and they fit at every rank. It gives the initial resources of a run (`exists_heap_init`). |

## 5. HeapLang, and the root of the core

`HeapLang/` is the instance of the program logic at Iris-Lean's HeapLang, the language of the
examples, off the critical path; the rest of the core imports none of it.

### `HeapLang/` (7 files, 1120 lines)

The instance at `iProp B GF`, under every bound, and its adequacy from every initial state.

| File | Lines | What it is for |
|---|---|---|
| `Basic.lean` | 81 | What instantiates the program logic at HeapLang: its program parameters (`heapLangProgramG`), the heap interpretation of the state read as a function (`heapOf`) and `True` as the postcondition of forked threads, with the points-to notation. |
| `Laws.lean` | 355 | The primitive laws of HeapLang proofs, those of the heap operations and of fork, proved once for any pre-fixed point of the step and stated at any call specification and hypotheses (`gwp_load`). After a fork in a context the guarded hypothesis is usable at once (`gwp_fork_ctx`). |
| `Reshape.lean` | 302 | Evaluation contexts by instance search (`Reshape`), so that a proof steps at the first redex with no context written: bind, pure steps and the β-step of a named function. After the β-step the guarded hypothesis is usable at once, so a recursive call is closed by coinduction (`gwp_rec_reshape`). |
| `Total.lean` | 113 | The HeapLang laws for the total weakest precondition: the heap operations and fork, bind, pure steps and the β-step at the first redex, and sequencing (`twp_load`, `twp_bind_reshape`, `twp_seq`). |
| `Tactics.lean` | 163 | Proof-mode tactics for HeapLang goals of the three weakest preconditions alike: pure steps with normalisation (`hl_pure`), the β-step of a named function (`hl_rec`) and a focus on the next redex (`hl_bind`). After a step a guarded hypothesis is usable at once. |
| `HeapLang.lean` | 25 | HeapLang in the program logic as the one import of the examples: the weakest preconditions at the tower's logic under every bound and the five files above, with Iris-Lean's syntax, semantics and evaluation contexts reused as they are. It leaves out `Adequacy.lean`, which fixes the base of the world and the rank of HeapLang's program parameters, and is imported apart. |
| `Adequacy.lean` | 81 | The closed statements of the examples, stated once, under every bound: a closed weakest precondition at the full mask, run from any initial state, leaves no thread stuck and its result satisfies a pure postcondition (`pwp_adequacy_heap`), and a closed total one terminates (`twp_total_heap`). HeapLang's program parameters fit at the least rank (`heapLangProgramRank`), as rank inference asks. |

### The root (1 file, 123 lines)

`Core.lean` imports the core, the files above. `NoStepIndex.lean`, beside the directory,
imports `Core.lean` and the examples.

| File | Lines | What it is for |
|---|---|---|
| `Core.lean` | 123 | The core as one import, the entry of the library: the modules of `Prelude/`, `Model/`, `ProgramLogic/`, `Lib/` and `HeapLang/`, grouped by foundation in the order of `docs/two-foundations.md`. Its build leaves out the examples. |

## 6. The examples

The examples are outside the core, which imports none of them: each file tests one mechanism or
states a limit that justifies a choice of the design, and a closed program ends in a theorem of
safety, termination or result. `Examples/Model/` reaches no language, and
`Examples/Model/Foundations/` uses each foundation alone in the model, then both.

### `Examples/Model/Ranks/` (3 files, 464 lines)

The naturals as ranks, the limit rank ω of the ordinals, and rank inference in `example`s.

| File | Lines | What it is for |
|---|---|---|
| `Naturals.lean` | 37 | The natural numbers as the rank order of the examples that need no limit rank, kept out of the core, which gives the ordinals, with rank inference at their numerals (`RankLe.nat_zero`, `RankLe.nat_succ`). Its instances keep the namespaces of their classes. |
| `Omega.lean` | 37 | The facts at the limit rank ω that the examples use: every finite rank is below the successor of ω, and an existential over a family of unbounded finite ranks has the rank ω (`Ranks.Omega.hasRank_exists`), a rank that instance search cannot find. |
| `RankInference.lean` | 390 | Rank inference at the naturals and the ordinals, by hand only at ω for a body whose rank depends on its bound variable. The rank found is an upper bound, so a local bound changes the invariant a handle denotes (`Ranks.RankInference.defaultHandle_ne_weakenedHandle`). |

### `Examples/Model/Ghost/` (5 files, 743 lines)

Ghost state in use, native labels beside a family of labels, the one-shot cell that other
examples share, and the ghost-state libraries of `Lib/`.

| File | Lines | What it is for |
|---|---|---|
| `Worlds.lean` | 211 | Worlds as products of components found by instance search, so that a library never chooses the world: two or three libraries of ghost state (`Ghost.Worlds.TwoGF`), or native labels beside a family (`Ghost.Worlds.SumGF`). Each opens an invariant under the top, from the full mask, and reads the name of the invariant off adequacy, the last at a decoder chosen after a basic update. |
| `BaseNames.lean` | 103 | Named first-order ghost state in the base: exclusive tokens at fresh ghost names that fit at every rank (`Ghost.BaseNames.fits_tok`), so ghost state of any rank can store them. A base of two components is found by instance search. |
| `Saved.lean` | 176 | Saved propositions in the proof mode: one of rank 2 has rank 3 by instance search, and agreement through a nested one gives back the inner one. A pointer in the base to its name makes a mutable higher-order ghost variable (`Ghost.Saved.AuthPtr.mutableProp_update`). |
| `OneShot.lean` | 97 | The one-shot cell (`Ghost.OneShot`): a resource algebra with an exclusive pending token, which may be shot (`Ghost.OneShot.pending_shot`), and a persistent shot token. Other examples use it as first-order ghost state. |
| `Libraries.lean` | 156 | The ghost-state libraries of `Lib/` at a base composed as a product of the heap algebra and their four algebras, where instance search finds every component and gives every proposition of the libraries the rank zero. A flag set once, an invariant over a token and a ghost variable, a monotone counter and a ghost map are allocated, opened and updated (`Ghost.Libraries.flag_set`, `Ghost.Libraries.counter_tick`). |

### `Examples/Model/Inv/` (2 files, 260 lines)

The invariants of the tower in the proof mode, and in Iris-Lean's namespaces.

| File | Lines | What it is for |
|---|---|---|
| `Tower.lean` | 198 | Invariants of the tower in the proof mode, with the ranks found by instance search and no rank written in a proof: nested ones with disjoint namespaces, under a variable bound and across ω under the top. A masked update stored in an invariant under the bound of a rank runs under every bound that contains that rank (`elimModal_fupd_bound`). |
| `Namespaces.lean` | 62 | Two invariants allocated in two namespaces below one, with the freshness that instance search finds, and opened at once. Every side condition on masks and namespaces is closed by `solve_ndisj`. |

### `Examples/Model/Limits/` (4 files, 268 lines)

The witnesses of the limits that justify the design: what a logic without step-indexing cannot
have, what a decoder cannot read of its own world, and the floor of a handle at the rank of its
label.

| File | Lines | What it is for |
|---|---|---|
| `NegativeFixpoint.lean` | 48 | A limit: no proposition is equivalent to the persistent statement that it entails falsity (`Limits.NegativeFixpoint.no_negative_fixpoint`). So a specification that refers to itself negatively, as a lock holding a program that acquires it, has no solution in general, and the core solves no such equation. |
| `WorldUpdate.lean` | 108 | A limit: an update relative to a world is neither monotone nor antitone in the world (`Limits.WorldUpdate.not_monotone_worldUpd`, `Limits.WorldUpdate.not_antitone_worldUpd`). So an invariant that stores a program is an equation of mixed variance, and knowledge assumes no law of the validity. |
| `Diagonal.lean` | 60 | A limit: at every rank no decoder reads a label as the diagonal, a proposition of its own world (`Limits.Diagonal.ne_diagonal`), so what a decoder reads at the labels of a rank is not every proposition of its world. For an interpretation that reads the native labels the diagonal does not fit at the rank (`Limits.Diagonal.not_fits_diagonal`), as the tower stores at a rank what fits there. |
| `FloorHandle.lean` | 52 | A limit: the floor at a rank of the handle of an invariant at a label of that rank is false (`Limits.FloorHandle.floor_invAt`). So native storage, with or without the floor, holds no body that owns a handle of its own rank. |

### `Examples/Model/Foundations/` (3 files, 418 lines)

The foundations in the model, with no program: each alone, then both.

| File | Lines | What it is for |
|---|---|---|
| `Storage.lean` | 125 | ★ Stratification alone, at three families of labels: with native labels only a rank stores what fits, a label may speak of its own cell, and with no label nothing is stored (`Foundations.Storage.not_storable_emptyInterp`). Native storage is a capability of a family. |
| `TwoClaims.lean` | 50 | ★ Knowledge alone, on the lattice of sets of two claims: the claim valid everywhere is known and the one that refers to itself negatively is not (`Foundations.TwoClaims.second_not_known`). No knowledge is an exact solution, yet what is known exists. |
| `StoredUpdate.lean` | 243 | ★ Both foundations in the model: a masked update, what is known for its validity, is stored at the rank it opens (`Foundations.StoredUpdate.fits_update`) and run by whoever takes it out. The closed instance is `Foundations.StoredUpdate.finish_adequate`. |

### `Examples/Model/Knowledge/` (1 file, 47 lines)

Knowledge along a well-founded order.

| File | Lines | What it is for |
|---|---|---|
| `Strata.lean` | 47 | Two strata of knowledge, the upper one referring to itself negatively: the upper knowledge is what is known for its validity at the lower one (`Knowledge.Strata.upper_eq`). By consistency at both it holds only 0. |

### `Examples/Model/Formula/` (7 files, 1015 lines)

The formula layer with no program: a third party's library of claims, small worlds, levels and
theories from sums of signatures, the stored updates, the library beside them, and a limit of
rewriting.

| File | Lines | What it is for |
|---|---|---|
| `TruthLibrary.lean` | 80 | How a third party adds a library of claims with nothing shared changed: the claims that a formula is true, written once for every theory where they are installed (`Formula.TruthLibrary.Truth`). A known claim gives the formula at what is known (`Formula.TruthLibrary.truth_elim`). |
| `SmallWorlds.lean` | 186 | Tests of the formula layer at small worlds: instance search finds the native label and the ghost state of invariants, and the injections of a fragment compute and are injective. A toy theory with the third party's library (`Formula.SmallWorlds.toyTheory`) has its dispatch law by `rfl` and claims that nest, and a code quantifies over data in `Type` at a level of any universe. |
| `Sums.lean` | 260 | A world whose signatures are sums of signatures of one fragment, with two small libraries beside the handles and the connectives: instance search finds every membership, installed algebra and validity and the fitting of its theory, with no slot type and no proof of its own, and a lemma of the libraries applies there (`Formula.Sums.guard_fact`). The same world is built from its signatures alone, from what the libraries declare. |
| `UpdateWorld.lean` | 139 | The stored updates alone, at a world over the ordinals with the one-shot cell, as a client writes it. From the pending token the stored update that allocates an invariant holding it is known and runs (`Formula.UpdateWorld.allocCell_run`). |
| `UpdateLimit.lean` | 110 | A limit: a stored update is eliminated at what is known and not at every generated knowledge, since where every claim is True the stored update of False would give False (`Formula.UpdateLimit.not_storedUpdate_elim_generated`). Its two masks are read in order. |
| `ThirdParty.lean` | 136 | The third party's library beside the stored updates: at that world the claims of the two libraries nest both ways, and a lemma over every theory with the stored updates holds there and at the stored updates alone (`Formula.ThirdParty.storedUpdate_seq`). |
| `NoRewriteUnderHandle.lean` | 104 | A limit: two formulas that read alike at every knowledge have distinct tags (`Formula.NoRewriteUnderHandle.equal_reading_distinct_tags`). So a child under a handle is not rewritten by its meaning, and allocating a handle owes the meaning of its child. |

### `Examples/ProgramLogic/Basics/` (6 files, 907 lines)

The weakest precondition on small programs, HeapLang's and one rule over any language, ranks
on programs, a call specification of a higher-order operation, and a library linked with a client
that does not see it.

| File | Lines | What it is for |
|---|---|---|
| `HeapLangBasic.lean` | 217 | Weakest preconditions of small HeapLang programs at the tower, under every bound and at every decoder, among them a forked thread, which runs at the full mask, and an invariant whose label depends on the name it is allocated at. A loop is safe by coinduction yet has no total weakest precondition (`Basics.HeapLangBasic.loop_twp_false`). |
| `Nested.lean` | 116 | Ranks on programs, over any language: a weakest precondition stored in an invariant under the bound of its rank is run under every bound that contains that rank, the top included, with no rank written in the proof (`Basics.Nested.nested`). The limit: the bound of a rank does not contain the rank of an invariant that stores a weakest precondition under it. |
| `OrdinalHeap.lean` | 129 | A HeapLang program at the ordinal ranks, whose invariant body holds the handle of an invariant of any finite rank and is ranked by hand at ω. Verified under every bound that contains ω, it is safe from every state under the top (`Basics.OrdinalHeap.counter_safe`). |
| `BackEdge.lean` | 58 | Over any language, a loop whose head is reached again right after its inner program returns satisfies every postcondition (`Basics.BackEdge.loop_pwp`). The conditional lemma shows the shape of the guarded bind rule, whose continuation may use the hypothesis at once. |
| `HigherOrder.lean` | 179 | A call specification of a higher-order operation that uses the weakest preconditions it is given and states its own weakening, so it preserves fitting at a rank. A client whose callback calls it is safe (`Basics.HigherOrder.client_safe`). |
| `HiddenLibrary.lean` | 208 | A client linked with a library it does not see: a counter keeps its cell in a private invariant of the least rank, and the client sees its specification alone. The client runs at the mask of the other names, and linked under the same bound the program at the full mask is safe under the top (`Basics.HiddenLibrary.main_safe`). |

### `Examples/ProgramLogic/Knowledge/` (11 files, 1972 lines)

Claims about stored programs on HeapLang, with no formula language: tasks stored in the
invariants they open, known under the bound of the rank above their heap cell, a callback that
stores itself, an ambient call specification, and the ways to link parts verified apart.
Adequacy takes each closed program under the top.

| File | Lines | What it is for |
|---|---|---|
| `StoredTask.lean` | 323 | Claims at a rank of the tower on HeapLang, with the heap cells as the only labels: a task is a claim known under the bound of the rank above its cell, and it fits there, while the floor of the handle of the cell at its rank is False (`Knowledge.StoredTask.fits_isTask`, `Knowledge.StoredTask.floor_cellInv`). Landin's knot and a task that stores itself are tasks, run under the top and safe from every state (`Knowledge.StoredTask.main_safe`). |
| `KnotFactorial.lean` | 339 | Claims with an argument and a result, on the heap cell of `StoredTask.lean`: Landin's knot computes the factorial by the guard, with no induction (`Knowledge.KnotFactorial.main_safe`). Total claims ordered by the argument give termination (`Knowledge.KnotFactorial.main_total`). |
| `Callback.lean` | 290 | ★ A callback that stores itself in a heap cell and runs the previous occupant is a task by coinduction for one claim, at an arbitrary generated knowledge, and the program that calls it is safe under the top (`Knowledge.Callback.exchange_isTask`, `Knowledge.Callback.demo_safe`). The body of a heap cell at what is known is stored both by its label and natively one rank up, so a client keeps a private proposition next to a task in an invariant of the rank above and runs the task (`Knowledge.Callback.outer_run`). |
| `CallbackDecoder.lean` | 84 | At the least rank, a decoder that reads the knowledge through the floor at the rank above each label is stratified at every knowledge and knows the same tasks as that of the callback, by `same_known_of_fitsAll` (`Knowledge.CallbackDecoder.same_tasks`). Above the least rank the floors need not disappear. |
| `Replacement.lean` | 54 | The rules of one claim by its position, as cases of replacement, in three examples at any family of claims and under every bound. A negative position is deposited with no bridge, and a wand between two claims with a bridge at its output only. |
| `Ambient.lean` | 156 | Claims against an ambient call specification: those of a stored program that calls an operation the knowledge does not implement are known from an ordinary weakest precondition, under every bound and at every decoder. Implementing the operation closes the specification (`Knowledge.Ambient.client_safe`). |
| `Linking.lean` | 127 | A lower library verified against the specification of a callback from above: its claims are known above, under the same bound and decoder, where the known claims about the callback implement its calls. Closed at the increment, it is safe (`Knowledge.Linking.twice_safe`). |
| `Mutual.lean` | 235 | Two parts that call each other, each proved against the calls of the other, linked as operations closed together and as claims of one family. Coinduction knows the family, and its program is safe (`Knowledge.Mutual.nine_safe`). |
| `Reentrant.lean` | 152 | A lower library that runs a callback which re-enters it: in the family above, a call of the callback is a run of the licence, with the step of the lower program as the guard. Coinduction knows both, and the program is safe (`Knowledge.Reentrant.four_safe`). |
| `UnguardedImport.lean` | 98 | A limit: without the guard, importing a weakest precondition whose first step may run the licence makes every claim about the calls of a callback known. Adequacy refutes this at a stuck call, under every bound and at every decoder (`Knowledge.UnguardedImport.not_unguarded`). |
| `LinkingLimit.lean` | 114 | A limit: for two claims known under the top, the licence of what is known is closed but not included in the runs of the known claims at the top knowledge (`Knowledge.LinkingLimit.not_licence_le`). Including a licence above asks more than closing it. |

### `Examples/ProgramLogic/Formula/` (17 files, 2502 lines)

The formula layer at the HeapLang world of the calls (`World.lean`): its formulas as labels and
the readings of native leaves, a client proved once and linked at three worlds, positions and
replacement, the import by the level above, an ambient call specification, the limits, and the
calls and the stored updates in one world (`MixedWorld.lean`). The masked updates and the weakest
preconditions of a level are under its bound (`Level.bound`), where adequacy takes them.

| File | Lines | What it is for |
|---|---|---|
| `World.lean` | 154 | The HeapLang world of the formula examples: ordinal ranks, the handles and connectives as nodes, the calls as the one ask, and the ground level of rank 0, whose bound contains the rank of its invariants (`Formula.World.level`). Its formulas are its labels, and its theory has the calls alone, against the empty ambient call specification. |
| `NativeLeaves.lean` | 173 | The formulas as labels: a native leaf reads as its lift at every knowledge, at a level's rank, below a ground level, and between a level above and the level it imports. An ask or a node of a rank that the level does not read reads as False. |
| `Client.lean` | 156 | The callback of `Knowledge.Callback` on codes, proved once at every level of rank 0 with the connectives and every theory with the calls installed, by the local reduction law. Its safety names no syntax, knowledge or world (`Formula.Client.exchange_safe`). |
| `Link.lean` | 224 | Linking is instantiation: the client is closed at the world of the examples and at a second world with a third party's conjunction and type codes extended by Option (`Formula.Link.exchange_safe`). Nothing relates the two worlds. |
| `Factorial.lean` | 132 | Landin's factorial on codes: the cell is a code whose reading is its meaning, so its author proves no equation of the cell. From every state the program returns 120 (`Formula.Factorial.factorial_safe`). |
| `Positions.lean` | 118 | A wrapper of a callback, whose claim follows from the callback's by a wand between known claims, a mixed position, and by one between plain weakest preconditions, the routes meeting at the output (`Formula.Positions.wrapper_known`, `Formula.Positions.wrapper_wp`). A call that opens no invariant, under the bound of the least rank, gives its known claim (`Formula.Positions.known_of_isolated`), and the converse of the wands needs a bridge. |
| `Decorator.lean` | 211 | Replacement at the meaning of a code: the contract of a decorator, with a negative input and a returned call, moves along a polarity (`Formula.Decorator.moves_contract`). Withdrawn, it needs a bridge unless its input stays known. |
| `CellList.lean` | 63 | A code by recursion on a list of cells, whose equations hold by computation. Every claim in it is positive, so it is withdrawn with no bridge and goes from what is known to every generated knowledge (`Formula.CellList.cells_generated`). |
| `PrivateReader.lean` | 85 | A third party's library in a world of its own: the reader of a cell under a private native invariant of the least rank returns 42 at every interpretation that reads the native labels, under every bound that contains that rank (`Formula.PrivateReader.read`). It imports no formula language. |
| `ImportReader.lean` | 157 | The private reader at the formula world, used at every generated knowledge and imported once by the theory of the level above, at rank 1, under whose bound its invariant is allocated again. A cell holds it next to its imported claim, and the program returns 42 (`Formula.ImportReader.main_safe`). |
| `Ambient.lean` | 195 | An ambient operation in the formula language: known claims of a stored program, imported by the level above and closed by implementing it (`Formula.Ambient.main_safe`). A theory above that knows the operation imports them against the empty specification. |
| `PlainNotKnown.lean` | 187 | A limit: for a load, the plain weakest precondition at what is known does not give the known claim (`Formula.PlainNotKnown.not_known_of_plain`), nor through a wand. The generated top knowledge separates them, since the load is stuck on the empty heap. |
| `PlainNotKnownTask.lean` | 224 | The limit settled: at any theory with the calls, the plain weakest precondition of a call claim at the full mask gives the claim exactly when the claim holds from nothing (`Formula.PlainNotKnownTask.plain_entails_iff`). So it fails for a task that steps on every heap. |
| `NoSameRankImport.lean` | 93 | A limit: within one rank the bound and decoder at the top knowledge do not extend those at what is known (`Formula.NoSameRankImport.not_fupdLe_top`), and the two decoders disagree under every bound that contains the rank 0 (`Formula.NoSameRankImport.not_decAgree_top`). So an import needs a rank above. |
| `MixedWorld.lean` | 135 | The template of a world with two libraries of claims that do not know each other, the calls and the stored updates, at two slots of the asks with one knowledge, their masks sets of names (`Formula.MixedWorld.theory`). Instance search finds the installations. |
| `Integration.lean` | 159 | Claims of the calls and of the stored updates that mention each other, with real resources, each known by introduction. The program runs at what is known by the two eliminations and returns 0 (`Formula.Integration.client_safe`). |
| `MixedLink.lean` | 36 | The callback that stores itself, at the world with the stored updates, by the proof terms that `Link.lean` uses at the world of the calls alone, in two examples. The proofs never mention the stored updates, so a second library leaves them as they are. |

### `Examples/ProgramLogic/QueueLibrary/` (4 files, 499 lines)

The task queue of `Examples/ProgramLogic/Modules/` as a library: its programs, a spin lock, the
queue on the lock, and the queue whose tasks own the handle of their queue.

| File | Lines | What it is for |
|---|---|---|
| `Programs.lean` | 72 | The HeapLang programs of the task queue, a spin lock and a list in a cell with a forked worker (`QueueLibrary.Programs.take`). The next files verify them once, at any ranks and any base with a heap. |
| `Lock.lean` | 141 | A spin lock opened by an accessor, with acquisition and release proved once per accessor against every call specification (`QueueLibrary.Lock.gwp_acquire`). An invariant at a label read as the lock body is an accessor under every bound that contains its rank, at any family of labels. |
| `LockedQueue.lean` | 136 | The queue on a lock, for any element predicate: putting and taking are proved once from an accessor of the lock whose resource is the content of the queue (`QueueLibrary.LockedQueue.gwp_take`). The programs never look at an element. |
| `TaskQueue.lean` | 150 | The task queue at a decoder and a task predicate: its handle is an invariant at a label read as the lock over the tasks, so a task may own its queue's handle, under every bound that contains the rank of the label. If every task runs at the full mask, the worker runs for ever (`QueueLibrary.TaskQueue.Layout.worker_spec`). |

### `Examples/ProgramLogic/Modules/` (11 files, 1283 lines)

A task queue, its clients and the authors of its callbacks, verified apart, none of whom sees a
knowledge (`docs/two-foundations.md`, "What a user gets"). The contracts of the queue are safety
contracts: what runs is safe and, if the main thread returns, its value is as stated; a backend
that discards every task satisfies them.

| File | Lines | What it is for |
|---|---|---|
| `Contracts.lean` | 141 | The public contracts of a task queue and its jobs, structures of Prop over an abstract weakest precondition, queue handle and task predicate (`Modules.Contracts.Jobs`). They name no rank, invariant or knowledge, and a module that needs one takes it as a hypothesis. |
| `Registration.lean` | 84 | The registration rule: a callback whose body is safe at every instance of the program logic where the queue's contracts hold is a task (`Modules.Registration`). Uniform in the bound and the decoder, the body cannot open an invariant it names. |
| `Facade.lean` | 48 | The facade of the jobs, from the contract of sending and the three providers by entailments alone (`Modules.Facade.packageJobs`). The same theorem packages the jobs of the queue by knowledge and those of the mailbox. |
| `Application.lean` | 75 | The ordinary client: a program that creates a queue, schedules a counter and a pump through the facade, runs the queue and returns 37 (`Modules.Application.application_wp`). It sees only the contracts, so both backends link this one proof. |
| `Providers.lean` | 116 | The pump, the counter and the adapter, each made a task by one use of the registration rule from its body proved from the contracts alone, under every bound and at every decoder (`Modules.Providers.registerCounter`). Each body uses one hypothesis: polling, sending or calling. |
| `Mailbox.lean` | 325 | A second backend of the contracts, with an invariant per queue and no knowledge: one mailbox per queue, whose tasks are a closed grammar of jobs (`Modules.Mailbox.Job`) under a stratified interpretation. It gives the providers and every contract, polling by the coinduction of the weakest precondition (`Modules.Mailbox.poll`). |
| `MailboxLink.lean` | 34 | The facade and the application, proved once against the contracts, linked on the mailbox with no registration (`Modules.MailboxLink.application_safe`). From every state no thread is stuck, and a value of the main thread is 37. |
| `MailboxLimit.lean` | 72 | A limit: the mailbox meets every contract of the queue and every job but rejects the safe callback that does nothing. So registration does not follow from the contracts of the jobs (`Modules.MailboxLimit.no_registration`). |
| `Queue.lean` | 186 | The queue by knowledge at every theory with the calls: a task is a claim, and the body of the queue's invariant is a code whose formula is its label (`Modules.Queue.layout`). The operations hold at every knowledge under the bound of the level and give the contracts at what is known, and the registration rule is proved by the coinduction of what is known (`Modules.Queue.groupRegistration`). |
| `QueueLink.lean` | 55 | The client proofs linked on the queue by knowledge with its registration rule, safe from every state (`Modules.QueueLink.application_safe`). The queue also takes a task registration cannot admit, a callback opening the invariant of its cell, put into a queue by `Send` (`Modules.QueueLink.scheduleExchange`). |
| `RegistrationPair.lean` | 147 | Two callbacks with different preconditions that put each other into the queue, so that a cell passes between them, their bodies proved under every bound and at every decoder, registered together over Bool (`Modules.RegistrationPair.register_pair`). On the queue by knowledge the program is safe (`Modules.RegistrationPair.main_safe`). |

## What is not here

What the package does not have is listed once, in `docs/two-foundations.md` §6, "What you will
not find"; the limits of the logic are stated beside what they limit, as the README's "Limits"
says.

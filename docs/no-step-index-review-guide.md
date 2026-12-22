# Review guide: the package without step-indexing

This guide says which files of `no-step-index/NoStepIndex/` (library `NoStepIndex`) a reviewer
reads and which they need not, and then lists every Lean file once, with its length and, in at
most two sentences, what it is for.

Read `no-step-index/README.md` first, then the design, `docs/two-foundations.md`, whose §7 is the
glossary; `docs/consistent-knowledge.md` gives the knowledge foundation in full, with its proofs
on paper, and `docs/no-step-index-usage.md` says how to use the logic.

## 1. What to read

**The critical path is `Model/`, `ProgramLogic/` and `IProp.lean`.** These hold the theory, and
only the theory: the logic with no step index, the tower and its invariants, consistent
knowledge, the formula layer, the weakest precondition, claims about stored programs, adequacy.
A reviewer reads them, in the order of §2. Nothing else in the package needs to be read to
review the theory: it is notation and tactics, results the interface does not use, the instance
at HeapLang, libraries, case studies and tests.

| Part | Where | Files | Lines | To read |
|---|---|---|---|---|
| **the critical path** | `Model/`, `ProgramLogic/`, `IProp.lean` | 59 | 11377 | **the definitions and the statements, in the order of §2** |
| facts about Iris-Lean | `Prelude/` | 1 | 140 | no: lemmas on Iris-Lean's types |
| notation and the proof mode | `ProofMode/` | 5 | 1012 | no: how a statement is written and proved, not what holds |
| extensions of the theory | `Extensions/` | 15 | 2055 | no: results that no file of the path and no rule of the interface uses |
| libraries on the theory | `Lib/` | 5 | 1065 | no: first-order ghost state and the heap |
| HeapLang and the interface | `HeapLang/` without `Lib/` | 16 | 4899 | no; the statements of five files show what a user writes (below) |
| verified libraries | `HeapLang/Lib/` | 19 | 2964 | no; one is an example (below) |
| the umbrella | `Core.lean` | 1 | 139 | no: a list of imports |
| case studies | `Examples/` | 19 | 2728 | no; five are examples (below) |
| tests | `Tests/` | 62 | 10652 | no: nothing imports them |
| limits | `Limits/` | 11 | 1086 | no; each is a counterexample to a rule one might expect (below) |
| off the path | all but the first row | 154 | 26740 | |
| the package | | 213 | 38117 | |
| marked ★ | on the path | 24 | 5651 | first (§2) |

### Where the boundary lies

Four facts make the boundary, and a check holds each (`scripts/check-all.sh` runs them):

1. **It is a boundary of directories.** A file is on the path exactly when it is under `Model/`
   or `ProgramLogic/`, or is `IProp.lean`. No file there is marked as an exception
   (`scripts/check-guide.py`).
2. **The path is closed.** A file of the path imports files of the path, `Prelude/Iris.lean`,
   Iris-Lean and Lean's libraries, and no other file of the package. So the path builds alone,
   and nothing off it is needed to follow it (`scripts/check-layers.py`, the table of layers).
3. **The path holds nothing the interface does not rest on.** Every file of the path is imported,
   directly or through other files, by the interface `HeapLang/Sig/` (`scripts/check-layers.py`,
   R9). The theory that the interface does not use is in `Extensions/`; the notation, the tactics
   and the proof-mode instances of the general layer are in `ProofMode/`.
4. **The path says what the closing theorems mean.** The statements of `Sig.triple_adequacy`,
   `Sig.wp_adequacy` and `Sig.twp_total` unfold to definitions of the path and, off it, only to the
   signature (`HeapLang/Sig/Basic.lean`), the heap (`Lib/Heap/Heap.lean`) and HeapLang's state
   (`HeapLang/Basic.lean`, `HeapLang/Adequacy.lean`), beside Iris-Lean's HeapLang.
   `scripts/StatementBase.lean` computes them and prints them by file: for `Sig.triple_adequacy`,
   291 definitions of the package, 243 in 44 files of the critical path and 48 in 4 files beside it.

### Inside a file of the path

Read the module docstring, the definitions and the statements of the theorems. The proofs need no
reading for trust: Lean checks them, and the gate finds no `sorry` and no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`. Of the 11,377 lines of the path, about 4,700 are definitions
and statements, 2,700 are proofs, and the rest is comments and blank lines.

### The theory in use

For a reader who wants to see what the theory gives a user, after the path and in this order;
none of it is needed to review the theory.

- **The interface**, the statements of five files of `HeapLang/Sig/`: the signature and its
  propositions (`Basic.lean`), invariants (`Invariants.lean`), triples (`Triple.lean`), claims
  about stored programs (`Claims.lean`), adequacy (`Adequacy.lean`).
- **One library**, the lock: its interface, `HeapLang/Lib/Lock.lean`, and the spin lock,
  `HeapLang/Lib/SpinLock.lean`.
- **One case study of each kind**: a client of a library, `Examples/LockClient.lean`; a stored
  program that runs the invariant that holds it, `Examples/Callback.lean`; recursion through
  the heap, partial and total, `Examples/EvenOdd.lean`; a lock whose resource holds a lock and a
  program that takes both, `Examples/LockedCallback.lean`; a node that a user adds to the
  syntax, `Examples/RecursiveMailbox.lean`.
- **The limits**, `Limits/`: each file states and proves what the logic cannot have, and is
  cited from the side condition it explains.

## 2. The critical path

The path, in the order of its tables:

| Directory | What it holds | Builds on, of the path |
|---|---|---|
| `Model/Order/` | complete lattices, their fixed points, parameterized coinduction | nothing |
| `Model/Logic/` | the logic with no step index, ownership through a component | nothing |
| `Model/Tower/` | ranks, the tower of worlds, fitting at a rank, rank inference | `Model/Order/`, `Model/Logic/` |
| `Model/Ghost/` | ghost state in the tower, labels, saved propositions | `Model/Tower/` |
| `Model/Inv/` | world satisfaction, the masked update, invariants, the ordinals as ranks | `Model/Logic/`, `Model/Tower/`, `Model/Ghost/` |
| `Model/Knowledge/` | validities, what is known, the cut, the measure | `Model/Order/` |
| `Model/Combined/` | what is known fits at a rank | `Model/Tower/`, `Model/Ghost/`, `Model/Knowledge/` |
| `Model/Formula/` | the syntax of stored propositions: nodes, asks, theories, codes | `Model/Inv/`, `Model/Knowledge/`, `Model/Combined/` |
| `IProp.lean` | the propositions of the program logic: the tower's, at the ordinals | `Model/Inv/` |
| `ProgramLogic/WeakestPre/` | the weakest preconditions, call specifications, adequacy | `Model/Order/`, `Model/Tower/`, `Model/Inv/`, `IProp.lean` |
| `ProgramLogic/Knowledge/` | claims about stored programs | `Model/Order/`, `Model/Knowledge/`, `Model/Combined/`, `ProgramLogic/WeakestPre/` |
| `ProgramLogic/Formula/` | the calls and the total calls, as asks of the formula layer | `Model/Formula/`, `ProgramLogic/Knowledge/` |

`scripts/check-layers.py` holds this table of imports exactly, and prints it.

A directory of `Model/` has one foundation, which `scripts/check-layers.py` checks (R6) and its
heading below names: *common* (neither), *ranks*, *knowledge* or *combined*. The two foundations
are separate in the model and meet in `Model/Combined/` and `Model/Formula/`; the program logic
uses both.

### The order of reading

The tables below list the path bottom-up: a file comes after every file of the path that it
imports, so a reader who takes them in order meets only what is already read. The files marked
★ carry the definitions and the main theorems; read first, in this order, they are the theory
in 24 files, and the other files of the path are the rules and the lemmas between them.
`docs/two-foundations.md` §6 says what to look at in each.

1. The logic with no step index: `Model/Logic/Pred.lean`.
2. Stratification: the tower, fitting, the labels of a rank, saved propositions:
   `Model/Tower/World.lean`, `Model/Tower/Fits.lean`, `Model/Ghost/Labels.lean`,
   `Model/Ghost/Saved.lean`.
3. Invariants: the masked update, the invariants, what of them fits at a rank:
   `Model/Inv/FUpd.lean`, `Model/Inv/Invariants.lean`, `Model/Inv/Fits.lean`.
4. Consistent knowledge: `Model/Knowledge/Knowledge.lean`, `Model/Knowledge/Cut.lean`,
   `Model/Knowledge/BIKnowledge.lean`.
5. Where the two foundations meet: `Model/Combined/KnownFits.lean`.
6. The formula layer: syntax, theories, codes and their meaning: `Model/Formula/Syntax.lean`,
   `Model/Formula/Theory.lean`, `Model/Formula/Code.lean`, `Model/Formula/Meaning.lean`.
7. The weakest precondition: call specifications, one step, the coinduction, the closing of a call
   specification, adequacy: `ProgramLogic/WeakestPre/CallSpec.lean`,
   `ProgramLogic/WeakestPre/Step.lean`, `ProgramLogic/WeakestPre/WeakestPre.lean`,
   `ProgramLogic/WeakestPre/Call.lean`, `ProgramLogic/WeakestPre/Adequacy.lean`.
8. Claims about stored programs, at a rank, and the calls of the formula layer:
   `ProgramLogic/Knowledge/Claims.lean`, `ProgramLogic/Knowledge/AtRank.lean`,
   `ProgramLogic/Formula/Calls.lean`.

Rows give the file, relative to the directory of its table, its length and what it is for; the
module docstring of a file gives its idea and names its main statements, where it has some.
Names drop `NoStepIndex.`, and `Formula.` in the formula layer.


### `Model/Order/` (2 files, 631 lines)

*common.* The order theory under knowledge and the weakest precondition: complete lattices and
their fixed points, and parameterized coinduction up to a closure.

| File | Lines | What it is for |
|---|---|---|
| `Lattice.lean` | 272 | The order theory on which knowledge (`Model/Knowledge/`), the weakest preconditions and the fixed points that fit (`Model/Tower/FitsFix.lean`) are built: a minimal class of complete lattices, as there is no Mathlib here, with Knaster–Tarski (`Lattice.lfp`, `Lattice.gfp`). Families of propositions form one under entailment, and a family has an image along a map of its index, at which coinduction along a map is stated (`Lattice.image_le_iff`). |
| `GPaco.lean` | 359 | The coinduction of which the weakest precondition is an instance (`Lattice.gpaco`, after the Coq library paco): a greatest fixed point with one hypothesis usable at once and one after a step, up to a closure, carried along a map by simulation. Its closing theorem asks no compatibility of the closure, and is how a call specification is closed (`Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`). |

### `Model/Logic/` (3 files, 760 lines)

*common.* The base logic with no step index, of which the propositions of the tower are an
instance, and ownership through a component.

| File | Lines | What it is for |
|---|---|---|
| `Pred.lean` | 209 | ★ The model of the logic with no step index, Iris-Lean's uniform predicates without the index: upward-closed predicates on a unital resource algebra, true only at valid elements (`Pred`). The propositions of the tower are an instance, and later files reason through one characterization per connective (`Pred.sep_holds`). |
| `BI.lean` | 175 | The predicates form a separation logic with a basic update (`Pred.instBI`), so the proof mode of Iris-Lean applies. It is sound: a valid pure proposition is true, also under a basic update, and false is not valid (`Pred.consistency`). |
| `Own.lean` | 376 | How a library owns ghost state in a world whose algebra it does not choose: its algebra is a component of the world's, owned through it (`Component`, `ownOf`) or under a ghost name (`ownNamed`), with Iris-Lean's laws of `iOwn` (`ownNamed_alloc`). The laws are proved once for every component, and the ghost state of the tower (`Model/Ghost/`), the libraries of `Lib/` and the premise of adequacy use them. |

### `Model/Tower/` (5 files, 956 lines)

*ranks.* The first foundation: the stratified world, its propositions, the storage test and rank
inference (`docs/two-foundations.md` §2).

| File | Lines | What it is for |
|---|---|---|
| `Rank.lean` | 64 | The index of the tower, the parameter `I` of every file of stratification: a well-founded linear order with binary maxima, a successor above every rank and a least rank, on the order classes of core Lean (`Rank`). The ordinals are the instance at which the program logic is stated (`IProp.lean`); the tests of the model add the naturals (`Tests/Model/Ranks/Naturals.lean`). |
| `World.lean` | 326 | ★ The tower, which lets the ghost state of a rank hold propositions about the world below it: by well-founded recursion on the rank, the carrier predicates below a rank and the world, a base with ghost state at every rank (`Carrier`, `World`). The base holds what no stored proposition mentions, such as the heap, so owning it fits at every rank; the storage test rests on the laws of projecting, sectioning and gluing worlds. |
| `Fits.lean` | 307 | ★ The one type of propositions, with no rank (`IProp`), and the storage test that decides what the ghost state of a rank may hold: a proposition fits at a rank when it observes only the world below it (`Fits`). What fits is exactly the lift of a unique carrier predicate (`fits_iff_exists_lift`), and fitting is closed under every connective. |
| `FitsFix.lean` | 62 | What gives the weakest preconditions their rank (`ProgramLogic/WeakestPre/Fits.lean`): the fixed points of a monotone operator that preserves fitting at a rank fit there (`fits_gfp`, `fits_lfp`). The program logic uses the form relative to a set of indices, as only some postconditions fit (`fits_gfp_on`). |
| `HasRank.lean` | 197 | Rank inference, which spares a client the proofs of fitting: a rank at which a proposition fits, an upper bound found by instance search, with one instance per connective and that of each atom beside it (`HasRank`). Ranks are computed and compared by instance search too (`RankEq`, `RankLe`), and the numerals of each rank type by its own instances (`Model/Inv/Ordinals.lean` at the ordinals). |

### `Model/Ghost/` (5 files, 929 lines)

*ranks.* Ghost state in the tower: its two components, the base and the ghost state of a rank,
ghost names in them, families of labels and saved propositions. Every ownership is `ownOf` at a
component, with the laws of `Model/Logic/Own.lean`; what is proved here is where each fits.

| File | Lines | What it is for |
|---|---|---|
| `Base.lean` | 65 | Where first-order ghost state and the heap live: the base as a component of the world, whose components a library asks for (`Component.base`, `ownBaseIn`). It holds no proposition, so its ownership fits at every rank, the least included (`fits_ownBase`). |
| `In.lean` | 167 | Where higher-order ghost state lives: the ghost state of a rank as a component of the world (`Component.point`), in which a library finds its own constructor by instance search (`GhostIn`). Ownership at a rank fits above it and not at it (`not_fits_ownIn`). |
| `Named.lean` | 86 | Ownership under a ghost name in the tower, by which a library allocates instances of its ghost state: in the ghost state of a rank, where it fits above that rank and not at it (`own`), and in the base, where it fits at every rank (`ownBaseNamed`). |
| `Labels.lean` | 191 | ★ How a rank stores propositions, also about its own ghost state: by labels of a family the client chooses (`LabelAt`), read by an interpretation given after the tower is built, stratified when each meaning fits one rank up (`Stratified`). An interpretation that reads native labels stores all that fits (`storable_of_fits`), so native storage is a capability of a family. |
| `Saved.lean` | 420 | ★ Saved propositions and predicates, Iris-Lean's fractional ones, the first library that stores propositions, with no invariant: a label under a ghost name that an interpretation reads (`savedProp`, `savedPred`). Allocation is a basic update and agreement is equality, with no later (`savedProp_agree`), and one of a rank does not fit at it (`not_fits_savedProp`). |

### `Model/Inv/` (10 files, 1794 lines)

*ranks.* Invariants, a library over the tower and its ghost state, as Iris-Lean's is over
`IProp GF`: plain definitions in the logic of the tower and one class, `InvIn`, that a world has
the ghost state of invariants (`docs/two-foundations.md` §2). Every statement is under a bound;
the sets of cells under it are the inside of the library.

| File | Lines | What it is for |
|---|---|---|
| `Bound.lean` | 186 | The words of the library: names, masks and namespaces as sets of names (`NSet`, `Name`), cells, and the bound that a statement is under, a rank or the top, whose cells are those of rank below it (`Bound`, `below`). The side conditions of the rules are classes found by instance search, that a bound contains a rank and that one bound is at least another (`RankIn`, `BoundLe`), and under the top every `RankIn` holds, so a closed proof writes no rank. |
| `Cells.lean` | 171 | The resource algebra of the cells, the ghost state of invariants at one rank: for each name a one-shot label and a disabled and an enabled token (`Cell`, `Cells`). The tower keeps the label and the disabled token of a cell at its rank and the enabled token of its name at the rank zero, and the enabled tokens of a mask and the unregistered cells of a set have the laws that the atoms need (`Cells.en`, `Cells.pend`). |
| `WSat.lean` | 381 | The ghost state of invariants as a component of the world (`InvIn`), its atoms with their laws (`tagAt`, `ownE`, `ownD`, `pend`), and world satisfaction over a set of cells at a decoder (`wsat`), which holds each registered cell closed with its body or open with the enabled token of its name. A label is raw data, read by a decoder that is a parameter of world satisfaction and not of the ghost state, so that the decoder is defined afterwards, by a fixed point that mentions the atoms. |
| `FUpd.lean` | 330 | ★ The masked update under a bound at a decoder, Iris's fancy update with no except-zero (`fupd`), in which invariants are opened and the weakest precondition takes its steps; the full mask is `⊤` under every bound. An update under a bound is one under every larger bound (`fupd_mono_bound`), which `imod` applies (`elimModal_fupd_bound`), and a pure fact proved from a resource is proved with the resource kept (`fupd_pure_keep`). |
| `Fits.lean` | 88 | ★ What lets a masked update be stored at a rank: under the bound `.rank b`, the atoms of the cells below `b`, the enabled tokens of every mask and world satisfaction at a decoder that fits below `b` fit at `b` (`DecBelow`, `fits_wsat`), and so masked updates at every mask fit at every rank from `b` up, above zero, at which their postcondition fits (`fits_fupd_of_le`, `fits_fupd`). Rank inference extends to these updates (`HasRank.fupd`). |
| `Invariants.lean` | 198 | ★ The invariants a client writes: the invariant at a label of a rank in a namespace (`invAt`), allocated from its body, from a body that uses its handle, or open, and opened to the body itself with no later, at every family of labels and interpretation, under every bound that contains its rank and from every mask that contains its namespace (`invAt_alloc_open`, `invAt_acc`). Its native form is at a body whose rank is inferred (`invP`). |
| `FUpdLe.lean` | 101 | The order along which a proof moves to a larger bound and another decoder (`FUpdLe`), along which the weakest precondition is monotone (`ProgramLogic/WeakestPre/Simulation.lean`). A masked update reads its decoder only at the labels of the ranks that its bound contains (`fupd_congr_on`), so an interpretation changed above a rank gives an extension to a larger bound (`fupdLe_below_dec`), as the level above uses (`Extensions/Model/Formula/Above.lean`). |
| `Soundness.lean` | 109 | The model half of adequacy: a pure fact under a masked update under a bound from the full mask is true, from a premise that holds in some world with the cells under the bound unregistered and every name enabled (`Initial`, `fupd_soundness_of_holds`). The decoder is chosen after a basic update, so it may read the ghost names allocated at the start, and the ownership of a valid base is such a premise (`fupd_soundness`). |
| `Limits.lean` | 137 | What fits at no rank: the handle of an invariant does not fit at the rank of its label (`not_fits_invAt`), so the proof of a proposition stored at a rank cannot assume the handle that stores it. A masked update under the top fits at no rank (`not_fits_fupd_top`), so what is stored is stated under a rank. |
| `Ordinals.lean` | 93 | Rank inference at the ordinals, the ranks of the program logic: a finite ordinal written as a numeral, `Rank.zero` or a `Rank.succ` of one is read as the natural number it is and compared as one (`OrdNat`, `NatLe`), so that instance search finds that a finite rank is below another and that a bound that contains `ω` contains every finite rank (`RankLe.of_ordNat`, `RankIn.of_omega`). A finite rank is computed as a numeral (`RankEq.of_ordNat`). |

### `Model/Knowledge/` (4 files, 313 lines)

*knowledge.* The second foundation: consistent knowledge, with no law of the validity
(`docs/two-foundations.md` §3; `docs/consistent-knowledge.md`, "Order theory").

| File | Lines | What it is for |
|---|---|---|
| `Knowledge.lean` | 133 | ★ The meaning of a specification that refers to itself when the reference is not monotone: what is known is the meet of the knowledges that the validity generates, consistent with no law of the validity (`Lattice.known`, `Lattice.known_consistent`). A claim is introduced by coinduction (`Lattice.known_coind`), while the validity need have no fixed point. |
| `BIKnowledge.lean` | 52 | ★ Consistent knowledge in a logic, on families of propositions over the claims ordered by entailment claim by claim, which the claims about programs and the theories of the formula layer instantiate. Its rules are introduction and coinduction as entailments, also along a map of claims (`Lattice.known_intro`, `Lattice.known_cofix_map`). |
| `Cut.lean` | 68 | ★ Knowledge at a cut, which accounts for every consistent knowledge: what is known when knowledge is read below the cut and only what is below it is valid (`Lattice.knownAt`), consistent for the validity itself (`Lattice.knownAt_consistent`). The consistent knowledges are exactly those known at a cut (`Lattice.consistent_iff_exists_knownAt`). |
| `Measure.lean` | 60 | The closing that the model has, with no step: a knowledge consistent for the measured validity, where a claim uses the claims below it in a well-founded order (`Lattice.measured`), is consistent (`Lattice.le_of_le_measured`). The total claims rest on it (`ProgramLogic/Knowledge/TotalClaims.lean`). |

### `Model/Combined/` (1 file, 98 lines)

*combined.* Where knowledge meets the tower (`docs/two-foundations.md` §4), in a directory of its
own, as each directory has one foundation.

| File | Lines | What it is for |
|---|---|---|
| `KnownFits.lean` | 98 | ★ The theorem where the foundations meet: if the validity preserves fitting at a rank, every generated knowledge, and so what is known, fits there (`fits_known`). So a body read at what is known is stored at a rank by a label and fits one rank up (`storable_and_fits_known`). |

### `Model/Formula/` (10 files, 1677 lines)

*combined.* The formula layer, one layer above the combination, with no language
(`docs/two-foundations.md` §5): the contracts of a rank written as formulas over two open
signatures, to which libraries add ways of building an assertion (nodes) and kinds of claims
(asks), so that libraries verified apart share one knowledge; and the codes, a formula with its
meaning, which a user writes as the proposition it means.

| File | Lines | What it is for |
|---|---|---|
| `Syntax.lean` | 294 | ★ The labels of a formula world: formulas over a signature of nodes and one of asks, with native leaves (`Form`), read at a level at a knowledge (`Level.eval`). A library proves its rules from local laws, a node read by its installed algebra (`Level.reduce`) and an ask as the knowledge at its claim (`Level.eval_ofClaim`), and the reading fits with no proof by the author of a formula (`Level.fits_eval`). |
| `Theory.lean` | 178 | ★ One knowledge for libraries of claims that do not know each other: a theory has a validity at each slot of the asks, and what is known is one for all of them, consistent at the claims of every library at once (`Theory`, `Theory.known_consistent`). A library reasons by the dispatch law (`Theory.valid_inject`), and when every validity preserves fitting what is known fits (`Theory.fits_known`). |
| `Code.lean` | 83 | ★ The form in which a library states its rules and a user writes a contract: a code is a formula with its meaning, a predicate of the knowledge, and the proof that the formula reads as that meaning at every knowledge (`Code`, `Code.read`). The constructors are reducible, so the proof mode and replacement see the meaning, and every formula is a code (`Code.ofForm`). |
| `Single.lean` | 113 | The theory of one library of claims alone, as in the world of the calls alone or of the stored updates alone (`Signature.single`, `Validities.single`). What is known there restricts to what the installed validity knows (`Theory.restrictLocal_known`), by which a library over a family of claims runs on the calls alone (`ProgramLogic/Formula/CallsAlone.lean`). |
| `Sum.lean` | 252 | The composition of the libraries of the formula layer, the counterpart for the syntax of the product of ghost state: the sum of two signatures (`Signature.sum`, `⊕ₛ`), in which instance search finds a fragment of either part, and the families of the algebras and of the validities of a part, from which a level and a theory install each member (`Level.ground_algebraIn`, `Validities.theory_validityIn`). A theory of validities that preserve fitting preserves fitting (`Validities.theory_preservesFits`), and a client names a level and a theory by its signatures alone (`Level.declared`, `Theory.declared`). |
| `Connectives.lean` | 159 | The connectives as one fragment of nodes over type codes, read as themselves (`connectives`, `connectivesAlgebra`), so that a contract is written with them; where installed each is a reducible code meaning the connective. It is a fragment for clients: no theorem of the core rests on it. |
| `Binders.lean` | 106 | The type codes over which the quantifiers of the connectives range (`Ty`), open to the type constructors a development adds (`TyOps`), so that a formula quantifies over data, propositions, functions and lists. It is a library for clients, on which no theorem of the core rests; the quantifiers over data hide their lift to the universe of the carrier (`Code.existsData`). |
| `Invariants.lean` | 126 | The invariants of formulas, by which a contract that mentions claims of its own rank is stored: the handle of a code, opened and allocated at every level and knowledge with its meaning as body (`Code.handle`, `Code.handle_acc`). The fragment of handles puts them into the syntax, as codes that ignore the knowledge (`Code.inv`). |
| `Meaning.lean` | 240 | ★ What a user writes where a code is expected, and what a code means: a proposition with a rank in the bound is a code, its native code `↑P` (`Code.ofProp`), and `[p.Means P]` computes by instance search on the syntax of the code `p` the proposition `P` that it means (`Code.Means`). A rule whose body is the meaning of a code states it as `P G` under `[p.Means P]`, so that its hypotheses and goals show what the user wrote (`Code.Means.pred_eq`). |
| `Updates.lean` | 126 | A library of claims beside the calls, with no language, for a masked update stored for later: a stored update is valid when the masked update between its two masks gives its postcondition (`updatesValidity`). A known one runs at what is known (`Theory.storedUpdate_elim`), and not at every generated knowledge (`Limits/Model/UpdateLimit.lean`). |

### The root (1 file, 26 lines)

The propositions at which the program logic is stated.

| File | Lines | What it is for |
|---|---|---|
| `IProp.lean` | 26 | The propositions of the program logic, `iProp B GF`, the tower's at the ordinals, at which `ProgramLogic/`, `Lib/` and `HeapLang/` state everything, as Iris states its program logic at `iProp Σ`. The ordinals have the limit ranks, and the other types of the model are written at them (`Bound Ordinal.{0}`). |

### `ProgramLogic/WeakestPre/` (10 files, 2487 lines)

The weakest precondition in the tower, over any language, under a bound, at any decoder and against
any call specification; the closing of a call specification, adequacy, the total weakest
precondition, and what fits under a rank.

| File | Lines | What it is for |
|---|---|---|
| `Core.lean` | 343 | The step functional shared by the partial and the total weakest precondition (`wpPre`), Iris's with every later dropped and its masked updates under a bound, so that a rule proved here for any fixed point holds of both. It acts on families over configurations, a mask, an expression and a postcondition (`Conf`), at the program parameters of a language (`ProgramG`). |
| `CallSpec.lean` | 241 | ★ What the weakest precondition is stated against: a call specification gives the operations a program uses without implementing them (`CallSpec`), ordered by inclusion, with the empty one and unions. A step of the weakest precondition may be a call in an evaluation context (`CallSpec.call`), and the licence of a knowledge is a family of them (`CallSpec.family`). |
| `Step.lean` | 325 | ★ The step of which the weakest precondition is the coinduction (`wpStep`): a step of the program or a call of the call specification, and the up-to closure of bind, weakening and a masked update (`wpClo`). The closure does not depend on the call specification and is weakly compatible with the step (`wpClo_wcompatible`), as `gwp` needs. |
| `WeakestPre.lean` | 404 | ★ The weakest precondition of partial correctness with no step index: `gwp`, the generalized parameterized coinduction of one step against a call specification up to the closure, and `pwp` at the empty hypothesis. Coinduction plays the part of Löb induction (`gwp_cofix`), and at the empty hypothesis the weakest precondition is the greatest fixed point of the step (`pwp_eq_gfp`). |
| `TotalWeakestPre.lean` | 222 | Total correctness: the total weakest precondition `twp`, the least fixed point of the step functional, proved by Knaster–Tarski induction (`twp_ind`) where Iris uses Löb induction. It has no call specification of its own, and gives the weakest precondition against every call specification at all hypotheses (`twp_gwp`). |
| `Call.lean` | 117 | ★ How the operations a program calls are implemented, by closing a call specification (`CallSpec.pwp_close`): if each call takes one step against the ambient one into the weakest precondition against both, that weakest precondition holds against the ambient one alone. That step is the guard, and parts that call each other are closed together (`CallSpec.pwp_close_union`). |
| `Simulation.lean` | 191 | Simulation of the weakest precondition along an adjunction (`gwp_sim`), the one proof behind its monotonicity in every parameter at once, the move to a larger bound and another decoder (`pwp_mono_fupdLe`), by which what is stated under a rank is used under every larger bound (`gwp_mono_bound`), and linking. Under a persistent proposition the call specification may change (`gwp_mono_callSpec_persistent`), and so linking frames the handles of a library. |
| `Adequacy.lean` | 241 | ★ What a weakest precondition proves about executions, for any language: from an initial premise, under every bound, no reachable thread is stuck and a result of the main thread satisfies its postcondition (`Adequate`, `pwp_adequacy`). The weakest preconditions of a thread pool are kept by its steps (`wptp`), inside the logic. |
| `TotalAdequacy.lean` | 245 | Termination: the total weakest precondition of a thread gives that of its thread pool (`twptp`), which is strongly normalizing under a masked update. From an initial premise a total weakest precondition terminates (`twp_total`). |
| `Fits.lean` | 158 | What lets a weakest precondition be stored in an invariant: under the bound `.rank b`, at a decoder that fits below `b`, the weakest precondition at the empty hypothesis and the total one fit at every rank from `b` up, above zero, at which their program parameters, postcondition and call specification do (`CallSpec.PreservesFits`), at every mask (`fits_pwp`, `fits_twp`). Rank inference ranks one by its bound, program parameters and postcondition (`HasRank.pwp`). |

### `ProgramLogic/Knowledge/` (4 files, 641 lines)

Claims about stored programs (`docs/consistent-knowledge.md`, "Claims"), their positions, claims of
total correctness, and claims at a rank of the tower, which fit there.

| File | Lines | What it is for |
|---|---|---|
| `Claims.lean` | 373 | ★ How a stored program that opens the invariant holding it is specified with no step index: claims about stored programs, each a triple (`Claims`), valid at a knowledge when the precondition gives one step of the expression, the guard, into the weakest precondition relative to it. A consistent knowledge closes its licence (`Claims.Consistent.pwp_close`), so a known claim is a weakest precondition against the ambient call specification alone (`Claims.known_plain`). |
| `Positions.lean` | 83 | The rules a client uses for a known claim by its position, alone, left of a wand or on both sides of one, through the plain weakest precondition (`Claims.plain`). None assumes the bridge back to the known claim, which fails in general (`Limits/ProgramLogic/PlainNotKnown.lean`). |
| `TotalClaims.lean` | 91 | Claims of total correctness, where a well-founded order on the claims takes the place of the guard: a claim runs only the claims below it (`Claims.RunsBelow`), and the measured validity closes them (`Model/Knowledge/Measure.lean`). A known claim is a total weakest precondition (`Claims.tknown_total`). |
| `AtRank.lean` | 94 | ★ Where claims meet the tower, so that a claim is stored at the rank whose invariants it opens: for claims at a rank, whose decoder fits below it and whose postconditions fit at it at every knowledge that fits there (`Claims.AtRank`), under the bound of that rank and at every mask, against a call specification that preserves fitting, the validity preserves fitting and what is known fits at the rank (`Claims.AtRank.fits_known`). |

### `ProgramLogic/Formula/` (4 files, 1065 lines)

The libraries of claims about programs over the formula layer of `Model/Formula/`: the calls,
whose validity is that of the claims of `ProgramLogic/Knowledge/` frozen at a knowledge, and the
total calls beside them. A known call runs by the consistency of the call part of what is known.

| File | Lines | What it is for |
|---|---|---|
| `WeakestPre.lean` | 82 | The words in which the libraries of claims about programs state their rules: the weakest preconditions of a level at a knowledge, under its bound and at its decoder (`Level.gwpAt`, `Level.twpAt`), and the family of claims that a library freezes at a knowledge (`Level.claimsAt`). At a knowledge that fits at the rank above, that family is at that rank, so that its validity and what it knows fit there (`Level.claimsAt_atRank`). |
| `Calls.lean` | 641 | ★ The claims about programs as a library of the formula layer, so that a stored contract may mention them: a call claim is a triple of codes (`Code.tripleClaim`), its validity freezes the call claims at a knowledge (`callsValidity`), and a theory has weakest preconditions at a knowledge and at what is known (`Theory.wpAt`, `Theory.wp`). The call part of what is known is consistent, so a known triple claim runs with the meanings of its codes (`Theory.known_wp_triple`), and one guarded rule introduces a claim from runs of known claims or under another bound and decoder (`Theory.Generated.valid_of_fupdLe`). |
| `TotalCalls.lean` | 263 | The total triple claims, with a measure, a library beside the calls: one is valid when it gives its total weakest precondition if the claims of smaller measures give theirs (`totalCallsValidity`). A known one gives its total weakest precondition at what is known (`Theory.known_total`), and one is introduced with its measure (`Theory.known_of_twp_triple`). |
| `CallsAlone.lean` | 79 | The theory of the calls alone (`callsTheory`), that of the formula world of the tests (`Tests/ProgramLogic/Formula/World.lean`), where the calls are a family of claims of `ProgramLogic/Knowledge/` that knows what the theory knows (`callsView`, `callsView_known`). So a library written over a family of claims runs on the calls alone. |

## 3. Off the path: notation and the proof mode

`Prelude/` holds what the model and the libraries need of Iris-Lean's types and Iris-Lean does not
have, stated in Iris-Lean's namespaces, so that the theory states none of it; it is below the path,
which imports it. `ProofMode/` is how a statement of the general layer is written and proved, as
Iris writes and proves it: no file of the path imports it, and it changes what no statement means.

### `Prelude/` (1 file, 140 lines)

*common.*

| File | Lines | What it is for |
|---|---|---|
| `Iris.lean` | 140 | The facts about Iris-Lean's types that the model and the libraries need and Iris-Lean lacks: the validity and the updates of a singleton of the finite maps of ghost names, on which ownership under a name and the ghost-state libraries rest (`GenMap.singleton_update`), that every positive is the image of a natural number, by which a namespace is a set of names (`Pos.ofNat_toNat_sub_one`), and laws that the heap, the base logic and adequacy use (`HeapView.auth_discard_coreId`, `bupd_exists_intro_trans`). |

### `ProofMode/` (5 files, 1012 lines)

Iris-Lean's namespaces read as masks, with the tactic that proves their side conditions; the
instances by which Iris-Lean's `iinv` opens an invariant of the tower and the invariant of a code;
the notation `code(…)`, which writes a code as the proposition it means, and its printing; and the
coinduction of the weakest precondition as a tactic, `wp_cofix`, in the place of Löb induction.

| File | Lines | What it is for |
|---|---|---|
| `Namespaces.lean` | 119 | Iris-Lean's namespaces as the namespaces of invariants: a namespace is read as a set of names (`nclose`, written `↑N`), with Iris-Lean's facts at names (`nclose_subset`, `ndot_ne_disjoint`) and the freshness of allocation as a class of which the full mask and every namespace are instances (`InfiniteNames`). The tactic `solve_ndisj` closes the side conditions on masks and namespaces, `↑N ⊆ E`, `↑N ⊆ E \ ↑N'` and `↑N ## ↑N'`. |
| `Invariants.lean` | 77 | How Iris-Lean's tactic `iinv` opens the invariants of the model as it opens Iris's: an invariant is an accessor of the proof mode, from a mask to the mask without its namespace (`intoAcc_invAt`, `intoAcc_invP`), and `iinv N` finds it by its namespace among the hypotheses (`intoInv_invAt`). The side condition `↑N ⊆ E` is closed by `solve_ndisj`. |
| `CodeNotation.lean` | 513 | The notation `code(P)`, in which a user writes a code as the proposition it means, as Iris-Lean writes `iprop(P)`: each connective and binder is a constructor of codes, and a leaf is a code or the native code of a proposition with a rank in the bound, refused with its rank otherwise (`Code.elabProp`, `Code.elabRank`). The codes print back in the same form (`Code.delabSep`). |
| `Codes.lean` | 50 | How Iris-Lean's `iinv` opens the handle of a code: the body it gives is what the code means at the knowledge of the goal, as the user wrote it, and not the decoder's reading of the formula (`intoAcc_handle`, `intoInv_handle`). |
| `Cofix.lean` | 253 | The coinduction of the weakest precondition in the form of Iris's Löb induction, and its tactic `wp_cofix`, which replaces Iris-Lean's `iloeb` at every language (`IntoCofix`, `tac_gwp_cofix`). Its hypothesis is the goal at the hypotheses that a step leaves, usable after a step as Iris's `▷ Q` is. |

## 4. Off the path: extensions of the theory

`Extensions/` holds results of the theory that no file of the path imports and no rule of the
interface uses. Its directories are those of the path they extend, with the same foundation, and the
design explains each where it explains the directory: knowledge for a monotone validity, robust
knowledge and knowledge in strata (`docs/consistent-knowledge.md`), the replacement of the knowledge
inside a proposition along a polarity (`docs/two-foundations.md` §5, "Positions and replacement"),
the floor of a proposition at a rank (§2), a level above a level and the import of what holds below
(§5), linking with a hidden library (§3), the exact form of the closing rules, and the guarded rules
for claims, which mention no licence. The retained knowledge keeps the evidence that a proof has at
hand. The tests and the limits use them.

### `Extensions/Model/Knowledge/` (5 files, 504 lines)

*knowledge.* Why what is known is the right definition, and how it reads in two special cases; and
the predicates of a knowledge that move along a polarity, which use neither foundation.

| File | Lines | What it is for |
|---|---|---|
| `Robust.lean` | 120 | Why what is known is defined so: it is the greatest robust knowledge for the generated class (`Lattice.knownAmong_generated`), and no class of admissible knowledges closed under the validity and meets knows more (`Lattice.knownAmong_le_known`). Of the core only knowledge along a well-founded order rests on it. |
| `Strata.lean` | 65 | The meaning of a specification given in strata along a well-founded order, a stratum reading those below exactly and itself robustly (`Lattice.knownStrat`), consistent wherever it is admissible (`Lattice.knownStrat_consistent`). It is a result of the theory on which no theorem of the core rests; `Tests/Model/Knowledge/Strata.lean` instantiates it. |
| `Retained.lean` | 58 | What is known when validity is asked together with the knowledge at hand (`Lattice.retained`), so that evidence is kept from one stage to the next. It is consistent for the validity itself (`Lattice.retained_consistent`) and has all that is known (`Lattice.known_le_retained`). |
| `Monotone.lean` | 76 | The comparison with an ordinary coinductive definition: for a monotone validity what is known is the greatest fixed point (`Lattice.known_generated_eq_gfp`), and at the least closed cut the least (`Lattice.knownAt_lfp`). It also has the introduction rules of the retained knowledge, which are monotone operators (`Lattice.GeneratedRetained.build`), and is set apart because the rest of the theory assumes no monotonicity. |
| `Polarity.lean` | 185 | The calculus by which a proof replaces the knowledge inside a proposition, such as the meaning of a code: a predicate of the knowledge moves along a polarity of its claims when a replacement along it, itself a proposition of the logic, preserves it (`Moves`, `Polarity.replaces`), with one rule per connective. Withdraw and deposit are its uses (`Extensions/ProgramLogic/Knowledge/Replacement.lean`, `Extensions/ProgramLogic/Formula/Replacement.lean`). |

### `Extensions/Model/Tower/` (1 file, 51 lines)

*ranks.*

| File | Lines | What it is for |
|---|---|---|
| `Floor.lean` | 51 | The floor at a rank, the greatest proposition below a given one that fits there (`floor`), which characterises fitting (`fits_iff_floor_eq`) and states limits (`Limits/Model/FloorHandle.lean`). No rule of proofs uses it: a decoder is asked to fit only below the rank in question (`DecBelow`). |

### `Extensions/Model/Formula/` (2 files, 263 lines)

*combined.*

| File | Lines | What it is for |
|---|---|---|
| `Replacement.lean` | 148 | How a library replaces its own claims inside a predicate of the knowledge and leaves the others: a predicate that moves along a polarity goes to a knowledge with the claims of one fragment replaced, and back (`replaceLocal`, `Moves.to_replaceLocal`). The bridges are asked only at the local claims; the calls replace theirs by their plain weakest preconditions (`Extensions/ProgramLogic/Formula/Replacement.lean`). |
| `Above.lean` | 115 | The level above a level at a knowledge, on which the import of a lower library rests: a level of a higher rank that reads the formulas of the lower ranks as the lower level reads them there (`Level.Above`). Its bound and decoder extend those below (`Level.Above.fupdLe`), which the import of call claims uses (`Extensions/ProgramLogic/Formula/Import.lean`). |

### `Extensions/ProgramLogic/WeakestPre/` (2 files, 589 lines)

| File | Lines | What it is for |
|---|---|---|
| `Exact.lean` | 329 | When a weakest precondition against one call specification is below one against another, as equivalences: the target runs each operation of the source (`CallSpec.pwpConf_le_iff`), so the premises of the closing rules of `ProgramLogic/WeakestPre/Call.lean` are necessary too (`CallSpec.pwpConf_union_le_iff`). For a specification by triples each triple is proved against the target alone (`CallSpec.pwpConf_triples_le_iff_target`). |
| `Link.lean` | 260 | Linking with a library the client does not see (`CallSpec.pwp_link`): its call specification is closed, its handles framed and the names of its invariants added to the mask of the client, under the same bound. The side condition is that the ambient calls keep the handles (`CallSpec.Frames`). |

### `Extensions/ProgramLogic/Knowledge/` (3 files, 420 lines)

| File | Lines | What it is for |
|---|---|---|
| `Guarded.lean` | 175 | An introduction rule for claims that mentions no licence: a proof has the triples of the family as the guarded hypothesis of its weakest precondition and runs a claim by the base rule after a step (`Claims.valid_of_guarded`, `Claims.establish`, `Claims.cofix_step`). For claims that do not return, as in a language with no value, the guarded form is validity itself (`Claims.guarded_eq_valid`). |
| `Retained.lean` | 162 | The retained knowledge of a family of claims (`Claims.retained`), whose claims run as known ones do (`Claims.retained_wp`) and fit at the rank of the family (`Claims.AtRank.fits_retained`). A proof captures evidence and resources in a wand between claims that holds at every stage (`Lattice.retainedWand`), or introduces a group of claims by guarded proofs (`Claims.generatedRetained_introduce`). |
| `Replacement.lean` | 83 | Replacement at a family of claims, by which a proof exchanges what is known and the plain weakest preconditions inside a proposition: a predicate that moves along a polarity goes from one to the other and back (`Claims.withdraw`, `Claims.deposit`). Each asks a bridge at the claims of one sign only. |

### `Extensions/ProgramLogic/Formula/` (2 files, 228 lines)

| File | Lines | What it is for |
|---|---|---|
| `Replacement.lean` | 108 | Replacement at the call claims of a theory, as at a family of claims: a predicate that moves along a polarity is withdrawn from what is known to what is known with each call claim replaced by its plain weakest precondition (`Theory.plainKnown`, `Theory.withdraw`), and deposited back (`Theory.deposit`). Each asks a bridge at the call claims of one sign. |
| `Import.lean` | 120 | How a library verified at a lower rank is used above: a call claim of the lower level is promoted to the level above, where it reads as below and runs (`Level.promoteCall`, `Level.Above.known_wp_triple`). A plain weakest precondition below, or a known claim below whose ambient calls run above, gives the known promoted claim (`Level.Above.import_plain_triple`, `Level.Above.import_known`). |

## 5. Off the path: the libraries on the theory

`Lib/` holds Iris's first-order ghost state and the heap, in the base, at `iProp B GF`: no theorem
of `Model/` or `ProgramLogic/` rests on them, and HeapLang, its libraries and the case studies use
them.

### `Lib/` (4 files, 708 lines)

Iris-Lean's libraries of first-order ghost state in the base, each on Iris-Lean's algebra, with
Iris-Lean's names and notation.

| File | Lines | What it is for |
|---|---|---|
| `Token.lean` | 61 | Iris-Lean's tokens at `iProp B GF`, in the base where the finite maps from ghost names to the exclusive unit are a component: a token is allocated at a fresh name and is exclusive (`token_alloc`, `token_exclusive`). It has the rank zero, so an invariant of any rank stores it, and the spin lock uses it. |
| `GhostVar.lean` | 147 | Iris-Lean's ghost variables at `iProp B GF`, in the base: fractions of a variable agree on its value, split and combine, and the whole one writes it (`ghostVar_agree`, `ghostVar_update`), with Iris-Lean's notation `γ ↪VAR{dq} a`. A variable has the rank zero, so an invariant of any rank stores it. |
| `GhostMap.lean` | 350 | Iris-Lean's ghost maps at `iProp B GF`, in the base, found by a class that reads the type of the finite maps off the base (`GhostMapIn`): an authority, the map, and its elements, each of which is in the map (`ghostMap_lookup`) and which the whole authority inserts, deletes and writes (`ghostMap_insert`, `ghostMap_update`). Its propositions have the rank zero. |
| `MonoNat.lean` | 150 | Iris-Lean's monotone natural numbers at `iProp B GF`, in the base: the authority over a number that only grows and its persistent lower bounds (`monoNat_auth_lb_valid`, `monoNat_update`), on which the monotone counter rests. They have the rank zero. |

### `Lib/Heap/` (1 file, 357 lines)

The heap, ghost state in the base, on Iris-Lean's view of a finite map.

| File | Lines | What it is for |
|---|---|---|
| `Heap.lean` | 357 | The heap that HeapLang's program logic is stated with, Iris-Lean's on its algebra (`HeapR`), in the base of every world that has it as a component (`HeapIn`): the heap interpretation and the points-to assertion at a fraction, owned or discarded (`heapInterp`, `pointsTo`), whose laws are those of the view (`pointsTo_persist`, `heap_alloc_big`). Everything has the rank zero, and the initial resources of a run are one construction (`heapInit`, `exists_heap_init`). |

## 6. Off the path: HeapLang and the interface

`HeapLang/` is the instance of the program logic at Iris-Lean's HeapLang. `HeapLang/Sig/` is the
interface: a signature `S : Sig` that a user chooses once, its words and Iris-Lean's notation read
at it. `HeapLang/Lib/` holds the verified libraries, written at the interface. Of these only the
statements of the interface say something a reader of the theory may want (§1, "The theory in use");
the laws of HeapLang's steps, the tactics, the notation and its printing are how proofs are written.

### `HeapLang/` (8 files, 2697 lines)

The instance at `iProp B GF`, under every bound, its tactics and its adequacy from every initial
state.

| File | Lines | What it is for |
|---|---|---|
| `Basic.lean` | 78 | What instantiates the program logic at HeapLang: a base with HeapLang's heap (`HeapLangIn`), the program parameters, whose state interpretation is the heap interpretation of the state's heap (`heapLangProgramG`), and the points-to notation `l ↦{dq} v`, `l ↦ v`, `l ↦□ v`. Both live in the base, so they fit at the least rank (`heapLangProgramRank`). |
| `Array.lean` | 132 | Iris-Lean's points-to of an array, `l ↦∗{dq} vs`, with Iris-Lean's laws under its names (`array`, `array_cons`, `update_array`), on which the laws of the allocation of `n` locations and of the accesses at an offset rest. An array lives in the base, so it has the least rank (`HasRank.array`). |
| `Laws.lean` | 526 | The primitive laws of HeapLang proofs, those of the heap operations, of fork and of arrays, proved once for any pre-fixed point of the step and stated at any call specification and hypotheses (`gwp_load`, `gwp_allocN`). A read takes any fraction of its location, the discarded one included, and no law has a later. |
| `Total.lean` | 167 | The same laws for the total weakest precondition (`twp_load`, `twp_allocN`). |
| `TacticLemmas.lean` | 448 | The lemmas by which the tactics prove a goal of the three weakest preconditions alike at the evaluation context they find, Iris-Lean's `tac_wp_*` (`tac_gwp_read`, `tac_gwp_allocN`). After a step of the program the guarded hypothesis of the coinduction is usable at once (`tac_gwp_bind_guarded`). |
| `Tactics.lean` | 1245 | Iris-Lean's HeapLang tactics under their names, at the three weakest preconditions alike: `wp_pures`, `wp_rec`, `wp_bind`, `wp_load`, `wp_store`, `wp_alloc l with H`, `wp_apply`, `wp_smart_apply`, `wp_fork`, and `pure_step` for the program of a claim. Its module docstring lists where each differs from Iris-Lean's. |
| `HeapLang.lean` | 20 | HeapLang in the program logic as one import: the weakest preconditions at the tower's logic under every bound, the laws, total correctness and the tactics, with Iris-Lean's syntax, semantics and evaluation contexts reused as they are. It leaves out `Adequacy.lean`, which fixes the base of the world and is imported apart. |
| `Adequacy.lean` | 81 | The closed statements of HeapLang programs, under every bound and from every initial state: a weakest precondition at the full mask leaves no thread stuck and its result satisfies a pure postcondition (`pwp_adequacy_heap`), and a total one terminates (`twp_total_heap`). The proof may be given the points-to assertions of the locations that the state holds (`pwp_adequacy_heap_pointsTo`). |

### `HeapLang/Sig/` (8 files, 2202 lines)

The interface. Every word of a signature is an abbreviation of the layer below at the signature,
so the rules of the layers below apply to it with no conversion.

| File | Lines | What it is for |
|---|---|---|
| `Basic.lean` | 339 | What a user chooses once and a library is stated at: a signature `S : Sig` is the extension of the standard core (first-order resources, a ghost constructor, nodes and asks with their algebras and validities) and the rank of its formulas, and a library asks what it needs of it by instance search (`Sig`). Its words are abbreviations of the level's and the theory's, among them the weakest precondition at a knowledge against the calls at that knowledge and the knowledges at which a specification is used (`Sig.gwpAt`, `Sig.wp`, `Sig.Generated`). |
| `Invariants.lean` | 104 | The one invariant of a signature, `S.inv N p` of a code, with Iris's rules at every knowledge and the body what the code means as the user wrote it, opened with no later (`Sig.inv_alloc`, `Sig.inv_acc`, `Sig.inv_alloc_self`), and saved propositions and stored updates at the signature (`Sig.savedProp_alloc`, `Sig.storedUpdate_elim`). Its module docstring maps each rule of Iris's invariants to its counterpart, or says why it has none. |
| `Standard.lean` | 43 | The standard signature, that of a user who adds nothing (`heapSig`), whose named arguments add first-order resources, a ghost constructor, nodes, asks or a rank above `ω`, each by default nothing. What a library asks is found at it from what the user adds (`Sig.BaseOf.component`, `Sig.GFOf.ghostIn`). |
| `Adequacy.lean` | 66 | What a closed proof at a signature gives, from every state: a weakest precondition at what is known with a pure postcondition leaves no thread stuck and its result satisfies the postcondition (`Sig.wp_adequacy`), and a total weakest precondition terminates (`Sig.twp_total`, `Sig.twpAt_total`). The partial forms are at what is known only, where the calls are closed. |
| `Claims.lean` | 352 | The claims a user stores in a code and finds known, written `known(…)`: triple claims, total triple claims with a measure, and stored updates (`Sig.tripleClaim`, `Sig.totalTripleClaim`, `Sig.storedUpdateClaim`). A claim that a knowledge holds runs at it (`Sig.known_wp_triple`), and a claim is introduced by a pure step of its program into a weakest precondition at every generated knowledge, alone, with itself or with a family (`Sig.known_intro_pure_step_triple`, `Sig.known_cofix_pure_step`, `Sig.known_cofix_map_pure_step_triple`). |
| `Notation.lean` | 376 | Iris-Lean's notation read at a signature, with a place for the knowledge and the hypotheses of coinduction: `WP e @ G ; E {{ v, Q }}`, `WP[plain] e {{ v, Q }}`, `inv N P`, `known(c)`, `known[G](c)` and the triples. A proposition is read as a code where a code is expected (`Sig.elabCoeCode`, `Sig.elabInvOrCode`). |
| `Printing.lean` | 655 | The delaborators that print a goal at a signature in that notation, whatever spelling the rules and the tactics leave (`Sig.delabGwp`, `Sig.delabHandle`, `Sig.delabKnown`). A form whose bound or decoder is not a signature's prints as it does without the notation. |
| `Triple.lean` | 267 | Iris-Lean's Texan triple at a signature, a specification usable at every knowledge and every hypotheses of coinduction with no later in its continuation, and the total triple; a proof starts with `wp_start` (`Sig.triple_intro`). A triple at what is known from `emp` with a pure postcondition is adequate (`Sig.triple_adequacy`), so a case study is closed by its triple. |

### `HeapLang/Lib/` (19 files, 2964 lines)

The verified libraries, each at a variable signature `S`: Iris-Lean's libraries of
`Iris/HeapLang/Lib/`, statement by statement, and the task queue with its two implementations. A
library whose clients choose the implementation is an interface, a class (`HeapLang.Lock`,
`HeapLang.RwLock`, `HeapLang.TaskQueue`).

| File | Lines | What it is for |
|---|---|---|
| `Arith.lean` | 77 | Iris-Lean's minimum and maximum of two integers, each specification written as the triple it is, at every mask, with no later and no `Stuckness` argument (`minimum_spec`, `maximum_spec`). |
| `Assert.lean` | 47 | Iris-Lean's assertion and its rule (`wp_assert`), with the rule of the total weakest precondition beside it (`twp_assert`). |
| `Unwrap.lean` | 34 | Iris-Lean's `unwrap` of an option, on the assertion, with its specification as a triple (`unwrap_spec`). |
| `Diverge.lean` | 34 | Iris-Lean's program that runs forever, whose weakest precondition holds at every postcondition by the coinduction of the weakest precondition where Iris-Lean has Löb induction (`wp_diverge`). |
| `NondetBool.lean` | 50 | Iris-Lean's boolean chosen by a race between two threads, the cell shared through an invariant of a points-to (`nondetBool_spec`). |
| `Spawn.lean` | 118 | Iris-Lean's `spawn` and `join`: the result of the thread is stored in the invariant of its cell until it is joined, so its postcondition is a family of codes (`spawn_spec`, `join_spec`). |
| `Par.lean` | 87 | Iris-Lean's parallel composition on `spawn`, written `e₁ ‖ e₂`, whose first postcondition is a family of codes (`par_spec`, `wp_par`). |
| `Counter.lean` | 261 | Iris-Lean's counters, monotone and with contributions, whose loop is proved by `wp_cofix` (`incr_mono_spec`, `incr_contrib_spec`). |
| `Lock.lean` | 87 | The interface of a lock, Iris-Lean's, as a class against which a client is written and which an implementation instantiates (`HeapLang.Lock`). The protected resource is a code, so one interface covers a proposition and a resource that mentions what is known, such as a stored program. |
| `SpinLock.lean` | 177 | Iris-Lean's spin lock, an instance of the interface (`instLock`): the body of its invariant is the code written as the proposition it means (`lockInv`), and taking the lock gives what the protected code means, with no later (`acquire_spec`). Its loop is proved by `wp_cofix`. |
| `TicketLock.lean` | 261 | Iris-Lean's ticket lock, a second instance of the interface (`instLock`), with its ghost state by name in the base (`acquire_spec`, `waitLoop_spec`). |
| `RwLock.lean` | 98 | The interface of a reader-writer lock, Iris-Lean's, whose protected resource is a family of codes indexed by fractions (`HeapLang.RwLock`). |
| `RwSpinLock.lean` | 385 | Iris-Lean's reader-writer spin lock, an instance of that interface (`instRwLock`), with Iris-Lean's ghost state over the fractions of the readers (`acquireReader_spec`, `acquireWriter_spec`). |
| `TaskQueue.lean` | 134 | The interface of a task queue, a class in the manner of the lock's, whose tasks are stored programs that may own the handle of their queue (`HeapLang.TaskQueue`, `put_spec`, `run_spec`). Iris-Lean has no such library; a worker runs the tasks of a queue for ever (`worker_spec`). |
| `LockedQueue.lean` | 200 | A queue on any lock, an instance of the task queue (`instTaskQueue`): a list in a cell under the lock, whose elements are a family of codes (`push_spec`, `pop_spec`). |
| `Mailbox.lean` | 179 | A mailbox, a cell that holds one message or none, the second instance of the task queue (`instTaskQueue`), with no lock (`send_spec`, `take_spec`). |
| `LandinsKnot.lean` | 168 | Iris-Lean's Landin's knot, recursion through the heap with no step index: the invariant of the cell stores the known triple claims of the function it holds, and the knot runs as its functional does, partially and, by a measure, totally (`landinsKnot_spec`, `landinsKnot_total_spec`). |
| `Array.lean` | 259 | Iris-Lean's array library, statement by statement, on the array points-to: freeing, copying, cloning and initialising an array (`arrayFree_spec`, `arrayClone_spec`, `arrayInit_spec`). |
| `Quicksort.lean` | 308 | Iris-Lean's quicksort on lists in the heap, statement by statement, and the closed program that builds, sorts and checks a list, safe from every state (`quicksort_spec`, `sortAndCheck_adequate`). |

### The root, continued (1 file, 139 lines)

`Core.lean` imports the core, the files above. `NoStepIndex.lean`, beside the directory, imports
`Core.lean`, the case studies, the tests and the limits.

| File | Lines | What it is for |
|---|---|---|
| `Core.lean` | 139 | The core as one import, the entry of the library: the modules of `Prelude/`, `Model/`, `ProgramLogic/`, `Lib/` and `HeapLang/`, grouped by foundation in the order of `docs/two-foundations.md`. `lake build NoStepIndex.Core` builds it without the case studies, the tests and the limits. |

## 7. Off the path: the case studies

`Examples/` holds the case studies: programs proved at the interface, at a variable signature or at
one they choose, and closed from every state by the adequacy of a triple (`…_adequate`) or of a
total weakest precondition (`…_terminates`). Each imports only the core and other case studies.

### `Examples/` (17 files, 2493 lines)

| File | Lines | What it is for |
|---|---|---|
| `LockClient.lean` | 168 | A client of a library: two clients written against the interface of a lock and closed at the spin lock, one whose lock protects a proposition and one whose lock protects a code that mentions what is known (`counterClient_spec`, `callbackClient_spec`, `counterClient_adequate`). |
| `TwoLocks.lean` | 129 | The same clients closed at the ticket lock with no change to their proofs, and a client of two locks at two implementations in one signature (`twoLockClient_adequate`). |
| `CounterClient.lean` | 71 | A client of the monotone counter alone, at a signature with the monotone numbers, whose lower bound both threads hold (`counterClient_spec`). |
| `ParClient.lean` | 83 | Two threads in parallel on a counter with contributions, which reads exactly `2` (`parClient_spec`). |
| `RwLockClient.lean` | 152 | A writer and two readers on a reader-writer lock, each reader under a fraction of the lock (`writer_spec`, `reader_spec`, `rwClient_adequate`). |
| `ArrayClient.lean` | 133 | An array made by a function, cloned, read by two threads at halves and freed: a client of the array library and of parallel composition (`arrayClient_spec`, `arrayClient_adequate`). |
| `ReadOnlyCell.lean` | 60 | A cell made read-only by discarding its points-to, `l ↦□ #1`, and read by two threads with no invariant (`readOnlyCell_spec`). |
| `Callback.lean` | 128 | A stored program that runs the invariant that holds it: a callback puts itself in the cell whose task it calls, and the program that calls it loops, safe from every state (`demo_spec`, `demo_adequate`). The invariant of the cell keeps the known claim of the task, where Iris keeps a triple under a later. |
| `StoredTask.lean` | 174 | Tasks that store themselves in the cell of `Callback.lean`, beside a thread that calls what the cell holds, safe however they interleave (`mainPar_adequate`). |
| `EvenOdd.lean` | 234 | Recursion through the heap, partial and total: two functions that call each other through two cells, whose claims are introduced together by coinduction over a family of claims (`parity_known`, `parity_adequate`). Their total claims of a measure give termination (`parity_total_known`, `parity_terminates`). |
| `Reentrant.lean` | 82 | A callback that re-enters its caller, whose specification takes that of the callback as Iris writes it, a triple at every integer in its precondition (`count_spec`, `step_adequate`). |
| `LandinsKnot.lean` | 155 | The factorial by the Landin's knot of the library, partial and total (`factF_spec`, `main_adequate`, `main_terminates`). |
| `Twice.lean` | 263 | A specification that takes the specification of a function as Iris writes it, and four clients, among them a function stored in a cell with its known triple claim and a claim weakened by the consequence (`twice_spec`, `storedClient_adequate`, `aboveClient_adequate`). |
| `NestedLocks.lean` | 154 | Nested invariants: an outer lock protects a cell that holds an inner lock, whose handle the resource of the outer lock stores under its name, by its code, and the inner lock protects a counter (`work_spec`, `nestedLocks_adequate`). Closed with the spin lock outside and the ticket lock inside. |
| `SentHandles.lean` | 158 | The handle of a library as the message of another: a lock pushed through a queue on a lock, three invariants deep, and a join handle, which is not persistent, moved through a mailbox (`sendLock_adequate`, `sendJoin_adequate`). |
| `LockedCallback.lean` | 164 | An invariant nested and impredicative at once: the resource of a lock stores the handle of an inner lock and the known claim of a callback, whose proof takes that same lock, then the inner one, and puts its claim back (`tick_known`, `ticks_adequate`). |
| `RecursiveMailbox.lean` | 185 | A node that a user adds to the syntax: a mailbox of mailboxes, whose predicate Iris writes as a guarded fixpoint, by a node of the user's in the signature, step by step (`mailboxes`, `mailClient_adequate`). |

### `Examples/TaskQueue/` (2 files, 235 lines)

Tasks that put tasks, written once against the interface of a task queue and closed at its two
implementations.

| File | Lines | What it is for |
|---|---|---|
| `Clients.lean` | 181 | Clients written once against the interface of a task queue: tasks whose known claims hold what they own, the handle of the queue among it, so that a task puts tasks, itself among them (`application_spec`, `pairMain_spec`). |
| `Closed.lean` | 54 | The same clients closed at the queue on the spin lock and at the mailbox, from every state (`application_adequate_queue`, `application_adequate_mailbox`). |

## 8. Off the path: the tests and the limits of the model

`Tests/Model/` tests the model with no program; `Limits/Model/` holds the witnesses of the limits of
the model, each a theorem that states what the model cannot have or do.

### `Tests/Model/Ranks/` (3 files, 431 lines)

The naturals as ranks, the limit rank `ω` of the ordinals, and rank inference in `example`s.

| File | Lines | What it is for |
|---|---|---|
| `Naturals.lean` | 34 | The natural numbers as the rank order of the tests that need no limit rank, with rank inference at their numerals (`RankLe.nat_zero`, `RankLe.nat_succ`). Its instances keep the namespaces of their classes. |
| `Omega.lean` | 33 | The facts at the limit rank `ω` that the tests use: every finite rank is below the successor of `ω`, and an existential over a family of unbounded finite ranks has the rank `ω` (`hasRank_exists`), a rank that instance search cannot find. |
| `RankInference.lean` | 364 | Rank inference at the naturals and the ordinals, by hand only at `ω` for a body whose rank depends on its bound variable. The rank found is an upper bound, so a local bound changes the invariant a handle denotes (`defaultHandle_ne_weakenedHandle`). |

### `Tests/Model/Ghost/` (5 files, 722 lines)

Ghost state in use, native labels beside a family of labels, the one-shot cell that other tests
share, and the ghost-state libraries of `Lib/`.

| File | Lines | What it is for |
|---|---|---|
| `OneShot.lean` | 90 | The one-shot cell (`OneShot`): a resource algebra with an exclusive pending token, which may be shot (`pending_shot`), and a persistent shot token. Other tests and limits use it as first-order ghost state. |
| `BaseNames.lean` | 96 | Named first-order ghost state in the base: exclusive tokens at fresh ghost names that fit at every rank (`fits_tok`), so ghost state of any rank can store them. A base of two components is found by instance search. |
| `Worlds.lean` | 194 | Worlds as products of components found by instance search, so that a library never chooses the world: two or three libraries of ghost state (`TwoGF`, `ThreeGF`), or native labels beside a family. Each opens an invariant under the top, from the full mask, and reads the name of the invariant off adequacy. |
| `Saved.lean` | 173 | Saved propositions in the proof mode: one of rank 2 has rank 3 by instance search, and agreement through a nested one gives back the inner one. A pointer in the base to its name makes a mutable higher-order ghost variable (`AuthPtr.mutableProp_update`). |
| `Libraries.lean` | 169 | The ghost-state libraries of `Lib/` at a base composed as a product of the heap algebra and their four algebras, where instance search finds every component and gives every proposition of the libraries the rank zero. A flag set once, an invariant over a token and a ghost variable, a monotone counter and a ghost map are allocated, opened and updated (`flag_set`, `counter_tick`). |

### `Tests/Model/Inv/` (2 files, 235 lines)

The invariants of the tower in the proof mode, and in Iris-Lean's namespaces.

| File | Lines | What it is for |
|---|---|---|
| `Tower.lean` | 175 | Invariants of the tower in the proof mode, with the ranks found by instance search and no rank written in a proof: nested ones with disjoint namespaces, under a variable bound and across `ω` under the top. A masked update stored in an invariant under the bound of a rank runs under every bound that contains that rank (`elimModal_fupd_bound`). |
| `Namespaces.lean` | 60 | Two invariants allocated in two namespaces below one, with the freshness that instance search finds, and opened at once. Every side condition on masks and namespaces is closed by `solve_ndisj`. |

### `Tests/Model/Foundations/` (3 files, 357 lines)

The foundations in the model, with no program: each alone, then both.

| File | Lines | What it is for |
|---|---|---|
| `Storage.lean` | 110 | *ranks.* Stratification alone, at three families of labels: with native labels only a rank stores what fits, a label may speak of its own cell, and with no label nothing is stored (`not_storable_emptyInterp`). Native storage is a capability of a family. |
| `TwoClaims.lean` | 37 | *knowledge.* Knowledge alone, on the lattice of sets of two claims: the claim valid everywhere is known and the one that refers to itself negatively is not (`second_not_known`). No knowledge is an exact solution, yet what is known exists. |
| `StoredUpdate.lean` | 210 | *combined.* Both foundations in the model: a masked update, what is known for its validity, is stored at the rank it opens (`fits_update`) and run by whoever takes it out. The closed instance is `finish_adequate`. |

### `Tests/Model/Knowledge/` (1 file, 44 lines)

Knowledge along a well-founded order.

| File | Lines | What it is for |
|---|---|---|
| `Strata.lean` | 44 | Two strata of knowledge, the upper one referring to itself negatively: the upper knowledge is what is known for its validity at the lower one (`upper_eq`). By consistency at both it holds only 0. |

### `Tests/Model/Formula/` (5 files, 744 lines)

The formula layer with no program: a third party's library of claims, small worlds, levels and
theories from sums of signatures, the stored updates, and the library beside them.

| File | Lines | What it is for |
|---|---|---|
| `TruthLibrary.lean` | 67 | How a third party adds a library of claims with nothing shared changed: the claims that a formula is true, written once for every theory where they are installed (`Truth`). A known claim gives the formula at what is known (`truth_elim`). |
| `SmallWorlds.lean` | 181 | Tests of the formula layer at small worlds: instance search finds the native label and the ghost state of invariants, and the injections of a fragment compute and are injective. A toy theory with the third party's library (`toyTheory`) has its dispatch law by `rfl` and claims that nest, and a code quantifies over data in `Type` at a level of any universe. |
| `Sums.lean` | 248 | A world whose signatures are sums of signatures of one fragment, with two small libraries beside the handles and the connectives: instance search finds every membership, installed algebra and validity and the fitting of its theory, with no slot type and no proof of its own, and a lemma of the libraries applies there (`guard_fact`). The same world is built from its signatures alone, from what the libraries declare. |
| `UpdateWorld.lean` | 121 | The stored updates alone, at a world over the ordinals with the one-shot cell, as a client writes it. From the pending token the stored update that allocates an invariant holding it is known and runs (`allocCell_run`). |
| `ThirdParty.lean` | 127 | The third party's library beside the stored updates: at that world the claims of the two libraries nest both ways, and a lemma over every theory with the stored updates holds there and at the stored updates alone (`storedUpdate_seq`). |

### `Limits/Model/` (6 files, 417 lines)

The witnesses of the limits of the model: what a logic without step-indexing cannot have, what
a decoder cannot read of its own world, the floor of a handle at the rank of its label, and the
limits of the formula layer.

| File | Lines | What it is for |
|---|---|---|
| `NegativeFixpoint.lean` | 39 | No proposition is equivalent to the persistent statement that it entails falsity (`no_negative_fixpoint`). So a specification that refers to itself negatively, as a lock holding a program that acquires it, has no solution in general, and the core solves no such equation. |
| `WorldUpdate.lean` | 103 | An update relative to a world is neither monotone nor antitone in the world (`not_monotone_worldUpd`, `not_antitone_worldUpd`). So an invariant that stores a program is an equation of mixed variance, and knowledge assumes no law of the validity. |
| `Diagonal.lean` | 49 | At every rank no decoder reads a label as the diagonal, a proposition of its own world (`ne_diagonal`), so what a decoder reads at the labels of a rank is not every proposition of its world. For an interpretation that reads the native labels the diagonal does not fit at the rank (`not_fits_diagonal`), as the tower stores at a rank what fits there. |
| `FloorHandle.lean` | 44 | The floor at a rank of the handle of an invariant at a label of that rank is false (`floor_invAt`). So native storage, with or without the floor, holds no body that owns a handle of its own rank. |
| `NoRewriteUnderHandle.lean` | 88 | Two formulas that read alike at every knowledge have distinct tags (`equal_reading_distinct_tags`). So a child under a handle is not rewritten by its meaning, and allocating a handle owes the meaning of its child. |
| `UpdateLimit.lean` | 94 | A stored update is eliminated at what is known and not at every generated knowledge, since where every claim is `True` the stored update of `False` would give `False` (`not_storedUpdate_elim_generated`). Its two masks are read in order. |

## 9. Off the path: the tests and the limits of the program logic

`Tests/ProgramLogic/` tests the program logic on small programs, over any language or at HeapLang,
at the layers below the interface; `Limits/ProgramLogic/` holds the witnesses of the limits of the
program logic.

### `Tests/ProgramLogic/WeakestPre/` (5 files, 692 lines)

The weakest precondition on small programs, HeapLang's and one rule over any language, ranks on
programs, and a library linked with a client that does not see it.

| File | Lines | What it is for |
|---|---|---|
| `HeapLangBasic.lean` | 247 | The laws of HeapLang and its adequacy at the weakest preconditions of the tower, under every bound and at every decoder: a forked thread, an invariant whose label depends on the name it is allocated at (`stored_update_run`), and a loop that is safe by coinduction yet has no total weakest precondition (`loop_twp_false`). |
| `Nested.lean` | 97 | Ranks on programs, over any language: a weakest precondition stored in an invariant under the bound of its rank is run under every bound that contains that rank, the top included, with no rank written in the proof (`nested`). The bound of a rank does not contain the rank of an invariant that stores a weakest precondition under it. |
| `OrdinalHeap.lean` | 114 | A HeapLang program at the ordinal ranks, whose invariant body holds the handle of an invariant of any finite rank and is ranked by hand at `ω`. Verified under every bound that contains `ω`, it is safe from every state under the top (`counter_safe`). |
| `BackEdge.lean` | 49 | Over any language, a loop whose head is reached again right after its inner program returns satisfies every postcondition (`loop_pwp`). It shows the shape of the guarded bind rule, whose continuation may use the hypothesis at once. |
| `HiddenLibrary.lean` | 185 | A client linked with a library it does not see: a counter keeps its cell in a private invariant of the least rank, and the client sees its specification alone (`client_spec`). Linked under the same bound, the program at the full mask is safe under the top (`main_safe`). |

### `Tests/ProgramLogic/Knowledge/` (11 files, 1309 lines)

Claims about stored programs on HeapLang, with no formula language: tasks stored in the
invariants they open, known under the bound of the rank above their heap cell, a callback that
stores itself, an ambient call specification, and the ways to link parts verified apart.

| File | Lines | What it is for |
|---|---|---|
| `StoredTask.lean` | 145 | Claims at a rank of the tower on HeapLang, with the heap cells as the only labels: a task is a claim known under the bound of the rank above its cell, and it fits there (`fits_isTask`), while the floor of the handle of the cell at its rank is false (`floor_cellInv`). Landin's knot and a task that stores itself are tasks (`knot_isTask`, `storeSelf_isTask`). |
| `GuardedStored.lean` | 130 | The tasks of `StoredTask.lean` by the guarded rules, with a callback that installs itself, runs the previous occupant and then returns (`swap_task`). Its closed client is safe and returns 42 (`safe`). |
| `RetainedTask.lean` | 79 | The tasks of `StoredTask.lean` at the retained knowledge: a task that stores itself is introduced at every stage (`storeSelf_introduce`), and a wrapper captures the evidence for the task that it runs (`delay_wand`). Both are run at the retained knowledge (`delay_storeSelf_wp`). |
| `KnotFactorial.lean` | 191 | Total claims with an argument and a result, on the heap cell of `StoredTask.lean`, ordered by the argument: Landin's knot computes the factorial and terminates (`main_twp`, `main_total`). |
| `Callback.lean` | 185 | A callback that stores itself in a heap cell and runs the previous occupant is a task by coinduction for one claim, at an arbitrary generated knowledge (`exchange_isTask`). The body of a heap cell at what is known is stored both by its label and natively one rank up, so a client keeps a private proposition next to a task in an invariant of the rank above and runs the task (`outer_run`). |
| `CallbackDecoder.lean` | 64 | At the least rank, a decoder that reads the knowledge through the floor at the rank above each label is stratified at every knowledge and knows the same tasks as that of the callback, by `same_known_of_fitsAll` (`same_tasks`). Above the least rank the floors need not disappear. |
| `Replacement.lean` | 50 | The rules of one claim by its position, as cases of replacement, in three examples at any family of claims and under every bound. A negative position is deposited with no bridge, and a wand between two claims with a bridge at its output only. |
| `Ambient.lean` | 139 | Claims against an ambient call specification: those of a stored program that calls an operation the knowledge does not implement are known from an ordinary weakest precondition, under every bound and at every decoder (`twice_known`). Implementing the operation closes the specification (`client_closed`). |
| `ExactCalls.lean` | 38 | The operation of `Ambient.lean` closed by the exact rule for triples, from an ordinary weakest precondition of its implementation, under every ambient library (`incr_close`). |
| `Linking.lean` | 101 | A lower library verified against the specification of a callback from above: its claims are known above, under the same bound and decoder, where the known claims about the callback implement its calls (`lower_known`, `upper_twice`). A client that needs less takes a consequence (`upper_above`). |
| `Mutual.lean` | 187 | Two parts that call each other, each proved against the calls of the other, linked as operations closed together (`parity_close`) and as claims of one family, which coinduction knows (`parity_known`). The case study at the interface is `Examples/EvenOdd.lean`. |

### `Tests/ProgramLogic/Formula/` (13 files, 1672 lines)

The formula layer at the HeapLang world of the calls (`World.lean`): its formulas as labels and
the readings of native leaves, a client proved once and linked at several worlds, positions and
replacement, the import by the level above, an ambient call specification, and the calls and the
stored updates in one world (`MixedWorld.lean`).

| File | Lines | What it is for |
|---|---|---|
| `World.lean` | 140 | The HeapLang world of the tests of the formula layer and of the limits of the program logic: ordinal ranks, the handles and connectives as nodes, the calls as the one ask, and the ground level of rank 0, whose bound contains the rank of its invariants (`level`). Its formulas are its labels, and its theory has the calls alone, against the empty ambient call specification (`theory`). |
| `NativeLeaves.lean` | 166 | The formulas as labels: a native leaf reads as its lift at every knowledge, at a level's rank, below a ground level, and between a level above and the level it imports (`ground_interp_native_true`, `above_interp_native_true`). An ask or a node of a rank that the level does not read reads as `False`. |
| `Client.lean` | 135 | The callback of `Tests/ProgramLogic/Knowledge/Callback.lean` on codes, proved once at every level of rank 0 with the connectives and every theory with the calls installed, by the local reduction law. Its safety names no syntax, knowledge or world (`exchange_safe`). |
| `Link.lean` | 196 | Linking is instantiation: the client is closed at the world of `World.lean` and at a second world with a third party's conjunction and type codes extended by `Option` (`exchange_safe`). Nothing relates the two worlds. |
| `Positions.lean` | 105 | A wrapper of a callback, whose claim follows from the callback's by a wand between known claims, a mixed position, and by one between plain weakest preconditions, the routes meeting at the output (`wrapper_known`, `wrapper_wp`). A call that opens no invariant, under the bound of the least rank, gives its known claim (`known_of_isolated`), and the converse of the wands needs a bridge. |
| `Decorator.lean` | 189 | Replacement at the meaning of a code: the contract of a decorator, with a negative input and a returned call, moves along a polarity (`moves_contract`). Withdrawn, it needs a bridge unless its input stays known. |
| `CellList.lean` | 59 | A code by recursion on a list of cells, whose equations hold by computation. Every claim in it is positive, so it is withdrawn with no bridge and goes from what is known to every generated knowledge (`cells_generated`). |
| `PrivateReader.lean` | 78 | A third party's library in a world of its own: the reader of a cell under a private native invariant of the least rank returns 42 at every interpretation that reads the native labels, under every bound that contains that rank (`read`). It imports no formula language. |
| `ImportReader.lean` | 140 | The private reader at the formula world, used at every generated knowledge and imported once by the theory of the level above, at rank 1, under whose bound its invariant is allocated again. A cell holds it next to its imported claim, and the program returns 42 (`main_safe`). |
| `Ambient.lean` | 168 | An ambient operation in the formula language: known claims of a stored program, imported by the level above and closed by implementing it (`main_safe`). A theory above that knows the operation imports them against the empty specification (`call_above`). |
| `MixedWorld.lean` | 124 | The template of a world with two libraries of claims that do not know each other, the calls and the stored updates, at two slots of the asks with one knowledge, their masks sets of names (`theory`). Instance search finds the installations. |
| `Integration.lean` | 137 | Claims of the calls and of the stored updates that mention each other, with real resources, each known by introduction (`load_known`, `wrapperUpdate_known`). The program runs at what is known by the two eliminations and returns 0 (`client_safe`). |
| `MixedLink.lean` | 35 | The callback that stores itself, at the world with the stored updates, by the proof terms that `Link.lean` uses at the world of the calls alone. The proofs never mention the stored updates, so a second library leaves them as they are. |

### `Limits/ProgramLogic/` (5 files, 669 lines)

The witnesses of the limits of the program logic: the guard, linking, the plain weakest
precondition and the import.

| File | Lines | What it is for |
|---|---|---|
| `UnguardedImport.lean` | 102 | Without the guard, importing a weakest precondition whose first step may run the licence makes every claim about the calls of a callback known (`known_of_unguarded`). Adequacy refutes this at a stuck call, under every bound and at every decoder (`not_unguarded`). |
| `LinkingLimit.lean` | 110 | For two claims known under the top, the licence of what is known is closed but not included in the runs of the known claims at the top knowledge (`licence_closed`, `not_licence_le`). Including a licence above asks more than closing it. |
| `PlainNotKnown.lean` | 172 | For a load, the plain weakest precondition at what is known does not give the known claim (`not_known_of_plain`), nor through a wand. The generated top knowledge separates them, since the load is stuck on the empty heap. |
| `PlainNotKnownTask.lean` | 202 | The same limit settled: at any theory with the calls, the plain weakest precondition of a call claim at the full mask gives the claim exactly when the claim holds from nothing (`plain_entails_iff`). So it fails for a task that steps on every heap (`not_known_of_plain`). |
| `NoSameRankImport.lean` | 83 | Within one rank the bound and decoder at the top knowledge do not extend those at what is known (`not_fupdLe_top`), and the two decoders disagree under every bound that contains the rank 0 (`not_decAgree_top`). So an import needs a rank above. |

## 10. Off the path: the tests of HeapLang and of the interface

`Tests/HeapLang/` specifies the tactics by one example per tactic and kind of goal, and pins their
errors; `Tests/Interface/` tests the interface at a variable signature, as a user writes it.

### `Tests/HeapLang/` (2 files, 1036 lines)

| File | Lines | What it is for |
|---|---|---|
| `ProofMode.lean` | 854 | The specification of the tactics of `HeapLang/Tactics.lean` and of `wp_cofix`: one example per tactic and kind of goal, at an explicit bound, decoder, call specification and coinduction hypotheses, for `gwp`, `pwp` and `twp`. Among them are the reads at an owned fraction and at `l ↦□ v`, the allocation of `n` locations, the application of a specification after pure steps, and `iinv` at the invariants of the package. |
| `ProofModeErrors.lean` | 182 | The refusals of the tactics, of `wp_cofix` and of `solve_ndisj`, pinned by their messages (`#guard_msgs`): a heap tactic at a value, a points-to not in the context, a write at a fraction, a rule that applies nowhere, an allocation at a count that is not positive. |

### `Tests/Interface/` (12 files, 3410 lines)

| File | Lines | What it is for |
|---|---|---|
| `Codes.lean` | 1086 | The notation `code(…)` pinned at a variable signature: each form and the constructor of codes it gives, the codes as they print, what each form means by instance search (`Code.Means`), and the invariants of the libraries written as abbreviations (`isLock`, `sepCode`). |
| `Var.lean` | 131 | A user's ghost constructor, Iris-Lean's exclusive authoritative element over a proposition of a rank, with its rules at every ghost constructor that has it (`Var.alloc`, `Var.agree`, `Var.update`). A signature has it when the user adds it, `heapSig (ExtGF := GNamed VarF)` (`varClient_wp`). |
| `Saved.lean` | 102 | Saved propositions, stored updates and stored handles at every signature: a saved proposition holds a proposition or what is known about a program (`saved_pointsTo`, `saved_runs`), and is written whole or by its halves (`saved_write`, `saved_halves`). |
| `Lock.lean` | 46 | How a client of a lock converts what its rules give and take, where Iris-Lean changes the resource by `is_lock_iff` (`acquire_spec_wand`, `release_spec_wand`). |
| `Par.lean` | 79 | A closed program with a forked thread at every signature, stated and proved in Iris-Lean's notation and tactics, the cell shared through one invariant over a points-to written as in Iris (`par_wp`). |
| `Iterate.lean` | 66 | A specification that takes the triple of a function in its precondition, as Iris writes it, applied inside a loop (`iter_spec`). |
| `ClaimFamily.lean` | 67 | Two triple claims, each of whose proofs runs the other, known together by coinduction over the family of both (`member_known`). |
| `Total.lean` | 54 | A total triple at every signature, in the same notation and tactics as the partial one: a countdown loop by induction (`countdown_spec`). |
| `Adequacy.lean` | 95 | The forms of adequacy at a signature that the case studies do not use: from the points-to assertions of locations that the initial state holds, and of the total weakest precondition at a knowledge (`load_adequate`, `load_terminates`, `countdown_terminatesAt`). |
| `Linking.lean` | 82 | Linking at a signature: a library proved against a call specification, a client of it, and the two closed into the weakest precondition of the signature (`twice_wp`, `client_wp`, `client_closed`). |
| `Extended.lean` | 195 | The core at every signature, and signatures with each kind of extension: a user's node, ghost constructor, first-order resources, ask and rank (`mailSig`, `factSig`, `omegaSig`), each with a closed client (`evenClient_adequate`, `varClient_adequate`). |
| `Printing.lean` | 1407 | The printing of a signature pinned by `#guard_msgs`: each form of the notation as it prints from the spellings that the rules and the tactics leave, the known claims, the plain weakest precondition and the triples in a proposition among them, the statements of the libraries and of some case studies, and the goals after the tactics. |

## How to check

From `no-step-index/`, `scripts/check-all.sh` runs the checks that the README lists under "How to
check"; it ends with `all checks passed`. Of them, `scripts/check-layers.py`,
`scripts/check-guide.py` and `scripts/StatementBase.lean` hold the boundary of §1, and
`scripts/check-guide.py` holds this guide to the tree: every file once and under the heading of
its directory, the path in §2 and nowhere else, a file after the files it imports, at most two
sentences a row, and every number.

## What is not here

What the package does not have is listed once, in `docs/two-foundations.md` §6, "What you will
not find", and for a user in `docs/no-step-index-usage.md` §12; the limits of the logic are stated
beside what they limit, as the README's "Limits" says, with their witnesses in `Limits/`.

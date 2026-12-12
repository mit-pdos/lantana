# Review guide: a separation logic without step-indexing

This guide is for a reviewer of the package `no-step-index/` (lake library `NoStepIndex`,
branch `agent/no-step-index-theory`). After two short sections on what is claimed and how to
check it, it lists every file bottom-up with a brief on each. The design is explained in
`no-step-index/README.md`; the theory of the knowledge library is
`docs/consistent-knowledge.md`. Paths below are relative to `no-step-index/NoStepIndex/`.

## 1. What is claimed

A higher-order concurrent separation logic with invariants and a program logic is built with
no later modality and no step index, and programs proved in it are safe. The package has
about 150 files and 53,000 lines, with no `sorry` and no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`. It is about safety, and termination for `twp`; it has no
fairness and no liveness.

Two techniques are fundamental. They are the core, `Core/`.

1. **Stratification.** Propositions are predicates on one world, built as a tower over ranks.
   What an invariant of rank `r` stores is a proposition about the world below `r`
   (`Fits r P`), so opening an invariant gives its body with no later. A proposition that
   does not fit is stored as its floor.
2. **The judgment relative to assumptions.** There is one weakest precondition, `gwp`. It is
   taken relative to coinduction hypotheses and to an interface of operations that are
   implemented elsewhere. One closing theorem (`Lattice.gpaco_bot_sim`) discharges both;
   linking is that theorem under a change of world.

Stratification gives no meaning to a definition that mentions itself at its own rank. The
judgment relative to assumptions does, and the libraries (`Lib/`) are the ways of using it.
They are stated in one notion, a *knowledge*: a family `G : H → PROP`, what the holder of a
claim or of an instance of a library holds. Its *licence* is the interface "an operation of
the instance `h`, for some `h` whose `G h` is given". A knowledge is *consistent* when what
it licenses is implemented, and then the closing theorem removes the licence.

| Library | How its knowledge is obtained |
|---|---|
| `Lib/Knowledge/` | statically, as what is known: the greatest knowledge that is valid at every knowledge above it (`known`). It exists for any validity |
| `Lib/Stored/` | defined as `known` of the step of the program. The step is monotone, so it is exact: it is the judgment |
| `Lib/Labels/`, `Lib/Contracts/` | the two exact constructions (a monotone operator, an antitone one), each with a file `Knowledge.lean` that states it as a consistent knowledge |
| `Lib/Tokens/` | at run time, inside the logic: ghost tokens name the members, one invariant holds what each token promises |
| `Lib/Scoped/` | at run time, outside the logic: propositions are monotone in a scope |

Tokens and scopes are not defined through `known`, and cannot be. What is known is one
proposition, fixed before the program runs. A token is allocated by a ghost update for an
instance chosen at run time, and it has rank zero whatever it promises. What tokens share
with the static kind is the licence and its closing, which are one definition and one
theorem (`CallSpec.family`, `CallSpec.Implements.family`).

## 2. How to check

From `no-step-index/`:

```
lake build              # the dependencies are read from ../.lake/packages
scripts/check-all.sh    # the build and every check below
```

| Check | Command | What it prints |
|---|---|---|
| build | `lake build` | `Build completed successfully`, no warning |
| layering | `python3 scripts/check-layers.py` | the number of modules of each layer, then `layering: ok`. It checks the import rules stated at the head of sections 3 to 6 |
| citations | `python3 scripts/check-citations.py` | the names cited in comments that match no declaration: 89, all intended (names of other developments in comparison tables). On the README, the theory note and this guide: none |
| this guide | `python3 scripts/check-guide.py` | every file is listed here once, with its number of lines |
| lint | `lake env lean scripts/LintAll.lean` | Batteries' linters: four intended findings (an instance `HasRank P r` that only fixes a rank) |
| axioms | `lake env lean scripts/Axioms.lean` | no axiom is declared; the closed theorems depend on `propext`, `Classical.choice`, `Quot.sound` |

What is trusted beyond Lean: Iris-Lean at the revision that Lantana pins, for the resource
algebras, the `BI` interface, the proof mode and the definition of a language with its
thread-pool steps. None of its step-indexed models is used. To see what a closed theorem
says, read the statement of `pwpAt_adequacy` (`ProgramLogic/Level/Level.lean`): a judgment at a
level, against the empty interface and with no hypothesis, gives that no reachable thread is
stuck and that a result of the main thread satisfies the postcondition.

## 3. The core, bottom-up

Each directory imports only directories above it in this list. `Core/Tower/` does not import
`Core/Program/`: the model and the judgment are independent, and `Core/Level/` joins them.
Within a directory the files are in the order of their imports.

### `Core/Logic/` (3 files, 539 lines)

The base logic. Nothing here mentions invariants or programs.

| File | Lines | What it holds |
|---|---|---|
| `Pred.lean` | 252 | `Pred M`: a proposition is an upward-closed predicate on a resource algebra `M`. There is no step index, so no later. Entailment, the connectives, ownership (`Pred.ownM`). |
| `Instance.lean` | 164 | `Pred M` is a separation logic: the `BI` instance (affine, with the basic update), so the proof mode of Iris-Lean works at it. |
| `Own.lean` | 123 | The laws of ownership, frame-preserving updates (`bupd_ownM_update`), and soundness: a pure fact proved under a basic update is true (`pure_soundness`, `bupd_soundness`). |

### `Core/Algebra/` (1 file, 128 lines)

The one resource algebra that the invariants need.

| File | Lines | What it holds |
|---|---|---|
| `Cell.lean` | 128 | `Cell K`: the resource of one invariant name. A label that is agreed on once set, and the tokens "enabled" and "disabled". |

### `Core/Fixpoint/` (4 files, 1313 lines)

Order theory. The second technique starts here; `GPaco.lean` and `Simulation.lean` deserve a
close reading, the rest is standard.

| File | Lines | What it holds |
|---|---|---|
| `Lattice.lean` | 770 | A minimal class of complete lattices, Knaster–Tarski (`Lattice.lfp`, `Lattice.gfp`), closure operators, and the lattices used later: `Prop`, functions, families of propositions. |
| `BIFix.lean` | 130 | `lfp` and `gfp` of a monotone operator on families `A → PROP`, with the laws stated as entailments (`gfp_unfold`, `gfp_coind`). |
| `GPaco.lean` | 242 | `Lattice.gpaco F clo r g`: coinduction relative to a hypothesis usable at once (`r`) and one usable after a step (`g`), up to a closure `clo`. Accumulation of hypotheses; with no hypothesis it is the greatest fixed point. |
| `Simulation.lean` | 171 | **The closing theorem.** `Lattice.gpaco_bot_sim`: if one step of a fixed point, mapped along `ρ`, is a judgment of the target that may assume the image under a guard, then the image is a judgment. At the identity: `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`. |

### `Core/Inv/` (7 files, 1513 lines)

Invariants over an abstract registry and an arbitrary decoder from labels to propositions. No
rule has a later.

| File | Lines | What it holds |
|---|---|---|
| `Registry.lean` | 87 | Sets of names (`NSet`) and the interface `Registry PROP Nm K` that the invariant library is written against. |
| `NSet.lean` | 173 | Lemmas on sets of names. |
| `WSat.lean` | 404 | World satisfaction `wsat S d`, over a domain `S` of names and at a decoder `d`: each registered name is closed, with the proposition that its label decodes to, or open. |
| `FUpd.lean` | 343 | The masked update `fupd S d E₁ E₂ P` and its laws. |
| `Invariants.lean` | 224 | `inv N c`: allocation, and opening with the way back (`inv_alloc`, `inv_acc`). The body is obtained as it is. |
| `Plain.lean` | 123 | Pure facts under updates: how adequacy takes a pure fact out of the logic. |
| `WorldOrder.lean` | 159 | The order on worlds `(S, d)`: updates and world satisfaction move to a larger domain at a decoder that agrees on the smaller one. |

### `Core/Program/` (14 files, 4833 lines)

**The judgment relative to assumptions**, over an abstract registry and any decoder. This is
the second technique.

| File | Lines | What it holds |
|---|---|---|
| `Core.lean` | 419 | The parameters of a program logic (`ProgramG`: the state interpretation, the postcondition of forked threads) and the step functional `wpPre S d W`: a value, or a step into `W` for the thread and for the threads that it forks. Monotonicity, bind, frame. |
| `Iface.lean` | 316 | `Iface`: the operations that a program uses and does not implement. The lattice of interfaces, containment by instance search (`Iface.Sub`), and the laws asked where they are used (`Iface.Composable`, `Iface.MaskMono`). |
| `CallSpec.lean` | 291 | `CallSpec`: an interface in the usual form of a specification of calls, its interface in every evaluation context (`CallSpec.iface`), unions. |
| `Total/Judgment.lean` | 343 | `twp`: the least fixed point of the step functional, for total correctness, with its rules. |
| `Closure.lean` | 430 | One step against an interface (`wpStep S d J`: a step of the program, or an operation of `J`) and the closure `wpClo S d` of bind, weakening and update, with its compatibility (`wpClo_wcompatible`). |
| `Judgment.lean` | 813 | **The judgment.** `gwp S d J r g E e Φ` is the parameterized coinduction of `Core/Fixpoint/GPaco.lean` at the step, up to the closure; `pwp S d J X` is `gwp` at the guarded hypothesis `X` alone. The rules: value, bind, frame, update, monotonicity, coinduction (`gwp_cofix`). At no hypothesis and a composable interface it is the greatest fixed point (`pwp_eq_gfp`). |
| `World.lean` | 389 | Simulation for the judgment (`gwp_sim`, `pwp_bot_sim`) and what follows from it: monotonicity in the domain, the decoder and the interface at once (`gwp_mono_world`). |
| `Call.lean` | 186 | The rule of a call, and what makes the operations of a library usable by a client (`CallSpec.Callable`). |
| `Link.lean` | 453 | **Linking** (`pwp_link`): a client against an interface, with handles that implement it, is a judgment against the residual interface. It is the closing theorem under a change of world. |
| `WeakestPre.lean` | 170 | Declares nothing. It imports the files above, and its docstring is the overview of the judgment: the parameters, and where each rule is. |
| `Implements.lean` | 411 | The algebra of implementations (`CallSpec.Impl`, `CallSpec.Implements`): unions, weakening, shifted specifications, residual interfaces that keep the names of a library. |
| `Compose.lean` | 149 | Declares nothing. The overview of composition: what is linked with what, and the rule for each case. |
| `Adequacy.lean` | 208 | The half of adequacy that is inside the logic: the judgments of a thread pool are preserved by steps; progress; the postcondition. |
| `Total/Adequacy.lean` | 255 | The same for total correctness. |

### `Core/Tower/` (13 files, 3828 lines)

**The stratified model.** This is the first technique: a tower of worlds indexed by ranks, in
which what is stored at a rank is a proposition about the world below that rank. No file here
mentions a program.

| File | Lines | What it holds |
|---|---|---|
| `Rank.lean` | 204 | Rank orders (`Rank`): a well-founded linear order with successors and maxima. The naturals and the ordinals are instances. |
| `World.lean` | 625 | The tower. By recursion on the rank: the carrier `Carrier B U r` of the world below `r`, the labels of rank `r` (a predicate on that carrier, or an application label), the whole `World`, the projections and their sections. The largest file of the model; the recursion is the point. |
| `IProp.lean` | 53 | `IProp I B U`: the one type of propositions, predicates on the whole world. Names, labels, and the cut `cut b` (the names of rank below `b`). |
| `Fits.lean` | 408 | **The storage test** `Fits r P`: `P` observes only the world below `r`. It is closed under the connectives. |
| `HasRank.lean` | 396 | `HasRank P r`: a rank at which `P` fits, found by instance search on the syntax of `P`. |
| `RankLe.lean` | 165 | `RankLe a b`: comparison of ranks by instance search, the side condition of storing. |
| `Floor.lean` | 487 | `floor s P`: the greatest proposition below `P` that fits at `s`. A modality (`modalityFloor`), with proof-mode instances. |
| `FitsFix.lean` | 107 | The propositions that fit are a complete sublattice, so fixed points of operators that preserve fitting fit. |
| `Registry.lean` | 497 | The model of the registry interface of `Core/Inv/` in the tower, and the soundness of the masked update (`fupd_soundness`). |
| `Decoder.lean` | 124 | The decoder of the tower, `dec D`: a native label of rank `r` decodes to the proposition that it carries, an application label by an interpretation `D` that is `Stratified`. |
| `Cut.lean` | 240 | What fits at a cut: world satisfaction over `cut b` and the masked updates (`fits_wsat`). What a floor cannot hold. |
| `Invariants.lean` | 427 | What a client writes: `invP N P` for any `P` of a rank, the class `InvGS` that fixes the decoder of a development, allocation and opening (`invP_alloc`, `invP_acc`). The handle of an invariant does not fit at the rank of its body (`floor_invP`, `not_fits_invP`). |
| `WorldOrder.lean` | 95 | The order on worlds at cuts. |

### `Core/Level/` (4 files, 904 lines)

The two techniques joined: the judgment of `Core/Program/` at the model of `Core/Tower/`.

| File | Lines | What it holds |
|---|---|---|
| `WeakestPre.lean` | 310 | A judgment over a cut fits at the cut (`fits_wpStep`, `fits_pwp_bot`), for interfaces that preserve fitting (`Iface.FitsAt`). Rank inference for judgments. |
| `Adequacy.lean` | 216 | **Adequacy in the model**: from a valid base resource, no reachable thread is stuck and results satisfy the postcondition (`pwp_adequacy`); the thread pool terminates (`twp_total`). |
| `Compose.lean` | 163 | The composition rules at cuts; call specifications that preserve fitting (`CallSpec.FitsAt`). |
| `Level.lean` | 215 | `pwpAt b J X E e Φ`: the judgment at a level `b`, the form in which specifications are written. Linking across levels (`CallSpec.pwpAt_link_names`), adequacy at a level (`pwpAt_adequacy`). |

## 4. The language

### `Lang/` (11 files, 2319 lines)

The object language of the examples. Not a technique: an instance of the language interface of
the core.

| File | Lines | What it holds |
|---|---|---|
| `HeapCam.lean` | 427 | The heap algebra `HeapCam Loc Val`: fractional points-to with an authority. |
| `Heap.lean` | 156 | The heap interface `HeapG`: points-to assertions and the interpretation of the physical heap, over any logic. |
| `HeapTower.lean` | 307 | The model of the heap interface in the base algebra of the tower. Its atoms have rank zero. |
| `HeapLang/Basic.lean` | 71 | The logic at the HeapLang of Iris-Lean: the state interpretation and the notation. |
| `HeapLang/Laws.lean` | 465 | The laws of the heap operations and of `fork`. |
| `HeapLang/Reshape.lean` | 309 | Evaluation contexts by instance search. |
| `HeapLang/Exec.lean` | 73 | Concrete executions, for the examples that run a program. |
| `HeapLang/Total.lean` | 123 | The laws of the total judgment at HeapLang. |
| `HeapLang/Tactics.lean` | 241 | The tactics of the examples. |
| `HeapLang.lean` | 49 | Declares nothing: it imports the six files above. |
| `HeapAdequacy.lean` | 98 | Adequacy of HeapLang programs from the empty heap. |

## 5. The libraries

Each library imports the core, its own files and `Lib/Knowledge/`, and nothing else
(`Lib/Tokens/` and `Lib/Scoped/` also import `Lang/`).

### `Lib/Knowledge/` (7 files, 2055 lines)

Consistent knowledge: the meaning of a specification that refers to itself when the reference
is neither monotone nor antitone. The theory is `docs/consistent-knowledge.md`. Derived from
Knaster–Tarski and the closing theorem. The other libraries are stated in this one.

| File | Lines | What it holds |
|---|---|---|
| `Knowledge.lean` | 567 | On a lattice. A knowledge `x` is consistent for a validity `V` when `x ≤ V x` (`Lattice.Consistent`). `Lattice.known A V` is the greatest knowledge that is valid at every admissible knowledge above it; it exists because that robust form is monotone (`Lattice.Robust.sSup`). The regimes (monotone: the greatest fixed point; antitone: `V ⊤`), strata (`Lattice.knownStrat`), and the closing `Lattice.Consistent.sound`. |
| `BIKnowledge.lean` | 130 | In the logic: `known V : C → PROP` for a validity on families of propositions, with `known_elim`, `known_intro`, `known_coind`, induction on the generation (`generated_mem`), and `known_eq_gfp` for a monotone validity. |
| `Licence.lean` | 469 | The licence of a knowledge `G : H → PROP`: the operations of an instance `h`, for some `h` whose `G h` is given (`Iface.family`, `CallSpec.family`). Implementations of the instances implement the family (`CallSpec.Implements.family`). From an instance to its family (`gwp_of_instance`); handles (`CallSpec.handle`). |
| `LicenceTower.lean` | 61 | The licence preserves fitting (`CallSpec.FitsAt.family`). |
| `Claims.lean` | 496 | Claims about code. The decoder depends on the knowledge, so an invariant holds `G c` where it would hold a judgment. Validity (`Claims.valid`) is a step into the judgment against the licence (`Claims.runSpec`). The licence law and the closing (`Claims.Consistent.pwp_close`); what is known (`Claims.known`) is a judgment (`Claims.known_pwp`). |
| `ClaimsTotal.lean` | 170 | Claims of total correctness: a claim runs only claims below it in a well-founded order (`Claims.tknown_twp`). |
| `ClaimsTower.lean` | 162 | In the tower, what is known at a level fits at it (`Claims.AtLevel.fits_known`): a claim is stored at the rank that its code opens. |

### `Lib/Stored/` (1 file, 167 lines)

A judgment kept in the state, defined as a knowledge.

| File | Lines | What it holds |
|---|---|---|
| `Judgment.lean` | 167 | `stored S d J := known (wpStep S d J)`. The step is monotone, so the knowledge is exact: it is the judgment (`stored_eq_pwp`). Over a cut it fits (`fits_storedAt`), by the induction that every knowledge admits. Stored at a lower rank it is a floor (`storedAt_floor`). |

### `Lib/Labels/` (4 files, 752 lines)

Exact solutions in the monotone regime: the interpretation of the application labels of one
rank. The theory is `docs/positive-recursion-and-wp-inside-invariants.md`.

| File | Lines | What it holds |
|---|---|---|
| `Block.lean` | 183 | A recursive block of labels at one rank, solved by Knaster–Tarski (`blockGfp`, `blockLfp`); the solution fits. |
| `Signature.lean` | 293 | Label signatures that sum, so that libraries declare their labels separately and one decoder reads them all. |
| `Saved.lean` | 245 | Saved propositions and predicates (`savedProp`, `savedPred`): ghost names for propositions of a lower rank. Agreement is exact (`savedProp_agree`). |
| `Knowledge.lean` | 31 | The bridge: the greatest solution of a block is what is known for its operator (`blockGfp_eq_known`). |

### `Lib/Contracts/` (5 files, 1209 lines)

Exact solutions in the antitone regime: contracts that are also the tests of contracts. The
theory is `docs/fixed-points-of-relational-tests.md`.

| File | Lines | What it holds |
|---|---|---|
| `Antitone.lean` | 230 | Anchored fixed points of an antitone map (`Lattice.Anchored`). |
| `Reflection.lean` | 230 | Reflection of tests; pairs of fixed points. |
| `Descent.lean` | 457 | Stratification and descent along a projection. |
| `DescentTower.lean` | 256 | The tower is an instance of descent. |
| `Knowledge.lean` | 36 | The bridge: an anchored fixed point is a consistent knowledge and contains what is known (`Lattice.Anchored.consistent`, `Lattice.Anchored.known_le`). |

### `Lib/Tokens/` (6 files, 1216 lines)

Ghost names for the members of a knowledge that grows at run time. First-order ghost state and
one invariant; no fixed point.

| File | Lines | What it holds |
|---|---|---|
| `RegCam.lean` | 322 | The resource algebra of a registry of first-order instance data. |
| `Tokens.lean` | 140 | The interface `TokenG`: the persistent token `tok γ h`, the authority `tokAuth γ hs`, registration. Exclusive tickets (`TicketG`). |
| `TokensTower.lean` | 257 | The model of the token interface in the base algebra of the tower. Tokens have rank zero. |
| `InvFam.lean` | 340 | `invFam N γ P`: one invariant that holds the bodies of all the registered instances of a family. With the token of `h` it opens as an invariant of `P h` (`invFam_acc`); an instance is registered at run time (`invFam_register`). |
| `Table.lean` | 62 | The bridge: a table of tokens whose handles implement their calls implements its licence (`CallSpec.Implements.invFam`). The docstring says why a token is not what is known. |
| `Adequacy.lean` | 95 | Adequacy of HeapLang programs that start from an empty registry of tokens. |

### `Lib/Scoped/` (1 file, 423 lines)

A second model of the judgment: a knowledge that grows at run time, indexed outside the logic.

| File | Lines | What it holds |
|---|---|---|
| `Instance.lean` | 423 | The judgment at the monotone predicates over a preorder of scopes: the registry, the heap and the program parameters lift, and a closed lifted judgment is a closed judgment of the base logic. |

## 6. The examples

An example directory tests the part of the same name; `Basics`, `Library` and `Compose` test
the core. No library file imports an example.

### `Examples/Basics/` (6 files, 1140 lines)

The core alone: invariants, nesting, ranks.

| File | Lines | What it holds |
|---|---|---|
| `ProofMode.lean` | 90 | The proof mode of Iris-Lean at `Pred M`. |
| `Nested.lean` | 341 | Nested invariants and a weakest precondition inside an invariant, at natural and at ordinal ranks. |
| `OrdinalHeap.lean` | 156 | A HeapLang program at ordinal ranks, closed by adequacy (`counterProg_safe`). |
| `HeapLangBasic.lean` | 210 | Small HeapLang programs: the rules and the tactics in use. |
| `InvNotCovariant.lean` | 282 | An invariant of `P` is not an invariant of a weaker `Q`: a program that reads and restores tells them apart (`not_invCovariant`). |
| `NegativeFixpoint.lean` | 61 | No proposition is a wand from itself (`no_negative_fixpoint`): why a task cannot simply receive its own queue. |

### `Examples/Library/` (7 files, 3353 lines)

Libraries linked through interfaces, one interface per instance.

| File | Lines | What it holds |
|---|---|---|
| `TaskQueueCode.lean` | 154 | The code of Lantana's task queue and the setting of the examples; `taskWp`, the judgment of a task. |
| `Lock.lean` | 654 | A spin lock as a library: its calls (`lockCalls`), its implementation (`Lock.implements`), a linked client (`client_safe`). The smallest complete example of linking. |
| `LockedQueue.lean` | 374 | A queue on the lock, over any element predicate. An element cannot own the handle of its queue (`not_fits_isQueue`). |
| `TaskQueue.lean` | 884 | The task queue, whose tasks put tasks into it, as an interface: `queueCalls`, `queue_implements`, `queue_link`. |
| `TaskQueueClient.lean` | 493 | A reentrant task, by induction and by coinduction (`decr_spec`, `decr_spec_coind`), and the closed program (`main_safe`). |
| `WithLock.lean` | 468 | `withLock l f` runs a callback of the client between two pieces of library code; linked under evaluation contexts. |
| `ModifyOnWithLock.lean` | 326 | A library on `withLock` whose wrapper runs its client's code (`modify_safe`). |

### `Examples/Compose/` (4 files, 1292 lines)

Composition: several libraries, levels and decoders in one program.

| File | Lines | What it holds |
|---|---|---|
| `TaskQueueLock.lean` | 436 | A task queue and a lock in one program, linked in two ways (`main3_safe`, `main3_safe_labels`). |
| `TaskQueueWorlds.lean` | 332 | An open specification moved to a larger world (`main4_safe`). |
| `TaskQueueWithLock.lean` | 296 | A queue whose tasks run callbacks under a lock (`main5_safe`). |
| `MixedFixpoint.lean` | 228 | Linking through a fixed point that is inductive in its steps. Lattice statements only. |

### `Examples/Knowledge/` (5 files, 2091 lines)

Claims: code stored in the invariant that it opens.

| File | Lines | What it holds |
|---|---|---|
| `StoredTask.lean` | 486 | A task stored in the invariant that it opens: Landin's knot, a task that stores itself (`knot_isTask`, `storeSelf_isTask`, `main_safe`). |
| `StoredTaskFlat.lean` | 165 | The same with no floor and no fitting: soundness needs no condition on ranks (`main_safe`). |
| `StoredTaskTotal.lean` | 362 | The same for total correctness: tasks carry a measure (`mainT_total`). |
| `KnotFactorial.lean` | 549 | Claims with an argument and a result: the knot computes the factorial, and terminates (`main_result`, `main_total`). |
| `TwoLevels.lean` | 529 | Two levels of claims: exact across levels, robust within one (`main2_safe`). |

### `Examples/Stored/` (2 files, 1686 lines)

Stored judgments as floors.

| File | Lines | What it holds |
|---|---|---|
| `StoredCodeFloor.lean` | 1018 | Nested triples (`isFun`) and one-shot tasks (`isTask`) as floors of judgments (`mainA_safe`, `mainB_safe`). |
| `TaskQueueFloor.lean` | 668 | The task queue storing floors (`main_safeF`). |

### `Examples/Labels/` (7 files, 2988 lines)

Recursive blocks of labels, saved propositions.

| File | Lines | What it holds |
|---|---|---|
| `Calculations.lean` | 331 | The calculations of note 2, on lattices of sets. |
| `SameInvariantWP.lean` | 424 | A weakest precondition stored in the invariant that it mentions, as the exact solution of a block (`wspec_iff`). |
| `WorldUpdate.lean` | 230 | An update relative to a world is neither monotone nor antitone in the world. |
| `Lookup.lean` | 777 | Quantification over the propositions of one rank, as a block. The least and the greatest solutions differ (`lookupGfp_not_entails_lookupLfp`). |
| `LabelSum.lean` | 228 | Two libraries with labels of their own at one decoder. |
| `NodeInvariants.lean` | 586 | Recursive data protected by invariants at one rank; Landin's knot with labels (`knot_spec`, `knot_safe`). |
| `Saved.lean` | 412 | Saved propositions in use. |

### `Examples/Contracts/` (9 files, 4980 lines)

Contracts that are also the tests of contracts: continuations and a context switch.

| File | Lines | What it holds |
|---|---|---|
| `RelationalTests.lean` | 910 | The order theory of note 3, §1.1–§2.5, with its counterexamples. |
| `PositiveCone.lean` | 372 | An anchored fixed point outside program logic: the positive cone (`anchored_nonneg`). |
| `Continuation.lean` | 535 | A continuation contract that is its own contextual weakest precondition (`valid_eq_cwp`). |
| `ContinuationInvariant.lean` | 686 | That contract in the invariant that it can open (`relayPar_safe`). |
| `SlotContract.lean` | 859 | The weakest precondition of a continuation, stored in the slot that it resumes through (`anchored_good`, `client_safe`). |
| `Switch/ReflectionRegistry.lean` | 226 | Handler certificates, the spatial shell and the rigid wand: the registry of the switch example. |
| `Switch/Hart.lean` | 430 | One hart at the interface between a process and the scheduler (`code_pair_unique`, `healthy_safe`). |
| `Switch/Instance.lean` | 825 | A resumption wand stored across a context switch: the instance of the theory. |
| `Switch/FixedHandler.lean` | 137 | A fixed installed handler: where the positive result stops (`dormant_safe`). |

### `Examples/Static/` (7 files, 3019 lines)

Static libraries: instances are tokens and creation is a call, so the interface mentions no
run-time value.

| File | Lines | What it holds |
|---|---|---|
| `TaskQueueStatic.lean` | 559 | The task queue as a static library (`queueLib_implements`, by the table theorem of `Lib/Tokens/Table.lean`). |
| `TaskQueueStaticClient.lean` | 378 | Its clients: queues created at run time (`main_static_safe`, `mainSpawn_safe`). |
| `TaskQueueCompose.lean` | 258 | Two queues whose tasks call each other (`main2_safe`). |
| `LockStatic.lean` | 703 | The lock as a static library; the resources come from a table (`lockLib_implements`). |
| `TaskQueueLockStatic.lean` | 359 | Both static libraries in one program (`main3S_safe`). |
| `LockHandle.lean` | 665 | Handles of locks indexed by the protected proposition (`mainSlot_safe`, `mainBoth_safe`). |
| `NoUniversalTable.lean` | 97 | No table of propositions of a level contains them all (`exists_not_entry`). |

### `Examples/Tokens/` (10 files, 3960 lines)

Tables of code named by tokens.

| File | Lines | What it holds |
|---|---|---|
| `ClosuresSpec.lean` | 747 | A table of functions: its interface and the rules of its clients. |
| `Closures.lean` | 701 | Its implementation and linking (`fn_implements`, `fn_link`). |
| `ClosuresClient.lean` | 407 | Clients: recursion, Landin's knot, counters (`knot_safe`, `counters_safe`). |
| `OneShot.lean` | 439 | A queue of one-shot tasks, which own what they run (`mainO_safe`). |
| `TokenQueue.lean` | 284 | A queue of code tokens: no judgment in a resource. |
| `TokenQueueClient.lean` | 352 | A client: one table, one link (`mainT_safe`). |
| `TokenQueueTwo.lean` | 219 | Two token queues whose tasks put into each other (`mainTwo_safe`). |
| `SavedFn.lean` | 235 | Functions with their own specification: the table of saved predicates, as triples. |
| `TokenQueueSaved.lean` | 331 | The token queue at that table (`mainS_safe`). |
| `Submit.lean` | 245 | A library above the token queue, generic in the specification of its client (`mainSub_safe`). |

### `Examples/Scoped/` (1 file, 1037 lines)

The logic of scopes.

| File | Lines | What it holds |
|---|---|---|
| `LockScoped.lean` | 1037 | Locks created at run time and known in a scope (`mainFork_safe`, `mainSpawn_safe`). |

### `Examples/Kernel/` (13 files, 6327 lines)

A small machine with harts and a context switch, and kernels on it. The largest test of
interfaces.

| File | Lines | What it holds |
|---|---|---|
| `Machine.lean` | 403 | The machine: harts, registers, memory, a timer interrupt, a context switch. |
| `Rules.lean` | 919 | Its proof rules (`gwp_hstep`). |
| `Smoke.lean` | 331 | Smoke tests (`count_safe`, `trap_safe`). |
| `Store.lean` | 722 | The context store and its interface (`swtchSpec`, `swtch_linked`). |
| `SwtchRoutine.lean` | 133 | The switch as a routine. |
| `Sched.lean` | 702 | A scheduler for two harts and two processes, against the store (`yield_spec`). |
| `Boot.lean` | 243 | What the kernels share: contexts, boot, the closed world. |
| `Coop.lean` | 413 | A cooperative kernel (`coop_safe`). |
| `CoopRoutine.lean` | 71 | The same with the switch as a routine (`coopRoutine_safe`). |
| `Preempt.lean` | 887 | A preemptive kernel (`preempt_safe`). |
| `Fork.lean` | 365 | A kernel that creates a process at run time (`fork_safe`). |
| `LockSched.lean` | 702 | The lock `p->lock` of xv6, held across the switch: the scheduler. |
| `LockKernel.lean` | 436 | The kernel with that lock (`lock_safe`, `lockRoutine_safe`). |

## 7. A reading order

Every file starts with a module docstring that says what it holds and what it builds on. For
a file, read the docstring, then the statements named in its brief; read a proof only where
the statement surprises.

1. *The model* (an hour). `Model/Logic/Pred.lean`; `Model/Tower/World.lean` (the docstring,
   `World`); `Model/Tower/Fits.lean`; `Model/Tower/Invariants.lean` (`invP_alloc`, `invP_acc`,
   `not_fits_invP`); `Model/Tower/Floor.lean` (`floor_intro`, `floor_elim`). Test:
   `Examples/ProgramLogic/Basics/Nested.lean`.
2. *The judgment* (an hour). `ProgramLogic/Coinduction/GPaco.lean`, `ProgramLogic/Coinduction/Simulation.lean`;
   `ProgramLogic/Judgment/Closure.lean` (`wpStep`), `ProgramLogic/Judgment/Judgment.lean` (`gwp`, `gwp_cofix`),
   `ProgramLogic/Judgment/Link.lean` (`pwp_link`). Test: `Examples/ProgramLogic/Library/Lock.lean`.
3. *The two joined* (half an hour). `ProgramLogic/Level/WeakestPre.lean`, `ProgramLogic/Level/Level.lean`,
   `ProgramLogic/Level/Adequacy.lean`. Test: `Examples/ProgramLogic/Library/TaskQueue.lean` and
   `Examples/ProgramLogic/Library/TaskQueueClient.lean`, the task queue of Lantana.
4. *Knowledge* (an hour). Part 1 of `docs/consistent-knowledge.md`;
   `Model/Knowledge/Knowledge.lean` (`Lattice.Robust.sSup`, `Lattice.known_generated_consistent`);
   `ProgramLogic/Knowledge/Licence.lean`; `ProgramLogic/Knowledge/Claims.lean` (`Claims.valid`,
   `Claims.Consistent.wpStep_iface`, `Claims.known_pwp`). Test:
   `Examples/ProgramLogic/Knowledge/StoredTask.lean`.
5. *The other libraries*, each from its file `Knowledge.lean`, `Judgment.lean` or `Table.lean`
   backwards, with the example directory of the same name.

## 8. The main theorems

| Claim | Theorem | File |
|---|---|---|
| the model is sound | `fupd_soundness` | `Core/Tower/Registry.lean` |
| invariants have no later | `invP_alloc`, `invP_acc` | `Core/Tower/Invariants.lean` |
| any proposition is stored as its floor | `floor_intro`, `floor_elim` | `Core/Tower/Floor.lean` |
| the closing theorem | `Lattice.gpaco_bot_sim` | `Core/Fixpoint/Simulation.lean` |
| coinduction for the judgment; it is a greatest fixed point | `gwp_cofix`, `pwp_eq_gfp` | `Core/Program/Judgment.lean` |
| the judgment is monotone in all its parameters | `gwp_mono_world` | `Core/Program/World.lean` |
| linking | `pwp_link` | `Core/Program/Link.lean` |
| a judgment over a cut fits at the cut | `fits_pwp_bot` | `Core/Level/WeakestPre.lean` |
| adequacy, for safety and for termination | `pwp_adequacy`, `twp_total`; `pwpAt_adequacy` | `Core/Level/Adequacy.lean`; `Core/Level/Level.lean` |
| what is known exists and is consistent | `Lattice.Robust.sSup`, `Lattice.known_generated_consistent` | `Lib/Knowledge/Knowledge.lean` |
| a consistent knowledge implements its licence | `CallSpec.Implements.family`, `Claims.Consistent.impl` | `Lib/Knowledge/Licence.lean`, `Lib/Knowledge/Claims.lean` |
| a known claim is a weakest precondition | `Claims.known_pwp` | `Lib/Knowledge/Claims.lean` |
| and it is stored at the rank that it opens | `Claims.AtLevel.fits_known` | `Lib/Knowledge/ClaimsTower.lean` |
| a stored judgment is the judgment, and it fits | `stored_eq_pwp`, `fits_storedAt` | `Lib/Stored/Judgment.lean` |
| a block is what is known for its operator | `blockGfp_eq_known` | `Lib/Labels/Knowledge.lean` |
| an anchored fixed point is consistent | `Lattice.Anchored.consistent` | `Lib/Contracts/Knowledge.lean` |
| a table of tokens is consistent | `CallSpec.Implements.invFam` | `Lib/Tokens/Table.lean` |
| closed programs | `TaskQueue.main_safe`, `StoredTask.main_safe`, `KnotFactorial.main_total`, `Closures.knot_safe`, `Kernel.preempt_safe` | `Examples/` |

## 9. What a reviewer should know is not here

- No fairness and no liveness. Claims have a judgment for safety and one for termination.
- `Lib/Tokens/` and `Lib/Scoped/` are not defined through `known` (section 1 says why).
  `Examples/ProgramLogic/Scoped/LockScoped.lean` states the interface of its locks directly; it is a
  family over the scope's knowledge in effect, and is not written with `CallSpec.family`.
- Blocks and contracts keep their own exact constructions. They have more than the general
  one gives: an unfolding equation in both directions.
- About 150 small lemmas of the core and the libraries are not used by any example. They are
  the API of their definitions and were kept.

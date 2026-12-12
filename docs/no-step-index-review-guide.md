# Review guide: a separation logic without step-indexing

This guide is for a reviewer of the package `no-step-index/` (lake library `NoStepIndex`, branch
`agent/no-step-index-theory`). After two short sections on what is claimed and how to check it, it
lists every file bottom-up with a brief on each: the model, the program logic, HeapLang, then the
examples. The design is explained in `no-step-index/README.md`. The theory of higher-order ghost
state (the world over any ghost state, ownership at a rank, names read by a decoder) is
`docs/stratified-higher-order-ghost-state.md`, and the theory of self-reference (consistent
knowledge, knowledge at a cut) is `docs/consistent-knowledge.md`. A shorter guide,
`docs/prototype-redesign-review-guide.md`, lists only the 27 files that the redesign into two parts
created or changed; `docs/ghost-state-redesign-plan.md` lists the files of the redesign on general
ghost state, with what each holds.
Paths below are relative to `no-step-index/NoStepIndex/`.

## 1. What is claimed

A higher-order concurrent separation logic with higher-order ghost state, invariants and a
program logic is built with no later modality and no step index, and programs proved in it are
safe. The package has 182 files and about 58,000 lines, with no `sorry` and no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. It is about safety, and termination for `twp`;
it has no fairness and no liveness.

The theory has two parts, and each has a core and libraries over it (§2 says how the division
is checked).

1. **The model** (`Model/`, section 3). Propositions are predicates on one world, built as a
   tower over ranks for any ghost state `GF` (`IProp I B GF`): at each rank the world holds the
   ghost state `GF` at the propositions of lower rank, and a base `B` holds first-order state.
   What ghost state of rank `r` holds by value is a proposition about the world below `r`
   (`Fits r P`), and exactly: the propositions that fit at `r` are the elements of the carrier
   of rank `r` (`Fits.iff_exists_lift`, `lift_repr`), so what is read back is the proposition
   itself, with no later. A proposition that does not fit is stored as its floor. Ownership of
   ghost state at a rank has the rules of ghost state, with names that are allocated
   (`ownIn_updV`, `own_alloc`), and it does not fit at its own rank (`not_fits_ownIn`):
   higher-order ghost state is predicative. What it cannot hold by value it holds by a *name*,
   an element of a signature that an interpretation reads after the world is built; a *label*
   is a proposition of lower rank or a name, and one decoder reads the labels of every library
   (`dec`, `Storable`). First-order ghost state, such as the heap and tokens, is in the base,
   and owning it fits at every rank. Invariants and saved propositions are applications, and
   invariants are not special in the theory. The ghost state of the library of invariants is a
   registry with a cell at each invariant name, and the interface of invariants holds in every
   world that has it as a component (`instRegistry`). A saved proposition is an agreement on a
   label under a ghost name, and two saved propositions of one name are equal, with no later
   (`savedProp_agree`). Self-reference at one rank is in the model too: a *knowledge* is a
   family `G : C → PROP` of claims, a *validity* `V` says which claims are valid at a knowledge
   and has no law, and a knowledge `G` is *consistent* when its claims are valid at `G`. The
   one construction is knowledge at a cut, `knownAt u V`: what is known for `V` in the world
   closed at the cut `u`, where what is known is the meet of the knowledges that the validity
   generates. It exists for every validity and every cut, and every consistent knowledge is of
   this form. This is the one theory of self-reference, and `Model/Knowledge/` is the part of
   the core that holds it; it is what gives names their meaning. For a validity that preserves
   fitting, what is known at a cut that fits can be stored at the rank that it speaks of
   (`Model/Combined/Support.lean`). The other techniques are libraries derived from it: the
   regimes of a validity (monotone, antitone, stratified, measured), blocks of labels, whose
   least and greatest interpretations of the names of a rank are the two extreme cuts, and
   anchored fixed points, which are knowledge at the cut of what passes their tests. The model
   has no notion of a step.
2. **The program logic** (`ProgramLogic/`, section 4). There is one weakest precondition,
   `gwp`, defined with the masked update of the library of invariants. It is taken relative to
   coinduction hypotheses and to an interface of operations that are implemented elsewhere. One
   closing theorem (`Lattice.gpaco_bot_sim`) discharges both; linking is that theorem under a
   change of world. From the model the program logic takes the world `(S, d)`, the theorem that
   what is known exists and fits, and the measure. It adds one thing that the model cannot
   have, a guard. A proof of a claim is parametric in the knowledge and cannot run a claim that
   it finds stored, except below a measure; a step of a program can, and the closing theorem
   removes the licence afterwards (`Lattice.Consistent.sound`). Its judgments are knowledge at
   a cut: the stored judgment in the open world, the total judgment at the least closed cut
   (`stored_eq_knownAt`, `twp_eq_knownAt`).

The theory has two foundations, and the source keeps them apart. *Stratification*
(`Model/Tower/`) says where a stored proposition lives, and is not a theory of self-reference;
*knowledge* (`Model/Knowledge/`) says what a proposition means that refers to itself. Every
directory of the theory has a foundation, one of them, neither or both, and a module that uses
both is in `Model/Combined/` or `ProgramLogic/Combined/` (R6, §2). Each foundation reaches a useful
result alone: a rank stores exactly what fits at it and the meanings of its names
(`storable_iff`), with no knowledge; a callback that stores itself is proved once against an
interface and is safe from the empty heap on a flat world with no ranks
(`Examples/ProgramLogic/Foundations/CallbackFlat.lean`). They meet by one induction: a validity
that preserves fitting has generated knowledges that fit (`fits_generated`).

`HeapLang/` (section 5) is the instance: the theory is general in the object language and
imports nothing of it. The examples (section 6) are divided as the theory is: those of
`Examples/Model/` reach no language.

The libraries of both parts are stated in one notion, a knowledge `G : H → PROP`: what the
holder of a claim or of an instance of a library holds. In the program logic its *licence* is
the interface "an operation of the instance `h`, for some `h` whose `G h` is given". A
knowledge is consistent there when what it licenses is implemented, and then the closing
theorem removes the licence.

| Library | How its knowledge is obtained |
|---|---|
| `ProgramLogic/Knowledge/` | statically, as what is known for the validity of the claims (`known`, knowledge in the open world). It exists for any validity |
| `ProgramLogic/Stored/` | what is known for the step of the program. The step is monotone, so it is exact: it is the judgment |
| `Model/Combined/Block.lean`, `Model/Contracts/` | knowledge at a chosen cut of a monotone operator (a block of labels at a closed cut that fits) or of an antitone one (an anchored fixed point at the cut of what passes its tests) |
| `Model/Tokens/`, `ProgramLogic/Tokens/` | at run time, inside the logic: ghost tokens name the members, one invariant holds what each token promises |
| `Model/Scoped/`, `ProgramLogic/Scoped/` | at run time, outside the logic: propositions are monotone in a scope |

Tokens and scopes are not defined through `known`, and cannot be. What is known is one
proposition, fixed before the program runs. A token is allocated by a ghost update for an
instance chosen at run time, and it has rank zero whatever it promises. What tokens share
with the static kind is the licence and its closing, which are one definition and one
theorem (`CallSpec.family`, `CallSpec.Implements.family`).

## 2. How to check

From `no-step-index/`:

    lake build              # the dependencies are read from ../.lake/packages
    scripts/check-all.sh    # the build and every check below

| Check | Command | What it prints |
|---|---|---|
| build | `lake build` | `Build completed successfully`, no warning |
| layering | `python3 scripts/check-layers.py` | one line per directory: its tier, its foundation, its number of modules and the directories that it imports; then, for each directory, how many of its modules use neither foundation, stratification alone, knowledge alone or both (over the theory, 46, 32, 17 and 5); then `layering: ok`. It checks the rules R1 to R6 stated in its header (the model reaches no program logic and no language; the program logic reaches no HeapLang, and every module of it but those of `ProgramLogic/Coinduction/` reaches Iris-Lean's interface of a language; HeapLang reaches Iris-Lean's HeapLang; the examples of the model reach no language and those of the program logic do; a core directory of the model imports only core directories of the model, a core directory of the program logic imports only core directories and the two directories of invariants, `Model/Inv/` and `Model/InvTower/`, and no declaration of `Model/Knowledge/` assumes that a validity is monotone or antitone; a module uses stratification if it reaches `Model/Tower/Rank.lean` and knowledge if it reaches `Model/Knowledge/Knowledge.lean`, a directory of ranks has no module that uses knowledge, one of knowledge none that uses stratification, a common one none that uses either, and a combined one only modules that use both, with `ProgramLogic/Coinduction/Closing.lean` the one exception, and each example of the two directories `Foundations/` uses exactly the foundation listed for it) and the table of the layers at the head of sections 3 to 5 |
| citations | `python3 scripts/check-citations.py` | the names cited in comments that match no declaration: 89, all intended (names of other developments in comparison tables). On the README, the theory note and this guide: none |
| this guide | `python3 scripts/check-guide.py` | every file is listed here once, with its number of lines |
| lint | `lake env lean scripts/LintAll.lean` | Batteries' linters: five intended findings, each a definition that takes an instance `HasRank P r` only to fix a rank (`invP`, `NodeInvariants.isNode`, and three definitions of `Examples/Model/Ghost/Saved.lean`) |
| axioms | `lake env lean scripts/Axioms.lean` | no axiom is declared; the 90 closed theorems and the 27 main theorems of the model that the script lists (ghost state and what a rank stores, what is known and its characterization by robust knowledge, saved propositions, invariants as ghost state in the tower and on a flat world, where the two foundations meet, the heap and tokens as components of the base) depend on `propext`, `Classical.choice`, `Quot.sound` |

What is trusted beyond Lean: Iris-Lean at the revision that Lantana pins, for the resource
algebras, the `BI` interface, the proof mode and the definition of a language with its
thread-pool steps. None of its step-indexed models is used. To see what a closed theorem
says, read the statement of `pwpAt_adequacy` (`ProgramLogic/Level/Level.lean`): a judgment at a
level, against the empty interface and with no hypothesis, gives that no reachable thread is
stuck and that a result of the main thread satisfies the postcondition.

## 3. The model

The logic, the tower over any ghost state, ghost state itself and the theory of self-reference
at one rank; then the libraries over them, among them saved propositions and invariants. No
module of `Model/` reaches a module of `ProgramLogic/` or `HeapLang/`, nor Iris-Lean's program
logic or an object language (R1): the model has no notion of a step. Each directory imports
only itself and the directories listed for it, and within a directory the files are in the
order of their imports.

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

The core of the model is `Model/Order/`, `Model/Logic/`, `Model/Tower/`, `Model/Ghost/` and
`Model/Knowledge/`; every other directory of the model is a library. A core directory of the
model imports only core directories of the model (R5), so the core reaches neither the library
of invariants (`Model/Inv/`, `Model/InvTower/`) nor the algebra of an invariant cell. The core
is in layers (`docs/stratified-higher-order-ghost-state.md`, §2): the base (`Model/Order/`:
complete lattices and least and greatest fixed points, in which what is known is a meet;
`Model/Logic/`: the logic of a resource algebra), the tower (`Model/Tower/`: the world over any
`GF`, the propositions themselves, the discipline of ranks, and that fixed points and meets of
propositions that fit fit, from which storage of knowledge is proved), ghost state
(`Model/Ghost/`: ownership at a rank, components, names with allocation, and labels with their
decoder, by which ghost state holds by name what it cannot hold by value), and knowledge
(`Model/Knowledge/`: what is known, the meet of the generated knowledges, with its elimination,
coinduction, induction and invariance; a consistent knowledge for any validity and any cut, and
exactness; robust knowledge, which characterizes what is known). `Model/Knowledge/` holds what
is true of every validity and nothing else: no declaration of it has a hypothesis that a
validity is monotone or antitone (R5), and none uses the tower (R6). The tower and the ghost
state are the foundation of ranks; `Model/Knowledge/` is the foundation of knowledge, on the
order base alone.

The libraries of self-reference, `Model/Regimes/` and `Model/Contracts/`, are derived from
knowledge and use no rank: each says what knowledge at a cut is for one kind of validity or at
one choice of cut. `Model/Labels/` holds signatures of names and the contract of a block of
labels, with ranks and no knowledge. `Model/Combined/` is where the two foundations meet: what
is known is stored at its own rank, a block is solved at a cut, and descent has the tower as an
instance. The other libraries of the model are applications of ghost state and not about
self-reference: saved propositions (`Model/Saved/`) and invariants (`Model/Inv/`, over an
abstract registry, with a model on a flat world with no ranks, and `Model/InvTower/`, its
instance as ghost state of the tower) hold propositions; the heap and tokens (`Model/Heap/`,
`Model/Tokens/`) are first-order, components of the base; and `Model/Scoped/` is ghost state
over monotone predicates.

### `Model/Order/` (2 files, 904 lines)

Order theory: the base on which knowledge is defined. Standard.

| File | Lines | What it holds |
|---|---|---|
| `Lattice.lean` | 774 | A minimal class of complete lattices, Knaster–Tarski (`Lattice.lfp`, `Lattice.gfp`), closure operators, and the lattices used later: `Prop`, functions, families of propositions. |
| `BIFix.lean` | 130 | `lfp` and `gfp` of a monotone operator on families `A → PROP`, with the laws stated as entailments (`gfp_unfold`, `gfp_coind`). |

### `Model/Logic/` (3 files, 539 lines)

The base logic. Nothing here mentions ghost state, invariants or programs.

| File | Lines | What it holds |
|---|---|---|
| `Pred.lean` | 252 | `Pred M`: a proposition is an upward-closed predicate on a resource algebra `M`. There is no step index, so no later. Entailment, the connectives, ownership (`Pred.ownM`). |
| `Instance.lean` | 164 | `Pred M` is a separation logic: the `BI` instance (affine, with the basic update), so the proof mode of Iris-Lean works at it. |
| `Own.lean` | 123 | The laws of ownership, frame-preserving updates (`bupd_ownM_update`), and soundness: a pure fact proved under a basic update is true (`pure_soundness`, `bupd_soundness`). |

### `Model/Tower/` (8 files, 2403 lines)

**The stratified model**: a tower of worlds indexed by ranks, over any ghost state `GF`, in
which what the ghost state of a rank holds is a proposition about the world below that rank.
The world is built by recursion on the rank and asks no law of `GF`. Check that no statement
here depends on the shape of `GF`.

| File | Lines | What it holds |
|---|---|---|
| `Rank.lean` | 204 | Rank orders (`Rank`): a well-founded linear order with successors and maxima. The naturals and the ordinals are instances. |
| `World.lean` | 571 | The tower over a base `B` and any ghost state `GF`. By recursion on the rank: the carrier `Carrier B GF r` of the world below `r` (the raw predicates on `Hlt B GF r`), and the whole `World I B GF`, a base and, at every rank, `GF` at the carrier of that rank. The projections and their sections (`proj`, `sect`, `glue`), and the point elements (`World.point`, `World.ghost`, `World.base`). The largest file of the model; the recursion is the point. |
| `IProp.lean` | 34 | `IProp I B GF`: the one type of propositions, predicates on the whole world. It carries no rank. `LivesBelow r a`: a resource that is the unit at every rank not below `r`. |
| `Fits.lean` | 410 | **The storage test** `Fits r P`: `P` observes only the world below `r`. Storage by value is exact: the propositions that fit at `r` are the lifts of the elements of the carrier of rank `r` (`Fits.iff_exists_lift`, `lift_repr`). The test is closed under the connectives; ownership of ghost state of rank `r` does not fit at `r` (`not_fits_ownM_point`). |
| `HasRank.lean` | 415 | `HasRank P r`: a rank at which `P` fits, found by instance search on the syntax of `P`; ownership of ghost state of rank `s` has the rank `Rank.succ s`. |
| `RankLe.lean` | 170 | `RankLe a b`: comparison of ranks by instance search, the side condition of storing. |
| `Floor.lean` | 491 | `floor s P`: the greatest proposition below `P` that fits at `s`. A modality (`modalityFloor`), with proof-mode instances. |
| `FitsFix.lean` | 108 | The propositions that fit are a complete sublattice, so fixed points of operators that preserve fitting fit (`fits_gfp`, `fits_lfp`). |

### `Model/Ghost/` (6 files, 1057 lines)

**Ghost state** over the tower, for any `GF`: ownership at a rank, components, names with
allocation, and labels with their decoder; and first-order ghost state in the base, with the
same structure and no rank. The theory is `docs/stratified-higher-order-ghost-state.md`, §5
and §6. Nothing here mentions invariants. Check that every statement holds for any `GF`, and
that ownership at a rank fits above the rank and not at it.

| File | Lines | What it holds |
|---|---|---|
| `Own.lean` | 228 | Ownership of the base (`ownBase`), of the ghost state of one rank (`ownAt`) and of a family at all ranks at once (`ownGhost`), with composition, validity, the unit, persistence and updates. Updates are stated for the validity without an index (`UpdV`, `ownAt_updV`); a frame-preserving update is one (`UpdV.of_update`). Ownership of the base fits at every rank (`fits_ownBase`), ownership at rank `s` fits above `s` (`fits_ownAt`) and not at `s` (`not_fits_ownAt`): higher-order ghost state is predicative. |
| `In.lean` | 241 | Components: `GhostIn F GF` is an injection of `F X` into `GF X` that preserves the algebra, with the instances `GhostIn.refl`, `GhostIn.left` and `GhostIn.right`, so the world of a development is a product of components (`GProd`), each found by instance search. Ownership in a component at one rank (`ownIn`) and at all ranks (`ownGhostIn`), with the rules of `Own.lean` (`ownIn_op`, `ownIn_updV`, `fits_ownIn`, `not_fits_ownIn`); one rank splits off a family (`ownGhostIn_split`). |
| `Names.lean` | 101 | Ghost names (`GName`), and what both kinds of named ghost state need of finite maps (Iris-Lean's `GenMap`): singletons, their validity and updates, and the allocation of a fresh name (`GenMap.alloc_updV`). A frame is a finite map, so it leaves a name free. |
| `Named.lean` | 75 | Named ghost state at a rank: `GNamed F`, and `own r γ a`, which owns `a` under the name `γ` at rank `r`. The rules of `own` in Iris with a rank: `own_op`, `own_valid`, `own_update`, allocation at a fresh name for any valid element (`own_alloc`), `fits_own`, `not_fits_own`. |
| `Base.lean` | 225 | First-order ghost state, in the base: components (`BaseIn A B`, with `BaseIn.refl`, `BaseIn.left`, `BaseIn.right`), ownership in a component (`ownBaseIn`), a base that is a product (`ownBase_pair`), and named first-order ghost state (`BNamed`, `ownBaseNamed`, `ownBaseNamed_alloc`). It fits at every rank, the least included. |
| `Labels.lean` | 187 | **Labels and decoders.** A label of rank `r` (`LabelAt B GF U r`) is a proposition of lower rank, a native label, or a name, an element of `U (Carrier B GF r)` for a signature `U`. `dec D` reads a native label as its lift and a name by an interpretation `D`, and `Stratified D` says that a name of rank `r` means a proposition that fits at `Rank.succ r`. Storage by value is exact for every `D` (`dec_native`). `Storable D r P`, what ghost state of rank `r` can hold: what fits at `r`, and the meaning of a name (`storable_of_fits`, `storable_name`, `Storable.fits`), and nothing else (`storable_iff`); with no names, exactly what fits at `r` (`native_exact`). `Over U F` places a library over labels, and `LabelGS I B GF U` fixes the interpretation of the names of a development. |

### `Model/Knowledge/` (4 files, 646 lines)

**The core theory of self-reference**: what is known, the meet of the knowledges that a validity
generates; knowledge at a cut, its one construction; and robust knowledge, which says why this
knowledge. Only what holds for every validity, on the order base alone. The theory is
`docs/consistent-knowledge.md`. Check that no statement here asks a law of the validity, and
that no file imports the tower (R6).

| File | Lines | What it holds |
|---|---|---|
| `Knowledge.lean` | 178 | On a lattice. A knowledge `x` is consistent for a validity `V` when `x ≤ V x` (`Lattice.Consistent`); consistent knowledges have no join in general (`Lattice.exists_consistent_no_upper_bound`). The generated knowledges (`Lattice.Generated`), the least class closed under `V` and under meets, `⊤` among them (`Lattice.generated_top`), are the global knowledges. What is known, `Lattice.known V`, is their meet and the least of them (`Lattice.generated_known`, `Lattice.Generated.known_le`). *Elimination*: it is valid at every generated knowledge (`Lattice.Generated.known_le_apply`), so consistent with no hypothesis (`Lattice.known_consistent`). *Coinduction*: a knowledge valid at every generated knowledge that contains it is known (`Lattice.known_coind`, `Lattice.le_known`, `Lattice.known_eq_sInf`). *Induction* on the generation (`Lattice.Generated.mem`, `Lattice.known_mem`). *Invariance*: two validities that agree at the generated knowledges know the same (`Lattice.same_generated`, `Lattice.same_known`). A fact under a hypothesis of the meta-logic (`Lattice.guard`). |
| `Cut.lean` | 83 | **Knowledge at a cut.** `Lattice.cutAt u V` is the validity in the world closed at `u`, and `Lattice.knownAt u V` what is known for it. For any validity and any cut it is consistent and below the cut (`Lattice.knownAt_consistent`, `Lattice.knownAt_le`), with an introduction rule (`Lattice.le_knownAt`). Every consistent knowledge is knowledge at the cut at itself (`Lattice.knownAt_self`, `Lattice.consistent_iff_exists_knownAt`); the open world gives `known` (`Lattice.knownAt_top`); the criterion of an exact solution (`Lattice.knownAt_eq_apply`). |
| `Robust.lean` | 196 | **Robust knowledge**, over any class `A` of admissible knowledges: `x` is robust when it is valid at every admissible knowledge above it (`Lattice.Robust`). Robust knowledges are closed under joins whatever `V` is (`Lattice.Robust.sSup`), and the greatest, what is known among `A` (`Lattice.knownAmong`), is the greatest fixed point of the robust form, which is monotone whatever `V` is (`Lattice.robust_monotone`); it is what is valid at every global knowledge (`Lattice.knownAmong_eq_sInf`), and consistent when admissible (`Lattice.knownAmong_consistent`). For the generated class it is what is known (`Lattice.knownAmong_generated`, `Lattice.Generated.global`), and no class closed under `V` and meets knows more (`Lattice.knownAmong_le_known`). |
| `BIKnowledge.lean` | 189 | In the logic: `known V : C → PROP`, the meet of the generated knowledges, with elimination at every generated knowledge (`Generated.known_elim`; at itself, `known_elim`; at the knowledge where every claim is `True`, `known_elim_true`), `known_intro`, `known_coind`, `known_iff`, and induction on the generation (`generated_mem`); what is known among a class closed under `V` and meets is known (`le_known`); `knownAt u V` with its rules as entailments (`knownAt_le`, `knownAt_elim`, `knownAt_coind`, `knownAt_self`, `knownAt_top`, `knownAt_exact`). |

### `Model/Regimes/` (6 files, 604 lines)

Library: the regimes of a validity. Each file says what knowledge at a cut is for one kind of
validity. The declarations about a variance, a stratification or a measure are here and not in
the core.

| File | Lines | What it holds |
|---|---|---|
| `Monotone.lean` | 146 | On a lattice, for a monotone validity. What is known is the greatest fixed point (`Lattice.known_generated_eq_gfp`), and so is what is known among all knowledges (`Lattice.knownAmong_eq_gfp`). A cut `u` is closed when `V u ≤ u`; at a closed cut knowledge is an exact solution (`Lattice.knownAt_eq_apply_of_monotone`) that contains every consistent knowledge inside the cut (`Lattice.le_knownAt_of_monotone`), and it grows with the cut (`Lattice.knownAt_mono_cut`). The open world gives `gfp` (`Lattice.knownAt_top_of_monotone`), the least closed cut gives `lfp` (`Lattice.knownAt_lfp`), and `lfp` is what is known in every closed world (`Lattice.lfp_eq_sInf_knownAt`). Mixed variance: what is known among all knowledges contains the greatest fixed point of the polarized approximation (`Lattice.gfp_le_knownAmong_of_mixed`), strictly in general (`Lattice.exists_gfp_ne_knownAmong_of_mixed`). |
| `BIMonotone.lean` | 51 | The same in the logic, for a validity that is `Mono`: `known_eq_gfp`; at a closed cut knowledge unfolds exactly (`knownAt_unfold`), and a family that is valid at itself inside the cut is known there (`knownAt_coind_mono`); the two extreme cuts give `gfp` and `lfp` (`knownAt_top_eq_gfp`, `knownAt_lfp`). Blocks of labels and the two judgments are stated at a cut by these. |
| `Antitone.lean` | 77 | On a lattice, for an antitone validity. In the open world what is known is `V ⊤`, what is valid at every knowledge (`Lattice.known_generated_of_antitone`; among all knowledges, `Lattice.knownAmong_of_antitone`): the reason that the open world is of no use for negative self-reference. At a cut it is what passes the cut, within the cut (`Lattice.knownAt_of_antitone`); at the cut of what passes a set of tests it is that set (`Lattice.knownAt_tests`), and an exact solution when the tests pass themselves (`Lattice.knownAt_tests_eq_apply`). |
| `Strata.lean` | 229 | A validity whose lower strata do not mention the higher ones: a triangular validity on a product (`Lattice.tri`, `Lattice.tri_consistent`, `Lattice.exists_knownAmong_tri_snd_ne`), and along a well-founded order `Lattice.knownStrat` (`Lattice.knownStrat_consistent`); if no stratum mentions itself it is the unique solution, recursion on the rank (`Lattice.knownStrat_eq_of_const`). With a cut at every rank, `Lattice.knownStratAt`, consistent for any validities and any cuts (`Lattice.knownStratAt_consistent`). |
| `Measure.lean` | 56 | The measured validity of a judgment (`Lattice.measured`): a claim is valid when its judgment holds under the hypothesis that the claims below it entail theirs. Along a well-founded order a knowledge consistent for it entails the judgment (`Lattice.le_of_le_measured`), and so does what is known for it at any cut (`Lattice.knownAt_measured_le`). The closing that the model has. |
| `BIMeasure.lean` | 45 | The same in the logic: the introduction of the measured validity (`measured_intro`), and along a well-founded order a known claim entails its judgment at what is known (`known_measured_le`). That it can be stored in the tower is `fits_measured` (`Model/Combined/Support.lean`). |

### `Model/Labels/` (3 files, 395 lines)

Library: signatures of names, and the contract of a block of labels, the interpretation of the
names of one rank in the monotone regime, with open blocks that sum. Ranks and no knowledge: the
solutions of a block are in `Model/Combined/Block.lean`. The theory is
`docs/positive-recursion-and-wp-inside-invariants.md`.

| File | Lines | What it holds |
|---|---|---|
| `Signature.lean` | 84 | Signatures of names that sum (`LabelSum`, with the unit `LabelEmpty`), and their containment (`LabelIn`), found by instance search in any tree of sums (`LabelIn.refl`, `LabelIn.left`, `LabelIn.right`, `LabelIn.ofEmpty`). Imports nothing of the package. |
| `Block.lean` | 107 | The contract of a recursive block of the names of one rank (`Block`, an open block `SubBlock` at the ambient signature): an operator at each rank, monotone (`SubBlock.mono`) and preserving fitting at the successor rank (`SubBlock.fits`). What it is for an interpretation to solve it (`SubBlock.IsFixedPoint`, `SubBlock.IsFixedPoint.dec_unfold`), and a cut of it (`Block.Cut`). |
| `OpenBlock.lean` | 204 | Open blocks that sum (`SubBlock.sum`, the unit `SubBlock.empty`), so that libraries declare their names separately and one decoder reads them all. A library states its laws against any solution of its block (`SubBlock.Solves`), found by instance search from a solution of the sum (`SubBlock.Solves.of_isFixedPoint`, `SubBlock.Restricts`); a solution of a sum solves both summands, and conversely (`SubBlock.Solves.sum_iff`). |

### `Model/Saved/` (1 file, 230 lines)

Library: saved propositions, higher-order ghost state of their own, with no invariant, no world
satisfaction and no mask. The theory is `docs/stratified-higher-order-ghost-state.md`, §8.1.

| File | Lines | What it holds |
|---|---|---|
| `Saved.lean` | 230 | `saved r γ c`: the ghost name `γ` of rank `r` holds the label `c`, an agreement in a world that has the component `GNamed (Over U SavedF)`. `savedProp D r γ P`: it holds a label that `dec D` reads as `P`. Agreement is equality, with no later (`savedProp_agree`), and allocation is a basic update for any `P` that can be stored at `r` (`savedProp_alloc`, `savedProp_alloc_native`). A saved proposition fits above its rank and not at it (`fits_savedProp`, `not_fits_savedProp`). Saved predicates (`savedPred`, `savedPred_agree`). |

### `Model/Inv/` (9 files, 1997 lines)

Library: invariants over an abstract registry and an arbitrary decoder from labels to
propositions, in any logic with a basic update, and a model of the registry with no ranks. No
rule has a later. The judgment of the program logic is defined with its masked update
(section 4). Check that `Flat.lean` mentions no rank.

| File | Lines | What it holds |
|---|---|---|
| `Registry.lean` | 89 | Sets of names (`NSet`) and the interface `Registry PROP Nm K` that the invariant library is written against. Its two models are the tower (`Model/InvTower/Registry.lean`) and the flat world (`Flat.lean`). |
| `NSet.lean` | 173 | Lemmas on sets of names. |
| `WSat.lean` | 418 | World satisfaction `wsat S d`, over a domain `S` of names and at a decoder `d`: each registered name is closed, with the proposition that its label decodes to, or open. Lemmas on big separating conjunctions, among them a persistent frame distributed over one (`sep_bigSepL_of_persistent`). |
| `FUpd.lean` | 343 | The masked update `fupd S d E₁ E₂ P` and its laws. |
| `Invariants.lean` | 224 | `inv N c`: allocation, and opening with the way back (`inv_alloc`, `inv_acc`). The body is obtained as it is. |
| `Plain.lean` | 123 | Pure facts under updates: how adequacy takes a pure fact out of the logic. |
| `WorldOrder.lean` | 159 | The order on worlds `(S, d)`: updates and world satisfaction move to a larger domain at a decoder that agrees on the smaller one. |
| `Cell.lean` | 132 | `Cell K`: the resource of one invariant name, for any type `K` of labels. A label that is agreed on once set, and the tokens "enabled" and "disabled" (`Cell.fresh`, `Cell.tag`, `Cell.dis`, `Cell.en`). Both models of the registry have a cell for every name. |
| `Flat.lean` | 336 | **A model of the registry with no ranks.** The world `FlatWorld B K = B × (Nat → Cell K)`, a base and a cell for every natural number, and its propositions `FlatProp B K`. Ownership of the base and of cells (`ownB`, `ownR`); the registry with its eleven laws (`Flat.instRegistry`); the model half of adequacy (`Flat.fupd_soundness_mask`). The decoder is a parameter of world satisfaction, so the rules of invariants hold at every decoder; what is given up is native storage: a label is first-order data. |

### `Model/InvTower/` (4 files, 1225 lines)

Library: invariants as ghost state of the tower. The ghost state of invariants is a registry
with a cell at each invariant name, and a world has invariants when it has the registry over
labels as a component (`InvIn GF U`). Then the interface of `Model/Inv/` holds, and the forms
that a client writes are defined at the decoder `dec D`. Check that `instRegistry` asks
nothing of the rest of the world.

| File | Lines | What it holds |
|---|---|---|
| `Registry.lean` | 469 | The ghost state of invariants: `RegF K`, a cell (`Model/Inv/Cell.lean`) for every name, and the class `InvIn GF U` of the worlds that have it over labels, with its three instances. The invariant names `IName I` (a rank and a name) and the cut `cut b` (the invariant names of rank below `b`). The atoms of the registry are ownership of the component (`tagAt`, `disAt`, and families at all ranks for `ownE` and `pend`), and its eleven laws hold with no condition on the rest of the world (`instRegistry`). The model half of adequacy (`initW_valid`, `fupd_soundness`). |
| `Cut.lean` | 231 | What fits at a cut: the atoms of the registry, world satisfaction over `cut b` at the decoder of a stratified interpretation, and masked updates with masks below `b` (`fits_wsat`, `fits_fupd`). What a floor cannot hold (`floor_of_entails_exists_tag`). Rank inference for masked updates (`MaskBelow`, `HasRank.fupd`). |
| `Invariants.lean` | 428 | What a client writes: the names of a rank (`nspace`, `nspace_union`), `invP N P` for any `P` of a rank and `invU N r u` for a name `u`, with allocation and opening (`invP_alloc`, `invP_acc`, `invU_alloc`, `invU_acc`); native tags agree exactly (`tag_native_agree`). The handle of an invariant does not fit at the rank of its body (`floor_invP`, `not_fits_invP`). At a level, at the decoder of the development (`LabelGS`): `invP_alloc_level`, `invP_acc_level`. |
| `WorldOrder.lean` | 97 | The order on worlds at cuts, and the locality of the decoder: interpretations that agree on the names of the ranks below `b` give decoders that agree over the cut at `b` (`decAgree_dec`, `subWorld_cut_dec`). |

### `Model/Contracts/` (3 files, 995 lines)

Library: contracts that are also the tests of contracts, the antitone regime at the cut of
what passes a set of tests, and what chooses and transports the tests. Knowledge and no rank:
the tower as an instance of descent is in `Model/Combined/Descent.lean`. The theory is
`docs/fixed-points-of-relational-tests.md`.

| File | Lines | What it holds |
|---|---|---|
| `Antitone.lean` | 308 | Theorem 1 of note 3: anchored fixed points of an antitone map on a partial order (`Lattice.Anchored`: the tests are members, every member passes every member, whatever passes the tests is a member), with Corollary 2, two roles (`Lattice.Anchored.pair_unique`), the relational operator and descent along a projection. On a complete lattice an anchored fixed point is knowledge at the cut of what passes its tests (`Lattice.anchored_iff_knownAt`, `Lattice.Anchored.eq_knownAt`, `Lattice.Anchored.knownAt_tests`); it is consistent and contains what is known in the open world (`Lattice.Anchored.consistent`, `Lattice.Anchored.known_le`). |
| `Reflection.lean` | 230 | Reflection of tests; pairs of fixed points. |
| `Descent.lean` | 457 | Stratification and descent along a projection. |

### `Model/Heap/` (3 files, 842 lines)

Library: the heap, over any types of locations and values, a component of the base. General
in the language; HeapLang uses it.

| File | Lines | What it holds |
|---|---|---|
| `HeapCam.lean` | 427 | The heap algebra `HeapCam Loc Val`: fractional points-to with an authority. |
| `Heap.lean` | 156 | The heap interface `HeapG`: points-to assertions and the interpretation of the physical heap, over any logic. |
| `HeapTower.lean` | 259 | The model of the heap interface for any base that has the heap algebra as a component (`HeapIn Loc Val B`) and any `GF` (`instHeapG`). Its atoms are in the base and have rank zero. The initial resources of a run, for any such base (`ownBaseIn_heapInit`) and at a product `HeapCam Loc Val × G` (`heapInit`, `ownBase_heapInit`). |

### `Model/Tokens/` (4 files, 1007 lines)

Library: ghost names for the members of a knowledge that grows at run time. First-order ghost
state, a component of the base, and one invariant; no fixed point.

| File | Lines | What it holds |
|---|---|---|
| `RegCam.lean` | 322 | The resource algebra of a registry of first-order instance data. |
| `Tokens.lean` | 140 | The interface `TokenG`: the persistent token `tok γ h`, the authority `tokAuth γ hs`, registration. Exclusive tickets (`TicketG`). |
| `TokensTower.lean` | 202 | The model of the token interface for any base that has the registry algebra as a component (`TokenIn H B`) and any `GF` (`instTokenG`, `instTicketG`). Tokens have rank zero. The initial resources of a run with tokens (`ownBase_heapInit_tokFree`). |
| `InvFam.lean` | 343 | `invFam N γ P`: one invariant that holds the bodies of all the registered instances of a family, a token in the base and an invariant in the ghost state. With the token of `h` it opens as an invariant of `P h` (`invFam_acc`); an instance is registered at run time (`invFam_register`). |

### `Model/Scoped/` (1 file, 178 lines)

Library: a second logic, for a knowledge that grows at run time, indexed outside the logic.
No program.

| File | Lines | What it holds |
|---|---|---|
| `Instance.lean` | 178 | The ghost state at the monotone predicates over a preorder of scopes (`MonPred I PROP`): the registry and the heap lift by embedding every atom (`registryMonPred`, `heapGMonPred`), the decoder is `liftDec d`, and world satisfaction, the handle of an invariant and the masked update are the embedded ones, computed pointwise (`wsat_liftDec`, `inv_liftDec`, `monPred_at_fupd_liftDec`). |

### `Model/Combined/` (3 files, 662 lines)

Library: where the two foundations meet. Every module here uses both stratification and
knowledge (R6). Check that each file uses of knowledge only what `Model/Knowledge/` and the
regimes state, and of the tower only fitting and its closure under meets and fixed points.

| File | Lines | What it holds |
|---|---|---|
| `Support.lean` | 162 | **Storage of knowledge.** The knowledges that fit at a rank (`FitsAll`) are closed under meets (`FitsAll.sInf`, `FitsAll.inf`), so for a validity that preserves fitting every generated knowledge fits (`fits_generated`, by `generated_mem`), and so do what is known (`fits_known`) and what is known at a cut that fits (`fits_knownAt`): it can be stored at the rank that it speaks of, and at `Rank.succ r` it can be the meaning of a name of rank `r`. A change of validity that is invisible at the knowledges that fit changes nothing that is known (`same_on_support`); the body at what is known is the meaning of a name and is stored natively one rank up (`two_routes`). `fits_guard`, `fits_measured`. |
| `Block.lean` | 243 | The solutions of a block of labels (`Model/Labels/Block.lean`) at a cut: `blockAt` is what is known for the operator in the world closed at the cut. It is stratified (`stratified_blockAt`, by `fits_knownAt`), solves the block (`blockAt_unfold`, `isFixedPoint_blockAt`) and is the greatest solution inside the cut (`blockAt_le`, `blockAt_coind`). The least and the greatest interpretations (`blockLfp`, `blockGfp`) are the two extreme cuts (`Block.Cut.least`, `Block.Cut.top`); that they are `lfp` and `gfp` of the operator, and that the greatest is `known`, are theorems (`blockLfp_eq_lfp`, `blockGfp_eq_gfp`, `blockGfp_eq_known`). Induction and strong coinduction come through these (`blockLfp_ind`, `blockGfp_coind_strong`); both solve every summand of a sum (`SubBlock.solves_blockLfp_blockGfp_sum`). |
| `Descent.lean` | 257 | The tower is an instance of the descent of note 3 (`Model/Contracts/Descent.lean`): fitting is constancy on the fibres of the projection (`Fits.iff_fibreConst`), and an anchored fixed point whose tests fit at `r` fits at `r` and is the lift of a lower denotation (`Lattice.Anchored.fits`, `Lattice.Anchored.eq_lift_repr`, `gfp_eq_liftPred`). |

## 4. The program logic

The judgment relative to assumptions, interfaces and linking, the judgment in the model, and
the libraries over them. No module of `ProgramLogic/` reaches `HeapLang/` or Iris-Lean's
HeapLang, and every module but those of `ProgramLogic/Coinduction/` reaches Iris-Lean's
interface of a language (R2): nothing that could be in the model is left here.

| Directory | Tier | Foundation | Imports |
|---|---|---|---|
| `ProgramLogic/Coinduction/` | core | common | `Model/Order/`; `Model/Knowledge/` in `Closing.lean` only, which uses knowledge |
| `ProgramLogic/Judgment/` | core | common | `ProgramLogic/Coinduction/`, `Model/Order/`, `Model/Inv/` |
| `ProgramLogic/Level/` | core | ranks | `ProgramLogic/Judgment/`, `Model/Tower/`, `Model/Ghost/`, `Model/InvTower/` |
| `ProgramLogic/Stored/` | library | knowledge | `ProgramLogic/Judgment/`, `Model/Regimes/` |
| `ProgramLogic/Knowledge/` | library | knowledge | `ProgramLogic/Coinduction/`, `ProgramLogic/Judgment/`, `Model/Knowledge/`, `Model/Regimes/` |
| `ProgramLogic/Tokens/` | library | ranks | `ProgramLogic/Judgment/`, `Model/Tokens/` |
| `ProgramLogic/Scoped/` | library | common | `ProgramLogic/Judgment/`, `Model/Scoped/`, `Model/Inv/` |
| `ProgramLogic/Combined/` | library | combined | `ProgramLogic/Judgment/`, `ProgramLogic/Level/`, `ProgramLogic/Stored/`, `ProgramLogic/Knowledge/`, `Model/Tower/`, `Model/Ghost/`, `Model/InvTower/`, `Model/Combined/` |

The judgment does not know the tower: `ProgramLogic/Judgment/` imports nothing of
`Model/Tower/`, and `ProgramLogic/Level/` joins them. The core of the program logic imports
`Model/Knowledge/` for the closing theorem, and of the libraries of the model only the two of
invariants (R5): the judgment is defined with the masked update of `Model/Inv/`, and
`ProgramLogic/Level/` takes its instance in the tower from `Model/InvTower/`. The program logic
of Iris is built on its library of invariants in the same way. No directory of the program
logic imports `Model/Heap/`. The judgment uses neither foundation, the stored judgments and the
claims use knowledge and no rank, and the two meet in `ProgramLogic/Combined/`, which keeps
claims and stored judgments at a rank of the tower (R6).

### `ProgramLogic/Coinduction/` (3 files, 460 lines)

Coinduction relative to hypotheses, and the closing theorem. Order theory with no language,
placed here because its subject is a judgment with steps, hypotheses and a guard; the model
does not use it. All three files deserve a close reading.

| File | Lines | What it holds |
|---|---|---|
| `GPaco.lean` | 242 | `Lattice.gpaco F clo r g`: coinduction relative to a hypothesis usable at once (`r`) and one usable after a step (`g`), up to a closure `clo`. Accumulation of hypotheses; with no hypothesis it is the greatest fixed point. |
| `Simulation.lean` | 171 | **The closing theorem.** `Lattice.gpaco_bot_sim`: if one step of a fixed point, mapped along `ρ`, is a judgment of the target that may assume the image under a guard, then the image is a judgment. At the identity: `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`. |
| `Closing.lean` | 47 | **The guard.** The closing theorem in its form for a knowledge with a validity (`Lattice.Consistent.sound`): if the licence law holds, the judgment relative to a consistent knowledge is a plain judgment. What a step adds to consistent knowledge; claims are closed by it (`Claims.Consistent.pwp_close`). |

### `ProgramLogic/Judgment/` (15 files, 5296 lines)

**The judgment relative to assumptions**, over an abstract registry and any decoder, against an
interface.

| File | Lines | What it holds |
|---|---|---|
| `Core.lean` | 419 | The parameters of a program logic (`ProgramG`: the state interpretation, the postcondition of forked threads) and the step functional `wpPre S d W`: a value, or a step into `W` for the thread and for the threads that it forks. Monotonicity, bind, frame. |
| `Iface.lean` | 316 | `Iface`: the operations that a program uses and does not implement. The lattice of interfaces, containment by instance search (`Iface.Sub`), and the laws asked where they are used (`Iface.Composable`, `Iface.MaskMono`). |
| `CallSpec.lean` | 291 | `CallSpec`: an interface in the usual form of a specification of calls, its interface in every evaluation context (`CallSpec.iface`), unions. |
| `Total/Judgment.lean` | 343 | `twp`: the least fixed point of the step functional, for total correctness, with its rules. |
| `Closure.lean` | 430 | One step against an interface (`wpStep S d J`: a step of the program, or an operation of `J`) and the closure `wpClo S d` of bind, weakening and update, with its compatibility (`wpClo_wcompatible`). |
| `Judgment.lean` | 813 | **The judgment.** `gwp S d J r g E e Φ` is the parameterized coinduction of `ProgramLogic/Coinduction/GPaco.lean` at the step, up to the closure; `pwp S d J X` is `gwp` at the guarded hypothesis `X` alone. The rules: value, bind, frame, update, monotonicity, coinduction (`gwp_cofix`). At no hypothesis and a composable interface it is the greatest fixed point (`pwp_eq_gfp`). |
| `World.lean` | 382 | Simulation for the judgment (`gwp_sim`, `pwp_bot_sim`) and what follows from it: monotonicity in the domain, the decoder and the interface at once (`gwp_mono_world`). |
| `Call.lean` | 186 | The rule of a call, and what makes the operations of a library usable by a client (`CallSpec.Callable`). |
| `Link.lean` | 453 | **Linking** (`pwp_link`): a client against an interface, with handles that implement it, is a judgment against the residual interface. It is the closing theorem under a change of world. |
| `WeakestPre.lean` | 170 | Declares nothing. It imports the files above, and its docstring is the overview of the judgment: the parameters, and where each rule is. |
| `Implements.lean` | 411 | The algebra of implementations (`CallSpec.Impl`, `CallSpec.Implements`): unions, weakening, shifted specifications, residual interfaces that keep the names of a library. |
| `Licence.lean` | 469 | The licence of a knowledge `G : H → PROP`, as families over tokens, with the tokens as a parameter and nothing of the theory of knowledge: the operations of an instance `h`, for some `h` whose `G h` is given (`Iface.family`, `CallSpec.family`). Implementations of the instances implement the family (`CallSpec.Implements.family`). From an instance to its family (`gwp_of_instance`); handles (`CallSpec.handle`). |
| `Compose.lean` | 150 | Declares nothing. The overview of composition: what is linked with what, and the rule for each case. |
| `Adequacy.lean` | 208 | The half of adequacy that is inside the logic: the judgments of a thread pool are preserved by steps; progress; the postcondition. |
| `Total/Adequacy.lean` | 255 | The same for total correctness. |

### `ProgramLogic/Level/` (5 files, 983 lines)

The judgment in the model: the judgment of `ProgramLogic/Judgment/` at the instance of
invariants in the tower, `Model/InvTower/`, in any world that has invariants (`[InvIn GF U]`).

| File | Lines | What it holds |
|---|---|---|
| `WeakestPre.lean` | 312 | A judgment over a cut fits at the cut (`fits_wpStep`, `fits_pwp_bot`), for interfaces that preserve fitting (`Iface.FitsAt`). Rank inference for judgments. |
| `Adequacy.lean` | 218 | **Adequacy in the model**: from a valid base resource, no reachable thread is stuck and results satisfy the postcondition (`pwp_adequacy`); the thread pool terminates (`twp_total`). |
| `Compose.lean` | 146 | The composition rules at cuts; call specifications that preserve fitting (`CallSpec.FitsAt`). |
| `Level.lean` | 245 | `pwpAt b J X E e Φ`: the judgment at a level `b`, at the decoder of the development (`LabelGS`), the form in which specifications are written. It is the floor at `b` of the judgment at every higher level (`pwpAt_floor`). Linking across levels (`CallSpec.pwpAt_link_names`), adequacy at a level (`pwpAt_adequacy`). |
| `Licence.lean` | 62 | The licence of a knowledge preserves fitting (`CallSpec.FitsAt.family`); for tokens of rank zero, by instance search (`CallSpec.FitsAt.family_of_hasRank`). |

### `ProgramLogic/Stored/` (1 file, 108 lines)

Library: a judgment kept in the state, defined as a knowledge.

| File | Lines | What it holds |
|---|---|---|
| `Judgment.lean` | 108 | `stored S d J := known (wpStep S d J)`. The step is monotone, so the knowledge is exact: it is the judgment (`stored_eq_gfp`, `stored_eq_pwp`). The two judgments are knowledge at the two extreme cuts of their step: the stored judgment in the open world (`stored_eq_knownAt`), the total judgment at the least closed cut (`twp_eq_knownAt`). No rank: storage in the tower is in `ProgramLogic/Combined/Stored.lean`. |

### `ProgramLogic/Knowledge/` (2 files, 668 lines)

Library: claims about code, stored in the invariants that their code opens. What is known comes
from `Model/Knowledge/` and the licence from `ProgramLogic/Judgment/Licence.lean`; the program
logic adds the guard (`ProgramLogic/Coinduction/Closing.lean`), and for total correctness uses
the measure (`Model/Regimes/Measure.lean`). Knowledge and no rank: storage of a claim is in
`ProgramLogic/Combined/Claims.lean`. The theory is `docs/consistent-knowledge.md`.

| File | Lines | What it holds |
|---|---|---|
| `Claims.lean` | 497 | Claims about code. The decoder depends on the knowledge, so an invariant holds `G c` where it would hold a judgment. Validity (`Claims.valid`) is a step into the judgment against the licence (`Claims.runSpec`). The licence law and the closing (`Claims.Consistent.pwp_close`, an instance of `Lattice.Consistent.sound`); what is known (`Claims.known`) is a judgment (`Claims.known_pwp`). |
| `ClaimsTotal.lean` | 171 | Claims of total correctness: the measured validity of the total judgment, so a claim runs only claims below it in a well-founded order (`Claims.tknown_twp`). |

### `ProgramLogic/Tokens/` (1 file, 63 lines)

Library: the licence of a table of tokens.

| File | Lines | What it holds |
|---|---|---|
| `Table.lean` | 63 | The bridge: a table of tokens whose handles implement their calls implements its licence (`CallSpec.Implements.invFam`). The docstring says why a token is not what is known. |

### `ProgramLogic/Scoped/` (1 file, 249 lines)

Library: the judgment at the logic of scopes of `Model/Scoped/`.

| File | Lines | What it holds |
|---|---|---|
| `Instance.lean` | 249 | The same judgment at the monotone predicates over a preorder of scopes, whose ghost state is lifted in `Model/Scoped/Instance.lean`: the program parameters lift (`programGMonPred`, `LiftsProgramG`), the step functional at an index (`monPred_at_wpPre_liftDec_elim_frame`, `monPred_at_wpPre_liftDec_intro`), and a closed lifted judgment is a closed judgment of the base logic and conversely (`monPred_at_pwp_closed`, `pwp_embed_closed`). |

### `ProgramLogic/Combined/` (2 files, 231 lines)

Library: claims and stored judgments in the tower, where the two foundations meet in the
program logic (R6). The model contributes one fact, storage of what is known
(`Model/Combined/Support.lean`); these files show that the validity of claims and the step of the
judgment are validities that preserve fitting.

| File | Lines | What it holds |
|---|---|---|
| `Claims.lean` | 132 | Claims at a level of the tower (`Claims.AtLevel`): the validity of a claim at a knowledge that fits fits (`Claims.AtLevel.fits_valid`), so every global knowledge fits at the level and so does what is known (`Claims.AtLevel.fits_global`, `Claims.AtLevel.fits_known`, by `fits_generated` and `fits_known`): a claim is stored at the rank that its code opens. The same for total correctness (`Claims.AtLevel.fits_tvalid`, `Claims.AtLevel.fits_tglobal`, `Claims.AtLevel.fits_tknown`). |
| `Stored.lean` | 99 | The stored judgment over the cut at `r` is the judgment at the level `r` (`storedAt_eq_pwpAt`) and fits at `r` (`fits_storedAt`, by `fits_pwp_iface`), so an invariant of rank `r` holds it; it is a floor at every larger world (`storedAt_floor`). |

## 5. HeapLang

| Directory | Tier | Imports |
|---|---|---|
| `HeapLang/` | instance | `Model/Heap/`, `Model/Tokens/`, `ProgramLogic/Judgment/`, `ProgramLogic/Level/`, `ProgramLogic/Scoped/` |

Every module of `HeapLang/` reaches Iris-Lean's HeapLang (R3). With R1 and R2, a file of the
library mentions HeapLang exactly when it is in `HeapLang/`: the theory is general in the
language, and nothing general is left in the instance. The heap of the model and the
judgment are joined here, for one language.

### `HeapLang/` (10 files, 1574 lines)

The object language of the examples. Not a technique: an instance of the language interface
of the program logic, at the heap of the model.

| File | Lines | What it holds |
|---|---|---|
| `Basic.lean` | 71 | The logic at the HeapLang of Iris-Lean: the state interpretation and the notation. |
| `Laws.lean` | 465 | The laws of the heap operations and of `fork`. |
| `Reshape.lean` | 309 | Evaluation contexts by instance search. |
| `Exec.lean` | 73 | Concrete executions, for the examples that run a program. |
| `Total.lean` | 123 | The laws of the total judgment at HeapLang. |
| `Tactics.lean` | 241 | The tactics of the examples. |
| `HeapLang.lean` | 49 | Declares nothing: it imports the six files above. |
| `Adequacy.lean` | 110 | Adequacy of HeapLang programs from the empty heap, at a base `HeapCam Loc (Option Val) × G`, in any world that has invariants (`pwp_adequacy_heap`, `twp_total_heap`, `pwpAt_adequacy_heap`), and in a section of its own with no names (`pwpAt_adequacy_noLabels`). |
| `TokensAdequacy.lean` | 105 | The same from the free registries of tokens (`tokFree []`), when `G` has the registry algebra as a component (`TokenIn`): `pwpAt_adequacy_tokFree`, `pwpAt_adequacy_tokAuth`. |
| `Scoped.lean` | 28 | For HeapLang, the program interface found at the logic of scopes is the embedded one (`liftsProgramG_heapLang`, by `rfl`), so the lemmas of `ProgramLogic/Scoped/Instance.lean` apply to HeapLang programs. |

## 6. The examples

The examples are divided as the theory is. A file of `Examples/Model/` does not reach a language
through its imports, and a file of `Examples/ProgramLogic/` does (R4). An example directory
tests the part of the same name; `Basics`, `Library` and `Compose` test the core, and `Ghost`
tests the core of ghost state with its libraries of saved propositions and invariants. The two
directories `Foundations/` test the foundations: each of their files uses exactly the foundation
that `scripts/check-layers.py` lists for it, stratification alone, knowledge alone, or both
(R6). No library file imports an example.

An example that mentions the world is stated for any ghost state `GF` that has the components
it uses, `[InvIn GF U]` for invariants: its theorems hold in every world that has invariants. A
closed theorem chooses its world where it applies adequacy, such as `Over NoLabels RegF`, the
world that has invariants with no names and nothing else.

### `Examples/Model/Basics/` (2 files, 151 lines)

The logic alone, and a limit of self-reference.

| File | Lines | What it holds |
|---|---|---|
| `ProofMode.lean` | 90 | The proof mode of Iris-Lean at `Pred M`. |
| `NegativeFixpoint.lean` | 61 | No proposition is a wand from itself (`no_negative_fixpoint`): why a task cannot simply receive its own queue. |

### `Examples/Model/Foundations/` (2 files, 103 lines)

Each foundation of the model by itself, with no program.

| File | Lines | What it holds |
|---|---|---|
| `Storage.lean` | 54 | Stratification alone: no name, no invariant, no knowledge. With no names a rank stores exactly what fits at it (`native_exact`). The receipt of a save under a ghost name of rank `r` is not stored at `r` and is stored at `Rank.succ r` (`Foundations.Storage.receipt_rank`); a proposition is saved, then the receipt of that save one rank up (`Foundations.Storage.save_twice`). |
| `TwoClaims.lean` | 49 | Knowledge alone, on a lattice: no rank and no logic. Two claims, one valid always and one valid exactly when the knowledge omits it. The equation has no exact solution (`TwoClaims.no_solution`), and what is known is the first claim and not the second (`TwoClaims.first_known`, `TwoClaims.second_not_known`). |

### `Examples/Model/Order/` (1 file, 202 lines)

Order theory over a logic and the tower.

| File | Lines | What it holds |
|---|---|---|
| `MixedFixpoint.lean` | 202 | A fixed point that is inductive in its steps and coinductive at named points (`mixedFix`), linking through it (`mixedFix_link`, `mixedFix_link_seg`), and fitting at a rank (`fits_mixedFix_of`). Lattice statements only; a note that no library file imports. |

### `Examples/Model/Ghost/` (4 files, 814 lines)

Higher-order and first-order ghost state, with no program: worlds of several components, saved
propositions, and named ghost state in the base.

| File | Lines | What it holds |
|---|---|---|
| `Worlds.lean` | 161 | Worlds as products of components found by instance search. The world of invariants alone is the world over `Over U RegF`. In a world of invariants and saved propositions (`Worlds.TwoGF`), a saved proposition of rank `0` is put in an invariant of rank `1`, which is opened and closed, and adequacy reads off its name (`fupd_soundness`); a world of three components (`Worlds.ThreeGF`). |
| `BaseNames.lean` | 120 | Named first-order ghost state in a base of two components (`BaseNames.TBase`): exclusive tokens allocated at fresh names (`BaseNames.tok_alloc`, by `ownBaseNamed_alloc`) and updated, of rank `Rank.zero` (`BaseNames.hasRank_tok`). |
| `Saved.lean` | 475 | Saved propositions and predicates in use: allocation and exact agreement; the discipline of ranks (a saved proposition of rank `2` has rank `3`, ghost state of rank `3` holds it, and it does not fit at `2`); mutable higher-order ghost state, by a first-order pointer to a saved proposition (`ExclPtr`, `AuthPtr`). |
| `SavedSelf.lean` | 58 | A saved proposition about the cell that saves it (`SavedSelf.exists_savedProp_self`): the name `γ` means that the ghost name `γ` holds the name `γ`. It does not fit at its rank (`SavedSelf.not_fits_selfD`), so it is held by a name. No invariant is involved. |

### `Examples/Model/Knowledge/` (2 files, 1001 lines)

The tests of the model alone: consistent knowledge with no program, stored at the rank that it
speaks of.

| File | Lines | What it holds |
|---|---|---|
| `StoredUpdate.lean` | 420 | A knowledge that is no judgment: masked updates that open the invariants of their own rank, of mixed variance in their world, are what is known for their validity (`update`), fit (`fits_update`, by `fits_known`), and are stored in an invariant of that rank. A client that takes one out runs it (`slot_run`, by `known_elim`); the closed instance (`main`, `main_adequate`). The proof of a claim may move a stored claim and may not run it (`update_valid_true`, by `known_elim_true`). The same at a cut (`fits_updateAt`, `slot_runAt`). |
| `MeasuredUpdate.lean` | 581 | A stored view shift with a measure: the closing that the model has. Claims indexed by `Nat`, with the measured validity of a masked update (`Lattice.measured`). The proof of a claim runs the stored claim below it that it finds in an invariant of the same rank (`pre_stored`, by `measured_intro`; `pre_update`); a stored update runs (`stored_run`, by `known_measured_le`) and fits at the rank that it speaks of (`fits_stored`, by `fits_measured`). The three are the library's (`Model/Regimes/BIMeasure.lean`, `Model/Combined/Support.lean`). The closed client (`client_nat`, `not_stored_entails_false`). |

### `Examples/Model/Labels/` (4 files, 1754 lines)

Blocks of labels, and names held by saved propositions, with no program.

| File | Lines | What it holds |
|---|---|---|
| `Calculations.lean` | 331 | The calculations of note 2, on lattices of sets. |
| `WorldUpdate.lean` | 230 | An update relative to a world is neither monotone nor antitone in the world. |
| `Lookup.lean` | 805 | Quantification over the labels of one rank, as a block, in any world that has invariants (`LookupExamples.lookupBlock`). The least and the greatest solutions differ (`lookupGfp_not_entails_lookupLfp`); the meaning of a lookup name fits at no rank up to its own (`lookup_strict_gain`). |
| `LabelSum.lean` | 388 | Two libraries of names at one decoder, by a sum of signatures and of open blocks: references to saved propositions, and lookups. A saved proposition holds the meaning of a lookup name (`savedProp_lookup_name`, by `storable_name`), and one update allocates a saved proposition, an invariant registered with a reference to it and the lookup invariant of that name (`savedProp_lookup_alloc`). |

### `Examples/Model/Contracts/` (7 files, 3435 lines)

Contracts that are also the tests of contracts: the order theory of note 3, then
continuations and a context switch on machines that the examples define themselves. They
import no language, so the antitone regime is worked out here with none of the program logic.

| File | Lines | What it holds |
|---|---|---|
| `RelationalTests.lean` | 910 | The order theory of note 3, §1.1–§2.5, with its counterexamples. |
| `PositiveCone.lean` | 372 | An anchored fixed point outside program logic: the positive cone (`anchored_nonneg`). |
| `Continuation.lean` | 535 | A continuation contract that is its own contextual weakest precondition (`valid_eq_cwp`). |
| `Switch/ReflectionRegistry.lean` | 226 | Handler certificates, the spatial shell and the rigid wand: the registry of the switch example. |
| `Switch/Hart.lean` | 430 | One hart at the interface between a process and the scheduler (`code_pair_unique`, `healthy_safe`). |
| `Switch/Instance.lean` | 825 | A resumption wand stored across a context switch: the instance of the theory. |
| `Switch/FixedHandler.lean` | 137 | A fixed installed handler: where the positive result stops (`dormant_safe`). |

### `Examples/Model/Tokens/` (1 file, 98 lines)

Why a static library indexes its instances by a table.

| File | Lines | What it holds |
|---|---|---|
| `NoUniversalTable.lean` | 98 | No table of propositions of a level contains them all (`exists_not_entry`). |

### `Examples/ProgramLogic/Basics/` (4 files, 1005 lines)

Invariants, nesting and ranks, with programs.

| File | Lines | What it holds |
|---|---|---|
| `Nested.lean` | 351 | Nested invariants and a weakest precondition inside an invariant, at natural and at ordinal ranks. |
| `OrdinalHeap.lean` | 159 | A HeapLang program at ordinal ranks, closed by adequacy (`counterProg_safe`). |
| `HeapLangBasic.lean` | 210 | Small HeapLang programs: the rules and the tactics in use. |
| `InvNotCovariant.lean` | 285 | An invariant of `P` is not an invariant of a weaker `Q`: a program that reads and restores tells them apart (`not_invCovariant`). |

### `Examples/ProgramLogic/Foundations/` (4 files, 630 lines)

One proof of a callback that stores itself, by knowledge, closed with no rank and on the tower;
then what the ranks add. Read in this order.

| File | Lines | What it holds |
|---|---|---|
| `Callback.lean` | 222 | Knowledge alone, against an interface. In any logic with a registry of invariants and a heap, a `Layout` gives names, labels and a decoder, and `Layout.Realizes` asks that the decoder give the label of a cell its body at the global knowledges. From it alone: `exchange l`, which puts itself in the cell and runs the previous occupant, is a task (`Realizes.exchange_task`, by `Claims.known_fix_pure_step`), and a program that allocates a cell and runs it has a closed judgment (`Realizes.demo_closed`). No rank, no fitting, no model of the registry. |
| `CallbackFlat.lean` | 100 | Knowledge alone, closed. On the flat world of `Model/Inv/Flat.lean` over the heap (`flatHeap`) the label of a cell is its location and the decoder is the body, so the layout realizes the interface by `rfl` (`CallbackFlat.realizes`); a closed judgment over all names is safe at any decoder (`CallbackFlat.flat_safety`), and the program is safe from the empty heap (`CallbackFlat.demo_safe`). |
| `CallbackTower.lean` | 219 | Both foundations. The same proof closed at a level of the tower: the decoder reads the knowledge through a floor at the rank of each cell, and every global knowledge fits, so the floors disappear and the layout realizes the interface (`CallbackTower.realizes`, `CallbackTower.demo_safe`). A client keeps a private proposition next to a task in a native invariant one rank up (`CallbackTower.outer_alloc`, `CallbackTower.outer_run`); the body at what is known is stored by a name and natively (`CallbackTower.both_routes`, `CallbackTower.save_both`). |
| `CallbackDecoder.lean` | 89 | Both foundations. At rank `0` the validity with the floors and the validity with none agree at the knowledges that fit, so the decoder with no floor selects the same tasks (`CallbackDecoder.same_tasks`, by `same_on_support`), and at the tasks it is stratified (`CallbackDecoder.simple_stratified`). The comparison is on one carrier and at the first rank. |

### `Examples/ProgramLogic/Library/` (7 files, 3408 lines)

Libraries linked through interfaces, one interface per instance.

| File | Lines | What it holds |
|---|---|---|
| `TaskQueueCode.lean` | 162 | The code of Lantana's task queue and the setting of the examples; `taskWp`, the judgment of a task. |
| `Lock.lean` | 662 | A spin lock as a library: its calls (`lockCalls`), its implementation (`Lock.implements`), a linked client (`client_safe`). The smallest complete example of linking. |
| `LockedQueue.lean` | 375 | A queue on the lock, over any element predicate. An element cannot own the handle of its queue (`not_fits_isQueue`). |
| `TaskQueue.lean` | 900 | The task queue, whose tasks put tasks into it, as an interface: `queueCalls`, `queue_implements`, `queue_link`. |
| `TaskQueueClient.lean` | 499 | A reentrant task, by induction and by coinduction (`decr_spec`, `decr_spec_coind`), and the closed program (`main_safe`). |
| `WithLock.lean` | 477 | `withLock l f` runs a callback of the client between two pieces of library code; linked under evaluation contexts. |
| `ModifyOnWithLock.lean` | 333 | A library on `withLock` whose wrapper runs its client's code (`modify_safe`). |

### `Examples/ProgramLogic/Compose/` (4 files, 1154 lines)

Composition: several libraries, levels and decoders in one program.

| File | Lines | What it holds |
|---|---|---|
| `TaskQueueLock.lean` | 455 | A task queue and a lock in one program, linked in two ways (`main3_safe`); in a world of invariants and saved propositions, at a decoder assembled from two libraries of names (`main3_safe_labels`). |
| `TaskQueueWorlds.lean` | 345 | An open specification moved to a larger world: the domain, the decoder, the interface and the mask change at once (`main4_safe`). |
| `TaskQueueWithLock.lean` | 303 | A queue whose tasks run callbacks under a lock (`main5_safe`). |
| `MixedFixpoint.lean` | 51 | The mixed fixed point of `Examples/Model/Order/MixedFixpoint.lean` with the step functional as its step operator: a weakest precondition that is inductive in its steps, which over a cut fits at the cut (`fits_mixedFix_wpPre`). A note. |

### `Examples/ProgramLogic/Knowledge/` (4 files, 1959 lines)

Claims: code stored in the invariant that it opens.

| File | Lines | What it holds |
|---|---|---|
| `StoredTask.lean` | 500 | A task stored in the invariant that it opens: Landin's knot, a task that stores itself (`knot_isTask`, `storeSelf_isTask`, `main_safe`). |
| `StoredTaskTotal.lean` | 369 | The same for total correctness: tasks carry a measure (`mainT_total`). |
| `KnotFactorial.lean` | 551 | Claims with an argument and a result: the knot computes the factorial, and terminates (`main_result`, `main_total`). |
| `TwoLevels.lean` | 539 | Two levels of claims: exact across levels, robust within one (`main2_safe`). |

### `Examples/ProgramLogic/Stored/` (2 files, 1696 lines)

Stored judgments as floors.

| File | Lines | What it holds |
|---|---|---|
| `StoredCodeFloor.lean` | 1020 | Nested triples (`isFun`) and one-shot tasks (`isTask`) as floors of judgments (`mainA_safe`, `mainB_safe`). |
| `TaskQueueFloor.lean` | 676 | The task queue storing floors (`main_safeF`). |

### `Examples/ProgramLogic/Labels/` (2 files, 1011 lines)

Blocks of labels in programs.

| File | Lines | What it holds |
|---|---|---|
| `SameInvariantWP.lean` | 424 | A weakest precondition stored in the invariant that it mentions, as the exact solution of a block (`wspec_iff`). |
| `NodeInvariants.lean` | 587 | Recursive data protected by invariants at one rank; Landin's knot with labels (`knot_spec`, `knot_safe`). |

### `Examples/ProgramLogic/Contracts/` (2 files, 1559 lines)

Contracts of continuations in HeapLang.

| File | Lines | What it holds |
|---|---|---|
| `ContinuationInvariant.lean` | 698 | The contract of `Examples/Model/Contracts/Continuation.lean` in the invariant that it can open (`relayPar_safe`). |
| `SlotContract.lean` | 861 | The weakest precondition of a continuation, stored in the slot that it resumes through (`anchored_good`, `client_safe`). |

### `Examples/ProgramLogic/Static/` (6 files, 2976 lines)

Static libraries: instances are tokens and creation is a call, so the interface mentions no
run-time value.

| File | Lines | What it holds |
|---|---|---|
| `TaskQueueStatic.lean` | 564 | The task queue as a static library (`queueLib_implements`, by the table theorem of `ProgramLogic/Tokens/Table.lean`). |
| `TaskQueueStaticClient.lean` | 385 | Its clients: queues created at run time (`main_static_safe`, `mainSpawn_safe`). |
| `TaskQueueCompose.lean` | 263 | Two queues whose tasks call each other (`main2_safe`). |
| `LockStatic.lean` | 723 | The lock as a static library; the resources come from a table (`lockLib_implements`). |
| `TaskQueueLockStatic.lean` | 362 | Both static libraries in one program (`main3S_safe`). |
| `LockHandle.lean` | 679 | Handles of locks indexed by the protected proposition (`mainSlot_safe`, `mainBoth_safe`). |

### `Examples/ProgramLogic/Tokens/` (10 files, 4061 lines)

Tables of code named by tokens.

| File | Lines | What it holds |
|---|---|---|
| `ClosuresSpec.lean` | 784 | A table of functions: its interface and the rules of its clients. Its table of saved predicates names each entry by two saved predicates, each named by a rank and a ghost name (`pwpAt_fn_create_saved`). |
| `Closures.lean` | 710 | Its implementation and linking (`fn_implements`, `fn_link`). |
| `ClosuresClient.lean` | 415 | Clients: recursion, Landin's knot, counters (`knot_safe`, `counters_safe`). |
| `OneShot.lean` | 447 | A queue of one-shot tasks, which own what they run (`mainO_safe`). |
| `TokenQueue.lean` | 288 | A queue of code tokens: no judgment in a resource. |
| `TokenQueueClient.lean` | 359 | A client: one table, one link (`mainT_safe`). |
| `TokenQueueTwo.lean` | 221 | Two token queues whose tasks put into each other (`mainTwo_safe`). |
| `SavedFn.lean` | 254 | Functions with their own specification: the table of saved predicates, as triples (`isFn`); adequacy in a world of invariants and saved predicates (`fn_adequacy_saved`). |
| `TokenQueueSaved.lean` | 335 | The token queue at that table (`mainS_safe`). |
| `Submit.lean` | 248 | A library above the token queue, generic in the specification of its client (`mainSub_safe`). |

### `Examples/ProgramLogic/Scoped/` (1 file, 1060 lines)

The logic of scopes.

| File | Lines | What it holds |
|---|---|---|
| `LockScoped.lean` | 1060 | Locks created at run time and known in a scope (`mainFork_safe`, `mainSpawn_safe`). |

### `Examples/ProgramLogic/Kernel/` (13 files, 6385 lines)

A small machine with harts and a context switch, and kernels on it. The largest test of
interfaces.

| File | Lines | What it holds |
|---|---|---|
| `Machine.lean` | 403 | The machine: harts, registers, memory, a timer interrupt, a context switch. |
| `Rules.lean` | 919 | Its proof rules (`gwp_hstep`). |
| `Smoke.lean` | 331 | Smoke tests (`count_safe`, `trap_safe`). |
| `Store.lean` | 737 | The context store and its interface (`swtchSpec`, `swtch_linked`). |
| `SwtchRoutine.lean` | 137 | The switch as a routine. |
| `Sched.lean` | 710 | A scheduler for two harts and two processes, against the store (`yield_spec`). |
| `Boot.lean` | 247 | What the kernels share: contexts, boot, the closed world. |
| `Coop.lean` | 418 | A cooperative kernel (`coop_safe`). |
| `CoopRoutine.lean` | 72 | The same with the switch as a routine (`coopRoutine_safe`). |
| `Preempt.lean` | 893 | A preemptive kernel (`preempt_safe`). |
| `Fork.lean` | 369 | A kernel that creates a process at run time (`fork_safe`). |
| `LockSched.lean` | 708 | The lock `p->lock` of xv6, held across the switch: the scheduler. |
| `LockKernel.lean` | 441 | The kernel with that lock (`lock_safe`, `lockRoutine_safe`). |

## 7. A reading order

Every file starts with a module docstring that says what it holds and what it builds on. For
a file, read the docstring, then the statements named in its brief; read a proof only where
the statement surprises. The order follows the two parts.

1. *The tower and ghost state* (an hour). `Model/Logic/Pred.lean`; `Model/Tower/World.lean`
   (the docstring, `World`); `Model/Tower/Fits.lean` (`Fits.iff_exists_lift`, `lift_repr`);
   `Model/Ghost/Own.lean` (`ownAt_updV`, `fits_ownAt`, `not_fits_ownAt`); `Model/Ghost/In.lean`
   (`GhostIn`, `ownIn`); `Model/Ghost/Named.lean` (`own_alloc`); `Model/Ghost/Labels.lean`
   (`dec`, `dec_native`, `Storable`); `Model/Tower/Floor.lean` (`floor_intro`, `floor_elim`).
   Test: `Examples/Model/Ghost/Worlds.lean`.
2. *Saved propositions and invariants, as ghost state* (an hour). `Model/Saved/Saved.lean`
   (`savedProp_alloc`, `savedProp_agree`); `Model/InvTower/Registry.lean` (`InvIn`,
   `instRegistry`, `fupd_soundness`); `Model/InvTower/Invariants.lean` (`invP_alloc`,
   `invP_acc`, `not_fits_invP`). Test: `Examples/Model/Ghost/Saved.lean`,
   `Examples/Model/Ghost/SavedSelf.lean`, then `Examples/ProgramLogic/Basics/Nested.lean`.
3. *Self-reference at one rank* (an hour). Part 1 of `docs/consistent-knowledge.md`;
   `Model/Knowledge/Knowledge.lean` (`Lattice.Generated`, `Lattice.known`,
   `Lattice.known_consistent`, `Lattice.known_coind`, `Lattice.same_known`);
   `Model/Knowledge/Cut.lean` (`Lattice.knownAt`, `Lattice.knownAt_consistent`,
   `Lattice.knownAt_self`); `Model/Knowledge/Robust.lean` (`Lattice.Robust.sSup`,
   `Lattice.knownAmong_generated`); `Model/Knowledge/BIKnowledge.lean` (`known_elim`,
   `known_intro`, `knownAt_coind`). Test: `Examples/Model/Foundations/TwoClaims.lean`.
4. *The two foundations together* (half an hour). `Examples/Model/Foundations/Storage.lean`;
   `Model/Combined/Support.lean` (`fits_generated`, `fits_knownAt`, `same_on_support`,
   `two_routes`). Test: `Examples/Model/Knowledge/StoredUpdate.lean`, then
   `Examples/Model/Knowledge/MeasuredUpdate.lean`.
5. *The judgment* (an hour). `ProgramLogic/Coinduction/GPaco.lean`,
   `ProgramLogic/Coinduction/Simulation.lean`; `ProgramLogic/Judgment/Closure.lean` (`wpStep`),
   `ProgramLogic/Judgment/Judgment.lean` (`gwp`, `gwp_cofix`), `ProgramLogic/Judgment/Link.lean`
   (`pwp_link`). Test: `Examples/ProgramLogic/Library/Lock.lean`.
6. *The judgment in the model* (half an hour). `ProgramLogic/Level/WeakestPre.lean`,
   `ProgramLogic/Level/Level.lean`, `ProgramLogic/Level/Adequacy.lean`. Test:
   `Examples/ProgramLogic/Library/TaskQueue.lean` and
   `Examples/ProgramLogic/Library/TaskQueueClient.lean`, the task queue of Lantana.
7. *Claims* (an hour). `ProgramLogic/Coinduction/Closing.lean` (`Lattice.Consistent.sound`);
   `ProgramLogic/Judgment/Licence.lean`; `ProgramLogic/Knowledge/Claims.lean` (`Claims.valid`,
   `Claims.Consistent.wpStep_iface`, `Claims.known_pwp`). Test:
   `Examples/ProgramLogic/Foundations/Callback.lean`, `CallbackFlat.lean`, `CallbackTower.lean`
   and `CallbackDecoder.lean`, in this order, then `Examples/ProgramLogic/Knowledge/StoredTask.lean`
   with `ProgramLogic/Combined/Claims.lean`.
8. *The libraries*, each with the example directory of the same name. In the model,
   `Model/Regimes/` first; then `Model/Combined/Block.lean` and `Model/Contracts/Antitone.lean`
   from their statements at a cut (`blockAt`, `Lattice.anchored_iff_knownAt`). In the program
   logic, `ProgramLogic/Stored/Judgment.lean` and `ProgramLogic/Tokens/Table.lean` backwards.

## 8. The main theorems

| Claim | Theorem | File |
|---|---|---|
| a proposition that fits at a rank is an element of the carrier of that rank, so storage by value is exact | `Fits.iff_exists_lift`, `lift_repr`; `dec_native` | `Model/Tower/Fits.lean`; `Model/Ghost/Labels.lean` |
| any proposition is stored as its floor | `floor_intro`, `floor_elim` | `Model/Tower/Floor.lean` |
| ghost state of a rank has the rules of ghost state, and owning it does not fit at its rank | `ownIn_updV`, `not_fits_ownIn` | `Model/Ghost/In.lean` |
| names are allocated, at a rank and in the base | `own_alloc`; `ownBaseNamed_alloc` | `Model/Ghost/Named.lean`; `Model/Ghost/Base.lean` |
| what ghost state of a rank can hold: a proposition that fits there, or the meaning of a name, and nothing else | `storable_of_fits`, `storable_name`, `storable_iff`, `Storable.fits` | `Model/Ghost/Labels.lean` |
| saved propositions: allocation is a basic update, and agreement is equality | `savedProp_alloc`, `savedProp_agree`, `savedPred_agree` | `Model/Saved/Saved.lean` |
| invariants are ghost state: the registry interface holds in every world that has the registry as a component | `instRegistry` | `Model/InvTower/Registry.lean` |
| the model is sound | `fupd_soundness` | `Model/InvTower/Registry.lean` |
| the registry has a model with no ranks, which is sound | `Flat.instRegistry`, `Flat.fupd_soundness_mask` | `Model/Inv/Flat.lean` |
| invariants have no later | `invP_alloc`, `invP_acc` | `Model/InvTower/Invariants.lean` |
| world satisfaction and masked updates over a cut fit at the cut | `fits_wsat`, `fits_fupd` | `Model/InvTower/Cut.lean` |
| the heap and tokens are components of the base | `instHeapG`; `instTokenG` | `Model/Heap/HeapTower.lean`; `Model/Tokens/TokensTower.lean` |
| what is known, the meet of the generated knowledges, is consistent with no hypothesis; coinduction; invariance | `Lattice.known_consistent`, `Lattice.known_coind`, `Lattice.same_known` | `Model/Knowledge/Knowledge.lean` |
| robust knowledges are closed under joins, and what is known is the greatest robust knowledge for the generated class | `Lattice.Robust.sSup`, `Lattice.knownAmong_generated`, `Lattice.knownAmong_le_known` | `Model/Knowledge/Robust.lean` |
| for any validity and any cut, what is known at the cut is consistent and inside the cut; every consistent knowledge is knowledge at a cut; the open world gives `known` | `Lattice.knownAt_consistent`, `Lattice.knownAt_le`, `Lattice.knownAt_self`, `Lattice.knownAt_top` | `Model/Knowledge/Cut.lean` |
| the rules of knowledge at a cut in the logic: elimination, introduction, completeness, exactness | `knownAt_elim`, `knownAt_coind`, `knownAt_self`, `knownAt_exact` | `Model/Knowledge/BIKnowledge.lean` |
| what is known at a cut that fits is stored at the rank that it speaks of; a change of validity invisible at the knowledges that fit changes nothing that is known | `fits_generated`, `fits_knownAt`, `fits_known`, `same_on_support` | `Model/Combined/Support.lean` |
| monotone regime: knowledge at a closed cut is exact, and the two extreme cuts give `gfp` and `lfp` | `knownAt_unfold`, `knownAt_top_eq_gfp`, `knownAt_lfp` | `Model/Regimes/BIMonotone.lean` |
| antitone regime: knowledge at a cut is what passes the cut | `Lattice.knownAt_of_antitone` | `Model/Regimes/Antitone.lean` |
| stratified knowledge with a cut at every rank is consistent | `Lattice.knownStratAt_consistent` | `Model/Regimes/Strata.lean` |
| measured validity: what is consistent for it entails the judgment; in the logic, what is known for it does, and it can be stored | `Lattice.le_of_le_measured`; `known_measured_le`; `fits_measured` | `Model/Regimes/Measure.lean`; `Model/Regimes/BIMeasure.lean`; `Model/Combined/Support.lean` |
| a block is knowledge at a cut, and its least and greatest interpretations are the two extreme cuts | `blockAt`, `blockAt_unfold`, `blockLfp_eq_lfp`, `blockGfp_eq_gfp`, `blockGfp_eq_known`, `blockLfp_ind` | `Model/Combined/Block.lean` |
| an anchored fixed point is knowledge at the cut of what passes its tests, and it is consistent | `Lattice.anchored_iff_knownAt`, `Lattice.Anchored.consistent` | `Model/Contracts/Antitone.lean` |
| names at run time: invariant families register instances | `invFam_acc`, `invFam_register` | `Model/Tokens/InvFam.lean` |
| the closing theorem | `Lattice.gpaco_bot_sim` | `ProgramLogic/Coinduction/Simulation.lean` |
| the guard: a consistent knowledge whose licence law holds is sound | `Lattice.Consistent.sound` | `ProgramLogic/Coinduction/Closing.lean` |
| coinduction for the judgment; it is a greatest fixed point | `gwp_cofix`, `pwp_eq_gfp` | `ProgramLogic/Judgment/Judgment.lean` |
| the judgment is monotone in all its parameters | `gwp_mono_world` | `ProgramLogic/Judgment/World.lean` |
| linking | `pwp_link` | `ProgramLogic/Judgment/Link.lean` |
| a judgment over a cut fits at the cut | `fits_pwp_bot` | `ProgramLogic/Level/WeakestPre.lean` |
| adequacy, for safety and for termination | `pwp_adequacy`, `twp_total`; `pwpAt_adequacy` | `ProgramLogic/Level/Adequacy.lean`; `ProgramLogic/Level/Level.lean` |
| a stored judgment is the judgment, and it fits | `stored_eq_pwp`; `fits_storedAt` | `ProgramLogic/Stored/Judgment.lean`; `ProgramLogic/Combined/Stored.lean` |
| the stored judgment and the total judgment are knowledge at the two extreme cuts of their step | `stored_eq_knownAt`, `twp_eq_knownAt` | `ProgramLogic/Stored/Judgment.lean` |
| a consistent knowledge implements its licence | `CallSpec.Implements.family`, `Claims.Consistent.impl` | `ProgramLogic/Judgment/Licence.lean`, `ProgramLogic/Knowledge/Claims.lean` |
| a known claim is a weakest precondition | `Claims.known_pwp` | `ProgramLogic/Knowledge/Claims.lean` |
| and it is stored at the rank that it opens | `Claims.AtLevel.fits_known` | `ProgramLogic/Combined/Claims.lean` |
| a known claim of total correctness terminates | `Claims.tknown_twp` | `ProgramLogic/Knowledge/ClaimsTotal.lean` |
| a table of tokens is consistent | `CallSpec.Implements.invFam` | `ProgramLogic/Tokens/Table.lean` |
| the model alone: a saved proposition about the cell that saves it, with no invariant | `SavedSelf.exists_savedProp_self`, `SavedSelf.not_fits_selfD` | `Examples/Model/Ghost/SavedSelf.lean` |
| the model alone: a stored knowledge that is no judgment runs; a stored claim runs the one below it by a measure | `StoredUpdate.main`, `MeasuredUpdate.client_nat` | `Examples/Model/Knowledge/` |
| each foundation alone: a receipt is stored one rank up; what is known when the equation has no solution | `Foundations.Storage.save_twice`; `TwoClaims.first_known`, `TwoClaims.second_not_known` | `Examples/Model/Foundations/` |
| one proof of a callback that stores itself, closed with no rank and on the tower | `Realizes.exchange_task`, `CallbackFlat.demo_safe`, `CallbackTower.demo_safe` | `Examples/ProgramLogic/Foundations/` |
| closed programs | `TaskQueue.main_safe`, `StoredTask.main_safe`, `KnotFactorial.main_total`, `Closures.knot_safe`, `Kernel.preempt_safe` | `Examples/ProgramLogic/` |

## 9. What a reviewer should know is not here

- No fairness and no liveness. Claims have a judgment for safety and one for termination.
- Tokens and scopes (`Model/Tokens/`, `Model/Scoped/` and their counterparts in
  `ProgramLogic/`) are not defined through `known` (section 1 says why).
  `Examples/ProgramLogic/Scoped/LockScoped.lean` states the interface of its locks directly; it
  is a family over the scope's knowledge in effect, and is not written with `CallSpec.family`.
- Blocks and contracts are knowledge at a cut. The storage, unfolding and coinduction of a
  block and the consistency and exactness of an anchored fixed point come from
  `Model/Knowledge/`, storage in `Model/Combined/Support.lean`, and the monotone or the
  antitone regime of `Model/Regimes/`. What is their
  own is the choice of the cut and its proof: that the two extreme cuts of a block are closed
  and fit (`lfp_fold`, `fits_lfp`), and the tests of a contract. Induction and strong
  coinduction for blocks come from the order base through `blockLfp_eq_lfp` and
  `blockGfp_eq_gfp`. `Lattice.Anchored` stays a structure on a partial order:
  `Examples/Model/Contracts/RelationalTests.lean` uses Theorem 1 on orders that are not given
  as complete lattices, a chain of three elements (`Lattice.chainRev_limit`) and any partial
  order (`Lattice.Anchored.cross_self`).
- A block at a cut that is not one of the two extreme cuts (`blockAt`) and stratified knowledge
  with a cut at every rank (`Lattice.knownStratAt`) are more general than any example needs; no
  example uses them yet.
- The flat model of the registry (`Model/Inv/Flat.lean`) has no native storage and no ghost
  state of propositions: it is there to show that knowledge closes a program with no rank. The
  package builds invariants on it, and one example adds the heap (`CallbackFlat.flatHeap`).
- Invariant names are not ghost names. The registry of invariants is ghost state of the tower,
  but an invariant name is allocated through `pend`, a part of the interface `Registry` of
  `Model/Inv/`, which its instance in `Model/Scoped/` and the program logic share, and not as a
  ghost name is (`own_alloc`). A registry built from named ghost state would remove `pend`
  from the interface; it is not built (`docs/stratified-higher-order-ghost-state.md`, §14).
- `GF` has no functor law. The world needs none, since the recursion is on the rank and `GF`
  is only applied, and no library uses one.
- The base of an example that no other example imports is fixed (for instance `OBase` of
  `Examples/ProgramLogic/Basics/OrdinalHeap.lean`). The examples that other examples use as
  libraries take their ghost state and their base as hypotheses: `[InvIn GF U]` and the
  components of saved propositions where they use them, and `[HeapIn Loc (Option Val) B]`,
  `[TokenIn Val B]` or `[HeapIn MCell Nat B]` for the base. Their closed developments fix the
  base where they apply adequacy (`QBase`, `FBase`, `TBase`, `KBase`), and the initial
  resources of a run are stated at a base that is a product `HeapCam Loc Val × G`
  (`heapInit`).
- Small lemmas of the core and the libraries that no example uses are the API of their
  definitions and were kept.

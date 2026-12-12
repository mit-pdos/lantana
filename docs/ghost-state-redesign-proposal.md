# Redesign proposal: the prototype on general higher-order ghost state

## Status

This proposes the second redesign of the prototype without step-indexing, the package
`no-step-index/NoStepIndex/` on the branch `agent/no-step-index-theory` (read at `374ca94`, which
has the first redesign: the theory in two parts, and knowledge at a cut as the one theory of
self-reference).

The theory is in `docs/stratified-higher-order-ghost-state.md` ("the theory" below). This
document says what the package becomes. The work is ordered in
`docs/ghost-state-redesign-plan.md`, and `docs/ghost-state-redesign-handoff.md` is for the agent
that carries it out.

The owner has decided the following (2026-12-12).

1. The whole theory is redesigned on the general form. A general and clean theory comes first,
   and its cost is not a constraint.
2. The names proposed in the theory are accepted (§14.1 there).
3. First-order ghost state gets the same structure as higher-order ghost state: components of
   the base by a class, and named ghost state with allocation in the base (§14.2 there).

Nothing of the branch `agent/no-step-index-theory` was changed. The design was checked by
compiling a ported copy of the package (§8).

## 1. What changes, in one page

Today the world of the model has one kind of higher-order ghost state built in, the registry of
invariants. The type of the world mentions the cell of an invariant, and every proposition has
the type `IProp I B U`, where `U` is the signature of the names that invariants may hold.

After the redesign the world is built over any ghost state. A constructor `GF` gives the ghost
state of one rank from the propositions of lower rank:

    Hlt r     = B × ((s : {s // s < r}) → GF (Carrier s))
    Carrier r = Hlt r → Prop
    World     = B × ((r : I) → GF (Carrier r))
    IProp I B GF = Pred (World I B GF)

A library of ghost state asks for its component of the world by a class, and a development
builds its world as a product of the components of its libraries. Invariants are one such
library. So are saved propositions, which no longer need invariants.

| | Today | After |
|---|---|---|
| Propositions | `IProp I B U` | `IProp I B GF` |
| Higher-order ghost state | the registry of invariants, in the world | any `GF`; a library asks `GhostIn F GF` |
| First-order ghost state | the base `HeapCam Loc Val × G`, and `RegCamIn H G` for tokens | any `B`; a library asks `BaseIn A B` |
| Names with allocation | invariant names only | `own r γ a` at a rank, `ownBaseNamed γ a` in the base |
| Labels and decoders | in `Model/Tower/Decoder.lean`, on top of the registry | `Model/Ghost/Labels.lean`, a layer of the core |
| Invariants | part of the tower | a library: `Model/Inv/` and its instance `Model/InvTower/` |
| Saved propositions | invariant names with the body `emp` | ghost state of their own, `Model/Saved/` |
| The decoder of a development | `InvGS I B U` | `LabelGS I B GF U` |

The program logic does not change. Its statements follow the type of propositions.

## 2. The package after the redesign

| Directory | Tier | Imports | Content |
|---|---|---|---|
| `Model/Order/`, `Model/Logic/` | core | nothing of the package | unchanged |
| `Model/Tower/` | core | `Model/Order`, `Model/Logic` | the world over any `GF`, ranks, `Fits`, `floor`, `HasRank` |
| `Model/Ghost/` | core | `Model/Tower` | ownership, components, names, labels and decoders |
| `Model/Knowledge/` | core | `Model/Order`; `Model/Tower` in `Tower.lean` only | unchanged |
| `Model/Regimes/` | library | `Model/Knowledge` | unchanged |
| `Model/Labels/` | library | `Model/Tower`, `Model/Ghost`, `Model/Knowledge`, `Model/Regimes` | blocks and signatures |
| `Model/Saved/` | library | `Model/Ghost` | saved propositions and predicates |
| `Model/Inv/` | library | `Model/Logic` | the seven present files, unchanged |
| `Model/InvTower/` | library | `Model/Inv`, `Model/Tower`, `Model/Ghost` | the instance of invariants in the tower |
| `Model/Contracts/` | library | `Model/Order`, `Model/Tower`, `Model/Regimes` | as today |
| `Model/Heap/` | library | `Model/Tower`, `Model/Ghost` | the heap, a component of the base |
| `Model/Tokens/` | library | `Model/Ghost`, `Model/Heap`, `Model/InvTower` | tokens, a component of the base |
| `Model/Scoped/` | library | `Model/Inv`, `Model/Heap` | unchanged |
| `ProgramLogic/Coinduction/` | core | as today | unchanged |
| `ProgramLogic/Judgment/` | core | as today (`Model/Inv` included) | unchanged |
| `ProgramLogic/Level/` | core | `ProgramLogic/Judgment`, `Model/Tower`, `Model/Ghost`, `Model/InvTower` | statements follow |
| `ProgramLogic/Stored/`, `Knowledge/`, `Tokens/`, `Scoped/` | library | as today | statements follow |
| `HeapLang/` | instance | as today | two adequacy files follow |
| `Examples/` | examples | everything | follow; the examples of saved propositions are rewritten |

The files of each directory are listed in the plan.

Three things follow from the table.

- The core of the model imports no library. `Model/Tower/` and `Model/Ghost/` reach neither
  `Model/Inv/` nor the algebra of an invariant cell. `Model/Algebra/` disappears: its one file,
  `Cell.lean`, is the algebra of the registry and moves to `Model/InvTower/`.
- `Model/Inv/` becomes a library of the model. The judgment is defined with the masked update,
  so the core of the program logic is built on this library. Rule R5 is restated for it (§6.7).
  Iris is the same: its program logic is built on its library of invariants.
- `Model/Tower/Registry.lean`, `Cut.lean`, `Invariants.lean` and `WorldOrder.lean` move to
  `Model/InvTower/`. `Model/Tower/Decoder.lean` becomes `Model/Ghost/Labels.lean`.
  `Model/Labels/Saved.lean` is replaced by `Model/Saved/Saved.lean`.

## 3. The core: `Model/Tower/` and `Model/Ghost/`

The theory describes it (§3 to §6 there). This section lists the declarations.

**`Model/Tower/`**: `Rank`, `World`, `IProp`, `Fits`, `FitsFix`, `Floor`, `HasRank`, `RankLe`.
The statements are the present ones with `GF` for `U`. What was said of a cell is said of the
ghost state of one rank: `World.point r a` is the world that has `a` at rank `r` and the unit
elsewhere, and `World.ghost f` has the family `f`. The world of today is the instance
`GF = Over U RegF`, by `rfl`.

**`Model/Ghost/Own.lean`**: ownership.

    ownBase b    -- an element of the base
    ownAt r a    -- an element of the ghost state of rank r
    ownGhost f   -- a family, at all ranks at once

with composition, validity, persistence, the unit, and updates stated for the validity without
index (`UpdV`, `ownAt_updV`, `ownBase_updV`). Ownership at rank `s` fits at every `r` above `s`
(`fits_ownAt`) and, when the element is valid and not below the unit, not at `s`
(`not_fits_ownAt`). Ownership of the base fits at every rank (`fits_ownBase`).

**`Model/Ghost/In.lean`**: components of the ghost state. `GhostIn F GF` is an injection of `F`
into `GF`, at every type, that preserves composition, the unit, validity, the order, updates and
the elements that are their own core. `GProd G₁ G₂` is the product, and a constructor is a
component of itself and of a product that has it on either side. `ownIn r a` and `ownGhostIn f`
are ownership in a component, with the rules of `Own.lean`.

**`Model/Ghost/Base.lean`**: components of the base (§4).

**`Model/Ghost/Names.lean`**, **`Named.lean`**: `GNamed F` is finite maps from ghost names to
elements of `F`, and `own r γ a` owns `a` under the name `γ` at rank `r`. A fresh name is
allocated for any valid element (`own_alloc`).

**`Model/Ghost/Labels.lean`**: labels and decoders. A label of rank `r` is a proposition of lower
rank or a name of the signature `U`. The decoder `dec D` reads both, for an interpretation `D`
of the names. `Stratified D` says that a name of rank `r` means a proposition that fits at
`Rank.succ r`. `Storable D r P` is what ghost state of rank `r` can hold. `Over U F` places a
library `F` in the world over labels. `LabelGS I B GF U` fixes the interpretation of a
development (§6.2).

## 4. First-order ghost state: the base has the same structure

The base `B` holds no proposition, and owning it fits at every rank. Today it has a fixed shape,
`HeapCam Loc Val × G`, with a class for one algebra (`RegCamIn H G`) and ownership `ownG`.
After the redesign it reads as the ghost state does.

| | First-order, in the base | Higher-order, at a rank |
|---|---|---|
| A component | `BaseIn A B` | `GhostIn F GF` |
| The world of a development | a product `B₁ × B₂` | a product `GProd G₁ G₂` |
| Ownership | `ownBaseIn a` | `ownIn r a` |
| With names | `BNamed A`, `ownBaseNamed γ a` | `GNamed F`, `own r γ a` |
| Allocation | `ownBaseNamed_alloc` | `own_alloc` |
| Where it fits | at every rank | above `r`, and not at `r` |
| What it may hold | elements of an algebra | elements of an algebra over labels of rank `r` |

`BaseIn A B` has the laws of `GhostIn` without the type argument: the injection preserves
composition, the unit, validity, the order, updates and the elements that are their own core.
The rules of `ownBaseIn` are those of `ownIn` (`ownBaseIn_op`, `ownBaseIn_valid`,
`ownBaseIn_updV`, `ownBaseIn_update`, `ownBaseIn_persistent`, `ownBaseIn_unit`), and a discrete
component has the usual non-deterministic update (`ownBaseIn_updateP`). `ownBase_pair` splits
ownership of a pair of a product.

The heap and the tokens are components.

    instance instHeapG  [HeapIn Loc Val B] : HeapG  (IProp I B GF) Loc Val
    instance instTokenG [TokenIn H B]      : TokenG (IProp I B GF) H

The points-to assertion and a token fit at every rank as today, so code of any rank holds them.
`ownG g` becomes `ownBaseIn g`, and `RegCamIn` goes away.

## 5. The libraries

**Saved propositions** (`Model/Saved/Saved.lean`). The ghost state of one saved label is an
agreement, in a world with the component `GNamed (Over U SavedF)`.

    saved r γ c         -- the name γ of rank r holds the label c
    savedProp D r γ P   -- it holds a label that D reads as P
    savedPred D r γ Φ   -- it holds a family of labels that D reads as Φ

    savedProp_alloc (h : Storable D r P) : ⊢ |==> ∃ γ, savedProp D r γ P
    savedProp_agree : savedProp D r γ P ∗ savedProp D r γ Q ⊢ ⌜P = Q⌝

Agreement is equality, with no later. Allocation is a basic update: there is no mask, no
namespace and no world satisfaction. A saved proposition of rank `r` fits above `r`
(`fits_savedProp`) and has the rank `Rank.succ r` for rank inference. It can hold a name whose
meaning speaks of the cell that saves it (`exists_savedProp_self`), which is self-reference
with no invariant.

This replaces `Model/Labels/Saved.lean`, where a saved proposition is an invariant name whose
label carries the datum and whose body is `emp`. The signatures `SavedPropU` and `SavedPredU`,
the classes `SavedDec` and `SavedPredDec`, and the signature `SavedU` are deleted with it.

**Invariants** (`Model/Inv/`, `Model/InvTower/`). `Model/Inv/` is unchanged: world
satisfaction, the masked update and the handle are defined over an interface of ghost state,
`Registry`. The instance in the tower is ghost state of a component. `RegF K = Name → Cell K`
is the registry of one rank, and a world has invariants when it has this component over labels:

    class InvIn GF (U : outParam _) extends GhostIn (Over U RegF) GF
    instance instRegistry [InvIn GF U] : Registry (IProp I B GF) (IName I) (Label I B GF U)

The forms a client writes do not change: `invP N P`, `invU N r u`, their allocation, their
accessors, `fits_wsat`, `fits_fupd`, the order on worlds, and the model half of adequacy
(`fupd_soundness`).

**Blocks and signatures** (`Model/Labels/`), **contracts**, **regimes**, **scoped
invariants**: as today. The files of these that mention the world follow its type.

**Tokens** (`Model/Tokens/`). The registry algebra is a component of the base (§4). The family
of invariants indexed by tokens (`InvFam.lean`) is the library that uses both halves: a token of
the base and an invariant of the ghost state.

## 6. Decisions

### 6.1 Taken by the owner

The names of the theory: `GF`, `ownBase`, `ownAt`, `ownGhost`, `ownIn`, `ownGhostIn`, `own`,
`GhostIn`, `GProd`, `GNamed`, `Over`, `UpdV`, `Storable`, `saved`, `savedProp`, `InvIn`, `RegF`.

The base has the structure of the ghost state (§4).

### 6.2 Taken while planning

Each of these was needed to write the plan. Each compiles. The owner may change any of them,
and §9 lists the ones that are a matter of taste.

1. **The instance of invariants is in `Model/InvTower/`.** The theory first proposed
   `Model/Inv/Tower/`. The layer check reads a directory from the first two components of a
   path, so a subdirectory of `Model/Inv/` would count as `Model/Inv/`, and the table could not
   say that the judgment does not know the tower.

2. **`LabelGS I B GF U` replaces `InvGS I B U`**, and it is in `Model/Ghost/Labels.lean`. The
   class fixes the interpretation of the names of a development and says it is stratified. It
   needs no invariant: saved propositions read the same interpretation. `U` is an
   out-parameter, so `dec LabelGS.interp` is found from the type of propositions.

3. **A library whose interface has out-parameters declares its component by a class of its
   own**, which extends the general one:

       class InvIn   GF (U : outParam _)           extends GhostIn (Over U RegF) GF
       class HeapIn  (Loc Val : outParam _) B      extends BaseIn (HeapCam Loc Val) B
       class TokenIn (H : outParam _) B            extends BaseIn (RegCam H) B

   Lean requires it. `HeapG PROP Loc Val` reads `Loc` and `Val` off the type of propositions,
   and an instance for `IProp I B GF` under `BaseIn (HeapCam Loc Val) B` has no
   synthesization order, since `B` does not determine `Loc` and `Val`. Each class has the three
   instances of the general one (itself, the left and the right of a product). `RegCamIn` was
   already such a class, for one shape of the base.

4. **The cell algebra moves to `Model/InvTower/Cell.lean`**, and `Model/Algebra/` disappears.

5. **Saved propositions are ghost state of their own** (§5). A saved proposition is named by a
   rank and a ghost name, `savedProp D r γ P`, where today it is named by an invariant name,
   `savedProp k P`.

6. **An example is as general as it was.** Where a file has a variable signature `U`, it gets
   a variable `GF` with `[InvIn GF U]`: its theorems hold in every world that has invariants.
   Where a file has a concrete signature `X`, it gets the world of invariants over `X`,
   `Over X RegF`. A closed development chooses its world where it applies adequacy. The
   examples that other examples use as libraries fix their base today (`QBase`). After the port
   they ask for their components of the base as well (`[HeapIn Loc (Option Val) B]`,
   `[TokenIn Val B]`), so that both halves of their world are hypotheses (the plan, §6.4).

7. **Rule R5 is restated.** A core directory of the model imports only core directories of the
   model. A core directory of the program logic imports core directories and the two
   directories of invariants. The table of §2 replaces the present one.

8. **Initial resources stay at a product.** The initial base of a run is stated for a base
   `HeapCam Loc Val × G` (`heapInit`, `ownBase_heapInit`), as today. The laws of a component do
   not say that two components of a base are independent, and adequacy is where a development
   has a concrete world, so nothing more general is needed.

9. **The finite-map lemmas that both kinds of names use are in one file**,
   `Model/Ghost/Names.lean`.

## 7. What a statement looks like

A library of the program logic, before and after:

    variable {I : Type u} [Rank I] {B : Type v} [UCMRA B]
      {U : Type (max u v) → Type (max u v)} [InvGS I B U]

    theorem invP_alloc_level [HasRank P r] (h : r < b) (hN : NSet.Infinite N) :
        P ⊢ fupd (cut b) (dec InvGS.interp) E E (invP N P)

    variable {I : Type u} [Rank I] {B : Type v} [UCMRA B]
      {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)]
      {U : Type (max u v) → Type (max u v)} [InvIn GF U] [LabelGS I B GF U]

    theorem invP_alloc_level [HasRank P r] (h : r < b) (hN : NSet.Infinite N) :
        P ⊢ fupd (cut b) (dec LabelGS.interp) E E (invP N P)

The heap:

    instance instHeapG : HeapG (IProp I (HeapCam Loc Val × G) U) Loc Val
    instance instHeapG [HeapIn Loc Val B] : HeapG (IProp I B GF) Loc Val

A saved proposition:

    theorem savedProp_alloc [SavedDec D] [HasRank P r] (hN : NSet.Infinite N)
        (hS : NSet.Subset (nspace r N) S) :
        ⊢ fupd S (dec D) E E iprop(∃ k, ⌜nspace r N k⌝ ∗ savedProp k P)

    theorem savedProp_alloc (h : Storable D r P) : ⊢ |==> ∃ γ, savedProp D r γ P

An example with the abbreviation of its propositions:

    abbrev QProp (I : Type) [Rank I] (U : Type → Type) : Type := IProp I QBase U
    variable {U : Type → Type} [InvGS I QBase U]

    abbrev QProp (I : Type) [Rank I] (GF : Type → Type) [∀ X, UCMRA (GF X)] : Type :=
      IProp I QBase GF
    variable {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]
      [LabelGS I QBase GF U]

A world with two components:

    abbrev MyGF : Type → Type := GProd (Over U RegF) (GNamed (Over U SavedF))
    example : InvIn MyGF U := inferInstance
    example : GhostIn (GNamed (Over U SavedF)) MyGF := inferInstance

## 8. What was checked

The design was compiled as an overlay over a copy of the package at `374ca94`: the new files,
and the present files ported. The overlay and the way to run it are in
`docs/ghost-state-check/`.

| Part | Files | Result |
|---|---|---|
| `Model/Tower/` (ported) | 7 | compile |
| `Model/Ghost/` (new) | 6 | compile |
| `Model/Knowledge/Tower`, `Model/Labels/Block`, `Signature` (ported) | 3 | compile |
| `Model/Saved/Saved` (new) | 1 | compiles |
| `Model/InvTower/` (ported: `Registry`, `Cut`, `Invariants`, `WorldOrder`) | 4 | compile |
| `Model/Heap/HeapTower`, `Model/Tokens/TokensTower` (rewritten on components of the base) | 2 | compile |
| `Model/InvTower/Test` (new): a world with two components | 1 | compiles |
| The other library files that mention the world, ported by a script | 11 | compile |
| `HeapLang/Adequacy`, `TokensAdequacy` (script, then edits by hand) | 2 | compile |
| The files outside the examples that do not mention the world | 59 | compile unchanged |
| The examples that do not mention the world | 15 | compile unchanged |
| The examples that mention the world, ported by a script | 59 | 38 compile, 6 do not, 15 wait for those |

The package has 170 modules after the redesign, and 149 of them compile in the check: every
module outside the examples (96), and 53 of the 74 examples. The script that ports a file
applies a fixed list of replacements (the plan, §5.1). Eleven library files and 38 examples
need nothing more, which shows that the change downstream is a change of statements and not of
proofs.

The six examples that do not compile after the script are of four kinds.

| Example | Why |
|---|---|
| `Examples/Model/Labels/Saved`, `Examples/ProgramLogic/Tokens/ClosuresSpec` | they use the present library of saved propositions, which is replaced (§5) |
| `Examples/Model/Labels/Lookup`, `Examples/ProgramLogic/Basics/Nested` | they use a cell of the registry directly (`World.cell`) |
| `Examples/Model/Knowledge/MeasuredUpdate` | a proof step names the present shape of the base |
| `Examples/ProgramLogic/Contracts/ContinuationInvariant` | a closed theorem must name its world where it applies adequacy |

Fifteen examples import one of these and were not compiled. Nine are the examples of tokens
behind `ClosuresSpec`, and six are behind `Lookup`.

No ported or new file has a `sorry` or declares an axiom. Twenty of the main theorems of the new
and ported files were asked for their axioms, the adequacy theorems of HeapLang included: they
depend on `propext`, `Classical.choice` and `Quot.sound` only.

What was not checked: the gate of the package (`scripts/check-all.sh`) on the result, since the
overlay is compiled file by file and not by `lake`; the linters; the examples that the script
does not finish; the comments of the ported files, which still describe the present design in
places; the documents of the package.

## 9. For the owner

The names below are new in this document. They follow the accepted ones, and each can be
changed by a renaming.

| Name | What it is | Why this name |
|---|---|---|
| `BaseIn A B` | a component of the base | after `GhostIn` |
| `ownBaseIn a` | ownership in a component of the base | after `ownIn`, `ownBase` |
| `BNamed A`, `ownBaseNamed γ a` | named first-order ghost state | after `GNamed`; `own` is taken by the higher-order one |
| `HeapIn Loc Val B`, `TokenIn H B` | the heap and the tokens are components of the base | after `InvIn` |
| `LabelGS I B GF U` | the interpretation of the names of a development | after `InvGS`; it is not about invariants |
| `savedPred`, `SavedPredF`, `savedFam` | saved predicates | after `savedProp`, `SavedF`, `saved` |
| `World.tagPoint r i c` | the point world of the tag of a name | replaces `World.cell r i (Cell.tag c)` |
| `Model/InvTower/` | the instance of invariants in the tower | §6.2, point 1 |

One step of the plan was not checked in Lean: making the base a variable in the examples that
are libraries (§6.2, point 6). The plan does it after the package builds again, so that a
difficulty there costs nothing else.

# Higher-order ghost state in the stratified model

This is the general theory that the prototype of the logic without step-indexing is to be
redesigned on. In Iris an invariant is a library built from higher-order ghost state. The
owner decided on 2026-12-12 that the prototype is structured in the same way: the theory
presents general results about higher-order ghost state, and invariants, saved propositions
and the other techniques are applications of it. A general and clean theory comes first, and
its cost is not a constraint. This document states that theory before the redesign starts.

**Status.** A design, checked in Lean as far as §13 says. It is written against the package
`no-step-index/` of the branch `agent/no-step-index-theory` at commit `a847521`. That branch
belongs to another lane and nothing on it was changed. Paths are relative to
`no-step-index/NoStepIndex/`, and a path that does not exist there is a proposed one. The Lean
files of the check are in `docs/ghost-state-check/`. This document replaces §12 of
`docs/prototype-redesign-model-and-program-logic.md`.

The owner answered the open points of §14 on 2026-12-12. The redesign of the package on this
theory is proposed in `docs/ghost-state-redesign-proposal.md` and planned in
`docs/ghost-state-redesign-plan.md`. The check was extended for the plan: §13 says what it was
when this document was written and what it is now.

## 1. The observation

In Iris the propositions are predicates on ghost state, and ghost state holds propositions:

    iProp ≅ UPred (∀ i, gname → Σ i (▶ iProp))

Iris solves this equation with step-indexing. The constructor `Σ` must be a locally
contractive functor, and what is read back from the state is under a later.

The prototype has no step-index. It cuts the circle by a rank:

    Hlt r     = B × ((s : {s // s < r}) → GF (Carrier s))     the world below r
    Carrier r = Hlt r → Prop                                   the predicates on it
    World     = B × ((r : I) → GF (Carrier r))
    IProp     = Pred World

`I` is a type of ranks: a well-founded linear order with a least element and a successor
(`Rank`). `B` is a unital resource algebra, the base, for first-order state such as the heap.
`GF` gives a unital resource algebra `GF X` for every type `X`. At each rank the world holds
the ghost state `GF` at the propositions of lower rank.

`GF` needs no law. No equation is solved: the recursion is on the rank, and `GF` is only
applied. The projection of a world below a rank forgets components, and never transports a
carrier, so a functor is not needed either.

The package today is the case of one constructor, the registry of invariants:

    GF X = Name → Cell (X ⊕ U X)

So what it proves about cells, tags and the rank of a handle is proved for one constructor,
and it holds for all. The redesign states it for all, and the registry becomes an application.

Where Iris pays a later for higher-order ghost state, this theory pays a rank or a name (§6).

## 2. The layers

| | Layer | What it gives | Where |
|---|---|---|---|
| 1 | Base | orders and fixed points; the logic `Pred M` of a resource algebra `M` | `Model/Order/`, `Model/Logic/` |
| 2 | The tower | the world, the carriers, the projection below a rank (§3) | `Model/Tower/` |
| 3 | Ranks | what a proposition observes; a proposition that fits at a rank is an element of the carrier, exactly (§4) | `Model/Tower/` |
| 4 | Ghost state | ownership at a rank, its rules, its rank; components of a world; names with allocation (§5) | `Model/Ghost/` |
| 5 | Labels | names for propositions of the same rank, and decoders (§6) | `Model/Ghost/Labels.lean` |
| 6 | Knowledge | knowledge at a cut, the one theory of self-reference; it gives names their meaning (§7) | `Model/Knowledge/` |
| 7 | Libraries | saved propositions, invariants, blocks of labels, tokens, the heap, contracts (§8) | one directory each |
| 8 | Program logic | unchanged; it is built on the library of invariants (§9) | `ProgramLogic/` |

Layers 1 to 6 are the core of the model. None of their files imports the library of
invariants.

## 3. The tower

`proj r : World → Hlt r` forgets the ghost state of rank not below `r`. `sect r : Hlt r → World`
puts units there. The world is a unital resource algebra by instance search, componentwise,
and a discrete one when `B` and `GF` are. All of this is `Model/Tower/World.lean`, stated
today for the registry.

## 4. Ranks, and exact reflection

A proposition *fits* at `r` when it does not observe the ghost state of rank `r` or more:

    Fits r P  :=  ∀ w w', ✓ w → ✓ w' → proj r w = proj r w' → P.holds w → P.holds w'

Every element of the carrier is a proposition (`lift`), and every proposition has a
representative in the carrier (`repr`). The two are inverse on what fits:

    Fits r P ↔ ∃ p : Carrier r, P = lift r p               Fits.iff_exists_lift
    Fits r P → lift r (repr r P) = P                       lift_repr
    Fits r P → Fits r Q → repr r P = repr r Q → P = Q      repr_inj

So the carrier of rank `r` is the set of the propositions that fit at `r`, and the
correspondence is an equality, with no later. This is the first of the two ways to hold a
proposition in ghost state: by value.

The test is closed under the connectives of the logic, the basic update and fixed points
(`Fits.sep`, `Fits.wand`, `Fits.forall`, `Fits.exists`, `Fits.bupd`, `fits_lattice_lfp`,
`fits_lattice_gfp`), and it is monotone in the rank (`Fits.mono`). `floor r P` is the greatest
proposition below `P` that fits at `r`. `HasRank P r` finds a rank for a proposition by
instance search.

None of this depends on the constructor. The seven files compile for any `GF` (§13).

## 5. Ghost state

### 5.1 Ownership

Three forms, all `Pred.ownM` of an element of the world.

    ownBase b       the base b
    ownAt r a       the element a : GF (Carrier r) of the ghost state of rank r
    ownGhost f      a family f of ghost state, at all ranks at once

The third is needed for resources that are spread over all ranks, as a mask of invariant
names is. The rules are those of ghost state:

    ownAt r (a • a') ⊣⊢ ownAt r a ∗ ownAt r a'                    ownAt_op
    ownAt r a ⊢ ⌜✓ a⌝                                            ownAt_valid
    UpdV a P → ownAt r a ⊢ |==> ∃ a', ⌜P a'⌝ ∧ ownAt r a'        ownAt_updV
    ⊢ ownAt r unit                                               ownAt_unit
    CoreId a → Persistent (ownAt r a)                            ownAt_persistent

The update is stated for the validity without an index:

    UpdV x P  :=  ∀ z, ✓ (x • z) → ∃ y, P y ∧ ✓ (y • z)

The model has no step-index, and the basic update of `Pred M` is defined with `✓`. So this is
the update of the logic, and it asks nothing of the algebra. A frame-preserving update of
Iris-Lean is one (`UpdV.of_update`).

### 5.2 The rank of ownership

    Fits r (ownBase b)                                           fits_ownBase
    s < r → Fits r (ownAt s a)                                   fits_ownAt
    ✓ a → ¬ a ≼ₒ unit → ¬ Fits r (ownAt r a)                     not_fits_ownAt
    HasRank (ownAt s a) (Rank.succ s)                            HasRank.ownAt

Ghost state of rank `r` holds propositions of rank below `r`, and owning it is a proposition
of rank `Rank.succ r`. It is not one of rank `r`, unless it owns nothing. Higher-order ghost
state is predicative. The base is different: it fits at every rank, the least included, and
this is why it is kept apart from `GF` (§11, D2).

### 5.3 Components

A library does not choose the ghost state of the world. It asks that its constructor `F` be a
component of `GF`:

    class GhostIn F GF       inj : F X → GF X, for every X

The injection preserves composition, the unit and updates, preserves and reflects validity,
reflects the order, and preserves the elements that are their own core. A constructor is a
component of itself and of a product that has it on either side (`GhostIn.refl`,
`GhostIn.left`, `GhostIn.right`), so the world of a development is the product of the
constructors of its libraries (`GProd`), and instance search finds each of them.

`ownIn r a` owns an element of a component at rank `r`, and `ownGhostIn f` a family. They have
the rules of §5.1 and §5.2 (`ownIn_op`, `ownIn_valid`, `ownIn_updV`, `fits_ownIn`,
`not_fits_ownIn`). One rank splits off a family (`ownGhostIn_split`).

### 5.4 Names

`GNamed F X` is the finite maps from ghost names to `F X` (Iris-Lean's `GenMap`), and
`own r γ a` owns `a` under the name `γ` at rank `r`.

    own r γ (a • a') ⊣⊢ own r γ a ∗ own r γ a'                   own_op
    own r γ a ⊢ ⌜✓ a⌝                                            own_valid
    ✓ a → ⊢ |==> ∃ γ, own r γ a                                  own_alloc
    a ~~> a' → own r γ a ⊢ |==> own r γ a'                       own_update
    s < r → Fits r (own s γ a)                                   fits_own
    ✓ a → ¬ Fits r (own r γ a)                                   not_fits_own

These are the rules of `own` in Iris, with a rank. Allocation is a theorem: a frame is a
finite map, so it leaves a name free. A library needs no authority of its own over the free
names.

## 6. Labels and decoders

### 6.1 The technique

Ghost state of rank `r` is built over the carrier of rank `r`, the propositions that fit at
`r`. Owning ghost state of rank `r` does not fit at `r` (§5.2). So ghost state cannot hold, by
value, a proposition about ghost state of its own rank: an invariant whose body opens an
invariant of the same rank, a saved proposition about the cell that saves it, anything
recursive. This is what keeps the model well founded.

The second way to hold a proposition is by name. The state holds a *name*, and the meaning of
the name is given after the world is built.

- A *signature* `U` is a type constructor. A name of rank `r` is an element of
  `U (Carrier r)`: it may carry propositions of lower rank as parameters.
- An *interpretation* gives every name a proposition:

      D : (r : I) → U (Carrier r) → IProp

  The world was built without it. So `D r u` may be any proposition that fits at
  `Rank.succ r` (`Stratified D`): it may speak of the ghost state of rank `r`, the cell that
  holds `u` included.
- A *label* of rank `r` is a proposition of lower rank or a name, and the *decoder* reads
  both:

      LabelAt r = Carrier r ⊕ U (Carrier r)
      dec D ⟨r, inl p⟩ = lift r p
      dec D ⟨r, inr u⟩ = D r u

| | Native label | Name |
|---|---|---|
| What the state holds | the proposition, as an element of the carrier | a name |
| What it can mean | a proposition that fits at `r` | a proposition that fits at `Rank.succ r` |
| Who gives the meaning | the tower, by `lift` | the interpretation `D`, afterwards |
| What it needs | nothing | an equation for `D`, when the meaning is recursive (§7) |
| Exactness | `dec D ⟨r, inl (repr r P)⟩ = P` for every `D` (`dec_native`) | `dec D ⟨r, inr u⟩ = D r u`, and `D` unfolds exactly |

For a stratified interpretation every decoded label fits at the successor of its rank
(`fits_dec`). What ghost state of rank `r` can hold is then one notion, for every library:

    Storable D r P  :=  ∃ c : LabelAt r, dec D ⟨r, c⟩ = P

A proposition that fits at `r` can be stored, whatever the decoder (`storable_of_fits`). The
meaning of a name can be stored (`storable_name`). Nothing else can: what a rank stores is
exactly what fits at it and the meanings of its names (`storable_iff`), and with no names it is
exactly what fits at it (`native_exact`). What can be stored fits at `Rank.succ r`
(`Storable.fits`).

Labels are codes and the decoder is their interpretation, a universe in the style of Tarski.
Higher-order ghost state in this model is ghost state over labels, with a decoder. This is
the sense of "pays a rank or a name": a native label costs a rank, since the proposition must
be of lower rank, and a name costs a name in the signature and an equation.

A library that holds propositions is written for a type of labels, and it is placed in the
world over labels: `Over U F X = F (X ⊕ U X)`, with the hypothesis `GhostIn (Over U F) GF`.

### 6.2 Labels and decoders are not specific to invariants

The proposal asked "whether labels and decoders are a library of their own or part of the
library of invariants" (its §12.5). The owner's understanding is the right one: labels and
decoders are the general technique by which the stratified model has higher-order ghost
state. The question should not have been put as open.

*What the sentence meant.* It was about where files go. Today the type of labels is defined
inside the type of the world, as the content of an invariant cell. `dec` and `Stratified` are
in `Model/Tower/Decoder.lean`, which imports the registry of invariants. The only reader of
the decoder is world satisfaction. Saved propositions use the decoder only at a body `emp`
(`SavedDec`). So in the package labels and decoders appear as parts of the invariant
machinery, and the proposal listed `Decoder.lean` among "the files of `Model/Tower/` that are
about the registry". That was a mistake about one file. It imports the registry and uses
nothing of it.

*What each choice would imply.* If labels and decoders were part of the library of invariants,
any other ghost state could hold propositions by value only. A saved proposition could not
speak of its own rank, and self-reference would be a feature of invariants. If they are a
layer of the core, every library of ghost state holds labels, all of them are read by one
decoder, and what knowledge at a cut gives (§7) is given to all of them.

*What was checked.* The second choice is the true one. `Model/Ghost/Labels.lean` (labels,
`dec`, `Stratified`, `Storable`) compiles over the tower with no import of `Model/Inv/`. So do
the files that give names their meaning (§7). Saved propositions hold labels with no
invariant (§8.1), and one of them holds a proposition about its own cell.

## 7. The meaning of names: knowledge at a cut

The meaning of a name is usually recursive: `D r u` speaks of ghost state of rank `r`, which
holds names of rank `r`. So `D` is given by an equation, at each rank, for an operator on the
candidate interpretations:

    F r : (U (Carrier r) → IProp) → (U (Carrier r) → IProp)

A *block* is such an operator that is monotone and preserves fitting at `Rank.succ r`
(`SubBlock`). Its interpretation at a closed cut `c` is what is known for the operator in the
world closed at the cut (`blockAt`, from `knownAt`). It is stratified, by storage of what is
known (`stratified_blockAt`, from `fits_knownAt`). It unfolds exactly, with no later
(`blockAt_unfold`), and it is the greatest solution inside the cut (`blockAt_le`,
`blockAt_coind`). The two extreme cuts give the greatest and the least solution (`blockGfp`,
`blockLfp`). Signatures and blocks combine by sums (`LabelSum`, `LabelIn`, `SubBlock.sum`), so
each library brings its own names.

This is §7 of the proposal, and it is carried out on the theory branch. What changes is where
it stands. `Model/Combined/Support.lean`, `Model/Labels/Block.lean`,
`Model/Combined/Block.lean` and `Model/Labels/Signature.lean` compile over the general tower,
and none of them imports `Model/Inv/`. Knowledge at a cut is the theory of self-reference for
ghost state, and invariants are one of its users.

An interpretation that is not recursive needs no equation (`selfD`, §8.1).

## 8. The libraries

### 8.1 Saved propositions

The ghost state is an agreement on a label, under a ghost name:
`SavedF K = Agree (DiscreteO K)`, placed by `GhostIn (GNamed (Over U SavedF)) GF`.

    saved r γ c        :=  own r γ (toAgree c)
    savedProp D r γ P  :=  ∃ c, ⌜dec D ⟨r, c⟩ = P⌝ ∧ saved r γ c

    savedProp D r γ P ∗ savedProp D r γ Q ⊢ ⌜P = Q⌝             savedProp_agree
    Storable D r P → ⊢ |==> ∃ γ, savedProp D r γ P               savedProp_alloc
    r < r' → Fits r' (savedProp D r γ P)                         fits_savedProp

Agreement is equality of the propositions. Allocation is a basic update. There is no
invariant, no world satisfaction, no mask, and no hypothesis on the decoder. Today a saved
proposition is a registered invariant name whose body is `emp`, so its allocation is a masked
update over a domain, and the library asks `SavedDec` of the decoder. In Iris agreement is
under a later.

*A saved proposition about its own cell.* Take the ghost names as the names of the signature,
and let the name `γ` mean "the ghost name `γ` holds the name `γ`":

    selfD r γ  :=  saved r γ (inr γ)

`selfD` is stratified, and a cell that holds its own meaning is allocated
(`exists_savedProp_self`). The proposition does not fit at `r` (`not_fits_selfD`), so no cell
of rank `r` holds it by value. No invariant is involved.

### 8.2 Invariants

`Model/Inv/` does not change. World satisfaction, the masked update and the handle of an
invariant are defined in the logic over an interface of ghost state, `Registry`, and the
interface keeps its two instances, the tower and `Model/Scoped/`.

The instance in the tower is ghost state of a component. `RegF K = Name → Cell K` is the
registry of one rank, for the labels `K`: a cell for every name. A world has invariants when
it has this component over labels (`InvIn GF U`). Then

    tag (r, i) ⟨s, c⟩   =  ⌜s = r⌝ ∧ ownIn r (single i (tag c))
    ownD (r, i)         =  ownIn r (single i dis)
    ownE E              =  ownGhostIn (the enabled tokens of the names in E)
    pend S A            =  ownGhostIn (the unregistered cells of the names of S outside A)

and the eleven laws of the interface hold, with no condition on the rest of the world
(`instRegistry`). The model half of adequacy holds in the same generality (`initW_valid`,
`fupd_soundness`). Only one component of a cell is higher-order, the label. The two tokens
are first-order.

What fits at a cut holds as today: world satisfaction over the cut at `b`, at the decoder of a
stratified interpretation, fits at `b` (`fits_wsat`), and so does a masked update over that
cut with masks below `b` (`fits_fupd`). So a masked update is a proposition that can be
stored, and with §6.1 any library of ghost state can store it, not only an invariant.

The forms that a client writes (`invP`, `invU`, their allocation and their accessors) and the
order on worlds are in `Model/Tower/Invariants.lean` and `Model/Tower/WorldOrder.lean`. They
were not ported (§13).

### 8.3 The other libraries

Not checked. What is expected:

- **Blocks of labels**, `Model/Labels/`: §7. They are a library derived from knowledge at a
  cut, as in the proposal. The labels and the decoder they define leave for the core.
- **The heap**, `Model/Heap/`, and **tokens**, `Model/Tokens/`, are first-order, and they
  stay in the base: a points-to and a token are held by code of every rank (§5.2).
  `RegCamIn` is today's class of components of the base, for one algebra. It has the shape
  of `GhostIn` (§14, item 2).
- **Contracts**, `Model/Contracts/`, and **`Model/Scoped/`**: no change of content.

## 9. The program logic

It does not change. The weakest precondition is defined with the masked update, so
`ProgramLogic/Judgment/` imports `Model/Inv/`, and a judgment keeps its parameter, a world
`(S, d)`. Iris is the same: its program logic is built on its library of invariants.
`Model/Inv/` is then a library of the model and the one library that the core of the program
logic is built on. Rule R5 of the proposal gets this exception. The judgment still does not
know the tower.

## 10. Today's constructs as instances

| Today | In the general theory |
|---|---|
| `World I B U`, `Carrier B U r`, `IProp I B U` | `World I B GF`, `Carrier B GF r`, `IProp I B GF` at `GF = Over U RegF`; the world has the present shape by `rfl` |
| `World.cell r i x`, `World.ofRegs f` | `World.point r (RegF.single i x)`, `World.ghost f` |
| `tagAt`, `ownD` | `ownIn` of a cell |
| `ownE`, `pend` | `ownGhostIn` of a family |
| `cell_update` | `point_updV`, `ownIn_updV` |
| `livesBelow_cell`, `enW_livesBelow`, `pendW_livesBelow` | `fits_ownIn`, `fits_ownGhostIn` |
| `not_fits_ownM_cell`, `not_fits_invP`, `floor_invP` | `not_fits_ownIn` |
| `Label`, `LabelAt`, `dec`, `Stratified` in `Model/Tower/`, with `U` a parameter of the world | the same in `Model/Ghost/Labels.lean`; `U` is a parameter of the components |
| saved propositions built from invariants, `SavedDec` | `savedProp`, built on `own` |
| components of the base, `RegCamIn H G`, for one algebra | the same for constructors, `GhostIn F GF` |
| `pend`: an authority over the free names | `own_alloc` for named ghost state; `pend` stays inside the registry |

## 11. Design decisions

**D1. One constructor, with no law.** `GF` does not depend on the rank. A library that wants
ghost state at some ranks only owns the unit elsewhere.

**D2. The base stays apart.** Ghost state of rank `r` fits above `r` only (§5.2). First-order
state such as the heap must be usable in a proposition of every rank, the least included. A
constant constructor inside `GF` would not give that, so `B` is a component of the world on
its own, below all ranks.

**D3. The tower does not know labels.** `U` is no longer a parameter of the world or of
`IProp`. It enters with the components that hold labels, `Over U F`.

**D4. One signature per development.** All the components of a development are taken over the
same `U`. Then all libraries have the same labels and are read by one decoder, and what one
holds another can hold. A library stays parametric in the ambient signature by `LabelIn`, as
today.

**D5. Native labels are built in.** A native label can be seen as a name whose meaning the
tower fixes: one more signature, `X ↦ X`, interpreted by `lift`. Then there would be names
only, and `dec` would be `D`. This is not taken. `dec_native` holds today for every
interpretation with no hypothesis, and this is what makes storage by value independent of the
decoder (`decAgree_dec`). With the alternative every statement about a stored proposition
would carry a hypothesis on `D`. The view is kept as the explanation of §6.1.

**D6. Ownership at one rank and across ranks.** Both are `Pred.ownM`. The second is needed by
masks, and `ownGhostIn_split` relates the two.

**D7. Updates for the validity without an index** (`UpdV`, §5.1). Iris-Lean's `GenMap` has no
instance of discreteness, and with `UpdV` none is needed.

**D8. Components by a class, worlds by products.** The model is `RegCamIn`, generalized from
the base to constructors. The class asks that the injection reflect the order, which
predicativity in a component needs (`not_fits_ownIn`).

**D9. Names from finite maps.** Allocation is then a theorem of the core (§5.4). The registry
of invariants keeps `pend`: it is part of the interface `Registry`, which does not change.

**D10. A world declares its invariant names.** `InvIn GF U` determines `U` from `GF`. Lean
asks for this: the interface `Registry` determines the type of labels from the type of
propositions, and `IProp I B GF` does not mention `U`. A world has one registry of invariants,
as it has one world satisfaction. Iris has the same class, `invGS`. The class that fixes the
decoder of a development today, `InvGS`, can be merged with it.

**D11. The constructor is called `GF`**, as in Iris-Lean. `G` is used in the package for good
indices (`Model/Tower/FitsFix.lean`) and for global knowledges.

**D12. `Model/Inv/` is not touched.** The interface keeps its two instances.

## 12. The package after the redesign

| Directory | Tier | Content |
|---|---|---|
| `Model/Order/`, `Model/Logic/` | core | unchanged |
| `Model/Tower/` | core | `Rank`, `World`, `IProp`, `Fits`, `FitsFix`, `Floor`, `HasRank`, `RankLe`: the world for any `GF`, and the discipline of ranks |
| `Model/Ghost/` | core | `Own` (§5.1, §5.2), `In` (§5.3), `Named` (§5.4), `Labels` (§6) |
| `Model/Knowledge/` | core | unchanged; storage at a rank, `Model/Combined/Support.lean`, does not reach `Model/Inv/` |
| `Model/Regimes/` | library | unchanged |
| `Model/Labels/` | library | `Block`, `Signature`: blocks (§7), whose interpretations are in `Model/Combined/Block.lean` |
| `Model/Saved/` | library | `Saved` (§8.1); it replaces `Model/Labels/Saved.lean` |
| `Model/Inv/` | library | the seven present files, unchanged |
| `Model/InvTower/` | library | the instance in the tower: `Registry`, `Cut`, `Invariants`, `WorldOrder`, over the cell algebra `Model/Inv/Cell.lean` |
| `Model/Tokens/`, `Model/Heap/`, `Model/Contracts/`, `Model/Scoped/` | library | §8.3 |
| `ProgramLogic/`, `HeapLang/`, `Examples/` | | statements follow the type of propositions; no change of content |

The core of the model imports no library. `Model/Tower/` and `Model/Ghost/` import nothing of
`Model/Inv/`, the cell algebra `Model/Inv/Cell.lean` included. Downstream, `IProp I B U` becomes
`IProp I B GF` with the hypotheses of the components a file uses, `InvIn GF U` for invariants.
This is wide and mechanical.

## 13. What was checked, and what was not

**Checked.** 36 modules compile from scratch against the package at `a847521`, with no error,
no warning and no `sorry`: 18 written or ported, in `docs/ghost-state-check/`, and the 18
unchanged files that they import. They compile in the same way against the tip of that branch
on 2026-12-12, `374ca94`. Twelve of the theorems named in this document were asked for their
axioms, and they depend on `propext`, `Classical.choice` and `Quot.sound` only.
`docs/ghost-state-check/check.sh` repeats the check.

| Files | How | What it shows |
|---|---|---|
| `Model/Tower/` `World`, `IProp`, `Fits`, `FitsFix`, `Floor`, `HasRank`, `RankLe` | ported; the point elements of `World` and the lemmas about a cell rewritten for an element of `GF` | §3, §4, and `fits_ownM`, `not_fits_ownM_point`, for any `GF` |
| `Model/Ghost/` `Own`, `In`, `Named`, `Labels` | new | §5, §6 |
| `Model/Knowledge/Tower`, `Model/Labels/Block`, `Model/Labels/Signature` | ported by renaming only | §7 does not stand on invariants |
| `Model/Saved/Saved` | new | §8.1 |
| `Model/InvTower/Registry` | rewritten from `Model/Tower/Registry.lean` | the instance, its eleven laws, adequacy (§8.2) |
| `Model/InvTower/Cut` | ported | `fits_wsat`, `fits_fupd`, the floor of a tag, the rank of a masked update |
| `Model/InvTower/Test` | new | a world with invariants and saved propositions at ranks `Nat`: both components are found by instance search; an invariant is allocated, opened and closed through adequacy; a saved proposition of rank `1` holds one of rank `0` |

The world at `GF = Over U RegF` has the shape of the present world, by `rfl` (in `Test`). An
earlier check, against the package itself, showed that the present carriers, worlds below a
rank and worlds are that case by `rfl`.

**Not checked.**

- `Model/Tower/Invariants.lean` and `Model/Tower/WorldOrder.lean`. They read a cell back
  through the injection of the component (`tagAt_holds_cell`, `eq_of_tagAt_holds_cell`). The
  class has the field for it. `Cut` did the same for the floor of a tag.
- The sections of tests of `HasRank`, `RankLe` and `Floor`, which use a cell. They were cut.
- `Model/Tokens/`, `Model/Heap/`, `Model/Contracts/`, `Model/Scoped/`, the program logic,
  HeapLang and the examples. None was compiled against the general tower.
- The comments of the ported files. They still speak of the registry in places.
- A world with more than two components, and a component that occurs twice in a product.

**Since then.** The check was extended while the redesign was planned (2026-12-12), against
`374ca94`. The instance of invariants is in a directory of its own, `Model/InvTower/`, since
the layer check of the package reads a directory from the first two components of a path.
`Invariants` and `WorldOrder` are ported there. The base has components and names
(`Model/Ghost/Base.lean`), and the heap and the tokens are rewritten on them
(`Model/Heap/HeapTower.lean`, `Model/Tokens/TokensTower.lean`). The class of the decoder of a
development is `LabelGS`, in `Model/Ghost/Labels.lean`. Saved predicates are added. Every file
of the package outside the examples compiles on the general tower, and so do 38 of the 59
examples that mention the world, after a port by a script. The first three points of the list
above no longer hold as stated: only the test sections, some examples, and the comments
remain. `docs/ghost-state-redesign-proposal.md`, §8, has the numbers.

## 14. Open

The owner answered points 1 and 2 on 2026-12-12: both as proposed.

1. **Names.** `GF`, `ownBase`, `ownAt`, `ownGhost`, `ownIn`, `ownGhostIn`, `own`, `GhostIn`,
   `GProd`, `GNamed`, `Over`, `UpdV`, `Storable`, `saved`, `savedProp`, `InvIn`, `RegF` were
   proposals. They are accepted.
2. **First-order ghost state.** The base has components today by a class for one algebra
   (`RegCamIn`), and a library of the base has its own authority over free names (`tokFree`).
   A class of components of the base, and named ghost state in the base, of the shape of §5.3
   and §5.4, make the two halves of the world read alike. Accepted, and since designed and
   checked: `BaseIn`, `ownBaseIn`, `BNamed`, `ownBaseNamed`
   (`docs/ghost-state-redesign-proposal.md`, §4).
3. **The registry from named ghost state.** The registry could itself be built from finite
   maps with allocation, which would remove `pend` from the interface. Not recommended now:
   it changes `Model/Inv/`, which two instances and the program logic share.

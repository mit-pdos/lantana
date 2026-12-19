# Two foundations, and how they combine

*What the package `no-step-index/` is built on, where the two ideas meet, and what to expect
from the package.*

The package is a higher-order concurrent separation logic with invariants, higher-order ghost
state and a program logic, built with no step index and no later modality: the later that
the `BI` interface asks for is `True` (§6). It rests on two ideas. In the model each is a theory
of its own, and neither depends on the other, which the layer check of the package verifies by
imports (§6); the program logic uses both.

| | The question it answers | The idea | Where |
|---|---|---|---|
| **Stratification** | *Where* does a stored proposition live? | Ghost state of rank `r` holds propositions about the world below `r`. | `Model/Tower/`, `Model/Ghost/`, `Model/Inv/` |
| **Consistent knowledge** | *What* does a proposition mean that refers to itself? | Do not solve the equation. Keep what is justified at every knowledge that the equation can produce. | `Model/Knowledge/` |

They meet in one short theorem (§4). Sections 2 to 4 explain the two ideas and their
combination. Section 5 is one layer above the combination: an open formula language for the
contracts of a rank, which libraries verified apart share and extend with operations and with
kinds of claims of their own; the interface at which a user writes programs and proofs
(`HeapLang/Sig/`) is built on it, and `docs/no-step-index-usage.md` says how to use it. Section 6
says what to expect from the package and which files matter, and §7 is a glossary.

This document gives the intuitions, the main definitions and the statements. The proofs about
knowledge are in `docs/consistent-knowledge.md`, and every file is listed in
`docs/no-step-index-review-guide.md`. Paths below are relative to `no-step-index/NoStepIndex/`.

## 1. The problem

In a higher-order separation logic the state of the logic holds propositions of the logic: an
invariant holds a proposition, and so does a saved proposition. This is circular in two
different ways.

**Circular storage.** A proposition is a predicate on the world. If the world stores
propositions, the world is defined from the predicates on itself, and no set satisfies that
equation.

**Circular meaning.** Even when storage is settled, a stored specification may mention itself.
"This cell holds a program that, when run, opens this cell and stores itself there" is an equation
`X = V(X)` on the meaning `X` of what the cell holds. The equation is not monotone: the content
of the cell is *assumed* when the cell is opened and *owed* when it is closed, so `X` occurs on
both sides of an implication. Knaster–Tarski does not apply, and in general there is no
solution: no proposition `P` is equivalent to `□ (P -∗ False)`
(`Limits.Model.NegativeFixpoint.no_negative_fixpoint`).

Step-indexed logics such as Iris treat both with one device, the later modality `▷`: storage is
solved up to a step, and so is every self-reference. The price is paid at every use. What comes
out of an invariant is under a later, and a program step is needed to remove it.

The package separates the two problems and answers each directly.

## 2. The first foundation: stratification

**The idea.** Give every piece of higher-order ghost state a *rank*, and let ghost state of rank
`r` store only propositions about the world *below* `r`. Nothing is circular then: the world is
built by recursion on the rank.

### The main concepts

**The world is a tower** (`Model/Tower/World.lean`).

```lean
abbrev World : Type (max u v) := B × ((r : I) → GF (Carrier B GF r))
```

    rank 2    GF (predicates on: base, rank 0, rank 1)
    rank 1    GF (predicates on: base, rank 0)
    rank 0    GF (predicates on: base)
    base      B

- `I` is the type of ranks (`Rank I`): a linear order with `max`, in the order classes of core
  Lean, that is well-founded and has a successor above every rank and a least rank. The ordinals
  are the instance of the core, at which the program logic is stated, and the tests of the model
  add the naturals (`Tests/Model/Ranks/Naturals.lean`).
- `B` is the *base*: first-order state such as the heap. It contains no proposition.
- `GF` is any constructor of ghost state (invariants, saved propositions, a product of several).
  At each rank `r` it is applied to `Carrier B GF r`, the upward-closed predicates on valid
  resources below `r`. The construction uses the resource algebras of `B` and each `GF X`.
  It needs no functor law for `GF`.

**There is one type of propositions**, `IProp I B GF`: the predicates on the whole world. A
proposition does not carry a rank in its type, so the connectives and the proof mode of
Iris-Lean work as usual. The program logic writes it at the ordinals, `iProp B GF`
(`IProp.lean`), as Iris writes `iProp Σ`.

**Fitting is the test for storage** (`Model/Tower/Fits.lean`).

```lean
def Fits (r : I) (P : IProp I B GF) : Prop :=
  ∀ w w', ✓ w → ✓ w' → proj r w = proj r w' → P.holds w → P.holds w'
```

`P` *fits at* `r` when it cannot tell apart two worlds that agree below `r`. The propositions
that fit at `r` are exactly what ghost state of rank `r` can hold (`fits_iff_exists_lift`,
`lift_repr`). So storage is *exact*: what is read back is the proposition that was stored,
itself, with no later. Fitting is closed under the connectives, the basic update and the big
separating conjunctions (`Fits.sep`, `Fits.wand`, `Fits.forall`, `Fits.bupd`, …), and it is
monotone in the rank (`Fits.mono`).

The carrier of rank `r` is `Pred (WorldBelow B GF r)` (`carrier_eq`), the predicates on the
world below `r`, and it is in bijection with the propositions that fit at `r`. `repr r P` reads
`P` at the worlds below `r`, with units at the ranks above, and `lift r p` holds at a valid world
whose projection below `r` satisfies `p`. `lift_repr` recovers a proposition that fits at `r`, and
`repr_lift` every carrier predicate, so `lift` is injective (`lift_inj`): a binder over the
carrier ranges once over each proposition that fits at `r`. This is a fact about carrier
predicates; two formulas of §5 may read alike and differ
(`Limits.Model.NoRewriteUnderHandle.equal_reading_distinct_tags`).

Two rules of thumb follow.

- First-order assertions (a points-to, a token) fit at every rank.
- Owning ghost state of rank `r` fits above `r` and not at `r` (`fits_ownIn`,
  `not_fits_ownIn`). So "I have stored `P` at rank `r`" is a proposition of rank `succ r`.
  Storage is *predicative*: a proposition is stored one rank above what it speaks of.

**Labels and a decoder give the rest** (`Model/Ghost/Labels.lean`). What ghost state of rank `r`
holds is a *label*: an element of `LabelAt B GF U r`, that is `U (Carrier B GF r)`, for a
*family of labels* `U` that the development chooses. `U` is the whole type of labels of a rank.
An interpretation `D`, supplied after the tower is built, gives every label a meaning, and the
decoder reads labels by it.

```lean
def dec (D : (r : I) → LabelAt B GF U r → IProp I B GF) : Label I B GF U → IProp I B GF
  | ⟨r, x⟩ => D r x
```

`D` is *stratified* (`Stratified D`) when the meaning of every label of rank `r` fits at
`succ r`, a property that no rule of ghost state, of invariants or of adequacy asks of it. The
successor matters: a label of rank `r` may speak of the ghost state of rank `r`
itself, one rank more than what fits at `r`. A rank stores the image of `D` at it:
`Storable D r P` says that `D` reads some label `x` of rank `r` as `P`, `D r x = P`
(`storable_label`), and under a stratified interpretation what is stored at `r` fits at `succ r`
(`fits_of_storable`).

### What it gives alone: ghost state

Ghost state is general: saved propositions and invariants are two libraries of it, and neither
is built into the world. The test to read is `Tests/Model/Foundations/Storage.lean`.

**Ownership** (`Model/Logic/Own.lean`, `Model/Ghost/`). A library does not choose the algebra of the
world. It asks that its own algebra `A` be a *component* of an algebra `B` of the world
(`Component A B`): an injection that preserves composition and the unit, preserves and reflects
validity, reflects the order, and preserves updates and the elements that are their own core. An
algebra is a component of itself and of a product that has it on either side, and a component of a
component is one. `ownOf c a` owns the element `a` of a component `c`, and `ownNamed c γ a` owns `a`
under a ghost name `γ`, in a component of finite maps of names. Their laws are proved once, in the
logic, for every component; they do not use the tower. Updates are stated for the validity of the
model, which has no step index (`UpdateV`); a frame-preserving update of Iris-Lean is one
(`UpdateV.of_update`).

The world of the tower has two components: the base (`Component.base`) and the ghost state of
each rank (`Component.point r`). A library of ghost state asks that its constructor `F` be a
component of `GF` at every carrier (`GhostIn F GF`), and instance search finds it in a product of
the constructors of the libraries (`GProd`). Every ownership of the tower is `ownOf` through
these components: `ownBase b` and `ownBaseIn a` in the base, `ownIn r a` at rank `r`, and, under
a name, `ownBaseNamed γ a` in the base and `own r γ a` at rank `r`. So the laws hold of each case;
what differs is where each fits. Instance search picks a component by its type, so two components
of one type need named projections.

| Rule | Lean |
|---|---|
| `ownOf c (a • a') ⊣⊢ ownOf c a ∗ ownOf c a'`, and `ownOf c a ⊢ ⌜✓ a⌝` | `ownOf_op`, `ownOf_valid` |
| `b ≼ₒ a → ownOf c a ⊢ ownOf c b`, and so under a name | `ownOf_mono`, `ownNamed_mono` |
| `UpdateV a P → ownOf c a ⊢ \|==> ∃ a', ⌜P a'⌝ ∧ ownOf c a'` | `ownOf_updateV` |
| `(∀ γ, ✓ f γ) → ⊢ \|==> ∃ γ, ownNamed c γ (f γ)`: the element may depend on the fresh name | `ownNamed_alloc` |
| ownership in the base fits at every rank | `fits_ownBase`, `fits_ownBaseIn`, `fits_ownBaseNamed` |
| `s < r → Fits r (ownIn s a)`, and `✓ a → ¬ a ≼ₒ unit → ¬ Fits r (ownIn r a)` | `fits_ownIn`, `not_fits_ownIn` |
| `s < r → Fits r (own s γ a)`, and `✓ a → ¬ Fits r (own r γ a)` | `fits_own`, `not_fits_own` |

**What a rank stores.** A library that stores propositions applies its constructor to labels
(`Over U F`), and a rank stores the image of the interpretation at it (`Storable`). Native
storage is a capability of a family. `NativeLabel U` gives a *native label* `native p` for every
carrier predicate `p`, and `ReadsNative D` says that `D` reads it as the lift of `p`. With both,
every proposition that fits at `r` is stored at `r`, by the native label of its representative
(`ReadsNative.read_repr`, `storable_of_fits`). Without them nothing is promised: a family with no
label has a stratified interpretation and stores nothing, not even `True`
(`Tests.Model.Foundations.Storage.not_storable_emptyInterp`). The families of the package:

| Family | Its labels | What a rank stores | Where |
|---|---|---|---|
| `NativeOnly` | a carrier predicate, the native label | exactly what fits at it (`storable_nativeOnlyInterp_iff`) | the worlds whose bodies are native only |
| `WithNative U'` | a native label or a label of `U'`, read by `WithNative.extend D` | what fits at it and the meanings of the labels of `U'` (`WithNative.storable_extend_iff`) | the callback tower (§4), where a body is stored both ways |
| a family of its own, with no native label (`Tests.Model.Foundations.Storage.SelfU`, `Tests.Model.Foundations.StoredUpdate.CellU`, `Tests.ProgramLogic.Knowledge.StoredTask.CellU`) | its own data | the image of its interpretation | the tests of the foundations and of claims at a rank, independent libraries of ghost state |
| the formulas of §5, `Form S A` | the formulas; the native leaf is the native label | the readings of the formulas, every proposition that fits among them | the standard world of contracts |

**Saved propositions** (`Model/Ghost/Saved.lean`). `savedProp D r γ dq P` says that the fraction
`dq` of the ghost name `γ` of rank `r` holds a label `x` that `D` reads as `P`, `D r x = P`, as
Iris-Lean's fractional saved propositions. Agreement is equality, and allocation is a basic
update, with no invariant, no mask and no hypothesis on the interpretation.

| Rule | Lean |
|---|---|
| `savedProp D r γ dq₁ P ∗ savedProp D r γ dq₂ Q ⊢ ⌜P = Q⌝` | `savedProp_agree` |
| `Storable D r P → ✓ dq → ⊢ \|==> ∃ γ, savedProp D r γ dq P`; the same with the rank of `P` found by instance search, for a family with native labels and an interpretation that reads them | `savedProp_alloc`, `savedProp_alloc_native` |
| `r < r' → Fits r' (savedProp D r γ dq P)`, and `Storable D r P → ✓ dq → ¬ Fits r (savedProp D r γ dq P)` | `fits_savedProp`, `not_fits_savedProp` |

**Invariants** (`Model/Inv/`). The library of invariants is built on the tower and its ghost state,
as Iris-Lean's is on `IProp GF`: plain definitions in the logic `IProp I B GF`, and one class,
`InvIn GF U`, that the ghost state of invariants is a component of the world
(`Model/Inv/WSat.lean`). A *name* (`Name`, a natural number) is what masks and namespaces contain: a
*mask* is a set of names, those whose invariants may be opened, and the *full mask* is `⊤`, the set
of all names (`NSet.univ`); a *namespace* is a set of names in which an invariant is allocated at a
name it does not choose. An Iris-Lean namespace `N` is the set `↑N`, and the tactic `solve_ndisj`
closes the side conditions on masks and namespaces (`ProofMode/Namespaces.lean`). A *cell*
(`IName I`, a rank and a name) is where an invariant is registered: the cell `(r, i)` holds a label
of rank `r`, and its name is `i`. The tag of a cell (`tagAt r i x`) and its disabled token (`ownD`)
are kept at the rank of the cell, the unregistered cells (`pend`) at every rank, and the enabled
token of a name (`ownE`) once, at the rank zero, so that the enabled tokens of a mask fit at every
rank above zero (`fits_ownE`). World satisfaction is over a set of cells: every registered cell of
it is closed, with its body and its disabled token, or open, with the enabled token of its name
(`wsat`, `wsatEntry`). One enabled token per name, for its cells at every rank, is sound as Iris's
enabled tokens are: the token is exclusive and world satisfaction keeps the token of the name of
every open cell, so at most one cell of a name is open at a time, and opening a cell whose name is
enabled finds it closed. A mask says nothing of the rank of an invariant, so two invariants open at
once have disjoint namespaces, as in Iris. A label is raw data; the decoder is a parameter of world
satisfaction and not of the ghost state, so a decoder can be defined afterwards, by a fixed point
that mentions the atoms.

A statement is under a *bound* (`Model/Inv/Bound.lean`), a rank or *the top* `⊤`: `below β` is
the set of the cells of rank below the bound, every cell under the top.

```lean
inductive Bound (I : Type u) where
  | rank (b : I)
  | top

def below : Bound I → NSet (IName I)
  | .rank b => fun k => k.1 < b
  | .top => ⊤
```

The masked update `fupd β d E₁ E₂ P` (`Model/Inv/FUpd.lean`) is under the bound `β` at the decoder
`d`, from the mask `E₁` to the mask `E₂`, as Iris-Lean's fancy update with no later:

```lean
def fupd (β : Bound I) (d : Label I B GF U → IProp I B GF) (E₁ E₂ : NSet Name)
    (P : IProp I B GF) : IProp I B GF :=
  iprop(wsat (below β) d ∗ ownE E₁ -∗ |==> (wsat (below β) d ∗ ownE E₂ ∗ P))
```

A user writes `fupd ⊤ …` or `fupd (.rank 3) …`, never a set of cells, and the masks do not depend
on the bound. World satisfaction splits along a disjoint union of sets of cells (`wsat_union`):
the cells under a bound are those under a smaller bound and the rest, so a masked update under a
bound is one under every larger bound, with both masks kept (`fupd_mono_bound`).

Two classes, found by instance search, are the side conditions of the rules. `RankIn r β` says
that the bound `β` contains the rank `r`: an invariant of rank `r` is allocated and opened under
it. It holds under the top (`RankIn.top`), and under `.rank b` when `succ r ≤ b`
(`RankIn.rank`). `BoundLe β β'` says that `β'` is at least `β`: what is stated under `β` is used
under `β'`. It holds for equal bounds, under the top, for two ranks in order, and for `.rank b`
under every bound that contains `b` (`BoundLe.of_rankIn`). Under the top every `RankIn` holds, so
a closed proof writes no rank.

An invariant is an invariant at a label (`Model/Inv/Invariants.lean`): `invAt N r x` says that some
cell of rank `r` whose name is in the namespace `N` is registered with the label `x` (`invAt_name`),
and its body is `D r x` for the interpretation `D` of the world satisfaction it is opened against.
Its rules are stated under a bound `β`, with two side conditions: `N ⊆ E` on the mask, and
`RankIn r β`. They hold at every family and every interpretation. Opening it from a mask `E` that
contains `N` gives the body itself, at the mask `E \ N`, and closing takes it (`invAt_acc`).
Allocation registers a fresh cell of rank `r` whose name is in `N`, and may use the handle of the
invariant itself (`invAt_alloc_self`). An invariant may also be allocated open: the handle at once,
at the mask without its namespace, and the body only when it is closed (`invAt_alloc_open`). The
label may also depend on the name of the fresh cell (`invAt_alloc_dep`, `invAt_alloc_open_dep`), so
that the body stores an update at the mask without that name: an object created at run time whose
invariant opens every invariant but its own
(`Tests.ProgramLogic.WeakestPre.HeapLangBasic.stored_update_run`). A family that has native labels
has a second form of it, `invP N P`, the invariant at the native label of a body `P` whose rank
instance search finds. In `WithNative U'` the invariant at a label `x` of `U'` is
`invAt N r (.inr x)`, whose body is its meaning `D' r x` under `WithNative.extend D'`
(`WithNative.extend_inr`). World satisfaction under the bound `.rank b`, over the cells of rank
below `b`, reads the labels of those ranks only, so it asks of its decoder `d` that it *fit below*
`b`: the meaning of every label of a rank below `b` fits at `b` (`DecBelow d b`,
`Model/Ghost/Labels.lean`). A stratified interpretation fits below every rank
(`DecBelow.of_stratified`), and `dec D` fits below `b` when the labels of the ranks below `b` mean
propositions that fit at `b` (`DecBelow.dec_of_fits`; for `WithNative.extend D'`, when the labels of
`U'` do, `DecBelow.extend_of_fits`), as a decoder that reads a knowledge does at a knowledge that
fits at `b`. Opening one invariant and two nested, under a bound and under the top, is shown in
`Tests/Model/Inv/Tower.lean`.

| Rule | Lean |
|---|---|
| `D r x ⊢ fupd β (dec D) E E (invAt N r x)` and `(invAt N r x -∗ D r x) ⊢ fupd β (dec D) E E (invAt N r x)`, for an infinite namespace `N`, under every bound `β` that contains `r`: allocation from the body, and from a body that may use its own handle | `invAt_alloc`, `invAt_alloc_self` |
| `invAt N r x ⊢ fupd β (dec D) E (E \ N) iprop(D r x ∗ (D r x -∗ fupd β (dec D) (E \ N) E emp))` when `N ⊆ E`, under every bound that contains `r`: opening gives the body itself, and closing takes it; at every family and every interpretation `D` | `invAt_acc` |
| `⊢ fupd β (dec D) E (E \ N) iprop(invAt N r x ∗ (D r x -∗ fupd β (dec D) (E \ N) E emp))` for an infinite namespace `N ⊆ E`: the handle at once, the body at the closing | `invAt_alloc_open` |
| `P ⊢ fupd β (dec D) E E (invP N P)`, and opening `invP N P` gives `P`; for a family with native labels (`NativeLabel U`), an interpretation that reads them (`ReadsNative D`) and a bound that contains the rank of `P` | `invP_alloc`, `invP_acc` |
| `Fits b (wsat (below (.rank b)) d)` at a decoder that fits below `b`, and there `Fits m (fupd (.rank b) d E₁ E₂ P)` at every mask when `P` fits at `m`, for `b ≤ m` and `m` above the rank zero, so `Fits b (fupd (.rank b) d E₁ E₂ P)` when `P` fits at `b` | `fits_wsat`, `fits_fupd_of_le`, `fits_fupd` |
| `fupd β d E₁ E₂ P ⊢ fupd β' d E₁ E₂ P` when `BoundLe β β'`, and `imod` takes an update under a smaller bound in a goal under a larger one | `fupd_mono_bound`, `elimModal_fupd_bound` |
| `¬Fits b (fupd ⊤ d E₁ E₂ iprop(⌜False⌝))`: no masked update under the top to `False` fits at a rank | `not_fits_fupd_top` |

So a masked update under `.rank b`, and a weakest precondition built from such updates, can be
stored in an invariant at `b` or above, at every mask, and used under every bound that contains `b`.
Under the top it fits at no rank: a masked update to `False` under a bound that contains a rank `r`
holds vacuously at the point world of an unregistered cell of rank `r`, with which no world
satisfaction holds, and not at the unit world, so it fits at no `b ≤ r`
(`not_fits_fupd_of_rankIn`, `Model/Inv/Limits.lean`). So what is stored is stated under a rank. Pure
propositions under masked updates combine by cases on whether they hold, with no hypothesis on the
model (`fupd_pure_forall`, `fupd_pure_keep`, `Model/Inv/FUpd.lean`).

**The limit.** Higher-order ghost state is predicative. Owning a valid element of the ghost state
of rank `r` that is not below the unit does not fit at `r` (`not_fits_ownIn`), nor does a saved
proposition of rank `r` (`not_fits_savedProp`), nor the handle of an invariant at a label of rank
`r` (`not_fits_invAt`). The argument is the same each time (`not_fits_of_point`): the
proposition holds at a world that has ghost state at rank `r` only, and not at the unit world,
and the two agree below `r`. Ghost state of rank `r` holds a proposition about the ghost state of
rank `r` only by a label that is not native, whose meaning the interpretation defines: a label of
rank `r` saves a proposition about the ghost name that saves it
(`Tests.Model.Foundations.Storage.exists_savedProp_self`), which does not fit at `r`, so no
native label holds it (`Tests.Model.Foundations.Storage.not_fits_selfInterp`).

**The floor.** `floor r P` is the greatest proposition below `P` that fits at `r`
(`Extensions/Model/Tower/Floor.lean`: `fits_floor`, `floor_elim`, `floor_intro`), the identity on
what fits at `r` (`floor_of_fits`, `fits_iff_floor_eq`). It is a notion of the model, not an
operation of proofs: it characterises fitting and states limits sharply
(`Limits.Model.FloorHandle.floor_invAt`: the floor at `r` of the handle of an invariant at a label
of rank `r` is `False`). No decoder needs it: a decoder is asked to fit only below the rank in
question (`DecBelow`), which one that reads a knowledge does at the knowledges that fit.

### Rank inference

A rank is rarely written. `HasRank P r` (`Model/Tower/HasRank.lean`) says that `P` fits at `r`, and
instance search finds `r` from the shape of `P`: the least rank for a pure proposition and a
points-to, the maximum for a binary connective (the greater rank where `RankLe` orders the two, and
the successor of the maximum for two successors), the rank of the body for a quantifier, `succ s`
for ghost state of rank `s`, and `succ r` for the handle of an invariant at a label of rank `r`. The
rank found is an upper bound, and `invP N P` is the invariant at the rank found, so a handle that
two proofs share states its rank at its definition. `RankLe r s` proves `r ≤ s` by instance search,
and `RankIn r β` that the bound `β` contains the rank `r`. A masked update and a weakest
precondition under `.rank b` get a rank too, at every mask (`HasRank.fupd`, `HasRank.pwp`,
`HasRank.twp`): the maximum of `b` and of the ranks of their parts, for `b` above the rank zero
(`RankLe (Rank.succ Rank.zero) b`), at a decoder that fits below `b` (`DecBelow`, found for a
stratified interpretation), given the rank of the program parameters (`ProgramRank`; for HeapLang
the least rank, `heapLangProgramRank`) and, for `pwp`, a call specification that preserves fitting
at the rank found (`CallSpec.PreservesFits`; the empty one does, and so does a union of two that
do). Under the top neither has a rank (`not_fits_fupd_top`). A rank is written by hand for a body
whose rank depends on a bound variable, for a proposition defined by `def` (an instance of its own),
for an invariant at a label and a saved proposition, whose rank is an argument (`invAt N r x`,
`savedProp D r γ dq P`), for the bound `.rank b` of what is stored, and for a decoder that fits
below `b` only at some knowledges (a local `DecBelow`). A statement under a variable bound `β` asks
`[RankIn r β]` for each rank `r` of an invariant it allocates or opens: instance search does not
derive `RankIn r β` from `RankIn s β` at `r ≤ s` (`RankIn.of_le` is a theorem), but finds that a
bound that contains `ω` contains every finite rank (`RankIn.of_omega`;
`Tests.ProgramLogic.WeakestPre.OrdinalHeap.counter_spec`). At the ordinals it compares two finite
ranks as natural numbers and computes a finite rank as a numeral (`RankLe.of_ordNat`,
`RankEq.of_ordNat`, `Model/Inv/Ordinals.lean`). The tests are
`Tests/Model/Ranks/RankInference.lean`, `Tests/Model/Inv/Tower.lean` and
`Tests/ProgramLogic/WeakestPre/Nested.lean`. At the interface a proposition is the body of an
invariant when instance search finds it a rank at most that of the signature, `ω` by default
(`Formula.Code.ofProp`, `HeapLang/Sig/Invariants.lean`).

### What it cannot do

Stratification says where a meaning lives. It does not produce one. `Stratified D` is a condition on
an interpretation `D` that somebody has to define. When the meaning of a label of rank `r` must
mention the meanings of the labels of rank `r` (the cell that holds a program that opens the cell),
defining `D` means solving an equation at one rank, and recursion on the rank is of no help, because
nothing gets smaller. Native storage refuses the self-reference outright: the handle of an invariant
does not fit at the rank of its native body (`not_fits_invAt`).

## 3. The second foundation: consistent knowledge

**The idea.** Call a guess at the meaning of all the stored claims a *knowledge*. Write the
specification as a function `V` on knowledges: `V G` is what is *valid* when the stored claims
are read by `G`. We would like `G = V G`. Do not solve it. Keep the claims that are justified
whatever the knowledge turns out to be, among the knowledges that `V` itself can produce.

This is order theory. It needs no rank, no logic and no program: of the package,
`Model/Knowledge/Knowledge.lean` imports only the lattices of `Model/Order/`, and the layer check
verifies that no module of `Model/Knowledge/` reaches a rank (§6).

### The main concepts

All of it is in `Model/Knowledge/Knowledge.lean`. Take a complete lattice `L` of
knowledges (in the logic, the families `C → PROP` over a type `C` of *claims*) and any map
`V : L → L`. No law is assumed of `V`.

```lean
def Consistent (V : L → L) (x : L) : Prop := x ≤ V x      -- all that soundness uses

inductive Generated (V : L → L) : L → Prop                 -- the knowledges that V can produce
  | apply : Generated V y → Generated V (V y)
  | sInf  : (∀ y, s y → Generated V y) → Generated V (sInf s)

def known (V : L → L) : L := sInf (Generated V)            -- what is known
```

(Implicit arguments are left out.) The generated knowledges start from `⊤`, the empty meet
("everything is known"), and are closed under `V` and under meets. What is known is their meet.
It exists for every `V`, and four rules are all that is ever used of it.

| Rule | Statement | What it means |
|---|---|---|
| elimination | `known V ≤ y` and `known V ≤ V y` for every generated `y`, so `known V ≤ V (known V)` | what is known is the least generated knowledge (`Lattice.Generated.known_le`), valid at each of them (`Lattice.Generated.known_le_apply`), and consistent, with no hypothesis (`Lattice.known_consistent`) |
| coinduction | if `x ≤ V y` for every generated `y` above `x`, then `x ≤ known V` | claims are established by justifying them at every generated knowledge that contains them: the proof assumes its own conclusion (`Lattice.known_coind`) |
| induction | a property that `V` and meets preserve holds of every generated knowledge | this is all that a proof may assume of the knowledge it is given (`Lattice.Generated.mem`) |
| invariance | if `V` and `W` agree at the knowledges that `V` generates, then `known V = known W` | only the generated knowledges matter (`Lattice.same_known`) |

On the families `C → PROP` of a logic, ordered by pointwise entailment, these are the rules of
what is known in the logic, claim by claim; they are stated once, in the lattice.
`Model/Knowledge/BIKnowledge.lean` adds only what says more in a logic: a proposition that entails
the validity of a claim at every generated knowledge entails the known claim
(`Lattice.known_intro`), and coinduction for one claim (`Lattice.known_cofix`) and along a map of
claims (`Lattice.known_cofix_map`), which is `Lattice.known_coind` at the image of the family
along the map (`Lattice.image_le_iff`).

**The reading to keep in mind: a proof of a claim is parametric in the knowledge.** It is given
an arbitrary generated knowledge `G` and must justify the claim there. It may treat a stored
claim `G c` as an opaque resource: keep it, move it, put it back. It may use every property that
`V` and meets preserve. It may not assume that `G c` *does* anything, because `⊤` is generated,
and at `⊤` every claim is `True`.

**A small instance** (`Tests/Model/Foundations/TwoClaims.lean`). There are two claims: `a` is
always valid, and `b` is valid exactly when the knowledge does not contain `b`. No knowledge is
equal to its own validity, since `b` would be in it exactly when it is not
(`Tests.Model.Foundations.TwoClaims.no_solution`). The generated
knowledges are `{a, b}` and `{a}`, so what is known is `{a}`. The sound claim is kept and the
paradoxical one is dropped, and no equation was solved.

**A cut generalizes it.** `knownAt u V` is what is known at a knowledge `u`, the *cut*
(`Model/Knowledge/Cut.lean`): knowledge is read below `u`, and only what is below `u` is valid.
`known V` is what is known at the cut `⊤` (`Lattice.knownAt_top`). The consistent knowledges are
exactly the knowledges at the cuts (`Lattice.consistent_iff_exists_knownAt`). The classical
solutions are cases of it: for a monotone `V` what is known is the greatest fixed point
(`Lattice.known_generated_eq_gfp`) and the least fixed point is the knowledge at the cut at itself
(`Lattice.knownAt_lfp`). The monotone case is a small library
(`Extensions/Model/Knowledge/Monotone.lean`), and nothing else needs it. What is known, its rules in
a logic and the claims about programs below are at the cut `⊤`.

**Why this knowledge and not another.** Consistency alone does not select a knowledge: two
consistent knowledges may have no consistent upper bound, so there is no greatest one to take
(`Lattice.exists_consistent_no_upper_bound`). `Extensions/Model/Knowledge/Robust.lean` characterizes
the choice made here: `known V` is the greatest knowledge that stays valid at every generated
knowledge above it, and quantifying over any other class that is closed under `V` and meets knows no
more (`Lattice.knownAmong_generated`, `Lattice.knownAmong_le_known`). This justifies the definition.
It also gives meanings in strata along a well-founded order, each stratum reading the strata below
exactly and itself robustly (`Lattice.knownStrat`, `Extensions/Model/Knowledge/Strata.lean`; the
test is `Tests.Model.Knowledge.Strata.upper_zero`).

### The guard: how a known claim becomes a weakest precondition

A proof of a claim is parametric in the knowledge, so it cannot use what a stored claim says.
For claims about programs this would mean that stored programs are moved around and never run. The
program logic lifts the restriction with one device, a *guard*: after a step, a proof may call
the claims of the knowledge that it is proved against.

The weakest precondition is taken against a call specification, which specifies the operations
that a program uses without implementing them (`CallSpec`, `ProgramLogic/WeakestPre/CallSpec.lean`;
one given by a family of triples is `CallSpec.triples`). Claims about programs
(`ProgramLogic/Knowledge/Claims.lean`) are valid against an *ambient* one, `J`: what the stored
programs call and the knowledge does not implement (`∅` for a closed program). The weakest
precondition relative to a knowledge `G` is against `J` joined with the *licence* of `G`, "run a
claim of `G`" (`Claims.relative`, `Claims.licence`). A claim is a triple, an expression at a mask
with a precondition and a postcondition (`Claims`); its validity at `G` is, under its
precondition, one step of the weakest precondition against `J`, a step of the program or a call
of `J`, into the weakest precondition relative to `G` (`Claims.valid`). That step is the guard:
against the licence a claim
about an expression that is not a value gives the weakest precondition of its own expression by
running itself (`Claims.pwp_of_claim`),
so without the step every such claim would justify itself. A claim about a value with a false
postcondition does not. For an open `J` the step may be a call of `J` and not a step of the
program.

> **Closing a call specification.** If each call of `J'` takes one step of the weakest
> precondition against `J` into the weakest precondition against `J' ∪ J`, the weakest
> precondition against `J' ∪ J` is one against `J` (`CallSpec.pwp_close`,
> `ProgramLogic/WeakestPre/Call.lean`, from
> `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`).

It removes the specification of a library implemented after its clients were verified against it
(`Tests/ProgramLogic/Knowledge/Ambient.lean`). Over a consistent knowledge a run of a claim is
the step of its validity (`Claims.Consistent.licence_step`), so the licence is closed
(`Claims.Consistent.pwp_close`); what is known is consistent, so a known claim gives, under its
precondition, a weakest precondition at what is known against `J` (`Claims.known_plain`). The step
plays the part that the
later plays in Iris, but it is paid only where a proof runs a stored program of its own knowledge,
not at every opening of an invariant.

A call specification may use the weakest preconditions it is given, as the specification of a
function that runs its argument does. The laws of `CallSpec` hold at every family of
configurations and not only at weakest preconditions, so such a specification states its own
weakening: intermediate postconditions, a wand to the postcondition, a smaller mask. To preserve
fitting at a rank it quantifies over intermediate postconditions that fit there. At the
interface a function that runs its argument takes the specification of the argument as a triple
in its precondition, as Iris writes it (`Examples.Twice.twice_spec`), and a client whose callback
calls the function again is closed from every state (`Examples.Twice.twiceClient_adequate`).

### What it gives

The claims about programs are knowledge over the weakest preconditions, which are those of the
tower at the ordinals: a family of claims (`Claims B GF U Expr Val C`) is stated under a bound.
Their rules below use no fitting, and hold under every bound.

**The rules of a known claim** (`ProgramLogic/Knowledge/Claims.lean`) hold at every ambient
call specification `J`. Write `known c` for the known claim `c`, `A.known β J c`.

| Rule | Lean |
|---|---|
| `P ⊢ known c` if `P` gives the validity of `c` at every generated knowledge `G`, or, by coinduction, at every one of which it gives `G c` | `Claims.known_intro`, `Claims.known_cofix` |
| `known c` is, under its precondition, a weakest precondition at what is known against `J`, and runs under every `(β', d')` that extends `(β, A.dec (A.known β J))` (`FUpdLe`), against every call specification that contains `J` | `Claims.known_plain`, `Claims.known_gwp_fupdLe` |
| `R ∗ known c ⊢ known c'` for a claim `c'` about the same expression at a larger mask, if at every generated knowledge `R` and the precondition of `c'` give, after a masked update at the mask of `c'`, the precondition of `c` and, from the postcondition of `c`, that of `c'` after a masked update at the mask of `c` | `Claims.known_consequence` |
| `known c` gives a known claim `c'` of another family `A'` against `J'`, about the same expression at a larger mask, if at each generated knowledge `G'` of `A'` the bound and decoder of `A'` extend those at what is known for `A`, the postcondition is weaker, and each call of `J` is a call of `J'` or a run at `G'` of a claim of `A'` from the token of what is known for `A'` (`J ≤ J'` suffices) | `Claims.known_le_known` |

The rule of consequence serves a callback handed to a library that asks less than its provider
proved. Taking the claims of another family serves a lower library whose ambient operations are
runs of the claims of the family above it. `Tests/ProgramLogic/Knowledge/Linking.lean` uses
both: a lower library is verified once against the specification of a callback, for every token
(`Tests.ProgramLogic.Knowledge.Linking.lower_known`); with the known claims of the family above
as the tokens, each call of the callback is a run of one of them
(`Tests.ProgramLogic.Knowledge.Linking.callback_le`), so the lower claims are known claims above
(`Tests.ProgramLogic.Knowledge.Linking.upper_twice`); a client weakens one by consequence
(`Tests.ProgramLogic.Knowledge.Linking.upper_above`). At the interface a closed client of
`twice`, which takes the function as an argument, is the case study `Examples/Twice.lean`
(`Examples.Twice.twiceClient_adequate`). The hypothesis of
`known_le_known` on `J`, an inclusion at every generated knowledge of `A'`, is stronger than closing
`J` there: the order on call specifications tests a postcondition at every result, reachable or
not. A licence can be closed and yet not be included in the runs of the known claims at the top
knowledge (`Limits.ProgramLogic.LinkingLimit.licence_closed`,
`Limits.ProgramLogic.LinkingLimit.not_licence_le`), so a call from one library into another whose
postcondition depends on the knowledge needs an adapter.

**Parts that call each other.** `known_le_known` takes its tokens from claims already known
above, so it cannot link two libraries that call each other: neither is known before the other.
Four rules link them. Each part exports the weakest precondition of its program against a call
specification that contains the calls of the other part, from any tokens, after a step of its own.

| Rule | What it links | Example |
|---|---|---|
| `CallSpec.pwp_close_union` | two call specifications closed together: each call of the first takes one step against `J`, each call of the second one step against the first and `J`, which may be a call of the first | `Tests.ProgramLogic.Knowledge.Mutual.parity_close` |
| `CallSpec.pwp_close_family` | a family of call specifications closed together, each member from its token | |
| `Claims.valid_of_fupdLe` | under a `(β₀, d)` that `(β, A.dec G)` extends, a first step whose calls are calls of `J` or runs of claims from their validity, into the weakest precondition relative to `G`, is the validity of a claim at `G` | `Tests.ProgramLogic.Knowledge.Mutual.even_valid` |
| `Claims.known_cofix_map` | coinduction over a family mapped into the claims: each part proves its own claims at every generated knowledge that contains them all; at the interface, `Sig.known_cofix_map_pure_step` | `Tests.ProgramLogic.Knowledge.Mutual.parity_known`, `Examples.EvenOdd.parity_known`, `Examples.Reentrant.step_known` |

`known_le_known` and `Claims.known_of_fupdLe` are instances of `valid_of_fupdLe`, and on codes
`Theory.known_of_knownRuns`, `Theory.known_of_fupdLe` and `Level.Above.import_known` of
`Theory.Generated.valid_of_fupdLe` (§5). Its first step is the guard: without it a library and its
callback prove anything (`Limits.ProgramLogic.UnguardedImport.not_unguarded`). So the known
claims of a lower library cannot be imported into a cycle, since their validity may begin with a
call of their ambient specification, which inside the cycle is a run of the licence above. For a
cycle the lower library exports the guarded weakest precondition of its program, parametric in
the tokens (`Tests.ProgramLogic.Knowledge.Mutual.even_spec`); at the interface, a triple that
takes the triple of its callback in its precondition, which the claims of the knowledge give
(`Examples.Reentrant.count_spec`, `Sig.known_wp`).

**Linking with a hidden library** (`Extensions/ProgramLogic/WeakestPre/Link.lean`). A client
verified under a bound `β` against `J' ∪ J` need not see the library that implements `J'`: neither
its persistent handles `R` nor its invariants, whose namespaces are in a set of names `T`.

> `R ∗ pwp β d (J' ∪ J) ⊥ E e Φ ⊢ pwp β d J ⊥ (E ∪ T) e Φ`, when each call of `J'` at a mask
> that contains `T`, with `R`, takes one step against `J` into the weakest precondition that
> still has `J'`, and `J` keeps `R` above `T` (`CallSpec.pwp_link`).

Linking hides a set of names under one bound. Forked threads run at the full mask, which contains
`T`, so no condition relates `T` and the bound. `CallSpec.Frames R T J` is the last condition. A
specification that does not use the weakest preconditions it is given keeps every frame
(`CallSpec.Frames.of_const`, `CallSpec.Frames.empty`), and frames are kept by unions and families
(`CallSpec.Frames.union`, `CallSpec.Frames.family`). `pwp_link` follows from
`CallSpec.pwp_close_frame`, the same closing at a mask that already contains `T`.
`gwp_mono_callSpec_persistent` (`ProgramLogic/WeakestPre/Simulation.lean`) moves a weakest
precondition to another call specification under a persistent proposition, with a hypothesis that
`CallSpec.Frames.sep_spec` gives. A residual `J` that runs a continuation at a mask without `T`
does not keep the frame. In `Tests/ProgramLogic/WeakestPre/HiddenLibrary.lean` a client calls a
counter kept in a private invariant through its specification alone: the client runs at the mask
of the names outside the library's namespace, and the link gives the program at the full mask
(`Tests.ProgramLogic.WeakestPre.HiddenLibrary.main_closed`,
`Tests.ProgramLogic.WeakestPre.HiddenLibrary.main_safe`).

A callback that stores itself in a heap cell and runs the previous occupant, which may be itself,
is the case of a claim that refers to itself: the meaning of a heap cell reads the knowledge,
and the proof of the callback is parametric in it. It is the worked case of §4, where the
claims are stored at a rank, and a case study at the interface (`Examples/Callback.lean`).

### What it cannot do

Knowledge gives meanings, not storage. An invariant holds only what the decoder reads from a
label, and the labels are raw data, of a type fixed in advance. What no decoder reads at the
labels of a rank is every proposition of its own world, which speaks of the labels registered
there: that is a diagonal (`Limits.Model.Diagonal.ne_diagonal`, `Limits/Model/Diagonal.lean`).
Knowledge does not say which propositions a label can hold, and so storing what a client
chooses, about invariants included, needs the tower: there an interpretation that reads the
native labels stores at a rank every proposition that fits there, and the diagonal of its decoder
at a rank does not fit at that rank (`Limits.Model.Diagonal.not_fits_diagonal`).

## 4. How they combine: one induction

Put the two side by side.

- Stratification: a label of rank `r` may mean anything that fits at `succ r`. But who defines
  the meaning when it is recursive?
- Knowledge: `known V` is a meaning for recursive claims. But does it fit anywhere?

The bridge is one theorem (`Model/Combined/KnownFits.lean`).

> If `V` preserves fitting at `b`, that is, if it maps the knowledges whose claims all fit at `b`
> to knowledges of that kind, then every generated knowledge fits at `b`, and so does `known V`
> (`fits_generated`, `fits_known`; at a cut that fits at `b`, `fits_knownAt`).

The proof is the induction rule of §3: fitting is preserved by meets, and by `V` by hypothesis.

Take `b = succ r`. Then `known V` is a legitimate meaning for the labels of rank `r`, while `V`
speaks of the ghost state of rank `r`, the invariants of rank `r` that hold those labels
included. This is a proposition stored at the rank that it refers to: impredicativity, obtained
where it is asked for and nowhere else. No later is involved. The label decodes to `known V`, and
`known V` unfolds by elimination.

Two corollaries in the same file are worth knowing.

- `storable_and_fits_known`: a body that reads what is known is the meaning of a label of rank `r`,
  of any family, so it is stored at `r`, and it fits at `succ r`. Fitting is its second conclusion,
  not storage: a family with native labels and an interpretation that reads them stores it natively
  at `succ r` (`storable_of_fits`), and a family without them need not.
- `same_known_of_fitsAll`: two validities that agree at the knowledges that fit know the same. So
  what a decoder does off the knowledges that fit does not matter.

For programs the same induction is `Claims.AtRank.fits_known`
(`ProgramLogic/Knowledge/AtRank.lean`). A family of claims about programs is at the rank `succ r`
(`Claims.AtRank`) when, at every knowledge that fits there, its decoder fits below `succ r` and its
postconditions fit at `succ r`, and so do the program parameters. Then what is known of it under
the bound `.rank (succ r)`, against an ambient call specification that preserves fitting at
`succ r`, fits at `succ r`, at every mask, and its programs open the invariants of rank `r`.

**Fitting is not storage.** To store a known claim at rank `r` one also needs a label of rank `r`
that the decoder reads as it: a rank stores the image of its interpretation (`Storable`), and
`storable_and_fits_known` takes such a label and its equation as premises. In the formula
language of §5 the ask of a claim is that label (`Level.eval_ofClaim`) and `Code.read` is the
equation for a composite formula. So three
promises are separate, and none implies another.

| Promise | Lean |
|---|---|
| a proposition has a rank bound | `Fits`, `HasRank` |
| a decoder represents it at a rank | `Storable`, `Code.read` |
| a program proof admits a token that runs | `Claims.known_intro`; at the interface, `Sig.known_intro_pure_step` |

**Who does what** in the combined system:

| Job | Done by |
|---|---|
| where a stored proposition lives; reading back exactly what was stored; storing a proposition that a client chooses | ranks |
| the meaning of a label that refers to itself; proofs that assume their own conclusion | knowledge |
| that this meaning is stored at the rank that it speaks of | the induction of this section |
| running a stored claim | the guard: a step of the program or a call of the ambient specification |

**The worked case** is the callback of §3, on the tower
(`Tests/ProgramLogic/Knowledge/Callback.lean`). Its labels are the heap cells beside the native
labels (`WithNative CellU`): the meaning of a heap cell reads the knowledge as it is
(`Tests.ProgramLogic.Knowledge.Callback.cellInterp`), and the interpretation of the world extends it
by the native labels (`Tests.ProgramLogic.Knowledge.Callback.worldInterp`). That decoder fits below
`b` at a knowledge that fits at `b` (`Tests.ProgramLogic.Knowledge.Callback.worldInterp_decBelow`),
so the claims are at every rank (`Tests.ProgramLogic.Knowledge.Callback.tasks_atRank`). A task is a
claim known under the bound `.rank (succ r)` (`Tests.ProgramLogic.Knowledge.Callback.isTask`): it
fits at `succ r`, and the body of a heap cell at what is known is stored both ways, by its label at
rank `r` and natively at `succ r` (`Tests.ProgramLogic.Knowledge.Callback.both_routes`,
`Tests.ProgramLogic.Knowledge.Callback.save_both`). Then a client chooses a private proposition `P`,
any that fits at `succ r`, ghost state included, keeps it next to a task in an ordinary invariant
one rank up, `invP` at a native label, opens the invariant and runs the task, under every bound that
contains the rank of that invariant (`Tests.ProgramLogic.Knowledge.Callback.outer_run`). The proof
of the callback never sees `P`, and no label is added for it.
`Tests/ProgramLogic/Knowledge/CallbackDecoder.lean` is `same_known_of_fitsAll` at work: at rank `0`
a decoder that reads the knowledge through a floor, stratified at every knowledge, knows the same
tasks (`Tests.ProgramLogic.Knowledge.CallbackDecoder.same_tasks`). At the interface the same
callback is the case study `Examples/Callback.lean`, closed from every state
(`Examples.Callback.demo_adequate`), whose cell is an invariant of the formula layer of §5.

## 5. One layer above: a language for the contracts of a rank

**The problem.** Section 4 lets an invariant of rank `r` hold a claim about a program that opens
the invariants of rank `r`. To store such a contract, a development needs a label of rank `r` for
it and a decoder that reads the label, at every knowledge that fits at `succ r`, as a proposition
that fits there. The test of §4 writes its own
(`Tests.ProgramLogic.Knowledge.Callback.worldInterp`).
That serves one program. Libraries verified apart need more: a queue, a callback stored in it
and a client that schedules the callback are proved by different authors, and the contract that
one stores, the others must read. They need one language for the contracts of a rank, with one
decoder. And the language cannot be closed, in two ways. A library may need operations of its
own (the handle of an invariant, a conjunction, a type to quantify over), and it may need kinds
of claims of its own, justified by knowledge as the claims about programs are (a stored masked
update, a claim that a formula holds); its author does not know which other libraries the final
program puts next to it, and their claims mention each other: the postcondition of a call may
hold a stored update, and a stored update may yield a call.

**The idea.** Make the labels *formulas* of an *open* language with two signatures of
*fragments*, which libraries contribute and a world chooses. The *nodes* build an assertion: a
node reads by an algebra, structurally, from its children and their readings. The *asks* are
claims: an ask reads as the knowledge at its claim, whatever its children say. Besides them a
formula has native leaves, propositions of the rank stored as they are. A library of claims
gives the *validity* of its own claims; a world puts the validities of its libraries into a
*theory*, with one validity on all the claims and one knowledge, what is known for that validity
(§3). Every node means a proposition that fits at `succ r` when its children do, and an ask reads
as the knowledge, so at a knowledge that fits at `succ r` every formula reads as a proposition
that fits there, with no proof by its author; each library proves once that its validity
preserves fitting. That is all the combination asks (§4): the validity has to fit at the
knowledges that fit, and its induction gives that every generated knowledge fits, what is known
included. This is exactly where the two foundations meet, used once, in the library
(`Model/Formula/Theory.lean`). A library reasons by local laws, one for its nodes and one for
its claims, so it is proved once and holds at every world that installs it. The language is in
`Model/Formula/` and reaches no program; the claims about programs are one library of claims
(`ProgramLogic/Formula/Calls.lean`, with the total calls beside it, `TotalCalls.lean`), and the
stored masked updates another (`Model/Formula/Updates.lean`), which do not know each other. The
pattern of
fragments, their installation and the local reduction law follows the extensible syntax of
CRIS-lean (https://github.com/snu-sf/CRIS-lean, commit ab32103, `CRIS/CRIS/Lib/SAT.lean`; see the
repository `NOTICE`). The language is not a third foundation: it is one layer above the
combination, proved from §2 to §4.

### The main concepts

**Fragments and signatures** (`Model/Formula/Syntax.lean`, which also holds the claims, the
level, the reading and the local laws below). A *fragment* (`Fragment`) is a type of operations
and, for each operation, the type of the positions of its children: the separating conjunction
has two positions, a pure proposition none, a quantifier over a type one for each element. A
*signature* (`Signature`) is a family of fragments, one at each slot. A formula has two: `S`,
the signature of the nodes, and `A`, the signature of the asks. They are values of one type, so
a fragment is a fragment of either.

**A formula** has three constructors.

```lean
inductive Form (S A : Signature.{x}) (X : Type x) : Type x where
  | native (p : X)
  | ask (i : A.Slot) (o : (A.part i).Op) (kids : (A.part i).Pos o X → Form S A X)
  | node (i : S.Slot) (o : (S.part i).Op) (kids : (S.part i).Pos o X → Form S A X)
```

A native leaf is a proposition of the rank, stored natively. An ask is the claim of the
operation `o` of the fragment at the slot `i` of `A`, with a formula at each of its positions,
read at the knowledge. A node is the operation `o` of the fragment at the slot `i` of `S`, with a
formula at each of its positions. `X` is the carrier of the rank: the predicates on the world
below it. The formulas are the labels of a formula world: its family of labels is `Form S A`
itself, so a label of rank `r` is a formula over `Carrier B GF r`, and the native leaf is the
native label of the family (`Form.nativeLabel`).

**Claims and local claims.** An operation of a fragment `F` with an element of `Y` at each of its
positions is `Args F X Y`. A *claim* (`Claim`) is a slot of `A` with an operation of its fragment
and a formula at each position. A knowledge is a family `L.Claim → IProp` on the claims of the
rank `r` of a level `L` (below; `Level.Claim`, `Level.Know`).

```lean
structure Args (F : Fragment.{x}) (X Y : Type x) : Type x where
  op : F.Op
  kids : F.Pos op X → Y

abbrev Claim (S A : Signature.{x}) (X : Type x) : Type x :=
  (i : A.Slot) × Args (A.part i) X (Form S A X)
```

The children of a claim are formulas over both signatures, so a claim may hold a claim of
another library, of any kind: the postcondition of a call claim is a formula, and it may ask a
stored update. A *local claim* of a fragment `F` (`L.Local F`, that is `Args F X (Form S A X)`) is
what the library of `F` sees. A fragment is *in* a signature (`FragmentIn`) when it is the
fragment at one of its slots. Then a library forms its nodes without naming the slot
(`Form.put`), puts a local claim `a` into the claims (`Claim.inject`, a coercion, written `↑a`
or left implicit where a claim is expected) and forms its ask (`Form.ofClaim`). The injection of
one installation is injective, and two installations at distinct slots give distinct claims
(`Claim.inject_injective`, `Claim.inject_ne`). The transport along the equality of the slot
stays inside these definitions: at a concrete slot, `⟨i, rfl⟩`, they compute by `rfl`, and no
statement of a library shows a cast or a dependent pair.

**Two signatures, two meanings.** A node and an ask have the same shape, an operation and its
children, and different meanings.

| | node | ask |
|---|---|---|
| a library supplies | a fragment and its algebra | a fragment and its validity |
| it reads at a knowledge `G` as | its algebra, on the formulas of its children and their readings | `G` at its claim; its children are not read |
| the local law | `Level.reduce` | `Level.eval_ofClaim`; for its validity, `Theory.valid_inject` |
| a proof uses it by | the rule of its connective, at every knowledge | the rules of its validity, from what is known |

An algebra never sees the knowledge, so without asks no reading would depend on it: an ask is
the one place where the reading looks up the knowledge. An ask is atomic in reading. Its
operation and its children identify the claim, and its validity decides what the children mean,
so two claims whose postconditions read alike are two claims. The connectives stay nodes: what is
known is consistent and not a fixed point (§3), so a connective read through the knowledge would
not satisfy its own law, where a node satisfies it at every knowledge. A library that wants
knowledge indexed by a whole formula adds a fragment of asks with one child
(`Tests.Model.Formula.TruthLibrary.truth`, below).

**A level** (`Level`, at a rank `r`) gives the node signature its meaning: an *algebra* for each
slot of `S`, and how the formulas of the other ranks are read (`rest`), a native leaf as its
lift (`Level.rest_native`). It has no claim: what a claim means is said by the validities,
which are defined after the level and use it. An *algebra* (`Algebra`) gives the meaning
of each operation of a fragment from the formulas of its children *and* their meanings (`eval`),
and it fits at `succ r` when the meanings do (`fits`). Most operations use the meanings: `∗` is
the separating conjunction of the meanings of its children. Some operations observe a formula,
as the handle of an invariant observes the formula that the invariant holds.

**The reading** of a formula at a knowledge `G` (`Level.eval`):

    native p       ↦  lift r p
    ask i o kids   ↦  G ⟨i, ⟨o, kids⟩⟩
    node i o kids  ↦  the algebra of the slot i, on the formulas kids and their readings

A reading depends on the knowledge only at its asks, and an ask reads as the knowledge at its
claim, at every knowledge (`Level.eval_ofClaim`, by `rfl`). The interpretation of a level at `G`
(`Level.interp`) reads the formulas of rank `r` by `Level.eval` and those of the other ranks by
`rest`; the decoder of the level at `G` is the decoder of that interpretation (`Level.dec`), and
its bound is `.rank (succ r)` (`Level.bound`), which contains the rank `r`: every masked update of
the level is under it, and the invariants of the rank are allocated and opened there with the rank
found by instance search. At a knowledge that fits at `succ r` the reading fits there
(`Level.fits_eval`), so the interpretation is stratified at such a knowledge
(`Level.stratified`). A level reads every formula at every knowledge before any validity exists,
so a validity may use `L.eval` and `L.dec`.

**Masks in claims.** A claim that carries a mask, such as a call claim or a stored update, holds a
set of names, `NSet Name`, the same at every rank and every level. The operations of the libraries
are structures of their own (`CallOp`, `UpdateOp`) in every universe above that of their data, so a
mask serves at every world of the package and no client writes a lift.

**Native leaves at every rank.** A native leaf reads as its lift at the rank of the level, by
`Level.eval`, and at every other rank, by `Level.rest_native`. So the interpretation of a level
reads the native leaves of every rank as their lift, at every knowledge (`Level.interp_native`;
the instance `Level.interp_readsNative`), and the rules of `invP` and `savedProp_alloc_native`
hold at every level and every knowledge. This is independent of stratification, which holds only
at a knowledge that fits, because of the asks. The tests are in
`Tests/ProgramLogic/Formula/NativeLeaves.lean`: `repr s True` reads as `True` at the rank of
the level, at a rank below a ground level and at a rank that a level above does not copy
(`Tests.ProgramLogic.Formula.NativeLeaves.level_interp_native_true`,
`Tests.ProgramLogic.Formula.NativeLeaves.ground_interp_native_true`,
`Tests.ProgramLogic.Formula.NativeLeaves.above_interp_native_true`).

**The local reduction law.** An algebra is *installed* at a level (`AlgebraIn`) when it is the
algebra of the level at the slot of its fragment. Then a node of the fragment reads by that
algebra, from its children and their readings (`Level.reduce`). A library of nodes states the
fragments it needs by their installation and proves its rules from this law, without unfolding
the table of a level, so its rules hold at every level where its fragments are installed.

**Validities and theories** (`Model/Formula/Theory.lean`). A *validity* of a fragment `F` at a
level (`Validity L F`) gives the validity of its local claims at a knowledge, given the injection
`ι` of the local claims into the claims. The injection is an argument because a validity may name
its own claims: the calls may run the claims of their own fragment that the knowledge holds (the
licence, below), and a fragment installed at two slots has two injections. A *theory*
(`Theory L`) has a validity at each slot of `A`. It gives a claim to the validity of its slot,
with the injection of the slot (`Theory.valid`); its generated knowledges are those that this
validity generates (`Theory.Generated`), and what is known is their meet (`Theory.known`), the
knowledge of §3 on the dependent sum of the claims.

```lean
structure Validity (L : Level S A B GF r) (F : Fragment.{max u v}) where
  valid : (L.Local F → L.Claim) → L.Know → L.Local F → IProp I B GF

structure Theory (L : Level S A B GF r) where
  validity : (i : A.Slot) → Validity L (A.part i)

def Theory.valid (T : Theory L) (G : L.Know) (c : L.Claim) : IProp I B GF :=
  (T.validity c.1).valid (fun a => ⟨c.1, a⟩) G c.2
```

So a theory has one validity and one knowledge: the claims of all its libraries are known
together, a proof of a claim of one library is parametric in the same generated knowledge as a
proof of a claim of another, and a claim that holds a claim of another library reads it at that
knowledge. A validity is *installed* in a theory (`ValidityIn`) when it is the validity of the
theory at the slot of its fragment. Then the validity of the theory at an injected claim is the
installed validity, with the injection of its fragment (`Theory.valid_inject`): the *dispatch
law*, the one law by which a library of claims reasons, as a library of nodes reasons by
`Level.reduce`. A world proves an installation by `⟨rfl⟩`.

**The rules of what is known.** They are the rules of §3 at the claims of a theory `T`, and at
the claims of an installed validity `V`, stated with `V`.

| Rule | Lean |
|---|---|
| what is known is generated, and so is the knowledge where every claim is `True` | `Theory.generated_known`, `Theory.generated_true` |
| at every generated `G`: `T.known c ⊢ G c` and `T.known c ⊢ T.valid G c` | `Theory.Generated.known_le`, `Theory.Generated.known_le_valid` |
| at what is known: `T.known c ⊢ T.valid T.known c` | `Theory.known_consistent` |
| `P ⊢ T.known c` if `P` gives the validity of `c` at every generated knowledge, or at every one of which it gives `G c`, or along a map `ι` into the claims that may choose a different slot at each index | `Theory.known_intro`, `Theory.known_cofix`, `Theory.known_cofix_map` |
| `P ⊢ T.known c -∗ T.known c'` if `P ∗ G c` gives the validity of `c'` at every generated `G` | `Theory.mixed_intro` |
| the introductions at the claims of an installed validity `V`, with its validity `V.valid Claim.inject G a` | `Theory.known_inject_intro`, `Theory.known_inject_cofix`, `Theory.known_inject_cofix_map` |
| a known claim of `V` is valid by `V` at what is known, and at every generated knowledge | `Theory.known_inject_elim`, `Theory.Generated.known_inject_le_valid` |

*What a generated knowledge gives, and what only what is known gives.* A proof of a claim is given
an arbitrary generated knowledge `G` (§3). What is known carries into `G`, and so does its
validity: a known claim is valid at `G`, which a rule of consequence uses. `G` itself need not
be consistent, since the knowledge where every claim is `True` is generated
(`Theory.generated_true`), so a claim of `G` is a resource that a proof may keep, move and put
back, and nothing more. A claim is used at what is known, by consistency, and not at every
generated knowledge. The refutation is in `Limits/Model/UpdateLimit.lean`: at every
theory where the stored updates are installed, the stored update of `False` from the full mask to
itself is not eliminated at every generated knowledge, since at the knowledge where every
claim is `True` it would be a masked update to `False` from nothing
(`Limits.Model.UpdateLimit.not_storedUpdate_elim_generated`). So a validity whose claims mention the
claims of another library reads them at `G`, and the rules that use them run at what is known.

**Preserving fitting is a separate theorem.** A validity *preserves fitting* with an injection
`ι` (`Validity.PreservesFits V ι`) when, at every knowledge that fits at `succ r`, the validity of
each local claim fits there. A theory preserves fitting (`Theory.PreservesFits`) when each of its
validities does with the injection of its slot: a class, whose field a world proves by cases on
its slots from the theorems of its libraries, each proved once for every injection. Then the
validity of the theory preserves fitting (`Theory.fits_valid`), every generated knowledge fits at
`succ r` (`Theory.fits_generated`, by `fits_generated` of §4), what is known included
(`Theory.fits_known`), and the interpretation at what is known is stratified by an instance
(`Theory.interp_known_stratified`), so rank inference finds the rank of a masked update and of a
weakest precondition at the decoder of what is known (tested at the end of
`Tests/ProgramLogic/Formula/MixedWorld.lean`). This is where the two foundations meet. A
reading at a knowledge that fits fits, because an algebra fits and an ask reads as the knowledge
(`Level.fits_eval`); a validity is built from readings and from masked updates or weakest
preconditions at the decoder of `G`, which fit at such a knowledge (`Level.stratified`,
`fits_fupd`, `Claims.AtRank.fits_valid`); the induction of §4 does the rest. Neither the
validity nor what is known needs the theorem: what is known exists for every theory, at every
ambient call specification, and its rules hold with no hypothesis. Preserving fitting is asked
only where a rank is inferred or an invariant stores what is known.

**A code** (`Code L`, `Model/Formula/Code.lean`) is a formula (`form`), its *meaning*
(`pred`, a predicate of the knowledge) and the proof that the formula reads as the meaning at
every knowledge (`read`). The constructors are reducible and compute the meaning. Every formula
is a code whose meaning is its reading (`Code.ofForm`), so a rule over codes covers every
formula. A native leaf means its proposition (`Code.native`). The ask of a claim means the
knowledge at the claim (`Code.ofClaim`), and the ask of a local claim over the formulas of codes
means the knowledge at the injected claim, whatever the meanings of the codes (`Code.ask`). A
node of an installed fragment means its algebra on the formulas and the meanings of its children
(`Code.node`, whose proof is the local reduction law). A meaning stated as another definition is
compared with the computed one by `rfl` (`Code.stated`). A library of claims gives the local
claim of codes and its ask: `Code.callClaim` and `Code.call`, `Code.storedUpdateClaim` and
`Code.storedUpdate`.

**Libraries of nodes.** The language itself has no operation: every fragment is a library.

- *The connectives* (`Model/Formula/Connectives.lean`) are one fragment (`connectives El`, its
  algebra `connectivesAlgebra El`), installed by `Connectives L El`, a class that holds the
  membership of the fragment and the installation of its algebra. Their codes, `Code.pure`,
  `Code.sep`, `Code.wand`, `Code.or`, `Code.box`, `Code.forall` and `Code.exists`, mean
  their connectives by `rfl`; `Code.box` is the intuitionistic modality `□`. The quantifiers
  range over *type codes*, and `Model/Formula/Binders.lean` gives an open library of them
  (`Ty Ops`): any type of data one universe below the carrier, the types of data themselves, the
  carrier of the rank (so a formula may quantify over the propositions of the rank), functions,
  lists, and the type constructors that a development adds (`TyOps`).
- *Invariants* (`Model/Formula/Invariants.lean`) are another, as invariants are one library of
  ghost state in §2. The handle of a code `p` is the invariant at its formula,
  `invAt N r p.form` (`Code.handle`). It is opened and allocated at every level and every
  knowledge, with the meaning of the code at that knowledge as its body (`Code.handle_acc`,
  `Code.handle_alloc`, `Code.handle_alloc_self`). A native proposition has one label: the
  handle of the native code `Code.native P h` is `invP N P` at the same rank, by `rfl`
  (`Code.native_handle`). The fragment of the handles (`handles`, installed by `Handles L` over
  its membership) puts the handle into the syntax (`Code.inv`), so that a contract may hold
  invariants. Its algebra (`handlesAlgebra`) observes the *formula* of its child, not its
  meaning: the handle is the invariant at that formula, and its meaning does not depend on the
  knowledge.
- *A world* is a choice of fragments: `Level.ground` makes the level of a rank from the algebras
  of a node signature, and reads the formulas of the other ranks by `defaultRest`: a native leaf
  as its lift, an ask and a node as `False`
  (`Tests.ProgramLogic.Formula.NativeLeaves.ground_interp_call`,
  `Tests.ProgramLogic.Formula.NativeLeaves.ground_interp_node`). The world of the tests of the
  formula layer (`Tests/ProgramLogic/Formula/World.lean`) is HeapLang at the ordinal ranks, with
  the connectives and the handles as its nodes, the calls as its one ask and the theory of the
  calls alone against the empty ambient call specification (`callsTheory`); its labels are its
  formulas, and it keeps short names for that theory (`Tests.ProgramLogic.Formula.World.known`,
  `Tests.ProgramLogic.Formula.World.wp`, `Tests.ProgramLogic.Formula.World.plain`).
  `Tests/ProgramLogic/Formula/MixedWorld.lean` has the same nodes and both libraries of
  claims below. The world of the interface is that of a signature (`Sig.level`, `Sig.theory`,
  `HeapLang/Sig/Basic.lean`), with the libraries of the user beside the calls and the total calls.

### The libraries of claims

**The calls** (`ProgramLogic/Formula/Calls.lean`) are the claims about programs of §3, as one
fragment of asks (`calls Expr Val`): an operation is a mask, a set of names, and an expression
(`CallOp`), a position is the precondition or the postcondition at a value (`CallPos`), and a call
claim is a triple (`tripleClaim`, `callMask`, `callExpr`, `callPre`, `callPost`). The local claim
of codes keeps their formulas (`Code.tripleClaim E e p q`), and its precondition and postcondition
read as their meanings at every knowledge (`Code.eval_callPre_tripleClaim`,
`Code.eval_callPost_tripleClaim`). The claim with no precondition is the triple whose
precondition is `True` (`Code.callClaim E e p`). Its ask is `Code.call`, whose meaning is the
knowledge at its claim. The library instantiates the family of claims of
`ProgramLogic/Knowledge/Claims.lean` and has no weakest precondition of its own.

*The family frozen at a knowledge.* At a knowledge `G` the call claims are a family of claims of
§3 (`callsClaims L G`, by `Level.claimsAt`, `ProgramLogic/Formula/WeakestPre.lean`) whose
decoder, preconditions and postconditions are read at the whole of `G`, the claims of every
library included. The validity of the calls (`callsValidity L J`) is the validity of that family
against the ambient call specification `J`, with the knowledge at the injected call claims as the
family whose licence it may run.

```lean
abbrev Level.claimsAt {C : Type _} (G : L.Know) (mask : C → NSet Name) (expr : C → Expr)
    (pre : C → L.Fm) (post : C → Val → L.Fm) : Claims B GF (Form S A) Expr Val C where
  dec _ := L.dec G
  mask := mask
  expr := expr
  pre _ c := L.eval G (pre c)
  post _ c v := L.eval G (post c v)

abbrev callsClaims (G : L.Know) : Claims B GF (Form S A) Expr Val (L.Local (calls Expr Val)) :=
  L.claimsAt G callMask callExpr callPre callPost

def callsValidity (J : CallSpec B GF Expr Val) :
    Validity L (calls Expr Val) where
  valid ι G a := (callsClaims L G).valid L.bound J (fun b => G (ι b)) a
```

So the guard of §3 is the guard of the calls: validity is one step against `J` into the weakest
precondition relative to `G`, against the licence of `G` at the call claims joined with `J`
(`callsLicence`, `callsRelative`). The installation class is `Calls T J`, a class of `Prop`
over the membership `FragmentIn (calls Expr Val) A`. The theory determines the call specification
and the types of the calls, which are output parameters of the class, so the rules find them from
the theory. The dispatch law is `Theory.valid_call`.

*The weakest preconditions of a theory.* A level has weakest preconditions at a knowledge `G`,
under its bound at the decoder at `G`, `L.gwpAt G J X Y E e Φ` and `L.twpAt G E e Φ`
(`Level.gwpAt`, `Level.twpAt`, `ProgramLogic/Formula/WeakestPre.lean`). Where the calls are
installed, `T.wpAt G E e Φ` is `L.gwpAt G J ⊥ ⊥ E e Φ`: the weakest precondition under the bound
of the level, at the decoder at `G`, at the mask `E` (`Theory.wpAt`). At what is known it is
`T.wp E e Φ` (`Theory.wp`); at the full mask `⊤`, against the empty call specification, adequacy
applies to it as it is (`pwp_adequacy_heap`, under every bound), and it holds under every larger
bound (`pwp_mono_bound`). The plain weakest precondition of a local call claim `a` at `G`, under
its precondition, with its precondition and postcondition read at `G`, is `T.plainAt G a`
(`Theory.plainAt`), and at what is known `T.plain a` (`Theory.plain`); at the triple claim of
codes both have the meanings of the codes (`Theory.plainAt_tripleClaim`,
`Theory.plain_tripleClaim`; with no precondition, `Theory.plainAt_callClaim`,
`Theory.plain_callClaim`).

*Why a known call runs.* At what is known the consistency of the theory,
`T.known c ⊢ T.valid T.known c`, at the claim of a call is, by the dispatch law, the validity of
the claim in the family frozen at what is known, whose licence is that of what is known at the
call claims. That is the statement that the call part of what is known is consistent for the
family frozen at what is known (`Theory.callsClaims_consistent`). The closing of §3 takes any
consistent family (`Claims.Consistent.plain`), so a known call claim gives its plain weakest
precondition at what is known, under its precondition, against `J` alone, with its precondition
and postcondition read at what is known (`Theory.known_plain`; at a precondition and a
postcondition given by equations, `Theory.known_plain_of_eq`; for the triple claim of codes, with
their meanings, `Theory.known_wp_triple`, and with a wand to any postcondition,
`Theory.known_wp_wand_triple`). No second knowledge is constructed: the family's own
knowledge (`Claims.known`) is never formed, and nothing relates the call part of what is known
to it. Consistency is all that the closing uses, and the joint knowledge has it.

*The rules a client uses.* They are stated at the claims of codes, with the meanings of the codes
as preconditions and postconditions, so a client rewrites no reading. Write `c` for the claim
`↑(Code.callClaim E e p)`. Each rule has its form at the triple claim of codes,
`↑(Code.tripleClaim E e p q)`, with the meaning of `p` as its precondition: its name ends in
`_triple` (`Theory.known_wp_triple`, `Theory.known_of_wp_triple`,
`Theory.known_consequence_triple`).

| Rule | Lean |
|---|---|
| `T.known ↑a ⊢ T.plain a`, and `T.known c ⊢ T.wp E e fun v => (p v).pred T.known`, also with a wand to any postcondition: a known call runs at what is known, against `J` | `Theory.known_plain`, `Theory.known_wp`, `Theory.known_wp_wand` |
| `P ⊢ T.known c` if `P` gives `T.wpAt G E e fun v => (p v).pred G` at every generated `G`, which is valid (`Theory.valid_of_wp`), or, by a pure step, the weakest precondition of the reduct relative to `G`, also with the recursive hypothesis | `Theory.known_of_wp`, `Theory.known_intro_pure_step`, `Theory.known_cofix_pure_step` |
| relative to `G`, the claim `G c` about an expression that is not a value gives its own weakest precondition by running itself, also with a wand: the reason for the guard; it runs against every call specification that contains the licence of `G` | `pwp_of_callClaim`, `pwp_of_callClaim_wand`, `gwp_run`, `gwp_run_post` |
| a resource and the known claim of `p` give the known claim of `q` about the same expression at a larger mask, if at every generated knowledge they give the meanings of `q` after a masked update | `Theory.known_consequence` |
| a known claim runs under every `(β', d')` that extends `(L.bound, L.dec T.known)` (`FUpdLe`), against every call specification that contains `J` | `Theory.known_gwp_fupdLe` |
| a weakest precondition under a `(β₀, d)` that `(L.bound, L.dec G)` extends at every generated `G` gives the known claim; one whose calls are calls of `J` or runs of the claims known in `T` (`Theory.knownRuns`) is valid at every generated `G`, and at the bound and decoder of the level gives the known claim, which links the libraries of one theory | `Theory.known_of_fupdLe`, `Theory.Generated.valid_of_fupdLe`, `Theory.known_of_knownRuns` |
| a weakest precondition at what is known relative to what is known is one against `J` alone: what is known closes its licence | `Theory.wp_close` |
| the validity preserves fitting, for every injection, against a `J` that does, when the program parameters fit at a rank `s ≤ succ r` | `callsValidity_preservesFits`, from `Level.claimsAt_atRank` |

The theory of the calls alone is `callsTheory L J`, the theory of the family of one validity
(`Validities.single`, `Model/Formula/Sum.lean`), with its installation and the proof that it
preserves fitting found by instance search (`callsTheory_calls`,
`callsValidity_preservesFitsAll`).

**The stored updates** (`Model/Formula/Updates.lean`) are a library over the formula layer alone,
with no program. A stored update is the claim of a masked update between two masks with a
postcondition: the fragment `updates`, whose operation is the pair of masks (`UpdateOp`) and whose
one child is the postcondition (`storedUpdateClaim`). Its validity (`updatesValidity L`) makes a
stored update valid at `G` when the masked update at the decoder at `G`, between its masks, gives
the reading of its postcondition at `G`; it does not use its injection, and it preserves fitting
with every injection, as a masked update under `.rank (succ r)`, at the decoder at a knowledge
that fits at `succ r`, which fits below it, fits at `succ r` at every mask
(`updatesValidity_preservesFits`, by `fits_fupd`). Its installation is `Updates T`, over the
membership `FragmentIn updates A`: a reducible name of the installation of its validity
(`ValidityIn`), so that instance search finds it where it finds the membership. The masked update
of a level at a knowledge `G` is `L.fupdAt G E₁ E₂ P`, that is `fupd L.bound (L.dec G) E₁ E₂ P`
(`Level.fupdAt`, `Model/Formula/Syntax.lean`). The local claim of the stored update of a code `p`
is `Code.storedUpdateClaim E₁ E₂ p`, its ask is `Code.storedUpdate E₁ E₂ p`, and its rules are
these.

| Rule | Statement | Lean |
|---|---|---|
| dispatch | `T.valid G ↑(storedUpdateClaim E₁ E₂ x) = L.fupdAt G E₁ E₂ (L.eval G x)` | `Theory.valid_storedUpdate` |
| introduction | `P ⊢ T.known ↑(Code.storedUpdateClaim E₁ E₂ p)` if `P ⊢ L.fupdAt G E₁ E₂ (p.pred G)` at every generated `G` | `Theory.storedUpdate_intro` |
| elimination | `T.known ↑(Code.storedUpdateClaim E₁ E₂ p) ⊢ L.fupdAt T.known E₁ E₂ (p.pred T.known)` | `Theory.storedUpdate_elim` |
| at a generated knowledge | `T.known ↑(Code.storedUpdateClaim E₁ E₂ p) ⊢ L.fupdAt G E₁ E₂ (p.pred G)` at every generated `G` | `Theory.Generated.storedUpdate_le_valid` |
| a known claim | `T.known c ⊢ T.known ↑(Code.storedUpdateClaim E E (Code.ofClaim c))` | `Theory.storedUpdate_of_known` |

An update has no step, so there is no guard and no licence: a stored update is eliminated at
what is known, by consistency, and not at a generated knowledge
(`Limits.Model.UpdateLimit.not_storedUpdate_elim_generated`). A stored update is allocated from a
real resource and run, the invariant it allocates opened
(`Tests.Model.Formula.UpdateWorld.allocCell_known`,
`Tests.Model.Formula.UpdateWorld.allocCell_run`), and the two masks are taken in order
(`Limits.Model.UpdateLimit.known_down_run`).

**The total calls** (`ProgramLogic/Formula/TotalCalls.lean`) are the claims of total correctness
about programs, closed by a measure (`ProgramLogic/Knowledge/TotalClaims.lean`), as a library of
claims beside the calls: the fragment `totalCalls Expr Val`, whose operation is a mask, an
expression and a measure, a natural number, with a precondition and the postcondition at each
value (`Code.totalTripleClaim`; with no precondition, `Code.totalCallClaim E e n p`). Its validity
is the measured validity under the bound of the level (`totalCallsValidity`): a total call claim
is valid at `G` when it gives its total weakest precondition at `G` under its precondition if the
total call claims of `G` of smaller measures give theirs. The measure takes the place of the
guard, and there is no licence and no ambient call specification. Where they are installed
(`TotalCalls T Expr`), a known total call claim gives its total weakest precondition at what is
known, by induction on the measure (`Theory.known_total`, `Theory.known_twp_triple`,
`Theory.known_twp`), and a total call claim is known if its total weakest precondition holds at
every generated knowledge at which those of smaller measures run (`Theory.known_of_twp_triple`,
`Theory.known_of_twp`). `docs/total-correctness-calls.md` says what of total correctness against
calls the package has.

### Adding a library of claims

A library of claims is written once, over every signature pair, every level and every theory
where it is installed, and it changes nothing in the shared syntax, reading, knowledge or other
libraries. Its author writes six things. The worked case is a third party's library
(`Tests/Model/Formula/TruthLibrary.lean`): the claims that a formula is true, whose validity is
the reading of the formula, so that a known claim that `p` is true gives `p` at what is known.

```lean
inductive TruthOp : Type x where
  | truth

abbrev truth : Fragment.{x} := ⟨TruthOp, fun _ _ => PUnit⟩

def truthValidity (L : Level S A B GF r) : Validity L truth where
  valid _ G a := L.eval G (a.kids ⟨⟩)

theorem truthValidity_preservesFits (L : Level S A B GF r) (ι : L.Local truth → L.Claim) :
    (truthValidity L).PreservesFits ι :=
  fun _ hG a => L.fits_eval hG (a.kids ⟨⟩)

abbrev Truth {L : Level S A B GF r} (T : Theory L) [FragmentIn truth A] : Prop :=
  ValidityIn T (truthValidity L)

abbrev truthClaim {L : Level S A B GF r} (p : Code L) : L.Local truth := ⟨.truth, fun _ => p.form⟩

abbrev truthCode {L : Level S A B GF r} [FragmentIn truth A] (p : Code L) : Code L :=
  Code.ofClaim (truthClaim p)

theorem truth_intro {R : IProp I B GF} {p : Code L} (h : ∀ G, T.Generated G → R ⊢ p.pred G) :
    R ⊢ T.known (truthClaim p) := ..
theorem truth_elim (p : Code L) : T.known (truthClaim p) ⊢ p.pred T.known := ..
```

1. *A fragment of asks* (`Tests.Model.Formula.TruthLibrary.truth`): an operation type and the
   positions of its
   children. The operation is a type of its own, so that the fragments of two libraries of the
   same shape are distinct and instance search tells them apart; its data are in the universe of
   the carrier.
2. *A validity* (`Tests.Model.Formula.TruthLibrary.truthValidity`): the validity of a local claim
   at a
   knowledge `G`, given the injection. It may read the children at `G` (`L.eval G`), use the
   decoder at `G` (`L.dec G`), take an ambient call specification as a parameter, and name its
   own claims through the injection, as the calls do for their licence.
3. *A proof that the validity preserves fitting*
   (`Tests.Model.Formula.TruthLibrary.truthValidity_preservesFits`): at a knowledge that fits at
   `succ r` the
   validity fits there, for every injection, from `Level.fits_eval` and the fitting of what the
   validity builds.
4. *An installation* (`Tests.Model.Formula.TruthLibrary.Truth`): a reducible name, over the
   membership of the fragment, of the installation of the validity (`ValidityIn`), so that
   instance search finds it where it finds the membership, in the theory of a family of
   validities by `Validities.theory_validityIn`. A validity with parameters that the theory
   determines has a class instead, whose field is the installation and whose parameters are
   output parameters (the call specification of `Calls T J`), so a rule finds them from the
   theory.
5. *The local claim of codes and its ask* (`Tests.Model.Formula.TruthLibrary.truthClaim`,
   `Tests.Model.Formula.TruthLibrary.truthCode`): the local claim keeps the formulas of the codes,
   and its ask,
   by `Code.ofClaim` through the coercion, means the knowledge at the injected claim. The ask
   takes the membership of the fragment only (`FragmentIn`): an installation class there would
   name a theory that nothing determines.
6. *Its rules*, from the local rules of an installed validity (above) and the reading of the
   codes: an introduction at every generated knowledge (`Theory.known_inject_intro`;
   `Tests.Model.Formula.TruthLibrary.truth_intro`) and an elimination at what is known
   (`Theory.known_inject_elim`; `Tests.Model.Formula.TruthLibrary.truth_elim`), stated at the known
   local
   claim of codes, `T.known ↑(truthClaim p)`, with the meanings of the codes. A library also
   gives its dispatch law as a lemma (`Theory.valid_storedUpdate`, `Theory.valid_call`), so that
   no client unfolds its validity.

A definition of a code takes `FragmentIn`, and a theorem takes the installation over the
same membership. A lemma proved over every theory where a library is installed holds at every
theory that installs it: a stored update whose postcondition is a stored update runs both in
turn (`Tests.Model.Formula.ThirdParty.storedUpdate_seq`), at the theory of the stored updates
alone and at the theory of the stored updates with the claims that a formula is true
(`Tests/Model/Formula/ThirdParty.lean`), where the claims of the two libraries nest in both
directions.

**What a world writes.** The final program chooses the slots of its asks and installs one
validity at each. The worked case is the HeapLang world with the calls and the stored updates
(`Tests/ProgramLogic/Formula/MixedWorld.lean`), abridged:

```lean
inductive AskSlot where
  | calls
  | updates

def askParts : AskSlot → Fragment.{1}
  | .calls => calls Exp Val
  | .updates => updates

abbrev asks : Signature.{1} := ⟨AskSlot, askParts⟩

instance : FragmentIn (calls Exp Val) asks := ⟨.calls, rfl⟩

instance : FragmentIn updates asks := ⟨.updates, rfl⟩
  ..                                               -- the ghost state, the level and its nodes
def validity : (i : AskSlot) → Validity level (asks.part i)
  | .calls => callsValidity level ∅
  | .updates => updatesValidity level

def theory : Theory level := ⟨validity⟩

instance : Calls (Expr := Exp) theory ∅ := ⟨⟨rfl⟩⟩

instance : Updates theory := ⟨rfl⟩

instance : theory.PreservesFits where
  validity_preservesFits
    | .calls => callsValidity_preservesFits level ∅ _
    | .updates => updatesValidity_preservesFits level _
```

That is the slot type, two tables (the fragments at the slots, which make the ask signature,
and the validities at the slots, which make the theory), and the instances: the slot of each
fragment, `⟨slot, rfl⟩`, then each installation, `⟨⟨rfl⟩⟩` for a class and `⟨rfl⟩` for a
reducible name, and the proof that the theory
preserves fitting, by cases on the slot. The level comes between the ask signature and the
validities, since the ghost state stores formulas over both signatures. A user writes 26 lines,
19 of them for the claims. The dispatch laws hold by `rfl`, and neither library imports the other
or this world: the stored updates reach no program, and the calls do not know which other slots
exist. The same proof term of the callback of
`Tests/ProgramLogic/Formula/Client.lean`, proved over every theory with the calls installed,
holds at the world of the calls alone and at this one
(`Tests/ProgramLogic/Formula/MixedLink.lean`).

A world whose signatures are sums of signatures of one fragment (`Signature.sum`, written
`S₁ ⊕ₛ S₂`, `Model/Formula/Sum.lean`) writes none of these lines. Instance search finds the slot
of each fragment, each installed algebra and validity, and the fitting of the theory; a class of
installation with an output parameter takes one line; and the level and the theory are named by
the signatures alone, from the algebras and validities that the libraries declare
(`Level.declared`, `Theory.declared`; `Tests/Model/Formula/Sums.lean`). The signature of the
interface is such a world (`Sig`, `HeapLang/Sig/Basic.lean`): a user adds a library of nodes or
of claims as a fragment of a sum, and instance search does the rest (usage guide §9;
`Examples/RecursiveMailbox.lean`).

The integration test (`Tests/ProgramLogic/Formula/Integration.lean`) uses both libraries with
real resources, for the program `let x := ref #0 in (λ _, !x) #()`. Four claims mention each
other across the two libraries: the load of the cell
(`Tests.ProgramLogic.Formula.Integration.load_known`); the call of its reader, proved through the
provisional call of the load (`Tests.ProgramLogic.Formula.Integration.wrapper_known`); the stored
update that yields the claim of the reader, deposited from the cell by allocating its invariant
under the update (`Tests.ProgramLogic.Formula.Integration.wrapperUpdate_known`); and the
allocation, whose postcondition asks that stored update
(`Tests.ProgramLogic.Formula.Integration.allocator_known`). Each is known by introduction at every
generated knowledge, where the one property used of the knowledge is that what is known carries
into it. The program runs at what is known by the two eliminations
(`Tests.ProgramLogic.Formula.Integration.client_wp`), and from every state it is safe and returns
`#0` (`Tests.ProgramLogic.Formula.Integration.client_safe`).

### Writing a contract

Which path a user takes depends on what the stored body needs.

| Need | Path |
|---|---|
| a body that fits at the rank that stores it | the native code `↑P` (`Code.ofProp`), whose rank instance search finds; below the interface, `invP`, `savedProp_alloc_native`, or `Code.native` in a code |
| a body that mentions known claims, or needs a formula | a code written as the proposition it means, `code(…)` (`ProofMode/CodeNotation.lean`), with the handle `inv N p` and the asks `known(…)` in it; below the notation, `Code` and its constructors, `Code.handle`, `Code.inv` |
| an operation the language lacks | a fragment of nodes with its algebra, a part of the nodes of the signature (`Sig.extNodes`; usage guide §9) |
| a kind of claim the libraries lack | a library of claims, a part of the asks of the signature (`Sig.extAsks`; above) |
| ghost state of its own | a `UCMRA` in the base (`Sig.ExtRes`), or a ghost constructor whose elements hold propositions (`Sig.ExtGF`, `GhostIn`; usage guide §9); below the interface, a family of labels of its own, with `invAt` and `Storable` |

Program proofs are written in `S.iProp`, and a client works with codes: it writes no label by
hand. What a code means is found by instance search from its syntax (`Code.Means`,
`Model/Formula/Meaning.lean`), so a rule whose body is the meaning of a code `p` states it as
`P G` under `[p.Means P]`, and its goals show the proposition the user wrote (usage guide §4).

The lock and the task queue are the worked case. The lock is an interface whose resource is a
code (`HeapLang.Lock`, `HeapLang/Lib/Lock.lean`), so that one interface covers a proposition with
a rank, `↑P`, and a resource that mentions what is known. The spin lock writes the body of its
invariant as a code, `code(l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ locked γ ∗ R)`
(`HeapLang.SpinLock.lockInv`, `HeapLang/Lib/SpinLock.lean`), and its specifications take the
meaning of `R` at the knowledge `G` of their weakest precondition. The task queue is an interface
too (`HeapLang.TaskQueue`, `HeapLang/Lib/TaskQueue.lean`): a task is the pair `(f, a)` with the
known claim that the call `f a` runs (`HeapLang.TaskQueue.task`), and a queue stores it as the
code of a task value (`HeapLang.TaskQueue.taskCode`). The queue on a lock keeps a list of such
codes under the lock (`HeapLang.LockedQueue.content`, `HeapLang.LockedQueue.instTaskQueue`), and
the mailbox keeps one (`HeapLang.Mailbox.mailboxInv`, `HeapLang.Mailbox.instTaskQueue`). No label
and no reading proof appears in their contracts.

A library writes a contract once, as a code, and its users work with the meaning.

*A code carries its reading.* The meaning is a field of the code, not an index of its type, so
the constructors compute it: `(Code.native R hR).sep (Code.call a)` means `R ∗ G ↑a` at `G`, by
`rfl`. An index would have to be found by unification, also under the binders of the
quantifiers, where higher-order unification fails. A library states a meaning in the form its
users destructure, and the statement is checked by computation (`Code.stated`). The formula and
the proof that it reads as the meaning are built together: each constructor composes the proofs
of its children by the local laws, so no contract has a reading proof of its own. The contract
of a list of cells is one definition, by `Code.bigSepL`, and its equations hold by `rfl`
(`Tests.ProgramLogic.Formula.CellList.cells`, `Tests.ProgramLogic.Formula.CellList.cells_cons`).
At every knowledge the invariant of a
code opens to its meaning there (`Code.handle_acc`), and a call claim whose postcondition is a
family of codes runs with their meanings at what is known (`Theory.known_wp`,
`Theory.known_wp_wand`); with a resource, it gives the claim about its expression at a larger
mask whose codes follow, by their meanings, from its own and the resource
(`Theory.known_consequence`).

*Fragments and validities are found by instance search.* A library names the fragments it needs
by their membership and their installation (`FragmentIn`, `AlgebraIn`, `ValidityIn`).
`Connectives L El` holds the membership and the installation together; `Calls T J` is a class
of `Prop` over the membership, whose call specification is an output parameter; `Handles L` and
`Updates T` are reducible names of the installation of an algebra and of a validity. So
`p.sep q` finds its
slot and its algebra in whatever world the library is linked, and `Theory.known_plain` finds the
validity of the calls and their call specification in whatever theory. The side condition under
which what is known fits at `succ r` is that the theory preserves fitting
(`Theory.PreservesFits`), an instance of the world; for the calls it asks that the program
parameters fit at a rank up to `succ r` (`ProgramRank`, `RankLe`) and that `J` preserves fitting
(`CallSpec.PreservesFits`), found the same way.

What a library owes for each kind of extension:

| To add | Use | Owe |
|---|---|---|
| a proposition of the rank | a native leaf, `Code.native` | that it fits at the rank |
| a call claim, or a postcondition made of codes | `Code.callClaim`, `Code.call`, where the theory installs `Calls` | nothing |
| a stored masked update | `Code.storedUpdateClaim`, `Code.storedUpdate`, where the theory installs `Updates` | nothing |
| a connective | `Code.sep`, `Code.wand`, …, where the world installs `Connectives` | nothing |
| a quantifier over a type of data | `Code.existsData`, `Code.forallData` | nothing |
| a type constructor to quantify over | a constructor of `TyOps` | the positions of its arguments and its action on types |
| a contract by recursion | a recursion that returns codes, as `Code.bigSepL` | nothing; its equations hold by `rfl` |
| the handle of an invariant | `Code.inv`, where the world installs `Handles` | the meaning of the child, to allocate the invariant |
| an operation of its own | a fragment of nodes, its algebra and `Code.node` (`Formula.Code.and`, `Tests/ProgramLogic/Formula/Link.lean`) | that the algebra fits at `succ r` when the meanings of the children do; a rule of replacement (`Moves`) for its algebra, if its code is to be replaced |
| a kind of claim of its own | a fragment of asks, its validity, its local claim of codes and `Code.ofClaim` (`Tests.Model.Formula.TruthLibrary.truthCode`) | that the validity preserves fitting; its introduction and elimination rules (above) |

*What is not automated.* A contract is written as the proposition it means, `code(…)`, whose
connectives and binders are those of codes (`ProofMode/CodeNotation.lean`); a proposition with a
connective that a code has not, such as `∧` or `▷`, is a native leaf when it has a rank, and is
refused when a code is in it. A native leaf needs a rank in the bound of the level, which instance
search finds (`HasRank`, `RankIn`). That the meaning of a code moves along a polarity is proved by
the rules of its connectives (`Moves`), and not found by instance search. The rules of a library are
stated at the meanings of codes; a raw local claim is read by rewriting with the field `read` of its
codes (for the calls, `Code.eval_callPost_callClaim`). Each level gives its own algebras, and each
world its own tables and its instance that the theory preserves fitting; no table of algebras is
shared by the levels of several ranks. The formulas over a carrier are in the universe of the
carrier, with no lifting, and where unification stops at a maximum of universes they are given by
hand (`Model/Formula/Syntax.lean`). An instance of an installation class names what its other
arguments leave open: at the empty ambient specification a world writes `Calls (Expr := Exp) T ∅`. A
code whose level is implicit is given it, `(L := L)`, where nothing else fixes it. The type codes
put a type of data one universe below the carrier, so a world at the ranks `Nat`
(`Tests/Model/Ranks/Naturals.lean`), a tower in `Type`, gives its own type codes to `Connectives`;
the program logic is at the ordinal ranks. `Code.existsData` and `Code.forallData` quantify over
data in any universe not above that of the level's data; data in a concrete universe above `Type`
equal to the level's are given the universe by hand, `Code.existsData.{1}`.

### What a user gets

An author of a library proves it once, at abstract signatures. The callback of §3 is proved at
every level of rank `0` of a HeapLang world whose node signature has the connectives installed,
and at every theory of it with the calls installed against the empty ambient call specification,
by the local laws alone (`Tests/ProgramLogic/Formula/Client.lean`). Its closed theorem says
that the program is safe from every state, and it mentions no syntax, knowledge or world
(`Tests.ProgramLogic.Formula.Client.exchange_safe`). Linking is instantiation: `Link.lean` builds
a node signature that the author did not know, with a conjunction of a third party, and the
theorem holds there (`Tests.ProgramLogic.Formula.Link.exchange_safe`) as it holds at the world of
the tests; `MixedLink.lean` instantiates it at a theory with a second library of claims, which the
proof never mentions. No theorem relates two worlds.

At the interface the same holds of the verified libraries and their clients (usage guide §8). A
library is proved once, at every signature with the instances it asks: the spin lock at every
signature whose base has its tokens. A client is written against the interface of a library,
`[Q : TaskQueue S]`, as triples at every generated knowledge `G`, under `[S.Generated G]`
(`Examples/TaskQueue/Clients.lean`: `Examples.TaskQueue.Clients.application_spec`,
`Examples.TaskQueue.Clients.pairMain_spec`), and closed from every state at two signatures, each
chosen once with its implementation, the queue on the spin lock and the mailbox
(`Examples.TaskQueue.Closed.application_adequate_queue`,
`Examples.TaskQueue.Closed.application_adequate_mailbox`). What a task owns may include the
handle of the queue, so that a task puts tasks, itself among them, by the coinduction of what is
known (`Examples.TaskQueue.Clients.repeatInc_known`), and two tasks that put each other are known
together (`Examples.TaskQueue.Clients.member_known`). A specification names no rank, label or
cell; it names the knowledge `G` of its weakest precondition, at which it takes and gives the
meanings of its codes and the claims of its tasks.

### Positions and replacement

A claim occurs alone (*positive*), on the left of a wand (*negative*), or on both sides of one
(*mixed*). The rule for each needs no formula: they are rules of any family of claims, against
any ambient call specification `J` (`ProgramLogic/Knowledge/Positions.lean`:
`Claims.known_of_plain`, `Claims.negative_elim`, `Claims.mixed_intro`, `Claims.mixed_elim`), and
a theory with the calls installed has them at its claims. Write `a` for a local call claim and
`c`, `c'` for any claims. `T.plain a` is the plain weakest precondition of `a` at what is known,
against `J` alone, which runs no claim; `Theory.known_plain` is `T.known ↑a ⊢ T.plain a`.

| Position | Introduction | Elimination |
|---|---|---|
| positive, `T.known ↑a` | `P ⊢ T.known ↑a` if `P` gives the validity of `↑a` at every generated knowledge (`Theory.known_intro`), or its plain weakest precondition at every one (at the claim of codes, `Theory.known_of_wp_triple`) | `T.known ↑a ⊢ T.plain a` (`Theory.known_plain`) |
| negative, `T.known ↑a -∗ P` | from `T.plain a -∗ P`, since `T.known ↑a` runs (`Theory.known_plain`) | `(T.known c -∗ P) ⊢ (Q -∗ P)` if `Q ⊢ T.known c`, by the monotonicity of the wand (`Claims.negative_elim` at a family of claims) |
| mixed, `T.known c -∗ T.known c'` | `P ⊢ T.known c -∗ T.known c'` if `P ∗ G c` gives the validity of `c'` at every generated `G`, at any two claims (`Theory.mixed_intro`) | `(T.known c -∗ T.known ↑a) ⊢ (Q -∗ T.plain a)` if `Q ⊢ T.known c` (`Theory.mixed_elim`) |

The test is a wrapper of a callback, whose claim follows from that of the callback both as a
wand between known claims and as a wand between plain weakest preconditions
(`Tests.ProgramLogic.Formula.Positions.wrapper_known`,
`Tests.ProgramLogic.Formula.Positions.wrapper_wp`).

*Replacement* extends these rules from one claim to a whole *predicate of the knowledge*: a
proposition `P G` that mentions claims at the knowledge `G`, such as the meaning of a code. It is a
property of `P` alone and needs no syntax, no rank and no program, so it uses neither foundation
(`Extensions/Model/Knowledge/Polarity.lean`), and its rules at a family of claims are in the
knowledge layer of the program logic (`Extensions/ProgramLogic/Knowledge/Replacement.lean`). It has
to be outside the syntax, too: the syntax is open, and a traversal of the formulas would not know
the operations that a library adds. A *polarity* (`Polarity`) gives the claims in a positive
position and those in a negative one; a claim in a mixed position is in both. `G'` *replaces* `G`
along a polarity (`Polarity.replaces s G G'`, a proposition) when `G c` gives `G' c` at the positive
claims and `G' c` gives `G c` at the negative ones, and `P` *moves along* the polarity (`Moves s P`)
when `P G` gives `P G'` under `□ Polarity.replaces s G G'`, as Iris-Lean's monotone predicates
(`BIMonoPred`) take their premise. The modality lets the rules of `∗` and `-∗` use the replacement
twice and those of `□` and `→` under a modality, and it is affine in every BI, so the rules need no
affinity; a replacement may rest on the persistent hypotheses of a proof. There is one rule per
connective, and the left of a wand moves along the flipped polarity (`Moves.sep`, `Moves.wand`, …).

At a theory a polarity is one of the claims of all its libraries. A library replaces its own claims
and leaves the others: `replaceLocal G H` is `G` with the claims of one fragment replaced by a
family `H` on its local claims, and a predicate that moves goes from `G` to it given bridges at the
local claims of the sign that needs one (`Moves.to_replaceLocal`, `Moves.of_replaceLocal`,
`Extensions/Model/Formula/Replacement.lean`). A polarity of the local claims is a polarity of the
claims through the injection (`Polarity.inject`, `Polarity.inject_pos`, `Polarity.inject_neg`). The
calls replace their claims by their plain weakest preconditions at what is known
(`Extensions/ProgramLogic/Formula/Replacement.lean`): `T.plainKnown` is `T.plain a` at the claim of
a local call claim `a` (`Theory.plainKnown_inject`) and `T.known c` at the claims of the other
libraries (`Theory.plainKnown_of_ne`). A known call runs, so `T.known c` entails `T.plainKnown c` at
every claim (`Theory.known_le_plainKnown`). The converse at a call claim, `T.plain a ⊢ T.known ↑a`,
is a *bridge*. It holds in special cases and fails in general (the limits below), so at each sign
one direction is free and the other needs a bridge. To *withdraw* is to replace what is known by
`T.plainKnown`, and to *deposit* is the converse:

| Predicate | Withdraw | Deposit |
|---|---|---|
| `T.known c` | free | a bridge at `c` |
| `T.known c -∗ R` | a bridge at `c` | free |
| `T.known c -∗ T.known c'` | a bridge at `c` | a bridge at `c'` |

| Rule | Statement |
|---|---|
| `Theory.withdraw` | `P T.known ⊢ P T.plainKnown`, given a bridge at every negative call claim |
| `Theory.deposit` | `P T.plainKnown ⊢ P T.known`, given a bridge at every positive call claim |
| `Theory.withdraw_inject`, `Theory.deposit_inject` | the same along a polarity of the local call claims |
| `Theory.positive`, `Theory.negative` | the same with no bridge, when no call claim has the sign that needs one |
| `Theory.Generated.positive`, `Theory.Generated.negative` | at every theory: with no negative claim, `P` goes from what is known to every generated knowledge; with no positive claim, back |
| `Theory.withdraw_persistent`, `Theory.deposit_persistent`, `Claims.withdraw_persistent`, `Claims.deposit_persistent` | at a theory and at a family of claims: the same with the bridges as a persistent proposition |
| `Theory.replaces_known_plainKnown`, `Theory.replaces_plainKnown_known`, `Claims.replaces_known_plain`, `Claims.replaces_plain_known` | at a theory and at a family of claims: the one knowledge replaces the other exactly where the bridges hold |
| `Polarity.replaces_replaceLocal` | a knowledge with the claims of one fragment replaced by a family replaces it exactly where the family replaces it at the local claims |

In the first table, the eliminations and the introduction of a negative position are cases of
these rules, or of a move between any two knowledges, one replacing the other by entailments
(`Moves.elim`), at one claim or at a wand between two
(`Tests/ProgramLogic/Knowledge/Replacement.lean`).

For codes the rules are the same: the meaning of every constructor unfolds by `rfl` to its
connective (that of `Code.bigSepL` to a `[∗list]`, `Moves.bigSepL`), so they apply to the
meaning `p.pred` itself. A native leaf, and the handle of a code whatever its child, do not
depend on the knowledge and move along every polarity; an ask moves where its claim is positive.

| Constructor | Rule |
|---|---|
| `Code.native`, `Code.inv` | `Moves.const` |
| `Code.ofClaim`, `Code.ask`, `Code.call`, `Code.storedUpdate` | `Moves.claim`; at an injected local claim, `Moves.claim_inject` |
| `Code.pure` | `Moves.pure` |
| `Code.sep`, `Code.wand`, `Code.or` | `Moves.sep`, `Moves.wand`, `Moves.or` |
| `Code.box` | `Moves.intuitionistically` |
| `Code.forall`, `Code.exists`, `Code.forallData`, `Code.existsData` | `Moves.forall`, `Moves.exists` |
| `Code.bigSepL` | `Moves.bigSepL` |
| `Code.stated` | the rules of the stated meaning |
| `Code.node` of another fragment | the rules of the meaning that its algebra gives |

A formula read at two knowledges is moved by rewriting both readings to the meaning (the field
`read` of the code) and moving the meaning. There is no calculus of codes beside this one. A
list of cells has its claims in positive positions only, so it is withdrawn with no bridge and
goes from what is known to every generated knowledge
(`Tests.ProgramLogic.Formula.CellList.withdraw_cells`,
`Tests.ProgramLogic.Formula.CellList.cells_generated`).

Three notions are kept apart: *interpretation* (what a formula reads as), *replacement* (which
knowledge may replace another in a predicate of the knowledge), and *the right to establish a
claim* (`Theory.known_intro`, `Theory.known_of_wp`, `Theory.mixed_intro`). A code is read
whether or not its meaning moves; a move neither proves a predicate nor establishes a claim; and
the bridges are hypotheses. Replacement does not go into the children of an ask: an ask is
replaced as a whole, and the postcondition of a call claim is read at what is known when the
claim runs. A claim returned by a claim is replaced by a second move, after the run
(`Tests/ProgramLogic/Formula/Decorator.lean`, `Tests.ProgramLogic.Formula.Decorator.withdraw_run`).

### The level above, and the calls alone

**The level above** (`Extensions/Model/Formula/Above.lean`). A level `L'` of a higher rank over the
same signatures is above a level `L` at a knowledge `G₀` (`Level.Above L G₀ L'`) when its formulas
of the ranks below `succ r` read as `L` reads them at `G₀`. A level has no theory, so that is all it
asks: then `G₀` fits at `succ r` (`Level.Above.fitsAll`), and the bound and decoder of `L'`, at
every knowledge, extend those of `L` at `G₀` (`Level.Above.fupdLe`). `Level.above L G₀ hG₀ algs`
makes such a level from the algebras `algs` of the node signature at the higher rank, in one line,
at every knowledge `G₀` that fits at `succ r` (`Level.above_above`). What is known in a theory that
preserves fitting is such a knowledge (`Theory.fits_known`), and `Theory.above T algs` is the level
above it (`Theory.above_above`). The level above reads the formulas of the ranks below `succ r` as
`L` reads them at `G₀` and those of the other ranks by `defaultRest` (`Level.above_rest_of_lt`,
`Level.above_rest_of_not_lt`): a formula of a rank below keeps its reading at the knowledge below
(`Tests.ProgramLogic.Formula.NativeLeaves.above_interp_below_call`), and at a rank between the two,
which it does not copy, a native leaf reads as its lift and an ask as `False`
(`Tests.ProgramLogic.Formula.NativeLeaves.above_interp_call`).

A mask is a set of names at every rank, and a name guards its invariants at every rank, so a
claim keeps its mask when it is imported to a level above.

**Importing the calls** (`Extensions/ProgramLogic/Formula/Import.lean`). A local call claim below is
promoted to a call claim above with the same mask and expression, whose postcondition at each
value is the native leaf of its reading at `G₀` (`Level.promoteCall`), so it reads above as it
reads below (`Level.Above.eval_callPost_promoteCall`). At every theory above with the calls
installed, against a `J'` that contains `J`, a weakest precondition at `G₀` against `J`, whose
postcondition is the meanings of a family of codes at `G₀`, gives the known promoted claim of
those codes, at the same mask (`Level.Above.import_plain`). The promoted claim runs above
with the meanings at `G₀` (`Level.Above.known_wp`), and with a wand to any postcondition
(`Level.Above.known_wp_wand`). A known claim of a theory `T` below, with `G₀` what is known in
`T`, is imported when at every generated knowledge above each call of `J` is a call of `J'` or a
run of a claim known above (`Level.Above.import_known`). The
runs of the known claims are the call specification `Theory.knownRuns`, whose calls a known claim
answers (`Theory.knownRuns_spec_of_known`). The guarded first step of the claim below stays a step
above. Neither theory needs to have only the calls. A library with a private invariant is used at
every generated knowledge below and imported once above
(`Tests.ProgramLogic.Formula.ImportReader.main_safe`). A stored program that calls an ambient
operation is imported above with its ambient specification, which is closed at the end
(`Tests.ProgramLogic.Formula.Ambient.call_above`, `Tests.ProgramLogic.Formula.Ambient.main_safe`).
A theory above against the empty specification knows that the implementation of the ambient
operation does what the operation promises, so each ambient call below is a run of a claim known
above and the known claims below are imported against the empty specification from the start
(`Tests.ProgramLogic.Formula.Ambient.twice_known_above`,
`Tests.ProgramLogic.Formula.Ambient.twice_safe`). The import is one-way, and within one rank
there is none (the limits below). The interface has one rank, that of its signature, and no
import: a weakest precondition stored in an invariant is a known claim at that rank (usage
guide §7).

**One fragment alone, and the calls as a family of claims** (`Model/Formula/Single.lean`,
`ProgramLogic/Formula/CallsAlone.lean`). A signature may hold one fragment (`Signature.single`),
and a theory one validity (`Validities.single`, `Model/Formula/Sum.lean`); the theory of the
calls alone is that theory (`callsTheory`), and so is the theory of the stored updates alone
(`Tests/Model/Formula/UpdateWorld.lean`). In a signature with one slot a knowledge on the
claims and a family on the local claims are the same: the restriction along the injection and
the extension along its inverse (`restrictLocal`, `extendLocal`, `Claim.project`) are inverse to
each other (`restrictLocal_extendLocal`, `extendLocal_restrictLocal`). The two maps carry the
validity of the theory to that of its installed validity on the local claims
(`Theory.restrictLocal_valid`, `Validity.onLocal`), so they carry the generated knowledges
(`Theory.generated_restrictLocal`, `Theory.generated_extendLocal`), and what is known restricts to
what that validity knows (`Theory.restrictLocal_known`, by the lattice theorem
`Lattice.known_comp`). For the calls, the local call claims carry a family of claims of §3 whose
decoder, preconditions and postconditions are read at the extension of its knowledge
(`callsView L`); its
validity is that of the calls on the local claims (`callsView_valid`), so what it knows is the
restriction of what the theory knows (`callsView_known`): a library written over a family of
claims runs on the calls alone. It asks for one slot: with a second library the
decoder reads the claims of both, which a family on the call claims does not determine. The
libraries of the interface do not go through the view: a specification is stated at the knowledge
`G` of its weakest precondition, whose claims are those of every library of the signature
(`HeapLang.TaskQueue.put_spec`).

### The limits

- *The weakest precondition at what is known is not a known claim.* A known claim gives it; the
  converse fails, because what is known is consistent and not a fixed point (§3). A known claim
  is valid at every generated knowledge, the one where every claim is `True` included. An
  invariant whose body is the claim of a cell, as an ask, gives at what is known the plain
  weakest precondition of a load from the cell; at the knowledge where every claim is `True` its
  body reads as `True`, and on the empty heap the load is stuck
  (`Limits.ProgramLogic.PlainNotKnown.not_known_of_plain`). For a call claim at the full mask, the
  plain
  weakest precondition at what is known gives the known claim exactly when the known claim is
  provable from nothing, at every level whose asks contain the calls. So it fails for the task
  `(λ _, !#l) #()` with the postcondition `True`, whose β-redex takes a step on every heap, and
  no knowledge equals its own plain weakest preconditions or its own validity in the formula
  world (`Limits.ProgramLogic.PlainNotKnownTask.plain_entails_iff`,
  `Limits.ProgramLogic.PlainNotKnownTask.not_known_of_plain`,
  `Limits.ProgramLogic.PlainNotKnownTask.ne_plain`,
  `Limits.ProgramLogic.PlainNotKnownTask.ne_valid`). The invariant of the cell does give that task
  (`Limits.ProgramLogic.PlainNotKnownTask.readTask_known`). So there is no bridge in general, and
  neither
  negative elimination nor mixed introduction holds from plain weakest preconditions. For the
  same reason, under the bound of the level, the decoder at the knowledge where every claim is
  `True` does not extend the decoder at what is known
  (`Limits.ProgramLogic.NoSameRankImport.not_fupdLe_top`), and the two disagree under every bound
  that contains the rank `0` (`Limits.ProgramLogic.NoSameRankImport.not_decAgree_top`): a closed
  result is
  imported only by a level of a higher rank. A weakest precondition is made of masked updates,
  and an update relative to a proposition `W` that it takes and gives back,
  `W -∗ |==> (W ∗ Q)`, is neither monotone nor antitone in `W`
  (`Limits.Model.WorldUpdate.not_monotone_worldUpd`,
  `Limits.Model.WorldUpdate.not_antitone_worldUpd`), so
  no rule moves a weakest precondition along an order on decoders: the plain one at what is
  known is the known claim when, under the bound of the claims, the decoder at every generated
  knowledge extends the one at what is known and the postconditions follow
  (`Claims.plain_known_of_fupdLe`).
- *A claim is used at what is known, not at a generated knowledge.* A claim of a generated
  knowledge gives nothing, and the elimination of a validity holds at what is known only: a
  stored update of `False` at the full mask is not eliminated at every generated knowledge
  (`Limits.Model.UpdateLimit.not_storedUpdate_elim_generated`, at every theory with the stored
  updates; at the theory of the integration test too, where not every claim of a generated
  knowledge is known, `Tests/ProgramLogic/Formula/Integration.lean`). A stored update
  has no step, so no guard lets a proof apply a stored update of its own knowledge at a generated
  knowledge.
- *No rewriting under an operation that observes a formula.* At every knowledge the formula of a
  code reads as its meaning, so a proof may rewrite a goal by the meaning. It may not replace a
  child, under an operation that observes it, by another formula with the same meaning: two
  formulas that read alike at every knowledge are distinct labels, with distinct tags
  (`Limits.Model.NoRewriteUnderHandle.equal_reading_distinct_tags`,
  `Limits/Model/NoRewriteUnderHandle.lean`). A proof keeps the formula of a handle as
  it was allocated. Likewise a fragment installed at two slots of a signature gives two distinct
  formulas with equal readings, and a handle observes the formula; installed at two slots of the
  asks, it gives two claims, which the knowledge need not identify.
- *One world, two signatures, one theory.* A world fixes its signatures when it is made, and
  nothing moves an allocated invariant from one world of a rank to another; the level above is the
  only relation between worlds. A world fixes its theory: a library is proved over every
  theory where it is installed, and nothing transfers a proof from one theory to another.
>>>

- *Total calls with no call specification.* The total call claims
  (`ProgramLogic/Formula/TotalCalls.lean`) are the claims of total correctness
  (`ProgramLogic/Knowledge/TotalClaims.lean`) as a library of claims: a known one gives its total
  weakest precondition at what is known (`Theory.known_total`), which has no call specification,
  so a total call claim calls no ambient operation and runs no claim of its own measure.

## 6. What to expect from the package

**Size.** About 37,100 lines of Lean 4, with no `sorry` and no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`. The theory is `Model/`, `ProgramLogic/` and `IProp.lean`, about
11,400 lines: this is the critical path, what a reviewer of the theory reads, and
`docs/no-step-index-review-guide.md` gives its order, the length of every file, and what the rest of
the package is. One command, `scripts/check-all.sh` in `no-step-index/`, builds the package under
the linters of Iris-Lean and checks the absence of `sorry` and of axioms for every declaration; it
also checks the layering, that the critical path imports nothing off it and holds nothing the
interface does not rest on, the declarations cited in the documents and the lengths that the review
guide gives. The README lists the main theorems for the reader.

| Part | What it is |
|---|---|
| `Prelude/` | facts about Iris-Lean's types that Iris-Lean does not have, in its namespaces. |
| `Model/` | the logic, the tower, ghost state and invariants, knowledge, and the formula language above the combination, with the stored updates. It has no notion of a program. |
| `IProp.lean`, `ProgramLogic/` | the propositions `iProp B GF`, at the ordinals (`IProp.lean`); the weakest precondition against a call specification, its adequacy and the closing of a call specification (`WeakestPre/`); the guard, claims, their positions and replacement (`Knowledge/`); and the libraries of the call claims and of the total call claims of the formula language, with the import of a lower level (`Formula/`). General in the language. |
| `ProofMode/` | how a statement of the theory is written and proved as Iris writes and proves it: namespaces as masks, the instances of `iinv`, the notation `code(…)`, coinduction as a tactic. No file of the theory imports it. |
| `Extensions/` | results of the theory that no file of `Model/` or `ProgramLogic/` imports and no rule of the interface uses: the monotone case, robust knowledge and strata, polarities and replacement, the floor, the level above and its import, linking. Its directories are those of the theory they extend. |
| `Lib/` | Iris-Lean's first-order ghost state in the base (tokens, ghost variables and maps, monotone numbers) and the heap (`Lib/Heap/`), on which no theorem of `Model/` or `ProgramLogic/` rests. |
| `HeapLang/` | the instance at HeapLang: its state, arrays, laws, tactics and adequacy. |
| `HeapLang/Sig/` | the interface: a signature `Sig` fixes once the ghost state, the nodes and the asks that a development adds and its rank, and the words a user writes are abbreviations at it. |
| `HeapLang/Lib/` | the verified libraries, each proved once at every signature that has what it asks. |
| `Examples/` | the case studies, programs at the interface closed from every state. |
| `Tests/` | the tests, each of one mechanism of a layer, more than a quarter of the lines. |
| `Limits/` | the limits, each a theorem. |

`NoStepIndex/Core.lean` imports every module of the core, the modules outside `Examples/`,
`Tests/` and `Limits/`; it is the entry of the library, and `NoStepIndex.lean` adds the case
studies, the tests and the limits.

**The separation is checked in the model.** Every directory of `Model/` has a foundation, and
the layer check (`scripts/check-layers.py`, rule R6) fails when a module of it reaches the other
one: a module uses stratification if it reaches `Model/Tower/Rank.lean`, and knowledge if it
reaches `Model/Knowledge/Knowledge.lean`.

| Foundation | Directories | Their modules |
|---|---|---|
| neither | `Model/Order/`, `Model/Logic/` | 5, which use neither |
| ranks | `Model/Tower/`, `Model/Ghost/`, `Model/Inv/` | 20, which use ranks alone |
| knowledge | `Model/Knowledge/` | 4, which use knowledge alone |
| both | `Model/Combined/`; the layer above it, `Model/Formula/` | 11, which use both |

A directory of `Extensions/Model/` has the foundation of the directory it extends, and the same
check.

So the theory of knowledge (plain and guarded validity, generation, consistency, the cut) reaches
no rank and no program, and the tower, its ghost state, invariants and masked updates reach no
knowledge; the two meet in `Model/Combined/KnownFits.lean` (§4) and in the formula layer above it
(§5). The program logic uses both. The weakest preconditions, their adequacy and HeapLang
(`ProgramLogic/WeakestPre/`, `HeapLang/`) are over the tower and use no knowledge. The claims
about programs (`ProgramLogic/Knowledge/`) are knowledge
over the weakest preconditions, and so over the tower, as is the library of the call claims
(`ProgramLogic/Formula/`). Adequacy holds from a premise that holds together with the ghost state
of invariants at its start, no cell under the bound registered and every name enabled (`Initial`;
`pwp_adequacy`, `ProgramLogic/WeakestPre/Adequacy.lean`). The decoder is chosen after a basic
update from that premise, so that it may read the ghost names allocated at the start
(`fupd_soundness_of_holds`). The ownership of a valid base is such a premise under every bound
(`initial_ownBase`), and HeapLang from every initial state is the instance (`pwp_adequacy_heap`;
at a signature, `Sig.wp_adequacy`). Ownership through a component (`Model/Logic/Own.lean`) is in
the logic; the tower only says where each component fits.

**What to read.** The critical path is `Model/`, `ProgramLogic/` and `IProp.lean`. On it, the files
that the review guide marks ★ carry the definitions and the main theorems; in the order of the
guide, with what to read in each first (its module docstring names its main statements). The rows
after them are off the path: the interface, one library, one case study of each kind and the limits
show the theory in use.

| File | Read |
|---|---|
| `Model/Logic/Pred.lean` | `Pred`, the logic over a world; `later_holds`: the later is `True` |
| `Model/Tower/World.lean` | the docstring, `Carrier`, `WorldBelow` and `World` |
| `Model/Tower/Fits.lean` | `IProp`, `Fits`; `fits_iff_exists_lift`, `lift_repr`, `Fits.wand`, `Fits.bupd`, `fits_ownM`, `not_fits_of_point` |
| `Model/Ghost/Labels.lean` | `LabelAt`, `dec`, `Stratified`, `DecBelow`, `NativeLabel`, `ReadsNative`; `fits_dec`, `ReadsNative.read_repr`, `storable_of_fits`, `storable_nativeOnlyInterp_iff`, `WithNative.storable_extend_iff` |
| `Model/Ghost/Saved.lean` | `savedProp`, `savedPred`; `savedProp_alloc`, `savedProp_agree`, `savedProp_update`, `savedPred_agree`, `not_fits_savedProp` |
| `Model/Inv/FUpd.lean` | `fupd`; `fupd_intro`, `fupd_trans`, `fupd_frame_right`, `fupd_mask_subset`, `fupd_mono_bound`; with `Bound`, `below`, `RankIn` and `BoundLe` of `Bound.lean` |
| `Model/Inv/Invariants.lean` | `invAt`, `invP`; `invAt_alloc`, `invAt_alloc_self`, `invAt_alloc_dep`, `invAt_alloc_open`, `invAt_acc`, `invP_alloc`, `invP_acc`; with `not_fits_invAt` of `Limits.lean` |
| `Model/Inv/Fits.lean` | `fits_wsat`, `fits_fupd_of_le`, `fits_fupd`; with `not_fits_fupd_top` of `Limits.lean` |
| `Model/Knowledge/Knowledge.lean` | whole, with `Lattice.known_consistent`, `Lattice.known_coind`, `Lattice.same_known` |
| `Model/Knowledge/Cut.lean` | `Lattice.knownAt`; `Lattice.knownAt_consistent`, `Lattice.consistent_iff_exists_knownAt` |
| `Model/Knowledge/BIKnowledge.lean` | `Lattice.known_intro`, `Lattice.known_cofix`, `Lattice.known_cofix_map`, `Lattice.generated_true` |
| `Model/Combined/KnownFits.lean` | whole: `fits_known`, `fits_knownAt`, `same_known_of_fitsAll`, `storable_and_fits_known` |
| `Model/Formula/Syntax.lean` | the layer above (§5): `Form`, `Claim`, `Claim.inject`, `Level`, `Level.eval`; `Level.eval_ofClaim`, `Level.fits_eval`, `Level.reduce`, `Level.interp_native` |
| `Model/Formula/Theory.lean` | `Validity`, `Theory`, `Theory.known`; `Theory.valid_inject`, `Theory.known_consistent`, `Theory.fits_known` |
| `Model/Formula/Code.lean` | `Code`, `Code.read`, `Code.ofForm`, `Code.ofClaim`, `Code.node` |
| `Model/Formula/Meaning.lean` | `Code.ofProp`, `Code.Means`; `Code.Means.pred_eq` |
| `ProgramLogic/WeakestPre/CallSpec.lean` | `CallSpec`, its laws and its order, `CallSpec.triples`, `CallSpec.call` |
| `ProgramLogic/WeakestPre/Step.lean` | `wpStep`, from `wpPre`, and `wpClo`; `wpClo_wcompatible` |
| `ProgramLogic/WeakestPre/WeakestPre.lean` | `gwp`, `pwp`; `gwp_cofix`, `gwp_bind`, `pwp_eq_gfp`, `gwp_bind_guarded`, `pwp_empty_fp`, `gwp_atomic`; with `Lattice.gpaco` and `Lattice.gpaco_cofix` of `Model/Order/GPaco.lean` |
| `ProgramLogic/WeakestPre/Call.lean` | `CallSpec.gwp_call_le`, `CallSpec.pwp_close`, `CallSpec.pwp_close_union`, `CallSpec.pwp_close_family` |
| `ProgramLogic/WeakestPre/Adequacy.lean` | `Adequate`, `pwp_adequacy`: what a closed theorem says |
| `ProgramLogic/Knowledge/Claims.lean` | `Claims`, `Claims.valid`, `Claims.licence`; `Claims.Consistent.pwp_close`, `Claims.known_plain`, `Claims.known_consequence`, `Claims.known_cofix_map`, `Claims.valid_of_fupdLe` |
| `ProgramLogic/Knowledge/AtRank.lean` | `Claims.AtRank`, `Claims.AtRank.fits_known` |
| `ProgramLogic/Formula/Calls.lean` | `calls`, `Code.tripleClaim`, `callsValidity`, `Calls`, `Theory.wp`; `Theory.callsClaims_consistent`, `Theory.known_plain`, `Theory.known_wp_triple`, `Theory.known_of_wp_triple` |
| `HeapLang/Sig/Basic.lean` | `Sig`, `heapSig`, `Sig.level`, `Sig.theory`, `Sig.wp`, `Sig.gwpAt`, `Sig.Generated`: the words of a signature, each with its unfolding |
| `HeapLang/Sig/Invariants.lean` | `Sig.inv`; `Sig.inv_alloc`, `Sig.inv_acc`, `Sig.savedProp_alloc`, `Sig.storedUpdate_elim` |
| `HeapLang/Sig/Adequacy.lean` | `Sig.wp_adequacy`, `Sig.wp_adequacy_pointsTo`, `Sig.twp_total`, `Sig.twpAt_total_pointsTo` |
| `HeapLang/Sig/Claims.lean` | `Sig.tripleClaim`, `Sig.known_le`, `Sig.known_wp_triple`, `Sig.known_intro_pure_step`, `Sig.known_cofix_pure_step`, `Sig.known_cofix_map_pure_step`, `Sig.known_consequence_triple`, `Sig.known_twp`, `Sig.known_of_twp` |
| `HeapLang/Sig/Triple.lean` | the triples; `Sig.triple_intro`, the tactic `wp_start`, `Sig.triple_adequacy` |
| `HeapLang/Lib/Lock.lean`, `SpinLock.lean` | `HeapLang.Lock`, `HeapLang.Lock.newlock_spec`; `HeapLang.SpinLock.lockInv`, `HeapLang.SpinLock.acquire_spec`, `HeapLang.SpinLock.release_spec`, `HeapLang.SpinLock.instLock` |
| `Examples/LockClient.lean` | a client of every lock: `Examples.LockClient.callbackClient_spec`, `Examples.LockClient.callbackClient_adequate` |
| `Examples/Callback.lean` | the callback of §3 at the interface: `Examples.Callback.exchange_known`, `Examples.Callback.demo_adequate` |
| `Examples/EvenOdd.lean` | recursion through the heap: `Examples.EvenOdd.even_known`, `Examples.EvenOdd.parity_adequate`; and total, `Examples.EvenOdd.parity_total_known`, `Examples.EvenOdd.parity_terminates` |
| `Examples/RecursiveMailbox.lean` | a node of the user: `Examples.RecursiveMailbox.mailboxAlgebra`, `Examples.RecursiveMailbox.mailboxCode_means`, `Examples.RecursiveMailbox.mailClient_adequate` |
| every file of `Limits/` | its theorem, a limit of §2 to §5 |

Each foundation alone in the model, and the two together, are the tests of
`Tests/Model/Foundations/`; the callback of §3 on the tower (§4) is
`Tests/ProgramLogic/Knowledge/Callback.lean`.

**What is derived.** The other files of the path are the rules and the lemmas between these, and
the rest of the package builds on the path.

- `Model/Order/GPaco.lean` beyond `Lattice.gpaco`: parameterized coinduction.
- `Model/Knowledge/Measure.lean`: the measure, the closing that the model has.
- `Model/Tower/HasRank.lean`, `FitsFix.lean`: rank inference, and the fixed points that stay at a
  rank.
- `Model/Logic/Own.lean`: components, ownership through a component and under a name;
  `Model/Ghost/Base.lean`, `In.lean`, `Named.lean`: the components of the tower and where each
  fits.
- `Model/Inv/` beyond the files above: the cells (`Cells.lean`), the ghost state of invariants
  and world satisfaction (`WSat.lean`), a larger bound and another decoder (`FUpdLe.lean`), the
  model half of adequacy (`Soundness.lean`), what fits at no rank (`Limits.lean`) and the
  ordinals as ranks (`Ordinals.lean`).
- `ProgramLogic/WeakestPre/` beyond the files above: the program step (`Core.lean`), simulation
  and monotonicity along an extension of the bound and the decoder (`Simulation.lean`), the total
  weakest precondition with its adequacy (`TotalWeakestPre.lean`, `TotalAdequacy.lean`), and what
  of a weakest precondition fits under a rank, with its rank (`Fits.lean`).
  `ProgramLogic/Knowledge/TotalClaims.lean`: claims of total correctness, closed by a measure.
- Off the path, `ProofMode/`: namespaces (`Namespaces.lean`), the proof mode of invariants and of
  the invariant of a code (`Invariants.lean`, `Codes.lean`), the notation `code(…)`
  (`CodeNotation.lean`) and coinduction as a tactic (`Cofix.lean`).
- Off the path, `Extensions/`: why this knowledge, knowledge in strata along a well-founded order
  and the monotone case, where the least and the greatest fixed points are two cuts
  (`Extensions/Model/Knowledge/Robust.lean`, `Strata.lean`, `Monotone.lean`); the floor, which
  characterises fitting (`Extensions/Model/Tower/Floor.lean`); linking with a hidden library
  (`Extensions/ProgramLogic/WeakestPre/Link.lean`); and those of the layer above, below.
- `Lib/`: Iris-Lean's tokens, ghost variables, ghost maps and monotone natural numbers in the base
  (`Lib/Token.lean`, …), and the heap (`Lib/Heap/`).
- `HeapLang/`: the heap laws, arrays, evaluation contexts by instance search, the tactics, and
  adequacy from every initial state; `HeapLang/Sig/` beyond the files above: the standard
  signature (`Standard.lean`), the notation and its printing (`Notation.lean`, `Printing.lean`);
  `HeapLang/Lib/`: the other verified libraries, which the README lists.

**The layer above, to read next** (§5): after `Model/Formula/Syntax.lean`, `Theory.lean`,
`Code.lean` and `ProgramLogic/Formula/Calls.lean`, the stored updates
(`Model/Formula/Updates.lean`), the connectives and the type codes
(`Model/Formula/Connectives.lean`, `Model/Formula/Binders.lean`), the fragment of the handles
(`Model/Formula/Invariants.lean`), the notation `code(…)` (`ProofMode/CodeNotation.lean`), the level
above (`Extensions/Model/Formula/Above.lean`, `Extensions/ProgramLogic/Formula/Import.lean`), one
fragment alone and the calls as a family of claims (`Model/Formula/Single.lean`,
`ProgramLogic/Formula/CallsAlone.lean`), sums of signatures (`Model/Formula/Sum.lean`), the total
calls (`ProgramLogic/Formula/TotalCalls.lean`), and replacement: the polarities
(`Extensions/Model/Knowledge/Polarity.lean`), their rules at a family of claims
(`Extensions/ProgramLogic/Knowledge/Replacement.lean`, with `ProgramLogic/Knowledge/Positions.lean`,
whose rules are the position table of §5) and at the claims of one fragment
(`Extensions/Model/Formula/Replacement.lean`, `Extensions/ProgramLogic/Formula/Replacement.lean`).
Then the worlds of the tests, `Tests/Model/Formula/ThirdParty.lean` and
`Tests/ProgramLogic/Formula/MixedWorld.lean` with `Integration.lean`;
`Tests/ProgramLogic/Formula/NativeLeaves.lean` (the formulas as labels, and the readings of native
leaves), `Client.lean`, `Link.lean` and `MixedLink.lean`.

**What the case studies, the tests and the limits are.** A case study (`Examples/`) is a program
at the interface closed from every state, by the adequacy of a triple, of a weakest precondition
or of a total triple (`Sig.triple_adequacy`, `Sig.wp_adequacy`, `Sig.twp_total`), from clients of
a lock to a task queue whose tasks put tasks (`Examples/TaskQueue/`), such as
`Examples.Callback.demo_adequate`. A test (`Tests/`) tests one mechanism of a layer on its
smallest instance, from theorems about lattices to HeapLang below the interface
(`Tests.ProgramLogic.WeakestPre.HiddenLibrary.main_safe`). A limit (`Limits/`) is a theorem that
a rule fails; the usage guide lists them (§12).

**What you will not find.**

- A step index, anywhere. The `BI` interface of Iris-Lean asks for a later modality, and the
  model interprets it as `True` (`Model/Logic/Pred.lean`): with `▷ P := P` the law
  `later_false_impl_sExists` of the interface would be false. No rule eliminates this later.
  Program proofs get their recursive hypotheses from guarded steps of the program, where
  coinduction plays the part of Löb induction, or from well-founded descent. Iris-Lean is used
  for its resource algebras, the `BI` interface, the proof mode, the definition of a language and
  HeapLang, and not for its model. So nothing that needs a later is here: later credits, the
  step-indexed models of types, guarded fixpoints of propositions (a node of the syntax stands
  there, `Examples/RecursiveMailbox.lean`), the contractiveness of invariants.
- Prophecy variables, so no port of Iris-Lean's `ClairvoyantCoin`.
- Fairness or liveness. The logic proves safety, and termination with the total weakest
  precondition.
- Total correctness against a call specification. The total weakest precondition has none;
  recursion through the heap terminates by total claims closed by a measure
  (`Examples.EvenOdd.parity_terminates`), and `docs/total-correctness-calls.md` gives a design
  of the rest, whose statements are proved.
- An exact solution of `X = V(X)` in general. What is known is consistent,
  `known V ≤ V (known V)`, and it is a fixed point only in special cases: when `V` at it is below
  `V` at every generated knowledge (`Lattice.known_eq_apply`), as for a monotone `V`.
- Knowledge that grows while the program runs. What is known is fixed before the program runs;
  an instance created at run time is ghost state allocated by an update, as the invariant of a
  queue made by `newQueue` is (`HeapLang.LockedQueue.newQueue_spec`).
- A syntax under storage. In a family with native labels, under an interpretation that reads
  them, a rank stores every proposition that fits at it, natively, with no syntax
  (`storable_of_fits`); in a formula world the native leaf is that native label. The formula
  language is one layer above the combination, for the contracts that mention a claim of their
  own rank; the tests of §3 and §4 keep their own families of labels and decoders.
- A fixed list of operations or of kinds of claims. The connectives and the handles of
  invariants are fragments of nodes, the call claims, the total call claims and the stored
  updates are fragments of asks with their validities, and a development adds its own of either
  kind.
- A rule that makes the weakest precondition at what is known a known claim. It is false in
  general (§5).
- The cells of invariants as ghost names. A cell is registered in the ghost state of invariants,
  under world satisfaction (`tagAt_alloc_dep`), not allocated by `ownNamed_alloc`.
- `Moves` by instance search: nothing finds it.
- A test for every statement. No test or case study uses `Claims.Generated.negative`,
  `Claims.replaces_known_plain`, `Claims.replaces_plain_known`, `Formula.Theory.negative`,
  `Formula.Theory.Generated.negative`, `Theory.known_inject_cofix_map`,
  `Theory.known_inject_cofix`, `Claims.tknown_cofix`, `CallSpec.pwp_close_family`,
  `fupd_pure_keep` or `Theory.known_of_knownRuns`, and none moves the code of a handle
  (`Code.inv`, `Moves.const`).

## 7. Glossary

| Term | Meaning |
|---|---|
| rank | the index of a layer of the tower; ghost state of rank `r` holds propositions about the world below `r` |
| world | the resource of the tower, a base and the ghost state at every rank (`World I B GF`); the world below a rank is `WorldBelow r`. Also a choice of the parameters of a development, as in "a formula world" and "the world of the tests"; at the interface a signature makes that choice |
| fits at `r` | observes only the world below `r`; the test for storing a proposition at rank `r` (`Fits`) |
| carrier | the predicates on the world below a rank, `Carrier B GF r`, that is `Pred (WorldBelow B GF r)` (`carrier_eq`), over which the ghost state of the rank is built; in bijection with the propositions that fit at the rank (`lift_repr`, `repr_lift`) |
| floor | the greatest proposition below `P` that fits at a rank, the identity on what fits there; a notion of the model, which characterises fitting and states limits |
| component | an algebra that a library asks the world to contain, through an injection that preserves its laws (`Component`), found by instance search; for ghost state, a constructor of ghost state at every carrier (`GhostIn`) |
| label | what the cell of an invariant or a saved proposition holds: an element of `LabelAt B GF U r`, that is `U (Carrier B GF r)`, for the family of labels `U`; distinct from a cell `(r, i)`, from its name `i` and from a ghost name `γ` |
| family of labels | `U`, the whole type of labels of a rank, chosen by a world: `NativeOnly`, `WithNative U'`, a family of its own, or the formulas `Form S A` |
| native label | the label `native p` of a carrier predicate `p`, in a family that has one for every carrier predicate (`NativeLabel`); an interpretation that reads it as the lift of `p` (`ReadsNative`) stores every proposition that fits (`storable_of_fits`) |
| interpretation | `D : (r : I) → LabelAt B GF U r → IProp I B GF`, the meaning of the labels of every rank; a formula world has `Level.interp` |
| decoder | the function from labels to propositions, `dec D`, for an interpretation `D`: `dec D ⟨r, x⟩ = D r x`; a parameter of world satisfaction and not of the ghost state of invariants |
| stratified | an interpretation in which the meaning of every label of rank `r` fits at `succ r` (`Stratified`) |
| cell | where an invariant is registered, a rank and a name, `(r, i) : IName I`: it holds a label of rank `r`; a word of `Model/Inv/` |
| name | what a mask and a namespace contain (`Name`, a natural number); a name guards its cells at every rank, and opening a cell takes the enabled token of its name |
| mask, namespace | a set of names (`NSet Name`): the enabled tokens that a masked update holds; the names where an invariant may be registered. The full mask is `⊤`, the set of all names (`NSet.univ`), under every bound; an Iris-Lean namespace `N` is the set `↑N` |
| domain | inside `Model/Inv/`: the set of cells over which world satisfaction holds (`wsat S d`); under the bound `β` it is `below β` |
| cells | the ghost state of the invariants of one rank: a cell for every name, over the labels of the rank (`Cells`, `Model/Inv/Cells.lean`) |
| bound, the top | a rank `.rank b` or the top `⊤` (`Bound I`); `below β` is the set of the cells of rank below the bound, every cell under the top. A statement is *under the bound `β`*, as `fupd β d E₁ E₂ P` and `pwp β d J ⊥ E e Φ`; a closed proof is under the top. `RankIn r β`: the bound contains the rank `r`, so invariants of rank `r` are allocated and opened under it; `BoundLe β β'`: what is stated under `β` is used under `β'` |
| fits below `b` | of a decoder: the meaning of every label of a rank below `b` fits at `b` (`DecBelow`); what world satisfaction under the bound `.rank b` asks of its decoder to fit at `b`, and so what a masked update or a weakest precondition under that bound asks to fit (`fits_fupd`, `fits_pwp`) |
| invariant at a label | `invAt N r x`: a cell of rank `r` whose name is in the namespace `N` is registered with the label `x`, and its body is the meaning `D r x` of the label; `invP N P` is the invariant at the native label of `P` |
| extends | `(β', d')` extends `(β, d)` when the bound grows and every masked update under `β` at `d` is one under `β'` at `d'` (`FUpdLe`); the rules that move along it end in `_fupdLe` |
| claim | the index `c : C` of a stored specification, for instance "this value is a task"; in the formula language, a slot of the ask signature with an operation of its fragment and a formula at each position (`Claim`; at a level `L`, `L.Claim`); a claim about a program is a triple, an expression at a mask with a precondition and a postcondition |
| knowledge | a family `G : C → PROP` on the claims: a guess at what the stored claims mean |
| validity | the specification as a map `V` on knowledges, with no law; in the formula language, the validity of the local claims of a fragment at a knowledge, given their injection into the claims (`Validity`) |
| consistent | `G ≤ V G`: every claim of `G` is valid at `G` |
| generated knowledge | a knowledge obtained from `⊤` by `V` and meets (`Lattice.Generated`, `Claims.Generated`, `Theory.Generated`); what a proof of a claim is given |
| what is known | `known V`, the meet of the generated knowledges |
| known claim | a claim of what is known; it is valid at what is known, and a known call claim gives, under its precondition, its plain weakest precondition at what is known; at the interface `known(…)`, and a claim of a knowledge `G`, `known[G](…)` |
| cut | a knowledge `u` below which knowledge is read and validity is kept; `knownAt u V` is what is known at the cut `u`, and `known V` is what is known at the cut `⊤` |
| stratum | a place in a well-founded order, with its own lattice of knowledges; `Lattice.knownStrat` reads the strata below exactly and its own stratum robustly |
| weakest precondition | `gwp`, with coinduction hypotheses, and `pwp`, without, of partial correctness; `twp`, of total correctness; each under a bound and at a decoder, against a call specification |
| call specification | the specification of the operations that a program uses without implementing them: a call at a mask, its precondition and the values it returns, with four laws (`CallSpec`, letter `J`); a step of the weakest precondition is a step of the program or a call of its specification in an evaluation context (`CallSpec.call`); the union `J' ∪ J` has the calls of both, and a closed program is against the empty one |
| program parameters | the state interpretation and the postcondition of forked threads that the program logic takes (`ProgramG`); `ProgramRank` gives a rank at which they fit |
| program, stored program | an expression of the language; a stored program is one that a claim or an invariant holds |
| ambient call specification | what the stored programs of the claims call and their knowledge does not implement; claims are valid against it |
| licence | the call specification "run a claim" at a knowledge `G`: from `G c`, the expression of `c` returns values that satisfy its postcondition (`Claims.licence`, `callsLicence`) |
| relative to `G` | against the licence of `G` joined with the ambient call specification (`Claims.relative`, `callsRelative`) |
| run | use a claim to obtain its weakest precondition (`gwp_run`, `Claims.runOne`) |
| guard | a step of the program or a call of the ambient specification, after which a proof may run the claims of its own knowledge; over a consistent knowledge the weakest precondition that may run them is one against the ambient specification alone (`Claims.Consistent.pwp_close`) |
| closing a call specification | if each call of `J'` takes one step of the weakest precondition against `J` into the weakest precondition against `J' ∪ J`, that weakest precondition is one against `J` (`CallSpec.pwp_close`); the licence of a consistent knowledge is closed in this way |
| weaken | make the mask larger or the postcondition weaker (`gwp_weaken`, `weakenClo`) |
| plain weakest precondition | the weakest precondition of a claim at a knowledge, under its precondition, against the ambient specification alone: it runs no claim (`Claims.plain`, `Theory.plainAt`, `Theory.plain`); at the interface `WP[plain] e @ G ; E {{ Φ }}` |
| weakest precondition of a theory | the weakest preconditions of its level, under the bound of the level at the decoder of a knowledge (`Level.gwpAt`, `Level.twpAt`); where the calls are installed, the one against the call specification of the calls (`Theory.wpAt`); at what is known, `Theory.wp` |
| fragment | a type of operations of the formula language, with the positions of the children of each (`Fragment`, letter `F`); a library contributes it as a fragment of nodes or of asks |
| signature, slot | a family of fragments, one at each slot (`Signature`, `Signature.Slot`); a formula world fixes two, the node signature `S` and the ask signature `A` |
| formula | a label of a formula world: a tree of native leaves, asks and nodes (`Form S A`) |
| native leaf, ask, node | a proposition of the rank stored as it is, the native label of a formula world; a claim of a fragment of the ask signature, read as the knowledge at that claim; an operation of a fragment of the node signature over formulas, read by its algebra |
| local claim | an operation of a fragment with a formula at each position (`L.Local F`, letter `a`), what the library of the fragment sees; `Claim.inject`, a coercion, puts it into the claims |
| algebra | the meaning of the operations of a fragment at a rank, from the formulas of the children and their meanings (`Algebra`) |
| level | at a rank `r`, an algebra for each slot of the node signature and the reading of the formulas of the other ranks, a native leaf as its lift (`Level`); it has no claim |
| local reduction law | a node of an installed fragment reads by its algebra (`Level.reduce`); the one law a library of nodes reasons by |
| reading | what a formula means at a knowledge (`Level.eval`); an ask reads as the knowledge at its claim (`Level.eval_ofClaim`) |
| code, meaning | `Code L`: a formula, its meaning (a predicate of the knowledge, `Code.pred`), and the proof that the formula reads as the meaning at every knowledge (`Code.read`); at a signature `S.Code`, written as the proposition it means, `code(…)`, with the meaning found by instance search, `[p.Means P]` (`Code.Means`) |
| native code | the code of a proposition with a rank in the bound of the level, `↑P` (`Code.ofProp`), which means `P` at every knowledge |
| type code | a type that a quantifier of the connectives ranges over (`Ty Ops`) |
| connectives | the fragment of nodes `connectives El`, with its algebra `connectivesAlgebra El`, installed by `Connectives L El`; its codes `Code.pure`, `Code.sep`, `Code.wand`, `Code.or`, `Code.box` (the intuitionistic modality `□`), `Code.forall`, `Code.exists`, and `Code.bigSepL` derived |
| theory | a validity at each slot of the ask signature (`Theory`): one validity on all the claims (`Theory.valid`), its generated knowledges (`Theory.Generated`) and what is known (`Theory.known`) |
| installed | an algebra is installed at a level when it is the algebra of the level at the slot of its fragment (`AlgebraIn`); a validity is installed in a theory when it is the validity of the theory at the slot of its fragment (`ValidityIn`) |
| dispatch law | at an injected claim the validity of a theory is the installed validity (`Theory.valid_inject`); the one law a library of claims reasons by |
| preserves fitting | of a validity: at every knowledge that fits at the successor of the rank its validity fits there (`Validity.PreservesFits`); of a theory: each of its validities does (`Theory.PreservesFits`), so every generated knowledge fits there (`Theory.fits_generated`); of a call specification: `CallSpec.PreservesFits` |
| library of claims | a fragment of asks with its validity, the proof that it preserves fitting, its installation, its local claim of codes and its ask, and its rules: the calls (`callsValidity`, `Calls`), the total calls (`totalCallsValidity`, `TotalCalls`) and the stored updates (`updatesValidity`, `Updates`) |
| stored update | a claim of a masked update between two masks, with a postcondition (`storedUpdateClaim`); valid at a knowledge when the masked update at its decoder gives the reading of the postcondition |
| level above | a level of a higher rank over the same signatures that reads the formulas of the ranks below as a level reads them at a knowledge (`Level.Above`); `Level.above` and `Theory.above` build one from algebras; an imported claim keeps its mask |
| cofix | coinduction with the goal as a hypothesis (`gwp_cofix`, `Theory.known_cofix`); along a map, coinduction at the image of the family along it (`Theory.known_cofix_map`, `Lattice.image_le_iff`) |
| position | where a claim occurs: alone (positive), left of a wand (negative), on both sides of one (mixed) |
| polarity | the claims in a positive position and those in a negative one of a predicate of the knowledge (`Polarity`) |
| moves along | a predicate of the knowledge moves along a polarity when it is preserved by replacing the knowledge, upward at the positive claims and downward at the negative ones (`Moves`) |
| withdraw, deposit | in a predicate that moves along a polarity, replace what is known by the plain weakest preconditions at what is known, or back, with a bridge at the claims of the sign that needs one (`Claims.withdraw`, `Claims.deposit`; at the call claims of a theory, `Theory.withdraw`, `Theory.deposit`) |
| bridge | from the plain weakest precondition of a call claim at what is known to the known claim, `T.plain a ⊢ T.known ↑a`; it fails in general |
| signature (of the interface) | what a user of HeapLang chooses once (`Sig`, a variable `S`): the ghost state, the nodes and the asks that a development adds, and the rank; its words `S.iProp`, `S.wp`, `S.inv N p`, `S.known` are abbreviations at its level and its theory (`HeapLang/Sig/Basic.lean`) |
| triple | `{{ P }} e @ G ; E {{ v, RET w; Q }}`: a specification at the weakest precondition of every knowledge `G` (`HeapLang/Sig/Triple.lean`); a total triple is written `[{ P }] e [{ … }]` |
| generated knowledge at the interface | `[S.Generated G]`, asked where a rule of claims needs it (`Sig.known_le`, the triples of clients) |
| verified library | a file of `HeapLang/Lib/`, proved once at every signature that has what it asks; its interface is one class (`HeapLang.Lock`, `HeapLang.TaskQueue`) |
| case study | a program at the interface closed from every state by adequacy (`Examples/`, the theorems `…_adequate`) |
| test | a rule on its smallest instance (`Tests/`) |
| limit | a theorem that a rule fails (`Limits/`); usage guide §12 lists them |
| the core | the modules outside `Examples/`, `Tests/` and `Limits/`, imported by `NoStepIndex/Core.lean` |

**Letters.** One letter per kind of object within an area, in the Lean files and here: two kinds
share a letter only across areas that never meet in a statement, and the table gives both.

| Kind | Letter |
|---|---|
| rank; a rank used as a bound; bound | `r s t`; `b b'`; `β β'` |
| world; owned resource; world below a rank | `w w'`; `a`; `u` |
| label at a rank, formula | `x y` |
| label in a cell (`Model/Inv/Cells.lean`); type of labels | `c`; `K` |
| carrier predicate; proposition; frame | `p q`; `P Q`; `R` |
| knowledge; cut | `G G' G₀`; `u` |
| validity | `V W` |
| claim; type of claims | `c c'`; `C` |
| local claim; a map into the claims | `a b`; `ι` |
| family of claims (below the formula layer) | `A` |
| call specification | `J J' J₀` |
| family of configurations; hypotheses of `gwp` | `W`; `r g` |
| set of cells (domain); mask | `S S'`; `E E₁ E₂` |
| decoder; interpretation | `d d'`; `D D'` |
| namespace; cell; name; ghost name | `N`; `k`; `i`; `γ` |
| signatures of the formula layer | `S` (nodes), `A` (asks) |
| signature of the interface | `S` |
| fragment; slot; operation; children | `F`; `i`; `o`; `kids` |
| algebra; family of algebras; level; theory | `alg`; `algs`; `L L'`; `T T'` |
| code | `p q` |
| expression; value; postcondition; of a call | `e`; `v`; `Φ Ψ`; `Q` |
| complete lattice; its elements | `L`; `x y z` |
| polarity | `s t` |

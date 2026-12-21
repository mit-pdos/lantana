# Review notes: the package without step-indexing

The owner's notes from the review of 2026-12-17, on the purpose of the package and on seven of its
files, each followed by its answer and by the place in the tree that gives it. Paths are relative
to `no-step-index/NoStepIndex/`. Two of the files are in another directory than the one where
they were noted, which their sections say. Every file of the package is listed, with what it is
for, in `docs/no-step-index-review-guide.md`.

## The purpose

> The purpose of this prototype is to present a clean and ideal formalization of the core theory,
> so that other projects can quickly learn and adapt the core theory. To minimize the overhead of
> studying the theory, the critical path (the two main directories, `Model` and `ProgramLogic`)
> should only hold the essential theory. Any file containing examples or applications should go
> outside of the critical path (for example, `Examples` and `HeapLang`).

`Model/` and `ProgramLogic/` hold the essential theory and nothing else. Four directories are off
the critical path: `Prelude/`, the facts about Iris-Lean's types that Iris-Lean lacks; `Lib/`, the
heap and the stored masked updates, libraries on the theory; `HeapLang/`, the instance at
Iris-Lean's HeapLang; and `Examples/`. No module of `Model/` or `ProgramLogic/` imports a module
of `Lib/`, `HeapLang/` or `Examples/`, which `scripts/check-layers.py` checks. The flat world and
the naturals as ranks, noted below, are among the examples.

## `Model/Knowledge/Polarity.lean`

Noted in `Model/Logic/`. The file is in `Model/Knowledge/`, as its predicates are predicates of a
knowledge.

> What is this file used for?

It is the calculus by which a proof replaces the knowledge inside a proposition, such as the
meaning of a code. A predicate of the knowledge moves along a polarity (`Moves`) when a
replacement along it preserves it, and each connective has a rule. Its uses are withdraw and
deposit, which exchange what is known and the plain weakest preconditions inside a proposition
(`ProgramLogic/Knowledge/Replacement.lean`, `ProgramLogic/Formula/Replacement.lean`).

> Why is `Rel` named as `Rel`? Is there a better name?

The relation is `Polarity.replaces`: `s.replaces G G'` says that `G'` replaces `G` along `s`, so
that `G c` gives `G' c` at a positive claim and `G' c` gives `G c` at a negative one.

> In `Rel`, why does `Q` have a persistence modality (`□ Q`)? Can we remove it?

There is no `Q`. A replacement is a proposition of the logic, and a predicate `P` moves along `s`
when `□ s.replaces G G' ∗ P G ⊢ P G'`, so what `Q` stood for is whatever proves the replacement.
The `□` is on the replacement and is needed there: the rules of `∗` and `-∗` use the replacement
twice, and those of `□` and `→` use it under a modality.

## `Model/Inv/NSet.lean`

> Can we reuse what Iris-Lean developed? I believe they have a similar library. Or is there a
> reason to develop our own library?

The type is the package's own, and its notation, its lemmas and freshness are Iris-Lean's.
Iris-Lean's sets hold positives (`CoPset`) or are finite, while a name here is of any type (in the
tower a rank and a local name) and a set is any predicate, such as the names below a rank. `NSet`
is an instance of Iris-Lean's interface of sets (`LawfulSet`), so masks and domains are written
`N ⊆ E`, `E \ N`, `S ## T` and `k ∈ S` and are reasoned about by its lemmas, and freshness is
Iris-Lean's `PredInfinite`. The file adds the set of all names (`NSet.univ`) and the facts that
the interface lacks.

## `Model/Inv/WSat.lean`

> Why do we need the `S : NSet Nm` parameter for `wsat`? Iris's `wsat` doesn't have that, if I
> remember correctly.

The domain lets one registry serve every rank. Over the names below a rank, at a decoder that fits
below it, world satisfaction fits at that rank (`fits_wsat`, `Model/InvTower/Below.lean`), and so
do the masked updates over those names: that is what lets a weakest precondition be stored in an
invariant. Iris's world satisfaction is the case of all names (`NSet.univ`), at which the callback
on the flat world runs (`Examples/ProgramLogic/Foundations/CallbackFlat.lean`). Linking uses the
domain too: the invariant names of a library are added to it (`CallSpec.pwp_link`).

## `Model/Inv/FUpdLe.lean`

> Again, do we really need `S`? If we can remove it, this file's `S`-related parts can be removed
> (we probably still need the `d`-related parts).

The domain is what lets the decoder change. A domain and a decoder extend another pair when the
domain is larger and the decoders agree on the labels that the smaller domain admits
(`FUpdLe.of_subset_decAgree`); on the labels admitted only by the added names the larger decoder
is free. With the decoder alone the two would have to agree on every label, and the step from the
names below a rank to those below a larger one could not be stated (`fupdLe_below_dec`,
`Model/InvTower/FUpdLe.lean`). The import of a library verified at a lower rank rests on that step
(`ProgramLogic/Formula/Import.lean`).

## `Examples/Model/Inv/Flat.lean`

Noted in `Model/Inv/`.

> Question: `FlatProp` needs `FlatWorld B K` to be a `UORA`, but I don't see `FlatWorld`, `Cells`,
> or `Cell` declared as instances of `UORA` or `ORA`. Is this automatically inferred?

Yes. The three are abbreviations: `FlatWorld B K` of `B × Cells K`, `Cells K` of `Nat → Cell K`,
and `Cell K` of a product of options of Iris-Lean's `Csum`, `Excl` and `Agree`. Instance search
sees through an abbreviation, so it finds Iris-Lean's instances for products, functions and
options. The one instance that is declared, `Cells.instUCMRA`, is the inferred one at a high
priority, a shortcut for instance search.

> This file looks like a nice small example, but it's going to be subsumed by the full stratified
> semantic model, right? In that case, we should remove this file from the core path, and place it
> somewhere like examples. The core path should contain the files that are really the core of the
> theory, and not contain demonstrative examples or applications. Examples go to examples
> directory, applications go to their own directory (such as a HeapLang instance).

It is an example and is with the examples; no module of the core imports it. The model of the core
is the tower (`Model/InvTower/`). The flat world is a second model of the registry, with no rank,
which shows that knowledge needs none: the callback of
`Examples/ProgramLogic/Foundations/CallbackFlat.lean` runs on it, and
`Examples/Model/Limits/FlatDecoder.lean` states the limit that stratification removes.

## `Model/Tower/Rank.lean`

> The `Rank Nat` instance should be removed, at least from the critical path. It's subsumed by the
> Ordinal instance.

The file holds the class and its instance at the ordinals. The naturals as ranks are an example,
`Examples/Model/Ranks/Naturals.lean`, for the examples that need no limit rank.

## `Model/Tower/World.lean`

> What is `ghost` for? Is it the construction we'll use throughout, or just an example? If just an
> example, we should move it out of the critical path. If it's the generic construction, why do we
> have the base `B` in the first place?

`World.ghost` is used throughout, and it is one half of the generic construction; the base is the
other. A world is a base and ghost state at every rank. `World.base` and `World.ghost` embed the
two, and every world is the composition of one of each (`World.base_op_ghost`). All ownership in
the tower is ownership of one of three worlds:

| World | What is owned | Owned by | For example |
|---|---|---|---|
| `World.base b` | a resource of the base | `ownBase` | a points-to of the heap |
| `World.point r a` | ghost state of one rank | `ownIn` | the tag of an invariant, a saved proposition |
| `World.ghost f` | ghost state at every rank | `ownGhostIn` | the enabled names of a mask |

A point is `World.ghost` at a family that is the unit except at one rank. A library owns a family
of its own algebra, which is a component of the ghost state (`World.ghostIn`,
`Model/Ghost/In.lean`); the registry owns the enabled names of a mask so
(`Model/InvTower/Registry.lean`).

The base is there for the storage test. It lies below every rank, the least included, so owning it
fits at every rank (`fits_ownBase`), while ghost state of rank `r` fits only above `r`
(`not_fits_ownIn`). The base therefore holds the state that no stored proposition mentions, such
as the heap. With no base the heap would be ghost state of the least rank, a points-to would fit
only above that rank, and what fits at the least rank would be constant on valid worlds.

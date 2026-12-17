# Two foundations, and how they combine

*What the prototype `no-step-index/` is built on, where the two ideas meet, and what to expect
from the code.*

The prototype is a higher-order concurrent separation logic with invariants, higher-order ghost
state and a program logic, built **with no step index and no later modality**: the later that
the `BI` interface asks for is `True` (§6). It rests on two ideas that do not depend on each
other.

| | The question it answers | The idea | Where |
|---|---|---|---|
| **Stratification** | *Where* does a stored proposition live? | Ghost state of rank `r` holds propositions about the world below `r`. | `Model/Tower/`, `Model/Ghost/` |
| **Consistent knowledge** | *What* does a proposition mean that refers to itself? | Do not solve the equation. Keep what is justified at every knowledge that the equation can produce. | `Model/Knowledge/` |

They meet in one short theorem (§4). Sections 2 to 4 explain the two ideas and their
combination. Section 5 is one layer above the combination: an open formula language for the
contracts of a rank, which libraries verified apart share and extend with operations and with
kinds of claims of their own. Section 6 says what to
expect from the code and which files matter, and §7 is a glossary.

This document gives the intuitions, the key definitions and the statements. The proofs about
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
"This cell holds code that, when run, opens this cell and stores itself there" is an equation
`X = V(X)` on the meaning `X` of what the cell holds. The equation is not monotone: the content
of the cell is *assumed* when the cell is opened and *owed* when it is closed, so `X` occurs on
both sides of an implication. Knaster–Tarski does not apply, and in general there is no
solution.

Step-indexed logics such as Iris treat both with one device, the later modality `▷`: storage is
solved up to a step, and so is every self-reference. The price is paid at every use. What comes
out of an invariant is under a later, and a program step is needed to remove it.

The prototype separates the two problems and answers each directly.

## 2. The first foundation: stratification

**The idea.** Give every piece of higher-order ghost state a *rank*, and let ghost state of rank
`r` store only propositions about the world *below* `r`. Nothing is circular then: the world is
built by recursion on the rank.

### The key concepts

**The world is a tower** (`Model/Tower/World.lean`).

```lean
World I B GF  =  B × ((r : I) → GF (Carrier B GF r))
```

    rank 2    GF (predicates on: base, rank 0, rank 1)
    rank 1    GF (predicates on: base, rank 0)
    rank 0    GF (predicates on: base)
    base      B

- `I` is the type of ranks (`Rank I`): a linear order with `max`, in the order classes of core
  Lean, that is well-founded and has a successor above every rank and a least rank. The naturals
  and the ordinals are instances.
- `B` is the *base*: first-order state such as the heap. It contains no proposition.
- `GF` is any constructor of ghost state (invariants, saved propositions, a product of several).
  At each rank `r` it is applied to `Carrier B GF r`, the predicates on the world below `r`.
  `GF` needs no law: it is only applied, and no equation is solved.

**There is one type of propositions**, `IProp I B GF`: the predicates on the whole world. A
proposition does not carry a rank in its type, so the connectives and the proof mode of
Iris-Lean work as usual.

**Fitting is the test for storage** (`Model/Tower/Fits.lean`).

```lean
def Fits (r : I) (P : IProp I B GF) : Prop :=
  ∀ w w', ✓ w → ✓ w' → proj r w = proj r w' → P.holds w → P.holds w'
```

`P` *fits at* `r` when it cannot tell apart two worlds that agree below `r`. The propositions
that fit at `r` are exactly what ghost state of rank `r` can hold (`fits_iff_exists_lift`,
`lift_repr`). So storage is **exact**: what is read back is the proposition that was stored,
itself, with no later. Fitting is closed under the connectives, the basic update and the big
separating conjunctions (`Fits.sep`, `Fits.wand`, `Fits.forall`, `Fits.bupd`, …), and it is
monotone in the rank (`Fits.mono`).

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
`succ r`. The successor matters: a label of rank `r` may speak of the ghost state of rank `r`
itself, one rank more than what fits at `r`. A rank stores the image of `D` at it:
`Storable D r P` says that `D` reads some label `x` of rank `r` as `P`, `D r x = P`
(`storable_label`), and under a stratified interpretation what is stored at `r` fits at `succ r`
(`fits_of_storable`).

### What it gives alone: ghost state

Ghost state is general: saved propositions and invariants are two libraries of it, and neither
is built into the world. The example to read is `Examples/Model/Foundations/Storage.lean` (122
lines).

**Ownership** (`Model/Logic/Own.lean`, `Model/Ghost/`). A library does not choose the algebra of
the world. It asks that its own algebra `A` be a *component* of an algebra `M` of the world
(`Component A M`): an injection that preserves composition and the unit, preserves and reflects
validity, reflects the order, and preserves updates and the elements that are their own core.
An algebra is a component of itself and of a product that has it on either side, and a component
of a component is one. `ownOf c a` owns the element `a` of a component `c`, and `ownNamed c γ a`
owns `a` under a ghost name `γ`, in a component of finite maps of names. Their laws are proved
once, in the logic, for every component; they do not use the tower. Updates are stated for the
validity of the model, which has no step index (`UpdateV`); a frame-preserving update of Iris-Lean
is one (`UpdateV.of_update`).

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
| `UpdateV a P → ownOf c a ⊢ \|==> ∃ a', ⌜P a'⌝ ∧ ownOf c a'` | `ownOf_updateV` |
| `(∀ γ, ✓ f γ) → ⊢ \|==> ∃ γ, ownNamed c γ (f γ)`: the element may depend on the fresh name | `ownNamed_alloc` |
| ownership in the base fits at every rank | `fits_ownBaseIn`, `fits_ownBaseNamed` |
| `s < r → Fits r (ownIn s a)`, and `✓ a → ¬ a ≼ₒ unit → ¬ Fits r (ownIn r a)` | `fits_ownIn`, `not_fits_ownIn` |
| `s < r → Fits r (own s γ a)`, and `✓ a → ¬ Fits r (own r γ a)` | `fits_own`, `not_fits_own` |

**What a rank stores.** A library that stores propositions applies its constructor to labels
(`Over U F`), and a rank stores the image of the interpretation at it (`Storable`). Native
storage is a capability of a family. `NativeLabel U` gives a *native label* `native p` for every
raw predicate `p`, and `ReadsNative D` says that `D` reads it as the lift of `p`. With both,
every proposition that fits at `r` is stored at `r`, by the native label of its representative
(`ReadsNative.read_repr`, `storable_of_fits`). Without them nothing is promised: a family with no
label has a stratified interpretation and stores nothing, not even `True`
(`Foundations.Storage.not_storable_emptyInterp`). The families of the package:

| Family | Its labels | What a rank stores | Where |
|---|---|---|---|
| `NativeOnly` | a raw predicate, the native label | exactly what fits at it (`storable_nativeOnlyInterp_iff`) | the worlds whose bodies are native only |
| `WithNative U'` | a native label or a label of `U'`, read by `WithNative.extend D` | what fits at it and the meanings of the labels of `U'` (`WithNative.storable_extend_iff`) | the callback tower (§4), where a body is stored both ways |
| a family of its own, with no native label (`Foundations.Storage.SelfU`, `Foundations.StoredUpdate.SlotU`, `Knowledge.StoredTask.CellU`, `Modules.Mailbox.SlotU`) | its own data | the image of its interpretation | foundational examples, independent libraries of ghost state, backends |
| the formulas of §5, `Form S A` | the formulas; the native leaf is the native label | the readings of the formulas, every proposition that fits among them | the standard world of contracts |

**Saved propositions** (`Model/Ghost/Saved.lean`). `savedProp D r γ P` says that the ghost name
`γ` of rank `r` holds a label `c` that `D` reads as `P`, `D r c = P`. Agreement is equality, and
allocation is a basic update, with no invariant, no mask and no hypothesis on the interpretation.

| Rule | Lean |
|---|---|
| `savedProp D r γ P ∗ savedProp D r γ Q ⊢ ⌜P = Q⌝` | `savedProp_agree` |
| `Storable D r P → ⊢ \|==> ∃ γ, savedProp D r γ P`; the same with the rank of `P` found by instance search, for a family with native labels and an interpretation that reads them | `savedProp_alloc`, `savedProp_alloc_native` |
| `r < r' → Fits r' (savedProp D r γ P)`, and `Storable D r P → ¬ Fits r (savedProp D r γ P)` | `fits_savedProp`, `not_fits_savedProp` |

**Invariants** (`Model/Inv/`, `Model/InvTower/`). World satisfaction, the masked update and the
handle of an invariant are defined over an interface of ghost state, the registry
(`Model/Inv/Registry.lean`). The tower is one model of it, for any world that has the ghost state
of invariants as a component (`InvIn GF U`), and the flat world of §3 is another. The registry
stores labels as raw data; the decoder is a parameter of world satisfaction and never of the
registry, so a decoder can be defined afterwards, by a fixed point that mentions the registry. World
satisfaction splits along a disjoint union of domains (`wsat_union`, from the registry law
`Registry.pend_union`). The rules are proved once over the registry, at any decoder: opening
gives the body itself and closing takes it (`inv_acc`), and allocation may use the handle of the
invariant itself (`inv_alloc_self`, `Model/Inv/Invariants.lean`). An invariant may also be
allocated open: the handle at once, at the mask without its namespace, and the body only when it
is closed (`inv_alloc_open`; in the tower `invAt_alloc_open`). The label may also depend on the
fresh name (`inv_alloc_dep`, `inv_alloc_open_dep`; in the tower `invAt_alloc_dep`,
`invAt_alloc_open_dep`), so that the body stores an update at the mask without that name: an
object created at run time whose invariant opens every invariant but its own
(`Basics.HeapLangBasic.stored_update_run`). Opening one invariant and two nested, over any
registry, is shown in `Examples/Model/Inv/Opening.lean`. In the tower an invariant is an
invariant at a label (`Model/InvTower/Invariants.lean`): `invAt N r x` says that some name of
rank `r` in the namespace `N` is registered with the label `x` (`invAt_name`), and its body is
`D r x` for the interpretation `D` of the world satisfaction it is opened against. Its rules hold
at every family and every interpretation. A family that has native labels has a second form of
it, `invP N P`, the invariant at the native label of a body `P` whose rank instance search finds.
In `WithNative U'` the invariant at a label `a` of `U'` is `invAt N r (.inr a)`, whose body is its
meaning `D' r a` under `WithNative.extend D'` (`WithNative.extend_inr`). World satisfaction
over `below b`, the names of rank below `b`, reads the labels of those ranks only, so it asks of
its decoder `d` that it *fit below* `b`: the meaning of every label of a rank below `b` fits at
`b` (`DecBelow d b`, `Model/InvTower/Below.lean`). A stratified interpretation fits below every
rank (`DecBelow.of_stratified`), and `dec D` fits below `b` when the labels of the ranks below
`b` mean propositions that fit at `b` (`DecBelow.dec_of_fits`; for `WithNative.extend D'`, when
the labels of `U'` do, `DecBelow.extend_of_fits`), as a decoder that reads a knowledge does at a
knowledge that fits at `b`.

| Rule | Lean |
|---|---|
| `D r x ⊢ fupd S (dec D) E E (invAt N r x)` and `(invAt N r x -∗ D r x) ⊢ fupd S (dec D) E E (invAt N r x)`, for an infinite namespace `N` whose names of rank `r` are in the domain `S`: allocation from the body, and from a body that may use its own handle | `invAt_alloc`, `invAt_alloc_self` |
| opening `invAt N r x` gives the body `D r x` itself, and closing it takes the body; at every family and every interpretation `D` | `invAt_acc` |
| `P ⊢ fupd S (dec D) E E (invP N P)`, and opening `invP N P` gives `P`; for a family with native labels (`NativeLabel U`) and an interpretation that reads them (`ReadsNative D`) | `invP_alloc`, `invP_acc` |
| over `below b`: world satisfaction at a decoder that fits below `b` fits at `b`, and so does a masked update whose masks are below `b` and whose postcondition fits at `b` | `fits_wsat`, `fits_fupd` |

So a masked update over `below b`, and a weakest precondition built from such updates, can be
stored in an invariant at `b` or above. Pure facts under masked updates combine by cases on
whether they hold, with no hypothesis on the model (`fupd_pure_forall`, `fupd_pure_keep`,
`Model/Inv/FUpd.lean`).

**The limit.** Higher-order ghost state is predicative. Owning a valid element of the ghost state
of rank `r` that is not below the unit does not fit at `r` (`not_fits_ownIn`), nor does a saved
proposition of rank `r` (`not_fits_savedProp`), nor the handle of an invariant at a label of rank
`r` (`not_fits_invAt`). The argument is the same each time (`not_fits_of_point`): the
proposition holds at a world that has ghost state at rank `r` only, and not at the unit world,
and the two agree below `r`. Ghost state of rank `r` holds a proposition about the ghost state of
rank `r` only by a label that is not native, whose meaning the interpretation defines: a label of
rank `r` saves a proposition about the cell that saves it
(`Foundations.Storage.exists_savedProp_self`), which does not fit at `r`, so no native label holds
it (`Foundations.Storage.not_fits_selfInterp`).

**The floor.** `floor r P` is the greatest proposition below `P` that fits at `r`
(`Model/Tower/Floor.lean`: `fits_floor`, `floor_elim`, `floor_intro`), the identity on what fits
at `r` (`floor_of_fits`, `fits_iff_floor_eq`). It is a notion of the model, not an operation of
proofs: it characterises fitting and states limits sharply (`floor_invAt`: the floor at `r` of
the handle of an invariant at a label of rank `r` is `False`). No decoder needs it: a decoder is
asked to fit only below the rank in question (`DecBelow`), which one that reads a knowledge does
at the knowledges that fit.

### Rank inference

A rank is rarely written. `HasRank P r` (`Model/Tower/HasRank.lean`) says that `P` fits at `r`,
and instance search finds `r` from the shape of `P`: the least rank for a pure fact and a
points-to, the maximum for a binary connective, the rank of the body for a quantifier, `succ s`
for ghost state of rank `s`, and `succ r` for the handle of an invariant at a label of rank `r`.
The rank found is an upper bound, and `invP N P` is the invariant at the rank found, so a handle
that two proofs share states its rank at its definition. `RankLe a b` proves `a ≤ b` by instance
search, and `MaskBelow E a` that the mask `E` is below `a`, for `below a`, the empty mask,
differences and unions (`Model/InvTower/Below.lean`). Then a masked update and a weakest
precondition over `below a` get a rank too (`HasRank.fupd`, `HasRank.pwp`, `HasRank.twp`), at a
decoder that fits below `a` (`DecBelow`, found for a stratified interpretation), given the rank of
the program parameters (`ProgramRank`; for HeapLang the least rank, `heapLangProgramRank`) and,
for `pwp`, a call specification that preserves fitting at the rank found (`CallSpec.PreservesFits`;
the empty one does, and so does a union of two that do). A rank is written by hand for a body whose
rank depends on a bound variable, for a proposition defined by `def` (an instance of its own),
for an invariant at a label and a saved proposition, whose rank is an argument (`invAt N r x`,
`savedProp D r γ P`), for a mask not built as above (a local `MaskBelow`), and for a decoder that
fits below `a` only at some knowledges (a local `DecBelow`). The tests are
`Examples/Model/Ranks/RankInference.lean` and `Examples/ProgramLogic/Basics/Nested.lean`.

### What it cannot do

Stratification says where a meaning lives. It does not produce one. `Stratified D` is a
condition on an interpretation `D` that somebody has to define. When the meaning of a label of
rank `r` must mention the meanings of the labels of rank `r` (the cell that holds code that opens
the cell), defining `D` means solving an equation at one rank, and recursion on the rank is of no
help, because nothing gets smaller. Native storage refuses the self-reference outright: the
handle of an invariant does not fit at the rank of its native body (`not_fits_invAt`).

## 3. The second foundation: consistent knowledge

**The idea.** Call a guess at the meaning of all the stored claims a *knowledge*. Write the
specification as a function `V` on knowledges: `V G` is what is *valid* when the stored claims
are read by `G`. We would like `G = V G`. Do not solve it. Keep the claims that are justified
**whatever the knowledge turns out to be**, among the knowledges that `V` itself can produce.

This is order theory. It needs no rank, no logic and no program.

### The key concepts

All of it is in `Model/Knowledge/Knowledge.lean` (127 lines). Take a complete lattice `L` of
knowledges (in the logic, the families `C → PROP` over a type `C` of *claims*) and **any** map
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
claims (`Lattice.known_cofix_map`).

**The reading to keep in mind: a proof of a claim is parametric in the knowledge.** It is given
an arbitrary generated knowledge `G` and must justify the claim there. It may treat a stored
claim `G c` as an opaque resource: keep it, move it, put it back. It may use every property that
`V` and meets preserve. It may not assume that `G c` *does* anything, because `⊤` is generated,
and at `⊤` every claim is `True`.

**A small example** (`Examples/Model/Foundations/TwoClaims.lean`). There are two claims: `a` is
always valid, and `b` is valid exactly when the knowledge does not contain `b`. No knowledge is
equal to its own validity, since `b` would be in it exactly when it is not. The generated
knowledges are `{a, b}` and `{a}`, so what is known is `{a}`. The sound claim is kept and the
paradoxical one is dropped, and no equation was solved.

**A cut generalizes it.** `knownAt u V` is what is known when the world is closed at a knowledge
`u`, the *cut* (`Model/Knowledge/Cut.lean`); `known V` is the cut `⊤`. The consistent
knowledges are exactly the knowledges at the cuts (`Lattice.consistent_iff_exists_knownAt`). The
classical solutions are cases of it: for a monotone `V` what is known is the greatest fixed point
(`Lattice.known_generated_eq_gfp`) and the least fixed point is the knowledge at the cut at
itself (`Lattice.knownAt_lfp`). The monotone case is a small library
(`Model/Knowledge/Monotone.lean`), and nothing else needs it. What is known, its rules in a logic
and the claims about code below are at the cut `⊤`.

**Why this knowledge and not another.** Consistency alone does not select a knowledge: two
consistent knowledges may have no consistent upper bound, so there is no greatest one to take
(`Lattice.exists_consistent_no_upper_bound`). `Model/Knowledge/Robust.lean` characterizes the
choice made here: `known V` is the greatest knowledge that stays valid at every generated
knowledge above it, and quantifying over any other class that is closed under `V` and meets
knows no more (`Lattice.knownAmong_generated`, `Lattice.knownAmong_le_known`). This justifies
the definition. It also gives meanings in levels along a well-founded order, each level reading
the levels below exactly and itself robustly (`Lattice.knownStrat`, `Model/Knowledge/Strata.lean`;
the test is `Knowledge.Strata.upper_zero`).

### The guard: how a known claim becomes a weakest precondition

A proof of a claim is parametric in the knowledge, so it cannot use what a stored claim says.
For claims about code this would mean that stored code is moved around and never run. The
program logic lifts the restriction with one device, a *guard*: after a step, a proof may call
the claims of the knowledge that it is proved against.

The judgment is taken against a call specification, which specifies the operations that a
program uses without implementing them (`CallSpec`, `ProgramLogic/WeakestPre/CallSpec.lean`; one
given by a family of triples is `CallSpec.triples`). Claims about code
(`ProgramLogic/Knowledge/Claims.lean`) are valid against an *ambient* one, `J`: what the stored
code calls and the knowledge does not implement (`∅` for closed code). The judgment relative to a
knowledge `G` is against `J` joined with the *licence* of `G`, "run a claim of `G`"
(`Claims.relative`, `Claims.licence`). The validity of a claim at `G` is one step of the judgment
against `J`, a step of the program or a call of `J`, into the judgment relative to `G`
(`Claims.valid`). That step is the guard: against the licence a claim about an expression that is
not a value gives the judgment of its own expression by running itself (`Claims.pwp_of_claim`),
so without the step every such claim would justify itself. A claim about a value with a false
postcondition does not. For an open `J` the step may be a call of `J` and not a step of the
program.

> **Closing a call specification.** If each call of `C` takes one step of the judgment against
> `J` into the judgment against `C ∪ J`, the judgment against `C ∪ J` is one against `J`
> (`CallSpec.pwp_close`, `ProgramLogic/WeakestPre/Call.lean`, from
> `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`).

It removes the specification of a library implemented after its clients were verified against it
(`Examples/ProgramLogic/Knowledge/Ambient.lean`). Over a consistent knowledge a run of a claim is
the step of its validity (`Claims.Consistent.licence_step`), so the licence is closed
(`Claims.Consistent.pwp_close`); what is known is consistent, so a known claim is a weakest
precondition at what is known against `J` (`Claims.known_plain`). The step plays the part that the
later plays in Iris, but it is paid only where a proof runs stored code of its own knowledge, not
at every opening of an invariant.

A call specification may use its judgment argument, as the specification of a function that
runs its argument does. The laws of `CallSpec` hold at every family and not only at judgments,
so such a specification states its own weakening: intermediate postconditions, a wand to the
postcondition, a smaller mask. To preserve fitting at a rank it quantifies over intermediate
postconditions that fit there (`Knowledge.HigherOrder.twiceSpec`,
`Knowledge.HigherOrder.twiceSpec_preservesFits`). It is closed by the same rule, under a client
whose callback calls the function again (`Knowledge.HigherOrder.client_closed`,
`Knowledge.HigherOrder.client_safe`).

### What it gives alone

**The rules of a known claim** (`ProgramLogic/Knowledge/Claims.lean`) hold at every ambient
call specification `J`. Write `K c` for the known claim `c`.

| Rule | Lean |
|---|---|
| `P ⊢ K c` if `P` gives the validity of `c` at every global knowledge `G`, or, by coinduction, at every one of which it gives `G c` | `Claims.known_intro`, `Claims.known_cofix` |
| `K c` is a weakest precondition at what is known against `J`, and runs in every larger world against every call specification that contains `J` | `Claims.known_plain`, `Claims.known_gwp_fupdLe` |
| `F ∗ K c ⊢ K c'` for a claim `c'` about the same expression at a larger mask, if at every global knowledge `F` and the postcondition of `c` give that of `c'` after a masked update at the mask of `c` | `Claims.known_consequence` |
| `K c` is a known claim `c'` of another family `A'` against `J'`, about the same expression at a larger mask, if at each global knowledge `G'` of `A'` the world extends the world at what is known, the postcondition is weaker, and each call of `J` is a call of `J'` or a run at `G'` of a claim of `A'` from the token of what is known for `A'` (`J ≤ J'` suffices) | `Claims.known_le_known` |

The rule of consequence serves a callback handed to a library that asks less than its provider
proved. Taking the claims of another family serves a lower library whose ambient operations are
runs of the claims of the family above it. `Examples/ProgramLogic/Knowledge/Linking.lean` uses
both: a lower library is verified once against the specification of a callback, for every token
(`Knowledge.Linking.lower_known`); with the known claims of the family above as the tokens, each
call of the callback is a run of one of them (`Knowledge.Linking.callback_le`), so the lower
claims are known claims above (`Knowledge.Linking.upper_twice`); a client weakens one by
consequence (`Knowledge.Linking.upper_above`), and with a callback that increments, the program
is safe from the empty heap (`Knowledge.Linking.twice_safe`). The hypothesis of
`known_le_known` on `J`, an inclusion at every global knowledge above, is stronger than closing
`J` there: the order on call specifications tests a postcondition at every result, reachable or
not. A licence can be closed and yet not be included in the runs of the known claims at the top
knowledge (`Knowledge.LinkingLimit.licence_closed`, `Knowledge.LinkingLimit.not_licence_le`), so
a library boundary whose postcondition depends on the knowledge needs an adapter.

**Parts that call each other.** `known_le_known` takes its tokens from claims already known
above, so it cannot link two libraries that call each other: neither is known before the other.
Four rules link them. Each part exports the judgment of its code against an interface that
contains the calls of the other part, from any tokens, after a step of its own.

| Rule | What it links | Example |
|---|---|---|
| `CallSpec.pwp_close_union` | two call specifications closed together: each call of the first takes one step against `J`, each call of the second one step against the first and `J`, which may be a call of the first | `Knowledge.Mutual.parity_close`, `Knowledge.Mutual.ten_safe` |
| `CallSpec.pwp_close_family` | a family of call specifications closed together, each member from its token | |
| `Claims.valid_of_fupdLe` | over a smaller world, a first step whose calls are calls of `J` or runs of claims from their validity, into the judgment relative to `G`, is the validity of a claim at `G` | `Knowledge.Mutual.even_valid`, `Knowledge.Reentrant.count_valid` |
| `Claims.known_cofix_map` | coinduction over a family mapped into the claims: each part proves its own claims at every global knowledge that contains them all | `Knowledge.Mutual.parity_known`, `Knowledge.Reentrant.upper_known`, `Knowledge.Reentrant.four_safe` |

`known_le_known` and `Claims.known_of_fupdLe` are instances of `valid_of_fupdLe`. Its first
step is the guard: without it a library and its callback prove anything
(`Knowledge.UnguardedImport.not_unguarded`). So the known claims of a lower library cannot be
imported into a cycle, since their validity may begin with a call of their ambient specification,
which inside the cycle is a run of the licence above. For a cycle the lower library exports the
guarded judgment of its code, parametric in the tokens (`Knowledge.Reentrant.count_spec`).

**Linking with a hidden library** (`ProgramLogic/WeakestPre/Link.lean`). A client verified over the
names `S` against `C ∪ J` need not see the library that implements `C`: neither its persistent
handles `R` nor its invariants, named in `T`.

> `R ∗ pwp S d (C ∪ J) ⊥ E e Φ ⊢ pwp (S ∪ T) d J ⊥ (E ∪ T) e Φ`, when each call of `C` at a mask
> that contains `T`, with `R`, takes one step against `J` into the judgment that still has `C`,
> and `J` keeps `R` above `T` (`CallSpec.pwp_link`).

`CallSpec.Frames R T J` is the last condition. A specification that does not use the judgments it
is given keeps every frame (`CallSpec.Frames.of_const`, `CallSpec.Frames.empty`), and frames are
kept by unions and families (`CallSpec.Frames.union`, `CallSpec.Frames.family`). `pwp_link`
follows from `CallSpec.pwp_close_frame`, the same closing when the names `T` are already in the
domain and the mask. `gwp_mono_callSpec_persistent` (`ProgramLogic/WeakestPre/FUpdLe.lean`) moves a
judgment to another call specification under a persistent proposition, with a hypothesis that
`CallSpec.Frames.sep_spec` gives. A residual `J` that runs a continuation at a mask without `T`
does not keep the frame. In `Examples/ProgramLogic/Knowledge/HiddenLibrary.lean` a client calls a
counter kept in a private invariant through its specification alone
(`Knowledge.HiddenLibrary.main_safe`).

A callback that stores itself in a cell and runs the previous occupant, which may be itself, is
proved **once**, with no rank anywhere, against an interface
(`Foundations.Callback.Layout.Realizes`, `Examples/ProgramLogic/Foundations/Callback.lean`).
Apart from the supply of invariant names, the interface asks one thing: at every generated
knowledge, the decoder reads the label of a cell as its body. On a world with no ranks at all
(`Model/Inv/Flat.lean`: a base and one cell for every invariant name) the interface holds by
definition, and the program is safe from the empty heap
(`Foundations.CallbackFlat.demo_safe`).

### What it cannot do

Knowledge gives meanings, not storage. On the flat world the labels of invariants are plain
data, of a type fixed in advance, and an invariant holds only what the decoder reads from a
label. With labels that are predicates on the base, one decoder reads every proposition that
does not speak of the slots, and a client chooses among them after the decoder is fixed. What no
decoder fixed in advance reads is every proposition of its own world, which speaks of
invariants: that is a diagonal. There are no saved propositions either. Storing what a client
chooses about invariants needs the tower.
Both statements are in `Examples/Model/Limits/FlatDecoder.lean`: the decoder whose labels are the
predicates on the base (`Limits.FlatDecoder.base_image`, `Limits.FlatDecoder.alloc_of_base`) and
the diagonal (`Limits.FlatDecoder.ne_diagonal`).

## 4. How they combine: one induction

Put the two side by side.

- Stratification: a label of rank `r` may mean anything that fits at `succ r`. But who defines
  the meaning when it is recursive?
- Knowledge: `known V` is a meaning for recursive claims. But does it fit anywhere?

The bridge is one theorem (`Model/Combined/KnownFits.lean`, 98 lines).

> If `V` preserves fitting at `b`, that is, if it maps the knowledges whose claims all fit at `b`
> to knowledges of that kind, then every generated knowledge fits at `b`, and so does `known V`
> (`fits_generated`, `fits_known`; at a cut that fits at `b`, `fits_knownAt`).

The proof is the induction rule of §3: fitting is preserved by meets, and by `V` by hypothesis.

Take `b = succ r`. Then `known V` is a legitimate meaning for the labels of rank `r`, **while `V`
speaks of the ghost state of rank `r`**, the invariants of rank `r` that hold those labels
included. This is a proposition stored at the rank that it refers to: impredicativity, obtained
where it is asked for and nowhere else. No later is involved. The label decodes to `known V`, and
`known V` unfolds by elimination.

Two corollaries in the same file are worth knowing.

- `two_routes`: a body that reads what is known is the meaning of a label of rank `r`, of any
  family, so it is stored at `r`, and it fits at `succ r`. Fitting is its second conclusion, not
  storage: a family with native labels and an interpretation that reads them stores it natively
  at `succ r` (`storable_of_fits`), and a family without them need not.
- `same_known_of_fitsAll`: two validities that agree at the knowledges that fit know the same. So
  what a decoder does off the knowledges that fit does not matter.

For programs the same induction is `Claims.AtRank.fits_known`
(`ProgramLogic/Combined/AtRank.lean`): claims about code whose judgment is over the names below
`succ r`, against an ambient call specification that preserves fitting at `succ r`, fit at
`succ r`, and their code opens the invariants of rank `r`.

**Fitting is not storage.** To store a known claim at rank `r` one also needs a label of rank `r`
that the decoder reads as it: a rank stores the image of its interpretation (`Storable`), and
`two_routes` takes such a label and its equation as premises. In the formula language of §5 the
ask of a key is that label (`Level.eval_ofClaim`) and `Code.read` is the equation for a
composite formula. So three
promises are separate, and none implies another.

| Promise | Lean |
|---|---|
| a proposition has a rank bound | `Fits`, `HasRank` |
| a decoder represents it at a rank | `Storable`, `Code.read` |
| a program proof admits a token that runs | `Claims.known_intro`, registration (§5) |

**Who does what** in the combined system:

| Job | Done by |
|---|---|
| where a stored proposition lives; reading back exactly what was stored; storing a proposition that a client chooses | ranks |
| the meaning of a label that refers to itself; proofs that assume their own conclusion | knowledge |
| that this meaning is stored at the rank that it speaks of | the induction of this section |
| running a stored claim | the guard: a step of the program or a call of the ambient specification |

**The worked example** is the callback again.
`Examples/ProgramLogic/Foundations/CallbackTower.lean` realizes the same interface on the tower,
so the proof of the callback is used unchanged. Its labels are the cells beside the native labels
(`WithNative CellU`): the meaning of a cell reads the knowledge as it is
(`Foundations.CallbackTower.cellInterp`), and the interpretation of the world extends it by the
native labels (`Foundations.CallbackTower.worldInterp`). That decoder fits below `succ r` at a
knowledge that fits there (`Foundations.CallbackTower.worldInterp_decBelow`), so the claims are at
the level `succ r` (`Foundations.CallbackTower.tasks_atRank`), and the body of a cell at what is
known is stored both ways: by the label of the cell at rank `r`, and natively at `succ r`
(`Foundations.CallbackTower.both_routes`, `Foundations.CallbackTower.save_both`). Then it does
what the flat world cannot: a client chooses a private proposition `P`, any that fits at
`succ r`, ghost state included, keeps it next to a task in an ordinary invariant one rank up,
`invP` at a native label, opens the invariant and runs the task
(`Foundations.CallbackTower.outer_run`). The proof of the callback never sees `P`, and no label
is added for it. `CallbackDecoder.lean` is `same_known_of_fitsAll` at work: at rank `0` a decoder
that reads the knowledge through a floor, stratified at every knowledge, knows the same tasks
(`Foundations.CallbackDecoder.same_tasks`).

## 5. One layer above: a language for the contracts of a rank

**The problem.** Section 4 lets an invariant of rank `r` hold a claim about code that opens the
invariants of rank `r`. To store such a contract, a development needs a label of rank `r` for it
and a decoder that reads the label, at every knowledge that fits at `succ r`, as a proposition
that fits there. The examples of §3 and §4 each write their own (`Layout` in `Callback.lean`).
That serves one program. Libraries verified apart need more: a queue, a callback stored in it
and a client that schedules the callback are proved by different authors, and the contract that
one stores, the others must read. They need one language for the contracts of a rank, with one
decoder. And the language cannot be closed, in two ways. A library may need operations of its
own (the handle of an invariant, a conjunction, a type to quantify over), and it may need kinds
of claims of its own, justified by knowledge as the claims about code are (a stored masked
update, a claim that a formula holds); its author does not know which other libraries the final
program puts next to it, and their claims mention each other: the postcondition of a call may
hold a stored update, and a stored update may yield a call.

**The idea.** Make the labels *formulas* of an *open* language with two signatures of
*fragments*, which libraries contribute and a world chooses. The *nodes* build an assertion: a
node reads by an algebra, structurally, from its children and their readings. The *asks* are
claims: an ask reads as the knowledge at its *key*, whatever its children say. Besides them a
formula has native leaves, propositions of the rank stored as they are. A library of claims
gives the validity of its own claims, a *judgment*; an assembly puts the judgments of its
libraries into a *theory*, with one validity on all the keys and one knowledge, what is known
for that validity (§3). Every node means a proposition that fits at `succ r` when its children
do, and an ask reads as the knowledge, so at a knowledge that fits at `succ r` every formula
reads as a proposition that fits there, with no proof by its author; each judgment proves once
that its validity preserves fitting. That is all the combination asks (§4): the validity has to
fit at the knowledges that fit, and its induction gives that every global knowledge fits, what
is known included. This is exactly where the two foundations meet, used once, in the library
(`Model/Formula/Theory.lean`). A library reasons by local laws, one for its nodes and one for
its claims, so it is proved once and holds at every world that installs it. The language is in
`Model/Formula/` and reaches no program; the claims about code are one library of claims
(`ProgramLogic/Formula/Calls.lean`), and the stored masked updates another
(`Model/Formula/Update.lean`), which do not know each other. The pattern of fragments, their
installation and the local reduction law follows the extensible syntax of CRIS-lean
(https://github.com/snu-sf/CRIS-lean, commit ab32103, `CRIS/CRIS/Lib/SAT.lean`; see the
repository `NOTICE`). The language is not a third foundation, and it has no flat realization: it
is one layer above the combination, proved from §2 to §4.

### The key concepts

**Fragments and signatures** (`Model/Formula/Syntax.lean`, which also holds the claims, the
level, the reading and the local laws below). A *fragment* (`Fragment`) is a type of operations
and, for each operation, the type of the positions of its children: the separating conjunction
has two positions, a pure fact none, a quantifier over a type one for each element. A
*signature* (`Signature`) is a family of fragments, one at each slot. A formula has two: `S`,
the signature of the nodes, and `A`, the signature of the asks. They are values of one type, so
a fragment is a fragment of either.

**A formula** has three kinds of nodes.

```lean
inductive Form (S A : Signature.{x}) (X : Type x) : Type x where
  | native (p : X)                                -- a proposition of the rank, stored natively
  | ask (i : A.Slot) (o : (A.part i).Op)          -- a claim of the fragment at the slot i of A,
      (kids : (A.part i).Pos o X → Form S A X)    --   read at the knowledge
  | node (i : S.Slot) (o : (S.part i).Op)         -- an operation of the fragment at the slot i
      (kids : (S.part i).Pos o X → Form S A X)    --   of S, with a formula at each position
```

`X` is the carrier of the rank: the predicates on the world below it. The formulas are the
labels of a formula world: its family of labels is `Form S A` itself, so a label of rank `r` is
a formula over `Carrier B GF r`, and the native leaf is the native label of the family
(`Form.nativeLabel`).

**Claims and keys.** An operation of a fragment `F` with an element of `Y` at each of its
positions is `Args F X Y`. A *claim* (`Claim`) is a slot of `A` with an operation of its
fragment and a formula at each position; the claims of the rank `r` are the *keys* of a
knowledge, which is a family `Cl → IProp`.

```lean
structure Args (F : Fragment.{x}) (X Y : Type x) : Type x where
  op : F.Op
  kids : F.Pos op X → Y

abbrev Claim (S A : Signature.{x}) (X : Type x) : Type x :=
  (i : A.Slot) × Args (A.part i) X (Form S A X)
```

The children of a claim are formulas over both signatures, so a claim may hold a claim of
another library, of any kind: the postcondition of a call claim is a formula, and it may ask a
stored update. A *local claim* of a fragment `F` (`Local F`, that is `Args F X (Form S A X)`) is
what the library of `F` sees. A fragment is *in* a signature (`FragmentIn`) when it is the
fragment at one of its slots. Then a library forms its nodes without naming the slot
(`Form.put`), puts a local claim into the keys (`Claim.inject`) and forms its ask
(`Form.ofClaim`). The injection of one installation is injective, and two installations at
distinct slots give distinct keys (`Claim.inject_injective`, `Claim.inject_ne`). The transport
along the equality of the slot stays inside these definitions: at a concrete slot, `⟨i, rfl⟩`,
they compute by `rfl`, and no statement of a library shows a cast or a dependent pair.

**Two signatures, two meanings.** A node and an ask have the same shape, an operation and its
children, and different meanings.

| | node | ask |
|---|---|---|
| a library supplies | a fragment and its algebra | a fragment and its judgment |
| it reads at a knowledge `G` as | its algebra, on the formulas of its children and their readings | `G` at its key; its children are not read |
| the local law | `Level.reduce` | `Level.eval_ofClaim`; for its validity, `Theory.valid_inject` |
| a proof uses it by | the rule of its connective, at every knowledge | the rules of its judgment, from what is known |

An algebra never sees the knowledge, so without asks no reading would depend on it: an ask is
the one place where the reading looks up the knowledge. An ask is atomic in reading. Its
operation and its children identify the claim, and its judgment decides what the children mean,
so two claims whose postconditions read alike are two keys. The connectives stay nodes: what is
known is consistent and not a fixed point (§3), so a connective read through the knowledge would
not satisfy its own law, where a node satisfies it at every knowledge. A library that wants
knowledge indexed by a whole formula adds a fragment of asks with one child
(`Formula.ThirdParty.holds`, below).

**A level** (`Level`, at a rank `r`) gives the node signature its meaning: an *algebra* for each
slot of `S`, and how the formulas of the other ranks are read (`rest`), a native leaf as its
lift (`Level.rest_native`). It has no mask and no claim: what a claim means is said by the
judgments, which are defined after the level and use it, and what a mask code means is said by a
mask map, a parameter of the judgments that need one. An *algebra* (`Algebra`) gives the meaning
of each operation of a fragment from the formulas of its children *and* their meanings (`eval`),
and it fits at `succ r` when the meanings do (`fits`). Most operations use the meanings: `∗` is
the separating conjunction of the meanings of its children. An operation may instead observe a
formula, as the handle of an invariant observes the formula that the invariant holds.

**The reading** of a formula at a knowledge `G` (`Level.eval`):

    native p       ↦  lift r p
    ask i o kids   ↦  G ⟨i, ⟨o, kids⟩⟩
    node i o kids  ↦  the algebra of the slot i, on the formulas kids and their readings

A reading depends on the knowledge only at its asks, and an ask reads as the knowledge at its
key, at every knowledge (`Level.eval_ofClaim`, by `rfl`). The interpretation of a level at `G` (`Level.interp`) reads the formulas
of rank `r` by `Level.eval` and those of the other ranks by `rest`; the decoder of the level at
`G` is the decoder of that interpretation (`Level.dec`), and its domain is the names below
`succ r` (`Level.domain`). At a knowledge that fits at `succ r` the reading fits there
(`Level.fits_eval`), so the interpretation is stratified at such a knowledge
(`Level.stratified`). A level reads every formula at every knowledge before any judgment exists,
so a judgment may use `L.eval` and `L.dec` in its validity.

**Mask maps.** A judgment whose claims carry masks reads their codes by a *mask map*
(`MaskMap r M`): each code reads as a set of names below `succ r`. The masks of a rank are codes
that read as themselves (`MaskAt`, `MaskAt.full`, `MaskMap.ground`). An assembly gives one map
to every library that needs one, and a theory above a level chooses its own (the level above,
below). The codes are in the universe of the carrier, and the operations of the libraries are
structures of their own (`CallOp`, `UpdateOp`), so `MaskAt r` serves at every world of the
package and no client writes a lift.

**Native leaves at every rank.** A native leaf reads as its lift at the rank of the level, by
`Level.eval`, and at every other rank, by `Level.rest_native`. So the interpretation of a level
reads the native leaves of every rank as their lift, at every knowledge (`Level.interp_native`;
the instance `Level.interp_readsNative`), and the rules of `invP` and `savedProp_alloc_native`
hold at every level and every knowledge. This is independent of stratification, which holds only
at a knowledge that fits, because of the asks. The tests are in
`Examples/ProgramLogic/Formula/NativeLeaves.lean`: `repr s True` reads as `True` at the rank of
the level, at a rank below a ground level and at a rank that a level above does not copy
(`Formula.NativeLeaves.level_interp_native_true`,
`Formula.NativeLeaves.ground_interp_native_true`,
`Formula.NativeLeaves.above_interp_native_true`).

**The local reduction law.** An algebra is *installed* at a level (`AlgebraIn`) when it is the
algebra of the level at the slot of its fragment. Then a node of the fragment reads by that
algebra, from its children and their readings (`Level.reduce`). A library of nodes states the
fragments it needs by their installation and proves its rules from this law, without unfolding
the table of a level, so its rules hold at every level where its fragments are installed.

**Judgments and theories** (`Model/Formula/Theory.lean`). A *judgment* of a fragment `F` at a
level (`Validity L F`) gives the validity of its local claims at a knowledge, given the
injection `ι` of the local claims into the keys. The injection is an argument because a judgment
may name its own keys in its validity: the claims about code may run the claims of their own
fragment that the knowledge holds (the licence, below), and a fragment installed at two slots
has two injections. A *theory* (`Theory L`) has a judgment at each slot of `A`. Its validity
gives a key to the judgment of its slot, with the injection of the slot (`Theory.valid`); its
global knowledges are those that its validity generates (`Theory.Generated`), and what is known
is their meet (`Theory.known`), the knowledge of §3 on the dependent sum of the keys.

```lean
structure Validity (L : Level S A B GF r) (F : Fragment.{max u v}) where
  valid : (Local F → Cl) → Know → Local F → IProp I B GF

structure Theory (L : Level S A B GF r) where
  validity : (i : A.Slot) → Validity L (A.part i)

def Theory.valid (T : Theory L) (G : Know) (k : Cl) : IProp I B GF :=
  (T.validity k.1).valid (fun a => ⟨k.1, a⟩) G k.2
```

So an assembly has one validity and one knowledge: the claims of all its libraries are known
together, a proof of a claim of one library is parametric in the same global knowledge as a
proof of a claim of another, and a claim that holds a claim of another library reads it at that
knowledge. A judgment is *installed* in a theory (`ValidityIn`) when it is the judgment of the
theory at the slot of its fragment. Then the validity at an injected claim is the validity of
the judgment, with the injection of its fragment (`Theory.valid_inject`): the *dispatch law*,
the one law by which a library of claims reasons, as a library of nodes reasons by
`Level.reduce`. An assembly proves an installation by `⟨rfl⟩`.

**The rules of what is known.** Write `K` for what is known in a theory `T`. They are the rules
of §3 at the keys, and at the claims of an installed judgment, stated with its validity.

| Rule | Lean |
|---|---|
| what is known is global, and so is the knowledge where every key is `True` | `Theory.generated_known`, `Theory.generated_true` |
| at every global `G`: `K k ⊢ G k` and `K k ⊢ T.valid G k` | `Theory.Generated.known_le`, `Theory.Generated.known_le_valid` |
| at what is known: `K k ⊢ T.valid K k` | `Theory.known_consistent` |
| `P ⊢ K k` if `P` gives the validity of `k` at every global knowledge, or at every one of which it gives `G k`, or along a map into the keys that may choose a different slot at each index | `Theory.known_intro`, `Theory.known_cofix`, `Theory.known_cofix_map` |
| `F ⊢ K k -∗ K k'` if `F ∗ G k` gives the validity of `k'` at every global `G` | `Theory.mixed_intro` |
| the introductions at the claims of an installed judgment `j`, with its validity `j.valid Claim.inject G a` | `Theory.known_inject_intro`, `Theory.known_inject_cofix`, `Theory.known_inject_cofix_map` |
| a known claim of `j` is valid by `j` at what is known, and at every global knowledge | `Theory.known_inject_elim`, `Theory.Generated.known_inject_le_valid` |

*What a global knowledge gives, and what only what is known gives.* A proof of a claim is given
an arbitrary global knowledge `G` (§3). What is known carries into `G`, and so does its
validity: a known claim is valid at `G`, which a rule of consequence uses. `G` itself need not
be consistent, since the knowledge where every key is `True` is global (`Theory.generated_true`),
so a key of `G` is a resource that a proof may keep, move and put back, and nothing more. A
claim is used at what is known, by consistency, and not at every global knowledge. The
refutation is in `Examples/Model/Formula/UpdateBoundary.lean`: at every theory where the stored
updates are installed, the stored update of `False` at a mask read as the domain is not
eliminated at every global knowledge, since at the knowledge where every key is `True` it would
be a masked update to `False` from nothing
(`Formula.UpdateBoundary.not_storedUpdate_elim_generated`). So a judgment whose claims mention the
claims of another library reads them at `G` as keys of `G`, and the rules that use them run at
what is known.

**Support is a separate theorem.** A judgment *preserves fitting* with an injection `ι`
(`Validity.PreservesFits j ι`) when, at every knowledge that fits at `succ r`, the validity of each
local claim fits there. A theory is *supported* (`Theory.PreservesFits`) when each of its judgments
preserves fitting with the injection of its slot: a class, whose field an assembly proves by
cases on its slots from the support theorems of its libraries, each proved once for every
injection. Then the validity of the theory preserves fitting (`Theory.fits_valid`), every global
knowledge fits at `succ r` (`Theory.fits_generated`, by `fits_generated` of §4), what is known
included (`Theory.fits_known`), and the interpretation at what is known is stratified by an
instance (`Theory.interp_known_stratified`), so rank inference finds the rank of a masked update and
of a weakest precondition at the decoder of what is known (tested at the end of
`Examples/ProgramLogic/Formula/MixedWorld.lean`). This is where the two foundations meet. A
reading at a knowledge that fits fits, because an algebra fits and an ask reads as the knowledge
(`Level.fits_eval`); a judgment builds its validity from readings and from masked updates or
weakest preconditions at the decoder of `G`, which fit at such a knowledge (`Level.stratified`,
`fits_fupd`, `Claims.AtRank.fits_valid`); the induction of §4 does the rest. Neither the
validity nor what is known needs support: what is known exists for every theory, at every
ambient call specification, and its rules hold with no hypothesis. Support is asked only where a
rank is inferred or an invariant stores what is known.

**A code** (`Code L`, `Model/Formula/Code.lean`) is a formula (`form`), its *meaning*
(`pred`, a proposition parametric in the knowledge) and the proof that the formula reads as the
meaning at every knowledge (`read`). The constructors compute the meaning: a native leaf means
its proposition (`Code.native`), the ask of a key the knowledge at the key
(`Code.ofClaim`), the ask of a local claim over the formulas of codes the knowledge at the
injected claim, whatever the meanings of the codes (`Code.ask`), and a node of an installed
fragment its algebra on the formulas and the meanings of its children (`Code.node`, whose
proof is the local reduction law). A library of claims gives its smart constructors as asks:
`Code.call`, `Code.storedUpdate`. The structure is named `Code` because the codes of
the types that a quantifier ranges over are the binder codes below.

**Libraries of nodes.** The language itself has no operation: every fragment is a library.

- *The connectives* (`Model/Formula/Connectives.lean`) are one fragment (`connectives El`, its
  algebra `connectivesAlgebra`, installed by `Connectives L El`). Their codes, `Code.pure`,
  `Code.sep`, `Code.wand`, `Code.or`, `Code.box`, `Code.forall` and `Code.exists`, mean
  their connectives by `rfl`. The quantifiers range over *binder codes*, and
  `Model/Formula/Binders.lean` gives an open library of them (`Ty T`): any type of data, the
  types of data themselves, the carrier of the rank (so a formula may quantify over the
  propositions of the rank), functions, lists, and the type constructors that a development adds
  (`TyOps`).
- *Invariants* (`Model/Formula/Invariants.lean`) are another, as invariants are one library of
  ghost state in §2. The handle of a code `p` is the invariant at its formula,
  `invAt N r p.form` (`Code.handle`). It is opened and allocated at every level and every
  knowledge, with the meaning of the code at that knowledge as its body (`Code.handle_acc`,
  `Code.handle_alloc`, `Code.handle_alloc_self`). A native proposition has one label: the
  handle of the native code `Code.native P h` is `invP N P` at the same rank, by `rfl`
  (`Code.native_handle`). The fragment of the handles (`handles`, installed by `Handles L`)
  puts the handle into the syntax (`Code.inv`), so that a contract may hold invariants. Its
  algebra (`handlesAlgebra`) observes the *formula* of its child, not its meaning: the handle is
  the invariant at that formula, and its meaning does not depend on the knowledge.
- *A world* is a choice of fragments: `Level.ground` makes the level of a rank from the algebras
  of a node signature, and reads the formulas of the other ranks by `defaultRest`: a native leaf
  as its lift, an ask and a node as `False` (`Formula.NativeLeaves.ground_interp_call`,
  `Formula.NativeLeaves.ground_interp_node`). The world of the examples
  (`Examples/ProgramLogic/Formula/World.lean`) is HeapLang at the ordinal ranks, with the
  connectives and the handles as its nodes, the calls as its one ask and the theory of the calls
  alone against the empty ambient call specification (`callsTheory`); its labels are its
  formulas, and it keeps short names for that theory (`World.known`, `World.wp`, `World.plain`).
  `Examples/ProgramLogic/Formula/MixedWorld.lean` has the same nodes and both libraries of
  claims below.

### The two libraries of claims

**The calls** (`ProgramLogic/Formula/Calls.lean`) are the claims about code of §3, as one
fragment of asks (`calls M Expr Val`): an operation is a mask code and an expression (`CallOp`),
a position is a value, and the child at a value is the postcondition there (`callClaim`,
`callMask`, `callExpr`, `callPost`). The claim of a family of codes keeps their formulas
(`Code.callClaim E e p`), and its postcondition reads as their meanings at every knowledge
(`Code.eval_callPost_callClaim`); its ask is `Code.call`, whose meaning is the knowledge at
its key. The library instantiates the family of claims of `ProgramLogic/Knowledge/Claims.lean`
and has no weakest precondition of its own.

*The family frozen at a knowledge.* At a knowledge `G` the call claims are a family of claims of
§3 (`callsClaims L masks G`) whose decoder and postconditions are read at the whole of `G`, the
keys of every library included. The judgment of the calls (`callsValidity L masks J`) is the
validity of that family against the ambient call specification `J`, with the knowledge at the
injected call claims as the family whose licence it may run.

```lean
abbrev callsClaims (G : Know) : Claims (IProp I B GF) (IName I) (Label I B GF (Form S A)) Expr
    Val (Local (calls M Expr Val)) where
  dec _ := L.dec G
  mask a := masks.read (callMask a)
  expr a := callExpr a
  post _ a w := L.eval G (callPost a w)

def callsValidity (J : CallSpec (IProp I B GF) (IName I) Expr Val) :
    Validity L (calls M Expr Val) where
  valid ι G a := (callsClaims L masks G).valid L.domain J (fun z => G (ι z)) a
```

So the guard of §3 is the guard of the calls: validity is one step against `J` into the judgment
relative to `G`, against the licence of `G` at the call keys joined with `J` (`callsLicence`,
`callsRelative`). The installation class is `Calls T masks J`, and the dispatch law
`Theory.valid_call`.

*Why a known call runs.* At what is known the consistency of the theory, `K k ⊢ T.valid K k`, at
the key of a call claim is, by the dispatch law, the validity of the claim in the family frozen
at what is known, whose licence is that of what is known at the call keys. That is the statement
that the call part of what is known is consistent for the family frozen at what is known
(`Theory.callsClaims_consistent`). The closing of §3 takes any consistent family
(`Claims.Consistent.plain`), so a known call claim is its plain weakest precondition at what is
known, against `J` alone, with its postcondition read at what is known (`Theory.known_plain`; for
the claim of a family of codes, with their meanings, `Theory.known_wp`). No second knowledge is
constructed: the family's own knowledge (`Claims.known`) is never formed, and nothing relates
the call part of what is known to it. Consistency is all that the closing uses, and the joint
knowledge has it.

*The rules a client uses.* They are stated at the claims of families of codes, with the meanings
of the codes as postconditions, so a client rewrites no reading.

| Rule | Lean |
|---|---|
| a known call runs at what is known, against `J`; its plain weakest precondition is a weakest precondition at what is known | `Theory.known_plain`, `Theory.known_wp`, `Theory.plain_callClaim` |
| `P ⊢ K c` if `P` gives its plain weakest precondition at every global knowledge, or, by a pure step, the judgment of the reduct relative to `G`, also with the recursive hypothesis | `Theory.known_of_plain`, `Theory.known_intro_pure_step`, `Theory.known_cofix_pure_step` |
| relative to `G`, a claim of `G` about an expression that is not a value gives its own judgment by running itself, the reason for the guard; the claim of a family of codes runs against every call specification that contains the licence of `G` | `pwp_of_claim`, `gwp_run`, `gwp_run_post` |
| a resource and the known claim of `p` give the known claim of `q` about the same expression at a larger mask, if at every global knowledge they give the meanings of `q` after a masked update | `Theory.known_consequence` |
| a known claim runs in every larger world, against every call specification that contains `J` | `Theory.known_gwp_fupdLe` |
| a weakest precondition over a smaller world gives the known claim if every global world extends it | `Theory.known_of_fupdLe` |
| the judgment preserves fitting, for every injection, against a `J` that does, when the program parameters fit below `succ r` | `callsValidity_preservesFits`, from `callsClaims_atRank` |

`Theory.wp T masks J E e Q` is the weakest precondition at what is known, over the domain of the
level, at the mask read from `E`, and `Theory.plain T masks J a` the plain weakest
precondition of a call claim. The theory of the calls alone is `callsTheory L masks J`, with its
installation and its support found by instance search (`calls_callsTheory`,
`callsTheory_preservesFits`).

**The stored updates** (`Model/Formula/Update.lean`) are a library over the formula layer alone,
with no program. A stored update is the claim of a masked update between two mask codes with a
postcondition: the fragment `updates M`, whose operation is the pair of codes (`UpdateOp`)
and whose one child is the postcondition. Its judgment (`updatesValidity L masks`) makes a
stored update valid at `G` when the masked update at the decoder at `G`, between the masks of
its codes, gives the reading of its postcondition at `G`; it does not use its injection, and it
preserves fitting with every injection (`updatesValidity_preservesFits`, by `fits_fupd`). Where it
is installed (`Updates T masks`), the code of a stored update (`Code.storedUpdate E₁ E₂ P`)
means the knowledge at its claim (`storedUpdateClaim`), and its rules are these. Write `D` for
the domain of the level, `u` for `Code.storedUpdate E₁ E₂ P`, and let `E₁` and `E₂` stand for
the masks that `masks` reads them as.

| Rule | Statement | Lean |
|---|---|---|
| dispatch | `T.valid G ↑(storedUpdateClaim E₁ E₂ p) = fupd D (L.dec G) E₁ E₂ (L.eval G p)` | `Theory.valid_storedUpdate` |
| introduction | `R ⊢ u.pred K` if `R ⊢ fupd D (L.dec G) E₁ E₂ (P.pred G)` at every global `G` | `Theory.storedUpdate_intro` |
| elimination | `u.pred K ⊢ fupd D (L.dec K) E₁ E₂ (P.pred K)` | `Theory.storedUpdate_elim` |
| at a global knowledge | `u.pred K ⊢ fupd D (L.dec G) E₁ E₂ (P.pred G)` at every global `G` | `Theory.Generated.storedUpdate_le_valid` |
| a known key | `K k ⊢ (Code.storedUpdate E E (Code.ofClaim k)).pred K` | `Theory.storedUpdate_of_known` |

An update has no step, so there is no guard and no licence: a stored update is eliminated at
what is known, by consistency, and not at a global knowledge
(`Formula.UpdateBoundary.not_storedUpdate_elim_generated`). A stored update is allocated from a
real resource and run, the invariant it allocates opened
(`Formula.UpdateAssembly.allocCell_known`, `Formula.UpdateAssembly.allocCell_run`), and the two
masks are read in order (`Formula.UpdateBoundary.known_down_run`).

### Adding a library of claims

A library of claims is written once, over every signature pair, every level and every theory
where it is installed, and it changes nothing in the shared syntax, reading, knowledge or other
libraries. Its author writes six things. The worked case is a third party's library
(`Examples/Model/Formula/ThirdParty.lean`): the claims that a formula holds, whose validity is
the reading of the formula, so that a known claim that `p` holds gives `p` at what is known.

```lean
inductive HoldsOp : Type x where
  | holds

abbrev holds : Fragment.{x} := ⟨HoldsOp, fun _ _ => PUnit⟩

def holdsValidity (L : Level S A B GF r) : Validity L holds where
  valid _ G a := L.eval G (a.kids ⟨⟩)

theorem holdsValidity_preservesFits (L : Level S A B GF r) (ι : Local holds → Cl) :
    (holdsValidity L).PreservesFits ι :=
  fun _ hG a => L.fits_eval hG (a.kids ⟨⟩)

class Holds {L : Level S A B GF r} (T : Theory L) extends FragmentIn holds A where
  installed : ValidityIn T (holdsValidity L)

attribute [instance] Holds.installed

def holdsCode {L : Level S A B GF r} [FragmentIn holds A] (p : Code L) : Code L :=
  Code.ask (F := holds) .holds fun _ => p

theorem holds_intro {R : IProp I B GF} {p : Code L} (h : ∀ G, T.Generated G → R ⊢ p.pred G) :
    R ⊢ (holdsCode p).pred T.known := ..
theorem holds_elim (p : Code L) : (holdsCode p).pred T.known ⊢ p.pred T.known := ..
```

1. *A fragment of asks* (`Formula.ThirdParty.holds`): an operation type and the positions of its
   children. The operation is a type of its own, so that the fragments of two libraries of the
   same shape are distinct and instance search tells them apart; its data are in the universe of
   the carrier.
2. *A smart constructor* (`Formula.ThirdParty.holdsCode`): the ask of a local claim over codes,
   by `Code.ask`, whose meaning is the knowledge at the injected claim. It takes the
   membership of the fragment only (`FragmentIn`): an installation class there would name a
   theory that nothing determines.
3. *A judgment* (`Formula.ThirdParty.holdsValidity`): the validity of a local claim at a
   knowledge `G`, given the injection. It may read the children at `G` (`L.eval G`), use the
   decoder at `G` (`L.dec G`), take a mask map or an ambient call specification as parameters,
   and name its own keys through the injection, as the calls do for their licence.
4. *A support proof* (`Formula.ThirdParty.holdsValidity_preservesFits`): at a knowledge that fits at
   `succ r` the validity fits there, for every injection, from `Level.fits_eval` and the fitting
   of what the judgment builds.
5. *An installation class* (`Formula.ThirdParty.Holds`): the membership of the fragment and the
   installation of the judgment, with the instance attribute on the field. The parameters of the
   judgment are parameters of the class, named in every statement (`Updates T masks`,
   `Calls T masks J`).
6. *Its rules*, from the local rules of an installed judgment (above) and the reading of the
   codes: an introduction at every global knowledge (`Theory.known_inject_intro`;
   `Formula.ThirdParty.holds_intro`) and an elimination at what is known
   (`Theory.known_inject_elim`; `Formula.ThirdParty.holds_elim`), stated with the meanings of
   codes. A library also gives its dispatch law as a lemma (`Theory.valid_storedUpdate`,
   `Theory.valid_call`), so that no client unfolds its judgment.

A definition of a code takes `FragmentIn`, a theorem the installation class only, whose
`FragmentIn` comes with it. A lemma proved over every theory where a library is installed holds
at every assembly that installs it: a stored update whose postcondition is a stored update runs
both in turn (`Formula.ThirdParty.storedUpdate_seq`), at the assembly of the stored updates
alone and at the assembly of the stored updates with the claims that hold, where the claims of
the two libraries nest in both directions.

**What an assembly writes.** The final program chooses the slots of its asks and installs one
judgment at each. The worked case is the HeapLang world with the calls and the stored updates
(`Examples/ProgramLogic/Formula/MixedWorld.lean`), abridged:

```lean
inductive Slot where
  | calls
  | updates

def parts : Slot → Fragment.{1}
  | .calls => calls Mask Exp Val
  | .updates => updates Mask

abbrev asks : Signature.{1} := ⟨Slot, parts⟩

instance : FragmentIn (calls Mask Exp Val) asks := ⟨.calls, rfl⟩
instance : FragmentIn (updates Mask) asks := ⟨.updates, rfl⟩
  ..                                               -- the ghost state, the level and its nodes
abbrev masks : MaskMap (0 : Ordinal.{0}) Mask := MaskMap.ground 0

def rules : (i : Slot) → Validity level (asks.part i)
  | .calls => callsValidity level masks ∅
  | .updates => updatesValidity level masks

def theory : Theory level := ⟨rules⟩

instance : Calls (Expr := Exp) (Val := Val) theory masks ∅ := ⟨⟨rfl⟩⟩
instance : Updates theory masks := ⟨⟨rfl⟩⟩
instance : theory.PreservesFits where
  validity_preservesFits
    | .calls => callsValidity_preservesFits level masks ∅ _
    | .updates => updatesValidity_preservesFits level masks _
```

That is the slot type, two tables (the fragments at the slots, which make the claim signature,
and the judgments at the slots, which make the theory), and the instances: the slot of each
fragment, `⟨slot, rfl⟩`, then each installation, `⟨⟨rfl⟩⟩`, and the support by cases on the
slot. The level comes between the claim signature and the judgments, since the ghost state
stores formulas over both signatures. By the module's own count a user writes 27 lines, 19 of
them for the claims. The dispatch laws hold by `rfl`, and neither library imports the other or
this assembly: the stored updates reach no program, and the calls do not know which other slots
exist. The same proof term of the callback of `Examples/ProgramLogic/Formula/Client.lean`,
proved over every theory with the calls installed, holds at the world of the calls alone and at
this one (`Examples/ProgramLogic/Formula/MixedLink.lean`).

The integration test (`Examples/ProgramLogic/Formula/Integration.lean`) uses both libraries with
real resources, for the program `let x := ref #0 in (λ _, !x) #()`. Four keys mention each other
across the two libraries: the load of the cell (`Formula.Integration.load_known`); the call of
its reader, proved through the provisional call of the load
(`Formula.Integration.wrapper_known`); the stored update that yields the claim of the reader,
deposited from the cell by allocating its invariant under the update
(`Formula.Integration.deposit_known`); and the allocation, whose postcondition asks that stored
update (`Formula.Integration.allocator_known`). Each is known by introduction at every global
knowledge, where the one fact used about the knowledge is that what is known carries into it.
The program runs at what is known by the two eliminations (`Formula.Integration.client_wp`), and
from the empty heap it is safe and returns `#0` (`Formula.Integration.client_safe`).

### Writing a contract

Which path a user takes depends on what the stored body needs.

| Need | Path |
|---|---|
| a body that fits at the rank that stores it | `invP`, `savedProp_alloc_native`, or `Code.native` in a code |
| a body that mentions known claims, or needs a formula | `Code` and its constructors; the handle `Code.handle`, `Code.inv` |
| an operation the language lacks | a fragment of nodes with its algebra, installed in the node signature |
| a kind of claim the libraries lack | a library of claims, installed in the theory (above) |
| a library of ghost state of its own, or a backend | a family of labels of its own, with `invAt` and `Storable` |

Program proofs are written in `IProp`, and an ordinary formula client meets `Code` before the
label interface: it writes no label by hand.

The queue is the worked example of the layers. The lock is proved at any label `x` that its
decoder reads as the body of the lock, of any family, with the handle `invAt N r x`
(`QueueLibrary.Lock.Access.of_invAt`, `QueueLibrary.Lock.lockInvAt_alloc`;
`Examples/ProgramLogic/Modules/QueueLibrary/Lock.lean`). The task queue is proved at any decoder
that reads such a label as the body of the lock over the queue's content, whose elements are the
tasks of a task predicate (`QueueLibrary.TaskQueue.Layout`, its field `read`;
`QueueLibrary.TaskQueue.Layout.putAt`, `QueueLibrary.TaskQueue.Layout.worker_spec`,
`QueueLibrary.TaskQueue.init_spec`;
`Examples/ProgramLogic/Modules/QueueLibrary/TaskQueue.lean`). In the formula world the decoder and
the tasks are those of a knowledge, at every theory with the calls installed, and the label is the
formula of a code: the body is written once with the constructors of codes
(`Modules.Queue.bodyCode`), and the equation of the layout is the reading of the code at its own
rank followed by its field `read` (`Modules.Queue.layout`, by
`Level.interp_self` and `Code.read`; `Examples/ProgramLogic/Modules/Queue.lean`). No label appears
in the contracts of the queue.

A library writes a contract once, as a code, and its users work with the meaning.

*A code carries its reading.* The meaning is a field of the code, not an index of its type, so
the constructors compute it: `(Code.native R hR).sep (Code.call c)` means
`R ∗ G (Claim.inject c)` at `G`, by `rfl`. An index would have to be found by unification, also
under the binders of the quantifiers, where higher-order unification fails. A library states a
meaning in the form its users destructure, and the statement is checked by computation
(`Code.stated`). The formula and the proof that it reads as the meaning are built together:
each constructor composes the proofs of its children by the local laws, so no contract has a
reading proof of its own. The contract of a list of cells is one definition, by
`Code.bigSepL`, and its equations hold by `rfl` (`Formula.CellList.cells`,
`Formula.CellList.cells_cons`). At every knowledge the invariant of a code opens to its meaning
there (`Code.handle_acc`), and a call claim whose postcondition is a family of codes runs
with their meanings at what is known (`Theory.known_wp`); with a resource, it gives the claim
about its expression at a larger mask whose codes follow, by their meanings, from its own and
the resource (`Theory.known_consequence`).

*Fragments and judgments are found by instance search.* A library names the fragments it needs
by their installation (`FragmentIn`, `AlgebraIn`, `ValidityIn`; bundled, `Connectives L El`,
`Handles L`, `Calls T masks J` and `Updates T masks`), so `p.sep q` finds its slot and its
algebra in whatever world the library is linked, and `Theory.known_plain` finds the judgment of the
calls in whatever theory. The side condition under which what is known fits at `succ r` is the
support of the theory (`Theory.PreservesFits`), an instance of the assembly; for the calls it asks
that the program parameters fit below `succ r` (`ProgramRank`, `RankLe`) and that `J` preserves
fitting (`CallSpec.PreservesFits`), found the same way.

What a library owes for each kind of extension:

| To add | Use | Owe |
|---|---|---|
| a proposition of the rank | a native leaf, `Code.native` | that it fits at the rank |
| a call claim, or a postcondition made of codes | `Code.call`, `Code.callClaim`, where the theory installs `Calls` | nothing |
| a stored masked update | `Code.storedUpdate`, where the theory installs `Updates` | nothing |
| a connective | `Code.sep`, `Code.wand`, …, where the world installs `Connectives` | nothing |
| a quantifier over a type of data | `Code.existsData`, `Code.forallData` | nothing |
| a type constructor to quantify over | a tag of `TyOps` | the positions of its arguments and its action on types |
| a contract by recursion | a recursion that returns codes, as `Code.bigSepL` | nothing; its equations hold by `rfl` |
| the handle of an invariant | `Code.inv`, where the world installs `Handles` | the meaning of the child, to allocate the invariant |
| an operation of its own | a fragment of nodes, its algebra and `Code.node` (`Formula.Code.and`) | that the algebra fits at `succ r` when the meanings of the children do; a rule of replacement (`Moves`) for its algebra, if its code is to be replaced |
| a kind of claim of its own | a fragment of asks, its judgment and `Code.ask` (`Formula.ThirdParty.holdsCode`) | that the judgment preserves fitting; its introduction and elimination rules (above) |

*What is not automated.* No tactic turns a proposition into a code: a contract is written with
the constructors. A native leaf needs a proof that its proposition fits (`HasRank.fits`, where
instance search finds the rank). That the meaning of a code moves along a polarity is proved by
the rules of its connectives (`Moves`), and not found by instance search. The rules of a library
are stated at the meanings of codes; a raw local claim is read by rewriting with the field
`read` of its codes (for the calls, `Code.eval_callPost_callClaim`). Each level gives its own
algebras, and each assembly its own tables and support instance; no table of algebras is shared
by the levels of several ranks. The formulas over a carrier are in the universe of the carrier,
with no lifting, and where unification stops at a maximum of universes they are given by hand
(`Model/Formula/Syntax.lean`). An installation class does not fix the program parameters that
its other arguments leave open: at the empty ambient specification a client writes
`Calls (Expr := Exp) (Val := Val) T masks ∅`, and a code whose level is implicit is given it,
`(L := L)`, where `.pred T.known` does not fix it. The binder codes put a type of data one
universe below the carrier, so a world at the ranks `Nat`, a tower in `Type`, gives its own
binder codes to `Connectives`; the world of the examples is at the ordinal ranks.

### What a user gets

An author of a library proves it once, at abstract signatures. The callback of §3 is proved at
every level of rank `0` of a HeapLang world whose node signature has the connectives installed,
and at every theory of it with the calls installed against the empty ambient call specification,
by the local laws alone (`Examples/ProgramLogic/Formula/Client.lean`). Its closed theorem says
that the program is safe from the empty heap, and it mentions no syntax, knowledge or world
(`Formula.Client.exchange_safe`). Linking is instantiation: `Link.lean` assembles a node
signature that the author did not know, with a conjunction of a third party, and the theorem
holds there (`Formula.Link.safety`) as it holds at the world of the examples; `MixedLink.lean`
instantiates it at a theory with a second library of claims, which the proof never mentions. No
theorem relates two worlds.

The modules of a task queue (`Examples/ProgramLogic/Modules/`) are verified apart, one role
each. Their contracts are structures of `Prop` over an abstract weakest precondition, queue
handle and task predicate (`Contracts.lean`); a module takes the contracts it needs as
hypotheses, and a link is the application of a theorem. The contracts are safety contracts: they
say that what runs is safe and, if the main thread returns, what it returns. A backend that
discards every task satisfies them.

| Role | Sees | Example |
|---|---|---|
| a client | the contracts of the queue and of its jobs, as plain weakest preconditions | `Modules.Application.application_wp` |
| a library that combines jobs | the contracts only; its proof is a composition of entailments, with no rule of the program logic | `Modules.Facade.packageJobs` |
| the author of a callback | a registration rule (`Modules.Registration`), proved at an abstract program logic: the callback is a task when its body is safe at every registry, domain, decoder, interface and task predicate where the queue's operations hold | `Providers.lean` |
| the implementer of the queue | the formula world, the codes and the knowledge | `Queue.lean`, `QueueRegistration.lean` |

Neither the client nor the author of a callback sees a knowledge or a rank. The queue whose
tasks are known claims, on the formula world, gives the contracts and proves the registration
rule by the coinduction of what is known (`Modules.QueueRegistration.groupRegistration`). Two
callbacks with different preconditions, each of which puts the other into the queue, become
tasks together (`Modules.RegistrationPair.register_pair`, `Modules.RegistrationPair.main_safe`).
The same client proof links with it and with a second backend, the mailbox, which uses ranks
alone and admits no registration (`Modules.MailboxLimit.no_registration`). The gate checks this
by imports: rule R6 lists every module of `Modules/` with its foundation, and the contracts, the
clients, the bodies of the callbacks and the providers use neither.

### Positions and replacement

A claim occurs alone (*positive*), on the left of a wand (*negative*), or on both sides of one
(*mixed*). The rule for each needs no formula: they are rules of any family of claims, against
any ambient call specification `J` (`ProgramLogic/Knowledge/Positions.lean`:
`Claims.known_of_plain`, `Claims.negative_elim`, `Claims.mixed_intro`, `Claims.mixed_elim`), and
a theory with the calls installed has them at its keys. Write `K` for what is known and `W c`
for the plain weakest precondition of a call claim `c` at what is known, the judgment against
`J` alone, which runs no claim (`Theory.plain`); `Theory.known_plain` is `K c ⊢ W c`.

| Position | Introduction | Elimination |
|---|---|---|
| positive, `K c` | `P ⊢ K c` if `P` gives the validity of `c` at every global knowledge (`Theory.known_intro`), or its plain weakest precondition at every one (`Theory.known_of_plain`) | `K c ⊢ W c` (`Theory.known_plain`) |
| negative, `K c -∗ P` | from `W c -∗ P`, since `K c` runs (`Theory.known_plain`) | `(K c -∗ P) ⊢ (D -∗ P)` if `D ⊢ K c`, by the monotonicity of the wand (`Claims.negative_elim` at a family of claims) |
| mixed, `K a -∗ K b` | `F ⊢ K a -∗ K b` if `F ∗ G a` gives the validity of `b` at every global `G`, at any two keys (`Theory.mixed_intro`) | `(K a -∗ K b) ⊢ (D -∗ W b)` if `D ⊢ K a` (`Theory.mixed_elim`) |

The example is a wrapper of a callback, whose claim follows from that of the callback both as a
wand between known claims and as a wand between plain weakest preconditions
(`Formula.Positions.wrapper_known`, `Formula.Positions.wrapper_wp`).

*Replacement* extends these rules from one claim to a whole *predicate of the knowledge*: a
proposition `P G` that mentions claims at the knowledge `G`, such as the meaning of a code. It
is a judgment about `P` alone and needs no syntax, no rank and no program, so it is in the logic
(`Model/Logic/Polarity.lean`), and its rules at a family of claims are in the knowledge
foundation (`ProgramLogic/Knowledge/Replacement.lean`). It has to be outside the syntax, too:
the syntax is open, and a traversal of the formulas would not know the operations that a library
adds. A *polarity* (`Polarity`) gives the claims in a positive position and those in a negative
one; a claim in a mixed position is in both. `P` *moves along* a polarity (`Moves s P`) when
`P G` gives `P G'` for every `G'` such that `G c` gives `G' c` at the positive claims and `G' c`
gives `G c` at the negative ones, all under a context `□ Q`. The context is persistent and
affine in every BI, so the rules need no affinity. There is one rule per connective, and the
left of a wand moves along the flipped polarity (`Moves.sep`, `Moves.wand`, …).

At a theory the claims are the keys, and a polarity is one of keys. A library replaces its own
keys and leaves the others: `replaceLocal K X` is `K` with the keys of one fragment replaced by
a family `X` on its local claims, and a predicate that moves goes from `K` to it given bridges
at the local claims of the sign that needs one (`Moves.to_replaceLocal`,
`Moves.of_replaceLocal`, `Model/Formula/Replacement.lean`). The calls replace their keys by
their plain weakest preconditions at what is known (`ProgramLogic/Formula/Replacement.lean`):
write `W` also for the family `Theory.plainKnown T masks J`, which is `W c` at the key of a call
claim `c` (`Theory.plainKnown_inject`) and `K k` at the keys of the other libraries
(`Theory.plainKnown_of_ne`). A known call runs, so `K` entails `W` at every key
(`Theory.known_le_plainKnown`). The converse at a call claim, `W c ⊢ K c`, is a *bridge*. It
holds in special cases and fails in general (the limits below), so at each sign one direction is
free and the other needs a bridge. To *withdraw* is to replace what is known by `W`, and to
*deposit* is the converse:

| Predicate | Withdraw | Deposit |
|---|---|---|
| `K a` | free | a bridge at `a` |
| `K a -∗ R` | a bridge at `a` | free |
| `K a -∗ K b` | a bridge at `a` | a bridge at `b` |

| Rule | Statement |
|---|---|
| `Theory.withdraw` | `P K ⊢ P W`, given a bridge at every negative call claim |
| `Theory.deposit` | `P W ⊢ P K`, given a bridge at every positive call claim |
| `Theory.positive`, `Theory.negative` | the same with no bridge, when no call claim has the sign that needs one |
| `Theory.Generated.positive`, `Theory.Generated.negative` | at every theory: with no negative key, `P` goes from what is known to every global knowledge; with no positive key, back |
| `Claims.rel_withdraw`, `Claims.rel_deposit`, `Polarity.rel_replaceLocal` | at a family of claims, and at the keys of one fragment: the same under a persistent context `□ Q` that gives the bridges |

In the first table, the eliminations and the introduction of a negative position are cases of
these rules, or of a move between any two knowledges related along the polarity (`Moves.elim`),
at one claim or at a wand between two (`Examples/ProgramLogic/Knowledge/Replacement.lean`).

For codes the rules are the same: the meaning of every constructor unfolds by `rfl` to its
connective (that of `Code.bigSepL` to a `[∗list]`, `Moves.bigSepL`), so they apply to the
meaning `p.pred` itself. A native leaf, and the handle of a code whatever its child, do not
depend on the knowledge and move along every polarity; an ask moves where its key is positive.

| Constructor | Rule |
|---|---|
| `Code.native`, `Code.inv` | `Moves.const` |
| `Code.ofClaim`, `Code.ask`, `Code.call`, `Code.storedUpdate` | `Moves.claim` |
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
goes from what is known to every global knowledge (`Formula.CellList.withdraw_cells`,
`Formula.CellList.cells_generated`).

Three judgments are kept apart: *interpretation* (what a formula reads as), *replacement* (which
knowledge may replace another in a predicate of the knowledge), and *the right to establish a
claim* (`Theory.known_intro`, `Theory.known_of_plain`, `Theory.mixed_intro`). A code is read
whether or not its meaning moves; a move neither proves a predicate nor establishes a claim; and
the bridges are hypotheses. Replacement does not go into the children of an ask: an ask is
replaced as a whole, and the postcondition of a call claim is read at what is known when the
claim runs. A claim returned by a claim is replaced by a second move, after the run
(`Examples/ProgramLogic/Formula/Decorator.lean`, `Formula.Decorator.withdraw_run`).

### The level above, and the calls alone

**The level above** (`Model/Formula/Above.lean`). A level `L'` of a higher rank over the same
signatures is above a level `L` at a knowledge `K₀` (`Level.Above L K₀ L'`) when its formulas of
the ranks below `succ r` read as `L` reads them at `K₀`. A level has no mask and no theory, so
that is all it asks: then `K₀` fits at `succ r` (`Level.Above.fitsAll`), and every world of `L'`
extends the world of `L` at `K₀` (`Level.Above.fupdLe`). `Level.above L K₀ hK₀ H` makes such a
level from the algebras `H` of the node signature at the higher rank, in one line, at every
knowledge that fits at `succ r`, as what is known in a supported theory does
(`Theory.fits_known`, `Level.above_above`). It reads the formulas of the ranks below `succ r` as
`L` reads them at `K₀` and those of the other ranks by `defaultRest` (`Level.above_rest_of_lt`,
`Level.above_rest_of_not_lt`): a formula of a rank below keeps its reading at the knowledge
below (`Formula.NativeLeaves.above_interp_below_call`), and at a rank between the two, which it
does not copy, a native leaf reads as its lift and an ask as `False`
(`Formula.NativeLeaves.above_interp_call`).

The masks belong to the theories. A theory above reads the mask codes by its own map, and an
import asks that each code read above as a larger set than below (`MaskMap.Le`). One such map
reads each code as below together with all the names of the ranks from `succ r` to the higher
rank (`MaskMap.above`, `MaskMap.le_above`); under it no code reads inside a mask that leaves out
an upper namespace, so a call claim cannot run above with an upper invariant open
(`Formula.ExactMasks.not_mask_subset_diff`). Another reads the codes as the sets of names they
are, each at a rank as its part below it, which reads every mask exactly and serves the import
all the same (`Formula.ExactMasks.project_mask`, `Formula.ExactMasks.project_above`,
`Formula.ExactMasks.project_import`).

**Importing the calls** (`ProgramLogic/Formula/Import.lean`). A local call claim below is
promoted to a call claim above with the same mask code and expression, whose postcondition at
each value is the native leaf of its reading at `K₀` (`Level.promoteCall`), so it reads above as
it reads below (`Level.Above.eval_callPost_promoteCall`). At every theory above with the calls
installed, against a `J'` that contains `J`, at a mask map that reads each code as a larger set, a
plain weakest precondition at `K₀` against `J` gives the known promoted claim
(`Level.Above.import_plain`), and the promoted claim runs above with the postcondition below
(`Level.Above.known_wp`). A known claim of a theory `T` below, with `K₀` what is known in `T`, is
imported when at every global knowledge above each call of `J` is a call of `J'` or a run of a claim
known above (`Level.Above.import_known`, with the runs `Theory.knownRuns`): the guarded first step
of the claim below stays a step above. Neither theory needs to have only the calls. A library with a
private invariant is used at every global knowledge below and imported once above
(`Formula.ImportReader.main_result`). Stored code that calls an ambient operation is imported
above with its ambient specification, which is closed at the end (`Formula.Ambient.call_above`,
`Formula.Ambient.main_safe`); and a theory above against the empty specification, whose mask map
reads the codes as the names of the rank below that they are, knows that the implementation of
the ambient operation does what the operation promises, so each ambient call below is a run of a
claim known above and the known claims below are imported against the empty specification from
the start (`Formula.Ambient.twice_known_above`, `Formula.Ambient.twice_safe`). The import is
one-way, and within one rank there is none (the limits below).

**One fragment alone, and the calls as a family of claims** (`Model/Formula/Single.lean`,
`ProgramLogic/Formula/CallsView.lean`). A signature may hold one fragment (`Signature.single`),
and a theory one validity (`Theory.single`); the theory of the calls alone is that theory
(`callsTheory`). In a signature with one slot a knowledge on the claims and a family on the local
claims are the same: the restriction along the injection and the extension along its inverse
(`restrictLocal`, `extendLocal`, `Claim.project`) are inverse to each other
(`restrictLocal_extendLocal`, `extendLocal_restrictLocal`). The two maps carry the validity of
the theory to that of its installed validity on the local claims (`Theory.restrictLocal_valid`,
`Validity.onLocal`), so they carry the generated knowledges (`Theory.generated_restrictLocal`,
`Theory.generated_extendLocal`), and what is known restricts to what that validity knows
(`Theory.restrictLocal_known`, by the lattice fact `Lattice.known_comp`). For the calls, the
local call claims carry a family of claims of §3 whose decoder and postconditions are read at
the extension of its knowledge (`callsView L masks`), and its validity is that of the calls on
the local claims (`callsView_valid`): a library written over a family of claims runs on the
calls alone. It asks for one slot: with a second library the decoder reads the claims of both,
which a family on the call claims does not determine. The queue does not go through the view: it
is stated at the decoder and the claims of a knowledge, at every theory with the calls installed
(`Modules.Queue.sendAt`).

### The limits

- *The weakest precondition at what is known is not a known claim.* A known claim gives it; the
  converse fails, because what is known is consistent and not a fixed point (§3). A known claim
  is valid at every global knowledge, the one where every key is `True` included. An invariant
  whose body is the claim of a cell, as an ask, gives at what is known the plain weakest
  precondition of a load from the cell; at the knowledge where every key is `True` its body
  reads as `True`, and on the empty heap the load is stuck
  (`Formula.PlainNotKnown.not_known_of_plain`). For a call claim at the full mask, the plain
  weakest precondition at what is known gives the known claim exactly when the known claim is
  provable from nothing, at every level whose asks contain the calls. So it fails for the task
  `(λ _, !#x) #()` with the postcondition `True`, whose β-redex takes a step on every heap, and
  no knowledge equals its own plain weakest preconditions or its own validity in the formula
  world (`Formula.PlainNotKnownTask.plain_entails_iff`,
  `Formula.PlainNotKnownTask.not_known_of_plain`, `Formula.PlainNotKnownTask.ne_plain`,
  `Formula.PlainNotKnownTask.ne_valid`). The invariant of the cell does give that task
  (`Formula.PlainNotKnownTask.known_of_cellInv`). So there is no bridge in general, and neither
  negative elimination nor mixed introduction holds from plain weakest preconditions. For the
  same reason the world at the knowledge where every key is `True` does not extend the world at
  what is known (`Formula.NoSameRankImport.not_fupdLe_top`): a closed result is imported only
  by a level of a higher rank. A weakest precondition is made of masked updates, and an update
  that takes its world and gives it back is neither monotone nor antitone in the world
  (`Limits.WorldUpdate.not_monotone_worldUpd`, `Limits.WorldUpdate.not_antitone_worldUpd`), so
  no rule moves a weakest precondition along an order on decoders: the plain one at what is
  known is the known claim when every global world extends the world at what is known and the
  postconditions follow (`Claims.plain_known_of_fupdLe`).
- *A claim is used at what is known, not at a global knowledge.* A key of a global knowledge
  gives nothing, and a judgment's elimination holds at what is known only: a stored update of
  `False` at the full mask is not eliminated at every global knowledge
  (`Formula.UpdateBoundary.not_storedUpdate_elim_generated`, at every theory with the stored
  updates; at the theory of the integration test too, with the fact that not every key of a
  global knowledge is known, `Examples/ProgramLogic/Formula/Integration.lean`). A stored update
  has no step, so no guard lets a proof apply a stored update of its own knowledge at a global
  knowledge.
- *No rewriting under an operation that observes a formula.* At every knowledge the formula of a
  code reads as its meaning, so a proof may rewrite a goal by the meaning. It may not replace a
  child, under an operation that observes it, by another formula with the same meaning: two
  formulas that read alike at every knowledge are distinct labels, with distinct registry tags
  (`Formula.NoRewriteUnderHandle.equal_reading_distinct_tags`,
  `Examples/Model/Formula/NoRewriteUnderHandle.lean`). A proof keeps the formula of a handle as
  it was allocated. Likewise a fragment installed at two slots of a signature gives formulas
  with equal readings and different codes, and a handle observes the code; installed at two
  slots of the asks, it gives two keys, which the knowledge need not identify.
- *One world, two signatures, one theory.* A world fixes its signatures when it is made, and
  nothing moves an allocated name from one world of a rank to another; the level above is the
  only relation between worlds. An assembly fixes its theory: a library is proved over every
  theory where it is installed, and nothing transfers a proof from one theory to another.
- *Registration admits no body that opens an invariant it names.* The proof of a registered
  callback is uniform in the registry, the domain and the decoder, so it has no rule to open an
  invariant that it names: at an arbitrary decoder the label of an invariant means nothing in
  particular. It may run a task admitted directly that opens one. Such a task is proved against
  the global knowledge directly, as a known claim, and put into the queue by `Send`
  (`Modules.QueueLink.scheduleExchange`).
- *Partial correctness only.* The judgment of the calls is the partial judgment; the claims of
  total correctness have no library of claims.

## 6. What to expect from the code

**Size.** 151 files and about 24,200 lines of Lean 4, with no `sorry` and no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. One command, `scripts/check-all.sh` in
`no-step-index/`, builds the package and checks this for every declaration of the package; it
also checks the layering and the declarations cited in the documents. The README lists the main
theorems for the reader.

| Part | Files | Lines | What it is |
|---|---|---|---|
| `Model/` | 50 | 7,900 | the logic, the tower, ghost state, knowledge, the libraries on them, and the formula language above the combination with its library of stored updates. It has no notion of a program. |
| `ProgramLogic/` | 21 | 4,900 | the weakest precondition against a call specification, the closing of a call specification, the guard, claims, their positions and replacement, and the library of the call claims of the formula language, with the import of a lower level. It is general in the language. |
| `HeapLang/` | 7 | 1,100 | the instance. |
| `Examples/` | 72 | 10,300 | tests, more than a third of the code. |

`NoStepIndex/Core.lean` imports the theory, in the order of this document; it is the entry of
the library, and `NoStepIndex.lean` adds every example.

**The separation is checked.** Every directory of the theory has one foundation, and the layer
check (`scripts/check-layers.py`, rule R6) fails when a module reaches the other one.

| Foundation | Directories |
|---|---|
| neither | `Model/Order/`, `Model/Logic/`, `Model/Inv/`, `ProgramLogic/Coinduction/`, `ProgramLogic/WeakestPre/` |
| ranks | `Model/Tower/`, `Model/Ghost/`, `Model/InvTower/`, `Model/Heap/`, `ProgramLogic/Ranks/`, `HeapLang/` |
| knowledge | `Model/Knowledge/`, `ProgramLogic/Knowledge/` |
| both | `Model/Combined/`, `ProgramLogic/Combined/`; the layer above them, `Model/Formula/` and `ProgramLogic/Formula/` |

Of the 78 modules of the theory, 34 use neither foundation, 18 ranks alone, 11 knowledge alone,
and only 15 both, 13 of them the formula language. Two consequences are worth noticing. The
weakest precondition and its adequacy (`ProgramLogic/WeakestPre/`) use neither. They are written
against an abstract registry of invariants (`Model/Inv/Registry.lean`), which has two models, the
tower and the flat world, and adequacy holds at any world with a registry, from a proposition
that holds together with the registry at its start (`Initial`; `pwp_adequacy`,
`ProgramLogic/WeakestPre/Adequacy.lean`). Each model proves that premise for the ownership of a
valid base (`initial_ownBase` on the tower, `Flat.initial_ownBase`), so HeapLang on the tower
(`pwp_adequacy_heap`) and the flat world (`Foundations.CallbackFlat.flat_adequacy`) are two
instances. Ownership through a component (`Model/Logic/Own.lean`) is in the logic too; the tower
only says where each component fits.

**What is important.** The 29 files that the review guide marks ★ carry the design, about
6,000 lines, a quarter of the package.
In reading order:

| File | Lines | Read |
|---|---|---|
| `Model/Tower/World.lean` | 322 | the docstring and `World` |
| `Model/Tower/Fits.lean` | 317 | `Fits`, `fits_iff_exists_lift`, `lift_repr` |
| `Model/Ghost/Labels.lean` | 182 | `dec`, `Stratified`, `NativeLabel`, `ReadsNative`, `storable_nativeOnlyInterp_iff`, `WithNative.storable_extend_iff` |
| `Model/Ghost/Saved.lean` | 174 | `savedProp_alloc`, `savedProp_agree` |
| `Model/InvTower/Invariants.lean` | 232 | `invAt`, `invP_alloc`, `invP_acc`, `not_fits_invAt` |
| `Model/InvTower/Below.lean` | 176 | `below`, `DecBelow`, `fits_wsat` |
| `Model/Knowledge/Knowledge.lean`, `BIKnowledge.lean` | 184 | the first whole; then `Lattice.known_intro`, `Lattice.known_cofix` |
| `Model/Knowledge/Cut.lean` | 63 | `knownAt`, `Lattice.consistent_iff_exists_knownAt` |
| `Model/Combined/KnownFits.lean` | 98 | whole |
| `ProgramLogic/WeakestPre/CallSpec.lean` | 235 | `CallSpec`, its laws and its order |
| `ProgramLogic/WeakestPre/Step.lean` | 331 | `wpStep`, from `wpPre`, and `wpClo` |
| `ProgramLogic/WeakestPre/WeakestPre.lean` | 421 | `gwp`, `gwp_cofix` |
| `ProgramLogic/Coinduction/GPaco.lean` | 361 | `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le` |
| `ProgramLogic/WeakestPre/Call.lean` | 128 | `CallSpec.gwp_call_le`, `CallSpec.pwp_close` |
| `ProgramLogic/Knowledge/Claims.lean` | 362 | `Claims.valid`, `Claims.Consistent.pwp_close`, `Claims.known_plain` |
| `ProgramLogic/Combined/AtRank.lean` | 107 | `Claims.AtRank.fits_known`, by `fits_wpStep` |
| `Model/Formula/Syntax.lean` | 456 | the layer above (§5): `Form`, `Claim`, `Claim.inject`, `Level.eval`, `Level.eval_ofClaim`, `Level.reduce`, `Level.fits_eval`, `Level.interp_native` |
| `Model/Formula/Theory.lean`, `Code.lean` | 340 | `Validity`, `Theory`, `Theory.valid_inject`, `Theory.fits_generated`; `Code` |
| `ProgramLogic/Formula/Calls.lean` | 444 | `callsValidity`, `Theory.callsClaims_consistent`, `Theory.known_plain` |
| `HeapLang/Adequacy.lean` | 81 | `pwp_adequacy_heap`: what a closed theorem says |
| the three files of `Examples/Model/Foundations/` and the four of `Examples/ProgramLogic/Foundations/` | 976 | each foundation alone, then the two together |

**What is derived, to read on demand.** The rest of `Model/` and `ProgramLogic/` builds on these
files.

- `Model/Knowledge/Robust.lean`, `Strata.lean`, `Monotone.lean`, `Measure.lean`: why this
  knowledge; knowledge along a well-founded order; the monotone case, where the least and the
  greatest fixed points are two cuts; the measure, the closing that the model has.
- `Model/Tower/HasRank.lean`, `Floor.lean`, `FitsFix.lean`: rank inference, the floor, which
  characterises fitting, and the fixed points that stay at a rank.
- `Model/Logic/Own.lean`: components, ownership through a component and under a name;
  `Model/Ghost/Base.lean`, `In.lean`, `Named.lean`: the components of the tower and where each
  fits.
- `Model/Inv/`, `Model/InvTower/`: the registry, world satisfaction, masked updates, and the flat
  world (`Model/Inv/Flat.lean`). `Model/Heap/`: the heap.
- `ProgramLogic/WeakestPre/` beyond the files above: the program step (`Core.lean`), simulation and
  monotonicity in the world, linking with a hidden library (`Link.lean`), adequacy at any world
  with a registry, and the total judgment. `ProgramLogic/Ranks/`: the judgment over the names
  below a rank, and its rank.
  `ProgramLogic/Knowledge/TotalClaims.lean`: claims of total correctness, closed by a measure.
- `HeapLang/`: the heap laws, evaluation contexts by instance search, the tactics, and adequacy
  from the empty heap.

**The layer above, to read next** (§5): after `Model/Formula/Syntax.lean`, `Theory.lean`,
`Code.lean` and `ProgramLogic/Formula/Calls.lean`, the stored updates
(`Model/Formula/Update.lean`), the fragment of the handles (`Model/Formula/Invariants.lean`),
the level above (`Model/Formula/Above.lean`, `ProgramLogic/Formula/Import.lean`), the calls as a
family of claims (`ProgramLogic/Formula/CallsView.lean`), and replacement: the polarities
(`Model/Logic/Polarity.lean`), their rules at a family of claims
(`ProgramLogic/Knowledge/Replacement.lean`, with `Positions.lean`, whose rules are the position
table of §5) and at the keys (`Model/Formula/Replacement.lean`,
`ProgramLogic/Formula/Replacement.lean`). Then the assemblies,
`Examples/Model/Formula/ThirdParty.lean` and `Examples/ProgramLogic/Formula/MixedWorld.lean`
with `Integration.lean`; `Examples/ProgramLogic/Formula/NativeLeaves.lean` (the formulas as
labels, and the readings of native leaves), `Client.lean`, `Link.lean` and `MixedLink.lean`; and
the modules verified apart, `Examples/ProgramLogic/Modules/`: `Contracts.lean`,
`Registration.lean`, `Application.lean`, and the queue that implements them, `Queue.lean` and
`QueueRegistration.lean`.

**What the examples are.** Each tests one mechanism, from facts about lattices in under fifty lines
to a task queue on a spin lock (`Examples/ProgramLogic/Modules/QueueLibrary/`). A closed program
ends in a theorem of safety or termination from the empty heap (`pwp_adequacy_heap`,
`twp_total_heap`), such as `Foundations.CallbackTower.demo_safe`.

**What you will not find.**

- A step index, anywhere. The `BI` interface of Iris-Lean asks for a later modality, and the
  model interprets it as `True` (`Model/Logic/Pred.lean`): with `▷ P := P` the law
  `later_false_impl_sExists` of the interface would be false. No rule eliminates this later.
  Program proofs get their recursive hypotheses from guarded steps of the program, where
  coinduction plays the part of Löb induction, or from well-founded descent. Iris-Lean is used
  for its resource algebras, the `BI` interface, the proof mode and the definition of a language,
  and not for its model.
- Fairness or liveness. The logic proves safety, and termination with the total judgment.
- Total correctness against a call specification. The total judgment has none;
  `docs/total-correctness-calls.md` gives a design whose statements are proved.
- An exact solution of `X = V(X)` in general. What is known is consistent,
  `known V ≤ V (known V)`, and it is a fixed point only in special cases, a monotone `V` among
  them.
- Anything built on the flat world. It is there to show that knowledge needs no rank.
- Knowledge that grows while the program runs. What is known is fixed before the program runs;
  an instance created at run time is ghost state allocated by an update, as the queue of
  `Examples/ProgramLogic/Modules/Queue.lean` is.
- A syntax under storage. In a family with native labels, under an interpretation that reads
  them, a rank stores every proposition that fits at it, natively, with no syntax
  (`storable_of_fits`); in a formula world the native leaf is that native label. The formula
  language is one layer above the combination, for the contracts that mention a claim of their
  own rank; the examples of §3 and §4 keep their own families of labels and decoders.
- A fixed list of operations or of kinds of claims. The connectives and the handles of
  invariants are fragments of nodes, the call claims and the stored updates are fragments of
  asks with their judgments, and a development adds its own of either kind.
- A rule that makes the weakest precondition at what is known a known claim. It is false in
  general (§5).

## 7. Glossary

| Term | Meaning |
|---|---|
| rank | the index of a layer of the tower; ghost state of rank `r` holds propositions about the world below `r` |
| fits at `r` | observes only the world below `r`; the test for storing a proposition at rank `r` |
| floor | the greatest proposition below `P` that fits at a rank, the identity on what fits there; a notion of the model, which characterises fitting and states limits |
| component | an algebra that a library asks the world to contain, through an injection that preserves its laws (`Component`), found by instance search; for ghost state, a constructor of ghost state at every carrier (`GhostIn`) |
| label | what a cell of the registry or a saved proposition holds: an element of `LabelAt B GF U r`, that is `U (Carrier B GF r)`, for the family of labels `U`; distinct from a name `(r, i)` of an invariant and from a ghost name `γ` |
| family of labels | `U`, the whole type of labels of a rank, chosen by a world: `NativeOnly`, `WithNative U'`, a family of its own, or the formulas `Form S A` |
| native label | the label `native p` of a raw predicate `p`, in a family that has one for every raw predicate (`NativeLabel`); an interpretation that reads it as the lift of `p` (`ReadsNative`) stores every proposition that fits (`storable_of_fits`) |
| decoder | the function from labels to propositions, `dec D`, for an interpretation `D` of the labels: `dec D ⟨r, x⟩ = D r x` |
| stratified | an interpretation in which the meaning of every label of rank `r` fits at `succ r` |
| `below b` | the invariant names of rank below `b`; a masked update or a weakest precondition over `below b` opens the invariants of rank below `b`, and it can be stored at `b` |
| fits below `b` | of a decoder: the meaning of every label of a rank below `b` fits at `b` (`DecBelow`); what world satisfaction over `below b` asks of its decoder |
| invariant at a label | `invAt N r x`: a name of rank `r` in the namespace `N` is registered with the label `x`, and its body is the meaning `D r x` of the label; `invP N P` is the invariant at the native label of `P` |
| claim | an index `c : C` of a stored specification, for instance "this value is a task"; in the formula language, a slot of the ask signature with an operation of its fragment and a formula at each position, a key (`Claim`) |
| knowledge | a family `G : C → PROP`: a guess at what the stored claims mean |
| validity | the specification as a map `V` on knowledges, with no law |
| consistent | `G ≤ V G`: every claim of `G` is valid at `G` |
| generated, or global, knowledge | a knowledge obtained from `⊤` by `V` and meets; what a proof of a claim is given |
| what is known | `known V`, the meet of the generated knowledges |
| known claim | `K c`, a claim of what is known; it is valid at what is known, and a known call claim gives its plain weakest precondition at what is known |
| cut | a knowledge `u` at which the world of knowledge is closed; `knownAt u V` is what is known there |
| guard | a step of the program or a call of the ambient specification, after which a proof may call the claims of its own knowledge; over a consistent knowledge the judgment that may call them is one against the ambient specification alone (`Claims.Consistent.pwp_close`) |
| call specification | the specification of the operations of a component as calls: a call at a mask, its precondition and the values it returns, with four laws (`CallSpec`); a step of the weakest precondition is a step of the program or a call of its specification in an evaluation context (`CallSpec.call`); the union `C ∪ C'` has the calls of both |
| interface | the operations that a program uses without implementing them; the interface of the weakest precondition is a call specification, and a closed program is against the empty one, which has no call |
| ambient call specification | what the stored code of claims calls and their knowledge does not implement; claims are valid against it, and the judgment relative to a knowledge `G` is against its union with the licence of `G` (`Claims.relative`) |
| licence | the call specification "run a claim" at a knowledge `G`: from `G c`, the expression of `c` returns values that satisfy its postcondition (`Claims.licence`); the judgment relative to `G` is against the licence joined with the ambient specification |
| closing a call specification | if each call of `C` takes one step of the judgment against `J` into the judgment against `C ∪ J`, that judgment is one against `J` (`CallSpec.pwp_close`); the licence of a consistent knowledge is closed in this way |
| plain weakest precondition | the weakest precondition of a claim at a knowledge, against the ambient specification alone: it runs no claim (`Claims.plain`) |
| weakest precondition at what is known | at a theory of a level, the weakest precondition over the domain of the level at the decoder of what is known, against the ambient call specification (`Theory.wp`) |
| fragment | a type of operations of the formula language, with the positions of the children of each (`Fragment`); a library contributes it as a fragment of nodes or of asks |
| signature | a family of fragments, one at each slot (`Signature`); a formula world fixes two, the node signature and the ask signature |
| formula | a label of a formula world: a tree of native leaves, asks and nodes (`Form S A`) |
| native leaf, ask, node | a proposition of the rank stored as it is, the native label of a formula world; a claim of a fragment of the ask signature, read as the knowledge at its key; an operation of a fragment of the node signature over formulas, read by its algebra |
| algebra | the meaning of the operations of a fragment at a rank, from the formulas of the children and their meanings (`Algebra`) |
| level (of formulas) | at a rank `r`, an algebra for each slot of the node signature and the reading of the formulas of the other ranks, a native leaf as its lift (`Level`); it has no mask and no claim |
| local reduction law | a node of an installed fragment reads by its algebra (`Level.reduce`); the one law a library of nodes reasons by |
| reading | what a formula means at a knowledge (`Level.eval`); an ask reads as the knowledge at its key (`Level.eval_ofClaim`) |
| key | a claim of the formula language as an index of a knowledge: a slot of the ask signature and a local claim of its fragment (`Claim`) |
| local claim | an operation of a fragment with a formula at each position (`Local`), what the library of the fragment sees; `Claim.inject` puts it into the keys |
| mask map | the reading of mask codes as sets of names below the successor of a rank (`MaskMap`), a parameter of the judgments whose claims carry masks |
| judgment | the validity of the local claims of a fragment at a level, at a knowledge, given the injection of the local claims into the keys (`Validity`) |
| theory | a judgment at each slot of the ask signature (`Theory`): one validity on all the keys (`Theory.valid`), its global knowledges (`Theory.Generated`) and what is known (`Theory.known`) |
| installed | an algebra is installed at a level when it is the algebra of the level at the slot of its fragment (`AlgebraIn`); a judgment is installed in a theory when it is the judgment of the theory at the slot of its fragment (`ValidityIn`) |
| dispatch law | at an injected claim the validity of a theory is the validity of the installed judgment (`Theory.valid_inject`); the one law a library of claims reasons by |
| supported | of a theory: each judgment preserves fitting at the successor of the rank (`Theory.PreservesFits`), so every global knowledge fits there (`Theory.fits_generated`) |
| library of claims | a fragment of asks with its smart constructors, its judgment, its support proof, its installation class and its rules: the call claims (`callsValidity`, `Calls`) and the stored updates (`updatesValidity`, `Updates`) |
| assembly | the slots of the asks of a world, a judgment at each, and the instances of their installation and of the support of the theory (`Formula.MixedWorld.theory`) |
| stored update | a claim of a masked update between two mask codes, with a postcondition (`storedUpdateClaim`); valid at a knowledge when the masked update at its decoder gives the reading of the postcondition |
| code, meaning | `Code L`: a formula, its meaning (a proposition parametric in the knowledge), and the proof that the formula reads as the meaning at every knowledge |
| level above | a level of a higher rank over the same signatures that reads the formulas of the ranks below as a level reads them at a knowledge (`Level.Above`); `Level.above` builds one from algebras, and an import asks that the mask map above read each code as a larger set (`MaskMap.Le`) |
| position | where a claim occurs: alone (positive), left of a wand (negative), on both sides of one (mixed) |
| polarity | the claims in a positive position and those in a negative one of a predicate of the knowledge (`Polarity`) |
| moves along | a predicate of the knowledge moves along a polarity when it is preserved by replacing the knowledge, upward at the positive claims and downward at the negative ones (`Moves`) |
| withdraw, deposit | in a predicate that moves along a polarity, replace what is known by the plain weakest preconditions at what is known, or back, with a bridge at the claims of the sign that needs one (`Claims.withdraw`, `Claims.deposit`; at the keys of the call claims, `Theory.withdraw`, `Theory.deposit`) |
| bridge | from the plain weakest precondition of a claim at what is known to the known claim, `W c ⊢ K c`; it fails in general |
| registration | the rule by which a callback whose body is safe at every instance of the program logic, uniformly in the registry, the domain and the decoder, is a task |

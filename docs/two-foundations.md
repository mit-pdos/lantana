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
contracts of a rank, which libraries verified apart share and extend. Section 6 says what to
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
that fit at `r` are exactly what ghost state of rank `r` can hold (`Fits.iff_exists_lift`,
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
validity of the model, which has no step index (`UpdV`); a frame-preserving update of Iris-Lean
is one (`UpdV.of_update`).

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
| `UpdV a P → ownOf c a ⊢ \|==> ∃ a', ⌜P a'⌝ ∧ ownOf c a'` | `ownOf_updV` |
| `(∀ γ, ✓ f γ) → ⊢ \|==> ∃ γ, ownNamed c γ (f γ)`: the element may depend on the fresh name | `ownNamed_alloc` |
| ownership in the base fits at every rank | `fits_ownBaseIn`, `fits_ownBaseNamed` |
| `s < r → Fits r (ownIn s a)`, and `✓ a → ¬ a ≼ₒ unit → ¬ Fits r (ownIn r a)` | `fits_ownIn`, `not_fits_ownIn` |
| `s < r → Fits r (own s γ a)`, and `✓ a → ¬ Fits r (own r γ a)` | `fits_own`, `not_fits_own` |

**What a rank stores.** A library that stores propositions applies its constructor to labels
(`Over U F`), and a rank stores the image of the interpretation at it (`Storable`). Native
storage is a capability of a family. `NativeLabel U` gives a *native label* `encode p` for every
raw predicate `p`, and `ReadsNative D` says that `D` reads it as the lift of `p`. With both,
every proposition that fits at `r` is stored at `r`, by the native label of its representative
(`ReadsNative.read_repr`, `storable_of_fits`). Without them nothing is promised: a family with no
label has a stratified interpretation and stores nothing, not even `True`
(`Foundations.Storage.not_storable_emptyD`). The families of the package:

| Family | Its labels | What a rank stores | Where |
|---|---|---|---|
| `NativeOnly` | a raw predicate, the native label | exactly what fits at it (`storable_nativeOnlyDec_iff`) | the worlds whose bodies are native only |
| `WithNative U'` | a native label or a label of `U'`, read by `WithNative.extend D` | what fits at it and the meanings of the labels of `U'` (`WithNative.storable_extend_iff`) | the callback tower (§4), where a body is stored both ways |
| a family of its own, with no native label (`Foundations.Storage.SelfU`, `Foundations.StoredUpdate.SlotLabel`, `Knowledge.StoredTask.CellLabel`, `Modules.Mailbox.SlotU`) | its own data | the image of its interpretation | foundational examples, independent libraries of ghost state, backends |
| the formulas of §5, `Form Mask Expr Val S` | the formulas; the native leaf is the native label | the readings of the formulas, every proposition that fits among them | the standard world of contracts |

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
it (`Foundations.Storage.not_fits_selfD`).

**The floor.** `floor r P` is the greatest proposition below `P` that fits at `r`
(`Model/Tower/Floor.lean`: `fits_floor`, `floor_elim`, `floor_intro`), the identity on what fits
at `r` (`floor_of_fits`, `Fits.iff_floor_eq`). It is a notion of the model, not an operation of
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
for `pwp`, a call specification that preserves fitting at the rank found (`CallSpec.FitsAt`; the
empty one does, and so does a union of two that do). A rank is written by hand for a body whose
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

All of it is in `Model/Knowledge/Knowledge.lean` (115 lines). Take a complete lattice `L` of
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
the validity of a claim at every generated knowledge entails the known claim (`known_intro`), and
coinduction for one claim (`known_fix`) and along a map of claims (`known_coind_map`).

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
program uses without implementing them (`CallSpec`, `ProgramLogic/Judgment/CallSpec.lean`; one
given by a family of triples is `CallSpec.triples`). Claims about code
(`ProgramLogic/Knowledge/Claims.lean`) are valid against an *ambient* one, `J`: what the stored
code calls and the knowledge does not implement (`∅` for closed code). The judgment relative to a
knowledge `G` is against `J` joined with the *licence* of `G`, "run a claim of `G`"
(`Claims.iface`, `Claims.runSpec`). The validity of a claim at `G` is one step of the judgment
against `J`, a step of the program or a call of `J`, into the judgment relative to `G`
(`Claims.valid`). That step is the guard: against the licence a claim about an expression that is
not a value gives the judgment of its own expression by running itself (`Claims.pwp_of_claim`),
so without the step every such claim would justify itself. A claim about a value with a false
postcondition does not. For an open `J` the step may be a call of `J` and not a step of the
program.

> **Closing a call specification.** If each call of `C` takes one step of the judgment against
> `J` into the judgment against `C ∪ J`, the judgment against `C ∪ J` is one against `J`
> (`CallSpec.pwp_close`, `ProgramLogic/Judgment/Call.lean`, from
> `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`).

It removes the specification of a library implemented after its clients were verified against it
(`Examples/ProgramLogic/Knowledge/Ambient.lean`). Over a consistent knowledge a run of a claim is
the step of its validity (`Claims.Consistent.runSpec_step`), so the licence is closed
(`Claims.Consistent.pwp_close`); what is known is consistent, so a known claim is a weakest
precondition at what is known against `J` (`Claims.known_pwp`). The step plays the part that the
later plays in Iris, but it is paid only where a proof runs stored code of its own knowledge, not
at every opening of an invariant.

A call specification may use its judgment argument, as the specification of a function that
runs its argument does. The laws of `CallSpec` hold at every family and not only at judgments,
so such a specification states its own weakening: intermediate postconditions, a wand to the
postcondition, a smaller mask. To preserve fitting at a rank it quantifies over intermediate
postconditions that fit there (`Knowledge.HigherOrder.twiceSpec`,
`Knowledge.HigherOrder.instFitsAtTwice`). It is closed by the same rule, under a client whose
callback calls the function again (`Knowledge.HigherOrder.client_closed`,
`Knowledge.HigherOrder.client_safe`).

### What it gives alone

**The rules of a known claim** (`ProgramLogic/Knowledge/Claims.lean`) hold at every ambient
call specification `J`. Write `K c` for the known claim `c`.

| Rule | Lean |
|---|---|
| `P ⊢ K c` if `P` gives the validity of `c` at every global knowledge `G`, or, by coinduction, at every one of which it gives `G c` | `Claims.known_intro`, `Claims.known_fix` |
| `K c` is a weakest precondition at what is known against `J`, and runs in every larger world against every call specification that contains `J` | `Claims.known_pwp`, `Claims.known_gwp_weaken` |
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
knowledge (`Knowledge.LinkBoundary.runSpec_closed`, `Knowledge.LinkBoundary.not_runSpec_le`), so
a library boundary whose postcondition depends on the knowledge needs an adapter.

**Parts that call each other.** `known_le_known` takes its tokens from claims already known
above, so it cannot link two libraries that call each other: neither is known before the other.
Four rules link them. Each part exports the judgment of its code against an interface that
contains the calls of the other part, from any tokens, after a step of its own.

| Rule | What it links | Example |
|---|---|---|
| `CallSpec.pwp_close_union` | two call specifications closed together: each call of the first takes one step against `J`, each call of the second one step against the first and `J`, which may be a call of the first | `Knowledge.Mutual.parity_close`, `Knowledge.Mutual.ten_safe` |
| `CallSpec.pwp_close_family` | a family of call specifications closed together, each member from its token | |
| `Claims.valid_of_subWorld` | over a smaller world, a first step whose calls are calls of `J` or runs of claims from their validity, into the judgment relative to `G`, is the validity of a claim at `G` | `Knowledge.Mutual.even_valid`, `Knowledge.Reentrant.count_valid` |
| `Claims.known_coind_map` | coinduction over a family mapped into the claims: each part proves its own claims at every global knowledge that contains them all | `Knowledge.Mutual.parity_known`, `Knowledge.Reentrant.upper_known`, `Knowledge.Reentrant.four_safe` |

`known_le_known` and `Claims.known_of_subWorld` are instances of `valid_of_subWorld`. Its first
step is the guard: without it a library and its callback prove anything
(`Knowledge.UnguardedImport.not_unguarded`). So the known claims of a lower library cannot be
imported into a cycle, since their validity may begin with a call of their ambient specification,
which inside the cycle is a run of the licence above. For a cycle the lower library exports the
guarded judgment of its code, parametric in the tokens (`Knowledge.Reentrant.count_spec`).

**Linking with a hidden library** (`ProgramLogic/Judgment/Link.lean`). A client verified over the
names `S` against `C ∪ J` need not see the library that implements `C`: neither its persistent
handles `R` nor its invariants, named in `T`.

> `R ∗ pwp S d (C ∪ J) ⊥ E e Φ ⊢ pwp (S ∪ T) d J ⊥ (E ∪ T) e Φ`, when each call of `C` at a mask
> that contains `T`, with `R`, takes one step against `J` into the judgment that still has `C`,
> and `J` keeps `R` above `T` (`CallSpec.pwp_link`).

`CallSpec.Frames R T J` is the last condition. A specification that does not use the judgments it
is given keeps every frame (`CallSpec.Frames.of_const`, `CallSpec.Frames.empty`), and frames are
kept by unions and families (`CallSpec.Frames.union`, `CallSpec.Frames.family`). `pwp_link`
follows from `CallSpec.pwp_close_frame`, the same closing when the names `T` are already in the
domain and the mask. `gwp_mono_iface_persistent` (`ProgramLogic/Judgment/World.lean`) moves a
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

The bridge is one theorem (`Model/Combined/Support.lean`, 98 lines).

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
- `same_on_support`: two validities that agree at the knowledges that fit know the same. So what
  a decoder does off the knowledges that fit does not matter.

For programs the same induction is `Claims.AtLevel.fits_known`
(`ProgramLogic/Combined/AtLevel.lean`): claims about code whose judgment is over the names below
`succ r`, against an ambient call specification that preserves fitting at `succ r`, fit at
`succ r`, and their code opens the invariants of rank `r`.

**Fitting is not storage.** To store a known claim at rank `r` one also needs a label of rank `r`
that the decoder reads as it: a rank stores the image of its interpretation (`Storable`), and
`two_routes` takes such a label and its equation as premises. In the formula language of §5 a
call leaf is that label and `Encoded.read` is the equation for a composite formula. So three
promises are separate, and none implies another.

| Promise | Lean |
|---|---|
| a proposition has a rank bound | `Fits`, `HasRank` |
| a decoder represents it at a rank | `Storable`, `Encoded.read` |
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
(`Foundations.CallbackTower.cellDec`), and the interpretation of the world extends it by the
native labels (`Foundations.CallbackTower.worldDec`). That decoder fits below `succ r` at a
knowledge that fits there (`Foundations.CallbackTower.worldDec_decBelow`), so the claims are at
the level `succ r` (`Foundations.CallbackTower.level`), and the body of a cell at what is known
is stored both ways: by the label of the cell at rank `r`, and natively at `succ r`
(`Foundations.CallbackTower.both_routes`, `Foundations.CallbackTower.save_both`). Then it does
what the flat world cannot: a client chooses a private proposition `P`, any that fits at
`succ r`, ghost state included, keeps it next to a task in an ordinary invariant one rank up,
`invP` at a native label, opens the invariant and runs the task
(`Foundations.CallbackTower.outer_run`). The proof of the callback never sees `P`, and no label
is added for it. `CallbackDecoder.lean` is `same_on_support` at work: at rank `0` a decoder that
reads the knowledge through a floor, stratified at every knowledge, knows the same tasks
(`Foundations.CallbackDecoder.same_tasks`).

## 5. One layer above: a language for the contracts of a rank

**The problem.** Section 4 lets an invariant of rank `r` hold a claim about code that opens the
invariants of rank `r`. To store such a contract, a development needs a label of rank `r` for it
and a decoder that reads the label, at every knowledge that fits at `succ r`, as a proposition
that fits there. The examples of §3 and §4 each write their own (`Layout` in `Callback.lean`).
That serves one program. Libraries verified apart need more: a queue, a callback stored in it
and a client that schedules the callback are proved by different authors, and the contract that
one stores, the others must read. They need one language for the contracts of a rank, with one
decoder. And the language cannot be closed: a library may need operations of its own (the handle
of an invariant, a conjunction, a type to quantify over), and its author does not know which
other libraries the final program puts next to it.

**The idea.** Make the labels *formulas* of an *open* language. Its operations come in
*fragments*, which libraries contribute and a world chooses; besides them, a formula has native
leaves, propositions of the rank stored as they are, and *call leaves*, which stand for claims.
A call leaf reads as the claim itself, at the knowledge, and every operation means a proposition
that fits at `succ r` when its children do, so at a knowledge that fits at `succ r` every formula
reads as a proposition that fits there, with no proof by its author. That is all the
combination asks (§4): the validity has to fit at the knowledges that fit, and its induction
gives that every global knowledge fits, what is known included. This is exactly where the two
foundations meet, used once, in the library (`ProgramLogic/Formula/`). A library reasons about
its fragments by one law, the *local reduction law*, so it is proved once and holds at every
world that has them. The pattern of fragments, their installation and the local reduction law
follows the extensible syntax of CRIS-lean (https://github.com/snu-sf/CRIS-lean, commit ab32103,
`CRIS/CRIS/Lib/SAT.lean`; see the repository `NOTICE`). The language is not a third foundation,
and it has no flat realization: it is one layer above the combination, proved from §2 to §4.

### The key concepts

**Fragments and signatures** (`ProgramLogic/Formula/Syntax.lean`, which also holds the level,
the reading and the local reduction law below). A *fragment* (`Fragment`) is a type of
operations and, for each operation, the type of the positions of its children: the separating
conjunction has two positions, a pure fact none, a quantifier over a type one for each element.
A *signature* (`Signature`) is a family of fragments, one at each slot.

**A formula** has three kinds of nodes.

```lean
inductive Form (Mask Expr Val) (S : Signature) (X)
  | native (p : X)                                  -- a proposition of the rank, stored natively
  | call (E : Mask) (e : Expr) (Q : Val → Form ..)  -- a claim, read at the knowledge
  | node (i : S.Slot) (o : (S.part i).Op)           -- an operation of the fragment at the slot i,
      (kids : (S.part i).Pos o X → Form ..)         --   with a formula at each of its positions
```

`X` is the carrier of the rank: the predicates on the world below it. The formulas are the labels
of a formula world: its family of labels is `Form Mask Expr Val S` itself, so a label of rank `r`
is a formula over `Carrier B GF r`, and the native leaf is the native label of the family
(`Form.nativeLabel`). A *claim* (`Claim`) is a mask code, an expression and a postcondition
formula, so a postcondition may contain call leaves: a claim may return a claim, and a library
forms the claim of its own code. A claim is a constructor of the syntax and not an operation of a
fragment. A fragment is *in* a signature (`FragmentIn`) when it is the fragment at one of its
slots; then a library forms its nodes without naming the slot (`Form.put`).

**A level** (`Level`, at a rank `r`) gives a signature its meaning: an *algebra* for each slot,
what the mask codes mean (sets of names below `succ r`), and how the formulas of the other ranks
are read (`rest`), a native leaf as its lift (`Level.rest_native`). An *algebra* (`Algebra`)
gives the meaning of each operation of a fragment from the formulas of its children *and* their
meanings (`run`), and it fits at `succ r` when the meanings do (`fits`). Most operations use the
meanings: `∗` is the separating conjunction of the meanings of its children. An operation may
instead observe a formula, as the handle of an invariant observes the formula that the invariant
holds.

**The reading** of a formula at a knowledge `G` (`Level.eval`):

    native p    ↦  lift r p
    call E e Q  ↦  G ⟨E, e, Q⟩
    node i o k  ↦  the algebra of the slot i, on the formulas k and their readings

An algebra never sees the knowledge, so a reading depends on the knowledge only at its call
leaves, and a call leaf reads as the claim itself, at every knowledge (`Level.read_call`, by
`rfl`). The interpretation of a level at `G` (`Level.interp`) reads the formulas of rank `r` by
`Level.eval` and those of the other ranks by `rest`. The *claims of a level* (`Level.claims`,
`ProgramLogic/Formula/Formula.lean`) are the claims of §3 at its decoder, with their
postconditions read by `Level.eval`, over the names below `succ r`. Every notion of a level is
taken against an ambient call specification `J`, as in §3: its global knowledges
(`Level.Global L J G`), what is known (`Level.known L J`), the weakest precondition at what is
known (`Level.wp L J E e Q`) and the plain weakest precondition of a claim (`Level.plainWp L J c`).
The examples pass `∅`, and `Examples/ProgramLogic/Formula/World.lean` keeps short names at `∅`.
At a knowledge that fits at `succ r` the reading fits there (`Level.fits_eval`), so the
interpretation is stratified at such a knowledge (`Level.stratified`). That is the hypothesis
that the induction of §4 supplies: when the program parameters fit below `succ r`, the claims of
a level are at the level `succ r` (`Level.atLevel`), so, against a `J` that preserves fitting at
`succ r`, every global knowledge fits at `succ r` (`Level.fits_global`), what is known included
(`Level.fits_known`). So the interpretation at what is known is stratified by an instance
(`Level.stratified_known`), and rank inference finds the rank of the weakest precondition and of
the masked update of a level (tested at the end of `Examples/ProgramLogic/Formula/World.lean`).

**Native leaves at every rank.** A native leaf reads as its lift at the rank of the level, by
`Level.eval`, and at every other rank, by `Level.rest_native`. So the interpretation of a level
reads the native leaves of every rank as their lift, at every knowledge (`Level.interp_native`;
the instance `Level.interp_readsNative`), and the rules of `invP` and `savedProp_alloc_native`
hold at every level and every knowledge. This is independent of stratification, which holds only
at a knowledge that fits, because of the call leaves. The tests are in
`Examples/ProgramLogic/Formula/NativeLeaves.lean`: `repr s True` reads as `True` at the rank of
the level, at a rank below a ground level and at a rank that a level above does not copy
(`Formula.NativeLeaves.level_interp_native_true`,
`Formula.NativeLeaves.ground_interp_native_true`,
`Formula.NativeLeaves.above_interp_native_true`).

**The local reduction law.** An algebra is *installed* at a level (`AlgebraIn`) when it is the
algebra of the level at the slot of its fragment. Then a node of the fragment reads by that
algebra, from its children and their readings (`Level.reduce`). This is the one law a library
reasons by. It states the fragments it needs by their installation and proves its rules from the
law, without unfolding the table of a level, so its rules hold at every level where its
fragments are installed. Four statements carry the library.

| Statement | Lean |
|---|---|
| a node of an installed fragment reads by its algebra | `Level.reduce` |
| a call leaf reads as the claim, at every knowledge; the reading fits at `succ r` at a knowledge that fits there | `Level.read_call`, `Level.fits_eval` |
| a known claim runs: it gives the plain weakest precondition at what is known | `Level.run`, `Level.plainWp` |
| a level of a higher rank that reads the formulas of the ranks below `succ r` by the decoder of `L` at a knowledge `K` extends the world of `L` at `K` | `Level.subWorld` |

**A code** (`Encoded L`, `Code.lean`) is a formula (`form`), its *meaning* (`pred`, a
proposition parametric in the knowledge) and the proof that the formula reads as the meaning at
every knowledge (`read`). The constructors compute the meaning: a native leaf means its
proposition (`Encoded.native`), a call leaf the claim at the knowledge (`Encoded.call`), and a
node of an installed fragment its algebra on the formulas and the meanings of its children
(`Encoded.node`, whose proof is the local reduction law). The structure is named `Encoded`
because the codes of the types that a quantifier ranges over are the binder codes below.

**Libraries of fragments.** The language itself has no operation: every fragment is a library.

- *The connectives* (`Logic.lean`) are one fragment (`logic El`, its algebra `logicAlgebra`,
  installed by `Connectives L El`). Their codes, `Encoded.fact`, `Encoded.sep`, `Encoded.wand`,
  `Encoded.disj`, `Encoded.box`, `Encoded.forall` and `Encoded.exists`, mean their connectives
  by `rfl`. The quantifiers range over *binder codes*, and `Binders.lean` gives an open library
  of them (`Ty T`): any type of data, the types of data themselves, the carrier of the rank (so a
  formula may quantify over the propositions of the rank), functions, lists, and the type
  constructors that a development adds (`TyOps`).
- *Invariants* (`Invariants.lean`) are another, as invariants are one library of ghost state in
  §2. The handle of a code `p` is the invariant at its formula, `invAt N r p.form`
  (`Encoded.handle`). It is opened and allocated at every level and every knowledge, with the
  meaning of the code at that knowledge as its body (`Encoded.handle_acc`,
  `Encoded.handle_alloc`, `Encoded.handle_alloc_self`). A native proposition has one label: the
  handle of the native code `Encoded.native P h` is `invP N P` at the same rank, by `rfl`
  (`Encoded.native_handle`). The fragment of the handles (`handles`, installed by `Handles L`)
  puts the handle into the syntax (`Encoded.inv`), so that a contract may hold invariants. Its
  algebra (`handlesAlgebra`) observes the *formula* of its child, not its meaning: the handle is
  the invariant at that formula, and its meaning does not depend on the knowledge.
- *A world* is a choice of fragments: `Level.ground` makes the level of a rank from the algebras
  of a signature, and reads the formulas of the other ranks by `defaultRest`: a native leaf as
  its lift, a call leaf and a node as `False` (`Formula.NativeLeaves.ground_interp_call`,
  `Formula.NativeLeaves.ground_interp_node`). The world of the examples
  (`Examples/ProgramLogic/Formula/World.lean`) is HeapLang at the ordinal ranks, with the
  connectives and the handles; its labels are its formulas.

**The level above** (`Import.lean`). A level `L'` of a higher rank is above a level `L` with the
ambient call specification `J` (`Level.Above L J L'`) when its formulas of the ranks below
`succ r` read as `L` reads them at what is known against `J` and its mask codes read as larger
sets of names. Every world of `L'` then extends the world of what is known at `L`
(`Level.Above.subWorld`). A claim of `L` is promoted to a claim above whose postcondition is a
native leaf holding its reading at what is known at `L` (`Level.promote`). When the program
parameters fit below `succ r` and `J` preserves fitting there, that leaf reads above as the
postcondition below (`Level.Above.post_eq`), a plain weakest precondition at what is known at `L`
gives the promoted claim known above against every `J'` that contains `J`
(`Level.Above.import_plain`), and the imported claim runs above with the postcondition below
(`Level.Above.run`). `Level.above L J H hr` makes such a level from the algebras `H` of the
signature at the higher rank, in one line, for a `J` that preserves fitting at `succ r`
(`Level.above_above`). It reads the formulas of the ranks
below `succ r` as `L` reads them at what is known, and those of the other ranks by
`defaultRest` (`Level.above_rest_of_lt`, `Level.above_rest_of_not_lt`): a formula of a rank
below keeps its reading at what is known at `L` (`Formula.NativeLeaves.above_interp_below_call`),
and at a rank between the two, which it does not copy, a native leaf reads as its lift and a call
leaf as `False` (`Formula.NativeLeaves.above_interp_call`). Its mask codes read as the names
that `L` reads together with all the names of the ranks from `succ r` to the higher rank. So no
mask code above leaves out an upper namespace, and a coded claim cannot run above with an upper
invariant open. A level whose mask codes are sets of names, each read at a rank as its part below
it, has every mask and is above `L` all the same.
Both statements are in `Examples/ProgramLogic/Formula/ExactMasks.lean`
(`Formula.ExactMasks.not_mask_subset_diff`; `Formula.ExactMasks.project_mask`,
`Formula.ExactMasks.project_above`).

### Writing a contract

Which path a user takes depends on what the stored body needs.

| Need | Path |
|---|---|
| a body that fits at the rank that stores it | `invP`, `savedProp_alloc_native`, or `Encoded.native` in a code |
| a body that mentions known calls, or needs a formula | `Encoded` and its constructors; the handle `Encoded.handle`, `Encoded.inv` |
| an operation the language lacks | a fragment with its algebra, installed in the signature |
| a library of ghost state of its own, or a backend | a family of labels of its own, with `invAt` and `Storable` |

Program proofs are written in `IProp`, and an ordinary formula client meets `Encoded` before the
label interface: it writes no label by hand.

The queue is the worked example of the layers. The lock is proved at any label `x` that its
decoder reads as the body of the lock, of any family, with the handle `invAt N r x`
(`QueueLibrary.Lock.Access.of_invAt`, `QueueLibrary.Lock.lockInvAt_alloc`;
`Examples/ProgramLogic/Modules/QueueLibrary/Lock.lean`). The queue whose tasks are known claims
is proved for any family of claims whose decoder reads such a label as the body of the lock over
the queue's content at every global knowledge (`QueueLibrary.TaskQueue.Layout`, its field
`read`; `QueueLibrary.TaskQueue.Layout.submitG`, `QueueLibrary.TaskQueue.Layout.worker`,
`QueueLibrary.TaskQueue.init`; `Examples/ProgramLogic/Modules/QueueLibrary/TaskQueue.lean`). In
the formula world the label is the formula of a code: the body is written once with the
constructors of codes (`Modules.Queue.bodyCode`), and the equation of the layout is the reading
of the code at its own rank followed by its field `read` (`Modules.Queue.layout`, by
`Level.interp_self` and `Encoded.read`; `Examples/ProgramLogic/Modules/Queue.lean`). No label
appears in the contracts of the queue.

A library writes a contract once, as a code, and its users work with the meaning.

*A code carries its reading.* The meaning is a field of the code, not an index of its type, so
the constructors compute it: `(Encoded.native R hR).sep (Encoded.call c)` means `R ∗ G c` by
`rfl`. An index would have to be found by unification, also under the binders of the
quantifiers, where higher-order unification fails. A library states a meaning in the form its
users destructure, and the statement is checked by computation (`Encoded.stated`). The formula
and the proof that it reads as the meaning are built together: each constructor composes the
proofs of its children by the local reduction law, so no contract has a reading proof of its
own. The contract of a list of cells is one definition, by `Encoded.bigSep`, and its equations
hold by `rfl` (`Formula.CellList.cells`, `Formula.CellList.cells_cons`). At every knowledge
the invariant of a code opens to its meaning there (`Encoded.handle_acc`), and a claim whose
postcondition is a family of codes runs with their meanings at what is known
(`Encoded.execute`); with a resource, it gives the claim about its expression at a larger mask
whose codes follow, by their meanings, from its own and the resource
(`Encoded.known_consequence`).

*Fragments are found by instance search.* A library names the fragments it needs by their
installation (`FragmentIn`, `AlgebraIn`; bundled, `Connectives L El` and `Handles L`), so
`p.sep q` finds its slot and its algebra in whatever world the library is linked. The side
condition under which what is known at a level fits at `succ r`, that the program parameters fit
below it (`ProgramRank`, `RankLe`; `Level.fits_known`), is found the same way.

What a library owes for each kind of extension:

| To add | Use | Owe |
|---|---|---|
| a proposition of the rank | a native leaf, `Encoded.native` | that it fits at the rank |
| a claim, or a postcondition made of codes | a call leaf, `Encoded.call`, `Encoded.claim` | nothing |
| a connective | `Encoded.sep`, `Encoded.wand`, …, where the world installs `Connectives` | nothing |
| a quantifier over a type of data | `Encoded.existsData`, `Encoded.forallData` | nothing |
| a type constructor to quantify over | a tag of `TyOps` | the positions of its arguments and its action on types |
| a contract by recursion | a recursion that returns codes, as `Encoded.bigSep` | nothing; its equations hold by `rfl` |
| the handle of an invariant | `Encoded.inv`, where the world installs `Handles` | the meaning of the child, to allocate the invariant |
| an operation of its own | a fragment, its algebra and `Encoded.node` (`Formula.Encoded.and`) | that the algebra fits at `succ r` when the meanings of the children do; a rule of replacement (`Moves`) for its algebra, if its code is to be replaced |

*What is not automated.* No tactic turns a proposition into a code: a contract is written with
the constructors. A native leaf needs a proof that its proposition fits (`HasRank.fits`, where
instance search finds the rank). That the meaning of a code moves along a polarity is proved by
the rules of its connectives (`Moves`), and not found by instance search. At a knowledge other
than what is known, the postcondition of a claim is read by rewriting with the field `read` of
its codes. Each level gives its own algebras; no table of algebras is shared by the levels of
several ranks. The formulas over a carrier are in the universe of the carrier, with no lifting,
and where unification stops at a maximum of universes they are given by hand
(`ProgramLogic/Formula/Syntax.lean`). The binder codes put a type of data one universe below the
carrier, so a world at the ranks `Nat`, a tower in `Type`, gives its own binder codes to
`Connectives`; the world of the examples is at the ordinal ranks.

### What a user gets

An author of a library proves it once, at an abstract signature. The callback of §3 is proved at
every level of rank `0` of a HeapLang world whose signature has the connectives installed, by the
local reduction law alone (`Examples/ProgramLogic/Formula/Client.lean`). Its closed theorem says
that the program is safe from the empty heap, and it mentions no syntax, knowledge or world
(`Formula.Client.exchange_safe`). Linking is instantiation: `Link.lean` assembles a signature
that the author did not know, and the theorem holds there (`Formula.Link.safety`) as it holds at
the world of the examples. No theorem relates two worlds.

The modules of a task queue (`Examples/ProgramLogic/Modules/`) are verified apart, one role each.
Their contracts are structures of `Prop` over an abstract weakest precondition, queue handle and
task predicate (`Contracts.lean`); a module takes the contracts it needs as hypotheses, and a
link is the application of a theorem. The contracts are safety contracts: they say that what runs
is safe and, if the main thread returns, what it returns. A backend that discards every task
satisfies them.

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
tasks together (`Modules.RegistrationPair.register_pair`, `Modules.RegistrationPair.main_safe`). The
same client proof links with it and with a second backend, the mailbox, which uses ranks alone
and admits no registration (`Modules.MailboxLimit.no_registration`). The gate checks this by
imports: rule R6 lists every module of `Modules/` with its foundation, and the contracts, the
clients, the bodies of the callbacks and the providers use neither.

### Positions and replacement

A claim occurs alone (*positive*), on the left of a wand (*negative*), or on both sides of one
(*mixed*). The rule for each needs no formula: they are rules of any family of claims, against
any ambient call specification `J` (`ProgramLogic/Knowledge/Positions.lean`). Write `K` for what
is known and `W c` for the plain weakest precondition of `c` at what is known: the judgment
against `J` alone, which runs no claim (`Claims.plain`). At a level these are `Level.known L J`
and `Level.plainWp L J c`, and `Level.run` is `K c ⊢ W c`: the rules of `Claims` hold there as
they are, and a code reads as its meaning at every knowledge (`Encoded.read`).

| Position | Introduction | Elimination |
|---|---|---|
| positive, `K c` | `P ⊢ K c` if `P` gives the validity of `c` at every global knowledge (`Claims.known_intro`), or its plain weakest precondition at every one (`Claims.known_of_plain`) | `K c ⊢ W c` (`Claims.known_pwp`) |
| negative, `K c -∗ P` | from `W c -∗ P`, since `K c` runs (`Claims.known_pwp`) | `(K c -∗ P) ⊢ (D -∗ P)` if `D ⊢ K c` (`Claims.negative_elim`) |
| mixed, `K a -∗ K b` | `F ⊢ K a -∗ K b` if `F ∗ G a` gives the validity of `b` at every global `G` (`Claims.mixed_intro`) | `(K a -∗ K b) ⊢ (D -∗ W b)` if `D ⊢ K a` (`Claims.mixed_elim`) |

*Replacement* extends these rules from one claim to a whole *predicate of the knowledge*: a
proposition `P G` that mentions claims at the knowledge `G`, such as the meaning of a code. It is
a judgment about `P` alone and needs no syntax, so it is in the knowledge foundation
(`ProgramLogic/Knowledge/Replacement.lean`). It has to be outside the syntax, too: the syntax is
open, and a traversal of the formulas would not know the operations that a library adds. A
*polarity* (`Polarity`) gives the claims in a positive position and those in a negative one; a
claim in a mixed position is in both. `P` *moves along* a polarity (`Moves s P`) when `P G` gives
`P G'` for every `G'` such that `G c` gives `G' c` at the positive claims and `G' c` gives `G c`
at the negative ones, all under a context `□ Q`. The context is persistent and affine in every
BI, so the rules need no affinity. There is one rule per connective, and the left of a wand moves
along the flipped polarity (`Moves.sep`, `Moves.wand`, …). A known claim gives its plain weakest
precondition, `K c ⊢ W c`: it runs. The converse, `W c ⊢ K c`, is a *bridge*. It holds in
special cases and fails in general (the limits below), so at each sign one direction is free and
the other needs a bridge. To *withdraw* is to replace what is known by the plain weakest
preconditions at what is known, and to *deposit* is the converse:

| Predicate | Withdraw | Deposit |
|---|---|---|
| `K a` | free | a bridge at `a` |
| `K a -∗ R` | a bridge at `a` | free |
| `K a -∗ K b` | a bridge at `a` | a bridge at `b` |

| Rule | Statement |
|---|---|
| `Claims.withdraw` | `P K ⊢ P W`, given a bridge at every negative claim |
| `Claims.deposit` | `P W ⊢ P K`, given a bridge at every positive claim |
| `Claims.rel_withdraw`, `Claims.rel_deposit` | the same under a persistent context `□ Q` that gives the bridges |
| `Claims.positive`, `Claims.negative` | the same with no bridge, when no claim has the sign that needs one |
| `Claims.Global.positive`, `Claims.Global.negative` | with no negative claim, `P` goes from what is known to every global knowledge; with no positive claim, back |

In the first table, the eliminations and the introduction of a negative position are cases of
these rules, or of a move between any two knowledges related along the polarity (`Moves.elim`),
at one claim or at a wand between two (`Examples/ProgramLogic/Knowledge/Replacement.lean`).

For codes the rules are the same: the meaning of every constructor unfolds by `rfl` to its
connective (that of `Encoded.bigSep` to a `[∗list]`, `Moves.bigSepL`), so they apply to the
meaning `p.pred` itself. A native leaf, and the handle of a code whatever its child, do not
depend on the knowledge and move along every polarity; a call leaf moves where its claim is
positive.

| Constructor | Rule |
|---|---|
| `Encoded.native`, `Encoded.inv` | `Moves.const` |
| `Encoded.call` | `Moves.claim` |
| `Encoded.fact` | `Moves.pure` |
| `Encoded.sep`, `Encoded.wand`, `Encoded.disj` | `Moves.sep`, `Moves.wand`, `Moves.or` |
| `Encoded.box` | `Moves.intuitionistically` |
| `Encoded.forall`, `Encoded.exists`, `Encoded.forallData`, `Encoded.existsData` | `Moves.forall`, `Moves.exists` |
| `Encoded.bigSep` | `Moves.bigSepL` |
| `Encoded.stated` | the rules of the stated meaning |
| `Encoded.node` of another fragment | the rules of the meaning that its algebra gives |

A formula read at two knowledges is moved by rewriting both readings to the meaning (the field
`read` of the code) and moving the meaning. There is no calculus of codes beside this one. At a
level, `Level.withdraw` and `Level.deposit`, and with no bridge `Level.positive` and
`Level.negative`, withdraw and deposit any predicate of the knowledge that moves, the meaning of a
code among them.

Three judgments are kept apart: *interpretation* (what a formula reads as), *replacement* (which
knowledge may replace another in a predicate of the knowledge), and *the right to establish a
claim* (`Claims.known_intro`, `Claims.known_of_plain`, `Claims.mixed_intro`). A code is read
whether or not its meaning moves; a move neither proves a predicate nor establishes a claim; and
the bridges are hypotheses. Replacement does not go into the postcondition of a claim: a call
leaf is replaced as a whole, and its postcondition is read at what is known when the claim runs.
A claim returned by a claim is replaced by a second move, after the run
(`Examples/ProgramLogic/Formula/Decorator.lean`, `Formula.Decorator.withdraw_run`).

### The limits

- *The weakest precondition at what is known is not a known claim.* A known claim gives it; the
  converse fails, because what is known is consistent and not a fixed point (§3). A known claim
  is valid at every global knowledge, the top one included, where every claim is `True`. An
  invariant whose body is the claim of a cell, as a call leaf, gives at what is known the plain
  weakest precondition of a load from the cell; at the top knowledge its body reads as `True`,
  and on the empty heap the load is stuck (`Formula.PlainNotKnown.not_known_of_plain`). For a
  claim at the full mask, the plain weakest precondition at what is known gives the known claim
  exactly when the known claim is provable from nothing. So it fails for the task `(λ _, !#x) #()`
  with the postcondition `True`, whose β-redex takes a step on every heap, and no knowledge equals
  its own plain weakest preconditions or its own validity in the formula world
  (`Formula.PlainNotKnownTask.plain_entails_iff`, `Formula.PlainNotKnownTask.not_known_of_plain`,
  `Formula.PlainNotKnownTask.ne_plain`, `Formula.PlainNotKnownTask.ne_valid`). The invariant of
  the cell does give that task (`Formula.PlainNotKnownTask.known_of_cellInv`).
  So there is no bridge in general, and neither negative elimination nor mixed introduction holds
  from plain weakest preconditions. For the same reason the world at the top knowledge does not
  extend the world at what is known (`Formula.NoSameRankImport.not_subWorld_top`): a closed
  result is imported only by a level of a higher rank. A weakest precondition is made of masked
  updates, and an update that takes its world and gives it back is neither monotone nor antitone
  in the world (`Limits.WorldUpdate.not_monotone_worldUpd`,
  `Limits.WorldUpdate.not_antitone_worldUpd`), so no rule moves a weakest precondition along an
  order on decoders: the plain one at what is known is the known claim when every global world
  extends the world at what is known and the postconditions follow (`Claims.stable_call`).
- *No rewriting under an operation that observes a formula.* At every knowledge the formula of a
  code reads as its meaning, so a proof may rewrite a goal by the meaning. It may not replace a
  child, under an operation that observes it, by another formula with the same meaning: two
  formulas that read alike at every knowledge are distinct labels, with distinct registry tags
  (`Formula.NoRewriteUnderHandle.equal_reading_distinct_tags`). A proof keeps the formula of a
  handle as it was allocated. Likewise a fragment installed at two slots of a signature gives
  formulas with equal readings and different codes, and a handle observes the code.
- *One world, one signature.* A world fixes its signature when it is made, and nothing moves an
  allocated name from one world of a rank to another; the level above is the only relation
  between worlds.
- *The level above does not serve the calls of the level below.* A known claim of `L` against `J`
  is a known claim above against every `J'` that contains `J`, through its plain weakest
  precondition (`Claims.known_pwp`, `Level.Above.import_plain`). `Level.Above.import_known` is
  more general: each call of `J` is a call of `J'` or a run of a claim known above. The second
  case has no instance with `Level.above`: that level is made from `J`, its formulas of the ranks
  below read at what is known at `L` against `J`, so `J` cannot be stated with the tokens of the
  level above. A
  lower level calls code above through an ambient specification that is closed at the end
  (`Examples/ProgramLogic/Formula/Ambient.lean`: `Formula.Ambient.call_above`,
  `Formula.Ambient.main_safe`).
- *Registration admits no body that opens an invariant it names.* The proof of a registered
  callback is uniform in the registry, the domain and the decoder, so it has no rule to open an
  invariant that it names: at an arbitrary decoder the label of an invariant means nothing in
  particular. It may run a task admitted directly that opens one. Such a task is proved against
  the global knowledge directly, as a known claim, and put into the queue by `Send`
  (`Modules.QueueLink.scheduleExchange`).
- *Partial correctness only.* The claims of a level are those of the partial judgment; the
  claims of total correctness have no formulas.

## 6. What to expect from the code

**Size.** 137 files and about 21,800 lines of Lean 4, with no `sorry` and no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. One command, `scripts/check-all.sh` in
`no-step-index/`, builds the package and checks this for every declaration of the package; it
also checks the layering and the declarations cited in the documents. The README lists the main
theorems for the reader.

| Part | Files | Lines | What it is |
|---|---|---|---|
| `Model/` | 40 | 6,000 | the logic, the tower, ghost state, knowledge, and the libraries on them. It has no notion of a program. |
| `ProgramLogic/` | 24 | 5,400 | the weakest precondition against a call specification, the closing of a call specification, the guard, claims, their positions and replacement, and the formula language above the combination. It is general in the language. |
| `HeapLang/` | 7 | 1,100 | the instance. |
| `Examples/` | 65 | 9,200 | tests, more than a third of the code. |

`NoStepIndex/Theory.lean` imports the theory, in the order of this document; it is the entry of
the library, and `NoStepIndex.lean` adds every example.

**The separation is checked.** Every directory of the theory has one foundation, and the layer
check (`scripts/check-layers.py`, rule R6) fails when a module reaches the other one.

| Foundation | Directories |
|---|---|
| neither | `Model/Order/`, `Model/Logic/`, `Model/Inv/`, `ProgramLogic/Coinduction/`, `ProgramLogic/Judgment/` |
| ranks | `Model/Tower/`, `Model/Ghost/`, `Model/InvTower/`, `Model/Heap/`, `ProgramLogic/Ranks/`, `HeapLang/` |
| knowledge | `Model/Knowledge/`, `ProgramLogic/Knowledge/` |
| both | `Model/Combined/`, `ProgramLogic/Combined/`; the layer above them, `ProgramLogic/Formula/` |

Of the 71 modules of the theory, 33 use neither foundation, 18 ranks alone, 11 knowledge alone,
and only 9 both, seven of them the formula language. Two consequences are worth noticing. The
weakest precondition and its adequacy (`ProgramLogic/Judgment/`) use neither. They are written
against an abstract registry of invariants (`Model/Inv/Registry.lean`), which has two models, the
tower and the flat world, and adequacy holds at any world with a registry, from a proposition
that holds together with the registry at its start (`Initial`; `pwp_adequacy`,
`ProgramLogic/Judgment/Adequacy.lean`). Each model proves that premise for the ownership of a
valid base (`initial_ownBase` on the tower, `Flat.initial_ownB`), so HeapLang on the tower
(`pwp_adequacy_heap`) and the flat world (`Foundations.CallbackFlat.flat_safety`) are two
instances. Ownership through a component (`Model/Logic/Own.lean`) is in the logic too; the tower
only says where each component fits.

**What is important.** The 28 files that the review guide marks ★ carry the design, about
5,300 lines, a quarter of the package.
In reading order:

| File | Lines | Read |
|---|---|---|
| `Model/Tower/World.lean` | 322 | the docstring and `World` |
| `Model/Tower/Fits.lean` | 317 | `Fits`, `Fits.iff_exists_lift`, `lift_repr` |
| `Model/Ghost/Labels.lean` | 182 | `dec`, `Stratified`, `NativeLabel`, `ReadsNative`, `storable_nativeOnlyDec_iff`, `WithNative.storable_extend_iff` |
| `Model/Ghost/Saved.lean` | 174 | `savedProp_alloc`, `savedProp_agree` |
| `Model/InvTower/Invariants.lean` | 232 | `invAt`, `invP_alloc`, `invP_acc`, `not_fits_invAt` |
| `Model/InvTower/Below.lean` | 176 | `below`, `DecBelow`, `fits_wsat` |
| `Model/Knowledge/Knowledge.lean`, `BIKnowledge.lean` | 172 | the first whole; then `known_intro`, `known_fix` |
| `Model/Knowledge/Cut.lean` | 63 | `knownAt`, `Lattice.consistent_iff_exists_knownAt` |
| `Model/Combined/Support.lean` | 98 | whole |
| `ProgramLogic/Judgment/CallSpec.lean` | 235 | `CallSpec`, its laws and its order |
| `ProgramLogic/Judgment/Closure.lean` | 331 | `wpStep`, from `wpPre`, and `wpClo` |
| `ProgramLogic/Judgment/Judgment.lean` | 421 | `gwp`, `gwp_cofix` |
| `ProgramLogic/Coinduction/GPaco.lean` | 361 | `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le` |
| `ProgramLogic/Judgment/Call.lean` | 128 | `CallSpec.gwp_call_le`, `CallSpec.pwp_close` |
| `ProgramLogic/Knowledge/Claims.lean` | 353 | `Claims.valid`, `Claims.Consistent.pwp_close`, `Claims.known_pwp` |
| `ProgramLogic/Combined/AtLevel.lean` | 107 | `Claims.AtLevel.fits_known`, by `fits_wpStep` |
| `ProgramLogic/Formula/Syntax.lean` | 304 | the layer above (§5): `Level.eval`, `Level.reduce`, `Level.read_call`, `Level.fits_eval`, `Level.interp_native` |
| `ProgramLogic/Formula/Formula.lean`, `Code.lean` | 287 | `Level.known`, `Level.run`; `Encoded` |
| `HeapLang/Adequacy.lean` | 81 | `pwp_adequacy_heap`: what a closed theorem says |
| the three files of `Examples/Model/Foundations/` and the four of `Examples/ProgramLogic/Foundations/` | 980 | each foundation alone, then the two together |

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
- `ProgramLogic/Judgment/` beyond the files above: the program step (`Core.lean`), simulation and
  monotonicity in the world, linking with a hidden library (`Link.lean`), adequacy at any world
  with a registry, and the total judgment. `ProgramLogic/Ranks/`: the judgment over the names
  below a rank, and its rank.
  `ProgramLogic/Knowledge/ClaimsTotal.lean`: claims of total correctness, closed by a measure.
- `HeapLang/`: the heap laws, evaluation contexts by instance search, the tactics, and adequacy
  from the empty heap.

**The layer above, to read next** (§5): after `Syntax.lean`, `Formula.lean` and `Code.lean`,
`ProgramLogic/Formula/Invariants.lean` (the fragment of the handles), `Import.lean` (the level
above), and replacement, `ProgramLogic/Knowledge/Replacement.lean`, with `Positions.lean`, whose
rules are the position table of §5. Then
`Examples/ProgramLogic/Formula/NativeLeaves.lean` (the formulas as labels, and the readings of
native leaves), `Client.lean` and `Link.lean`, and the modules verified apart,
`Examples/ProgramLogic/Modules/`: `Contracts.lean`, `Registration.lean`, `Application.lean`, and
the queue that implements them, `Queue.lean` and `QueueRegistration.lean`.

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
- A fixed list of operations. The connectives and the handles of invariants are fragments, and a
  development adds its own.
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
| family of labels | `U`, the whole type of labels of a rank, chosen by a world: `NativeOnly`, `WithNative U'`, a family of its own, or the formulas `Form Mask Expr Val S` |
| native label | the label `encode p` of a raw predicate `p`, in a family that has one for every raw predicate (`NativeLabel`); an interpretation that reads it as the lift of `p` (`ReadsNative`) stores every proposition that fits (`storable_of_fits`) |
| decoder | the function from labels to propositions, `dec D`, for an interpretation `D` of the labels: `dec D ⟨r, x⟩ = D r x` |
| stratified | an interpretation in which the meaning of every label of rank `r` fits at `succ r` |
| `below b` | the invariant names of rank below `b`; a masked update or a weakest precondition over `below b` opens the invariants of rank below `b`, and it can be stored at `b` |
| fits below `b` | of a decoder: the meaning of every label of a rank below `b` fits at `b` (`DecBelow`); what world satisfaction over `below b` asks of its decoder |
| invariant at a label | `invAt N r x`: a name of rank `r` in the namespace `N` is registered with the label `x`, and its body is the meaning `D r x` of the label; `invP N P` is the invariant at the native label of `P` |
| claim | an index `c : C` of a stored specification, for instance "this value is a task"; in the formula language, a mask code, an expression and a postcondition formula |
| knowledge | a family `G : C → PROP`: a guess at what the stored claims mean |
| validity | the specification as a map `V` on knowledges, with no law |
| consistent | `G ≤ V G`: every claim of `G` is valid at `G` |
| generated, or global, knowledge | a knowledge obtained from `⊤` by `V` and meets; what a proof of a claim is given |
| what is known | `known V`, the meet of the generated knowledges |
| known claim | `K c`, a claim of what is known; it gives the plain weakest precondition of `c` at what is known |
| cut | a knowledge `u` at which the world of knowledge is closed; `knownAt u V` is what is known there |
| guard | a step of the program or a call of the ambient specification, after which a proof may call the claims of its own knowledge; over a consistent knowledge the judgment that may call them is one against the ambient specification alone (`Claims.Consistent.pwp_close`) |
| call specification | the specification of the operations of a component as calls: a call at a mask, its precondition and the values it returns, with four laws (`CallSpec`); a step of the weakest precondition is a step of the program or a call of its specification in an evaluation context (`CallSpec.call`); the union `C ∪ C'` has the calls of both |
| interface | the operations that a program uses without implementing them; the interface of the weakest precondition is a call specification, and a closed program is against the empty one, which has no call |
| ambient call specification | what the stored code of claims calls and their knowledge does not implement; claims are valid against it, and the judgment relative to a knowledge `G` is against its union with the licence of `G` (`Claims.iface`) |
| licence | the call specification "run a claim" at a knowledge `G`: from `G c`, the expression of `c` returns values that satisfy its postcondition (`Claims.runSpec`); the judgment relative to `G` is against the licence joined with the ambient specification |
| closing a call specification | if each call of `C` takes one step of the judgment against `J` into the judgment against `C ∪ J`, that judgment is one against `J` (`CallSpec.pwp_close`); the licence of a consistent knowledge is closed in this way |
| plain weakest precondition | the weakest precondition of a claim at a knowledge, against the ambient specification alone: it runs no claim (`Claims.plain`) |
| weakest precondition at what is known | at a level, the weakest precondition over its domain at the decoder of what is known, against the ambient call specification (`Level.wp`) |
| fragment | a type of operations of the formula language, with the positions of the children of each (`Fragment`) |
| signature | a family of fragments, one at each slot (`Signature`); a world fixes it |
| formula | a label of a formula world: a tree of native leaves, call leaves and nodes (`Form`) |
| native leaf, call leaf, node | a proposition of the rank stored as it is, the native label of a formula world; a claim, read as itself at the knowledge; an operation of a fragment over formulas |
| algebra | the meaning of the operations of a fragment at a rank, from the formulas of the children and their meanings (`Algebra`) |
| level (of formulas) | at a rank `r`, an algebra for each slot of a signature, the meaning of the masks and the reading of the formulas of the other ranks, a native leaf as its lift (`Level`) |
| installed | an algebra is installed at a level when it is the algebra of the level at the slot of its fragment (`AlgebraIn`) |
| local reduction law | a node of an installed fragment reads by its algebra (`Level.reduce`); the one law a library of fragments reasons by |
| reading | what a formula means at a knowledge (`Level.eval`) |
| code, meaning | `Encoded L`: a formula, its meaning (a proposition parametric in the knowledge), and the proof that the formula reads as the meaning at every knowledge |
| level above | a level of a higher rank that reads the formulas of the ranks below as a level reads them at what is known against an ambient call specification, with larger masks (`Level.Above`); `Level.above` builds one from algebras |
| position | where a claim occurs: alone (positive), left of a wand (negative), on both sides of one (mixed) |
| polarity | the claims in a positive position and those in a negative one of a predicate of the knowledge (`Polarity`) |
| moves along | a predicate of the knowledge moves along a polarity when it is preserved by replacing the knowledge, upward at the positive claims and downward at the negative ones (`Moves`) |
| withdraw, deposit | in a predicate that moves along a polarity, replace what is known by the plain weakest preconditions at what is known, or back, with a bridge at the claims of the sign that needs one (`Claims.withdraw`, `Claims.deposit`) |
| bridge | from the plain weakest precondition of a claim at what is known to the known claim, `W c ⊢ K c`; it fails in general |
| registration | the rule by which a callback whose body is safe at every instance of the program logic, uniformly in the registry, the domain and the decoder, is a task |

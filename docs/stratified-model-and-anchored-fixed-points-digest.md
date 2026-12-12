# The semantic stratified model and anchored fixed points: a digest

This digest explains two ideas to a reader who knows Iris.

1. **The semantic stratified model** is a model of higher-order concurrent separation logic
   with no step index and no later modality. Invariants store propositions, opening an
   invariant gives its body, and the weakest precondition is an ordinary fixed point.
2. **Anchored fixed points of antitone maps** are a short piece of order theory. They give
   back one kind of self-reference that the model does not have: a contract that says "safe
   against every valid peer", where "valid" means the contract itself.

Part 3 says how the two fit together. Every claim about the model and the theory is proved in
Lean in `no-step-index/`, with no `sorry` and no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`. Names in `code font` are definitions and theorems there. The last section lists
the longer documents.

## Part 1. The semantic stratified model

### 1.1 What step-indexing is for

In Iris an invariant stores a proposition. A proposition is a predicate on resources. The
resources include the registry of invariants, and the registry holds propositions. So the type
of propositions would have to satisfy

    iProp  ≅  Resources(iProp) → Prop

No set satisfies this, by a cardinality argument. Iris solves the equation approximately. Truth
is indexed by a number of steps, and stored content is known only one step later. The later
modality `▷` records the delay, and every use of stored content pays for it:

- opening an invariant with body `P` gives `▷ P`;
- two saved propositions with one name agree only as `▷ (P ≡ Q)`;
- recursive definitions must be guarded by `▷`, and loops are proved by Löb induction;
- the adequacy proof strips one later per program step.

(Transfinite Iris, on which Lantana is built, indexes by ordinals instead of numbers and keeps
the later.)

The model below has no index and no `▷`. What it restricts instead is which proposition may be
stored where.

### 1.2 The construction: a world built in layers

The circle is cut by building the resource world layer by layer. Fix a well-founded linear
order of **ranks**: the natural numbers, or the ordinals. There is one invariant registry per
rank, and the registry of rank `r` stores predicates on the part of the world *below* `r`:

    registry 2 :  name ↦ predicate on (base, registry 0, registry 1)
    registry 1 :  name ↦ predicate on (base, registry 0)
    registry 0 :  name ↦ predicate on (base)
    base       :  the heap and first-order ghost state

Formally, by recursion on the rank `r`:

    H r       = B × (the registries of the ranks below r)      the world below r
    Carrier r = H r → Prop                                     what registry r stores
    World     = B × (the registries of all ranks)
    iProp     = upward-closed predicates on the valid elements of World

Each line mentions only ranks that are already built, so this is an ordinary definition by
well-founded recursion. Nothing is approximated, and nothing is indexed by steps. Limit ranks
need no special treatment: registry `ω` stores predicates on the base and all the finite
registries.

A proposition is a predicate on one world. "Upward closed" means that it stays true when the
world gains resources, as in any affine separation logic. The connectives are the standard
ones, and entailment is inclusion. Two consequences:

- Propositions that entail each other are equal. Equivalent propositions can be exchanged
  anywhere, including inside invariants.
- There is no later. The `BI` interface of Iris-Lean asks for one, so it is interpreted as
  `True`, and it is used nowhere. The Iris proof mode works unchanged.

*In Lean:* `Pred` (`Model/Logic/Pred.lean`); `Carrier`, `Hlt`, `World` (`Model/Tower/World.lean`); `IProp`
(`Model/Tower/IProp.lean`).

### 1.3 The storage test `Fits`

Which propositions may be the body of an invariant of rank `r`? Registry `r` stores predicates
on the world below `r`. Let `proj r` be the projection that forgets the registries of rank `r`
and above.

> **`Fits r P`**: the proposition `P` cannot tell apart two valid worlds that agree below `r`.

This is the exact condition. `Fits r P` holds if and only if `P` is the lift of a predicate on
the world below `r`, and that predicate is then unique (`Fits.iff_exists_lift`, `lift_repr`).
So `P` can be stored at rank `r` precisely when it fits there.

For example, the handle of an invariant of rank `r` is a piece of registry `r`. A world with
the handle and a world without it can agree below `r`, so the handle does not fit at `r`. It
fits at `r + 1`.

| Proposition | Fits at |
|---|---|
| A pure fact, a points-to `l ↦ v`, first-order ghost state | every rank |
| `P ∗ Q`, `P -∗ Q`, `∀ x, P x`, `∃ x, P x`, a basic update | any rank at which the parts fit |
| The handle `inv N P` of an invariant of rank `r` | `r + 1`, and not `r` |
| A masked update or a `wp` that uses the invariants of rank below `b` | `b` |
| `∃ n, flag n`, where `flag n` is a token in registry `n` | `ω`, and no finite rank |

If `P` fits at `r`, it fits at every higher rank.

This is where the name comes from. The model is **stratified**, because the world has ranks.
The stratification is **semantic**, because a rank belongs to what a proposition means and not
to how it is written. There is one type `iProp`, with the usual notation. There is no separate
syntax or datatype of proposition codes for each level, as in logics that stratify
syntactically, such as Lilo. A formula that mentions a high registry but is equivalent to a low
proposition fits low. In practice the rank is found by type-class search over the rules in the
table (`HasRank`), and the user rarely writes one.

*In Lean:* `Fits`, `lift`, `repr`, and the closure rules `Fits.sep`, `Fits.wand`, …
(`Model/Tower/Fits.lean`); `HasRank` (`Model/Tower/HasRank.lean`).

### 1.4 Invariants without a later

World satisfaction is the one of Iris with the later deleted. Every registered name is either
*closed*, and then world satisfaction holds its body, or *open*, and then whoever opened it
holds the body. A masked update `|={E₁,E₂}=> P` is a basic update that carries world
satisfaction along and changes the set of enabled names from `E₁` to `E₂`.

For a body `P` that fits at rank `r` and a namespace `N` of names of rank `r`:

    P  ⊢  |={E}=> inv N P                                      allocate
    inv N P  ⊢  |={E, E∖N}=> P ∗ (P -∗ |={E∖N, E}=> emp)       open, then close

Opening yields `P` itself. The handle `inv N P` is persistent and fits at rank `r + 1`, so it
can be stored in an invariant of any higher rank. Nesting invariants costs one rank per level
of nesting.

Saved propositions work the same way, and their agreement is an equality:
`savedProp k P ∗ savedProp k Q ⊢ ⌜P = Q⌝`.

*In Lean:* `wsat`, `fupd`, `inv` (`Inv/`); `invP_alloc`, `invP_acc` (`Model/Tower/Invariants.lean`);
`savedProp_agree` (`Model/Labels/Saved.lean`). The rules above are written in Iris notation. The
development has no notation for masked updates yet: there the update is `fupd` and the handle
is `invP N P`.

### 1.5 The program logic

The step functional of the weakest precondition is the one of Iris with the laters deleted. A
value satisfies its postcondition. Any other expression can take a step, and after any step the
same holds of the result and of every forked thread.

- The partial weakest precondition `wp` is the **greatest** fixed point of this functional. A
  loop is proved by **coinduction**: give a family of (mask, expression, postcondition) triples
  that is closed under one step. This replaces Löb induction.
- The total weakest precondition `twp` is the **least** fixed point. It is used by induction.
- **Adequacy is evaluation.** A proposition is a predicate on a world, so a closed proof is a
  fact about every valid world. Apply it to the initial world and follow the execution step by
  step. No steps are counted. The results are the usual ones: no reachable thread is stuck and
  the result satisfies the postcondition (`pwp_adequacy`), and with `twp` every execution is
  finite (`twp_total`).
- **A `wp` can be stored.** A `wp` that uses only the invariants of rank below `b`, with a
  postcondition that fits at `b`, fits at `b`. It can be put in an invariant of rank `b` or
  higher, and it stays valid when more invariants are added above (`fits_pwp_bot`, `gwp_cut_mono`).

The logic is instantiated for HeapLang, with tactics for stepping through programs.

*In Lean:* the weakest precondition written `wp` in this digest is `pwp`, the judgment `gwp` at
the empty hypothesis (the README says what its interface and its hypotheses are for).
`wpPre` (`ProgramLogic/Judgment/Core.lean`); `gwp`, `pwp`, `pwp_coind`, `pwp_pcoind`
(`ProgramLogic/Judgment/Judgment.lean`); `twp`, `twp_ind` (`ProgramLogic/Judgment/Total/Judgment.lean`);
`ProgramLogic/Level/Adequacy.lean`; `Model/Tower/Cut.lean`, `ProgramLogic/Level/WeakestPre.lean`; `HeapLang/HeapLang.lean`.

### 1.6 What is given up, and what comes back

**Given up:** storing a proposition at a rank where it does not fit. The predicate stored in an
invariant of rank `r` cannot read registry `r` or a higher one. So it cannot contain the
invariant's own handle. It cannot contain a `wp` that may open the invariant either, because a
`wp` that fits at `r` uses only the invariants of rank below `r` (`nspace_not_subset_cut`). In
Iris both are routine, because the later guards the reference. This is the price of dropping
the step index.

**What comes back**, in four restricted forms:

1. **Lower ranks.** A body may contain anything of lower rank: invariants, updates, and
   weakest preconditions over lower invariants.
2. **Handles as data.** A registry may also hold an *application label*. This is a piece of
   data, for example `node l φ` for "a list node at `l` whose payload satisfies `φ`". Its
   meaning is given by a *decoder* that the client fixes once. The registry stores the label
   and not the meaning, so the meaning of a label of rank `r` may mention handles of rank `r`.
   This gives recursive and cyclic structures of invariants at a single rank, such as a cycle
   of heap nodes, each protected by its own invariant that holds the handle of the next
   (`Examples/ProgramLogic/Labels/NodeInvariants.lean`).
3. **Positive recursion.** The decoder may be defined as the least or greatest fixed point of
   a monotone operator. It unfolds exactly, with no later (`Model/Labels/Block.lean`,
   `Examples/Model/Labels/Lookup.lean`).
4. **Negative self-reference**: a contract that quantifies over its own class to the left of
   an implication. This needs the theory of Part 2.

### 1.7 At a glance

| | Iris | The semantic stratified model |
|---|---|---|
| What carries an index | the truth of a proposition: a step count | the part of the world that a proposition reads: a rank |
| Body of an invariant | any proposition | a proposition that fits at the invariant's rank |
| Opening an invariant | `▷ P` | `P` |
| Agreement of saved propositions | `▷ (P ≡ Q)` | `P = Q` |
| Recursive definitions | guarded fixed points | least and greatest fixed points of monotone operators |
| Loops | Löb induction | coinduction on `wp` |
| Adequacy | strips one later per step | evaluation at the initial world |
| Self-referential invariants | any | only in the four forms of §1.6 |

## Part 2. Anchored fixed points of antitone maps

### 2.1 The problem

Take a context switch. Two coroutines share a slot. To switch, the running coroutine stores its
continuation in the slot and resumes the one parked there. The invariant of the slot should say
that the parked continuation is *valid*, that is, safe to resume. But it will be resumed with
another valid continuation in the slot. So

    Valid  =  { k  |  k runs safely against every k' in Valid }.

The general shape is `D = C(D)`, where `C(X)` is the set of objects that pass every test in
`X`. A larger `X` contains more tests, so fewer objects pass. The map `C` is **antitone**: if
`X ⊆ Y` then `C(Y) ⊆ C(X)`.

The Knaster–Tarski theorem is about monotone maps and says nothing here. An antitone equation
can fail in both ways:

- **No solution.** Take three objects, where `a` fails the test `b`, `b` fails `c`, and `c`
  fails `a`. Suppose `a ∈ D`. Then `c ∉ D`, since members must pass members. Then `b` passes
  every member, so `b ∈ D`. But `a` fails `b`. The same argument excludes `b` and `c`. The
  empty set is not a solution either, since every object passes an empty family of tests.
- **Several solutions.** Take two objects that fail each other. Both `{a}` and `{b}` are
  solutions.

So the equation alone defines nothing. The question is what extra information selects the
intended solution.

### 2.2 The theorem

Let `C` be an antitone map on a partial order. Take a candidate solution `d`, and an element
`t` called the **anchor**: a family of tests chosen in advance.

**Theorem 1.** Suppose the following three inequalities hold.

| Hypothesis | Name | Reading |
|---|---|---|
| `t ≤ d` | admissibility | the anchor tests are members |
| `d ≤ C(d)` | composition | every member passes every member |
| `C(t) ≤ d` | testing | whoever passes the anchor tests is a member |

Then `d = C(d) = C(t)`, and `d` is the only fixed point of `C` above `t`.

*Proof.* Since `t ≤ d` and `C` is antitone, `C(d) ≤ C(t)`. So `d ≤ C(d) ≤ C(t) ≤ d`, and the
three are equal. If `x = C(x)` and `t ≤ x`, then `x = C(x) ≤ C(t) = d`, and therefore
`d = C(d) ≤ C(x) = x`. ∎

How to read it:

- The anchor is a family of tests that is *legitimate* (the tests are members) and *sufficient*
  (it is already as discriminating as the whole class). Composition says that the class is not
  too large. Testing says that it is not too small.
- The theorem does not construct `d`. It certifies that an independently described `d` solves
  the equation, and it says which solution it is: the one that contains the anchor.
- In the two-object example of §2.1, the anchor `{a}` selects the solution `{a}`.

*In Lean:* the structure `Anchored C t d` holds the three hypotheses; `Anchored.eq_apply`,
`Anchored.eq_apply_anchor`, `Anchored.eq_of_eq_apply` (`Model/Contracts/Antitone.lean`). The examples
of §2.1 are `not_isKernel_triangle` and `isKernel_twoCycle_iff`
(`Examples/Model/Contracts/RelationalTests.lean`).

### 2.3 An example to keep in mind

Objects are sequences of numbers, and `u` passes the test `v` when their inner product is
nonnegative: `⟨u, v⟩ ≥ 0`. Let `D` be the sequences whose coordinates are all nonnegative, and
let the anchor `T` be the coordinate vectors `e₀, e₁, …`.

- *Admissibility.* Each `eₙ` has nonnegative coordinates.
- *Composition.* The inner product of two nonnegative sequences is nonnegative.
- *Testing.* `⟨u, eₙ⟩` is the `n`-th coordinate of `u`. If `u` passes every `eₙ`, all its
  coordinates are nonnegative.

So `D = C(D)`: a sequence is nonnegative exactly when it pairs nonnegatively with every
nonnegative sequence. And `D` is the only set with this property that contains the coordinate
vectors. The anchor matters, because the sequences whose coordinates are all *nonpositive*
satisfy the same equation.

*In Lean:* `anchored_nonneg`, `eq_nonneg`, `anchored_nonpos`, `nonpos_ne_nonneg`
(`Examples/Model/Contracts/PositiveCone.lean`, on integer sequences of finite support).

### 2.4 Where the candidate comes from

The candidate `d` needs a description that does not go through `C`. The usual one is
**positive**: `d = νF`, the greatest fixed point of a *monotone* operator `F` that inspects
only the object itself.

- For sequences, `F(X)` holds of `u` when the first coordinate of `u` is nonnegative and the
  rest of `u` is in `X`.
- For continuations, `F(X)` holds of a continuation when its next instruction cannot fault and
  whatever remains of it afterwards is in `X`.

Testing then becomes a coinduction. It is enough to show `C(t) ≤ F(C(t))`: the objects that
pass the anchor are closed under one step of `F`. This is **Corollary 2** (`anchored_gfp`).

One might try to obtain the solution itself as a greatest fixed point. That selects the wrong
thing. The monotone map at hand is `C ∘ C`, and a fixed point `x` of it only gives a *pair*
`(x, C(x))` in which each component is the image of the other. Nothing makes the two equal. For
`C = ¬` on truth values the greatest pair is `(True, False)` (`gfpPair_not`). In the xv6 example
of Part 3 it is "every process is valid, and no scheduler is" (`gfpPair_code`). A greatest fixed
point selects the largest pair. An anchor selects the intended one.

### 2.5 Three variations

**Two roles.** Often there are two classes, each defined by tests from the other: processes
are valid against valid schedulers, and conversely. With antitone maps `A` and `B`, the
equations `x = A(y)` and `y = B(x)` are one antitone equation on pairs, for the map
`(x, y) ↦ (A(y), B(x))`. Theorem 1 then gives the unique exact pair above a pair of anchors
(`cross`, `Anchored.pair_unique`).

**The sandwich.** If `d ≤ x ≤ C(d)`, then `x = d`, because `C(d) = d`
(`Anchored.eq_of_le_of_le_apply`). This identifies a contract that is neither monotone nor
antitone, once it is squeezed between the class and an antitone contract. Part 3 uses it.

**Descent.** Suppose a projection `π` forgets part of the state. Call a set *lower-level* when
membership of `u` depends only on `π(u)`. Since `d = C(t)`, the solution is lower-level as soon
as *passing all the anchor tests* depends only on `π(u)`. Nothing is required of a single test,
or of `C` on other inputs (`Anchored.fibreConst`, `Anchored.eq_preimage`). Positive definitions
descend as a whole: if `F` commutes with lifting along `π`, then `νF` is the lift of the lower
`νF₀` (`gfp_preimage`).

The mechanization also covers the rest of the source note: the relational form of `C` and graph
kernels, nested fixed points, parameterized coinduction, the Galois connection of a relation,
and unique solutions under well-founded dependence (`Examples/Model/Contracts/RelationalTests.lean`,
`Model/Contracts/Descent.lean`).

## Part 3. How the two fit together

The model says what can be stored: a proposition that fits at the rank. The theory says when a
self-referential contract *equals* such a proposition. Equivalent propositions are equal in the
model (§1.2), so the contract can then be used wherever the stored body appears.

The match is exact. Descent (§2.5) along `π = proj r` is the model's storage test: a
lower-level proposition is one that satisfies `Fits r` (`Fits.iff_fibreConst`). So a solution
selected by Theorem 1 fits at rank `r` as soon as `C(t)` does (`Anchored.fits`).

### 3.1 The recipe

1. Describe the class `W` of valid objects positively, from lower-level data only. Then `W`
   fits, and a body built from it can be stored.
2. State the contract `C` as its users hold it: safe against every compatible valid peer.
3. Prove admissibility, composition and testing for an anchor. Conclude `W = C(W)`.
4. Store the lower-level body in an invariant.

The two halves of `W = C(W)` have an operational meaning.

- **Deposit** is `C(W) ≤ W`. A thread that holds the contract for its continuation may put the
  continuation into the invariant.
- **Resumption** is `W ≤ C(W)`. A thread that takes a continuation out of the invariant gets
  the contract for it.

There is no later, so opening the invariant returns `W` itself, and the invariant is closed
again before the resumed code runs. The resumed code can therefore open the same invariant.

### 3.2 The example: a continuation slot

A *packet* is a saved continuation together with the private heap it owns. A switch is one
atomic exchange on the slot.

- `W` is the largest set of packets with this property: a member has terminated, or it can
  take a next instruction without faulting, and whatever it becomes afterwards is again a
  member, whether it keeps running or is parked by an exchange. This mentions neither peers
  nor invariants.
- `C(X)` is the set of packets that run safely when linked with any compatible parked packet
  from `X`.
- The anchor is the single packet `b` that hands control straight back.

Admissibility holds because `b` only ever becomes `b`. Composition is an induction along the
linked run, which maintains that the running packet and the parked packet are both in `W`.
Testing is a coinduction: if `u` is safe against `b`, then so is whatever `u` becomes after one
instruction. After a private step this is immediate. After an exchange, `b` hands control
straight back, so the continuation that `u` parked is the one that runs next. Hence
`W = C(W) = C({b})` (`anchored_valid`).

The choice of anchor is essential. Against a peer that never hands control back, a packet may
park a faulty continuation and never be caught (`toy_cwp_spin_ne_valid`).

In the logic, the body of the slot invariant is

    ∃ k, s ↦ k ∗ ∃ h, ⌜(k, h) ∈ W⌝ ∗ own h

It mentions only heap-level data, so it fits and is stored as an ordinary invariant. The switch
is one HeapLang `xchg` under that invariant, with deposit and resumption as in §3.1
(`pwp_switch`). Two loops that exchange through the slot for ever are safe from the initial heap
(`relayPar_safe`).

For comparison, Iris stores `∃ k, s ↦ k ∗ ▷ WP k`. The later makes this equation uniquely
solvable whatever its variance, and every opening pays a later. Here the solution is unique
because of the anchor, an opening costs nothing, and the price is the three proofs.

Two further instances are mechanized.

- **The logic's own `wp` as the contract** (`Examples/ProgramLogic/Contracts/SlotContract.lean`). The contract that a
  thread really holds is "my closure satisfies its `wp`, given the handle of the slot
  invariant". It is neither monotone nor antitone in the class. The sandwich of §2.5 identifies
  it with the class (`rel_good_eq_good`). The body of the invariant then unfolds to "the stored
  closure satisfies its `wp` under this very invariant", with no later
  (`slotBody_good_unfold`).
- **The xv6 process/scheduler switch** (`Examples/Model/Contracts/Switch/`), with two roles
  and descent. The upper level adds a registry of interrupt-handler credentials. The contract
  quantifies over all frames of that registry, and the solution is proved not to depend on
  them (`full_pair_unique_from_tests`).

### 3.3 Costs and limits

- Each contract needs its own three proofs. No theorem says that every contract can be stored,
  and the next two items show that there cannot be one.
- Composition can fail. A closure that resumes its peer in non-tail position passes the anchor
  test and still gets stuck against a valid peer (`not_pwp_nonTail_relay_zero`). A calling
  convention must delimit the packets.
- Descent can fail. If the forgotten part of the world contains a fixed interrupt handler,
  instead of a credential that a test may supply, the contract has no lower-level description
  (`fixed_handler_not_representable`).
- Every contract here is a safety property. Liveness, which is the purpose of Lantana, is not
  addressed yet.

## Where to read more

| Document | Contents |
|---|---|
| `docs/ordinal-semantic-levels-for-higher-order-separation-logic.md` | the proposal of the model (Part 1) |
| `docs/positive-recursion-and-wp-inside-invariants.md` | forms 2 and 3 of §1.6 |
| `docs/fixed-points-of-relational-tests.md` | the theory of Part 2 |
| `docs/xv6-switch-poc.md` | the xv6 switch example |
| `docs/self-referential-contracts-without-step-indexing.md` | a report on Part 3, with the corrections that the mechanization made to the notes |
| `no-step-index/README.md` | the Lean development: design, what is confirmed, layout |

The development is a prototype on the branch `agent/no-step-index-proto`. It is separate from
Lantana proper: nothing in `Lantana/` depends on it. Build it with
`cd no-step-index && lake build`.

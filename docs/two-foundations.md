# Two foundations, and how they combine

*What the prototype `no-step-index/` is built on, where the two ideas meet, and what to expect
from the code.*

The prototype is a higher-order concurrent separation logic with invariants, higher-order ghost
state and a program logic, built **with no step index and no later modality**. It rests on two
ideas that do not depend on each other.

| | The question it answers | The idea | Where |
|---|---|---|---|
| **Stratification** | *Where* does a stored proposition live? | Ghost state of rank `r` holds propositions about the world below `r`. | `Model/Tower/`, `Model/Ghost/` |
| **Consistent knowledge** | *What* does a proposition mean that refers to itself? | Do not solve the equation. Keep what is justified at every knowledge that the equation can produce. | `Model/Knowledge/` |

They meet in one short theorem (§4). Sections 2 to 4 explain the two ideas and their
combination. Section 5 is one layer above the combination: an open formula language for the
contracts of a rank, which libraries verified apart share and extend. Section 6 says what to
expect from the code and
which files matter, and §7 is a glossary.

This document gives intuitions and the key definitions. The proofs are in
`docs/consistent-knowledge.md` (knowledge) and `docs/stratified-higher-order-ghost-state.md`
(ghost state), the design in full is `no-step-index/README.md`, and every file is listed in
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

- `I` is the type of ranks: a well-founded linear order with a least rank and successors
  (`Rank I`). The naturals and the ordinals are instances.
- `B` is the *base*: first-order state such as the heap. It contains no proposition.
- `GF` is any constructor of ghost state (invariants, saved propositions, a product of several).
  At each rank `r` it is applied to `Carrier B GF r`, the predicates on the world below `r`.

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
itself, with no later.

Two rules of thumb follow.

- First-order assertions (a points-to, a token) fit at every rank.
- Owning ghost state of rank `r` fits above `r` and not at `r` (`fits_ownIn`,
  `not_fits_ownIn`). So "I have stored `P` at rank `r`" is a proposition of rank `succ r`.
  Storage is *predicative*: a proposition is stored one rank above what it speaks of.

**A floor stores anything, weakened.** `floor r P` is the greatest proposition below `P` that
fits at `r` (`Model/Tower/Floor.lean`).

**Names and a decoder give the rest** (`Model/Ghost/Labels.lean`). What ghost state of rank `r`
holds is a *label*: either a proposition that fits at `r` (a *native* label) or a *name*, an
element of a signature `U` that the development chooses. An interpretation `D` gives every name
a meaning, and the decoder reads labels by it.

```lean
def dec (D : (r : I) → U (Carrier B GF r) → IProp I B GF) : Label I B GF U → IProp I B GF
  | ⟨r, .inl p⟩ => lift r p      -- a native label means itself
  | ⟨r, .inr u⟩ => D r u         -- a name means what `D` says
```

`D` is *stratified* (`Stratified D`) when the meaning of a name of rank `r` fits at `succ r`.
The successor matters: a name of rank `r` may speak of the ghost state of rank `r` itself, one
rank more than a native label can. In one line (`storable_iff`): rank `r` stores exactly the
propositions that fit at `r` and the meanings of its names.

### What it gives alone

- **Saved propositions with exact agreement.** Two saved propositions under one ghost name are
  equal (`savedProp_agree`, `Model/Saved/Saved.lean`).
- **Invariants with no later.** Opening an invariant of `P` gives `P` (`invP_alloc`, `invP_acc`,
  `Model/InvTower/Invariants.lean`). Invariants are not special: they are one library of ghost
  state among others, a registry with a cell for every name.
- The example to read is `Examples/Model/Foundations/Storage.lean` (54 lines): save any `P` that
  fits at `r`, then save the receipt of that save at `succ r`.

### What it cannot do

Stratification says where a meaning lives. It does not produce one. `Stratified D` is a
condition on an interpretation `D` that somebody has to define. When the meaning of a name of
rank `r` must mention the names of rank `r` (the cell that holds code that opens the cell),
defining `D` means solving an equation at one rank, and recursion on the rank is of no help,
because nothing gets smaller. Native storage refuses the self-reference outright: the handle of
an invariant does not fit at the rank of its own body (`not_fits_invP`).

## 3. The second foundation: consistent knowledge

**The idea.** Call a guess at the meaning of all the stored claims a *knowledge*. Write the
specification as a function `V` on knowledges: `V G` is what is *valid* when the stored claims
are read by `G`. We would like `G = V G`. Do not solve it. Keep the claims that are justified
**whatever the knowledge turns out to be**, among the knowledges that `V` itself can produce.

This is order theory. It needs no rank, no logic and no program.

### The key concepts

All of it is in `Model/Knowledge/Knowledge.lean` (178 lines). Take a complete lattice `L` of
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
| elimination | `known V ≤ V y` for every generated `y`, so `known V ≤ V (known V)` | what is known is consistent, with no hypothesis (`Lattice.known_consistent`) |
| coinduction | if `x ≤ V y` for every generated `y` above `x`, then `x ≤ known V` | claims are established by justifying them at every generated knowledge that contains them: the proof assumes its own conclusion (`Lattice.known_coind`) |
| induction | a property that `V` and meets preserve holds of every generated knowledge | this is all that a proof may assume of the knowledge it is given (`Lattice.Generated.mem`) |
| invariance | if `V` and `W` agree at the knowledges that `V` generates, then `known V = known W` | only the generated knowledges matter (`Lattice.same_known`) |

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
`u`, the *cut* (`Model/Knowledge/Cut.lean`); `known V` is the cut `⊤`. Every consistent
knowledge is knowledge at some cut. The classical solutions are cases of it: for a monotone `V`
the greatest and the least fixed point are two cuts. These cases are libraries
(`Model/Regimes/`), and none is needed to understand the rest.

**Why this knowledge and not another.** Consistency alone does not select a knowledge: two
consistent knowledges may have no consistent upper bound, so there is no greatest one to take
(`Lattice.exists_consistent_no_upper_bound`). `Model/Knowledge/Robust.lean` characterizes the
choice made here: `known V` is the greatest knowledge that stays valid at every generated
knowledge above it, and quantifying over any other class that is closed under `V` and meets
knows no more (`Lattice.knownAmong_generated`, `Lattice.knownAmong_le_known`). This justifies
the definition; nothing else depends on it.

### The guard: what a program adds

A proof of a claim is parametric in the knowledge, so it cannot use what a stored claim says.
For claims about code this would mean that stored code is moved around and never run. The
program logic lifts the restriction with one device, a *guard* (`Lattice.Consistent.sound`,
`ProgramLogic/Coinduction/Closing.lean`): after a step of the program, a proof may call the
claims of the knowledge that it is proved against.

For claims about code (`ProgramLogic/Knowledge/Claims.lean`) the validity of a claim is "one
step of the program, then a judgment that may call the claims of `G`" (`Claims.valid`), and the
closing theorem makes a known claim a plain weakest precondition (`Claims.known_pwp`). The step
plays the part that the later plays in Iris, but it is paid only where a proof runs stored code
of its own knowledge, not at every opening of an invariant.

### What it gives alone

A callback that stores itself in a cell and runs the previous occupant, which may be itself, is
proved **once**, with no rank anywhere, against an interface (`Layout.Realizes`,
`Examples/ProgramLogic/Foundations/Callback.lean`). Apart from the supply of invariant names,
the interface asks one thing: at every generated knowledge, the decoder reads the label of a
cell as its body. On a world with no ranks at all
(`Model/Inv/Flat.lean`: a base and one cell for every invariant name) the interface holds by
definition, and the program is safe from the empty heap (`CallbackFlat.demo_safe`).

### What it cannot do

Knowledge gives meanings, not storage. On the flat world the labels of invariants are plain
data, of a type fixed in advance, and an invariant holds only what the decoder reads from a
label. A client cannot store a proposition that it chooses, and there are no saved
propositions. That needs the tower.

## 4. How they combine: one induction

Put the two side by side.

- Stratification: a name of rank `r` may mean anything that fits at `succ r`. But who defines
  the meaning when it is recursive?
- Knowledge: `known V` is a meaning for recursive claims. But does it fit anywhere?

The bridge is one theorem (`Model/Combined/Support.lean`, 162 lines).

> If `V` preserves fitting at `b`, that is, if it maps the knowledges whose claims all fit at `b`
> to knowledges of that kind, then every generated knowledge fits at `b`, and so does `known V`
> (`fits_generated`, `fits_known`; at a cut, `fits_knownAt`).

The proof is the induction rule of §3: fitting is preserved by meets, and by `V` by hypothesis.

Take `b = succ r`. Then `known V` is a legitimate meaning for the names of rank `r`, **while `V`
speaks of the ghost state of rank `r`**, the invariants of rank `r` that hold those names
included. This is a proposition stored at the rank that it refers to: impredicativity, obtained
where it is asked for and nowhere else. No later is involved. The name decodes to `known V`, and
`known V` unfolds by elimination.

Two corollaries in the same file are worth knowing.

- `two_routes`: a body that reads what is known is stored both by a name of rank `r` and
  natively at `succ r`.
- `same_on_support`: two validities that agree at the knowledges that fit know the same. So what
  those knowledges cannot see of a decoder, such as a floor, does not matter.

For programs the same induction is `Claims.AtLevel.fits_known`
(`ProgramLogic/Combined/Claims.lean`): claims about code at the level `succ r` are stored in
invariants of rank `r`, and their code opens the invariants of rank `r`.

**Who does what** in the combined system:

| Job | Done by |
|---|---|
| where a stored proposition lives; reading back exactly what was stored; storing a proposition that a client chooses | ranks |
| the meaning of a name that refers to itself; proofs that assume their own conclusion | knowledge |
| that this meaning is stored at the rank that it speaks of | the induction of this section |
| running a stored claim | the guard: a step of a program |

**The worked example** is the callback again.
`Examples/ProgramLogic/Foundations/CallbackTower.lean` realizes the same interface on the tower,
so the proof of the callback is used unchanged. Then it does what the flat world cannot: a
client chooses a private proposition `P`, any that fits at `succ r`, keeps it next to a task in
an ordinary invariant one rank up, opens the invariant and runs the task
(`CallbackTower.outer_run`). The proof of the callback never sees `P`, and no name is added for
it. `CallbackDecoder.lean` is `same_on_support` at work.

## 5. One layer above: a language for the contracts of a rank

**The problem.** Section 4 lets an invariant of rank `r` hold a claim about code that opens the
invariants of rank `r`. To store such a contract, a development needs a name of rank `r` for it
and a decoder that reads the name, at every knowledge, as a proposition that fits at `succ r`.
The examples of §3 and §4 each write their own (`Layout` in `Callback.lean`). That serves one
program. Libraries verified apart need more: a queue, a callback stored in it and a client that
schedules the callback are proved by different authors, and the contract that one stores, the
others must read. They need one language for the contracts of a rank, with one decoder. And the
language cannot be closed: a library may need operations of its own (the handle of an
invariant, a conjunction, a type to quantify over), and its author does not know which other
libraries the final program puts next to it.

**The idea.** Make the names *formulas* of an *open* language. Its operations come in
*fragments*, which libraries contribute and a world chooses; besides them, a formula has native
leaves, propositions of the rank stored as they are, and *call leaves*, which stand for claims.
A call leaf is read at the knowledge, through a floor at `succ r`, and every operation means a
proposition that fits at `succ r` when its children do, so every formula reads as a proposition
that fits at `succ r`, at every knowledge, with no proof by its author. At a global knowledge
the floor disappears, because every global knowledge fits (§4): the call leaf reads as the claim
itself. This is exactly where the two foundations meet, used once, in the library
(`ProgramLogic/Formula/`). A library reasons about its fragments by one law, the *local
reduction law*, so it is proved once and holds at every world that has them. The pattern of
fragments, their installation and the local reduction law follows the extensible syntax of
CRIS-lean (https://github.com/snu-sf/CRIS-lean, commit ab32103, `CRIS/CRIS/Lib/SAT.lean`; see
the repository `NOTICE`). The language is not a third foundation, and it has no flat
realization: it is one layer above the combination, proved from §2 to §4.

### The key concepts

**Fragments and signatures** (`Formula.lean`). A *fragment* (`Fragment`) is a type of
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

`X` is the carrier of the rank: the predicates on the world below it. A *claim* (`Claim`) is a
mask code, an expression and a postcondition formula, so a postcondition may contain call
leaves: a claim may return a claim. A fragment is *in* a signature (`FragmentIn`) when it is the
fragment at one of its slots; then a library forms its nodes without naming the slot
(`Form.put`).

**A level** (`Level`, at a rank `r`) gives a signature its meaning: an *algebra* for each slot,
what the mask codes mean (sets of names below `succ r`), and how the names of the other ranks
are read (`rest`). An *algebra* (`Algebra`) gives the meaning of each operation of a fragment
from the formulas of its children *and* their meanings (`run`), and it fits at `succ r` when the
meanings do (`fits`). Most operations use the meanings: `∗` is the separating conjunction of the
meanings of its children. An operation may instead observe a formula, as the handle of an
invariant names the formula that the invariant holds.

**The reading** of a formula at a knowledge `G` (`Level.eval`):

    native p    ↦  lift r p
    call E e Q  ↦  floor (succ r) (G ⟨E, e, Q⟩)
    node i o k  ↦  the algebra of the slot i, on the formulas k and their readings

An algebra never sees the knowledge, so a reading depends on the knowledge only at its call
leaves. The reading fits at `succ r` (`Level.fits_eval`), so the decoder that reads the names of
rank `r` by it is stratified, at every knowledge. The *claims of a level* (`Level.claims`) are
the claims of §3 at that decoder, with their postconditions read by `Level.eval`, and what is
known is theirs (`Level.known`).

**The local reduction law.** An algebra is *installed* at a level (`AlgebraIn`) when it is the
algebra of the level at the slot of its fragment. Then a node of the fragment reads by that
algebra, from its children and their readings (`Level.reduce`). This is the one law a library
reasons by. It states the fragments it needs by their installation and proves its rules from the
law, without unfolding the table of a level, so its rules hold at every level where its
fragments are installed. Four statements carry the library.

| Statement | Lean |
|---|---|
| a node of an installed fragment reads by its algebra | `Level.reduce` |
| at a global knowledge a call leaf reads as the claim: the floor disappears | `Level.read_call` |
| a known claim runs: it gives the weakest precondition at what is known | `Level.run`, `Level.wp` |
| a level of a higher rank that reads the names below `succ r` by the decoder of what is known at `L` extends the world of `L` | `Level.subWorld` |

**A code** (`Encoded L`, `Code.lean`) is a formula (`form`), its *meaning* (`pred`, a
proposition parametric in the knowledge) and the proof that the formula reads as the meaning at
every global knowledge (`read`). The constructors compute the meaning: a native leaf means its
proposition (`Encoded.native`), a call leaf the claim at the knowledge (`Encoded.call`), and a
node of an installed fragment its algebra on the formulas and the meanings of its children
(`Encoded.node`, whose proof is the local reduction law). So one definition gives the formula and
the meaning, and a contract is written once, as the proposition it means; a library may state
the meaning in the form its users destructure (`Encoded.stated`), checked by computation. The
user of a code works with its meaning and never sees the formula: at a global knowledge the
invariant of a code opens to its meaning (`Encoded.inv_acc`), and the claim of a family of codes
runs with their meanings at what is known as its postcondition (`Encoded.execute`).

**Libraries of fragments.** The language itself has no operation: every fragment is a library.

- *The connectives* (`Logic.lean`) are one fragment (`logic El`, its algebra `logicAlgebra`,
  installed by `Connectives L El`). Their codes, `Encoded.fact`, `Encoded.sep`, `Encoded.wand`,
  `Encoded.disj`, `Encoded.box`, `Encoded.forall` and `Encoded.exists`, mean their connectives
  by `rfl`. The quantifiers range over *binder codes*, and `Binders.lean` gives an open library
  of them (`Ty T`): any type of data, the types of data themselves, the carrier of the rank (so a
  formula may quantify over the propositions of the rank), functions, lists, and the type
  constructors that a development adds (`TyOps`).
- *Invariants* (`Invariants.lean`) are another, as invariants are one library of ghost state in
  §2. The invariant of a code is opened and allocated at every level, with the meaning of the
  code at a global knowledge as its body (`Encoded.inv_acc`, `Encoded.inv_alloc`,
  `Encoded.inv_alloc_self`). The fragment of the handles (`handles`, installed by `Handles L`)
  puts the handle into the syntax (`Encoded.inv`), so that a contract may hold invariants. Its
  algebra (`handlesAlgebra`) observes the *formula* of its child, not its meaning: the handle
  names a formula, and its meaning does not depend on the knowledge.
- *A world* is a choice of fragments: `Level.ground` makes the level of a rank from the algebras
  of a signature. The world of the examples (`Examples/ProgramLogic/Formula/World.lean`) is
  HeapLang at the ordinal ranks, with the connectives and the handles.

**The level above** (`Import.lean`). A level of a higher rank whose names below `succ r` are
read by the decoder of what is known at a level `L` imports the closed world of `L`: a plain
weakest precondition at what is known at `L` is a known claim above
(`Level.Above.import_plain`). `Level.above` makes such a level from the algebras of the
signature at the higher rank, in one line.

### What a user gets

- *An author of a library* proves it once, at an abstract signature. The callback of §3 is
  proved at every level of rank `0` of a HeapLang world whose signature has the connectives
  installed, by the local reduction law alone (`Examples/ProgramLogic/Formula/Client.lean`). Its
  closed theorem says that the program is safe from the empty heap, and it mentions no syntax,
  knowledge or world (`FormulaClient.exchange_safe`). Linking is instantiation: `Link.lean`
  assembles a signature that the author did not know, with a fragment of a third party (the
  conjunction) and a type constructor of a third party, and the theorem holds there
  (`FormulaLink.safety`) as it holds at the world of the examples. No theorem relates two
  worlds.
- *A client* gets specifications as plain weakest preconditions. The contracts of a task queue
  (`Examples/ProgramLogic/Modules/Contracts.lean`) are written over an abstract weakest
  precondition, queue handle and task predicate, and a client that schedules jobs and runs the
  queue is proved from them alone (`Modules.application_wp`).
- *An author of a callback* gets a registration rule (`Modules.Registration`), proved at an
  abstract program logic: the callback is a task when its body is safe at every registry,
  domain, decoder, interface and task predicate where the queue's operations hold.
- Neither the client nor the author of a callback sees a knowledge or a rank. The queue whose
  tasks are known claims, on the formula world, gives the contracts and proves the rule by the
  coinduction of what is known (`Modules/Queue.lean`, `QueueRegistration.lean`). The same client
  proof links with it and with a second backend, the mailbox, which uses ranks alone and admits
  no registration (`Modules.Mailbox.no_registration`). The gate checks this by imports: rule R6
  lists every module of `Modules/` with its foundation, and the contracts, the clients, the
  bodies of the callbacks and the providers use neither.

### Positions and replacement

A claim occurs alone (*positive*), on the left of a wand (*negative*), or on both sides of one
(*mixed*). The rule for each needs no formula: they are rules of any family of claims
(`ProgramLogic/Knowledge/Positions.lean`). Write `K` for what is known and `W c` for the plain
weakest precondition of `c` at what is known (`Claims.plain`).

| Position | Introduction | Elimination |
|---|---|---|
| positive, `K c` | a plain weakest precondition at every global knowledge (`Claims.known_of_plain`) | `K c ⊢ W c` (`Claims.known_pwp`) |
| negative, `K c -∗ P` | from `W c -∗ P` (`Claims.negative_intro`) | by anything that gives `K c` (`Claims.negative_elim`) |
| mixed, `K a -∗ K b` | the validity of `b` at every global `G`, from `G a` (`Claims.mixed_intro`) | gives `D -∗ W b` when `D ⊢ K a` (`Claims.mixed_elim`) |

*Replacement* extends these rules from one claim to a whole *predicate of the knowledge*: a
proposition `P G` that mentions claims at the knowledge `G`, such as the meaning of a code. It is
a judgment about `P` alone and needs no syntax, so it is in the knowledge foundation
(`ProgramLogic/Knowledge/Replacement.lean`). A *polarity* (`Polarity`) gives the claims in a
positive position and those in a negative one; a claim in a mixed position is in both. `P`
*moves along* a polarity (`Moves s P`) when `P G` gives `P G'` for every `G'` such that `G c`
gives `G' c` at the positive claims and `G' c` gives `G c` at the negative ones. There is one
rule per connective, and the left of a wand moves along the flipped polarity (`Moves.sep`,
`Moves.wand`, …). A known claim gives its plain weakest precondition, `K c ⊢ W c`: it runs. The
converse, `W c ⊢ K c`, is a *bridge*. It holds in special cases and fails in general (the limits
below), so at each sign one direction is free and the other needs a bridge:

| Rule | Statement |
|---|---|
| `Claims.withdraw` | `P K ⊢ P W`, given a bridge at every negative claim |
| `Claims.deposit` | `P W ⊢ P K`, given a bridge at every positive claim |
| `Claims.positive`, `Claims.negative` | the same with no bridge, when no claim has the sign that needs one |
| `Claims.Global.positive` | with no negative claim, `P` is monotone from what is known to every global knowledge |

In the first table, the eliminations and the introduction of a negative position are cases of
these rules, at one claim or at a wand between two. For codes, the meaning moves by one rule per
constructor (`ProgramLogic/Formula/Replacement.lean`: `Encoded.moves_sep`, `Encoded.moves_wand`,
…), the handle of a code along every polarity whatever its child (`Encoded.moves_inv`), and
`Level.withdraw` and `Level.deposit` withdraw and deposit the meaning of a code.

Three judgments are kept apart: *interpretation* (what a formula reads as), *replacement* (which
knowledge may replace another in a predicate of the knowledge), and *the right to establish a
claim* (`Claims.known_intro`, `Claims.known_of_plain`, `Claims.mixed_intro`). A code is read
whether or not its meaning moves; a move neither proves a predicate nor establishes a claim; and
the bridges are hypotheses. Replacement does not go into the postcondition of a claim: a call
leaf is replaced as a whole, and its postcondition is read at what is known when the claim runs.
A claim returned by a claim is replaced by a second move, after the run
(`Examples/ProgramLogic/Formula/Decorator.lean`, `FormulaWorld.Decorator.withdraw_run`).

### The limits

- *The weakest precondition at what is known is not a known claim.* A known claim gives it; the
  converse fails, because what is known is consistent and not a fixed point (§3). A known claim
  is valid at every global knowledge, the top one included, where every claim is `True`. An
  invariant whose body is the claim of a cell, as a call leaf, gives at what is known the plain
  weakest precondition of a load from the cell; at the top knowledge its body reads as `True`,
  and on the empty heap the load is stuck (`FormulaWorld.PlainNotKnown.not_known_of_plain`; for an
  application of a value with a native postcondition,
  `FormulaWorld.PlainNotKnownCall.not_known_of_plain_call`). So there is no bridge in general,
  and neither negative elimination nor mixed introduction holds from plain weakest
  preconditions; applications of values with the postcondition `True` are open. For the same
  reason the world at the top knowledge does not extend the world at what is known
  (`FormulaWorld.NoSameRankImport.not_subWorld_top`): a closed result is imported only by a level
  of a higher rank.
- *No rewriting under an operation that observes a formula.* At a global knowledge the formula of
  a code reads as its meaning, so a proof may rewrite a goal by the meaning. It may not replace a
  child, under an operation that observes it, by another formula with the same meaning: two
  formulas that read alike at every knowledge are distinct names, with distinct registry tags
  (`FormulaWorld.NoRewriteUnderHandle.equal_reading_distinct_tags`). A proof keeps the formula of
  a handle as it was allocated.
- *Registration cannot admit a body that opens its own invariant.* The rule quantifies over every
  decoder, and at an arbitrary decoder the label of an invariant means nothing in particular. Such
  a callback is proved against the global knowledge directly, as a known claim, and put into the
  queue by `Send` (`Modules.Queue.scheduleExchange`).
- *Partial correctness only.* The claims of a level are those of the partial judgment; the
  claims of total correctness have no formulas.

## 6. What to expect from the code

**Size.** 226 files and about 65,000 lines of Lean 4, with no `sorry` and no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. One command, `scripts/check-all.sh` in
`no-step-index/`, builds the package and checks this, in about a minute; it also checks the
layering, the declarations cited in the documents, and the axioms of the 97 closed theorems and
the 54 main theorems.

| Part | Files | Lines | What it is |
|---|---|---|---|
| `Model/` | 60 | 13,700 | the logic, the tower, ghost state, knowledge, and the libraries on them. It has no notion of a program. |
| `ProgramLogic/` | 39 | 10,300 | the weakest precondition, interfaces and linking, the guard, claims, their positions and replacement, and the formula language above the combination. It is general in the language. |
| `HeapLang/` | 10 | 1,600 | the instance. |
| `Examples/` | 117 | 39,800 | tests, three fifths of the code. |

**The separation is checked.** Every directory of the theory has one foundation, and the layer
check (`scripts/check-layers.py`, rule R6) fails when a module reaches the other one. The
directories in bold are the *core* of their part; the others are *libraries* on it.

| Foundation | Directories |
|---|---|
| neither | **`Model/Order/`**, **`Model/Logic/`**, `Model/Inv/`, `Model/Scoped/`, **`ProgramLogic/Coinduction/`**, **`ProgramLogic/Judgment/`**, `ProgramLogic/Scoped/` |
| ranks | **`Model/Tower/`**, **`Model/Ghost/`**, `Model/Labels/`, `Model/Saved/`, `Model/InvTower/`, `Model/Heap/`, `Model/Tokens/`, **`ProgramLogic/Level/`**, `ProgramLogic/Tokens/`, `HeapLang/` |
| knowledge | **`Model/Knowledge/`**, `Model/Regimes/`, `Model/Contracts/`, `ProgramLogic/Stored/`, `ProgramLogic/Knowledge/` |
| both | `Model/Combined/`, `ProgramLogic/Combined/`; the layer above them, `ProgramLogic/Formula/` |

Of the 109 modules of the theory, 46 use neither foundation, 32 ranks alone, 19 knowledge alone,
and only 12 both, seven of them the formula language. One consequence is worth noticing: the
weakest precondition (`ProgramLogic/Judgment/`) uses neither. It is written against an abstract
registry of invariants (`Model/Inv/Registry.lean`), which has two models, the tower and the flat
world.

**What is important.** Twenty files carry the design, about 5,000 lines, under a tenth of the
package. They are marked ★ in the review guide. In reading order:

| File | Lines | Read |
|---|---|---|
| `Model/Tower/World.lean` | 571 | the docstring and `World` |
| `Model/Tower/Fits.lean` | 410 | `Fits`, `Fits.iff_exists_lift`, `lift_repr` |
| `Model/Ghost/Labels.lean` | 187 | `dec`, `Stratified`, `storable_iff` |
| `Model/Saved/Saved.lean` | 230 | `savedProp_alloc`, `savedProp_agree` |
| `Model/InvTower/Invariants.lean` | 428 | `invP_alloc`, `invP_acc`, `not_fits_invP` |
| `Model/Knowledge/Knowledge.lean`, `Cut.lean`, `BIKnowledge.lean` | 450 | the first whole; then `Lattice.knownAt`, `known_elim`, `known_intro`, `known_coind` |
| `Model/Combined/Support.lean` | 162 | whole |
| `ProgramLogic/Judgment/Judgment.lean` | 813 | `gwp`, `gwp_cofix` |
| `ProgramLogic/Coinduction/Closing.lean` | 47 | `Lattice.Consistent.sound` |
| `ProgramLogic/Knowledge/Claims.lean` | 497 | `Claims.valid`, `Claims.known_pwp` |
| `ProgramLogic/Combined/Claims.lean` | 132 | `Claims.AtLevel.fits_known` |
| `ProgramLogic/Level/Level.lean` | 245 | `pwpAt_adequacy`: what a closed theorem says |
| the six files of `Examples/Model/Foundations/` and `Examples/ProgramLogic/Foundations/` | 733 | each foundation alone, then the two together |

**What is derived, to read on demand.** The rest of `Model/` and `ProgramLogic/` builds on these
files.

- `Model/Regimes/`: what knowledge at a cut is when `V` is monotone, antitone, stratified or
  measured. Least and greatest fixed points are recovered here.
- `Model/Labels/` with `Model/Combined/Block.lean`: names defined recursively by a monotone
  operator (a *block*), solved as knowledge at a cut.
- `Model/Contracts/`: anchored fixed points, the exact solutions of antitone specifications.
- `Model/Heap/`, `Model/Tokens/`, `Model/Scoped/` and their counterparts in `ProgramLogic/`: the
  heap, and tables of instances that are created at run time.
- `ProgramLogic/Judgment/` beyond the judgment itself: interfaces, linking (`pwp_link`),
  licences.
- `ProgramLogic/Stored/` and `ProgramLogic/Combined/Stored.lean`: a weakest precondition stored
  in an invariant.

**The layer above, to read next** (§5), about 1,100 lines: `ProgramLogic/Formula/Formula.lean`
(`Level.eval`, `Level.reduce`, `Level.read_call`, `Level.run`), `Code.lean` (`Encoded`),
`Invariants.lean` (the fragment of the handles), and replacement,
`ProgramLogic/Knowledge/Replacement.lean`, with the table of `Positions.lean`. Then a library
proved at an abstract signature and linked at a second assembly,
`Examples/ProgramLogic/Formula/Client.lean` and `Link.lean`; and the modules verified apart,
`Examples/ProgramLogic/Modules/`: `Contracts.lean`, `Registration.lean`, `Application.lean`, and
the queue that implements them, `Queue.lean` and `QueueRegistration.lean`.

**What the examples are.** Each tests one mechanism. They range from facts about lattices in
fifty lines to Lantana's task queue (`Examples/ProgramLogic/Library/`) and a small kernel with a
context switch (`Examples/ProgramLogic/Kernel/`, 6,400 lines). A closed program ends in a
theorem of safety or termination from the empty heap, such as `CallbackTower.demo_safe`. The
examples of the formula language (`Examples/ProgramLogic/Formula/`) are at one HeapLang world,
its limits among them, and one library is proved at an abstract signature and linked at a second
assembly (`Client.lean`, `Link.lean`). `Examples/ProgramLogic/Modules/` is a task queue, its
clients and the authors of its callbacks, verified apart.

**What you will not find.**

- A later or a step index, anywhere. Iris-Lean is used for its resource algebras, the `BI`
  interface, the proof mode and the definition of a language, and not for its model.
- Fairness or liveness. The logic proves safety, and termination with the total judgment.
- An exact solution of `X = V(X)` in general. What is known is consistent,
  `known V ≤ V (known V)`, and it is a fixed point only in the regimes.
- Anything built on the flat world. It is there to show that knowledge needs no rank.
- Tokens and scopes defined through knowledge. What is known is fixed before the program runs.
  Tokens and scopes (`Model/Tokens/`, `Model/Scoped/`) are separate libraries, for instances
  that are created while it runs.
- A syntax under storage. A rank stores any proposition that fits at it, natively. The formula
  language is one layer above the combination, for the contracts that mention a claim of their
  own rank; the examples of §3 and §4 keep their own signatures and decoders.
- A fixed list of operations. The connectives and the handles of invariants are fragments, and a
  development adds its own.
- A rule that makes the weakest precondition at what is known a known claim. It is false in
  general (§5).

## 7. Glossary

| Term | Meaning |
|---|---|
| rank | the index of a layer of the tower; ghost state of rank `r` holds propositions about the world below `r` |
| fits at `r` | observes only the world below `r`; the test for storing a proposition at rank `r` |
| floor | the greatest proposition below `P` that fits at a rank |
| label | what ghost state holds: a native label (a proposition that fits) or a name |
| decoder | the function from labels to propositions, `dec D`, for an interpretation `D` of the names |
| stratified | an interpretation in which the meaning of a name of rank `r` fits at `succ r` |
| claim | an index `c : C` of a stored specification, for instance "this value is a task"; in the formula language, a mask code, an expression and a postcondition formula |
| knowledge | a family `G : C → PROP`: a guess at what the stored claims mean |
| validity | the specification as a map `V` on knowledges, with no law |
| consistent | `G ≤ V G`: every claim of `G` is valid at `G` |
| generated, or global, knowledge | a knowledge obtained from `⊤` by `V` and meets; what a proof of a claim is given |
| what is known | `known V`, the meet of the generated knowledges |
| known claim | `K c`, a claim of what is known; it gives the plain weakest precondition of `c` at what is known |
| cut | a knowledge `u` at which the world is closed; `knownAt u V` is what is known there |
| guard | a step of a program, after which a proof may call the claims of its own knowledge |
| level (of a judgment) | a rank `b` as the domain of a judgment: it opens the invariants of rank below `b` |
| plain weakest precondition | the weakest precondition of a claim at a knowledge, against the empty interface: it runs no claim (`Claims.plain`) |
| weakest precondition at what is known | the plain weakest precondition at the decoder of what is known (`Level.wp`) |
| fragment | a type of operations of the formula language, with the positions of the children of each (`Fragment`) |
| signature | a family of fragments, one at each slot (`Signature`); a world fixes it |
| formula | a name of the formula language: a tree of native leaves, call leaves and nodes (`Form`) |
| native leaf, call leaf, node | a proposition of the rank stored as it is; a claim, read at the knowledge through a floor; an operation of a fragment over formulas |
| algebra | the meaning of the operations of a fragment at a rank, from the formulas of the children and their meanings (`Algebra`) |
| level (of formulas) | at a rank `r`, an algebra for each slot of a signature, the meaning of the masks and the reading of the names of the other ranks (`Level`) |
| installed | an algebra is installed at a level when it is the algebra of the level at the slot of its fragment (`AlgebraIn`) |
| local reduction law | a node of an installed fragment reads by its algebra (`Level.reduce`); the one law a library of fragments reasons by |
| reading | what a formula means at a knowledge (`Level.eval`) |
| code, meaning | `Encoded L`: a formula, its meaning (a proposition parametric in the knowledge), and the proof that the formula reads as the meaning at every global knowledge |
| level above | a level of a higher rank that reads the names below by the decoder of what is known at a level (`Level.above`) |
| position | where a claim occurs: alone (positive), left of a wand (negative), on both sides of one (mixed) |
| polarity | the claims in a positive position and those in a negative one of a predicate of the knowledge (`Polarity`) |
| moves along | a predicate of the knowledge moves along a polarity when it is preserved by replacing the knowledge, upward at the positive claims and downward at the negative ones (`Moves`) |
| withdraw, deposit | in a predicate that moves along a polarity, replace what is known by the plain weakest preconditions at what is known, or back, with a bridge at the claims of the sign that needs one (`Claims.withdraw`, `Claims.deposit`) |
| bridge | from the plain weakest precondition of a claim at what is known to the known claim, `W c ⊢ K c`; it fails in general |
| registration | the rule by which a callback whose body is safe at every instance of the program logic is a task |

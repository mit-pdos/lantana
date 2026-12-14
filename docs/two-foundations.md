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
combination. Section 5 is one layer above the combination: a formula language for the contracts
of a rank, which libraries verified apart share. Section 6 says what to expect from the code and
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
others must read. They need one language for the contracts of a rank, with one decoder.

**The idea.** Make the names *formulas*: a small syntax with the connectives of the logic and a
*call leaf* for a claim. A call leaf is read at the knowledge, through a floor at `succ r`, so
every formula reads as a proposition that fits at `succ r`, at every knowledge, with no proof by
its author. At a global knowledge the floor disappears, because every global knowledge fits
(§4): the call leaf reads as the claim itself. This is exactly where the two foundations meet,
used once, in the library (`ProgramLogic/Formula/`). The language is not a third foundation: it
is a library above the combination, proved from §2 to §4.

### The key concepts

**A formula** (`Formula.lean`) has three kinds of leaves.

```lean
inductive Form (Mask Expr Val A Code El X)
  | native (p : X)                                  -- a proposition of the rank, stored natively
  | fact (p : Prop) | sep (p q) | wand (p q) | disj (p q) | box (p)
  | «forall» (t : Code) (p : El X t → Form ..) | «exists» (t : Code) (p : El X t → Form ..)
  | ghost (a : A) (p : Form ..)                     -- ghost state `a` about the formula `p`
  | call (E : Mask) (e : Expr) (Q : Val → Form ..)  -- a claim, read at the knowledge
```

A *claim* is a mask code, an expression and a postcondition formula, so a postcondition may
contain call leaves: a claim may return a claim. The binders range over a type of codes, one of
which may decode to the carrier of the rank, so a formula may quantify over propositions of the
rank.

**A level** (`Level`, at a rank `r`) says what the leaves mean: a ghost leaf means a proposition
that fits at `succ r`, a mask code a set of names below `succ r`, and `rest` reads the names of
the other ranks. The syntax privileges no ghost state. Invariants are one choice of ghost leaves
(`Level.inv r`, `Invariants.lean`: `ghost N p` is the handle of the invariant of `p` in the
namespace `N`), as invariants are one library of ghost state in §2.

**The reading** of a formula at a knowledge `G` (`Level.eval`):

    native p    ↦  lift r p
    ghost a p   ↦  what the level says
    call E e Q  ↦  floor (succ r) (G ⟨E, e, Q⟩)
    connectives ↦  themselves

It fits at `succ r` (`Level.fits_eval`), so the decoder that reads the names of rank `r` by it
is stratified. The *claims of a level* (`Level.claims`) are the claims of §3 at that decoder, with
their postconditions read by `Level.eval`, and what is known is theirs (`Level.known`). Three
statements carry the library.

| Statement | Lean |
|---|---|
| at a global knowledge a call leaf reads as the claim: the floor disappears | `Level.read_call` |
| a known claim runs: it gives the weakest precondition at what is known | `Level.run`, `Level.wp` |
| a level of a higher rank that reads the names below `succ r` by the decoder of what is known at `L` extends the world of `L` | `Level.subWorld` |

**A code** (`Encoded L P`, `Code.lean`) is a formula with the proof that it reads as `P G` at
every global knowledge `G`. It has one constructor per connective and leaf, each stated on the
proposition it means. So a contract is written once, as the proposition it means, and its
formula comes with it. At a global knowledge `G` the invariant of a code opens to `P G` itself
(`Encoded.inv_acc`): the user of a code never sees the formula.

**The level above** (`Import.lean`). A level at a higher rank whose names below `succ r` are read
by the final decoder of a level `L` imports the closed world of `L`: a plain weakest
precondition at what is known at `L` is a known claim above (`Level.Above.import_plain`).
`Level.invAbove` gives such a level in one line.

### What a user gets

- *A client* gets specifications as plain weakest preconditions. The contracts of a task queue
  (`Examples/ProgramLogic/Modules/Contracts.lean`) are written over an abstract weakest
  precondition, queue handle and task predicate, and a client that schedules jobs and runs the
  queue is proved from them alone (`Modules.application_wp`).
- *An author of a callback* gets a registration rule (`Modules.Registration`), proved at an
  abstract program logic: the callback is a task when its body is safe at every registry,
  domain, decoder, interface and task predicate where the queue's operations hold.
- Neither sees a knowledge or a rank. The queue whose tasks are known claims, on the formula
  world, gives the contracts and proves the rule by the coinduction of what is known
  (`Modules/Queue.lean`, `QueueRegistration.lean`). The same client proof links with it and with
  a second backend, the mailbox, which uses ranks alone and admits no registration
  (`Modules.Mailbox.no_registration`). The gate checks this by imports: rule R6 lists
  every module of `Modules/` with its foundation, and the contracts, the clients, the bodies of
  the callbacks and the providers use neither.

### What a syntax buys: positions and variance

A claim occurs alone (*positive*), on the left of a wand (*negative*), or on both sides of one
(*mixed*). The rule for each needs no formula: they are rules of any family of claims
(`ProgramLogic/Knowledge/Positions.lean`). Write `K` for what is known and `W c` for the plain
weakest precondition of `c` at what is known (`Claims.plain`).

| Position | Introduction | Elimination |
|---|---|---|
| positive, `K c` | a plain weakest precondition at every global knowledge (`Claims.known_of_plain`) | `K c ⊢ W c` (`Claims.known_pwp`) |
| negative, `K c -∗ P` | from `W c -∗ P` (`Claims.negative_intro`) | by anything that gives `K c` (`Claims.negative_elim`) |
| mixed, `K a -∗ K b` | the validity of `b` at every global `G`, from `G a` (`Claims.mixed_intro`) | gives `D -∗ W b` when `D ⊢ K a` (`Claims.mixed_elim`) |

The variance traversal (`Variance.lean`) is their induction over the syntax. It walks a whole
formula, turns around on the left of a wand, and rewrites every call leaf in the direction of its
position, into the postconditions too (`Strategy.sound`). A contract given as a proposition has no
leaves to walk. One instance reads every call leaf as its weakest precondition at what is known,
taken out of an invariant or put into one (`Level.withdraw`, `Level.deposit`, with a bridge
where the direction asks for one); another makes the reading of a formula of one sign monotone in
the knowledge (`Level.eval_mono`).

### The limits

- *The weakest precondition at what is known is not a known claim.* A known claim gives it; the
  converse fails, because what is known is consistent and not a fixed point (§3). A known claim
  is valid at every global knowledge, the top one included, where every claim is `True`. An
  invariant whose body is the claim of a cell, as a call leaf, gives at what is known the plain
  weakest precondition of a load from the cell; at the top knowledge its body reads as `True`,
  and on the empty heap the load is stuck (`FormulaWorld.PlainNotKnown.not_known_of_plain`; for an
  application of a value with a native postcondition,
  `FormulaWorld.PlainNotKnownCall.not_known_of_plain_call`). So neither negative
  elimination nor mixed introduction holds from plain weakest preconditions; applications of
  values with the postcondition `True` are open. For the same reason the world at the top
  knowledge does not extend the world at what is known
  (`FormulaWorld.NoSameRankImport.not_subWorld_top`): a closed result is imported only by a level
  of a higher rank.
- *Registration cannot admit a body that opens its own invariant.* The rule quantifies over every
  decoder, and at an arbitrary decoder the label of an invariant means nothing in particular. Such
  a callback is proved against the global knowledge directly, as a known claim, and put into the
  queue by `Send` (`Modules.Queue.scheduleExchange`).
- *Partial correctness only.* The claims of a level are those of the partial judgment; the
  claims of total correctness have no formulas.

## 6. What to expect from the code

**Size.** 219 files and about 64,000 lines of Lean 4, with no `sorry` and no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. One command, `scripts/check-all.sh` in
`no-step-index/`, builds the package and checks this, in about a minute.

| Part | Files | Lines | What it is |
|---|---|---|---|
| `Model/` | 60 | 13,700 | the logic, the tower, ghost state, knowledge, and the libraries on them. It has no notion of a program. |
| `ProgramLogic/` | 36 | 9,600 | the weakest precondition, interfaces and linking, the guard, claims, and the formula language above the combination. It is general in the language. |
| `HeapLang/` | 10 | 1,600 | the instance. |
| `Examples/` | 113 | 38,800 | tests, three fifths of the code. |

**The separation is checked.** Every directory of the theory has one foundation, and the layer
check (`scripts/check-layers.py`, rule R6) fails when a module reaches the other one. The
directories in bold are the *core* of their part; the others are *libraries* on it.

| Foundation | Directories |
|---|---|
| neither | **`Model/Order/`**, **`Model/Logic/`**, `Model/Inv/`, `Model/Scoped/`, **`ProgramLogic/Coinduction/`**, **`ProgramLogic/Judgment/`**, `ProgramLogic/Scoped/` |
| ranks | **`Model/Tower/`**, **`Model/Ghost/`**, `Model/Labels/`, `Model/Saved/`, `Model/InvTower/`, `Model/Heap/`, `Model/Tokens/`, **`ProgramLogic/Level/`**, `ProgramLogic/Tokens/`, `HeapLang/` |
| knowledge | **`Model/Knowledge/`**, `Model/Regimes/`, `Model/Contracts/`, `ProgramLogic/Stored/`, `ProgramLogic/Knowledge/` |
| both | `Model/Combined/`, `ProgramLogic/Combined/`; the layer above them, `ProgramLogic/Formula/` |

Of the 106 modules of the theory, 46 use neither foundation, 32 ranks alone, 18 knowledge alone,
and only 10 both, five of them the formula language. One consequence is worth noticing: the
weakest precondition
(`ProgramLogic/Judgment/`) uses neither. It is written against an abstract registry of
invariants (`Model/Inv/Registry.lean`), which has two models, the tower and the flat world.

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
(`Level.eval`, `Level.read_call`, `Level.run`), `Code.lean` (`Encoded`), the table of
`ProgramLogic/Knowledge/Positions.lean`, and the docstring of `Variance.lean`. Then the modules
verified apart, `Examples/ProgramLogic/Modules/`: `Contracts.lean`, `Registration.lean`,
`Application.lean`, and the queue that implements them, `Queue.lean` and
`QueueRegistration.lean`.

**What the examples are.** Each tests one mechanism. They range from facts about lattices in
fifty lines to Lantana's task queue (`Examples/ProgramLogic/Library/`) and a small kernel with a
context switch (`Examples/ProgramLogic/Kernel/`, 6,400 lines). A closed program ends in a
theorem of safety or termination from the empty heap, such as `CallbackTower.demo_safe`. The
examples of the formula language are at one HeapLang world (`Examples/ProgramLogic/Formula/`),
its limits among them, and `Examples/ProgramLogic/Modules/` is a task queue, its clients and the
authors of its callbacks, verified apart.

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
  language is a library above the combination, for the contracts that mention a claim of their
  own rank; the examples of §3 and §4 keep their own signatures and decoders.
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
| formula | a name of the formula language: the connectives, and native, ghost and call leaves |
| native, ghost, call leaf | a proposition of the rank stored as it is; ghost state about a formula; a claim, read at the knowledge through a floor |
| level (of formulas) | at a rank `r`, what the ghost leaves, the masks and the names of the other ranks mean (`Level`) |
| code | `Encoded L P`: a formula with the proof that it reads as `P G` at every global knowledge `G` |
| position | where a claim occurs: alone (positive), left of a wand (negative), on both sides of one (mixed) |
| registration | the rule by which a callback whose body is safe at every instance of the program logic is a task |

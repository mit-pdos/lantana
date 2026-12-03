# Modular specs under fuel burning

Written 2026-12-03 on branch `agent/fuel-study`. It studies Lantana at `agent/machine` (`d5b9b18`)
and the toy kernel and liveness plan of xv6iris-lean at `agent/mach-toy-next` (`e7b53f7cf`).

Keeping callee specs in a proof's context is slow only when the hypotheses are the specs' unfolded
statements. Lantana's case studies hold them that way, and there the cost is real: each extra spec
adds about 85 ms to a 233-line proof, and 200 extra specs exhaust the default heartbeat limit. A
hypothesis whose type is a named constant applied to the measure adds about 5 ms. xv6's interfaces
already have that form, so the performance concern does not threaten xv6 while its interface
discipline is kept.

The modularity concern is the larger one. A quantified measure hides a callee's cost from its
caller, but fuel is fixed where an obligation is created, and the creator is often not the caller.
The toy kernel does not quantify measures at all. Its amounts are instruction counts, added by
hand, in named definitions.

This note describes four ways to state the amount a spec asks for. Two of them remove the callee's
measure and the instruction count from statements altogether: a spec that asks for one unit of a
class, and code whose forward instructions are paid by a rank on the address. Both are checked as
Lean prototypes against this library. Neither is built into the machine logic.

## What the measure in a spec is for

Lantana's progress rule makes a thread pay at every step. The payment is one unit of fuel of each
obligation on the thread's bill, the set of obligations the thread carries
(`step_progress`, `Lantana/ProgramLogic/OblForest.lean`). Fuel is an ordinal, written as a measure
and read at a layer: `Obl.fuel k ℓ μ`.

A function's spec must therefore say how much fuel each bill obligation needs for the function's
steps. A literal amount ties every caller to the callee's step count. The case studies hide the
amount instead. Under `Lantana/HeapLang/Examples`, 55 specs have this form:

```lean
theorem set_spec : ∃ μ : Measure, ∀ (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds) …,
    ⊢ l{{{ … ∗ thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ … }}} hl(v(&set) #l) @ i l{{{ … }}}
```

A client reads the spec with `obtain ⟨μs, hs⟩ := set_spec`. It gives its own witness as a sum such
as `4 + μs`, splits its fuel along the sum, and applies `hs` at the call. The hypothesis `hs` lives
in Lean's local context, not in the Iris context. Its type is the whole statement after `∃ μ`,
ten to twenty lines when printed.

## The cost comes from unfolded statements, in a few tactics

The test proof is `HandoffClient.main_spec`: 233 lines, five callee specs of its own, four calls
of `grind`. I added K more specs to its context, which the proof never uses, in several forms. The
times are CPU seconds of `lean` on the file, of which 0.6 s is the import.

| Form of the K extra specs | K = 0 | K = 50 | K = 100 |
|---|--:|--:|--:|
| Lean hypothesis, unfolded statement (today's form) | 3.25 | 7.41 | 11.60 |
| Lean hypothesis, a wrapper structure around the statement | 3.24 | 6.73 | 10.32 |
| Lean hypothesis, a named constant applied to `μ` | 3.25 | 3.53 | 3.76 |
| the same, with the proof's own five specs named too | 2.79 | 3.02 | 3.24 |
| Lean hypothesis of type `True` | 3.25 | 3.31 | 3.38 |
| Iris persistent hypothesis, unfolded | 3.24 | 4.97 | 6.82 |
| Iris persistent hypothesis, a named proposition | 3.23 | 4.12 | 5.03 |

With no spec hypothesis at all, the five specs being global constants, the proof takes 2.75 s.
With 200 unfolded specs it fails after 16.4 s: `simp` reaches the default limit of 200,000
heartbeats.

The number of hypotheses is not what costs. One hundred hypotheses of type `True` add 0.13 s. The
size of their types costs, and only in tactics that read every hypothesis. At K = 100 the profile
categories `grind`, `grind simp` and `simp` grow from 0.67 s to 7.89 s. Proof-mode typeclass
inference grows from 0.44 s to 0.58 s, and the kernel from 0.15 s to 0.18 s. Each call of `grind`
normalizes every hypothesis, at about 18 ms per unfolded spec. A wrapper around the statement does
not help, because the statement is still a subterm. A named constant does.

The proof's own five unfolded specs already cost 0.46 s of its 3.25 s.

The second test isolates the tactics. Each file calls one tactic twenty times on a small goal,
under 100 specs in the Lean context. The table gives the time the 100 specs add to one call.

| Tactic | unfolded | named constant | `structure` interface |
|---|--:|--:|--:|
| `omega`, `simp`, `simp at`, `decide`, `assumption`, `trivial` | under 1 ms | under 1 ms | under 1 ms |
| `subst` | 4.5 ms | 0.5 ms | 0.5 ms |
| `cases` | 11 ms | 1 ms | 1.5 ms |
| `bv_omega` | 158 ms | 6 ms | 5 ms |
| `bv_decide` | 154 ms | 4.5 ms | 4 ms |
| `simp_all` | over 750 ms | 17 ms | 155 ms |
| `grind` | over 700 ms | 9.5 ms | 9.5 ms |

`grind` and `simp_all` with 100 unfolded specs do not finish within the default heartbeat limit, so
their entries are lower bounds. The third column uses a real `structure … (μ : Measure) : Prop`
with the statement as its field, which is the shape of xv6's interfaces. Its 100 hypotheses are
copies of one interface, where the other columns cycle through fifteen specs.

Specs in the Iris context cost in another way. Every proof-mode step carries the context, so the
cost is paid per step and reaches the kernel: at K = 100 unfolded, type checking grows from 0.15 s
to 0.82 s. Naming the proposition halves the slope and does not remove it. xv6's own notes measure
the same effect: about 3 ms of kernel time per step with an empty context and 14 ms with 35
hypotheses (`claude-notes/optimization.md`, lines 966 to 970).

### What this means for xv6

A read-only sweep of `Xv6/Proof*.lean` counted how the safety proofs hold callee specs. They are
hypotheses typed by named structures such as `HOLDING` in 907 theorems. A theorem that runs ten or
more machine steps takes two of them at the median, and no stepping theorem takes more than
eleven. They are used through step-free wrapper lemmas, so an unfolded contract rarely sits in a
long proof. The Proof files call `omega` 4,175
times, `decide` 11,431 times, `bv_decide` 149 times, `simp_all` 5 times and `grind` never.

Adding a measure parameter to each interface keeps this shape. By the table, eleven such
hypotheses add under 1 ms to a `bv_decide` and under 20 ms to a `simp_all`. The proofs would not
show it.

Two habits would bring the cost back. The first is a local `have` of an unfolded contract; the
sweep found 72 in 34 Proof files. The xv6 notes already record one such slowdown, a `simp_all`
under unfolded arm contracts that went from 5.58 s to 1.45 s when they were removed
(`claude-notes/optimization.md`, lines 1051 to 1061). The second is keeping specs as persistent
hypotheses of the Iris context, which the safety proofs do only for loops and recursion.

## Where a quantified measure stops helping

These are the modularity problems I found in the code. The first four exist today. The fifth is
what the library already works around with layers.

### Fuel is fixed where an obligation is created

`Obl.new` gives a new obligation any measure, chosen at that point, and a witness package is sized
where it is set up. The creator needs the cost of everything that will run under that obligation.
That code is often not the creator's callee. `FlagClient.pre` allocates the fuel of both threads
before they run, so its statement is `∃ μ₁ μ₂, clientRes μ₁ μ₂ ∗ (clientRes μ₁ μ₂ -∗ …)`: the
resource definition takes the measures as parameters, and allocation and use sit in one statement. A spec whose new obligation outlives the
call takes the measure from the caller, as the ticket lock's `acquire_spec (m : Measure)` does. In
the toy kernel the boot hook creates the promises of the threads it starts, and their fuel is
`stReserve`, `sReserve` and `secReserve`, three named definitions.

### Two readings of one spec give two unrelated measures

Each `obtain` produces a fresh `μ`. Fuel made in one lemma for a call in another lemma is usable
only if both lemmas take the measure and the spec as parameters. In xv6's staged proofs every
stage lemma would take a pair `(μf : Measure) (F : F_SPEC μf)` for each callee, and its statement
would show sums of them.

### A definition cannot name a hidden measure

An existential in `Prop` is eliminated only inside a proof. An invariant or a record that must
hold fuel for a given function takes the measure as a parameter, and the parameter spreads to
every statement that mentions the definition. The order of the quantifiers matters too. The specs
are stated under `variable {GF} …`, so the measure may depend on the ghost-state signature and its
instances. When I turned five specs into constants, each came out as a function of `GF`, `Idx` and
their instances.

### The toy kernel counts instructions

The toy kernel has no quantified measure. Every instruction costs one large unit of each bill
obligation, and a proof under a bill holds a unary budget of them. A read-only sweep found 59 lines
that carry a literal count or a closed measure, in 8 files, and 21 more lines that peel one unit
per instruction. The definition of `sReserve` in `PrimaryPromise.lean` is a sum. Its tail is
written again in a statement of `PrimaryDriver.lean`, and the tail of that in a statement of
`PrimaryThird.lean`. The copies must agree. The plan's own risk list says it: "Budgets tie counted
proofs to instruction counts" (`R4-integration.md`, section 6, item 6).

### A sum needs a static list of callees

A function value, or a loop whose bound comes from data, has no fixed sum. The library handles
both with layers. One unit of fuel at a higher layer buys any measure at a lower one
(`Obl.fuel_extend`). `Handoff.isTask` bounds a task's fuel by a layer and hides its measure, and
`Nondet.nest_spec` states its fuel at the layer of its argument. xv6 has the same cases: the
syscall table, the device switch, and the trap vector.

## Four ways to state the amount

### A. A named interface that takes the measure

The spec becomes a structure, and the theorem says that some measure satisfies it.

```lean
structure SET_SPEC (μ : Measure) : Prop where
  spec : ∀ (lc : Fuel) (i : ThreadId) (l : Loc) …, ⊢ l{{{ … Obl.fuel g 0 μ … }}} … l{{{ … }}}

theorem set_spec : ∃ μ, SET_SPEC μ
```

A client still runs `obtain ⟨μs, hs⟩ := set_spec`, and calls with `iapply hs.spec …`. Its
hypothesis is now `hs : SET_SPEC μs`. This removes the measured cost and nothing else: the test
proof goes from 3.25 s to 2.79 s and stays flat as specs are added. In xv6 the form is the
existing one with a parameter. A proof takes `{μp μh} (PU : PUSHOFF μp) (HO : HOLDING μh)` and
concludes `ACQUIRE (acquireFuel μp μh)`, and the link file ties the measures. The problems of the
previous section stay.

For the experiment a 30-line command produced the named forms from the existing theorems
(`scripts/fuel-study/Seal.lean`).

### B. One closed constant per function

Each function gets a global measure, `Acquire.fuel`, and a theorem `Acquire : ACQUIRE Acquire.fuel`.
The constant is defined at link time from the callees' constants, or taken from the existential by
`Classical.choose`. I checked the second way: the test proof compiles against five such constants
with no spec hypothesis in its context.

A constant has one identity and a definition can name it. That answers the second and third
problems. In xv6 the constants would live in the link files, above the proofs. A definition below
that level still cannot name them. It would need a table of measures passed once, as the kernel
addresses are, with the inequalities between entries as hypotheses. The creator of an obligation
still adds measures up, and the instruction counts stay.

### C. A spec asks for one unit of a class

The spec's fuel is one unit of each bill obligation at a fixed fuel layer, the function's class.
The statement is closed. No measure is quantified.

```lean
theorem set_spec_class (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds) … :
    ⊢ l{{{ … ∗ thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 1 1) ∗ … }}} hl(v(&set) #l) @ i l{{{ … }}}
```

The class spec follows from the existing one, because one unit at layer 1 buys the hidden measure
at layer 0. The proof extends the fuel with `Obl.fuel_extend_set` and applies the old spec. A
caller's class is above its callees'. The caller turns its unit into as many units of a lower
layer as its body needs, a count that stays inside its proof, and gives one of them to each call.

I checked three cases. `Flag.set` has class 1. `FlagClient.writer`, which calls it, has class 2:
its proof is the existing one with one added line and one renamed lemma, and it holds no spec
hypothesis and names no measure of the callee. The ticket lock's `acquire` waits, and its measure
contains a wait package. Its class is any layer above the successor of the layer it waits on, and
the derivation is the same.

The class scheme answers every problem of the previous section but the instruction counts inside
one body. A callee's spec is a global theorem, so the performance question does not arise. The
creator of an obligation needs the class of the code that will run, a layer. A function value
needs only a bound on its class, which is what `Handoff.isTask` already states.

It has two costs. The first is that the class appears in the statement. A function's class changes
when its call depth changes or when it waits on a new layer, and its callers' classes follow. Gaps
between classes absorb most such changes. The second is a constraint on layers. `Obl.new` gives an
obligation fuel at its own layer, the rules move fuel down a layer, and I found none that moves it
up. So every obligation on the bill during a call must sit at or above the callee's class. In
`FlagClient` the flag's obligation is at layer 0 and would have to be created at layer 2 or higher.
A convention settles it: obligations sit at multiples of `ω`, and classes are a lock level times
`ω` plus a call depth. The layer stack proposed in the liveness plan already puts kernel promises
at `ω` and above (`R4-integration.md`, section 8, question 2).

A variant stays inside one layer and has no such constraint. The class-`d` unit is `ℵ ^ d`, and
one unit of class `d + 1` pays any number of class-`d` units that the proof chooses. It follows
from `Obl.fuel_pow` and `Obl.fuel_mul`. This variant does not pay for a wait. A wait package holds
`▽` at a layer above the awaited one, and that `▽` exceeds every power of `ℵ`. This last step is my
reading of `Measure.layer_dominates`, not a Lean proof.

### D. A rank on the address pays for forward instructions

In the toy kernel a proof under a bill pays one large unit per instruction from a unary budget.
The budget can be a rank instead. The fuel of code at address `pc`, in a function that ends at
`stop`, is the large unit times the distance `stop - pc`.

```lean
theorem pcFuel_step (B : OblIds) (s : Measure) {stop pc pc' : Nat} (h : pc < pc') (h' : pc' ≤ stop) :
    pcFuel B s stop pc ⊢ |==> (pcFuel B s stop pc' ∗ Obl.fuels B s)

theorem pcFuel_enter (B : OblIds) (s : Measure) (stop pc : Nat) :
    Obl.fuels B (s * ℵ) ⊢ |==> (pcFuel B s stop pc ∗ Obl.fuels B s)
```

A forward instruction pays its unit from the address alone, with the side condition
`pc < pc' ≤ stop` on concrete addresses. Entering a function costs one unit `s * ℵ` whatever its
length. Both lemmas follow from `Obl.fuel_mul`. No count appears in a statement or in a proof of
straight-line code. A backward jump needs a new seat, paid by the loop's variant or by its wait
package. Code laid out of order needs a rank table chosen by the proof in place of the distance.

With classes, the unit `s * ℵ` is the class unit, and definitions such as `sReserve` would become
class units. This is the fuel arithmetic only. The step rules and the step tactic of the machine logic
would have to carry the rank, and a call instruction must take a second unit for the callee. I did
not build that.

HeapLang has no such rank, because substitution makes terms grow. Its proofs keep a count. The
count may be generous, since leftover fuel is dropped, and the case studies already do that.

### Not available: finding the count by unification

A proof could leave its measure as a metavariable and let each step instantiate it. The Iris proof
mode refuses such a goal: "istart does not support creating mvars"
(`scripts/fuel-study/proto/Inferred.lean`). The scheme would need a change in Iris-Lean first.

## What I would do

Judgment: for Lantana's case studies, adopt the named interface (A) as the convention. It is a
mechanical change, it removes a cost that is already 14% of the test proof, and it leaves the
client proofs as they are. Where a case study's layers allow it, the class form (C) is shorter for
clients.

Judgment: for xv6, the performance question is settled by the interface discipline that the safety
proofs already follow. The open decision is what amount a counted contract carries. A natural
number budget ties every contract to instruction counts. A measure parameter (A or B) is modular,
but every stage lemma and every definition that holds fuel becomes parametric in measures. Classes
with a rank on the address (C with D) give closed statements with no counts, for the price of a
class per function and a convention on layers.

I would try C with D on the toy kernel before deciding. The primary's 21 straight-line
instructions and the secondary's spin are a fair test: the first needs the rank, the second a
class unit inside a wait package. The trial would show what the step rules must carry.

## What was not checked

No experiment ran in the xv6 tree. The counts from the xv6 and toy-kernel sources come from two
read-only sweeps with regex scripts, and the effect of an inserted instruction was inferred by
reading.

The class scheme was checked on HeapLang specs only. The rank lemmas are proved, and the machine
rules that would use them are not written.

The liveness plan puts a per-computation obligation `k_run` at layer 0, with the process promises
below it (`R4-integration.md`, section 4). A carrier at layer 0 cannot hold class units of a
higher layer. Under that design only the `ℵ` variant applies to it, and that variant does not pay
for waits. I did not work out how the plan's waits would be paid.

The times were taken on a shared machine. Repeated runs differ by a few percent.

## Reproducing

After `lake build`, from the repository root:

```
scripts/fuel-study/all.sh
```

It prints every time quoted here and compiles the prototypes, in about ten minutes on one core.
`gen_client.py` and `gen_tactic.py` write the test files, and `run.py` times one. The prototypes
are `proto/Classes.lean` (class units, the rank lemmas, `Flag.set` at class 1),
`proto/ClassClient.lean` (the writer at class 2), `proto/ClassLock.lean` (the lock's `acquire`)
and `proto/Inferred.lean` (the refused metavariable). They contain no `sorry`, and
`proto/Axioms.lean` shows that they depend on Lean's three standard axioms only, as the library's
own specs do. They are not part of the library's build.

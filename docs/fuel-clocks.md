# One unit per call: classes and clocks for fuel

A spec can ask for one resource, `Budget G c`, and say nothing else about fuel. `G` is the
thread's bill and `c` is the class of the code. The proof opens the unit into an account at a
lower fuel layer. The account pays for the three kinds of code whose cost the proof cannot know:
calls, loops and waits. Each kind has its own rule and its own proof obligation, and only calls
and waits involve a layer.

This note develops schemes C and D of `docs/fuel-modularity.md` along the two ideas you proposed.
It is backed by Lean prototypes over the built library, in `scripts/fuel-study/proto/Budget*.lean`.
They port the flag client: `set`, `wait`, `writer`, `reader` and the setup `pre` are proved with no
measure in any statement and no opened callee spec. They add a loop, a recursion that branches
and whose caller has an infinite depth, a function that receives a new obligation while it runs,
and a jump of the toy machine. Every prototype theorem depends on the three standard axioms only,
and no file has a `sorry`.

The note uses three words in a fixed sense. The *bill* of a thread is the set of obligations it
burns fuel for at each step. A *unit* is the measure `1` at some fuel layer. A *rank* is the
position of a value in a well-founded order, written `⟪hwf, a⟫` as a measure.

## Three kinds of code have no count, and each has its own cover

For code of known size a proof counts the steps. Three kinds of code have no count. You observed
that each is paid by something that is above every count of its kind.

| The proof does not know | What is above it | Rule of the library | What the proof must show |
|---|---|---|---|
| what a callee costs | one unit at a higher layer | `Obl.fuel_extend` | the callee's class is lower |
| how many passes a loop makes | `ℵ`, in the same layer | `Obl.fuel_mul` | the variant goes down at each pass |
| how long another thread takes | `▽`, at a layer above the awaited obligation | `Wit.layer_ind` | the awaited obligation is lower, and each pass gets a credit of it |

The three rows use different parts of the measure algebra. A call moves between layers: one unit
at a layer becomes any measure at a lower layer (`Lantana/ProgramLogic/OblForest.lean:531`). A
loop stays in its layer and uses `ℵ`, which is above the rank of every well-founded relation
(`Lantana/Algebra/Measure.lean:47`). A wait uses `▽`, which at a layer is above every measure of
the lower layers (`Lantana/Algebra/Measure.lean:55`).

So a loop never raises the layer by itself. The layer rises under a loop only when the body calls
or waits, and then by the body's own rule.

A fourth kind fits the third row without a layer condition. A wait for an event that fairness
grants takes a package `b * ▽` at any layer (`Lantana/ProgramLogic/OblForest.lean:695`).

## A class has two digits, one for waits and one for calls

Today one layer answers two questions: which obligations the code may wait for, and how deep the
code may call. A class answers them separately (`scripts/fuel-study/proto/Budget.lean:20`).

```lean
structure Class (κ : Layer) where
  wait : Layer           -- the code waits only for obligations of a level below `wait`
  depth : Layer          -- the code calls only lower classes
  depth_lt : depth < κ   -- the depths stay below the bound of the development
```

Both digits are ordinals: `Layer` is `Ordinal.{0}` (`Lantana/Prelude/Ordinal.lean:103`). A class is
lower than another when its wait level is lower, or when the wait levels are equal and its depth
is lower.

A digit cannot be larger than a `Layer`, because a class names the layers its fuel sits at. In
the words of measures, a digit is as large as an embedded rank `⟪hwf, a⟫` and stays below `ℵ`.
The ranks of the well-founded relations on types of `Type 0` are the ordinals of `Ordinal.{0}`,
and `ℵ` is above all of them (`Lantana/Algebra/Measure.lean:18-22`).

The bound `κ` is there because the two digits cannot both be unbounded. A map of all pairs to
layers that kept the lexicographic order would put every ordinal below the layer of `(1, 0)`. The
ordinals below one ordinal form a set, and all ordinals do not. So a development fixes `κ`, which
may be any ordinal, and keeps its depths below it. With `κ := ω` the depths are the natural
numbers.

A class maps to fuel layers as the two digits of an ordinal
(`scripts/fuel-study/proto/Budget.lean:32-41`).

| What | Its fuel layer |
|---|---|
| the obligations of wait level `v` | `(κ + 2) * (v + 1)` |
| the unit of class `c`, which a spec asks | `(κ + 2) * c.wait + c.depth + 2` |
| the account of class `c`, which the proof spends | `(κ + 2) * c.wait + c.depth + 1` |

The interface needs four facts about these layers, and all four are proved
(`scripts/fuel-study/proto/Budget.lean:77-103`).

1. The account is below its unit. So a unit opens into any measure of the account.
2. The unit of a lower class is at or below the account. So one unit of the account is a
   callee's unit.
3. The obligations of a level below `c.wait` are below the account. So the code may wait for them.
4. Every depth of `c` is below the obligations of level `c.wait` and of the levels above. So those
   obligations can pay the code.

Fact 4 is what the second digit buys. An obligation of level `v` pays any call depth, as long as
the code does not wait for level `v` or above. The one condition left is the one that exists
today: a thread waits only for obligations below the ones it holds.

This removes the open point of the first note about `k_run` at layer 0. Levels rename today's
witness layers in an order-preserving way: layer `ℓ` becomes `(κ + 2) * (ℓ + 1)`. The lowest
obligations then sit at `κ + 2`, with every depth below them.

The wait digit has no bound, so levels above `ω` exist. The liveness plan asks for them for
kernel promises (`claude-notes/projects/liveness/liveness/R4-integration.md` in the xv6 tree,
section 8). The depth digit goes above `ω` once `κ` does; a later section uses the depth `ω`.

## A spec asks a unit, a proof spends an account

The two resources are big separating conjunctions over the bill
(`scripts/fuel-study/proto/Budget.lean:114-121`).

```lean
def Budget (G : OblIds) (c : Class κ) : IProp GF := [∗set] g ∈ G, Obl.fuel g c.unit 1
def Fund (G : OblIds) (c : Class κ) (μ : Measure) : IProp GF := [∗set] g ∈ G, Obl.fuel g c.clock μ
```

Every rule is one line over a rule of the library, except the wait, which takes about twenty.

| Rule | Statement | Derived from |
|---|---|---|
| `Budget.open` | `Budget G c ⊢ \|==> Fund G c μ`, for any `μ` | `Obl.fuel_extend` |
| `Fund.steps` | `Fund G c μ ⊢ Obl.fuels G μ` | `Obl.fuels_init` |
| `Fund.call` | `c' < c → Fund G c 1 ⊢ \|==> Budget G c'` | `Obl.fuel_layer_mono` |
| `Fund.loop` | `Fund G c (b * ℵ) ⊢ \|==> Fund G c (b * ⟪hwf, a⟫) ∗ Fund G c b`, for any `a` | `Obl.fuel_mul` |
| `Fund.pass` | `r a' a → Fund G c (b * ⟪hwf, a⟫) ⊢ \|==> Fund G c (b * ⟪hwf, a'⟫) ∗ Fund G c b` | `Obl.fuel_mul` |
| `Fund.wait` | below | `Wit.layer_ind` |
| `Fund.fairWait` | `Fair.fuels kw α F ⊢ Fund G c (b * ▽) ==∗ Fair.fuels kw α (F ∪ …)` | `Fair.fuels_add_map` |

The wait rule reads as a loop rule. `Q` is the loop's weakest precondition. It holds if it holds
given the cost `b` of one pass and the right to start again for each credit of the awaited
obligation `k` (`scripts/fuel-study/proto/Budget.lean:154`).

```lean
theorem Fund.wait (k : OblId) (h : ℓ < c.clock) (b : Measure) (Q : IProp GF) :
    □ ((Wit.cred k 1 ==∗ Q) ==∗ Fund G c b -∗ Q) ∗ Wit.layer k ℓ ∗ Fund G c (b * ▽ + b) ⊢ |==> Q
```

The measure of an account is written with symbols for the code whose cost is unknown. This is
the symbol of your second idea (`scripts/fuel-study/proto/Budget.lean:230-251`).

```lean
inductive Cost where
  | steps (n : Nat)        -- code of known size
  | call                   -- a call of a lower class
  | loop (pass : Cost)     -- a loop on a variant
  | wait (pass : Cost)     -- a loop that waits for an obligation
  | seq (a b : Cost)

def Cost.measure : Cost → Measure
  | .steps n => n
  | .call => 1
  | .loop b => b.measure * ℵ
  | .wait b => b.measure * ▽ + b.measure
  | .seq a b => a.measure + b.measure

theorem Budget.pay (κ : Cost) : Budget G c ⊢ |==> Fund G c κ.measure
```

A cost is a term that mirrors the control structure of a body. One unit pays any cost, and every
symbol is a measure at the account's own layer. The symbols nest: a loop whose pass calls and
waits is `.loop (.seq .call (.wait (.steps n)))`, still in one layer.

## The flag client has no measure left in its statements

The running example of the first note is the flag: `Flag.set` sets it, `Flag.wait` spins until
it is set, `writer` calls `set`, `reader` calls `wait`, and `pre` creates the obligations of the
two threads. All five are proved against the new interface in
`scripts/fuel-study/proto/BudgetFlag.lean`.

A caller no longer opens its callee's spec. This is `writer` in the library
(`Lantana/HeapLang/Examples/FlagClient.lean:66-84`):

```lean
theorem writer_spec : ∃ μ : Measure, ∀ (i : ThreadId) (k kl : OblId),
    ⊢ l{{{ … ∗ ([∗set] g ∈ ({k, kl} : OblIds), Obl.fuel g 0 μ) ∗ … }}} … := by
  obtain ⟨μs, hfs⟩ := Flag.set_thread_spec
  refine ⟨4 + μs, fun i k kl => ?_⟩
  …
  iapply hfs 1 i xLoc {k, kl} k 0 _ $$ [HT HK HG Hfs Hk Htk]
```

This is the same theorem against `Budget` (`scripts/fuel-study/proto/BudgetFlag.lean:295`):

```lean
theorem writer_spec {c' c : Class κ} (hc : c' < c) (i : ThreadId) (k kl : OblId) (ℓ : Layer) :
    ⊢ l{{{ … ∗ Budget {k, kl} c ∗ … }}} … := by
  …
  imod Budget.enter _ c (nat% bodySteps writer) (nat% bodyCalls writer) $$ HF with ⟨HF, Hcalls⟩
  …
  imod Fund.callNat _ c hc 0 $$ Hcalls with ⟨-, Hfs⟩
  iapply set_thread_spec c' 1 i xLoc {k, kl} k ℓ _ $$ [HT HK HG Hfs Hk Htk]
```

The call takes one unit of the account and the proof `hc` that the callee's class is lower. The
rest of the proof is the library's, line for line.

A wait no longer names its measure. The library's `wait_spec` starts with
`refine ⟨5 * ▽ + 5, …⟩` and asks fuel at `ℓ.succ`
(`Lantana/HeapLang/Examples/Flag.lean:364-371`). The new one asks `Budget G c` for any class
with `ℓ < c.clock`, and its proof pays `Cost.wait (.steps n)` where `n` is computed from the code
(`scripts/fuel-study/proto/BudgetFlag.lean:199`).

The setup no longer quantifies the threads' fuel. The library's `pre` concludes
`∃ μ₁ μ₂ : Measure, clientRes μ₁ μ₂ ∗ (clientRes μ₁ μ₂ -∗ …)`
(`Lantana/HeapLang/Examples/FlagClient.lean:185-192`). The new one concludes
`clientRes ∗ (clientRes -∗ …)` (`scripts/fuel-study/proto/BudgetFlag.lean:405`). Each obligation
is born with one unit at its level: the flag and the writer's return at level `0`, the reader's
return at level `1` because the reader waits for the flag. The specs of the four functions hold
for every bound `κ`. Only `pre` fixes one, and takes `ω`.

Of the six problems of the first note, four are gone in this port. No spec hypothesis is in a
context, no creation site knows a measure, no two measures need to be equal, and a definition can
mention `Budget G c`. Unknown callees are not in this example. A spec for them would carry a
class where `Handoff.isTask` carries a layer and a hidden measure today. Counts are the subject
of the next two sections.

## A loop stays in its layer

`countdown` is `rec loop n := if n ≤ 0 then () else loop (n - 1)`. Its spec asks `Budget G c` for
any class and names neither the variant nor a count
(`scripts/fuel-study/proto/BudgetLoop.lean:67`).

The proof has three moves. The unit pays `Cost.loop (.steps b)`, which is `b * ℵ` at the account's
layer. `Fund.loop` starts the loop at the rank of `n`, which the proof knows only now. Then an
induction on the variant uses `Fund.pass` once per pass, with the proof obligation `m < m + 1`
(`scripts/fuel-study/proto/BudgetLoop.lean:28-64`).

The class of `countdown` is the class of its body. Nothing in the proof compares two layers.

`Nondet.nest` is the opposite case and I did not port it. Each pass creates a flag, forks the
rest of the recursion on it and waits for it, so the wait digit must grow with `n`
(`Lantana/HeapLang/Examples/Nondet.lean:13`). The depth digit would still not move.

## A recursion that branches takes depths, and a depth may be infinite

`tree` is `rec tree n := if n ≤ 0 then () else (tree (n - 1); tree (n - 1))`. It calls itself
twice, so one pass per step down of a variant does not pay for it. Its two calls are two calls of
a lower class instead. `tree n` has the depth `n`, and its unit pays two units of the depth
`n - 1` (`scripts/fuel-study/proto/BudgetTree.lean:30`). No power of `ℵ` is involved.

`grow` is `λ _, let n := chooseNat (); tree n`. No natural depth is above every `tree n`. Its
spec asks `Budget G c` for any class with `ω ≤ c.depth`, and the call of `tree n` uses that the
depth `n` is below such a depth (`scripts/fuel-study/proto/BudgetTree.lean:80`,
`scripts/fuel-study/proto/Budget.lean:62`). The least such class has the depth `ω`. It exists in
any development whose bound is above `ω` (`scripts/fuel-study/proto/BudgetTree.lean:106`).

## The code is the measure

Your second idea is that a thread's code is itself a decreasing measure, refreshed where the
code has unknown size. In the interface above this is one definition: a clock is an account
whose measure is a rank times a unit (`scripts/fuel-study/proto/Budget.lean:256-267`).

```lean
def Clock (s : Measure) (hwf : WellFounded r) (a : A) : IProp GF := Fund G c (s * ⟪hwf, a⟫)

theorem Budget.clock : Budget G c ⊢ |==> Clock G c s hwf a          -- start at any rank
theorem Clock.tick (h : r a' a) : Clock G c s hwf a ⊢ |==> Clock G c s hwf a' ∗ Fund G c s
```

A clock pays `s` whenever the rank goes down. Code of known size is then a loop over what is left
of the code: the rank is the remaining code, and every step lowers it without a proof obligation
from the user. A refresh is a tick of an enclosing clock, or one of the three rules above.

### HeapLang: the count comes from the size of the body

Reading the head steps of HeapLang, every one except one makes the expression smaller. The
exception is the application of a closure value. So the proof mode's present account,
`Obl.fuels G (n + 1)` with one unit taken per step, is already a clock over the natural numbers.
What the user still types is the starting count.

The prototype computes it. `size` counts the nodes of an expression that are not values or
variables, and `nat% bodySteps f` evaluates the size of `f`'s body to a numeral when the proof is
elaborated (`scripts/fuel-study/proto/BudgetFlag.lean:20-104`). A `λ` written in place, as in a
`let`, has its body counted with the code around it. The application of any other closure is a
call and counts one: the unit handed to the callee.

`size` is an ordinary Lean function, by structural recursion on the syntax. `nat% t` is a term
elaborator of ten lines. It reduces the closed term `t` with the kernel's reducer and puts the
numeral in its place, so the proof holds `4` and not `bodySteps writer`. One evaluation takes
0.6 to 3 ms for the functions of the examples, which have 2 to 30 steps. The time is linear in
the body: 79 ms for 1000 nodes and 0.93 s for 10000
(`scripts/fuel-study/proto/SizeBench.lean`). A proof evaluates it once, at entry.

The three places where HeapLang code has unknown size get the three rules. A call of another
function takes `Fund.call` and the class order. A function that calls itself is a loop or a wait,
and its proof says which at entry, with `Budget.pay (.loop …)` or `Budget.pay (.wait …)`. The
cost of one pass is again the size of the body.

`size` is not proved to bound the steps, and soundness does not need it. A count that is too
small makes a proof fail at the step where the account is empty. It cannot make a wrong spec
provable.

Two numbers are left in the ported proofs, and both come from the prototype rather than the
scheme. The step tactics work on `Obl.fuels`, which forgets layers, so the entry splits the
account into steps and call units (`Budget.enter`), and each call says how many call units remain
(`Fund.callNat … 0`). A step tactic that works on `Fund` would remove both.

### Machine code: the rank is the address, and a loop adds its variant

Machine code has no size that decreases, but an address in straight-line code does. The clock of
machine code ranks the pair of a loop variant and the distance to the end of the code, in
lexicographic order (`scripts/fuel-study/proto/Budget.lean:269-308`).

```lean
def CodeClock (s) (hwf) (a : A) (stop pc : Nat) := Clock G c s (CodeLt.wf hwf) (a, stop - pc)

theorem CodeClock.forward (h : pc < pc') (h' : pc' ≤ stop) :
    CodeClock G c s hwf a stop pc ⊢ |==> CodeClock G c s hwf a stop pc' ∗ Obl.fuels G s
theorem CodeClock.back (h : r a' a) :
    CodeClock G c s hwf a stop pc ⊢ |==> CodeClock G c s hwf a' stop pc' ∗ Obl.fuels G s
```

An instruction that moves forward is paid by the address, with a side condition that `omega`
closes. A jump back is paid by the variant, and the variant going down is the user's proof
obligation. No instruction is counted, and one unit starts the clock anywhere
(`Budget.codeClock`).

The pair is the simplest rank that works. Any well-founded order on what the proof tracks would
do, as with `termination_by`: nested loops take a longer tuple, and a function with two loops in
sequence takes a phase number in front.

Lantana's toy machine already has the innermost clock. Its ledger keeps each hart's fuel at the
rank of its program, so the rules for instructions that move on ask no fuel
(`Lantana/ToyMach/Resources.lean:849`). A jump has no lower program to go to, and its rule asks
the caller for `Obl.fuels B ℵ` (`Lantana/ToyMach/RulesAt.lean:281`). The prototype pays that
`ℵ` from a loop clock, when the loop's variant goes down
(`scripts/fuel-study/proto/BudgetMach.lean:22`).

```lean
theorem wpHartAt_jump_clock (cl : Class κ) (hwf : WellFounded r) (hr : r a' a) :
    Clock B cl ℵ hwf a ⊢
      ▷ (£ 1 -∗ Clock B cl ℵ hwf a' -∗ wpHartAt γs g h i cnt B (code l)) -∗
      wpHartAt γs g h i cnt B (.jump l)
```

This shows how clocks nest. The unit of the loop clock is `ℵ`, which is what starts the ledger's
clock once. In general the unit of a clock is whatever starts the clock below it, `s * ℵ`, and
all the clocks of one function live in one layer.

The xv6 toy kernel has a ledger clock one level finer, and counts the level above it by hand. Its
ledger pays the Sail steps inside an instruction, and each instruction costs the caller
`hartLarge`, which is `hartUnit * ℵ + hartUnit` (`toy/MachCSL/Ledger.lean:292`,
`toy/MachCSL/WpAt.lean:88`). The
instructions are then counted: `stReserve` is `lapMeasure 10`, and `sReserve` is
`lapMeasure 10 + (lapMeasure 11 + bundles 2 2 + (lapMeasure 2 + bundles 1 3))`
(`toy/MachToy/PrimaryPromise.lean:54-61`). `bundle n` is `lapMeasure n + lapMeasure n * ▽`
(`toy/MachToy/PrimaryWait.lean:36`), which is `Cost.wait` of `n` instructions written by hand.

With the interface of this note the reserve of a promise would be one unit at the promise's
level. The code would run on a `CodeClock` with the unit `hartLarge`, so `CodeClock.forward` hands
each instruction exactly what `wpLoopIn_restart_any` asks. The poll's wait would be `Fund.wait` or
`Fund.fairWait`. I have not compiled this against the toy kernel's tree.

## Obligations that are created, received and passed on

A bill changes while code runs, and each change has a rule that names no measure.

An obligation is born with one unit at its level. `Obl.new` gives the new obligation fuel `μ` at
a layer `ℓ` of the creator's choice (`Lantana/ProgramLogic/OblForest.lean:740`). The creator
takes `ℓ := Class.level κ v` and `μ := 1`. `Budget.ofLevels` turns that unit into the unit of any
class that does not wait for level `v` (`scripts/fuel-study/proto/Budget.lean:207`). This is how
`pre` lost its two measures.

A running function takes a new obligation into its account. `Fund.adoptInto` extends the steps
and the call units that are left to the new obligation, for one unit of it above the account
(`scripts/fuel-study/proto/BudgetObl.lean:38`). `initSet` creates a flag with `Flag.init` and
then sets it, and the only thing it says about the flag's fuel is the `1` it asks `init` for
(`scripts/fuel-study/proto/BudgetObl.lean:73`).

A function that returns an obligation to its caller follows the library's present convention.
The caller chooses the measure `m` the obligation comes back with
(`Lantana/HeapLang/Examples/Flag.lean:276-283`). With classes the caller chooses `1`. A wrapper
that passes the obligation further up asks its callee for `m + 1`: one unit to adopt it, and `m`
to pass on. No function counts the frames above it. This paragraph is a design; only the case
`m = 1` is in the prototype.

An obligation that leaves the bill takes its share of the account with it, by `Obl.fuels_subset`
as today. A forked thread starts with the level units of the obligations it is given, and its
top function has a class. I did not prototype the fork. `Nondet.nest` would be the test, since
it now names `3 + (1 + (1 + (100 + μfi + μfs + μfw)))` for the obligation it gives to its child
(`Lantana/HeapLang/Examples/Nondet.lean:120`).

## Choices I looked at

### How a function names its class

In the prototype a spec is polymorphic in its class and takes the order as a hypothesis:
`writer_spec {c' c} (hc : c' < c)`. This keeps numbers out of statements, but a function three
calls deep would take three classes and two hypotheses.

One alternative states a spec at a fixed distance above any base class, `Budget G (c.up 2)`. The
call's side condition is then `1 < 2` by `decide`. A callee that grows deeper breaks its callers'
statements, as a universe bump does.

The other alternative gives each function a named depth, defined from its callees:
`def writer.depth := Flag.set.depth + 1`. The side condition follows from the shape of the
definition, so a callee that grows deeper changes one definition and no proof.

Judgment: named depths. They are scheme B's one constant per function, with a depth in
place of a measure, and they never enter a proof context.

### Where a clock lives

A clock can live in the state interpretation, as the two toy machines' ledgers do, or in the
proof as a resource, as in this note.

A ledger makes the rules for ordinary instructions silent about fuel. But it holds one clock for
each thread. So every jump must start the clock again and the caller must hand in an `ℵ`, and a
caller cannot keep its own clock aside while a callee runs.

A clock in the proof composes with frames. The caller's clock sits in its continuation during a
call, and the callee starts its own from its unit. The price is that step rules take the clock as
a premise.

Judgment: keep the ledger for the finest level, the Sail steps inside one instruction, where
there are no frames. Put the clocks above it in the proof.

### A counted clock or a ranked one

HeapLang keeps the counted clock, because its tactics unify `n + 1` at each step for free and the
count now comes from `size`. Machine code takes the ranked clock, because addresses give the rank
and an instruction count would have to be kept in step with the code.

### Classes as powers of `ℵ` in one layer

The first note's prototype also tried `cls d = ℵ ^ d` in a single layer. It cannot pay a callee
that waits: at any layer above `0`, `▽` is at or above every power of `ℵ`, since such a power has
the same value at every layer and `▽` is above the lower layers
(`Lantana/Algebra/Measure.lean:130`). I did not check this inequality in Lean. Powers of `ℵ`
remain the right cover for nested loops inside one function.

### A unit that covers what any one step may need

The toy kernel's `hartUnit` is `1 + 1 * ▽`: one step and one fairness package
(`toy/MachCSL/Ledger.lean:288`). The same device would serve a code clock: with the unit
`step + 1`, an instruction that calls finds its callee's unit in its own tick, and the entry
would not count calls apart from steps. I did not prototype it.

### A triple that hides the bill and the unit

Every ported spec repeats `threadExpr i C e ∗ thCarriers i G ∗ Budget G c`. A triple notation
that takes `G` and `c` after the thread would hide all three. Judgment: do it once the rules have
settled, since it only shortens statements.

## What is proved and what is only designed

Proved in Lean, on the built library, with the three standard axioms and no `sorry`:

- the four facts about the layers of a class, and the transitivity of the class order;
- every rule of the table, `Budget.ofLevels`, `Budget.two`, `Fund.adoptInto`, `Clock.tick`,
  `CodeClock.forward` and `CodeClock.back`;
- the flag client: `set_thread_spec`, `wait_spec`, `writer_spec`, `reader_spec`, `pre`;
- `countdown_spec`, `initSet_spec`, and `Flag.init` at any class from the library's spec;
- `tree_spec` at the depth `n`, and `grow_spec` at any infinite depth;
- the toy machine's jump paid by a loop clock.

Designed and not proved:

- step tactics on `Fund`, a tactic for entry, and a triple notation;
- that `size` bounds the steps of straight-line code;
- the fork, and a wrapper that passes an obligation up;
- `Nondet.nest`, and the ticket lock natively: the first note only derived a class spec for
  `acquire` from the library's;
- anything in the xv6 tree: the instruction clock of MachCSL and the toy kernel's reserves.

Not measured: the elaboration time of the ported proofs against the originals. They hold no spec
hypothesis, so the cost the first note measured cannot arise. The entry and call lemmas add work
of their own, which I did not time.

## What I would do next

Judgment: port `Nondet.nest`, then the toy kernel's primary promise. `nest` exercises the fork, a
wait digit that grows and three callees at once. The primary promise is where the counts are
today, and it is small enough to compare line by line.

Three questions would change the design, and I would like your answer before that work.

1. Should a statement be polymorphic in its class, or name a depth constant for each function?
2. Should the instruction clock of MachCSL live in the proof, with the ledger kept for Sail
   steps only?
3. Is an unproved `size` acceptable as the source of counts, or should the entry be a ranked
   clock in HeapLang too, at the cost of a side condition per step?

## Reproducing

After `lake build`, `scripts/fuel-study/budget.sh` compiles the six prototype files, prints the
axioms of twenty-six theorems, and searches the sources for `sorry`. It takes about three
minutes. `scripts/fuel-study/proto.sh SizeBench` prints the times of `nat%`.

| File | What it holds |
|---|---|
| `proto/Budget.lean` | classes, `Budget`, `Fund`, the rules, `Cost`, `Clock`, `CodeClock` |
| `proto/BudgetFlag.lean` | `size`, `nat%`, the flag and its client, `pre` |
| `proto/BudgetLoop.lean` | `countdown` |
| `proto/BudgetObl.lean` | `Fund.adoptInto`, `Flag.init` at any class, `initSet` |
| `proto/BudgetMach.lean` | the toy machine's jump and loop entry |
| `proto/BudgetTree.lean` | `tree` at the depth `n`, `grow` at an infinite depth |
| `proto/SizeBench.lean` | the time of one evaluation of `nat%` |

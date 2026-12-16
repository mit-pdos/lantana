# One unit per call: depths, gas and clocks for fuel

A spec can ask for one resource, `Budget G w d`, and say nothing else about fuel. `G` is the
thread's bill, `w` is the wait level of the call and `d` is the depth of the function. The depth
is a measure, and each function names its own. The proof turns the unit into one unit for each
step of its body, and a check on the size of the code hands them out. Code of unknown size needs
a proof obligation instead: a lower depth for a call, a variant for a loop, a lower layer for a
wait.

This note develops schemes C and D of `docs/history/lantana/fuel-modularity.md`. This version follows your review
of 4 December 2026. The depth moved from the fuel layer into the measure, so the bound `κ` and
`span` are gone. Each function names its depth. The size of the code bounds the steps. Machine
code has one rule for every jump.

The design is backed by Lean prototypes over the library of commit `e82e6da`, in
`docs/history/lantana/fuel-study/proto/`.
They port the flag client: `set`, `wait`, `writer`, `reader` and the setup `pre`. No statement
has an `∃ μ : Measure`, and no proof opens a callee's spec. They add a loop, a recursion that
branches and whose caller has an infinite depth, a function that receives a new obligation while
it runs, a function that calls a function it is given, and the jump and wait rules of the toy
machine. The 38 listed theorems depend on the three standard axioms only, and no file has a
`sorry`.

The note uses six words in a fixed sense. The *bill* of a thread is the set of obligations it
burns fuel for at each step. A *wait level* is an ordinal that says which obligations a call may
wait for. A *depth* is a measure that says which functions a function may call. A *unit* of a
depth is the measure a spec asks for each obligation of the bill. The *gas* is a resource that
gives one unit for each step of a body. A *rank* is the position of a value in a well-founded
order, written `⟪hwf, a⟫` as a measure.

Below, `Budget.lean:21` stands for `docs/history/lantana/fuel-study/proto/Budget.lean:21`, and likewise for
the other files of that directory. The quoted statements leave out implicit arguments and the
`(GF := GF)` annotations. A citation of a file under `Lantana/` is of commit `e82e6da`, the
commit of this note; ToyMach's ledger and its jump rule changed after it (`docs/toymach.md`, §6).
The prototypes are read at that commit and build against its library, whose logic is
step-indexed: the laters and later credits in their statements (`▷`, `£ 1`, `£ₒ lc`) are of that
logic. The present library has neither, the prototypes do not build against it, and its forms of
these rules are in `docs/budget.md`.

## The five questions of the review, in short

1. `κ` cannot be the bound of all measures, and it is no longer needed. That bound is an
   `Ordinal.{1}` and a layer is an `Ordinal.{0}`. The depth is now a measure itself, so every
   measure is a depth and nothing bounds them. The section "A depth is a measure" has the
   definitions.
2. `span` only made room. Under each wait level it reserved a layer for the unit and a layer for
   the account of every depth below `κ`. With the depth in the measure a wait level takes two
   layers, and `span` is gone.
3. `Cost.wait` names no layer and no obligation. Its measure uses `▽` at the layer of the
   account, which is above every measure of every lower layer. The layer is compared where the
   proof waits, against the obligation it waits for at that moment. The section "Which layer a
   wait needs" covers two obligations and layers that are only known while the code runs.
4. Yes. One rule pays every jump of the toy machine, and one unit covers a call, a loop and a
   wait together (`wpHartAt_jump_unit`, `Budget.callLoopWait`).
5. A variant captures a call and does not capture a wait. The jump rule lowers a depth. A loop
   puts its variant in the depth, and a call is a jump to a lower depth. While a thread waits,
   nothing it owns goes down, so the head of a waiting loop takes a rule of its own.

## Three kinds of code have no count, and each has its own cover

For code of known size a proof counts the steps. Three kinds of code have no count. You observed
that each is paid by something that is above every count of its kind.

| The proof does not know | What is above it | Rule of the library | What the proof must show |
|---|---|---|---|
| what a callee costs | the unit of a higher depth, in the same layer | `Obl.fuel_mono` | the callee's depth is lower |
| how many passes a loop makes | `ℵ`, in the same layer | `Obl.fuel_mul` | the variant goes down at each pass |
| how long another thread takes | `▽`, at a layer above the awaited obligation | `Wit.layer_ind` | the awaited obligation is below the account, and each pass gets a credit of it |

Only the third row involves a layer. A call and a loop stay in the layer of the account. `ℵ` is
above the rank of every well-founded relation (`Lantana/Algebra/Measure.lean:47`). `▽` at a layer
is above every measure of the lower layers (`Lantana/Algebra/Measure.lean:55`).

A fourth kind fits the third row without a layer condition. A wait for an event that fairness
grants takes a package `b * ▽` at any layer (`Lantana/ProgramLogic/OblForestRules.lean:959`).

## Layers are for waits: a wait level takes two layers

A wait is the only reason fuel needs a layer. So the layers are numbered by wait levels alone
(`Budget.lean:18-24`).

```lean
namespace Wait
/-- The layer of the accounts of the wait level `w`. -/
def layer (w : Layer) : Layer := 2 * w + 1
/-- The layer of the obligations of the wait level `v`. -/
def level (v : Layer) : Layer := 2 * v + 2
```

A wait level is any ordinal of `Ordinal.{0}`, as a layer is
(`Lantana/Prelude/Ordinal.lean:103`). A function that runs at the wait level `w` keeps its fuel at
`Wait.layer w`. An obligation of the level `v` is created at `Wait.level v`.

The interface uses two facts about these layers, and both are proved (`Budget.lean:31`,
`Budget.lean:39`).

1. If `w ≤ v` then `Wait.layer w < Wait.level v`. The obligations of a level can pay the code
   that runs at that level or below.
2. If `v < w` then `Wait.level v < Wait.layer w`. Code at the level `w` may wait for the
   obligations of the levels below `w`.

Together they are the condition that exists today: a thread waits only for obligations below the
ones it holds.

Two layers for each level are the least that works. The one unit of an obligation must become
any measure of an account, which needs a strictly lower layer. An account must be strictly above
the obligations it waits for.

Levels rename today's witness layers in an order-preserving way: layer `ℓ` becomes `2 * ℓ + 2`.
The specs of the flag do not need the renaming. They take the flag's layer `ℓ` as it is, with
the hypothesis `ℓ < Wait.layer w`.

This answers the question about `span`. In the earlier version a class had two digits, a wait
level and a depth below a bound `κ`, and both were in the layer. `span` was `κ + 2`: under each
wait level, one layer for the unit and one for the account of every depth. No depth is in a
layer now, so the factor is `2`.

## A depth is a measure

The depth of a function is a `Measure`, and the unit of a depth is a measure at the account's
own layer (`Budget.lean:58`, `Budget.lean:141-144`).

```lean
/-- A measure is below another when it is below it at every layer. -/
instance : LT Measure := ⟨fun d' d => ∀ ℓ : Layer, Measure.rep ℓ d' < Measure.rep ℓ d⟩

/-- A measure above the sums and products of counts, `ℵ` and `▽`. -/
def big : Measure := (▽ + ℵ) ^ ℵ

/-- The unit of the depth `d`. -/
def unit (d : Measure) : Measure := big ^ (d + 1)
```

A deeper function has a larger unit in the same layer. No layer separates two depths.

Any measure is a depth. The examples use natural numbers, `ℵ` for a caller of `tree n` for every
`n`, sums of the depths of callees, and a rank `⟪hwf, a⟫` for the variant of a loop in machine
code.

This answers the question about `κ`. In the earlier version a depth was in the layer, so it had
to be a `Layer`, and a development fixed a bound `κ : Layer` on its depths. The bound of all
measures at a layer is `Measure.repTop ℓ`, which is a `Fuel`, an `Ordinal.{1}`
(`Lantana/Algebra/Measure.lean:103`). It is at or above `ℵ`, and `ℵ` is above the lift of every
ordinal of `Ordinal.{0}` (`Lantana/Algebra/Measure.lean:21-22`). So it is not a layer and cannot
be a `κ`. Your remark that the depth would then be represented in measures is the way out: a
depth that is a measure needs no bound.

### One unit pays every cost below its depth

The cost of a piece of code is written with symbols for the code whose cost is unknown. This is
the symbol of your second idea (`Budget.lean:147-176`).

```lean
inductive Cost where
  | steps (n : Nat)        -- code of known size
  | jump                   -- a machine jump: the fuel `ℵ` that the jump rule asks
  | call (d : Measure)     -- a call of a function of the depth `d`
  | loop (pass : Cost)     -- a loop on a variant, with the cost of one pass
  | wait (pass : Cost)     -- a loop that waits for an obligation, with the cost of one pass
  | seq (a b : Cost)

def Cost.measure : Cost → Measure
  | .steps n => (n : Measure)
  | .jump => ℵ
  | .call d => unit d
  | .loop b => b.measure * ℵ
  | .wait b => b.measure * ▽ + b.measure
  | .seq a b => a.measure + b.measure

/-- The calls of the cost are of depths below `d`. -/
def Cost.Below (d : Measure) : Cost → Prop
  | .steps _ => True
  | .jump => True
  | .call d' => d' < d
  | .loop b => b.Below d
  | .wait b => b.Below d
  | .seq a b => a.Below d ∧ b.Below d
```

A cost is a term that mirrors the control structure of a body. The symbols nest: a loop whose
pass calls and waits is `.loop (.seq (.call d') (.wait (.steps n)))`, still in one layer.

The theorem of the interface is that the unit of a depth is above every cost whose calls are of
lower depths (`Budget.lean:307`, `Budget.lean:346`).

```lean
theorem Cost.rep_le {d : Measure} (κ : Cost) (h : κ.Below d) :
    Measure.rep ℓ κ.measure ≤ Measure.rep ℓ (unit d)

theorem Budget.pay {d : Measure} (κ : Cost) (h : κ.Below d) :
    Budget G w d ⊢ |==> Fund G w κ.measure
```

The proof is ordinal arithmetic at one layer. Write `t` for `▽ + ℵ` and `b` for `big`, which is
`t ^ ℵ`. Every cost below `d` is at most `b ^ x * t ^ n` for some `x` at most `d` and some natural
number `n`. A call of the depth `d'` is `b ^ (d' + 1)`, and a loop, a wait or a sequence adds one
factor `t`. Since `t ^ n` is at most `b`, the cost is at most `b ^ (x + 1)`, so at most
`b ^ (d + 1)` (`Budget.lean:178-316`).

## A function names its depth

You chose named depths. A depth is defined from the depths of the callees
(`Budget.lean:115-134`).

```lean
/-- The sum of the depths of a list: a depth at or above each of them. -/
def Depth.sum (ds : List Measure) : Measure := ds.foldr (· + ·) 0

/-- A depth above the depths of a list: the depth of a function that calls functions of those
depths. -/
def Depth.above (ds : List Measure) : Measure := Depth.sum ds + 1

theorem Depth.lt_above {d : Measure} {ds : List Measure} (h : d ∈ ds) : d < Depth.above ds
```

These are the depths of the examples (`BudgetFlag.lean:157`, `BudgetFlag.lean:316`,
`BudgetTree.lean:20-23`).

```lean
abbrev setDepth : Measure := Depth.above []
abbrev writerDepth : Measure := Depth.above [setDepth]
abbrev treeDepth (n : Nat) : Measure := ((n + 1 : Nat) : Measure)
abbrev growDepth : Measure := Depth.above [ℵ]
```

The side condition of a call is that the callee's depth is in the caller's list, and `simp`
closes it. A callee that grows deeper changes its own constant, and no statement or proof of a
caller. The value of a depth never enters a proof.

The sum is the natural sum of measures. It stands in for a maximum, which `Measure` does not
have. The names are `abbrev`s because the proof mode matches at reducible transparency.

A function that takes a function as an argument takes the callee's depth as a parameter. Its own
depth is `Depth.above [d]` for the callee's `d`. The section on the size of code shows `twice`.

## A spec asks a unit, a proof spends an account

The two resources are big separating conjunctions over the bill (`Budget.lean:333-341`).

```lean
def fuelsAt (G : OblIds) (ℓ : Layer) (μ : Measure) : IProp GF :=
  iprop([∗set] g ∈ G, Obl.fuel g ℓ μ)

/-- The account of a function at the wait level `w`. -/
def Fund (G : OblIds) (w : Layer) (μ : Measure) : IProp GF := fuelsAt G (Wait.layer w) μ

/-- One unit of the depth `d` for each obligation of the bill, at the wait level `w`: what a
spec asks. -/
def Budget (G : OblIds) (w : Layer) (d : Measure) : IProp GF := Fund G w (unit d)
```

Every rule is one line over a rule of the library, except the wait, which takes about twenty.
The ordinal arithmetic is all in `Cost.rep_le`.

| Rule | Statement | Derived from |
|---|---|---|
| `Budget.pay` | `κ.Below d → Budget G w d ⊢ \|==> Fund G w κ.measure` | `Cost.rep_le`, `Obl.fuel_mono` |
| `Fund.steps` | `Fund G w μ ⊢ Obl.fuels G μ` | `Obl.fuels_init` |
| `Budget.mono` | `d' ≤ d → Budget G w d ⊢ \|==> Budget G w d'` | `Obl.fuel_mono` |
| `Budget.down` | `w' ≤ w → Budget G w d ⊢ \|==> Budget G w' d` | `Obl.fuel_layer_mono` |
| `Fund.lower` | `w' < w → Fund G w 1 ⊢ \|==> Budget G w' d`, for any `d` | `Obl.fuel_extend` |
| `Fund.loop` | `Fund G w (b * ℵ) ⊢ \|==> Fund G w (b * ⟪hwf, a⟫) ∗ Fund G w b`, for any `a` | `Obl.fuel_mul` |
| `Fund.pass` | `r a' a → Fund G w (b * ⟪hwf, a⟫) ⊢ \|==> Fund G w (b * ⟪hwf, a'⟫) ∗ Fund G w b` | `Obl.fuel_mul` |
| `Fund.wait` | in the next section | `Wit.layer_ind` |
| `Fund.fairWait` | `Fair.fuels kw α F ⊢ Fund G w (b * ▽) ==∗ Fair.fuels kw α (F ∪ …)` | `Fair.fuels_add_map` |

Units move down only: to a lower depth, or to a lower wait level. `Fund.lower` says that a call
at a strictly lower wait level does not look at the depth at all.

## Which layer a wait needs

The wait rule reads as a loop rule. `Q` is the loop's weakest precondition. It holds if it holds
given the cost `b` of one pass and the right to start again for each credit of the awaited
obligation `k` (`Budget.lean:385`).

```lean
theorem Fund.wait (k : OblId) {ℓ : Layer} (h : ℓ < Wait.layer w) (b : Measure) (Q : IProp GF) :
    □ ((Wit.cred k 1 ==∗ Q) ==∗ Fund G w b -∗ Q) ∗ Wit.layer k ℓ ∗ Fund G w (b * ▽ + b) ⊢ |==> Q
```

The cost symbol carries no layer. `Cost.wait b` is `b * ▽ + b` at the layer of the account. At
that layer `▽` is above every measure of every lower layer
(`Lantana/Algebra/Measure.lean:200`). So one symbol pays a wait for any obligation below the
account, and the cost does not say which.

The layer is compared where the proof waits. `Fund.wait` takes the obligation `k`, the fact
`Wit.layer k ℓ` and a proof of `ℓ < Wait.layer w`. The layer of an obligation is fixed when it is
created, and `Wit.layer` is persistent (`Lantana/ProgramLogic/OblForest.lean:342`,
`Lantana/ProgramLogic/OblForest.lean:740`). So an obligation never changes its layer. What
changes while code runs is which obligation the code waits for.

The wait level is a parameter of each call. It is not a property of the function or of the
thread. `wait_spec` holds for every `w` with `ℓ < Wait.layer w` (`BudgetFlag.lean:218`). A
function that waits for two obligations takes one `w` and two such hypotheses, and its caller
picks a `w` above both. If the two can come in either order, the same `w` serves.

A layer that is only known while the code runs comes with a bound from an invariant. The ticket
lock is the library's example. Each holder has its own unlock obligation `κ` at its own layer
`ℓ₀`, and a waiter meets a new holder at each round. The lock keeps lower bounds `layerLb` of its
layer `ℓ`, the proof of `acquire` gets `ℓ₀ ≤ ℓ` from them, and `acquire` asks its fuel at `ℓ.succ`
(`Lantana/HeapLang/Examples/TicketLock.lean:163`, `:1706`, `:1452-1456`). Its loop starts a new
witness induction for each holder, with `ℓ₀ ≤ ℓ` as the side condition
(`Lantana/HeapLang/Examples/TicketLock.lean:1444-1450`).

In the present interface `acquire` would ask `Budget G w acquireDepth` with `ℓ < Wait.layer w`.
Each use of `Fund.wait` would get `ℓ₀ < Wait.layer w` from `ℓ₀ ≤ ℓ`. Its cost would be
`.loop (.wait pass)`: a loop on the tickets ahead, and one wait for each holder. The library's
measure has this shape already, `(50 + 50 * ▽) * ℵ` at `ℓ.succ`. I did not port the ticket lock.

A thread's units come from its own obligations, at a wait level at or below theirs
(`Budget.ofLevels`). So a thread still waits only for obligations below the ones it holds. If
two threads wait for each other in an order that is decided while they run, the obligations have
to be created at layers that respect the decided order, as today. Judgment: the interface adds
no power here and takes none away. I have not proved a translation.

## The size of the code bounds the steps

You asked for step rules that bound the steps by the size of the code, with a proof obligation
from the user where the size is unknown. The prototype has them for HeapLang.

The gas is a clock whose rank is a size. It gives one unit of a depth each time the size goes
down (`Budget.lean:448`, `Budget.lean:470`, `Budget.lean:460`, `BudgetFlag.lean:116`).

```lean
/-- A unit of the depth `d` for each step of code of any size below `μ`. -/
def GasBelow (d μ : Measure) : IProp GF := Fund G w (unit d * μ)

theorem Budget.enter (ds : List Measure) :
    Budget G w (Depth.above ds) ⊢
      |==> (GasBelow G w (Depth.sum ds) ℵ ∗ Budget G w (Depth.sum ds))

theorem GasBelow.take {d μ' μ : Measure} (h : μ' < μ) :
    GasBelow G w d μ ⊢ |==> (GasBelow G w d μ' ∗ Budget G w d)

theorem GasBelow.next :
    threadExpr i C e ⊢ GasBelow G w d μ -∗ ⌜((size e : Nat) : Measure) < μ⌝ -∗
      |==> (threadExpr i C e ∗ GasBelow G w d ((size e : Nat) : Measure) ∗ Budget G w d)
```

A function of the depth `Depth.above ds` enters with `Budget.enter`. It gets the gas at `ℵ`,
which is above the size of any code, and one unit in hand. Between two steps the proof context
holds the unit in hand and the gas.

The tactic `gas_step HT HB HGas` takes one step (`BudgetFlag.lean:135-148`). It spends the unit
in hand on the step, and asks the gas for the next unit with `GasBelow.next`. The gas gives it if
the code that is left is smaller than the code at the last unit.

A unit in hand that is not spent on a step is a callee's unit: `Budget.callee` turns it into the
unit of any depth of the list `ds` (`Budget.lean:491`). So every step of a body has a unit,
whether the step is an ordinary one or a call. The entry counts nothing. The earlier version
split the account into counted steps and counted call units, and each call said how many call
units remained. Both numbers are gone.

### Known code: the size is computed

`size` counts the nodes of an expression that are not values or variables. This is an abridged
copy (`BudgetFlag.lean:22-51`).

```lean
def size : Exp → Nat
  | .val _ => 0
  | .var _ => 0
  | .app (.val v) e₂ => bodySize v + size e₂ + 1    -- a closure applied in place: with its body
  | .app e₁ e₂ => size e₁ + size e₂ + 1
  | .if e₀ e₁ e₂ => size e₀ + max (size e₁) (size e₂) + 1
  | …                                                -- every other node: its parts, plus one

def bodySize : Val → Nat
  | .rec_ _ _ e => size e
  | _ => 0
```

For closed code the side condition `size e' < size e` is decided by evaluation. The tactic
`size_lt` evaluates both sizes with the kernel's reducer and closes the goal with
`Nat.le_of_ble_eq_true … rfl`, which the kernel checks again (`BudgetFlag.lean:82-109`). The user
types `gas_step HT HB HGas` and no number.

### Unknown code: the proof owes an obligation

Four kinds of code are not straight code of a computed size. Each has its own obligation.

A call of a function that has a spec is the first. The proof does not step into the callee. It
focuses on the call and applies the callee's spec, which takes the unit in hand. The obligation
is that the callee's depth is in the caller's list. After the call, `gas_next` asks the gas for
the unit of the code that follows (`BudgetFlag.lean:338-355`).

A step into a recursive call is the second. The step unfolds the body again, so the code that
is left is larger than before, and the check refuses it with this message
(`GasFail.lean:17-42`).

```
error: the code that is left has the size 36, which is not below 21: a spec has to pay for it
```

The proof then says what pays for the call. It is the induction hypothesis at a lower depth for
`tree`, a pass of a loop with its variant for `countdown`, and the restart of a wait for
`Flag.wait`.

A function that is a variable is the third. Its body is not known, so the sizes are not
numerals. The check then compares them with the size of the unknown body left as it is, by
`simp` and `omega` (`BudgetFlag.lean:102`, `GasFail.lean:49-60`). The spec of the caller takes
the callee's depth as a parameter (`BudgetApply.lean:21-37`).

```lean
/-- The function `f` runs on one unit of the depth `d`, at the wait level `w`. -/
def runsAt (w : Layer) (d : Measure) (f : Val) : IProp GF :=
  iprop(∀ (lc : Fuel) (i : ThreadId) (G : OblIds) (C : List ECtxItem),
    l{{{ threadExpr i C hl(v(&f) #()) ∗ thCarriers i G ∗ Budget G w d }}}
        hl(v(&f) #()) @ i
      l{{{ (rv : Val), RET rv; threadExpr i C hl(&rv) ∗ £ₒ lc ∗ thCarriers i G }}})

/-- `twice f` for any function `f` of any depth `d`: its depth is the one above `d`. -/
theorem twice_spec (w : Layer) (d : Measure) (f : Val) … :
    runsAt w d f ⊢ l{{{ … ∗ Budget G w (Depth.above [d]) }}}
        hl(v(&twice) v(&f)) @ i
      l{{{ (rv : Val), RET rv; … }}}
```

`twice` is `λ f, (f (); f ())`. Its proof has the same moves as `writer`'s. This is the unknown
callee that the first note left open. `Handoff.isTask` hides a layer and a measure for it today
(`Lantana/HeapLang/Examples/Handoff.lean:140`), and `runsAt` names a wait level and a depth.

A bound of the user's own is the fourth. `GasBelow.next` takes any proof of its side condition,
and `GasBelow.take` takes any measure below the present one. So a proof can leave `size` and use
a rank of its own. One kind of code needs it: a function that a `let` binds to a variable and
that is applied later. `size` counts a closure where it is applied, so the step that binds it
leaves code that is not smaller, and the check refuses the step (`GasFail.lean:62-77`). No
example uses a rank of its own.

### What the check costs and what is not proved

One evaluation of a size takes 0.6 to 12 ms for the functions of the examples, which have 2 to
114 steps. The time is linear in the code: 78 ms for 1000 nodes and 0.93 s for 10000
(`SizeBench.lean`). A step evaluates two sizes, of the code at the last unit and of the code
that is left. Each prototype file compiles in 1.0 to 2.7 s.

I did not measure a large function. By the figures above the checks of a body of 100 steps would
take about a second in all. Keeping the last size as a numeral in the gas would halve that.

No theorem says that the size goes down at every step of known code. Each step proves its own
inequality. The gas is sound whatever `size` is, since its rules are rules of the library's
fuel. What is only tested is that the check accepts straight-line code. It did in the nine
ported functions.

## The flag client states a depth and nothing else about fuel

The running example of the first note is the flag: `Flag.set` sets it, `Flag.wait` spins until
it is set, `writer` calls `set`, `reader` calls `wait`, and `pre` creates the obligations of the
two threads. All five are proved against the interface in `BudgetFlag.lean`.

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

This is the same theorem against `Budget` (`BudgetFlag.lean:316-338`):

```lean
abbrev writerDepth : Measure := Depth.above [setDepth]

theorem writer_spec (w : Layer) (i : ThreadId) (k kl : OblId) (ℓ : Layer) :
    ⊢ l{{{ … ∗ Budget {k, kl} w writerDepth ∗ … }}} … := by
  …
  imod Budget.enter _ w [setDepth] $$ HF with ⟨HGas, HB⟩
  unfold writer xVal
  gas_step HT HB HGas
  …
  imod Budget.callee _ w (d := setDepth) (by simp) $$ HB with HB
  iapply set_thread_spec w 1 i xLoc {k, kl} k ℓ _ $$ [HT HK HG HB Hk Htk]
```

The statement holds for every wait level. The call takes the unit in hand, and its side
condition is that `setDepth` is in the list `[setDepth]`.

A wait no longer names its measure. The library's `wait_spec` starts with
`refine ⟨5 * ▽ + 5, …⟩` and asks fuel at `ℓ.succ`
(`Lantana/HeapLang/Examples/Flag.lean:364-371`). The new one asks `Budget G w waitDepth` for any
wait level with `ℓ < Wait.layer w`. Its proof enters with `Budget.enterWait`, which gives each
pass the gas of the body (`BudgetFlag.lean:218-238`).

The setup no longer quantifies the threads' fuel. The library's `pre` concludes
`∃ μ₁ μ₂ : Measure, clientRes μ₁ μ₂ ∗ (clientRes μ₁ μ₂ -∗ …)`
(`Lantana/HeapLang/Examples/FlagClient.lean:185-192`). The new one concludes
`clientRes ∗ (clientRes -∗ …)` (`BudgetFlag.lean:430`). Each obligation is born with one unit at
its level: the flag and the writer's return at level `0`, the reader's return at level `1`
because the reader waits for the flag. `Budget.ofLevels` turns these units into the units of
`writerDepth` and `readerDepth` (`BudgetFlag.lean:491-492`).

The first note listed six problems. In these ports no spec hypothesis is in a context, no
creation site knows a measure, no two measures need to be equal, a definition can mention
`Budget G w d`, and no proof types a count. The sixth problem is the unknown callee, and `twice`
is its only example here.

## A loop stays at its depth

`countdown` is `rec loop n := if n ≤ 0 then () else loop (n - 1)`. Its spec asks
`Budget G w countdownDepth` with `countdownDepth := Depth.above []`. It names neither the variant
nor a count (`BudgetLoop.lean:63`).

The proof has three moves. `Budget.enterLoop` pays a loop whose every pass has the gas of the
body. `Fund.loop` starts the loop at the rank of `n`, which the proof knows only now. Then an
induction on the variant uses `Fund.pass` once for each pass, with the proof obligation
`m < m + 1` (`BudgetLoop.lean:24-73`).

The depth of `countdown` does not depend on `n`. The passes are paid by `ℵ` inside one unit.

`Nondet.nest` is the opposite case and I did not port it. Each pass creates a flag, forks the
rest of the recursion on it and waits for it, so the wait level must grow with `n`
(`Lantana/HeapLang/Examples/Nondet.lean:13`).

## A recursion that branches puts its variant in the depth

`tree` is `rec tree n := if n ≤ 0 then () else (tree (n - 1); tree (n - 1))`. It calls itself
twice, so one pass for each step down of a variant does not pay for it. `tree n` has the depth
`n + 1`. Its gas gives units of the depth `n`, which is the depth of `tree (n - 1)`, and each of
its two calls takes one (`BudgetTree.lean:31`). The side condition is `n < n + 1`.

`grow` is `λ _, let n := chooseNat (); tree n`. No natural depth is above every `tree n`. Its
depth is `Depth.above [ℵ]`, and the call of `tree n` uses that `n + 1` is below `ℵ`
(`BudgetTree.lean:82`, `BudgetTree.lean:105`). `ℵ` is a measure like any other, so no bound of
the development is involved.

## Machine code: one rule for every jump

The toy machine's ledger already pays the instructions that move on, from the rank of the
program (`Lantana/ToyMach/Resources.lean:849`). A jump has no lower program to go to, and its
rule asks the caller for `Obl.fuels B ℵ` (`Lantana/ToyMach/RulesAt.lean:281`). The machine does
not say whether a jump is a call, a loop or a wait. So the prototype has one rule
(`BudgetMach.lean:23`).

```lean
theorem wpHartAt_jump_unit (w : Layer) {d' d : Measure} (hd : d' < d) {l : Label} :
    Budget B w d ⊢
      ▷ (£ 1 -∗ Budget B w d' -∗ wpHartAt γs g h i cnt B (code l)) -∗
      wpHartAt γs g h i cnt B (.jump l)
```

The jump takes the unit of a depth, pays its `ℵ`, and leaves the unit of any lower depth to the
target. The proof of the target decides what the target is.

The unit that is left is the single size you asked for. `Budget.pay` turns it into any cost
below its depth, and in particular into a call, a loop and a wait at once (`Budget.lean:508`).

```lean
theorem Budget.callLoopWait {d' d : Measure} (h : d' < d) (p : Cost) (hp : p.Below d) :
    Budget G w d ⊢
      |==> (Budget G w d' ∗ Fund G w (p.measure * ℵ) ∗ Fund G w (p.measure * ▽ + p.measure))
```

### A variant is a part of the depth

The earlier version had a separate clock for the variant of a loop. Now the variant is a summand
of the depth, and the jump back is the jump rule at a lower depth (`BudgetMach.lean:39`).

```lean
theorem wpHartAt_jump_variant (w : Layer) (d₀ : Measure) (hwf : WellFounded r) (hr : r a' a) :
    Budget B w (d₀ + ⟪hwf, a⟫) ⊢
      ▷ (£ 1 -∗ Budget B w (d₀ + ⟪hwf, a'⟫) -∗ wpHartAt γs g h i cnt B (code l)) -∗
      wpHartAt γs g h i cnt B (.jump l) :=
  wpHartAt_jump_unit w (Depth.add_lt_add_left (Depth.embed_lt hwf hr) d₀)
```

A call is the same rule, since the callee's depth is lower. So a depth that goes down covers
loops and calls with one obligation, `d' < d`. `tree` is the same idea in HeapLang.

A wait is the exception. While a thread waits, nothing it owns goes down. What goes down belongs
to the other thread. So the head of a waiting loop takes a rule of its own
(`BudgetMach.lean:49`).

```lean
theorem wpHartAt_wait (w : Layer) (k : OblId) (hℓ : ℓ < Wait.layer w) (hd : d' < d) {m : Prog} :
    □ (Budget B w d' -∗ (Wit.cred k 1 ==∗ wpHartAt γs g h i cnt B m) -∗
        wpHartAt γs g h i cnt B m) ∗
      Wit.layer k ℓ ∗ Budget B w d ⊢ wpHartAt γs g h i cnt B m
```

Each pass has a unit of a lower depth. The pass pays its jump back with the jump rule, and the
next pass starts from a credit of `k`. So the jump rule stays one rule, and the wait is a rule
about the head of the loop.

A loop whose variant should stay out of the depth can keep a clock instead. A clock is an
account whose measure is a rank times what one tick pays. `wpHartAt_jump_clock` pays a jump back
from a clock of `ℵ`, and `wpHartAt_loop_enter` starts the clock from a unit
(`Budget.lean:547-568`, `BudgetMach.lean:73-98`).

### The instruction clock lives in the proof

You confirmed that the instruction clock of MachCSL should live in the proof, with the ledger
kept for the Sail steps. The gas is that clock. The size of straight code at the address `pc`,
in a block that ends at `stop`, is `stop - pc` (`Budget.lean:577`).

```lean
theorem GasBelow.forward (d : Measure) {stop pc pc' : Nat} (h : pc < pc') (h' : pc' ≤ stop) :
    GasBelow G w d ((stop - pc : Nat) : Measure) ⊢
      |==> (GasBelow G w d ((stop - pc' : Nat) : Measure) ∗ Budget G w d)
```

An instruction that moves forward by any distance takes a unit of the gas, with a side condition
that `omega` closes. So a branch forward costs no depth. A jump back or out of the block takes
the unit in hand through the jump rule, and its target starts a gas of its own from the unit it
receives (`Budget.gas`, `Budget.lean:455`).

In Lantana's toy machine the ledger keeps paying the ordinary instructions. So `GasBelow.forward`
is proved as a rule about fuel, and no rule of the machine uses it.

The xv6 toy kernel is where it would be used. Its ledger pays the Sail steps inside an
instruction, and each instruction costs the caller `hartLarge`, which is
`hartUnit * ℵ + hartUnit` with `hartUnit := 1 + 1 * ▽` (`toy/MachCSL/Ledger.lean:288-292`,
`toy/MachCSL/WpAt.lean:88`). The instructions are then counted by hand: `stReserve` is
`lapMeasure 10`, and `sReserve` is
`lapMeasure 10 + (lapMeasure 11 + bundles 2 2 + (lapMeasure 2 + bundles 1 3))`
(`toy/MachToy/PrimaryPromise.lean:54-61`).

`hartLarge` is the measure of a cost with no call, up to the order of a sum. So the unit of any
depth pays one instruction, and the gas of addresses would hand each instruction its unit. The
reserve of a promise would be one unit at the promise's level, and no instruction would be
counted. I have not compiled this against the toy kernel's tree.

## Obligations that are created, received and passed on

A bill changes while code runs, and each change has a rule that names no measure.

An obligation is born with one unit at its level. `Obl.new` gives the new obligation fuel `μ` at
a layer `ℓ` of the creator's choice (`Lantana/ProgramLogic/OblForest.lean:740`). The creator
takes `ℓ := Wait.level v` and `μ := 1`. `Budget.ofLevels` turns that unit into the unit of any
depth, at any wait level at or below `v` (`Budget.lean:524`). This is how `pre` lost its two
measures.

A running function takes a new obligation into its gas. `GasBelow.adopt` extends the gas that is
left to the new obligation, for one unit of it above the account (`BudgetObl.lean:39`). `initSet`
creates a flag with `Flag.init` and then sets it. The only thing it says about the flag's fuel is
the `1` it asks `init` for (`BudgetObl.lean:70-90`).

A spec of the library that asks a measure at layer `0` is a spec at every depth.
`Budget.toLayerZero` turns a unit into any measure at layer `0`, and `init_thread_spec` is
derived from the library's `∃ μ` spec this way (`Budget.lean:515`, `BudgetObl.lean:53`). So code
against `Budget` can call such specs as they are.

A function that returns an obligation to its caller follows the library's present convention.
The caller chooses the measure `m` the obligation comes back with
(`Lantana/HeapLang/Examples/Flag.lean:276-283`). With units the caller chooses `1`. A wrapper
that passes the obligation further up asks its callee for `m + 1`: one unit to adopt it, and `m`
to pass on. This paragraph is a design. Only the case `m = 1` is in the prototype.

An obligation that leaves the bill takes its share of the gas with it (`GasBelow.subset`,
`Budget.lean:464`). A forked thread starts with the level units of the obligations it is given.
I did not prototype the fork. `Nondet.nest` would be the test, since it now names
`3 + (1 + (1 + (100 + μfi + μfs + μfw)))` for the obligation it gives to its child
(`Lantana/HeapLang/Examples/Nondet.lean:120`).

## Choices I looked at

### The depth in the layer or in the measure

The earlier version kept the depth in the layer. A call was then `Obl.fuel_extend`, one unit at a
layer for any measure below, and no arithmetic was needed. The price was the bound `κ`, the
factor `span`, and depths that had to be layers.

With the depth in the measure, a call is a comparison of two measures in one layer. The price is
`Cost.rep_le`, 130 lines of ordinal arithmetic that are proved once. Any measure is a depth,
layers are for waits only, and a wait level takes two layers.

Judgment: the depth in the measure.

### Powers of `ℵ` could not pay a wait, and powers of `(▽ + ℵ) ^ ℵ` can

The first note's prototype tried the unit `ℵ ^ d` in a single layer. It could not pay a callee
that waits: at a layer above `0`, `▽` is at or above every power of `ℵ`. I did not check that
inequality in Lean. The present unit has `▽` in its base, so a wait at the account's layer is
below it, and `Cost.rep_le` proves that.

### A unit for each step, or a count of steps

The earlier version computed a count of steps at entry from the size of the body, and a count of
calls beside it. The present one hands a unit to each step. A call is then a step whose unit goes
to the callee, and the entry counts nothing. The price is a size check at each step.

Judgment: a unit for each step. It is also what machine code needs, where one step of the body
may be an instruction that calls.

### The sum of the callees' depths, or their maximum

`Depth.above ds` is the sum of the list plus one. A maximum would be the least depth that works,
but `Measure` has no maximum, and a depth is never compared with a number. The sum costs
nothing.

### A triple that hides the bill, the unit and the gas

Every ported spec repeats `threadExpr i C e ∗ thCarriers i G ∗ Budget G w d`, and every step
names `HT HB HGas`. A triple notation that takes `G`, `w` and `d` after the thread, and step
tactics that find the three hypotheses by their shape, would hide them. Judgment: do it once the
rules have settled, since it only shortens statements.

## What is proved and what is only designed

Proved in Lean, on the library of commit `e82e6da`, with the three standard axioms and no
`sorry`:

- the two facts about the layers of a wait level, and `Depth.lt_above`;
- `Cost.rep_le`: the unit of a depth is above every cost whose calls are of lower depths;
- every rule of the table, `Budget.two`, `Budget.enter`, `Budget.enterLoop`, `Budget.enterWait`,
  `Budget.callee`, `Budget.jump`, `Budget.callLoopWait`, `Budget.ofLevels`, `Budget.toLayerZero`,
  `GasBelow.take`, `GasBelow.next`, `GasBelow.adopt`, `GasBelow.forward` and `Clock.tick`;
- the flag client: `set_thread_spec`, `wait_spec`, `writer_spec`, `reader_spec`, `pre`;
- `countdown_spec`, `initSet_spec`, and `Flag.init` at any depth from the library's spec;
- `tree_spec` at the depth `n + 1`, and `grow_spec` at a depth above `ℵ`;
- `twice_spec` for a callee of any depth;
- the toy machine: the jump rule, its instance for a variant, the wait rule, and the jump paid
  by a clock.

Checked by `#guard_msgs`: the three refusals of the size check and their messages.

Designed and not proved:

- that `size` goes down at every step of known code;
- a rank of the user's own in place of `size`, and the `let`-bound function that needs it;
- step tactics that find their hypotheses, and a triple notation;
- the ticket lock with its bound from an invariant, `Nondet.nest`, the fork, and a wrapper that
  passes an obligation up;
- anything in the xv6 tree: the gas of addresses in MachCSL and the toy kernel's reserves.

Not measured: the elaboration time of the ported proofs against the originals.

## What I would do next

Judgment: port the ticket lock, then the toy kernel's primary promise. The ticket lock has the
hardest case of the question on wait layers: a holder that changes, a layer bound that comes
from an invariant, and a loop around a wait. The primary promise is where the instruction counts
are today.

Two questions would change that work, and I would like your answer before it.

1. In machine code, may a jump back or out of a block lower the depth, with branches forward
   paid by the addresses? The alternative keeps the depth for calls and gives every loop a clock.
2. Is `size` enough as the one rank the tactics know? Code that binds a function with `let` and
   applies it later needs another rank, written by hand today.

## Reproducing

After `lake build` at commit `e82e6da`, `docs/history/lantana/fuel-study/budget.sh` compiles the eight
prototype files, prints the axioms of 38 theorems, and searches the sources for `sorry`. It
takes about fifteen seconds.
`docs/history/lantana/fuel-study/proto.sh SizeBench` prints the times of the size evaluation.

| File | What it holds |
|---|---|
| `proto/Budget.lean` | wait levels, depths, the unit, `Cost` and `Cost.rep_le`, `Budget`, `Fund`, the rules, the gas, `Clock` |
| `proto/BudgetFlag.lean` | `size`, the size check, `gas_step`, the flag and its client, `pre` |
| `proto/BudgetLoop.lean` | `countdown` |
| `proto/BudgetObl.lean` | `GasBelow.adopt`, `Flag.init` at any depth, `initSet` |
| `proto/BudgetMach.lean` | the toy machine's jump rule, its instance for a variant, the wait rule, the clock |
| `proto/BudgetTree.lean` | `tree` at the depth `n + 1`, `grow` at a depth above `ℵ` |
| `proto/BudgetApply.lean` | `runsAt`, and `twice` for a callee of any depth |
| `proto/GasFail.lean` | the three steps the size check refuses, with their messages |
| `proto/SizeBench.lean` | the time of one evaluation of a size |

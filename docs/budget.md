# Budgets: specifications that name no measure

A specification written with the budget framework asks one assertion, `Budget.unit G w d`, where
the original asks fuel of a measure that the prover chose. The caller never learns a measure, and
the proof never adds measures up. The framework lives in `Lantana/Budget/`. Its core is generic
in the language; the HeapLang part adds the size of code and four tactics.

This note is the reference for the framework and the guide for porting an example. Section 8 is
the guide. Section 9 says which examples are ported. Open questions for the owner are in
`docs/budget-questions.md`. The study that led here is in `docs/fuel-modularity.md` and
`docs/fuel-clocks.md`.

## 1. What changes in a specification

The original specification of `Flag.wait` quantifies a measure in front and asks fuel of that
measure at the layer above the flag's (`Lantana/HeapLang/Examples/Flag.lean:364`).

```lean
theorem wait_spec : ∃ μ : Measure, ∀ (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds) (k : OblId)
    (ℓ : Layer) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&wait) #l) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g ℓ.succ μ) ∗ isFlag l k ℓ }}} …
```

The budgeted specification has no measure. It takes a wait level `w` and asks one unit of the
depth of `wait` (`Lantana/Budget/HeapLang/Examples/Flag.lean:202`).

```lean
theorem wait_spec (w : WaitLevel) (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds) (k : OblId)
    (ℓ : Layer) (h : ℓ < w.fundLayer) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&wait) #l) ∗ thCarriers i G ∗
          Budget.unit G w waitDepth ∗ isFlag l k ℓ }}} …
```

Three terms appear. The bill `G` is the set of obligations that the thread carries
(`thCarriers i G`); each of them pays for every step. The wait level `w` says which obligations
the code may wait for (§2). The depth `waitDepth` is a constant of the function (§3).

A caller obtains the unit from its own gas with one tactic, `gas_unit HB : Flag.Budgeted.waitDepth`
(§7). A client that creates obligations gives them one unit of fuel, a seed (§5), and its
resources name no measure either.

## 2. Wait levels put funds and obligations on alternating layers

A wait level is a layer: `abbrev WaitLevel := Layer` (`Lantana/Budget/Core/WaitLevel.lean`). Two
functions map a wait level to the layers that the logic uses.

```lean
def WaitLevel.fundLayer (w : WaitLevel) : Layer := 2 * w + 1   -- the fuel of code at `w`
def WaitLevel.oblLayer (v : WaitLevel) : Layer := 2 * v + 2    -- the obligations of level `v`
```

Code at the wait level `w` waits for an obligation at a layer `ℓ` when `ℓ < w.fundLayer`. Fuel of
measure `1` at a layer above `w.fundLayer` becomes any measure at `w.fundLayer`. Hence an
obligation created at `v.oblLayer` pays for code at every level `w ≤ v`
(`WaitLevel.fundLayer_lt_oblLayer`), and code at a level `w > v` may wait for it
(`WaitLevel.oblLayer_lt_fundLayer`).

A thread that carries an obligation of level `v` therefore runs at a level `w ≤ v`, and it waits
only for levels below `w`. This is the layer discipline of the logic, stated once.

## 3. A depth is a measure above the depths of the callees

A depth is a measure: `abbrev Depth := Measure` (`Lantana/Budget/Core/Depth.lean`). Each function
names its depth with the list of the depths it calls.

```lean
def Depth.sum (ds : List Depth) : Depth := ds.foldr (· + ·) 0
def Depth.inner (ds : List Depth) : Depth := sum ds + 1    -- the depth of the gas of the body
def Depth.above (ds : List Depth) : Depth := inner ds + 1  -- the depth of the function
def Depth.unit (d : Depth) : Measure := unitBase ^ (d + 1) -- unitBase := (▽ + ℵ) ^ ℵ
```

A function that calls nothing has the depth `Depth.above []`. A function that calls `set` and
`wait` has the depth `Depth.above [setDepth, waitDepth]`. The tactics `depth_lt` and `depth_le`
prove the comparisons that the rules ask, such as `setDepth < Depth.inner [setDepth, waitDepth]`.

The order on measures is pointwise on the layers (`Lantana/Budget/Core/Measure.lean`:
`Measure.lt`, `Measure.le` and their lemmas). A depth may be infinite; nothing uses that it is a
number.

## 4. A cost describes what a piece of code needs

`Budget.Cost` is a small syntax of costs (`Lantana/Budget/Core/Cost.lean`).

```lean
inductive Cost where
  | steps (n : Nat) | large | call (d : Depth) | loop (pass : Cost) | wait (pass : Cost)
  | seq (a b : Cost)
def Cost.gas (d : Depth) : Cost := .loop (.call d)
```

`Cost.measure` is the measure that pays a cost, and `Cost.Below d κ` says that every call in `κ`
is of a depth below `d`. One theorem carries all the ordinal arithmetic of the framework.

```lean
theorem Cost.measure_le_unit (κ : Cost) (h : κ.Below d) : κ.measure ≤ d.unit
```

Proved: the unit of a depth pays every cost whose calls are of lower depths. No proof outside
`Cost.lean` compares two measures by hand.

## 5. Funds, units, paid costs and seeds

Four assertions are defined in `Lantana/Budget/Core/Fund.lean`. Each is fuel for every obligation
of a bill `G`.

```lean
def fund (G : OblIds) (w : WaitLevel) (μ : Measure) : IProp GF :=
  iprop([∗set] g ∈ G, Obl.fuel g w.fundLayer μ)
def unit (G : OblIds) (w : WaitLevel) (d : Depth) : IProp GF := fund G w d.unit
def paid (G : OblIds) (w : WaitLevel) (κ : Cost) : IProp GF := fund G w κ.measure
def seed (G : OblIds) (v : WaitLevel) : IProp GF := iprop([∗set] g ∈ G, Obl.fuel g v.oblLayer 1)
```

`unit` is what a specification asks. `paid` is what a proof holds after it has declared a cost.
`seed` is what new obligations carry. `fund` is the common form, and a proof uses it directly
only for a shape that the other three do not cover.

The proof mode does not unfold `unit`, `paid` or `gas` to `fund`. A conversion is a lemma:
`paid_call`, `paid_seq`, `paid_gas`, `seed_singleton`, `seed_pair`, `fund_singleton`.

The rules that a proof uses most are these.

| Rule | Statement |
| --- | --- |
| `pay κ (h : κ.Below d)` | `unit G w d ⊢ \|==> paid G w κ` |
| `unit_mono (hw : w' ≤ w) (hd : d' ≤ d)` | `unit G w d ⊢ \|==> unit G w' d'` |
| `unit_subset d (h : B ⊆ A)` | `unit A w d ⊢ unit B w d` |
| `unit_split (h₁ : d₁ < d) (h₂ : d₂ < d)` | `unit G w d ⊢ \|==> (unit G w d₁ ∗ unit G w d₂)` |
| `unit_fuels d` | `unit G w d ⊢ \|==> Obl.fuels G 1` |
| `unit_fork_step (h : K ⊆ G) d` | `unit G w d ⊢ \|==> (Obl.fuels G 1 ∗ Obl.fuels K 1)` |
| `unit_fork (h : K ⊆ G) (hd : d' < d)` | `unit G w d ⊢ \|==> (Obl.fuels G 1 ∗ Obl.fuels K 1 ∗ unit K w d')` |
| `unit_fork_lower (h : K ⊆ G) (hw : w' < w) d d'` | `unit G w d ⊢ \|==> (Obl.fuels G 1 ∗ Obl.fuels K 1 ∗ unit K w' d')` |
| `seed_unit (h : w ≤ v) d` | `seed G v ⊢ \|==> unit G w d` |
| `fund_adopt (h : w.fundLayer < ℓ) k μ` | `Obl.fuel k ℓ 1 ⊢ \|==> fund {k} w μ` |
| `unit_lower (h : w' < w) d d'` | `unit G w d ⊢ \|==> unit G w' d'` |
| `paid_wait_ind k (h : ℓ < w.fundLayer) Q` | `paid G w (.wait κ) ⊢ Wit.layer k ℓ -∗ □ ((Wit.cred k 1 ==∗ Q) ==∗ paid G w κ -∗ Q) -∗ \|==> Q` |
| `paid_fair_ind kw α Q` | `paid G w (.wait κ) ⊢ Fair.fuels kw α ∅ -∗ □ ((Fair.cred kw 1 ==∗ Q) ==∗ paid G w κ -∗ Q) -∗ \|==> Q` |

`seed_unit` is why a client names no measure: an obligation created with `Obl.fuel k v.oblLayer 1`
pays a unit of any depth at any level `w ≤ v`.

The fork rules pay the step of the parent and the first step of the child. `unit_fork_step` pays
no more: the child is paid by what it carries. `unit_fork` also pays the child's unit of a lower
depth, and `unit_fork_lower` its unit of any depth at a lower wait level.

## 6. Gas pays the steps and calls of a body, and a clock pays a loop

The gas and the clock are defined in `Lantana/Budget/Core/Gas.lean`.

```lean
def gas (G : OblIds) (w : WaitLevel) (d : Depth) (μ : Measure) : IProp GF := fund G w (d.unit * μ)
def clock (G : OblIds) (w : WaitLevel) (κ : Cost) (hwf : WellFounded r) (a : A) : IProp GF :=
  fund G w (κ.measure * ⟪hwf, a⟫)
```

`gas G w d μ` holds one unit of the depth `d` for each step of code of a size below `μ`. A proof
holds one gas hypothesis in place of a fuel hypothesis that it splits by hand. A function enters
its body with one of the entry rules.

| Entry | Statement |
| --- | --- |
| `enter` | `unit G w (Depth.above ds) ⊢ \|==> gas G w (Depth.inner ds) ℵ` |
| `enter_wait` | `unit G w (Depth.above ds) ⊢ \|==> paid G w (.wait (.gas (Depth.inner ds)))` |
| `enter_loop hwf a` | `unit G w (Depth.above ds) ⊢ \|==> (clock G w (.gas (Depth.inner ds)) hwf a ∗ gas G w (Depth.inner ds) ℵ)` |
| `enter_keep (h : d < Depth.above ds)` | `unit G w (Depth.above ds) ⊢ \|==> (unit G w d ∗ gas G w (Depth.inner ds) ℵ)` |

The gas gives a unit and stays the gas of a smaller size: `gas_take (h : μ' < μ)`, with the forms
`gas_step` (one step, as `Obl.fuels G 1`) and `gas_call` (a unit at a lower depth or wait level).
The tactics of §7 apply these and choose `μ'`.

A wait gives a fresh gas on each pass: `gas_wait_ind k (h : ℓ < w.fundLayer) Q` turns
`paid G w (.wait (.gas d))` into an induction whose step receives `gas G w d ℵ`. A wait for a
grant of a fairness witness has the same form, `gas_fair_ind kw α Q`, at every wait level. A loop on a
well-founded rank gives a fresh gas on each step down: `clock_tick κ hwf (h : r a' a)` turns
`clock G w κ hwf a` into `clock G w κ hwf a' ∗ paid G w κ`, and `paid_gas` reads `paid G w (.gas d)`
as `gas G w d ℵ`.

The bill of a thread changes, and the gas follows it. `gas_subset`, `gas_erase` and `gas_diff`
drop obligations. `gas_insert (h : w.fundLayer < ℓ) k d μ` adds the obligation `k` from its fuel
`Obl.fuel k ℓ 1`. `gas_insert_unit` also gives a unit of any depth for `{k}`, for the thread that
`k` moves to. `gas_adopt` makes the gas of one such obligation alone, of any size, and
`gas_union` joins two. `gas_waitLevel_mono (h : w' ≤ w)` moves the gas to a lower wait level.

## 7. HeapLang: the size of code and four tactics

The HeapLang part is `Lantana/Budget/HeapLang/Size.lean` and
`Lantana/Budget/HeapLang/ProofMode.lean`.

`Exp.size e` counts the nodes of `e` that are not values or variables. A closure that is applied
where it is written counts with its body, because the thread runs that body itself. The two
branches of an `if` or a `case` count as the larger one. A value or an expression that is a Lean
variable counts nothing: a function that the thread is given is called by its specification.

The tactics keep one invariant: the size of the thread's code is below the size `μ` of its gas.
They compute the size when they run and record it as a numeral. The only fact they prove is a
comparison of two measures, so no rule depends on `Exp.size`. If the size cannot be computed, the
tactic leaves a comparison for `size_lt_open` to prove.

Each tactic finds three hypotheses for the thread `i` of the goal `lWP e @ i {{ Φ }}`: the token
`threadExpr i C e`, the bill `thCarriers i G` and the gas `Budget.gas G w d μ` of the same `G`.

| Tactic | Effect |
| --- | --- |
| `gas_step` | One pure step of the redex of the goal. `gas_step with Hc : o` also gives `Hc : £ₒ o`. |
| `gas_pures` | All the pure steps whose conditions `trivial` or `decide` proves. |
| `gas_fuel HF` | `HF : Obl.fuels G 1`, for a step rule applied by hand (`lwp_alloc`, `lwp_load`, `lwp_store`, …). |
| `gas_unit HB : d'` | `HB : Budget.unit G w d'`, for a call of a function of the depth `d'`; `depth_le` proves `d' ≤ d`. |
| `gas_unit HB` | `HB : Budget.unit G w d`, of the gas's own depth, for a fork or for `Budget.pay`. |

A pure step records the size of the code after the step, plus one. The first step after a fresh
gas of size `ℵ` is therefore free, which is where a recursive function is unfolded. `gas_fuel`
and `gas_unit` record the size of the code as it stands.

A step that would make the code larger than the recorded size is refused with the message "the
code that is left has the size n, which is not below m: a spec has to pay for it". The remedy is
a fresh gas: the pass of a wait or of a clock, or a specification of its own for the code that
grew.

## 8. How to port an example

The three reference ports are `Flag`, `FlagClient` and `FlagFork` under
`Lantana/Budget/HeapLang/Examples/`. Read them next to the originals before porting a file.

### Where the port goes and what it reuses

The port of `Lantana/HeapLang/Examples/Foo.lean` is `Lantana/Budget/HeapLang/Examples/Foo.lean`,
in the namespace `Lantana.HeapLang.Examples.Foo.Budgeted`. It imports the original module and the
ports of the modules that the original imports. It reuses every declaration that has no fuel:
programs, invariants, ghost state, trace properties, guarantees, the initial pool and state. It
restates and proves again each declaration that names a measure, under the same name.

A resource definition that holds fuel, such as `clientRes`, is defined again in the port with a
seed or a unit in place of the fuel.

### The statement

Each function gets a depth constant, an `abbrev` next to the specifications.

```lean
abbrev writerDepth : Depth := Depth.above [Flag.Budgeted.setDepth]
```

The specification takes `(w : WaitLevel)` as its first argument and asks `Budget.unit G w fooDepth`
in place of the fuel. It drops every `∃ μ` and every measure parameter. A function that waits for
a layer `ℓ` takes `(h : ℓ < w.fundLayer)`. A specification that creates an obligation and returns
its fuel returns `Obl.fuel k ℓ 1` for a layer `ℓ` that the caller chooses.

### The proof, step by step

The proof keeps its structure: the same invariants are opened and the same step rules are
applied. Only the fuel bookkeeping changes.

| Original | Port |
| --- | --- |
| `refine ⟨10, fun … => ?_⟩` and `ihave HF := Obl.fuels_init G 10 0 $$ HF` | `imod Budget.enter $$ HB with HGas` |
| `lwp_step HT HG HF` | `gas_step` |
| `lwp_step HT HG HF with Hlc : o` | `gas_step with Hlc : o` |
| `icases Obl.fuels_add 1 8 G $$ HF with ⟨HF1, HF⟩` before a step rule | `gas_fuel HF1` |
| `obtain ⟨μ, h⟩ := callee_spec`, a split of the fuel and `iapply h …` | `gas_unit HB : calleeDepth` and `iapply Callee.Budgeted.callee_spec w … $$ [… HB …]` |
| `Wit.layer_ind k ℓ G ℓ.succ n` with `n * ▽ + n` | `Budget.enter_wait` and `Budget.gas_wait_ind k h Q` |
| a measure for a created obligation, `untilI_alloc p K B ℓ μ` | `untilI_alloc p K B (WaitLevel.oblLayer v) 1` |
| `∃ μ₁ μ₂` in a client's resources | `Budget.seed {k₁, k₂} v`, turned into a unit with `Budget.seed_unit` |

The step rules themselves do not change: `iapply lwp_load … $$ [HT HG HF1 Hl]` with
`stepPre_nil $$ HG HF1` or `stepPre_wit $$ HG HF1 Wk` stays as it is.

### When the bill changes

The gas has to name the same bill as `thCarriers`. After `Th.carriers_congr` changes the bill,
apply the matching gas rule: `Budget.gas_subset` (or `gas_erase`, `gas_diff`) when an obligation
leaves, `Budget.gas_insert` when one joins. `FlagClient.writer_spec` shows the first and
`FlagFork.main_spec` shows both.

### A wait

`Flag.Budgeted.wait_spec` is the model. `Budget.enter_wait` replaces `Budget.enter`, and
`Budget.gas_wait_ind` takes the statement `Q` of the loop as a wand from the token, the bill and
the continuation. Its step receives a fresh gas and the hypothesis `IH`, which a credit of the
awaited obligation turns into `Q` again.

A wait for a fair event is the same with `Budget.gas_fair_ind`, which takes the fairness
witness's `Fair.fuels kw α ∅` in place of the layer of an obligation. `Coin.Budgeted.waitZero_spec`
is the model.

### A fork

`gas_unit HU` takes a unit of the gas's depth for the fork. The child's resource `P` holds
`Budget.unit K w childDepth`, and after the fork `Budget.gas_subset` drops the obligations that
moved. There are two models, which differ in who pays the child.

In `FlagFork.Budgeted.main_spec` the parent pays: `Budget.unit_fork hsub (d' := childDepth)
(by depth_lt)` splits the unit into the fuel of the step, the fuel of the move and the unit of
the child. The depth of the parent lists the depth of the child.

In `Nondet.Budgeted.nest_spec` the obligation that moves pays. It is new, and
`Budget.gas_insert_unit` turns its seed into its place on the bill and a unit of any depth for
the child; `Budget.unit_fork_step hsub _` pays the step and the move. This is the form for a
function that forks itself, since the child's depth is not below the parent's. The recursion is
an induction on the wait level, which drops in the child.

### An obligation that the thread hands over and then waits for

A thread that creates an obligation, forks its owner and waits for it needs two wait levels. It
carries the obligation at a level `v` below the obligation, and it waits at a level `w` above it.
`FlagFork.Budgeted.main_spec` takes `(v w : WaitLevel) (h : v < w)`. It keeps the unit of the
wait at `w` with `Budget.enter_keep`, moves its gas to `v` with `Budget.gas_waitLevel_mono`, and
lets the new obligation join with `Budget.gas_insert`.

### A loop that is paid by a new obligation on each pass

A pass that receives a new obligation `k` with `Obl.fuel k ℓ 1` at a layer above the funds has
all the fuel it needs: `Budget.gas_adopt` gives the gas of `{k}` of size `ℵ`, and
`Budget.seed_unit` or `Budget.fund_adopt` gives a unit. The loop is then a Löb induction, as in
the original.

### Fuel that is stored for later

A resource or an invariant that stores fuel for another thread, or for a later pass, stores one
unit of fuel at an obligation layer, `Obl.fuel k v.oblLayer 1`, or a unit `Budget.unit G w d` of
the depth of the code that will run. It stores no measure parameter. Where a ghost-state type has
a measure component that cannot be removed without changing the original file, the port stores
the measure `1` there.

### What is not ported

`Lib` and `World` have no fuel. `NonstrictMove` and `Paradox` are negative results about raw
fuel; they stay as they are. The numbers in `refine ⟨2, ?_⟩` of the adequacy theorems are
credits, not measures, and stay.

### When the framework lacks a rule

A port that needs a rule which the framework lacks states the rule in general form at the top of
its file, in the namespace `Lantana.Budget` when it is generic in the language and in
`Lantana.HeapLang` otherwise. The integrator moves it into `Core/` or `HeapLang/`. A port never
falls back to a measure in a specification.

## 9. Where things live and what is ported

`Lantana/Budget/Core/` is generic in the language. It imports the layers up to `Trace` and no
language; `scripts/check-imports.sh` checks this as the layer `Budget.Core`.
`Lantana/Budget/HeapLang/` belongs to HeapLang: the size, the tactics and the examples.

| Module | Content |
| --- | --- |
| `Core/Measure.lean` | the order on measures |
| `Core/WaitLevel.lean` | wait levels and their two layers |
| `Core/Depth.lean` | depths, their units, `depth_lt`, `depth_le` |
| `Core/Cost.lean` | costs and `Cost.measure_le_unit` |
| `Core/Fund.lean` | `fund`, `unit`, `paid`, `seed` and their rules |
| `Core/Gas.lean` | `gas`, `clock`, the entry rules, the wait |
| `HeapLang/Size.lean` | `Exp.size` |
| `HeapLang/ProofMode.lean` | `tac_gas_step`, `gas_step`, `gas_pures`, `gas_fuel`, `gas_unit` |
| `HeapLang/Examples/` | the ported examples |

Ported so far: `Flag`, `FlagClient`, `FlagFork`, `Nondet`, `Coin`, `CertDischarge`.

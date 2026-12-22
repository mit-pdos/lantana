# Budgets: specifications that name no measure

A specification written with the budget framework asks one assertion, `Budget.unit D L d`, where
the original asks fuel of a measure that the prover chose. The caller never learns a measure, and
the proof never adds measures up. The framework is `Lantana/Budget/`, behind the entry
`Lantana/Budget.lean`. Its core is generic in the language. The HeapLang part adds the size of
code, the gas tactics and claims paid by units; the ToyMach part adds the cost of an instruction
and the rank of a label.

Each library of HeapLang, each example of HeapLang but one, and ToyMach's system have a budgeted
twin. Sections 1 to 7 are the reference of the framework. Section 8 says how to write a twin,
section 9 where the parts live and which twins there are, and section 10 is ToyMach.

## 1. What changes in a specification

The original specification of `wait` of the flag quantifies a measure in front and asks fuel of
that measure at the layer above the flag's (`Flag.wait_spec`, `Lantana/HeapLang/Lib/Flag.lean`).

```lean
theorem wait_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId)
    (ℓ : Layer),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓ.succ μ) ∗ isFlag l k ℓ }}
      hl(v(&wait) #l) @ i
    l{{ RET hl_val(#1); thCarriers i D ∗ Obl.discharged k }}
```

The twin has no measure. It takes the layer `L` of the caller's funds and asks one unit of the
depth of `wait` (`Flag.Budgeted.wait_spec`, `Lantana/Budget/HeapLang/Lib/Flag.lean`).

```lean
theorem wait_spec (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (h : ℓ < L) :
    l{{ thCarriers i D ∗ Budget.unit D L waitDepth ∗ isFlag l k ℓ }}
      hl(v(&wait) #l) @ i
    l{{ RET hl_val(#1); thCarriers i D ∗ Obl.discharged k }}
```

Three terms appear. The bill `D` is the set of obligations that the thread carries
(`thCarriers i D`); each of them pays for every step. The layer `L` is the fuel layer of the
funds; it says which obligations the code may wait for (§2). The depth `waitDepth` is a constant
of the function (§3). The triples are HeapLang's at a signature (`docs/interface.md`, §5).

A caller takes the unit from its own gas with one tactic, `gas_unit HB : Flag.Budgeted.waitDepth`
(§7). A client that makes obligations gives each one unit of fuel, a seed (§5), so its resources
name no measure either.

## 2. Funds sit at a layer, above what the code waits for

Funds are fuel at one layer `L`. Two laws relate `L` to the layer `ℓ` of an obligation.

Code with funds at `L` waits for an obligation at `ℓ` when `ℓ < L` (`Budget.fund_wait_ind`).

One unit of fuel at `ℓ` becomes any measure at `L` when `L < ℓ` (`Budget.fund_adopt`,
`Budget.seed_fund`, `Budget.seed_unit`). An obligation made with one unit of fuel at `ℓ`
therefore pays any unit, for funds at any layer below `ℓ`.

Together these are the layer discipline of the logic: a thread funds an obligation that it
carries below that obligation, so it waits only for obligations below the ones it carries.

A specification takes `L` as a parameter, as the originals take the layers of obligations. A
client picks numerals. In `FlagClient` the writer's funds are at `0`, the flag's obligation and
the writer's at `1` (`flagLayer`), the reader's funds at `2` and the reader's obligation at `3`
(`readerLayer`). `HandoffClient` puts the handoff and the flag at `1`, the main thread's funds at
`2` and its obligations at `3` (`mainLayer`).

The tactics `layer_lt` and `layer_le` (`Lantana/Budget/Core/Layer.lean`) prove the comparisons of
layers that the rules ask. Two layers written with numerals, `succ` and abbreviations are compared
as numbers, and a numeral is below `ω`. Under a successor the tactics go down, as in
`ℓ < ℓ.succ.succ`, and they go through hypotheses, as in `ℓ₁ < L` from `h₁ : ℓ₁ < ℓ₂` and
`h₂ : ℓ₂ ≤ L`. A comparison of two numbers that does not hold is refused with the numbers:
"layer_lt: the layer 6 is not below the layer 2". A layer that is not known yet is refused too,
so a rule applied before its layer is fixed takes the layer as an argument, as in
`spin_wait_flagStored (L := 1) (by layer_lt)`.

The parts of one bill may have funds at different layers (§7).

## 3. A depth is a measure above the depths of the callees

A depth is a measure: `abbrev Depth := Measure` (`Lantana/Budget/Core/Depth.lean`). Each function
names its depth with the list of the depths it calls. In the namespace `Lantana.Depth`:

```lean
def sum (ds : List Depth) : Depth := ds.foldr (· + ·) 0
def inner (ds : List Depth) : Depth := sum ds + 1
def above (ds : List Depth) : Depth := inner ds + 1
def unitBase : Measure := (▽ + ℵ) ^ ℵ
def unit (d : Depth) : Measure := unitBase ^ (d + 1)
```

`Depth.above ds` is the depth of a function that calls functions of the depths `ds`, and
`Depth.inner ds` the depth of the gas of its body (§6). A function that calls nothing has the
depth `Depth.above []`; `FlagFork`'s `main` has `Depth.above [initDepth, setDepth, waitDepth]`.
The tactics `depth_lt` and `depth_le` prove the comparisons that the rules ask, such as
`setDepth < Depth.inner [initDepth, setDepth, waitDepth]`.

The order on measures is pointwise on the layers (`Lantana/Budget/Core/Measure.lean`:
`Measure.lt`, `Measure.le` and their lemmas). A depth may be infinite; nothing uses that it is a
number.

## 4. A cost describes what a piece of code needs

`Budget.Cost` is a small syntax of costs (`Lantana/Budget/Core/Cost.lean`).

```lean
inductive Cost where
  | steps (n : Nat)
  | large
  | call (d : Depth)
  | loop (pass : Cost)
  | wait (pass : Cost)
  | seq (a b : Cost)

def gas (d : Depth) : Cost := .loop (.call d)
```

A cost is `n` steps, the measure `ℵ` for a step rule that asks it, a call of a function of the
depth `d`, a loop on a variant or a loop that waits with the cost of one pass, or two costs.
`Cost.measure` is the measure that pays a cost, and `Cost.Below d κ` says that every call in `κ`
is of a depth below `d`. One theorem carries the ordinal arithmetic of the framework.

```lean
theorem measure_le_unit {d : Depth} (κ : Cost) (h : κ.Below d) : κ.measure ≤ d.unit
```

The unit of a depth pays every cost whose calls are of lower depths.

## 5. Funds, units, paid costs and seeds

Four assertions are defined in `Lantana/Budget/Core/Fund.lean`, at the propositions `iProp B GF`
of any base `B` that holds the model's cells (`[Model.ModelIn Idx B]`). Each is fuel for every
obligation of a bill `D`.

```lean
def fund (D : OblIds) (L : Layer) (μ : Measure) : iProp B GF :=
  iprop([∗set] k ∈ D, Obl.fuel k L μ)
def unit (D : OblIds) (L : Layer) (d : Depth) : iProp B GF := fund D L d.unit
def paid (D : OblIds) (L : Layer) (κ : Cost) : iProp B GF := fund D L κ.measure
def seed (D : OblIds) (ℓ : Layer) : iProp B GF := fund D ℓ 1
```

`unit` is what a specification asks. `paid` is what a proof holds after it has declared a cost.
`seed` is what new obligations carry. `fund` is the common form.

The four are fuel of obligations and have the rank zero (`fund_hasRank`, `unit_hasRank`,
`paid_hasRank`, `seed_hasRank`), so an invariant holds them
(`LantanaTest/Budget/Core/Fund.lean`).

The proof mode takes one form of a fund for another form of the same fund (`Budget.IsFund`): a
fund, the fuel `[∗set] k ∈ D, Obl.fuel k L μ`, the fuel `Obl.fuel k L μ` of one obligation as the
fund of `{k}`, a unit, a paid cost, a seed, a gas and a clock (§6), when their measures agree up
to instances. So a hypothesis `Obl.fuel k ℓ d.unit` closes the goal `Budget.unit {k} ℓ d`, and
`Budget.pay` applies to it. A conversion that splits a fund or changes its measure is a law, such
as `paid_seq` or `seed_pair`; a proof term outside the proof mode uses the laws `unit_singleton`,
`paid_singleton` and `seed_singleton`.

A new obligation is made with `Obl.new … ℓ 1` or `Level.finallyI_alloc … ℓ 1` when a seed is all
it carries, and with `Budget.new_paid` or `Budget.new_gas` when the code that makes it also pays a
cost at its layer (§8).

The rules that a proof uses most are these. The files write each entailment `⊢@{iProp B GF}`.

| Rule | Statement |
| --- | --- |
| `pay κ (h : κ.Below d)` | `unit D L d ⊢ \|==> paid D L κ` |
| `unit_mono (hL : L' ≤ L) (hd : d' ≤ d)` | `unit D L d ⊢ \|==> unit D L' d'` |
| `unit_subset d (h : K' ⊆ K)` | `unit K L d ⊢ unit K' L d` |
| `unit_fuels d` | `unit D L d ⊢ \|==> Obl.fuels D 1` |
| `unit_seed d` | `unit D L d ⊢ \|==> seed D L` |
| `unit_fork_step (h : K ⊆ D) d` | `unit D L d ⊢ \|==> (Obl.fuels D 1 ∗ Obl.fuels K 1)` |
| `unit_fork (h : K ⊆ D) (hd : d' < d)` | `unit D L d ⊢ \|==> (Obl.fuels D 1 ∗ Obl.fuels K 1 ∗ unit K L d')` |
| `seed_fund (h : L < ℓ) μ` | `seed D ℓ ⊢ \|==> fund D L μ` |
| `seed_unit (h : L < ℓ) d` | `seed D ℓ ⊢ \|==> unit D L d` |
| `seed_paid (h : L < ℓ) κ` | `seed D ℓ ⊢ \|==> paid D L κ` |
| `paid_seq a b` | `paid D L (.seq a b) ⊣⊢ paid D L a ∗ paid D L b` |
| `paid_steps_add m n` | `paid D L (.steps (m + n)) ⊣⊢ paid D L (.steps m) ∗ paid D L (.steps n)` |
| `paid_steps_one` | `paid D L (.steps 1) ⊣⊢ seed D L` |
| `paid_large` | `paid D L .large ⊢ Obl.fuels D ℵ` |
| `paid_layer_mono (h : L' ≤ L) κ` | `paid D L κ ⊢ \|==> paid D L' κ` |
| `paid_insert k S κ` | `paid {k} L κ ⊢ paid S L κ -∗ paid (S.insert k) L κ` |
| `unit_empty L d` | `⊢ unit ∅ L d` |
| `paid_empty L κ` | `⊢ paid ∅ L κ` |
| `fund_adopt (h : L < ℓ) k μ` | `Obl.fuel k ℓ 1 ⊢ \|==> fund {k} L μ` |
| `paid_wait_ind k (h : ℓ < L) Q` | `paid D L (.wait κ) ⊢ Wit.layer k ℓ -∗ □ ((Wit.cred k 1 ==∗ Q) ==∗ paid D L κ -∗ Q) -∗ \|==> Q` |
| `paid_fair_ind kw α Q` | `paid D L (.wait κ) ⊢ Fair.fuels kw α ∅ -∗ □ ((Fair.cred kw 1 ==∗ Q) ==∗ paid D L κ -∗ Q) -∗ \|==> Q` |

`seed_unit` is why a client names no measure: an obligation made with `Obl.fuel k ℓ 1` pays a
unit of any depth at any layer below `ℓ`.

The fork rules pay the step of the parent and the first step of the child. `unit_fork_step` pays
no more: the child is paid by what it carries. `unit_fork` also pays the child's unit of a lower
depth.

## 6. Gas pays the steps and calls of a body, and a clock pays a loop

The gas and the clock are defined in `Lantana/Budget/Core/Gas.lean`.

```lean
def gas (D : OblIds) (L : Layer) (d : Depth) (μ : Measure) : iProp B GF :=
  fund D L (d.unit * μ)
def clock (D : OblIds) (L : Layer) (κ : Cost) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) : iProp B GF :=
  fund D L (κ.measure * ⟪hwf, a⟫)
```

Both have the rank zero, as the funds do (`gas_hasRank`, `clock_hasRank`).

`gas D L d μ` holds one unit of the depth `d` for each step of code of a size below `μ`. A proof
holds one gas hypothesis in place of a fuel hypothesis that it splits by hand. A function enters
its body with one of the entry rules.

| Entry | Statement |
| --- | --- |
| `enter` | `unit D L (Depth.above ds) ⊢ \|==> gas D L (Depth.inner ds) ℵ` |
| `enter_wait` | `unit D L (Depth.above ds) ⊢ \|==> paid D L (.wait (.gas (Depth.inner ds)))` |
| `enter_wait_gas` | `unit D L (Depth.above ds) ⊢ \|==> (gas D L (Depth.inner ds) ℵ ∗ paid D L (.wait (.gas (Depth.inner ds))))` |
| `enter_loop hwf a` | `unit D L (Depth.above ds) ⊢ \|==> (clock D L (.gas (Depth.inner ds)) hwf a ∗ gas D L (Depth.inner ds) ℵ)` |
| `enter_keep (h : d < Depth.above ds)` | `unit D L (Depth.above ds) ⊢ \|==> (unit D L d ∗ gas D L (Depth.inner ds) ℵ)` |

`enter_wait_gas` is the entry of a function that runs code and then waits: the gas pays the code
in front of the wait, and each pass of the wait has a gas of its own. `enter_keep` keeps a unit
of a lower depth apart, for a call whose depth the gas does not give (§8).

The gas gives a unit and stays the gas of a smaller size: `gas_take (h : μ' < μ)`, with the forms
`gas_step` (one step, as `Obl.fuels D 1`), `gas_call` (a unit at a lower depth or layer) and
`gas_pay h κ (hκ : κ.Below d)` (any cost whose calls are of depths below the gas, as
`paid D L κ`). The tactics of §7 apply these and choose `μ'`.

A wait gives a fresh gas on each pass: `gas_wait_ind k (h : ℓ < L) Q` turns
`paid D L (.wait (.gas d))` into an induction whose step receives `gas D L d ℵ`. A wait for a
grant of a fairness witness has the same form, `gas_fair_ind kw α Q`, at every layer. A loop on a
well-founded variant gives a fresh pass on each step down: `paid_loop κ hwf a` turns
`paid D L (.loop κ)` into a clock and a pass, and `clock_tick κ hwf (h : r a' a)` turns
`clock D L κ hwf a` into `clock D L κ hwf a' ∗ paid D L κ`. `paid_gas` reads `paid D L (.gas d)`
as `gas D L d ℵ`.

An obligation that joins the bill with a seed brings its own gas. `gas_part (h : L' < ℓ) k` turns
the seed into the gas of `{k}` at any layer `L'` below `ℓ`, with the depth and the size of the gas
of the bill, which it leaves as it is.

```lean
theorem gas_part {ℓ L' : Layer} (h : L' < ℓ) (k : OblId) {d : Depth} {μ : Measure} :
    Obl.fuel k ℓ 1 ⊢@{iProp B GF} gas D L d μ ==∗ (gas D L d μ ∗ gas {k} L' d μ)
```

`gas_part_unit h k d'` also gives `unit {k} L' d'` of any depth `d'`, for the thread that `k`
moves to, and `gas_adopt h k d μ` makes the gas of one such obligation with no other gas at hand.
The twins use none of the three: they give a new obligation a unit or a gas of its own (§8).

The other rules change one gas: `gas_subset`, `gas_erase` and `gas_diff` drop obligations,
`gas_union` joins two gases of one layer, and `gas_layer_mono (h : L' ≤ L)` moves a gas to a
lower layer.

## 7. HeapLang: the size of code, the gas tactics and claims paid by units

The HeapLang part is `Lantana/Budget/HeapLang/Size.lean`, `Lantana/Budget/HeapLang/Tactics.lean`
and `Lantana/Budget/HeapLang/Claims.lean`.

`Exp.size e` counts the nodes of `e` that are not values or variables. A closure that is applied
where it is written counts with its body, because the thread runs that body itself. The two
branches of an `if` or a `case` count as the larger one; a `case` counts two, as its step makes
the application of a branch, and `fork e` counts one, as `e` runs in the forked thread. A value or
a variable counts nothing: a function that the thread is given is called by its specification.

The tactics keep one invariant: the size of the thread's code is below the size `μ` of its gas.
They compute the size when they run and record it as a numeral. The only fact they prove is a
comparison of two measures, so no rule depends on `Exp.size`. If the size cannot be computed, the
tactic leaves a comparison for `size_lt_open` to prove.

Each tactic works at a goal of the proof mode whose conclusion is a `glwp` of HeapLang, or a word
of a signature that unfolds to one (`S.lwpAt G i E e Φ`). It finds the token `threadExpr i C e`,
the bill `thCarriers i D` and the gases that pay the bill. One gas `Budget.gas D L d μ` of the
same `D` pays it. So does one gas for each part of a bill that is written as an insertion or a
union: `S.insert k` is paid by the gases of `S` and a gas of `{k}`, and `S ∪ T` by the gases of
`S` and of `T`. A bill `S.erase k` or `S \ K` is paid by the gases of `S`. The gases of the parts
may differ in layer, depth and size.

The goal may be at coinduction hypotheses `r g` (`docs/program-logic.md`, §2). A step of
`gas_step` or `gas_pures` leaves the goal at `g g`, as HeapLang's step laws do (`tac_gas_step`).
So in a loop proved by `lwp_cofix as IH`, the hypothesis `IH` closes the goal after a step, and
`gas_pures` stops where it applies (`LantanaTest/Budget/HeapLang/Tactics.lean`).

| Tactic | Effect |
| --- | --- |
| `size_lt_open` | A comparison of two sizes with a part that is not known, by `omega`. |
| `gas_step` | One pure step of the redex of the goal. |
| `gas_pures` | All the pure steps whose conditions `trivial` or `decide` proves. |
| `gas_pures [h₁, …]` | The same, deciding the conditions with the facts `h₁, …`. |
| `gas_fuel HF` | `HF : Obl.fuels D 1`, for a step rule applied by hand (`lwp_alloc`, `lwp_load`, `lwp_store`, …). |
| `gas_unit HB : d'` | `HB : Budget.unit D L d'`, for a call of a function of the depth `d'`; `depth_le` proves `d' ≤ d`. |
| `gas_unit HB` | `HB : Budget.unit D L d`, of the gas's own depth, for a fork or for `Budget.pay`. |
| `gas_unit HB : d' at L'` | `HB : Budget.unit D L' d'`, in fuel of the layer `L'`; `layer_le` proves `L' ≤ L`. `gas_unit HB at L'` keeps the depth. |
| `gas_choose law $$ spats with %n pat` | The step of `chooseNat()` by one of its laws, as `lwp_choose`, with the fuel of the step from the gases. |

With several gases, `gas_unit` takes a unit from each, and the unit of the bill is in fuel of
one layer, at or below the layer of each gas. The layer has to be given when the gases are at
different layers, and the depth when they are of different depths: "gas_unit: the gases of the
bill are at different layers: give the layer of the unit (gas_unit HB : d' at L')".

A pure step records the size of the code after the step, plus one. The first step after a fresh
gas of size `ℵ` is therefore free, which is where a recursive function is unfolded. `gas_fuel`
and `gas_unit` record the size of the code as it stands.

A step that would make the code larger than the recorded size is refused with a message that
names the gas and the thread's code and ends "the code that is left has the size n, which is not
below m: a spec has to pay for it". The remedy is a fresh gas: the pass of a wait or of a clock,
or a specification of its own for the code that grew.

A claim paid by a unit is a triple claim whose precondition holds `thCarriers i D ∗ unit D L d`
in place of fuel of a measure. `Budget.known_intro_pure_step_triple κ hκ` makes it known, as
`Sig.known_intro_pure_step_triple` makes a claim known (`docs/interface.md`, §6), from the proof of
its pure first step and of the reduct with the paid cost `κ`, below `d`, in place of the unit:
the introduction pays the first step with no update before it, and a unit gives fuel only through
one. `Flag.Budgeted.set_known` is the model.

```lean
refine Budget.known_intro_pure_step_triple (.seq (.steps 1) (.call setBodyDepth))
  ⟨trivial, by depth_lt⟩ fun G _ C i {r g} => ?_
```

A family of claims paid by units is known together by coinduction
(`Task.Budgeted.knownRuns_cofix`, §8).

## 8. How to write a budgeted twin

The reference twins are `Flag` under `Lantana/Budget/HeapLang/Lib/` and `FlagClient` and
`FlagFork` under `Lantana/Budget/HeapLang/Examples/`. Read them next to the originals before
writing one.

### Where the twin goes and what it reuses

The twin of a library `Foo` of `Lantana/HeapLang/Lib/` is the module of the same name under
`Lantana/Budget/HeapLang/Lib/`, and that of an example under `Lantana/HeapLang/Examples/` the
module of the same name under `Lantana/Budget/HeapLang/Examples/`. It is in the namespace
`Budgeted` of the original's namespace: `Lantana.HeapLang.Flag.Budgeted`,
`Lantana.HeapLang.Examples.FlagClient.Budgeted`. It imports the original and the twins of the
modules that the original imports.

A twin restates specifications only. It reuses every declaration of the original that has no
fuel: the programs, the codes, the handles, the invariants, the ghost state, the guarantees, the
allocation laws, the properties of the runs, the initial pool and state, and the closed signature.
A twin has no invariant, handle or guarantee of its own. It restates each declaration that names a
measure, under the same name, and proves it again with the original's invariants and laws.

A resource of an example that holds fuel, such as `clientRes` or `mainRes`, is restated with seeds
in place of the measures, and the guarantee of the restated resource is checked again at the
original's level (`FlagClient.Budgeted.guar_clientRes`), since a seed has the rank zero (§5).

The closed theorems are restated with the original's statements. For each main theorem that has a
twin, `scripts/Axioms.lean` checks that the twin's statement is the original's.

### The statement

Each function gets a depth constant, an `abbrev` beside the specifications.

```lean
abbrev writerDepth : Depth := Depth.above [setDepth]
```

Two specifications of one program share its depth constants. A client of the flag is stated for
any flag `F : FlagSpec S flagTr tokenTr` that meets `FlagSpec.Budgeted F`, the specifications of
`Flag.Budgeted` for `F.isFlag` and `F.flagTk` with the depths of `Flag.Budgeted`. The flag and the
stable flag meet them (`Flag.Budgeted.spec`, `FlagStable.Budgeted.spec`), so each client is proved
once for both. Likewise the specifications of `TicketLock.Budgeted` are stated for any cell that
keeps the counter `next` (`TicketLock.NextCell`; `init_spec_with`, `acquire_spec_with`,
`release_spec_with`, `delete_spec_with`): the lock's own specifications are their instance at
`NextCell.pointsTo`, and those of `TicketLockMono.Budgeted` their instance at
`TicketLockMono.monoCell`, which keeps `next` monotone.

The specification takes the layer of the funds, `(L : Layer)`, as its first argument and asks
`Budget.unit D L fooDepth` in place of the fuel. It drops every `∃ μ`, and keeps the layer
parameters of the original with their roles. A function that waits for a layer `ℓ` takes
`(h : ℓ < L)`. A measure that the caller of the original chooses becomes a depth that the caller
chooses: the original `Flag.init_spec` takes `(m : Measure)` and returns `Obl.fuel k ℓ m`, and
`Flag.Budgeted.init_spec` takes `(d : Depth)` and returns `Budget.unit {k} ℓ d`. So do
`TicketLock.Budgeted.acquire_spec` for the unlock obligation it returns and
`Queue.Budgeted.dequeue_spec` for the fresh containers it gives.

### The proof, step by step

The proof keeps its structure: the same invariants are opened and the same step rules are
applied. Only the fuel bookkeeping changes.

| Original | Twin |
| --- | --- |
| `refine ⟨2, fun … => ?_⟩` and `ihave HF := Obl.fuels_init D 2 0 $$ HF` | `imod Budget.enter $$ HB with HGas` |
| `lwp_pures` on the fuel of `Obl.fuels_init` | `gas_pures` |
| a step rule (`lwp_alloc`, `lwp_load`, `lwp_store`, …) on that fuel | `gas_fuel HF` in front of it |
| `obtain ⟨μ, h⟩ := callee_spec` and a split of the fuel for `lwp_apply h …` | `gas_unit HB : calleeDepth` and `lwp_apply Callee.Budgeted.callee_spec L … $$ [… HB …]` |
| `Wit.layer_ind k ℓ D ℓ.succ 5` on the fuel `5 * ▽ + 5` | `Budget.enter_wait` and `Budget.gas_wait_ind k h Q` |
| a measure for a commitment, `Level.finallyI_alloc … 1 μ` | `Level.finallyI_alloc … mainLayer 1`, a seed, turned into a unit by `Budget.seed_unit` |

The step rules themselves do not change.

### When the bill changes

The gases have to pay the bill that `thCarriers` names.

An obligation `k` that joins the bill comes with a unit of its own, which the caller of the
function that makes it chooses. `FlagFork.Budgeted.main_spec` makes a flag with
`Flag.Budgeted.init_thread_spec L i {kr, kc} 0 mainDepth {kr, kc}`, so that the obligation `k` of
the flag carries `Budget.unit {k} 0 mainDepth`, and enters it as a gas.

```lean
imod Budget.enter $$ HBk with HGk
```

The gas of `k` has the depth of the gas of the bill, so the tactics pay the bill
`({kr, kc} : OblIds).insert k` with the two gases, and a unit of the whole bill has one depth. The gas of
`{kr, kc}` does not change, so the thread waits as before once `k` has left.

An obligation that leaves needs no rule while the bill reads `S.erase k` or `S \ K`. Once
`Th.carriers_congr` has rewritten the bill to the set `S'` that is left, the gas of `S'` pays
it; when one gas covered a larger set, `Budget.gas_subset` (or `gas_erase`, `gas_diff`) drops
the rest. `FlagFork.Budgeted.main_spec` shows all three.

### An obligation that is funded at its own layer

Where no layer lies below a new obligation for its funds, the code that makes it pays for it at
the obligation's own layer. `Budget.new_paid` stands for `Obl.new` and names a cost in place of a
measure.

```lean
theorem new_paid (E : NSet Name) (p : Parent) (K D : OblIds) (ℓ : Layer) (κ : Cost) :
    Par.le p ℓ ⊢@{iProp B GF} Par.kids p K -∗ Par.bill p D -∗
      mupd β d E E iprop(∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗
        Par.bill p (D.insert k) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ∗ Obl.fuel k ℓ 1 ∗
        paid {k} ℓ κ ∗ Wit.layer k ℓ)
```

The new obligation carries the cost `κ`, paid at `ℓ`, for the code that makes it, and a seed for
the one who gets it. `Budget.new_gas` is the form for the cost `.gas δ`: it gives `gas {k} ℓ δ ℵ`,
the gas of the new obligation for the rest of the body.

`TicketLock.Budgeted.acquire_spec_with` is the model: the container of the waiting thread is made
at the lock's level with `Budget.new_paid (⊤ \ ↑invN) (.thread i) D D ℓ containerCost`, the cost
of two passes, `.seq passCost passCost`: one for the pass at hand and one for the next.

### A wait

`Flag.Budgeted.wait_spec` is the model. `Budget.enter_wait` replaces `Budget.enter`, and
`Budget.gas_wait_ind` takes the statement `Q` of the loop as a wand from the token, the bill and
the continuation. Its step receives a fresh gas and the hypothesis `IH`, which a credit of the
awaited obligation turns into `Q` again.

A wait for a fair event is the same with `Budget.gas_fair_ind`, which takes the fairness
witness's `Fair.fuels kw α ∅` in place of the layer of an obligation.
`Coin.Budgeted.waitZero_spec` is the model.

A loop whose passes are waits pays each pass from a clock. `TicketLock.Budgeted.acquire_spec_with`
pays its loop on the tickets ahead with `Budget.paid_loop` and `Budget.clock_tick`, and each pass
waits for the holder of the lock with `Budget.paid_wait_ind`.

### A wait with a new obligation just above the awaited one

`Budget.paid_wait_ind` takes the funds of the whole bill at one layer above the awaited
obligation. A thread may wait while it carries a new obligation `κu` at a layer just above the
awaited one, so that no layer lies between the two for the funds of `κu`.
`TicketLock2.Budgeted.acquire_spec` is the model. It makes `κu` at the layer of its ticket with the
cost of `acquire` and one unit of fuel.

```lean
imod Level.finallyI_alloc (G := G) (E := ⊤ \ ↑invN) (.thread i) D D (tkLayer ℓ (n + 1))
  (acquireCost.measure + 1) $$ [] HK HD with ⟨%κu, %hκu, HK, HD, Kku, Fku, #Wku, ALLOC⟩
```

The unit of fuel becomes the unit of the caller's depth `d` at the lock's level `ℓ`, which the
specification returns (`Obl.fuel_extend κu (lt_tkLayer …) d.unit`). The cost of `acquire` is a
gas for the code before the spin and the spin's wait; the thread moves the wait of its bill down
to the layer of the ticket (`Budget.paid_layer_mono`) and joins the two waits
(`Budget.paid_insert κu D`).

### A fork

The fork takes a unit of the whole bill and splits it. The child's resource holds
`Budget.unit K L' childDepth` for the bill `K` of the child. There are two models, which differ
in who pays the child.

In `FlagFork.Budgeted.main_spec` the parent pays. `gas_unit HU at 0` takes the unit at the layer
of the gas of the obligation that moves, and `Budget.unit_fork hsub (d' := setDepth)
(by depth_lt)` splits it into the fuel of the step, the fuel of the move and the unit of the
child. The depth of the parent lists the depth of the child. `HandoffClient.Budgeted.main_spec`
forks the receiver the same way (`Budget.unit_fork hsub (d' := receiveDepth)`).

In `Nondet.Budgeted.nest_spec` the obligation that moves pays. The flag it makes carries a unit
of `nestFlagDepth := Depth.above [nestDepth, nestForkDepth]`, which pays the gas of the obligation
until the fork and the unit of the forked thread (`Budget.pay (.seq (.call nestDepth)
(.call nestForkDepth))`), and `Budget.unit_fork_step hsub _` pays the step and the move. This is
the form for a function that forks itself, since the child's depth is not below the parent's. The
recursion is an induction on the number, and the layer drops in the child: `nest_spec` asks
`(n.toNat : Layer) ≤ L`, and the flag of each pass is at the layer below.

### An obligation that the thread hands over and then waits for

A thread that makes an obligation at `ℓ`, forks its owner and waits for it has its funds at a
layer `L` above `ℓ`. It funds the obligation at `ℓ` from the obligation's unit until the fork,
and its own funds stay at `L` for the wait. `FlagFork.Budgeted.main_spec` takes
`(L : Layer) (h : 0 < L)` and makes its flag at `0`.

The same holds for an obligation that a callee returns, such as the obligation to release a lock:
`TicketLock.Budgeted.acquire_spec` returns it with a unit of the depth the caller chooses at the
lock's level. `Queue.Budgeted.dequeue_spec` asks for a unit of its own depth, enters it as a gas,
and pays the lock's `release` from the two gases at the lock's level
(`gas_unit HB : TicketLock.Budgeted.releaseDepth at 0`).

### A loop that is paid by a new obligation on each pass

A thread whose only obligation is renewed on each pass has its funds at the layer of that
obligation, and the renewed obligation carries the unit of the next pass. The loop is a
coinduction (`lwp_cofix`), as in the original.

`TaskQueue.Budgeted.worker_spec` is the model: the worker holds `Budget.unit {g} ℓ workerDepth`
for its inbox `g`, at the inbox's layer `ℓ`. It keeps the unit of the call of `runTask` apart at
its entry (`Budget.enter_keep (d := runTaskDepth)`) and asks the callee that renews the inbox for a
unit of the next pass on the new one: `runTask_spec ℓ hℓ0 G i {g} ql γ ℓ (Depth.above
[workerDepth]) true g`. The depth `workerDepth` is not self-referential, since the depth of the
renewed inbox's unit is an argument of the callee's specification. `Handoff.Budgeted.receive_spec`
renews its inbox itself, a new obligation of the layer `0` with its own gas
(`Budget.new_gas (⊤ \ ↑alwaysN) (.thread i) ∅ ∅ 0 receiveDepth`).

### A callee whose depth is a parameter

A function that runs code it is given, such as a task, cannot take the unit of that call from
its gas: `gas_unit` gives the depths below the gas's own. A stored task paid by units is the
original's task: `Task.Budgeted.knownRuns G ℓt d f a K` is `Task.knownRuns G ℓt d.unit f a K`, and
`Task.isTask` hides the measure, so `isTask`, its code and its laws are the original's.
`Task.Budgeted.knownRuns_cofix` makes the runs of a family of tasks known together by
coinduction, and `Task.Budgeted.knownRuns_run` runs one from a unit.

`TaskQueue.Budgeted.runTask_spec` runs a task at the measure that its `isTask` hides, at the
task's layer below the queue's layer `ℓ`. It takes `Budget.seed D ℓ` for the bill of the thread,
and the seeds pay the task's fuel at the task's layer (`Budget.seed_fund`). The task's container
is fresh, and its unit, of a depth above `runTaskDepth` and the depth that the caller chooses,
pays its part of the rest of the body, its seed and the caller's unit (`container_unit`).

`TaskQueueClient.Budgeted.decrReentrant_spec` gives the runs of a task that puts itself back at
`n - 1`. Its resources hold `n` units of fuel of the flag's obligation, one seed for each
`putTask`. That fuel is a unit of the depth `0` before `n` is chosen, which pays `n` steps once
`n` is known (`Budget.pay (.steps (n : Int).toNat) trivial`).

### Fuel that is stored for later

A twin has no invariant of its own, so the fuel that is stored for another thread or for a later
pass is stored by the original's invariants, in the original's terms, and the twin's proof puts
there what the original's protocol asks.

Where the original keeps fuel at a measure that a caller chose, the twin's proof stores the unit
of the caller's depth. The ticket lock records with each ticket the fuel that its next owner gets
(`TicketLock.TicketInfo`); `TicketLock.Budgeted.acquire_spec_with` records
`(some (gu, ℓ, d.unit) : TicketInfo)`, and the lock's invariant gives the unlock obligation
`Obl.fuel κu ℓ d.unit`, which is `Budget.unit {κu} ℓ d` (§5). The queue's invariant gives each
fresh container, a dequeued element's and the worker's new inbox, the measure that the caller of
its laws chooses; `Queue.Budgeted.dequeue_spec` chooses `d.unit + dequeueDepth.unit`, the unit of
the caller's depth and a unit whose gas pays the container's part of the rest of the body.

Where the original's invariant holds a measure that a stored task hides, the twin's proof uses
that measure as it is: `Handoff.Budgeted.send_spec` makes the task's container with
`Obl.new (⊤ \ ↑alwaysN) (.obl g) ∅ ∅ ℓt (μ + 10)`, where `μ` comes from `isTask`. The fuel that
the queue's invariant holds for the moves of an element is a number of units, which no caller
chooses, and the twin keeps it.

### What has no twin

`Callback` (`Lantana/HeapLang/Examples/Callback.lean`) has no twin; its strongest theorem,
`Callback.liveness_safety`, is a main theorem without one. The limit `NonstrictMove`
(`LantanaTest/Limits/ProgramLogic/NonstrictMove.lean`) is a negative result about raw fuel and has
no twin.

### When the framework lacks a rule

A twin that needs a rule which the framework lacks states the rule in general form: in
`Lantana/Budget/Core/` when it is generic in the language, in `Lantana/Budget/HeapLang/`
otherwise. A twin never falls back to a measure in a specification.

## 9. Where the parts live, and the twins

The entry of the budget tree is `Lantana/Budget.lean`. The tree spans the two languages, so its
entry is a top of the layering: the entry imports only modules of the tree, and no module but the
root `Lantana.lean` imports it (`scripts/check-imports.sh`). `Lantana/Budget/Core/` is generic in
the language: `scripts/check-imports.sh` checks it as the layer `Budget.Core`, above the layers of
the logic, which no language may enter. Its definitions and rules are stated at the propositions
`iProp B GF` of any base that holds the model's cells. `Lantana/Budget/HeapLang/` belongs to
HeapLang: the size, the tactics, the claims, the library twins behind
`Lantana/Budget/HeapLang/Lib.lean` and the example twins behind
`Lantana/Budget/HeapLang/Examples.lean`. `Lantana/Budget/ToyMach/` belongs to ToyMach: the
machine's rules with paid costs (`Lantana/Budget/ToyMach.lean`) and the verified system with units
(`Lantana/Budget/ToyMach/System.lean`, §10).

The library twins are `ExtendedInt`, `Flag`, `FlagSpec`, `FlagStable`, `Handoff`, `Queue`, `Task`,
`TaskQueue`, `TicketLock`, `TicketLock2` and `TicketLockMono`: every library of
`Lantana/HeapLang/Lib/`. The example twins are `CertDischarge`, `Coin`, `FlagClient`, `FlagFork`,
`FlagStableClient`, `HandoffClient`, `HandoffFlagStableClient`, `Nondet`, `TaskQueueClient`,
`TaskQueueFlagStableClient`, `TicketLock2Client` and `TicketLock2Contended`: every example of
`Lantana/HeapLang/Examples/` but `Callback` (§8). Each example twin proves the closed theorems of
its original again. `FlagStableClient`, `HandoffFlagStableClient` and `TaskQueueFlagStableClient`
are `FlagClient`, `HandoffClient` and `TaskQueueClient` at the stable flag (§8). The tests are
under `LantanaTest/Budget/`, one file for each twin.

Proved: no twin has a `sorry` or an axiom (`scripts/Axioms.lean` checks every declaration of the
library), each twin of a main theorem has the original's statement, and no specification of a
twin names a measure.

The twins write a measure in three forms. The unit `d.unit` of the caller's depth, where the
original's protocol keeps fuel at a measure a caller chose: `Flag.Budgeted.init_spec`, the two
ticket locks, the queue and the runs of a task (`Task.Budgeted.knownRuns`). The measure of the
cost `acquireCost` and one unit of fuel, with which `TicketLock2.Budgeted.acquire_spec` makes its
unlock obligation. And the original's `μ + 10` for a task's container, in
`Handoff.Budgeted.send_spec`. The examples make their commitments with the measure `1`, a seed.

## 10. ToyMach: the budget on a machine

ToyMach's harts and device are proved again with units, its power thread is the original's at
their specifications, and the toy's theorem follows (`Budgeted.toy_theorem`,
`Lantana/Budget/ToyMach/System/Liveness.lean`). No
specification of a thread names a measure, fuel of an obligation or the package of a witness.
The budgeted ToyMach is `Lantana/Budget/ToyMach/`, in the namespace `Lantana.ToyMach.Budgeted`.
Like ToyMach, it has two parts: the machine's rules with paid costs, at every base, bound and
decoder (`Lantana/Budget/ToyMach/Rules.lean`), and the proofs of the threads and the theorem at a
signature `S : ToyMach.Sig` and a knowledge `G` (`Lantana/Budget/ToyMach/System/`); the theorem is
at the closed signature `systemSig`. ToyMach is described in `docs/toymach.md`; its §6 says who
pays for a step.

Two things differ from HeapLang. A step that the caller pays is the boundary of an instruction,
which costs more than one unit of fuel. And the code that is left is ranked by a label, where
HeapLang has the size of an expression. The core is used as it is.

### An instruction is a cost

A hart's instruction ends at a `jump`, its boundary, and the caller pays the boundary with a
large unit `hartLarge` of each obligation of the bill (`docs/toymach.md`, §6). The budgeted rules
write that payment as a cost (`Lantana/Budget/ToyMach/Rules.lean`, where the depths are named `δ`
because `d` is the decoder).

```lean
def instructionCost : Budget.Cost := .seq (.loop (.wait (.steps 1))) (.wait (.steps 1))
theorem instructionCost_below (δ : Depth) : instructionCost.Below δ
theorem paid_instructionCost :
    Budget.paid D L instructionCost ⊢@{iProp B GF} |==> Obl.fuels D hartLarge
```

Proved: `hartLarge ≤ instructionCost.measure` (`hartLarge_le_instructionCost`); the two measures
differ in the order of one sum. `instructionCost` has no call, so a unit of any depth pays it, and
so does the gas of any block. The boundary has two forms.

```lean
theorem wpHartAt_jump_paid {l : Label} :
    Budget.paid D L instructionCost ⊢ wpHartAt β d J γs g h i c D (code l) gh gh -∗
      wpHartAt β d J γs g h i c D (.jump l) rh gh
theorem wpHartAt_jump_gas {l : Label} {δ : Depth} {μ : Measure}
    (hl : (boundaries l : Measure) < μ) :
    Budget.gas D L δ μ ⊢
      (Budget.gas D L δ (boundaries l) -∗ wpHartAt β d J γs g h i c D (code l) gh gh) -∗
      wpHartAt β d J γs g h i c D (.jump l) rh gh
```

Both conclude at the coinduction hypotheses `rh gh` and ask for the code at `l` at `gh gh`, as
ToyMach's own rules do (`docs/toymach.md`, §3.2), so that a loop of a hart may use its
coinduction hypothesis after a boundary.

A step of the device that does not land below costs `ℵ`. The device's three rules take
`Budget.paid D L .large` for it (`wpDevAt_top_wit_acc`, `wpDevAt_pop_acc`,
`wpDevAt_pop_acc_mupd`).

### The rank of a label

The rank of a label counts the boundaries from its code to the end of its block
(`Budgeted.boundaries`, `Lantana/Budget/ToyMach/Rules.lean`).

```lean
def boundaries : Label → Nat
  | .send1 => 3
  | .send2 => 2
  | .storeFlag => 1
  | .stop => 0
  | .spinAgain => 4
  | .spin => 3
  | .spinLoad => 2
  | .spinExit => 1
```

A jump inside a block lowers the rank, so the gas of the block pays it. `rank_lt` proves the
comparison that `wpHartAt_jump_gas` asks. The tactic `gas_jump HG` applies the rule to the gas
`HG` and unfolds the code at the label. The primary's boundaries are lines `gas_jump HG`
(`primary_spec`, `Lantana/Budget/ToyMach/System/Harts.lean`).

The jump from `spinLoad` to `spinAgain` raises the rank from 2 to 4. `rank_lt` refuses it with
"rank_lt: the rank of the label is not below the rank of the gas: a wait or a unit has to pay for
this boundary". A wait pays it, as the next parts say.

`gas_jump` unfolds `code` in the whole goal, the hypotheses of the proof mode included. A jump to
a lemma that is stated at `code l` applies the rule `wpHartAt_jump_gas` by hand and keeps the code
folded.

### A lemma about a block is a function

A lemma about a block names a depth, and a lemma that uses another one calls it.

| Depth | Definition | The block |
| --- | --- | --- |
| `primaryDepth` | `Depth.above []` | the primary |
| `exitDepth` | `Depth.above []` | from the exit of the spin loop to the halt |
| `spinDepth` | `Depth.above []` | the wait for the flag to become visible |
| `flagWaitDepth` | `Depth.above [spinDepth]` | the wait on the primary's promise, which goes on with the wait above |
| `secondaryDepth` | `Depth.above [flagWaitDepth, exitDepth]` | the secondary |
| `topDepth` | `Depth.above []` | the device's wait at its loop head |
| `deviceDepth` | `Depth.above [topDepth]` | one round of the device |

ToyMach has no call and no return. The code after a block is a hypothesis of the block's lemma:
the hart at the exit, at any counts. So a caller pays the unit of the callee and, apart from it,
what the code after the callee needs. `secondary_spec` pays one instruction and two calls from
the unit of its promise.

```lean
imod Budget.pay (.seq instructionCost (.seq (.call flagWaitDepth) (.call exitDepth)))
  ⟨instructionCost_below _, by depth_lt, by depth_lt⟩ $$ HU with HU
```

### A wait in a block

The secondary's loop is: `spin`, reserve; `spinLoad`, load, and leave when the load reads 1;
`spinAgain`, release and jump to `spin`. A wait enters with `Budget.enter_wait_gas` (§6). The gas
pays the boundary in front of the first load, and each pass of the wait has a gas of its own.

A pass starts where the credit arrives, which is the load. Its gas starts at `ℵ` and pays the
three boundaries of a lap in the order of their ranks: `spinAgain`, `spin`, `spinLoad`. So the
statement `Q` of the wait is the hart at `code .spinLoad` (`spin_wait_inv`,
`Lantana/Budget/ToyMach/System/Wait.lean`).

```lean
imod Budget.enter_wait_gas $$ HU with ⟨HG, HW⟩
imod Budget.gas_fair_ind kw α
  iprop(∀ c' : Idx → Nat, ⌜c' (.visible i 1) = e⌝ -∗
    (∀ c'', S.wpHartAt G γs g .secondary i c'' D (.jump .spinExit) gh gh) -∗
    S.wpHartAt G γs g .secondary i c' D (code .spinLoad) gh gh) $$ HW Hfu [] with HQ
```

The step of the induction is persistent, so what a pass changes or uses up is an argument of
`Q`. A load changes the thread's counts: `Q` quantifies them and keeps the equation on the
witness's count. The hart at the exit of the loop is not persistent: `Q` takes it. `Q` is at
`gh gh`, since a pass comes to the load after the steps of the reserve and the boundary.

`spin_wait_inv` opens the invariant of a code `p`, `p.handle ↑N`, whose meaning bounds the stores
at each load (`hI`); `spin_wait_flagStored` gives it the code `storeContent g γs γr k₁` of the
invariant on the flag.

`spin_wait_flagStored` waits on the primary's promise with `Budget.gas_wait_ind k₁ hL`, where
`hL : 0 < L`. The pass that finds the promise discharged pays the way back to `spin` and then takes
the unit of `spinDepth` from its gas, for the wait `spin_wait_inv`. That call is the last use of
the gas, and it names the size that is left:
`Budget.gas_call (μ' := ((0 : Nat) : Measure)) (d' := spinDepth) (by rank_lt) …`.

The device waits at its loop head for a grant of `arm i`. Each attempt costs `ℵ`, so its wait is
`Budget.paid_fair_ind` on the cost `.wait .large`, and `Q` needs no counts, because a refused
attempt keeps them (`dev_top_wit`, `Lantana/Budget/ToyMach/System/Device.lean`). `Q` takes the
first coinduction hypothesis as an argument, `∀ rh', … -∗ S.wpDevAt G γs g i c D .top rh' gh`:
the first attempt concludes at `rh`, and each later one, after the step of a refused attempt, at
`gh`.

### A promise carries a unit

A thread of an era holds a promise in the era's crash registry, and the promise is the one
obligation of its bill. `Budgeted.eraPromise γr g j k t d` is the original's promise at the
reserve `d.unit`, a unit of `d` at the promise's layer
(`Lantana/Budget/ToyMach/System/EraRegistry.lean`). A proof in the proof mode pays from the fuel
`Obl.fuel k ℓ d.unit` of the promise as from `Budget.unit {k} ℓ d` (§5). The thread is funded at
the layer of its own promise. The secondary's funds are at the layer 1, and it waits on the
primary's promise at the layer 0.

`eraPromise_create t d` makes a promise with a unit of any depth. The device discharges its
promise at each pop and makes the next one with a unit of `deviceDepth`, as the worker of
`TaskQueue` renews its inbox in §8. Its loop is the original's, `ToyMach.dev_loop_of_round`,
which is proved for any round, at the round `dev_round` that pays the wait at the loop head and
the pop from the unit (`dev_loop`). The power thread is the original's,
`ToyMach.power_spec_of_threads`, which is proved from any specifications of the three threads at
the reserves of their promises, at the specifications with units; the power-on hands the three
threads their first promises with the depths `primaryDepth`, `secondaryDepth` and `deviceDepth`
(`power_spec`, `Lantana/Budget/ToyMach/System/Programs.lean`).

The statement of the secondary changes in one word.

```lean
-- Lantana/ToyMach/System/Harts.lean
resvAlways g γs -∗ eraPromise γr g (3 * g + 2) k₂ .secHalts secondaryReserve -∗
  S.wpHartAt G γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg rh gh
-- Lantana/Budget/ToyMach/System/Harts.lean
resvAlways g γs -∗ eraPromise γr g (3 * g + 2) k₂ .secHalts secondaryDepth -∗
  S.wpHartAt G γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg rh gh
```

`secondaryReserve` is `lapMeasure 2 + lapMeasure 3 * ▽ + (lapMeasure 3 + lapMeasure 3 * ▽) +
lapMeasure 2`, a count of the boundaries of each part of the proof. `secondaryDepth` is
`Depth.above [flagWaitDepth, exitDepth]`.

### What has a counterpart

The table has every declaration of `Lantana/ToyMach/` whose statement names a measure, raw fuel
or a package, and its counterpart. A counterpart that states the same rule has the name of its
original; a rule split by what pays it takes the suffix `_paid` or `_gas`. Five rows have no
counterpart, because the proofs with units do not need what they state. The files of the first
column are under `Lantana/ToyMach/`, those of the last under `Lantana/Budget/ToyMach/`.

| Original | What it names | Counterpart |
| --- | --- | --- |
| `wpHartAt_jump` (`RulesAt.lean`) | `Obl.fuels D hartLarge` | `wpHartAt_jump_paid`, `wpHartAt_jump_gas` (`Rules.lean`) |
| `wpDevAt_top_wit_acc`, `wpDevAt_pop_acc`, `wpDevAt_pop_acc_mupd` (`RulesAt.lean`) | `Obl.fuels D ℵ` | the same names (`Rules.lean`) |
| `billIs_insert_new ℓ μ` (`BaseLemmas.lean`) | the reserve `μ` of a new obligation | `Budgeted.billIs_insert_new ℓ κ` (`Rules.lean`) |
| `eraPromise`, `eraPromise_create`, `eraRegistry_start`, `wpPower_on_era` (`System/EraRegistry.lean`) | the reserves `μ` and `μ₁ μ₂ μ₃` | the same names, with depths (`System/EraRegistry.lean`): the originals at the units |
| `spin_exit` (`System/Wait.lean`) | `lapFuels D 2` | `spin_exit`, with a unit of `exitDepth` (`System/Wait.lean`) |
| `spin_wait_inv`, `spin_wait_exit` (`System/Wait.lean`) | a package `P : OblMap (Layer × Measure)`, a premise that `P` pays `lapFuels D 3`, and `Obl.fuels D hartLarge` | the same names, with a unit of `spinDepth` and the empty package (`System/Wait.lean`) |
| `spin_wait` (`System/Wait.lean`) | a package `F` | `spin_wait`, with the empty package (`System/Wait.lean`) |
| `spin_wait_obl` (`System/Wait.lean`) | `lapPackage {k} ℓ 3`, `Obl.fuels {k} hartLarge` | `spin_wait_exit` at the bill `{k}`; the rule is general in the bill |
| `Obl.fuels_singleton_of_package` (`Lantana/ProgramLogic/Obligations/Predicates.lean`), used by `dev_top_wit` | a package | none; no package is left |
| `primaryReserve`, `primaryPromise`, `storeInv_alloc`, `primary_spec` (`System/Harts.lean`) | the reserve `lapMeasure 3` | `primaryDepth` and the same names (`System/Harts.lean`); `primaryPromise` and `storeInv_alloc` are the originals at `d.unit` |
| `secondaryReserve`, `spin_wait_flagStored`, `secondary_spec` (`System/Harts.lean`) | the reserve `secondaryReserve`; `Wit.fuels k₁ 0 α (lapPackage {k₂} 1 3)`, `Obl.fuels {k₂} hartLarge`, `lapFuels {k₂} 3`, `Obl.fuel k₂ 1 (lapMeasure 3 * ▽)` | `secondaryDepth`, `flagWaitDepth` and the same names (`System/Harts.lean`) |
| `deviceReserve`, `dev_top_wit`, `dev_round`, `dev_loop`, `dev_spec_era` (`System/Device.lean`) | the reserve `ℵ + ℵ * ▽`, a package `(0, ℵ)`, `Obl.fuels {k} ℵ` | `deviceDepth`, `topDepth` and the same names (`System/Device.lean`); `dev_loop` is `ToyMach.dev_loop_of_round` at the rounds of `dev_round` |
| `fuel_deviceReserve` (`System/Device.lean`) | a split of the reserve | none; `Budget.pay` splits a unit |
| `power_spec`, `toy_start` (`System/Programs.lean`) | no measure in the statements; `power_spec` is `power_spec_of_threads` at the three reserves | the same names (`System/Programs.lean`): `power_spec_of_threads` at the units of the three depths, and `toy_start_of_power` |
| `lapFuels`, `lapMeasure`, `lapPackage` and their nine lemmas (`RulesAt.lean`) | the fuel of a lap, counted by hand | none; the gas of the core takes their place (`Budget.enter_wait_gas`, `Budget.gas_wait_ind`, `Budget.gas_fair_ind`) |
| `wpHartAt_lift_moves`, `wpDevAt_lift_moves` (`BaseLemmas.lean`), `wpHartAt_lift` (`RulesAt.lean`) | the payment of a step, `Obl.fuels D hartLarge` or `Obl.fuels D ℵ` unless the step lands below | none; the rules of `RulesAt.lean` are proved from them, and no proof about a thread applies them |
| `hartUnit`, `hartLarge`, `Covers`, `hartPackage_fill`, `hartPackage_release`, `hartPackage_refill`, `fuels_hartUnit_mul_of_below`, `fuels_hartUnit_mul_of_hartLarge`, `fuels_hartUnit_mul_step` (`Ledger.lean`) | the ledger's entry of a hart | none; they are the ledger's side, and `paid_instructionCost` is where the budgeted rules meet `hartLarge` (`Rules.lean`) |

`toy_theorem`, `toy_theorem_of_strongFair` and `toy_corollary` name no measure. They are proved
again from the start of the proofs with units (`Budgeted.toy_start`), with the statements of the
originals, which the file checks (`example : @toy_theorem = @ToyMach.toy_theorem := rfl`).
`Budgeted.toy_start` is the premise of `toy_adequacy` as `ToyMach.toy_start` is
(`docs/toymach.md`, §4.2), and both are `ToyMach.toy_start_of_power` at a power thread.
`Budgeted.toy_theorem` is `ToyMach.toy_theorem_of_start` at it and at the closed signature
`systemSig`.

```lean
theorem toy_start : ⊢ powerVar 0 false -∗ eventsVar [] -∗ toyStart G (□ₜ toySpec)
```

Proved: the budgeted ToyMach has no `sorry` and no axiom (`scripts/Axioms.lean`). The tests under
`LantanaTest/Budget/ToyMach/` have the boundary that the gas refuses, a boundary paid from a unit
of any depth and one at the empty bill, obligations made with a unit (`Rules.lean`); two
boundaries of a block from the gas of one unit and the secondary that owes one obligation, from
the boundary of its entry to the exit of its loop (`Wait.lean`); the device's loop head at a bill
of one obligation and the power-on with a unit in the device's promise (`Device.lean`); the
power-on with units in the harts' promises, after which the two harts run (`Harts.lean`); a
promise with a unit read in the era's registry, and the power thread's loop with units of any
depths (`EraRegistry.lean`); and the axioms of the three theorems (`Liveness.lean`).

### What stays by hand

The rules of `Lantana/ToyMach/RulesAt.lean` ask raw fuel, `Obl.fuels D hartLarge` and
`Obl.fuels D ℵ`. They are the machine's own rules, as `lwp_load` asks `Obl.fuels D 1` in
HeapLang, and the rules of this section wrap them. Three statements of `Rules.lean` name a
measure for that reason: `paid_instructionCost` and `hartLarge_le_instructionCost` name
`hartLarge`, and `wpHartAt_jump_gas` takes the size of a gas, as `Budget.gas_pay` does.

A wait on a fairness witness holds `Fair.fuels kw α ∅`: the witness's budget `α` and the empty
package, as the core's `Budget.paid_fair_ind` asks. So the twin of `spin_wait` takes the empty
package, where the original takes any.

The proofs write a measure in three places. The unit `d.unit` of a depth, where a twin is an
original proved for any reserve (`eraPromise`, `primaryPromise`, `eraPromise_create`,
`eraRegistry_start`, `wpPower_on_era`, `storeInv_alloc`, `dev_loop`, `power_spec`). The size `0`
of the last call of a gas, in `spin_wait_flagStored`. And `κ.measure + 1`, the cost and the seed
with which `Budgeted.billIs_insert_new` makes an obligation by the original rule. No statement
names fuel of an obligation: `dev_round` takes a unit of `deviceDepth`, and `dev_loop` gives
`ToyMach.dev_loop_of_round` the round in the form it takes, from `Obl.fuel k 0 deviceDepth.unit`
(`Budget.unit_singleton`).

The rank of a label is written by hand. A wrong rank cannot make a proof unsound: it makes
`rank_lt` fail at a boundary that the block does have fuel for.

Proved again with units: `spin_exit`, `spin_wait_inv`, `spin_wait_exit`, `spin_wait`,
`primary_spec`, `spin_wait_flagStored`, `secondary_spec`, `dev_top_wit`, `dev_round` and
`dev_spec_era`. The loops of the device and of the power thread, the start and the registry's
laws are not repeated: the originals are proved for any round and any reserves, and the twins
instantiate them.

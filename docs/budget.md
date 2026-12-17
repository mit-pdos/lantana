# Budgets: specifications that name no measure

A specification written with the budget framework asks one assertion, `Budget.unit G L d`, where
the original asks fuel of a measure that the prover chose. The caller never learns a measure, and
the proof never adds measures up. The framework lives in `Lantana/Budget/`, behind the entry
`Lantana/Budget.lean`. Its core is generic in the language; the HeapLang part adds the size of
code and four tactics, and the ToyMach part adds the cost of an instruction and the rank of a
label.

This note is the reference for the framework and the guide for writing an example with units.
Section 8 is the guide. Section 9 says where the parts live and which examples have a budgeted
version. Section 10 is the ToyMach part.

## 1. What changes in a specification

The original specification of `Flag.wait` quantifies a measure in front and asks fuel of that
measure at the layer above the flag's (`wait_spec`, `Lantana/HeapLang/Examples/Flag.lean`).

    theorem wait_spec : ∃ μ : Measure, ∀ (i : ThreadId) (l : Loc) (G : OblIds) (k : OblId)
        (ℓ : Layer) (C : List ECtxItem),
        ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&wait) #l) ∗ thCarriers i G ∗
              ([∗set] g ∈ G, Obl.fuel g ℓ.succ μ) ∗ isFlag l k ℓ }}}
            hl(v(&wait) #l) @ i
          l{{{ RET v1; threadExpr i C hl(#1) ∗ thCarriers i G ∗
            Obl.discharged k }}}

The budgeted specification has no measure. It takes the layer `L` of the caller's funds and asks
one unit of the depth of `wait` (`Flag.Budgeted.wait_spec`,
`Lantana/Budget/HeapLang/Examples/Flag.lean`).

    theorem wait_spec (L : Layer) (i : ThreadId) (l : Loc) (G : OblIds) (k : OblId)
        (ℓ : Layer) (h : ℓ < L) (C : List ECtxItem) :
        ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&wait) #l) ∗ thCarriers i G ∗
              Budget.unit G L waitDepth ∗ isFlag l k ℓ }}}
            hl(v(&wait) #l) @ i
          l{{{ RET v1; threadExpr i C hl(#1) ∗ thCarriers i G ∗
            Obl.discharged k }}}

Three terms appear. The bill `G` is the set of obligations that the thread carries
(`thCarriers i G`); each of them pays for every step. The layer `L` is the fuel layer of the
funds; it says which obligations the code may wait for (§2). The depth `waitDepth` is a constant
of the function (§3).

A caller obtains the unit from its own gas with one tactic, `gas_unit HB : Flag.Budgeted.waitDepth`
(§7). A client that creates obligations gives them one unit of fuel, a seed (§5), and its
resources name no measure either.

## 2. Funds sit at a layer, above what the code waits for

Funds are fuel at one layer `L`. Two conditions relate `L` to the layer `ℓ` of an obligation.

Code with funds at `L` waits for an obligation at `ℓ` when `ℓ < L` (`Budget.fund_wait_ind`).

One unit of fuel at `ℓ` becomes any measure at `L` when `L < ℓ` (`Budget.fund_adopt`,
`Budget.seed_unit`). An obligation that is created with one unit of fuel at `ℓ` therefore pays
any unit, for funds at any layer below `ℓ`.

Together these are the layer discipline of the logic: a thread funds an obligation that it
carries below that obligation, so it waits only for obligations below the ones it carries.

A specification takes `L` as a parameter, as the originals take the layers of obligations. A
client picks numerals. In `FlagClient` the writer's funds are at `0`, the flag and the writer's
obligations at `1`, the reader's funds at `2` and the reader's obligation at `3`; it names the
flag's layer `flagLayer := 1`. `HandoffClient` puts the handoff at `1`, the flag at `2` and the
main thread's funds at `3`, and names the layer of the main thread's obligations
`mainLayer := 4`.

The tactics `layer_lt` and `layer_le` (`Lantana/Budget/Core/Layer.lean`) prove the comparisons of
layers that the rules ask. Two layers that are written with numerals, `succ` and abbreviations are
compared as numbers, and a numeral is below `ω`. Under a successor the tactics go down, as in
`ℓ < ℓ.succ.succ`. They also go through the hypotheses on the larger layer, as in `ℓh < L` from
`h₁ : ℓh < ℓf` and `h₂ : ℓf < L`. A comparison of two numbers that does not hold is refused with the
numbers: "layer_lt: the layer 6 is not below the layer 2". `layer_lt` also refuses a layer that is
not known yet, so a rule that is applied before its layer is fixed takes the layer as an argument,
as in `spin_wait_flagStored (L := 1) (by layer_lt)`.

The parts of one bill may have funds at different layers (§7). A thread whose funds are at `L`
and that takes an obligation at `ℓ < L` funds that obligation below `ℓ` and keeps the rest of
its funds at `L`.

## 3. A depth is a measure above the depths of the callees

A depth is a measure: `abbrev Depth := Measure` (`Lantana/Budget/Core/Depth.lean`). Each function
names its depth with the list of the depths it calls.

    def Depth.sum (ds : List Depth) : Depth := ds.foldr (· + ·) 0
    def Depth.inner (ds : List Depth) : Depth := sum ds + 1    -- the depth of the gas of the body
    def Depth.above (ds : List Depth) : Depth := inner ds + 1  -- the depth of the function
    def Depth.unit (d : Depth) : Measure := unitBase ^ (d + 1) -- unitBase := (▽ + ℵ) ^ ℵ

A function that calls nothing has the depth `Depth.above []`. A function that calls `set` and
`wait` has the depth `Depth.above [setDepth, waitDepth]`. The tactics `depth_lt` and `depth_le`
prove the comparisons that the rules ask, such as `setDepth < Depth.inner [setDepth, waitDepth]`.

The order on measures is pointwise on the layers (`Lantana/Budget/Core/Measure.lean`:
`Measure.lt`, `Measure.le` and their lemmas). A depth may be infinite; nothing uses that it is a
number.

## 4. A cost describes what a piece of code needs

`Budget.Cost` is a small syntax of costs (`Lantana/Budget/Core/Cost.lean`).

    inductive Cost where
      | steps (n : Nat) | large | call (d : Depth) | loop (pass : Cost) | wait (pass : Cost)
      | seq (a b : Cost)
    def Cost.gas (d : Depth) : Cost := .loop (.call d)

`Cost.measure` is the measure that pays a cost, and `Cost.Below d κ` says that every call in `κ`
is of a depth below `d`. One theorem carries all the ordinal arithmetic of the framework.

    theorem Cost.measure_le_unit (κ : Cost) (h : κ.Below d) : κ.measure ≤ d.unit

Proved: the unit of a depth pays every cost whose calls are of lower depths. No budgeted
example compares two measures.

## 5. Funds, units, paid costs and seeds

Four assertions are defined in `Lantana/Budget/Core/Fund.lean`, over the interface of the logic
(`[LogicG PROP GS Nm K] [ModelGS_gen Idx GS]`). Each is fuel for every obligation of a bill `G`.

    def fund (G : OblIds) (L : Layer) (μ : Measure) : PROP :=
      iprop([∗set] g ∈ G, Obl.fuel g L μ)
    def unit (G : OblIds) (L : Layer) (d : Depth) : PROP := fund G L d.unit
    def paid (G : OblIds) (L : Layer) (κ : Cost) : PROP := fund G L κ.measure
    def seed (G : OblIds) (ℓ : Layer) : PROP :=
      iprop([∗set] g ∈ G, Obl.fuel g ℓ 1)

`unit` is what a specification asks. `paid` is what a proof holds after it has declared a cost.
`seed` is what new obligations carry. `fund` is the common form, and a proof uses it directly
only for a shape that the other three do not cover.

The four are ghost state with no invariant inside, so in the tower they are at rank zero, found
by instance search (`fund_hasRank`, `unit_hasRank`, `paid_hasRank`, `seed_hasRank`,
`Lantana/Budget/Core/Ranks.lean`): an invariant or a resource that holds them is at the rank
of the rest of its content (`LantanaTest/Budget.lean`).

The proof mode does not unfold `unit`, `paid` or `gas` to `fund`. A conversion is a lemma:
`paid_call`, `paid_seq`, `paid_gas`, `seed_singleton`, `seed_pair`, `fund_singleton`,
`unit_singleton`, `paid_singleton`.

A new obligation is created with `Obl.new … ℓ 1` when a seed is all it carries, and with
`Budget.new_paid … ℓ κ` when the code that creates it also pays a cost at its layer (§8).

The proof mode does not unfold `seed` either. A rule on a big separating conjunction, such as
`BigSepS.bigSepS_impl` or `Obl.move_obl_set`, takes the seed after `iunfold Budget.seed at H`.

The rules that a proof uses most are these.

| Rule | Statement |
| --- | --- |
| `pay κ (h : κ.Below d)` | `unit G L d ⊢ \|==> paid G L κ` |
| `unit_mono (hL : L' ≤ L) (hd : d' ≤ d)` | `unit G L d ⊢ \|==> unit G L' d'` |
| `unit_subset d (h : B ⊆ A)` | `unit A L d ⊢ unit B L d` |
| `unit_fuels d` | `unit G L d ⊢ \|==> Obl.fuels G 1` |
| `unit_fork_step (h : K ⊆ G) d` | `unit G L d ⊢ \|==> (Obl.fuels G 1 ∗ Obl.fuels K 1)` |
| `unit_fork (h : K ⊆ G) (hd : d' < d)` | `unit G L d ⊢ \|==> (Obl.fuels G 1 ∗ Obl.fuels K 1 ∗ unit K L d')` |
| `seed_unit (h : L < ℓ) d` | `seed G ℓ ⊢ \|==> unit G L d` |
| `seed_paid (h : L < ℓ) κ` | `seed G ℓ ⊢ \|==> paid G L κ` |
| `paid_steps_add m n` | `paid G L (.steps (m + n)) ⊣⊢ paid G L (.steps m) ∗ paid G L (.steps n)` |
| `paid_steps_one` | `paid G L (.steps 1) ⊣⊢ seed G L` |
| `unit_empty L d` | `⊢ unit ∅ L d` |
| `paid_empty L κ` | `⊢ paid ∅ L κ` |
| `paid_large` | `paid G L .large ⊢ Obl.fuels G ℵ` |
| `fund_adopt (h : L < ℓ) k μ` | `Obl.fuel k ℓ 1 ⊢ \|==> fund {k} L μ` |
| `paid_wait_ind k (h : ℓ < L) Q` | `paid G L (.wait κ) ⊢ Wit.layer k ℓ -∗ □ ((Wit.cred k 1 ==∗ Q) ==∗ paid G L κ -∗ Q) -∗ \|==> Q` |
| `paid_fair_ind kw α Q` | `paid G L (.wait κ) ⊢ Fair.fuels kw α ∅ -∗ □ ((Fair.cred kw 1 ==∗ Q) ==∗ paid G L κ -∗ Q) -∗ \|==> Q` |

`seed_unit` is why a client names no measure: an obligation created with `Obl.fuel k ℓ 1` pays a
unit of any depth at any layer below `ℓ`.

The fork rules pay the step of the parent and the first step of the child. `unit_fork_step` pays
no more: the child is paid by what it carries. `unit_fork` also pays the child's unit of a lower
depth.

## 6. Gas pays the steps and calls of a body, and a clock pays a loop

The gas and the clock are defined in `Lantana/Budget/Core/Gas.lean`.

    def gas (G : OblIds) (L : Layer) (d : Depth) (μ : Measure) : PROP :=
      fund G L (d.unit * μ)
    def clock (G : OblIds) (L : Layer) (κ : Cost) {A : Type} {r : A → A → Prop}
        (hwf : WellFounded r) (a : A) : PROP :=
      fund G L (κ.measure * ⟪hwf, a⟫)

In the tower both are at rank zero, as the funds are (`gas_hasRank`, `clock_hasRank`,
`Lantana/Budget/Core/Ranks.lean`).

`gas G L d μ` holds one unit of the depth `d` for each step of code of a size below `μ`. A proof
holds one gas hypothesis in place of a fuel hypothesis that it splits by hand. A function enters
its body with one of the entry rules.

| Entry | Statement |
| --- | --- |
| `enter` | `unit G L (Depth.above ds) ⊢ \|==> gas G L (Depth.inner ds) ℵ` |
| `enter_wait` | `unit G L (Depth.above ds) ⊢ \|==> paid G L (.wait (.gas (Depth.inner ds)))` |
| `enter_wait_gas` | `unit G L (Depth.above ds) ⊢ \|==> (gas G L (Depth.inner ds) ℵ ∗ paid G L (.wait (.gas (Depth.inner ds))))` |
| `enter_loop hwf a` | `unit G L (Depth.above ds) ⊢ \|==> (clock G L (.gas (Depth.inner ds)) hwf a ∗ gas G L (Depth.inner ds) ℵ)` |
| `enter_keep (h : d < Depth.above ds)` | `unit G L (Depth.above ds) ⊢ \|==> (unit G L d ∗ gas G L (Depth.inner ds) ℵ)` |

`enter_wait_gas` is the entry of a function that runs code and then waits: the gas pays the code
in front of the wait, and each pass of the wait has a gas of its own.

The gas gives a unit and stays the gas of a smaller size: `gas_take (h : μ' < μ)`, with the forms
`gas_step` (one step, as `Obl.fuels G 1`), `gas_call` (a unit at a lower depth or layer) and
`gas_pay h κ (hκ : κ.Below d)` (any cost whose calls are of depths below the gas, as
`paid G L κ`). The tactics of §7 apply these and choose `μ'`.

A wait gives a fresh gas on each pass: `gas_wait_ind k (h : ℓ < L) Q` turns
`paid G L (.wait (.gas d))` into an induction whose step receives `gas G L d ℵ`. A wait for a
grant of a fairness witness has the same form, `gas_fair_ind kw α Q`, at every layer. A loop on a
well-founded rank gives a fresh gas on each step down: `clock_tick κ hwf (h : r a' a)` turns
`clock G L κ hwf a` into `clock G L κ hwf a' ∗ paid G L κ`, and `paid_gas` reads `paid G L (.gas d)`
as `gas G L d ℵ`.

An obligation that joins the bill brings its own gas. `gas_part (h : L' < ℓ) k` turns its fuel
`Obl.fuel k ℓ 1` into `gas {k} L' d μ` at any layer `L'` below `ℓ`, with the depth and the size
of the gas of the bill, which it leaves as it is.

    theorem gas_part {ℓ L' : Layer} (h : L' < ℓ) (k : OblId) {d : Depth} {μ : Measure} :
        Obl.fuel (PROP := PROP) k ℓ 1 ⊢ gas G L d μ ==∗ (gas G L d μ ∗ gas {k} L' d μ)

`gas_part_unit h k d'` also gives `unit {k} L' d'` of any depth `d'`, for the thread that `k`
moves to. `gas_adopt h k d μ` makes the gas of one such obligation with no other gas at hand.

The other rules change one gas: `gas_subset`, `gas_erase` and `gas_diff` drop obligations,
`gas_union` joins two gases of one layer, and `gas_layer_mono (h : L' ≤ L)` moves a gas to a
lower layer.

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

Each tactic finds, for the thread `i` of the goal `lWP[J]⟨r, g⟩ e @ i {{ Φ }}`, the token
`threadExpr i C e`, the bill `thCarriers i G` and the gases that pay the bill. One gas
`Budget.gas G L d μ` of the same `G` pays it. So does one gas for each part of a bill that is
written as an insertion or a union: `S.insert k` is paid by the gases of `S` and a gas of `{k}`,
and `S ∪ T` by the gases of `S` and of `T`. A bill `S.erase k` or `S \ K` is paid by the gases of
`S`. The gases of the parts may differ in layer, depth and size.

The goal may be against a call specification `J` and at coinduction hypotheses `⟨r, g⟩`
(`docs/program-logic.md`, §2), and a plain goal is the one at `⊥`. A step of `gas_step` or
`gas_pures` leaves the goal at `⟨g, g⟩`, as HeapLang's step laws do, and a plain goal plain
(`tac_gas_step`, `LantanaTest/Budget.lean`). So in a loop proved by `lwp_coind as IH`, the
hypothesis `IH` closes the goal after a step.

| Tactic | Effect |
| --- | --- |
| `gas_step` | One pure step of the redex of the goal. |
| `gas_pures` | All the pure steps whose conditions `trivial` or `decide` proves. |
| `gas_fuel HF` | `HF : Obl.fuels G 1`, for a step rule applied by hand (`lwp_alloc`, `lwp_load`, `lwp_store`, …). |
| `gas_unit HB : d'` | `HB : Budget.unit G L d'`, for a call of a function of the depth `d'`; `depth_le` proves `d' ≤ d`. |
| `gas_unit HB` | `HB : Budget.unit G L d`, of the gas's own depth, for a fork or for `Budget.pay`. |
| `gas_unit HB : d' at L'` | `HB : Budget.unit G L' d'`, in fuel of the layer `L'`; `layer_le` proves `L' ≤ L`. `gas_unit HB at L'` keeps the depth. |

With several gases, `gas_unit` takes a unit from each, and the unit of the bill is in fuel of
one layer, at or below the layer of each gas. The layer has to be given when the gases are at
different layers, and the depth when they are of different depths.

A pure step records the size of the code after the step, plus one. The first step after a fresh
gas of size `ℵ` is therefore free, which is where a recursive function is unfolded. `gas_fuel`
and `gas_unit` record the size of the code as it stands.

A step that would make the code larger than the recorded size is refused with the message "the
code that is left has the size n, which is not below m: a spec has to pay for it". The remedy is
a fresh gas: the pass of a wait or of a clock, or a specification of its own for the code that
grew.

## 8. How to write an example with units

The three reference examples are `Flag`, `FlagClient` and `FlagFork` under
`Lantana/Budget/HeapLang/Examples/`. Read them next to the originals before writing one.

### Where the budgeted version goes and what it reuses

The budgeted version of an example `Foo` of `Lantana/HeapLang/Examples/` is the module of the
same name under `Lantana/Budget/HeapLang/Examples/`, in the namespace
`Lantana.HeapLang.Examples.Foo.Budgeted`. It imports the original module and the budgeted
versions of the modules that the original imports. It reuses every
declaration that has no fuel: programs, invariants, ghost state, trace properties, guarantees, the
initial pool and state. It restates and proves again each declaration that names a measure, under
the same name.

A resource definition that holds fuel, such as `clientRes`, is defined again with a seed or a
unit in place of the fuel. Its guarantee is stated at its rank, so it gets a rank
instance of its own (`FlagClient.Budgeted.clientRes_hasRank`), at the rank of the original,
since a seed and a unit are at rank zero (§5).

### The statement

Each function gets a depth constant, an `abbrev` next to the specifications.

    abbrev writerDepth : Depth := Depth.above [Flag.Budgeted.setDepth]

Two specifications of one function share its depth constant: `FlagStable.Budgeted` states its
specifications of `set`, `init` and `wait` with the depths of `Flag.Budgeted`.

A client of the flag is stated for any flag `F : FlagSpec GF flagTr tokenTr` that meets
`FlagSpec.Budgeted F`, the specifications of `Flag.Budgeted` for `F.isFlag` and `F.flagTk`. The
flag and the stable flag meet them (`Flag.Budgeted.spec`, `FlagStable.Budgeted.spec`), so each
client is proved once for both. Likewise the specifications of `TicketLock.Budgeted` are stated
for any cell that keeps the counter `next` (`TicketLock.NextCell`; `init_spec_with`,
`acquire_spec_with`, `release_spec_with`, `delete_spec_with`): the lock's own specifications are
their instance at `NextCell.pointsTo`, and those of `TicketLockMono.Budgeted` their instance at
`TicketLockMono.monoCell`, which keeps `next` monotone.

The specification takes the layer of the funds, `(L : Layer)`, as its first argument and asks
`Budget.unit G L fooDepth` in place of the fuel. It drops every `∃ μ` and every measure
parameter, and keeps the layer parameters of the original with their roles. A function that
waits for a layer `ℓ` takes `(h : ℓ < L)`. A specification that creates an obligation and returns
its fuel returns `Obl.fuel k ℓ 1` for a layer `ℓ` that the caller chooses.

A caller that both uses the new obligation and hands it on needs more than the seed. The
specification then takes a cost `κ` from the caller and returns `Budget.paid {k} ℓ κ` with the
seed. `Queue.Budgeted.dequeue_spec` is the model; it stands for the measure parameter `m` of the
original.

### The proof, step by step

The proof keeps its structure: the same invariants are opened and the same step rules are
applied. Only the fuel bookkeeping changes.

| Original | Budgeted version |
| --- | --- |
| `refine ⟨10, fun … => ?_⟩` and `ihave HF := Obl.fuels_init G 10 0 $$ HF` | `imod Budget.enter $$ HB with HGas` |
| `lwp_step HT HG HF` | `gas_step` |
| `icases Obl.fuels_add 1 8 G $$ HF with ⟨HF1, HF⟩` before a step rule | `gas_fuel HF1` |
| `obtain ⟨μ, h⟩ := callee_spec`, a split of the fuel and `iapply h …` | `gas_unit HB : calleeDepth` and `iapply Callee.Budgeted.callee_spec L … $$ [… HB …]` |
| `Wit.layer_ind k ℓ G ℓ.succ n` with `n * ▽ + n` | `Budget.enter_wait` and `Budget.gas_wait_ind k h Q` |
| a measure for a created obligation, `finallyI_alloc p K B ℓ μ` | `finallyI_alloc p K B ℓ 1` |
| `∃ μ₁ μ₂` in a client's resources | `Budget.seed {k₁, k₂} ℓ`, turned into a unit with `Budget.seed_unit` |

The step rules themselves do not change: `iapply lwp_load … $$ [HT HG HF1 Hl]` with
`stepPre_nil $$ HG HF1` or `stepPre_wit $$ HG HF1 Wk` stays as it is.

### When the bill changes

The gases have to pay the bill that `thCarriers` names.

An obligation `k` that joins the bill comes with `Obl.fuel k ℓ 1`. `Budget.gas_part` turns that
into the gas of `{k}` at a layer below `ℓ`, and the tactics pay the bill `G.insert k` with the
two gases. The gas of `G` does not change, so the thread waits as before once `k` has left.

    imod Budget.gas_part (L' := 0) h₀ k $$ Hf HGas with ⟨HGas, HGk⟩

An obligation that leaves needs no rule while the bill reads `S.erase k` or `S \ K`. Once
`Th.carriers_congr` has rewritten the bill to the set `S'` that is left, the gas of `S'` pays
it; when one gas covered a larger set, `Budget.gas_subset` (or `gas_erase`, `gas_diff`) drops
the rest. `FlagFork.main_spec` shows all three.

### An obligation that is funded at its own layer

`Budget.gas_part` needs a layer below the obligation. Where there may be none, the code that
creates the obligation pays for it at the obligation's own layer. `Budget.new_paid` stands for
`Obl.new` and names a cost in place of a measure.

    theorem new_paid (E : CoPset) (p : Parent) (K B : OblIds) (ℓ : Layer) (κ : Cost) :
        Par.le (PROP := PROP) p ℓ ⊢ Par.kids p K -∗ Par.bill p B -∗
          |={E}=>m ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
            oblKids k ∅ ∗ Obl.assigned k 1 ∗ Obl.fuel k ℓ 1 ∗ paid {k} ℓ κ ∗ Wit.layer k ℓ

The new obligation carries the cost `κ`, paid at `ℓ`, for the code that creates it, and a seed
for the one who gets it. `Budget.new_gas` is the form for the cost `.gas d`: it gives
`gas {k} ℓ d ℵ`, the gas of the new obligation for the rest of the body.

An obligation that is created inside an update whose result is stated, such as the opening of an
invariant, leaves the update as `Budget.paid {k} ℓ (.gas d)`, so that the statement names no
size; `Budget.paid_gas` reads it as the gas afterwards.

`TicketLock.Budgeted.acquire_spec` is the model: the container of the waiting thread is created
at the lock's layer with the cost of two passes, one gas for the pass at hand and one paid pass
for the next.

### A wait

`Flag.Budgeted.wait_spec` is the model. `Budget.enter_wait` replaces `Budget.enter`, and
`Budget.gas_wait_ind` takes the statement `Q` of the loop as a wand from the token, the bill and
the continuation. Its step receives a fresh gas and the hypothesis `IH`, which a credit of the
awaited obligation turns into `Q` again.

A wait for a fair event is the same with `Budget.gas_fair_ind`, which takes the fairness
witness's `Fair.fuels kw α ∅` in place of the layer of an obligation. `Coin.Budgeted.waitZero_spec`
is the model.

### A wait with a new obligation just above the awaited one

`Budget.gas_wait_ind` takes the funds of the whole bill at one layer above the awaited
obligation. A thread may wait while it carries a new obligation `k` at the very next layer, so
that no layer lies between the two for the gas of `k`. The thread then creates `k` with the
measure of a unit and two seeds, `finallyI_alloc … ℓ (d.unit + 1 + 1)`. It reads the first as
`Budget.unit {k} ℓ d` (`Budget.unit_singleton`) and moves its own unit down to `ℓ`
(`Budget.unit_mono`); `Budget.unit_insert` joins the two for the wait. One seed is the gas of
`k` for the steps before the wait (`Budget.gas_part`), and the other is the seed that the
specification returns. This is the one place where a proof writes a measure, and the measure is
that of a unit.

`TicketLock2.Budgeted.acquire_spec` is the model. It runs its spin loop as a call of the depth
`spinDepth` at the layer of its ticket, and keeps the unit of that call apart at its entry
(`Budget.enter_keep`).

### A fork

The fork takes a unit of the whole bill and splits it. The child's resource `P` holds
`Budget.unit K L' childDepth` for the bill `K` of the child. There are two models, which differ
in who pays the child.

In `FlagFork.Budgeted.main_spec` the parent pays. `gas_unit HU at 0` takes the unit at the layer
of the gas of the obligation that moves, and `Budget.unit_fork hsub (d' := childDepth)
(by depth_lt)` splits it into the fuel of the step, the fuel of the move and the unit of the
child. The depth of the parent lists the depth of the child.

The gas of an obligation that joins the bill has the depth of the gas of the bill, so that a
unit of the whole bill has one depth. `Budget.gas_part` gives that depth by itself; a gas made
with `Budget.new_gas` or `Budget.new_paid` names it.

In `Nondet.Budgeted.nest_spec` the obligation that moves pays. It is new, and
`Budget.gas_part_unit` turns its fuel into its gas and a unit of any depth for the child;
`Budget.unit_fork_step hsub _` pays the step and the move. This is the form for a function that
forks itself, since the child's depth is not below the parent's. The recursion is an induction
on the number, and the layer of the funds drops in the child: `nest_spec` asks
`ofNat (2 * n.toNat) ≤ L`, one layer for the flag of each pass and one for the funds of its
child.

### An obligation that the thread hands over and then waits for

A thread that creates an obligation at `ℓ`, forks its owner and waits for it has its funds at a
layer `L` above `ℓ`. It funds the obligation below `ℓ` with `Budget.gas_part` until the fork, and
its own funds stay at `L` for the wait. `FlagFork.Budgeted.main_spec` takes
`(ℓ L : Layer) (h₀ : 0 < ℓ) (h : ℓ < L)`.

The same holds for an obligation that a callee returns, such as the obligation to release a
lock: the caller funds it below its layer while it holds it.

### A loop that is paid by a new obligation on each pass

A pass that receives a new obligation `k` with `Obl.fuel k ℓ 1` at a layer above the funds has
all the fuel it needs: `Budget.gas_adopt` gives the gas of `{k}` of size `ℵ`, and
`Budget.seed_unit` or `Budget.fund_adopt` gives a unit. The loop is then a coinduction
(`lwp_coind`), as in the original.

A thread whose only obligation is renewed on each pass has its funds at the layer of that
obligation. `TaskQueue.Budgeted.worker_spec` is the model: the worker holds
`Budget.unit {g} ℓ workerDepth` for its inbox `g`, at the inbox's layer `ℓ`, and asks the callee
that renews the inbox for the cost of the next pass on the new one, `.call workerDepth` next to
the gas for the steps that are left. The depth `workerDepth` is not self-referential, since the
cost is an argument of the callee's specification.

### A callee whose depth is a parameter

A function that runs code it is given, such as a task of the depth `d`, cannot take the unit of
that call from its gas: `gas_unit` gives the depths below the gas's own, and `d` is arbitrary.
Its specification asks a second unit, `Budget.unit G ℓ d`, at the layer where the code is known
to run or above it. An obligation that joins the bill before the call brings `.call d` in its
cost, and `Budget.unit_mono` and `Budget.unit_insert` make the unit of the whole bill.
`TaskQueue.Budgeted.runTask_spec` is the model; the queue `isTaskQueue r ql γ ℓ d` carries the
depth `d` of its tasks and the rank `r` at which it stores them. It stores a task as the floor at
`r` of its judgment in a family `X`, `Task.Budgeted.taskAt X Lt d f a K`, which asks the unit of
its depth with the thread's bill and names no measure (`Task.Budgeted.isTask`;
`docs/program-logic.md`, §2.3), and its tasks are client code against the specification of its
`putTask` (`TaskQueue.Budgeted.putSpec`, `TaskQueue.Budgeted.taskQ`). The handoff stores its task
as its runs, claims with the same unit known at the task rank `rt` (`Task.Budgeted.isKnownTask`,
`Lantana/Budget/HeapLang/Examples/TaskClaims.lean`; `docs/program-logic.md`, §2.5).

### Fuel that is stored for later

A resource or an invariant that stores fuel for another thread, or for a later pass, stores one
unit of fuel at the layer of an obligation, `Obl.fuel k ℓ 1`, or a unit `Budget.unit G L d` of
the depth of the code that will run. It stores no measure parameter. Where a ghost-state type has
a measure component that cannot be removed without changing the original file, the budgeted
version stores the measure `1` there.

An invariant that stores fuel for a number of moves stores a paid cost of that many steps,
`Budget.paid B ℓ (.steps n)`: the move of an obligation to a new parent costs one unit of fuel,
as a step does. `Budget.paid_steps_add` splits the count, `Budget.paid_steps_one` reads one step
as the seed that `Obl.move_obl_set` takes, and `Budget.seed_paid` makes the count from a seed of
a layer above. `Queue.Budgeted.queueInv` is the model: the obligations of the element at the
position `n` hold `.steps (n + 1)`, one move for each element ahead and one out of the queue.

### What has no budgeted version

`Lib`, `Cameras` and `World` have no fuel. `NonstrictMove` is a negative result about raw fuel,
and `Paradox` states a rule for a step that pays no fuel; they stay as they are. The routes of
the reentrant client of the task queue through stored claims (`QueueEnvelope`, `QueueClaims`,
`QueueClient`, `QueueClaimsClient`, `QueueProviders`; `docs/program-logic.md`, §2.6) name
measures and have no budgeted version; the budgeted `TaskQueueClient` is the route by client
code.

### When the framework lacks a rule

A budgeted example that needs a rule which the framework lacks states the rule in general form
at the top of its file, in the namespace `Lantana.Budget` when it is generic in the language and
in `Lantana.HeapLang` otherwise. The integrator moves it into `Core/` or `HeapLang/`. A budgeted
example never falls back to a measure in a specification.

## 9. Where the parts live, and the budgeted examples

The entry of the budget tree is `Lantana/Budget.lean`. The tree spans the two languages, so the
entry sits above both and no module of the library but the root `Lantana.lean` imports it
(`scripts/check-imports.sh`). `Lantana/Budget/Core/` is generic in the language: it imports the
layers up to `Trace` and no language, which `scripts/check-imports.sh` checks as the layer
`Budget.Core`. Its definitions and rules are stated over the interface of the logic
(`docs/interface.md`, §1); the rank instances of its assertions are in
`Lantana/Budget/Core/Ranks.lean`, which `Lantana/Budget/Core.lean` does not import and the entry
does (`docs/interface.md`, §3). `Lantana/Budget/HeapLang/` belongs to HeapLang: the size, the
tactics, and the budgeted examples behind `Lantana/Budget/HeapLang/Examples.lean`.
`Lantana/Budget/ToyMach/` belongs to ToyMach: the machine's rules with paid costs, over the
interface of the logic, and the verified system with units, a development at one world, in
`Lantana/Budget/ToyMach/System/` (§10).

The examples that name a measure have a budgeted version, but for those of §8, "What has no
budgeted version". The libraries are `Flag`, `FlagSpec`, `FlagStable`, `Handoff`, `ExtendedInt`,
`Nondet`, `TicketLock`, `TicketLockMono`, `TicketLock2`, `TicketLock2Iface`, `Queue`, `Task`,
`TaskClaims` and `TaskQueue`. The clients are `FlagClient`, `FlagFork`, `Coin`, `CertDischarge`,
`FlagStableClient`, `HandoffClient`, `HandoffFlagStableClient`, `TicketLock2Client`,
`TicketLock2IfaceClient`, `TicketLock2IfaceContended`, `TaskQueueClient` and
`TaskQueueFlagStableClient`; each proves the adequacy theorems of its original again.
`FlagStableClient`, `HandoffFlagStableClient` and `TaskQueueFlagStableClient` are the clients
`FlagClient`, `HandoffClient` and `TaskQueueClient` at the stable flag (§8).

Proved: no budgeted example has a `sorry` or an axiom (`scripts/Axioms.lean` checks every
declaration of the library), and no specification of one names a measure.

A measure is written in two places inside the budgeted examples. `TicketLock2` creates one
obligation with the measure of a unit (§8). `TicketLock`, and `TicketLockMono` with it, keep the
measure component of the ghost state of a ticket (`TicketLock.TicketInfo`), where they store `1`.

## 10. ToyMach: the budget on a machine

ToyMach's four threads are proved again with units, and the toy's theorem follows from those
proofs (`Budgeted.toy_theorem`, `Lantana/Budget/ToyMach/System/Liveness.lean`). No
specification of a thread names a measure, fuel of an obligation or the package of a witness.
The budgeted ToyMach is `Lantana/Budget/ToyMach/`, in the namespace `Lantana.ToyMach.Budgeted`.
Like ToyMach, it has two parts: the machine's rules with paid costs are stated over the
interface of the logic (`Lantana/Budget/ToyMach/Rules.lean`), and the proofs of the threads and
the theorem are a development at one world (`Lantana/Budget/ToyMach/System/`,
`docs/interface.md`, §4), at `IProp GF` with the contents stored at their ranks; the theorem is
at the closed world `ToyGF` of the tower. ToyMach is described in `docs/toymach.md`; its §6 says
who pays for a step.

Two things differ from HeapLang. A step that the caller pays is the boundary of an instruction,
which costs more than one unit of fuel. And the code that is left is ranked by a label, where
HeapLang has the size of an expression. The core is used as it is.

### An instruction is a cost

A hart's instruction ends at a `jump`, its boundary, and the caller pays the boundary with a
large unit `hartLarge` of each obligation of the bill (`docs/toymach.md`, §6). The budgeted rules
write that payment as a cost (`Lantana/Budget/ToyMach/Rules.lean`).

    def instructionCost : Budget.Cost := .seq (.loop (.wait (.steps 1))) (.wait (.steps 1))
    theorem instructionCost_below (d : Depth) : instructionCost.Below d
    theorem paid_instructionCost :
        Budget.paid (PROP := PROP) B L instructionCost ⊢ |==> Obl.fuels B hartLarge

Proved: `hartLarge ≤ instructionCost.measure` (`hartLarge_le_instructionCost`); the two measures
differ in the order of one sum. `instructionCost` has no call, so a unit of any depth pays it, and
so does the gas of any block. The boundary has two forms.

    theorem wpHartAt_jump_paid {l : Label} :
        Budget.paid B L instructionCost ⊢@{PROP} wpHartAt γs g h i c B (code l) gh gh -∗
          wpHartAt γs g h i c B (.jump l) rh gh
    theorem wpHartAt_jump_gas {l : Label} {μ : Measure} (hl : (boundaries l : Measure) < μ) :
        Budget.gas B L d μ ⊢@{PROP}
          (Budget.gas B L d (boundaries l) -∗ wpHartAt γs g h i c B (code l) gh gh) -∗
          wpHartAt γs g h i c B (.jump l) rh gh

Both conclude at the coinduction hypotheses `⟨rh, gh⟩` and ask for the code at `l` at
`⟨gh, gh⟩`, as ToyMach's own rules do (`docs/toymach.md`, §3.2), so that a loop of a hart may
use its coinduction hypothesis after a boundary.

A step of the device that does not land below costs `ℵ`. The device's three rules take
`Budget.paid B L .large` for it (`wpDevAt_top_wit_acc`, `wpDevAt_pop_acc`,
`wpDevAt_pop_acc_mupd`).

### The rank of a label

The rank of a label counts the boundaries from its code to the end of its block
(`Budgeted.boundaries`, `Lantana/Budget/ToyMach/Rules.lean`).

    def boundaries : Label → Nat
      | .send1 => 3
      | .send2 => 2
      | .storeFlag => 1
      | .stop => 0
      | .spinAgain => 4
      | .spin => 3
      | .spinLoad => 2
      | .spinExit => 1

A jump inside a block lowers the rank, so the gas of the block pays it. `rank_lt` proves the
comparison that `wpHartAt_jump_gas` asks. The tactic `gas_jump HG` applies the rule to the gas
`HG` and unfolds the code at the label. The primary's three boundaries are three lines
`gas_jump HG` (`primary_spec`, `Lantana/Budget/ToyMach/System/Harts.lean`).

The jump back of the spin loop raises the rank from 2 to 4. `rank_lt` refuses it with "rank_lt:
the rank of the label is not below the rank of the gas: a wait or a unit has to pay for this
boundary". A wait pays it, as the next part says.

`gas_jump` unfolds `code` in the whole goal, hypotheses included. A jump to a lemma that is
stated at `code l` applies the rule `wpHartAt_jump_gas` by hand and keeps the code folded.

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

    imod Budget.pay (.seq instructionCost (.seq (.call flagWaitDepth) (.call exitDepth)))
      ⟨instructionCost_below _, by depth_lt, by depth_lt⟩ $$ HU with HU

### A wait in a block

The secondary's loop is: `spin`, reserve; `spinLoad`, load, and leave when the load reads 1;
`spinAgain`, release and jump to `spin`. A wait enters with `Budget.enter_wait_gas` (§6). The gas
pays the boundary in front of the first load, and each pass of the wait has a gas of its own.

A pass starts where the credit arrives, which is the load. Its gas starts at `ℵ` and pays the
three boundaries of a lap in the order of their ranks: `spinAgain`, `spin`, `spinLoad`. So the
statement `Q` of the wait is the hart at `code .spinLoad` (`spin_wait_inv`,
`Lantana/Budget/ToyMach/System/Wait.lean`).

    imod Budget.enter_wait_gas $$ HU with ⟨HG, HW⟩
    imod Budget.gas_fair_ind kw α
      iprop(∀ c' : Idx → Nat, ⌜c' (.visible i 1) = e⌝ -∗
        (∀ c'', wpHartAt γs g .secondary i c'' B (.jump .spinExit) gh gh) -∗
        wpHartAt γs g .secondary i c' B (code .spinLoad) gh gh) $$ HW Hfu [] with HQ

The step of the induction is persistent, so what a pass changes or uses up is an argument of
`Q`. A load changes the thread's counts: `Q` quantifies them and keeps the equation on the
witness's count. The hart at the exit of the loop is not persistent: `Q` takes it. `Q` is at
`⟨gh, gh⟩`, since a pass comes to the load after the steps of the reserve and the boundary.

`spin_wait_inv` opens the invariant `inv N I` that bounds the stores at each load, for a content
`I` of any rank (`[HasRank I s]`); `spin_wait_flagStored` gives it the content `storeContent` of
the invariant on the flag.

`spin_wait_flagStored` waits on the primary's promise with `Budget.gas_wait_ind k₁ (h : 0 < L)`.
The pass that finds the promise discharged pays the way back to `spin` and then takes the unit
of `spinDepth` from its gas, for the wait `spin_wait_inv`. That call is the last use of the gas,
and it names the size that is left:
`Budget.gas_call (μ' := ((0 : Nat) : Measure)) (d' := spinDepth) (by rank_lt) …`. This `0` is the
one measure that a proof of the budgeted ToyMach writes.

The device waits at its loop head for a grant of `arm i`. Each attempt costs `ℵ`, so its wait is
`Budget.paid_fair_ind` on the cost `.wait .large`, and `Q` needs no counts, because a refused
attempt keeps them (`dev_top_wit`, `Lantana/Budget/ToyMach/System/Device.lean`). `Q` takes the
first coinduction hypothesis as an argument, `∀ rh', … -∗ wpDevAt γs g i c B .top rh' gh`: the
first attempt concludes at `rh`, and each later one, after the step of a refused attempt, at
`gh`.

### A promise carries a unit

A thread of an era holds a promise in the era's crash registry, and the promise is the one
obligation of its bill. `Budgeted.eraPromise γr g j k t d` is the original's promise at the
reserve `d.unit`, a unit of `d` at the promise's layer
(`Lantana/Budget/ToyMach/System/EraRegistry.lean`); a proof that pays from the unit turns
`Obl.fuel k ℓ d.unit` into `Budget.unit {k} ℓ d` (`Budget.unit_singleton`). The thread is funded at the layer of its own
promise, as in §8, "An obligation that is funded at its own layer". The secondary's funds are at
the layer 1, and it waits on the primary's promise at the layer 0.

`eraPromise_create t d` makes a promise with a unit of any depth. The device discharges its
promise at each pop and makes the next one with a unit of `deviceDepth`, as the worker of
`TaskQueue` does in §8. Its loop is the original's, `ToyMach.dev_loop_of_round`, which is proved
for any round, at the round `dev_round` that pays the wait at the loop head and the pop from the
unit (`dev_loop`). The power thread is the original's, `ToyMach.power_spec_of_threads`, which is
proved from any specifications of the three threads at the reserves of their promises, at the
specifications with units; the power-on hands the three threads their first promises with the
depths `primaryDepth`, `secondaryDepth` and `deviceDepth` (`power_spec`,
`Lantana/Budget/ToyMach/System/Programs.lean`).

The statement of the secondary changes in one word.

    -- Lantana/ToyMach/System/Harts.lean
    eraPromise γr g (3 * g + 2) k₂ .secHalts secondaryReserve -∗
      wpHartAt γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg rh gh
    -- Lantana/Budget/ToyMach/System/Harts.lean
    eraPromise γr g (3 * g + 2) k₂ .secHalts secondaryDepth -∗
      wpHartAt γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg rh gh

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
| `wpHartAt_jump` (`RulesAt.lean`) | `Obl.fuels B hartLarge` | `wpHartAt_jump_paid`, `wpHartAt_jump_gas` (`Rules.lean`) |
| `wpDevAt_top_wit_acc`, `wpDevAt_pop_acc`, `wpDevAt_pop_acc_mupd` (`RulesAt.lean`) | `Obl.fuels B ℵ` | the same names (`Rules.lean`) |
| `billIs_insert_new ℓ μ` (`BaseLemmas.lean`) | the reserve `μ` of a new obligation | `Budgeted.billIs_insert_new ℓ κ` (`Rules.lean`) |
| `eraPromise`, `eraPromise_create`, `eraRegistry_start`, `wpPower_on_era` (`System/EraRegistry.lean`) | the reserves `μ` and `μ₁ μ₂ μ₃` | the same names, with depths (`System/EraRegistry.lean`); `eraPromise` is the original at `d.unit`, and `eraRegistry_start` and `wpPower_on_era` are the originals at the units |
| `spin_exit` (`System/Wait.lean`) | `lapFuels B 2` | `spin_exit`, with a unit of `exitDepth` (`System/Wait.lean`) |
| `spin_wait_inv`, `spin_wait_exit`, `spin_wait` (`System/Wait.lean`) | a package `P : OblMap (Layer × Measure)`, a premise that `P` pays `lapFuels B 3`, and `Obl.fuels B hartLarge` | the same names, with a unit of `spinDepth` and the empty package (`System/Wait.lean`) |
| `spin_wait_obl` (`System/Wait.lean`) | `lapPackage {k} ℓ 3`, `Obl.fuels {k} hartLarge` | `spin_wait_exit` at the bill `{k}`; the rule is general in the bill |
| `Obl.fuels_singleton_of_package` (`Lantana/ProgramLogic/OblPredicates.lean`), used by `dev_top_wit` | a package | none; no package is left |
| `primaryReserve`, `primaryPromise`, `storeInv_alloc`, `primary_spec` (`System/Harts.lean`) | the reserve `lapMeasure 3` | `primaryDepth` and the same names (`System/Harts.lean`); `primaryPromise` is the original at `d.unit` |
| `secondaryReserve`, `spin_wait_flagStored`, `secondary_spec` (`System/Harts.lean`) | a reserve of four terms; `Wit.fuels k₁ 0 α (lapPackage {k₂} 1 3)`, `lapFuels {k₂} 3`, `Obl.fuel k₂ 1 (lapMeasure 3 * ▽)` | `secondaryDepth`, `flagWaitDepth` and the same names (`System/Harts.lean`) |
| `deviceReserve`, `dev_top_wit`, `dev_round`, `dev_loop`, `dev_spec_era` (`System/Device.lean`) | the reserve `ℵ + ℵ * ▽`, a package `(0, ℵ)`, `Obl.fuels {k} ℵ` | `deviceDepth`, `topDepth` and the same names (`System/Device.lean`); `dev_loop` is `ToyMach.dev_loop_of_round` at the rounds of `dev_round` |
| `fuel_deviceReserve` (`System/Device.lean`) | a split of the reserve | none; `Budget.pay` splits a unit |
| `power_spec`, `toy_start` (`System/Programs.lean`) | no measure in the statements; `power_spec` is `power_spec_of_threads` at the three reserves | the same names (`System/Programs.lean`): `power_spec_of_threads` at the units of the three depths, and `toy_start_of_power` |
| `lapFuels`, `lapMeasure`, `lapPackage` and their nine lemmas (`RulesAt.lean`) | the fuel of a lap, counted by hand | none; the gas of the core takes their place (`Budget.enter_wait_gas`, `Budget.gas_wait_ind`, `Budget.gas_fair_ind`) |
| `wpHartAt_lift_moves`, `wpDevAt_lift_moves`, `wpHartAt_lift` (`BaseLemmas.lean`, `RulesAt.lean`) | the payment of a step, `Obl.fuels B hartLarge` or `Obl.fuels B ℵ` unless the step lands below | none; the rules of `RulesAt.lean` are proved from them, and no proof about a thread applies them |
| `hartUnit`, `hartLarge`, `Covers`, `hartPackage_fill`, `hartPackage_release`, `hartPackage_refill`, `fuels_hartUnit_mul_of_below`, `fuels_hartUnit_mul_of_hartLarge`, `fuels_hartUnit_mul_step` (`Ledger.lean`) | the ledger's entry of a hart | none; they are the ledger's side, and `paid_instructionCost` is where the budgeted rules meet `hartLarge` (`Rules.lean`) |

`toy_theorem`, `toy_theorem_of_strongFair` and `toy_corollary` name no measure. They are proved
again from the start of the proofs with units (`Budgeted.toy_start`), with the statements of the
originals. `Budgeted.toy_start` is the premise of `toy_adequacy` as `ToyMach.toy_start` is
(`docs/toymach.md`, §4.2), and both are `ToyMach.toy_start_of_power` at a power thread: it
allocates the global formula and hands it over as a resource with its rank, at which it
guarantees its reading, and it hands over no fuel. `Budgeted.toy_theorem` applies
`toy_adequacy` to it at the closed world `ToyGF`.

    theorem toy_start :
        ⊢@{IProp GF} powerVar 0 false -∗ eventsVar [] -∗
          |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ □ₜ toySpec) ∗ P.1 ∗
            (P.1 -∗ |={⊤}=>m wpPower 0)

Proved: the budgeted ToyMach has no `sorry` and no axiom (`scripts/Axioms.lean`).
`LantanaTest/ToyMach/Budget.lean` has the boundaries of a block from one unit, the jump back that
`rank_lt` refuses, a boundary at the empty bill, obligations made with a unit, the device's loop
head and the secondary's wait at a bill of one obligation, the device and the two harts from the
power-on with units of their depths, a promise with a unit read in the era's registry, and the
power thread's loop with units of any depths.

### What stays by hand

The rules of `Lantana/ToyMach/RulesAt.lean` ask raw fuel, `Obl.fuels B hartLarge` and
`Obl.fuels B ℵ`. They are the machine's own rules, as `lwp_load` asks `Obl.fuels G 1` in
HeapLang, and the rules of this section wrap them. Three statements of `Rules.lean` name a
measure for that reason: `paid_instructionCost` and `hartLarge_le_instructionCost` name
`hartLarge`, and `wpHartAt_jump_gas` takes the size of a gas, as `Budget.gas_pay` does.

A wait on a fairness witness holds `Fair.fuels kw α ∅`: the witness's budget `α` and the empty
package, as the core's `Budget.paid_fair_ind` asks.

One proof writes a measure: the `0` of the last call of a gas, in `spin_wait_flagStored`. No
statement names fuel of an obligation: `dev_round` takes a unit of `deviceDepth`, and `dev_loop`
gives `ToyMach.dev_loop_of_round` the round in the form it takes, from `Obl.fuel k 0
deviceDepth.unit` (`Budget.unit_singleton`).

The rank of a label is written by hand. A wrong rank cannot make a proof unsound: it makes
`rank_lt` fail at a boundary that the block does have fuel for.

The loops of the device and of the power thread and the start are not repeated: the originals
are proved for any round and any reserves, and the proofs with units instantiate them.
`storeInv_alloc` and `spin_wait_exit` repeat the proofs of the originals but for a few lines.

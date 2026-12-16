# Open questions on the budget framework

Each question below is open with the owner, unless it says that it is answered. For each one the
note says what the work does in the meantime, so that no question blocks the port. The framework
is described in `docs/budget.md`.

## Questions about the design

### 1. Is one size enough as the rank of straight code?

The gas tactics keep the size of the thread's code below the size of the gas (`docs/budget.md`,
§7). A step that makes the code larger is refused. A closure that is bound by `let` and applied
later is such a step when the proof runs its body itself, because the substitution copies the
body to each place where it is applied.

In the meantime the port gives such a closure a specification of its own, or a fresh gas.
Judgment: this is the right default, since a closure that is applied more than once is a function
in all but name. The alternative is a size that reads `let`-bound closures from an environment.

### 2. Should a value that is a Lean variable count nothing?

`Exp.size` cannot see the body of a function that the thread is given or reads from the heap. The
tactics count such a value as the unit value (`closeCode` in
`Lantana/Budget/HeapLang/ProofMode.lean`), so that a call of it by its specification passes the
size check. Soundness does not depend on this choice, because the tactics prove only a comparison
of two measures.

Judgment: keep it. The other choice is a user obligation at each such call, which was the earlier
decision for code of unknown size; the present choice makes that obligation unnecessary in the
cases met so far.

### 3. May a machine lower the depth at a jump out of a block?

This question is carried over from `docs/history/lantana/fuel-clocks.md`. On the machine, a forward branch is
paid by the gas of addresses. A jump back or out of a block is not. Either such a jump lowers the
depth, or every loop gets a clock. The HeapLang port does not depend on the answer.

ToyMach has a label for each instruction, and each instruction ends at a jump that the caller
pays (`Lantana/ToyMach/Lang.lean:34`; questions 17 and 19). So the ToyMach port met this
question at every boundary.

Proved: a boundary inside a block is paid by a gas that is ranked by the label (`rank`,
`wpHartAt_jump_gas`: `Lantana/Budget/ToyMach/Rules.lean:63`,
`:96`). The jump back of the spin loop
raises the rank, and `rank_lt` refuses it. A pass of a wait pays it, since each pass starts with
the gas at `ℵ` (`spin_wait_inv`, `Lantana/Budget/ToyMach/Ranks/Wait.lean:57`). No rule
lowers a depth, and no loop got a clock.

Still open: a counting loop, and a call that returns. ToyMach's code has neither. Question 24 is
the part of a call that the port met.

### 4. Are funds at plain layers right, or should wait levels come back?

The first version of the framework had wait levels: a level `w` put the funds at the layer
`2 * w + 1` and the obligations of the level at `2 * w + 2`. A specification took a wait level,
and a client never chose a layer for its funds.

The port of `TicketLock2` did not fit: its tickets are at consecutive layers, and no fund layer
of the grid lies between two of them. The port needed three rules that bypassed the grid.

The framework now has no wait levels. Funds are fuel at a layer `L`, and a specification takes
`L` (`docs/budget.md`, §2). A wait asks `ℓ < L`, and fuel at `ℓ` pays funds at `L` when `L < ℓ`.

Judgment: keep the plain layers. The statements follow the originals, which already take layers,
and one concept is gone. The cost is that a client picks numerals with gaps (`FlagClient`: funds
at `0` and `2`, obligations at `1` and `3`), and that a recursion through a fork uses two layers
for each pass (`Nondet`).

`TaskQueueClient` shows the cost at its largest. The queue's lock is at `1`, the funds of a task
at `2`, the queue at `3`, the flag at `6` and the funds of `main` at `7`. The flag is three
layers above the queue for this reason: `enqueue` asks a seed of the obligations that move with
the element two layers above the queue (`Queue.Budgeted.enqueue_spec`), and the flag's own seed,
one layer higher, pays one such seed for each task.

### 5. Is a bill paid in parts the right answer to an obligation below the funds?

A thread with funds at `L` may carry, for a while, an obligation at a layer `ℓ < L`: one that it
created and hands to a forked thread, or one that a callee returned, such as the obligation to
release a lock. Fuel at `L` cannot be fuel of that obligation.

The first version moved the whole gas of the thread below `ℓ` and kept apart a unit for each
later call that had to wait at `L`. That was three rules at each such place, and the gas could
not move up again.

The framework now pays a bill in parts (`docs/budget.md`, §7). The new obligation gets its own
gas below `ℓ` (`Budget.gas_part`), the gas of the rest of the bill stays at `L`, and the gas
tactics take from both. A call takes its unit at the lower layer (`gas_unit HB : d at L'`).

Judgment: keep it. Two points are open. The tactics find the parts from the way the bill is
written (`S.insert k`, `S ∪ T`, `S.erase k`, `S \ K`); a bill in another form needs a rewrite
first. The alternative is one gas assertion with a layer for each obligation, which was not
tried.

### 6. Does a callee return a new obligation with a seed, or with a unit of a depth that the caller chooses?

The original `TicketLock.acquire_spec` takes a measure from the caller and returns the obligation
to release the lock with fuel of that measure, at the lock's layer. The caller pays its critical
section from it.

The port returns one unit of fuel, `Obl.fuel κu ℓ 1`, as every specification that creates an
obligation does. The caller funds `κu` below `ℓ` with `Budget.gas_part`. The lock's layer `ℓ`
therefore has a layer below it; the original `Queue` has its lock at the layer `0`, and the port
moves it up.

The alternative keeps the original's shape: `acquire_spec` takes a depth `d` and returns
`Budget.unit {κu} ℓ d`. The lock may then be at the layer `0`, and each such specification gets
one more parameter.

Judgment: the seed, because it is one convention for every new obligation.

One specification takes more. `Queue.Budgeted.dequeue_spec` takes a cost `κ` from its caller and
returns each new obligation `k` with the seed and with `Budget.paid {k} ℓ κ`. Its caller
`TaskQueue.runTask` uses the new inbox for its own steps and for the task, and then hands it to
the worker, who pays the next pass from it. One seed cannot pay both. This is the original's
parameter `m : Measure`, written as a cost.

Judgment: a seed alone where the caller only uses the obligation or only hands it on, and a cost
besides where it does both. `Budget.new_paid` has this shape, so the callee passes on what the
rule gives.

### 7. Is a cost of `n` steps the right form for fuel that pays `n` moves?

The invariant of `Queue` stores, for the element at the position `n`, fuel for `n + 1` moves of
its obligations to a new parent. The original writes the measure `((n + 1 : Nat) : Measure)`. The
port writes `Budget.paid B ℓ.succ (.steps (n + 1))`, with the rules `Budget.paid_steps_add` and
`Budget.paid_steps_one`; the latter reads one step as a seed, which is what a move takes.

Judgment: keep it. A move costs one unit of fuel, as a step does, and no measure is written. The
alternative is a cost constructor of its own for moves, which would have the same measure.

## Questions about names and places

### 8. Are the names `Budget`, `Budget.unit`, `Budget.paid`, `Budget.seed`, `Budget.gas_part`, `Budget.new_paid` and `Depth.inner` acceptable?

`Budget.unit G L d` is what a specification asks; `Budget.paid G L κ` is a cost that the proof
has paid for; `Budget.seed G ℓ` is what new obligations carry; `Budget.gas_part` gives a new
obligation its own gas; `Budget.new_paid` creates an obligation with a cost paid at its own
layer; `Depth.inner ds` is the depth of the gas of a function that calls `ds`. They are working
names.

### 9. Does the order on measures move to `Lantana/Algebra/Measure.lean`?

`Lantana/Budget/Core/Measure.lean` adds `<` and `≤` on `Measure` and thirteen lemmas. They do
not mention budgets. Judgment: move them to the algebra layer when the branch is merged.

### 10. Is the child namespace `Budgeted` the right home for a ported example?

The port of `Lantana.HeapLang.Examples.Foo` declares its theorems in
`Lantana.HeapLang.Examples.Foo.Budgeted`, under the names of the originals. The naming lint flags
two public theorems with one statement; the end-to-end theorems of a port restate the originals,
so the lint gets one documented exception for the component `Budgeted`.

### 11. Do the original examples retire now that every port is in?

The ports are in (`docs/budget.md`, §9). They import the originals for the programs, the
invariants and the guarantees. If the
originals retire, those declarations move into the ports and the directory
`Lantana/Budget/HeapLang/Examples/` replaces `Lantana/HeapLang/Examples/`. Until the owner
decides, both stand.

### 12. Does `docs/budget.md` replace the two study notes?

`docs/history/lantana/fuel-modularity.md` and `docs/history/lantana/fuel-clocks.md` record how the design was reached.
`docs/budget.md` describes what is in the library. Judgment: keep the study notes until the merge
and then retire them, with the comparisons that are still of interest moved to `docs/budget.md`.

## Questions about scope

### 13. Are the two negative results ported?

`NonstrictMove` and `Paradox` are about raw fuel when a rule is weakened: a move below an
obligation of the same layer, and a step that pays no fuel. They are stated with `Obl.fuel` on
purpose and have no specification that names a measure. They are not ported. In this model only
`NonstrictMove` is a negative result, and the question is about it alone: no theorem of
`Paradox` assumes its rule, since a loop by the rule would need the coinduction hypothesis after
a step whose continuation is a plain `lWP` (`Lantana/HeapLang/Examples/Paradox.lean`).

### 14. May a ghost-state type keep a measure component that is always `1`?

`TicketLock.TicketInfo` is `Option (OblId × Layer × Measure)`, and `World` depends on it. The
port keeps the type and stores the measure `1`; `nextOwner` quantifies the component, and no
fuel refers to it. Removing the component changes the original files, which waits for the answer
to question 11.

### 15. Is the ToyMach part moved into the library now?

Answered on 2026-12-05: yes. The owner asked for ToyMach's results to be ported under
`Lantana/Budget/ToyMach/`, in a session of its own; `scripts/check-imports.sh` already expects
the directory. The machine rules of the study, `docs/history/lantana/fuel-study/proto/BudgetMach.lean`, are
written against the wait levels of the prototype, so they serve as ideas and not as code.

Done: the port is `Lantana/Budget/ToyMach/` (`docs/budget.md`, §10).

### 16. Does a rule that no port uses stay when it completes a family?

The core has rules on the set of a bill and on its layer for `fund`, `unit`, `paid`, `seed` and
`gas`. The families differ. Only `unit` and `gas` have a rule for an erasure and for a
difference. `seed` has `seed_singleton`, `seed_pair` and `seed_union` only. `gas` has no rule
for the empty bill, a singleton or an insertion.

No port uses eight of the rules: `paid_union`, `paid_insert`, `paid_layer_mono`, `seed_union`,
`gas_union`, `gas_erase`, `gas_diff` and `gas_layer_mono`. The entry `enter_loop` and its rule
`unit_clock` are unused as well: the two ports with a clock, `TicketLock` and `TicketLockMono`,
start it with `Budget.paid_loop` from a cost that they declared. `unit_fuels` has no use
either. The ToyMach port uses none of these rules.

Rules of earlier ways to pay a bill, which no port uses, are removed: `unit_split`, `unit_lower`,
`fund_lower`, `gas_insert` and `gas_insert_unit`.

Judgment: the rules that exist stay, since a reader expects `paid_union` next to `unit_union`.
The other choices are to complete the families or to keep only what a port uses.

## Questions about the ToyMach port

The port is done: ToyMach pays as MachCSL does, and its four threads are proved again with units
(`docs/budget.md`, §10). The owner set its principle on 2026-12-05: ToyMach exists as a probe
for MachCSL, whatever is done with ToyMach is something to try in MachCSL too, and where ToyMach
diverges from MachCSL it is brought back in line. Questions 17 to 21 were asked before the port,
and each says what the port did. Questions 22 to 27 came up in the port.
`docs/history/lantana/budget-machcsl.md` lists each budgeted rule of ToyMach with the declaration of MachCSL
that it would replace. MachCSL on Lantana is the overlay `toy/` of the xv6 tree, and a path
below that starts with `toy/` is in that tree.

### 17. Does ToyMach's ledger keep paying the instructions that move on?

Answered on 2026-12-05 by the principle above: no. In MachCSL the caller pays every instruction,
so ToyMach's caller does too. ToyMach's own files changed for it before anything was ported.

The two ledgers have the same rule. A hart's entry holds fuel at the rank of its program. A step
to a program below is paid by the entry, and any other step costs the caller a large unit of each
obligation of the bill (`hartRank_step`, `Lantana/ToyMach/Resources.lean:1111`;
`hartRank_step`, `toy/MachCSL/Ledger.lean:721`).

What differed was the program. A ToyMach hart holds the rest of its whole program, so every
instruction but a jump lands below. A MachCSL hart holds the Sail term of one cycle, and the
restart at the end of the cycle does not land below. So each instruction costs the caller
`Obl.fuels B hartLarge` (`wpLoopIn_restart_any`, `toy/MachCSL/WpAt.lean:88`),
and a proof counts instructions (`lapMeasure`, `toy/MachCSL/WpAt.lean:611`). ToyMach's
code now has a jump after each instruction (question 19), so a proof on ToyMach counts
instructions as well (`lapMeasure`, `Lantana/ToyMach/RulesAt.lean:783`).

Two more payments were brought in line. ToyMach's ledger holds the witness of a hart's progress
and pays a blocked store, as MachCSL's does (`hartFair`, `Lantana/ToyMach/Resources.lean:909`
and `toy/MachCSL/Ledger.lean:308`; `wpHartAt_store_acc`,
`Lantana/ToyMach/RulesAt.lean:403`). The entry of a device holds fuel at the
rank of the device's program (`ledgerEntry`, `Lantana/ToyMach/Resources.lean:1217`),
and a step of the device that does not land below costs the caller `ℵ` of each obligation.

Two details still differ. ToyMach's ledger pays every step of a store, not only a blocked one; a
store that moves on lands below anyway. And ToyMach's device keeps all of its counts, where
every thread of MachCSL holds the counts of `thOwns` (`toy/MachCSL/Ledger.lean:284`).

### 18. Do ToyMach's promises keep their layers?

`eraSpec` puts the primary's and the device's promises at the layer `0` and the secondary's at
`1` (`Lantana/ToyMach/Ranks/EraRegistry.lean:120-126`). No layer lies below `0`, and the secondary
waits for a promise at `0` while it carries its own at `1`. So no thread's funds can sit below
its promise.

The toy kernel on MachCSL has the same layers: `stores` at `0`, and `sends j` and `leaves x` at
`1` (`toy/MachToy/PrimaryPromise.lean:4-5`, `toy/MachToy/SecondaryPromise.lean:4`).

The plan funds each thread at the layer of its own promise, which is the form of
`Budget.new_paid` (`docs/budget.md`, §8, "An obligation that is funded at its own layer"). The
alternative moves the layers up in `eraSpec`.

The port did as planned. Proved: `Budgeted.eraPromise` holds `Budget.unit {k} ℓ d` at the
promise's own layer `ℓ` (`Lantana/Budget/ToyMach/Ranks/EraRegistry.lean:32`). The
secondary's funds are at the layer `1`, and it waits on the primary's promise at the layer `0`
(`spin_wait_flagStored (hL : 0 < L)`, `Lantana/Budget/ToyMach/Ranks/Harts.lean:159`).
No layer of `eraSpec` moved.

Judgment: keep the layers. MachCSL can then take the port's answer as it is, and moving the
layers in ToyMach alone would make the two differ.

### 19. Does ToyMach get its instruction boundary from its code or from its machine?

After question 17, each instruction of a ToyMach hart has to end at a step that does not land
below, so that the caller pays it. There are two ways.

The work changed the code. Each label names one instruction, and each instruction is followed by
a `jump`, which is the boundary (`Label`, `code`: `Lantana/ToyMach/Lang.lean:34`,
`:73`). The entry still pays the instruction's own step, as
MachCSL's entry pays the events inside a cycle. The machine did not change for it; `Label`,
`code`, the two programs and the proofs of the two harts did.

The alternative changes the machine. The state gets a program counter for each hart, and a hart's
expression holds one instruction, as MachCSL's holds one cycle. Then no program can run two
instructions without a boundary. The mirrors of the state, the base lemmas and every rule change.

Judgment: the code. The proofs then pay as MachCSL's proofs pay, which is what the port has to
rehearse. The machine can follow if the owner wants the type to enforce the boundary.

### 20. Is the cost of one instruction a definition of the machine, or a parameter of the core?

A step of HeapLang costs one unit of fuel, and `Cost.steps n` has the measure `n`. An instruction
of a MachCSL hart costs `hartLarge`, which is `hartUnit * ℵ + hartUnit` with
`hartUnit := 1 + 1 * ▽` (`toy/MachCSL/Ledger.lean:288-292`). The core has no cost of that name.

The core's constructors can write it. `.seq (.loop (.wait (.steps 1))) (.wait (.steps 1))` has
the measure `(1 * ▽ + 1) * ℵ + (1 * ▽ + 1)` (`Lantana/Budget/Core/Cost.lean:44-50`), and it is
below every depth (`Cost.Below`, `Cost.lean:53-59`). So a unit of any depth pays an instruction,
and the gas rules hold as they are.

The port defines the cost of an instruction once in the machine's part, with a rule that reads
it as the large units (`instr`, `paid_instr`: `Lantana/Budget/ToyMach/Rules.lean:39`,
`:56`). Proved: `hartLarge ≤ instr.measure`
(`hartLarge_le_instr`, `:45`); the two
measures differ in the order of one sum. No rule of the core changed for it. A step of the device
costs `ℵ`, which is the core's `.large`.

The alternative gives the core the cost of a step as a parameter, so that `.steps n` means `n`
steps of the language at hand. A hart and a device of one machine would then still differ.

Judgment: a definition in the machine's part, until MachCSL shows a third cost.

### 21. Which of the other differences from MachCSL does ToyMach take over?

Three differences do not change who pays, and the plan leaves them.

The first is who promises the bytes. On MachCSL the hart that stores a byte promises that it is
sent, at the layer `1`, and waits in a loop on the device's standing promise at the layer `0`
(`toy/MachToy/PrimaryWait.lean:1-19`). ToyMach's device promises the bytes, and its primary runs
straight code under one promise.

The second is the rules at a bill. ToyMach states each rule a second time at a bill
(`Lantana/ToyMach/RulesAt.lean`). MachCSL's rules for the events of a cycle hold at every bill,
and one schema at a bill wraps an instruction (`toy/MachCSL/WpAt.lean:5-18`).

The third is a thread's counts. ToyMach's rules at a bill take the exact counts. MachCSL's rules
are uniform in the counts, which are exact only in the base lemma.

MachCSL's device side is also unfinished: its own hand-back asks for a witness in the device's
entry and a scaled rank. The plan aligns ToyMach's device with what MachCSL has today.

The port took over none of the three. It shows the first one as a gap: MachCSL's primary waits
in a counting loop on two promises, and nothing of ToyMach tries that under the budget
(`docs/history/lantana/budget-machcsl.md`, §2). The device differs the other way: ToyMach's device renews a
standing promise with a unit at each pop (`dev_loop`,
`Lantana/Budget/ToyMach/Ranks/Device.lean:78`), and a device of MachCSL holds no promise.

Judgment: take the first one next. It gives ToyMach a hart whose bill has two layers and that
waits inside a loop, which is the case of the toy kernel with the largest reserve (`sReserve`,
`toy/MachToy/PrimaryPromise.lean:56-61`) and the one the budget most needs to be tried on. It
needs a `send` that can wait, so it changes ToyMach's machine. The other two change statements
and no payment, and can wait until MachCSL's own move onto Lantana shows what they cost.

### 22. Does a rule that gives its payment back keep that under the budget?

The device's loop head takes `Obl.fuels B ℵ` and gives it back when the device takes its pop arm,
because that step lands below and the entry pays it (`wpDevAt_top_wit_acc`,
`Lantana/ToyMach/RulesAt.lean:461`). The budgeted rule takes
`Budget.paid B L .large` and gives nothing back
(`Lantana/Budget/ToyMach/Rules.lean:121`). `Obl.fuels` forgets the layer of
its fuel, so what comes back is not `Budget.paid B L .large` again.

In the meantime the device pays the pop with a second `.large` of the same unit: one round costs
`.seq (.call topDepth) .large` (`Lantana/Budget/ToyMach/Ranks/Device.lean:104`). No depth and
no statement changes.

The alternative states the original rule with fuel at a layer, so that the payment comes back
as it went. That changes ToyMach's own rule, and MachCSL has no rule of this shape to follow.

Judgment: keep it. A unit pays a cost twice at no charge, and the rule that asked for the form,
the store with a witness, is gone since the ledger pays a blocked store.

### 23. Is the code at a label folded or unfolded in a statement?

`code l` does not unfold when the proof mode applies a rule. An instruction rule needs the code
unfolded, and a lemma that is stated at `code .spin` needs it folded. `gas_jump` unfolds `code`
in the goal and in the hypotheses, as the originals do with `simp only [code]`. A jump to a
lemma at a label applies `wpHartAt_jump_gas` by hand; one proof does
(`Lantana/Budget/ToyMach/Ranks/Harts.lean:193`).

The alternatives are a reducible `code`, or a second form of the tactic that keeps the code
folded.

Judgment: leave it. The question is ToyMach's alone: a hart of MachCSL fetches its instruction
from memory, and the schema takes the fetch as a premise (`wpLoopIn_m_base`,
`toy/MachCSL/WpAt.lean:126`).

### 24. Does the gas get a rule for its last call?

`Budget.gas_call (h : μ' < μ)` leaves a gas of the size `μ'`. A block of ToyMach passes the code
after it as a hypothesis, so its last call leaves no code, and the proof writes the size `0`:
`Budget.gas_call (μ' := ((0 : Nat) : Measure)) (d' := spinDepth) (by rank_lt) …`
(`Lantana/Budget/ToyMach/Ranks/Harts.lean:204`). HeapLang's `gas_unit` computes
the size from the code. This is the one measure that a proof of the port writes.

The alternative is a rule `gas G L d μ ⊢ |==> unit G L' d'` for a gas of a size above `0`.

Judgment: wait for a second use. On MachCSL a call is a `jal` in the middle of a block, and the
return is a jump out of the callee's block, which is the half of question 3 that is still open.

### 25. Should a depth be a type of its own?

A depth is a measure: `abbrev Depth := Measure` (`docs/budget.md`, §3; the owner's decision of
2026-12-04). The wrappers of the ToyMach port keep the names of the originals and take a depth
where the original takes a reserve. So `ToyMach.eraPromise γr g j k t deviceDepth` type-checks,
as a promise whose reserve is the small measure `deviceDepth`.

Inside the namespace `Budgeted` the inner name wins, so the port itself is not affected. A file
that opens both namespaces, as a test does, writes `Budgeted.` in front.

The alternatives are a structure `Depth` with a coercion to `Measure`, which changes
`Lantana/Budget/Core/Depth.lean` and the tactics `depth_lt` and `depth_le`, or other names for
the wrappers.

Judgment: keep the abbreviation. The wrong pick needs both namespaces open and an explicit
`ToyMach.` in front, and it fails at the first rule that asks a unit.

### 26. Do a machine's own rules ask a paid cost?

ToyMach's rules ask raw fuel: `wpHartAt_jump` asks `Obl.fuels B hartLarge`, and the device's
rules ask `Obl.fuels B ℵ` (`Lantana/ToyMach/RulesAt.lean:268`). The port has a
second rule for each, which asks a paid cost: five for the steps and four for the promises
(`Lantana/Budget/ToyMach/Rules.lean`, `Lantana/Budget/ToyMach/Ranks/EraRegistry.lean`). In
HeapLang the tactics hide the step rules, so the question did not come up there.

On MachCSL one schema at a bill serves every instruction (`wpLoopIn_m_base`,
`toy/MachCSL/WpAt.lean:126`). A second rule for it repeats its whole statement.

Judgment: on MachCSL state the schema with `Budget.paid B L instr` itself, which makes MachCSL's
base import `Lantana.Budget.Core`; the core imports no language, so it can. On ToyMach keep the
wrappers until question 11 says whether the originals retire.

### 27. Do ToyMach's originals stay, and are copies of their proofs acceptable until then?

Three proofs of the port are copies. `Budgeted.power_spec` is the original's proof with depths
for the three reserves and the budgeted specifications of the threads
(`Lantana/Budget/ToyMach/Ranks/Programs.lean:34`); `toy_start` and `toy_theorem` copy
theirs. The original statements fix the reserves `primaryReserve`, `secondaryReserve` and
`deviceReserve`, so they cannot be applied.

Four more proofs are the originals' but for a few lines. `dev_loop` and `dev_spec_era`
(`Lantana/Budget/ToyMach/Ranks/Device.lean:78`, `:218`) differ in three lines: the rule of the pop,
the creation of the promise and the depth. `storeInv_alloc`
(`Lantana/Budget/ToyMach/Ranks/Harts.lean:46`) differs in names only. The first lines of
`spin_wait_gen` (`Lantana/Budget/ToyMach/Ranks/Wait.lean:110`) are the original's. An original that
is general in the one thing that differs would remove each of them.

One copy is avoided: the corollary's proof is now a lemma on items 4 and 5,
`eventually_plain_of_live` (`Lantana/ToyMach/Liveness.lean:118`).

The alternative makes the original `power_spec` general in the specifications of the three
threads, so that both power threads are instances of it. MachCSL's theorem has that form: it
takes the boot hook as a hypothesis (`toyTheorem_of_bootHook`,
`toy/MachToy/Theorem.lean:193`).

If the originals retire, the section "The fuel of a lap" of `Lantana/ToyMach/RulesAt.lean` goes
with them: `lapFuels`, `lapPackage` and their rules serve only the proofs that count by hand.
Two of its rules, `lapPackage_fair_refill` and `lapPackage_fair_fill`, have no counterpart in
MachCSL; stage 1 added them for the originals' waits on a fairness witness.

Judgment: this is question 11 for ToyMach, and the answer should be the same for both. If the
originals stay, make `power_spec` general; if they retire, the copy is the proof.

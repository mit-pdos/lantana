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

This question is carried over from `docs/fuel-clocks.md`. On the machine, a forward branch is
paid by the gas of addresses. A jump back or out of a block is not. Either such a jump lowers the
depth, or every loop gets a clock. The HeapLang port does not depend on the answer.

ToyMach has one label today, and its only jumps are the secondary's entry and the jump back of
its spin loop (`Lantana/ToyMach/Lang.lean:67-74`). Once each instruction of ToyMach ends at a
boundary that the caller pays (questions 17 and 19), the port meets this question at every
boundary. A boundary inside a block is paid by a gas that is ranked by the label, and the spin's
jump back is paid by a wait.

Judgment: the port will show the gas of labels and a jump back that a wait pays. It will not
show a counting loop or a call, since ToyMach's code has neither.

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

All twenty ports are in. They import the originals for the programs, the invariants and the
guarantees. If the
originals retire, those declarations move into the ports and the directory
`Lantana/Budget/HeapLang/Examples/` replaces `Lantana/HeapLang/Examples/`. Until the owner
decides, both stand.

### 12. Does `docs/budget.md` replace the two study notes?

`docs/fuel-modularity.md` and `docs/fuel-clocks.md` record how the design was reached.
`docs/budget.md` describes what is in the library. Judgment: keep the study notes until the merge
and then retire them, with the comparisons that are still of interest moved to `docs/budget.md`.

## Questions about scope

### 13. Are the two negative results ported?

`NonstrictMove` and `Paradox` show what goes wrong with raw fuel when a rule is weakened. They
are stated with `Obl.fuel` on purpose and have no specification that names a measure. They are
not ported.

### 14. May a ghost-state type keep a measure component that is always `1`?

`TicketLock.TicketInfo` is `Option (OblId × Layer × Measure)`, and `World` depends on it. The
port keeps the type and stores the measure `1`; `nextOwner` quantifies the component, and no
fuel refers to it. Removing the component changes the original files, which waits for the answer
to question 11.

### 15. Is the ToyMach part moved into the library now?

Answered on 2026-12-05: yes. The owner asked for ToyMach's results to be ported under
`Lantana/Budget/ToyMach/`, in a session of its own; `scripts/check-imports.sh` already expects
the directory. The machine rules of the study, `scripts/fuel-study/proto/BudgetMach.lean`, are
written against the wait levels of the prototype, so they serve as ideas and not as code.

### 16. Does a rule that no port uses stay when it completes a family?

The core has the rules on the set of a bill and on its layer for each of `fund`, `unit`, `paid`,
`seed` and `gas`. No port uses eight of them: `paid_union`, `paid_insert`, `paid_layer_mono`,
`seed_union`, `gas_union`, `gas_erase`, `gas_diff` and `gas_layer_mono`. The entry `enter_loop` and its rule
`unit_clock` are unused as well: the two ports with a clock, `TicketLock` and `TicketLockMono`,
start it with `Budget.paid_loop` from a cost that they declared.

Rules of earlier ways to pay a bill, which no port uses, are removed: `unit_split`, `unit_lower`,
`fund_lower`, `gas_insert` and `gas_insert_unit`.

Judgment: the families stay whole, since a reader expects `paid_union` next to `unit_union`. The
other choice is to keep only what a port uses.

## Questions about the ToyMach port

The port has not started. The owner set its principle on 2026-12-05: ToyMach exists as a probe
for MachCSL, whatever is done with ToyMach is something to try in MachCSL too, and where ToyMach
diverges from MachCSL it is brought back in line. Each question below says what the plan is in
the meantime. MachCSL on Lantana is the overlay `toy/` of the xv6 tree, and a path below that
starts with `toy/` is in that tree.

### 17. Does ToyMach's ledger keep paying the instructions that move on?

Answered on 2026-12-05 by the principle above: no. In MachCSL the caller pays every instruction,
so ToyMach's caller will too, and ToyMach changes before anything is ported.

The two ledgers have the same rule. A hart's entry holds fuel at the rank of its program. A step
to a program below is paid by the entry, and any other step costs the caller a large unit of each
obligation of the bill (`ledgerEntry_hart_step`, `Lantana/ToyMach/Resources.lean:922`;
`hartRank_step`, `toy/MachCSL/Ledger.lean:721`).

What differs is the program. A ToyMach hart holds the rest of its whole program
(`Lantana/ToyMach/Lang.lean:48-63`), so every instruction but a jump lands below. A MachCSL hart
holds the Sail term of one cycle, and the restart at the end of the cycle does not land below. So
each instruction costs the caller `Obl.fuels B hartLarge` (`wpLoopIn_restart_any`,
`toy/MachCSL/WpAt.lean:88`), and a proof counts instructions (`lapMeasure`,
`toy/MachCSL/WpAt.lean:611`). A proof on ToyMach counts jumps.

Two more payments differ. MachCSL's ledger holds the witness of a hart's progress and pays a
blocked store (`hartFair`, `toy/MachCSL/Ledger.lean:308`); in ToyMach the caller holds the
witness and pays (`wpHartAt_store_wit_acc`, `Lantana/ToyMach/RulesAt.lean:425`). MachCSL's entry
of a device holds fuel at the rank of the device's program (`toy/MachCSL/Ledger.lean:605`);
ToyMach's holds none, and each step of the device costs the caller one unit
(`Lantana/ToyMach/Resources.lean:850`).

The plan aligns these three payments in ToyMach's own files, and then ports.

### 18. Do ToyMach's promises keep their layers?

`eraSpec` puts the primary's and the device's promises at the layer `0` and the secondary's at
`1` (`Lantana/ToyMach/EraRegistry.lean:159-165`). No layer lies below `0`, and the secondary
waits for a promise at `0` while it carries its own at `1`. So no thread's funds can sit below
its promise.

The toy kernel on MachCSL has the same layers: `stores` at `0`, and `sends j` and `leaves x` at
`1` (`toy/MachToy/PrimaryPromise.lean:4-5`, `toy/MachToy/SecondaryPromise.lean:4`).

The plan funds each thread at the layer of its own promise, which is the form of
`Budget.new_paid` (`docs/budget.md`, §8, "An obligation that is funded at its own layer"). The
alternative moves the layers up in `eraSpec`.

Judgment: keep the layers. MachCSL can then take the port's answer as it is, and moving the
layers in ToyMach alone would make the two differ.

### 19. Does ToyMach get its instruction boundary from its code or from its machine?

After question 17, each instruction of a ToyMach hart has to end at a step that does not land
below, so that the caller pays it. There are two ways.

The plan changes the code. Each label names one instruction, and each instruction is followed by
a `jump`, which is the boundary. The entry still pays the instruction's own step, as MachCSL's
entry pays the events inside a cycle. The machine, the ledger and the rules stay as they are;
`Label`, `code`, the two programs and the proofs of the two harts change.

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
and the gas rules hold as they are. The comparison of the two measures is not compiled yet.

The plan defines the cost of an instruction once in the machine's part, with a rule that reads
it as the large units. The alternative gives the core the cost of a step as a parameter, so that
`.steps n` means `n` steps of the language at hand. A hart and a device of one machine would then
still differ.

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

Judgment: take the first one next. It gives ToyMach a hart whose bill has two layers and that
waits inside a loop, which is the case of the toy kernel with the largest reserve (`sReserve`,
`toy/MachToy/PrimaryPromise.lean:56-61`) and the one the budget most needs to be tried on. It
needs a `send` that can wait, so it changes ToyMach's machine. The other two change statements
and no payment, and can wait until MachCSL's own move onto Lantana shows what they cost.

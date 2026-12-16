# What the budgeted rules of ToyMach would replace in MachCSL

ToyMach is a probe for MachCSL, so the findings of its port are for MachCSL. This note lists each
budgeted rule of ToyMach with the declaration of MachCSL that would take the same form under the
budget. The port itself is described in `docs/budget.md`, §10.

MachCSL on Lantana is the overlay `toy/` of the xv6 tree, read at its commit `e7b53f7cf`. A path
that starts with `toy/` is in that tree; nothing there uses the budget yet. Every other path is
in this repository. In the tables a bare file name such as `Rules.lean` is under
`Lantana/Budget/ToyMach/`: the rules with paid costs are in `Lantana/Budget/ToyMach/Rules.lean`,
and the proofs of the threads and the toy's theorem with units, a development at one world, are
under `Lantana/Budget/ToyMach/Ranks/`, so that the theorem is in
`Lantana/Budget/ToyMach/Ranks/Liveness.lean`.

## 1. The rules

Each row is a rule or a wrapper of the port. The third column names what it would replace.

| Budgeted rule of ToyMach | What it says | MachCSL declaration it would replace |
| --- | --- | --- |
| `instr`, `paid_instr` (`Rules.lean:39`, `:56`) | the cost of one instruction of a hart; paid, it is a large unit of each obligation of the bill | the payment `Obl.fuels B hartLarge`, with `hartLarge` (`toy/MachCSL/Ledger.lean:292`) |
| `wpHartAt_jump_paid` (`Rules.lean:85`) | a boundary takes `Budget.paid B L instr` | the boundary `wpLoopIn_restart_any` and the schema `wpLoopIn_m_base` (`toy/MachCSL/WpAt.lean:88`, `:126`) |
| `rank`, `rank_lt`, `wpHartAt_jump_gas`, `gas_jump` (`Rules.lean:63`, `:74`, `:96`, `:110`) | a boundary takes one instruction from the gas of its block, and the rank of the label says that the gas suffices | `lapFuels B n`, `lapMeasure n` and `lapFuels_of_set`, the boundaries of `n` instructions counted by hand (`toy/MachCSL/WpAt.lean:606`, `:611`, `:621`) |
| `Budget.enter_wait_gas` (`Lantana/Budget/Core/Gas.lean:167`) | a unit gives the gas of the code in front of a wait, and the wait | `bundle n`, the first lap and the package of a lap per credit (`toy/MachToy/PrimaryWait.lean:36`) |
| `Budget.gas_wait_ind`, as `spin_wait_flagStored` applies it (`Ranks/Harts.lean:159`) | each credit of a promise's witness gives the gas of a lap | `lapPackage`, `lapPackage_fill`, `lapPackage_refill` (`toy/MachCSL/WpAt.lean:617`, `:659`, `:639`) and the induction on the witness's budget in `flagP_phase1` and `wait_inner` (`toy/MachToy/SecondaryPromise.lean:224`, `toy/MachToy/PrimaryWait.lean:65`) |
| `Budget.gas_fair_ind`, as `spin_wait_inv` applies it (`Ranks/Wait.lean:57`) | the same for a fairness witness | the induction in `flagP_wait_phase2`, on `flagP_spin_wait` and `flagP_lap_wait` (`toy/MachToy/SecondaryPromise.lean:407`, `:300`, `:356`) |
| `spin_exit` (`Ranks/Wait.lean:37`) | the way out of the loop takes a unit of its own depth | the fuel of `secondary_exit` (`toy/MachToy/SecondaryPromise.lean:162`) |
| `Budgeted.eraPromise γr g j k t d` (`Ranks/EraRegistry.lean:32`) | what a thread holds of its promise, with `Budget.unit {k} ℓ d` at the promise's layer | `secPromise k₂ x μ` and `primPromises` with `Obl.fuel k ℓ μ` (`toy/MachToy/SecondaryPromise.lean:108`, `toy/MachToy/PrimaryPromise.lean:72`) |
| `Budgeted.eraPromise_create t d` (`Ranks/EraRegistry.lean:51`) | a promise is made with a unit of any depth | `leaves_new` with `secReserve`, on `promise_new_under t μ` (`toy/MachToy/BootPromise.lean:77`, `toy/MachCSL/WpAtPromise.lean:47`) |
| `bill_obl_new_paid ℓ κ` (`Rules.lean:170`) | a new obligation carries a seed and a cost paid at its own layer | `bill_obl_new ℓ μ` (`toy/MachCSL/Bills.lean:125`) |
| `Budgeted.eraRegistry_start`, `Budgeted.wpPower_on_era` (`Ranks/EraRegistry.lean:82`, `:106`) | the power-on hands each thread its promise with a unit of the thread's depth | the boot hook `toyBootHookP` with `primary_boot` and `secondary_at` (`toy/MachToy/BootHookPromise.lean:221`, `:187`, `:166`) |
| `primaryDepth`, `secondaryDepth` (`Ranks/Harts.lean:33`, `:153`) | a depth constant for each hart, in place of a reserve | `stReserve`, `secReserve` (`toy/MachToy/PrimaryPromise.lean:54`, `toy/MachToy/SecondaryPromise.lean:449`) |
| `primary_spec`, `secondary_spec` (`Ranks/Harts.lean:71`, `:223`) | a hart under its promise, from the fork | the statements of `primary_promise` and `secondary_promise`, in the fuel that they ask (`toy/MachToy/PrimaryPromise.lean:86`, `toy/MachToy/SecondaryPromise.lean:460`) |
| `Budgeted.wpDevAt_top_wit_acc`, `wpDevAt_pop_acc`, `wpDevAt_pop_acc_mupd` (`Rules.lean:121`, `:140`, `:154`) | a step of the device that does not land below takes `Budget.paid B L .large` | the payment `Obl.fuels B ℵ` of `ledgerEntry_dev_large` and `ledgerEntry_dev_step` (`toy/MachCSL/Ledger.lean:748`, `:762`) |
| `power_spec`, `toy_start`, `toy_theorem`, `toy_theorem_of_strongFair`, `toy_corollary` (`Ranks/Programs.lean:34`, `:139`, `Ranks/Liveness.lean:27`, `:43`, `:53`) | the power thread, the start and the theorem again, from the threads with units | nothing: `toyTheorem_of_bootHook` takes the boot hook as a hypothesis, so `toy_theorem_closed` follows again from a hook with units (`toy/MachToy/Theorem.lean:193`, `toy/MachToy/TheoremClosed.lean:32`) |
| `dev_top_wit`, `dev_loop`, `dev_spec_era`, `deviceDepth` (`Ranks/Device.lean:44`, `:78`, `:218`, `:34`) | the device's wait at its loop head, and its standing promise renewed with a unit at each pop | none today: a device of MachCSL holds no promise (`docs/history/lantana/budget-questions.md`, question 21) |

ToyMach's own files have MachCSL's fuel of a lap as well: `lapFuels`, `lapMeasure` and
`lapPackage` with their lemmas (`Lantana/ToyMach/RulesAt.lean:779`). They have no
budgeted form, because the port does not need them. The proofs that count by hand use them.

## 2. What the port shows for MachCSL

**One definition carries the cost of an instruction.** Proved: `instr` is written with the core's
constructors, a unit of any depth pays it (`instr_below`), and it is at least `hartLarge`
(`hartLarge_le_instr`, `Lantana/Budget/ToyMach/Rules.lean:45`). ToyMach's
`hartLarge` has MachCSL's definition (`Lantana/ToyMach/Resources.lean:821`,
`toy/MachCSL/Ledger.lean:292`), so the same three declarations serve MachCSL. No rule
of the core changed for it.

**A block needs a rank, and a boundary inside the block says nothing else about fuel.** On
ToyMach the rank is a function on labels (`rank`), and `rank_lt` decides each comparison.
Judgment: on MachCSL the rank of a block is a function on the program counter, which falls by
one at each instruction of straight code, and the comparison is a comparison of two numerals as
well.

**A jump back is paid by the pass of a wait.** The gas of a block cannot pay a jump that raises
the rank, and `rank_lt` refuses it with a message. A pass of a wait starts with a fresh gas, so
the pass is chosen to start where the credit arrives: at the load, on ToyMach. The code in front
of the first load is paid by the gas of `Budget.enter_wait_gas`. This is the split of MachCSL's
`bundle n` into `lapMeasure n` and `lapMeasure n * ▽`, with no `n`.

**The reserves go, and the numbers in them go with them.** `secReserve` adds seven large units
and two packages of a lap, and `stReserve` is `lapMeasure 10`. The port has
`secondaryDepth := Depth.above [flagWaitDepth, exitDepth]` and `primaryDepth := Depth.above []`,
and no proof counts instructions. A change of the code that adds an instruction to a block
changes the rank of its labels and no statement.

**Not rehearsed.** MachCSL's primary waits in a counting loop on two promises, with `r` rounds
of fuel for each (`wait_outer`, `bundles n r`, `sReserve`:
`toy/MachToy/PrimaryWait.lean:99`, `:39`,
`toy/MachToy/PrimaryPromise.lean:60`). ToyMach's primary runs straight code under one
promise. Judgment: the rounds are a clock (`Budget.enter_loop`), and the bill of two layers is
the case of `docs/budget.md`, §8, "When the bill changes"; neither is tried on a machine yet
(question 21).

## 3. What fought the port

These are in `docs/history/lantana/budget-questions.md`, questions 22 to 27, with what the port does meanwhile.

- A rule that gives its payment back cannot say so with `Budget.paid`, since raw fuel forgets
  its layer (question 22).
- A lemma that is stated at `code l` does not apply to a goal whose code is unfolded, and the
  other way round (question 23).
- The last call of a block names the size `0` of the gas that is left (question 24).
- `Depth` is an abbreviation of `Measure`, so a depth passes where a reserve is expected
  (question 25).
- The rules of ToyMach's own files still name `hartLarge` and `ℵ`; the budgeted rules wrap them
  (question 26).
- The proofs of the power thread and of the theorem are copies (question 27). MachCSL does not
  have this problem: its theorem takes the boot hook as a hypothesis.

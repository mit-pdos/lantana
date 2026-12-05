# Open questions on the budget framework

Each question below is open with the owner. For each one the note says what the work does in the
meantime, so that no question blocks the port. The framework is described in `docs/budget.md`.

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

### 4. Does a specification return fuel at a layer or a seed at a wait level?

A specification that creates an obligation returns `Obl.fuel k ℓ 1` for a layer `ℓ` that the
caller chooses (`Flag.Budgeted.init_spec`). A caller that thinks in wait levels instantiates
`ℓ := v.oblLayer`, and the result is a seed. The layer form is more general, and it keeps
`isFlag x k ℓ` as it is.

Judgment: keep the layer form in library specifications and use seeds in clients.

### 5. Should the two-level pattern of a hand-over be a rule of its own?

A thread that creates an obligation, hands it to a forked thread and waits for it runs at two
wait levels (`docs/budget.md`, §8). `FlagFork.Budgeted.main_spec` does it with three rules:
`Budget.enter_keep`, `Budget.gas_waitLevel_mono` and `Budget.gas_insert`. If the pattern recurs
in the same form in the other forks, one rule or one tactic could state it.

In the meantime the three rules are used as they are. The answer follows from the ports of
`Nondet`, `HandoffClient`, `HandoffFlagStableClient` and `TaskQueue`.

## Questions about names and places

### 6. Are the names `Budget`, `Budget.unit`, `Budget.seed` and `Depth.inner` acceptable?

`Budget.unit G w d` is what a specification asks; `Budget.seed G v` is what new obligations
carry; `Depth.inner ds` is the depth of the gas of a function that calls `ds`. They are working
names.

### 7. Does the order on measures move to `Lantana/Algebra/Measure.lean`?

`Lantana/Budget/Core/Measure.lean` adds `<` and `≤` on `Measure` and about twenty lemmas. They do
not mention budgets. Judgment: move them to the algebra layer when the branch is merged.

### 8. Is the child namespace `Budgeted` the right home for a ported example?

The port of `Lantana.HeapLang.Examples.Foo` declares its theorems in
`Lantana.HeapLang.Examples.Foo.Budgeted`, under the names of the originals. The naming lint flags
two public theorems with one statement; the end-to-end theorems of a port restate the originals,
so the lint gets one documented exception for the component `Budgeted`.

### 9. Do the original examples retire once every port is in?

The ports import the originals for the programs, the invariants and the guarantees. If the
originals retire, those declarations move into the ports and the directory
`Lantana/Budget/HeapLang/Examples/` replaces `Lantana/HeapLang/Examples/`. Until the owner
decides, both stand.

### 10. Does `docs/budget.md` replace the two study notes?

`docs/fuel-modularity.md` and `docs/fuel-clocks.md` record how the design was reached.
`docs/budget.md` describes what is in the library. Judgment: keep the study notes until the merge
and then retire them, with the comparisons that are still of interest moved to `docs/budget.md`.

## Questions about scope

### 11. Are the two negative results ported?

`NonstrictMove` and `Paradox` show what goes wrong with raw fuel when a rule is weakened. They
are stated with `Obl.fuel` on purpose and have no specification that names a measure. They are
not ported.

### 12. May a ghost-state type keep a measure component that is always `1`?

`TicketLock.TicketInfo` is `Option (OblId × Layer × Measure)`, and `World` depends on it. The
port keeps the type and stores the measure `1`. Removing the component changes the original
files, which waits for the answer to question 9.

### 13. Is the ToyMach part moved into the library now?

The machine rules of the study are in `scripts/fuel-study/proto/BudgetMach.lean`. They would go
to `Lantana/Budget/ToyMach/`, where `scripts/check-imports.sh` already expects them. The present
work is on the core and on HeapLang, as asked; the ToyMach part follows if the owner wants it.

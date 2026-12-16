# The fuel study's experiments

These files back `docs/history/lantana/fuel-modularity.md`. They are not part of the library's build.

After `lake build`, `docs/history/lantana/fuel-study/all.sh` runs everything from the repository root and
prints the times. `summarize.py` turns that output into the two tables of the note.
`results-2026-12-03.txt` is the output of the run the note quotes.

| File | What it is |
|---|---|
| `env.sh` | points `lean` at the built library and compiles the two helper modules into `build/` |
| `Seal.lean` | the command `seal_spec`: from a spec `∃ μ, B μ` it defines a named, irreducible `N μ` |
| `Sealed.lean` | the fifteen specs of the experiments in named form, and five as global constants |
| `gen_client.py` | writes `HandoffClient.main_spec` with K more specs in its context, in eight forms |
| `gen_tactic.py` | writes twenty calls of one tactic under K specs, in three forms |
| `run.py` | times one file and prints its profile categories |
| `proto/Classes.lean` | class units, the rank lemmas, and `Flag.set` at class 1 |
| `proto/ClassClient.lean` | `FlagClient.writer` at class 2, with no spec hypothesis |
| `proto/ClassLock.lean` | the ticket lock's `acquire` with a class spec |
| `proto/Inferred.lean` | a measure left as a metavariable, which the proof mode refuses |
| `proto/Axioms.lean` | prints the axioms the prototype theorems depend on |

`docs/history/lantana/fuel-clocks.md` has its own prototypes. After `lake build`, `docs/history/lantana/fuel-study/budget.sh`
compiles them in order and prints their axioms; `proto.sh` compiles the files it is given.

| File | What it is |
|---|---|
| `proto/Budget.lean` | wait levels, depths as measures, the unit and `Cost.rep_le`, `Budget`, `Fund`, the rules for calls, loops and waits, the gas, `Clock` |
| `proto/BudgetFlag.lean` | the size of code, the size check and `gas_step`, and the flag client |
| `proto/BudgetLoop.lean` | a loop on a variant, whose depth does not grow with the loop |
| `proto/BudgetObl.lean` | a function that takes a new obligation into its gas |
| `proto/BudgetMach.lean` | the toy machine: one rule for every jump, its instance for a variant, the wait rule, a clock |
| `proto/BudgetTree.lean` | a branching recursion at the depth `n + 1`, and its caller at a depth above `ℵ` |
| `proto/BudgetApply.lean` | a function that calls a function it is given, at a depth above the callee's |
| `proto/GasFail.lean` | the three steps the size check refuses, with their messages |
| `proto/SizeBench.lean` | the time of one evaluation of a size; run it with `proto.sh SizeBench` |
| `proto/BudgetAxioms.lean` | prints the axioms these prototypes depend on |

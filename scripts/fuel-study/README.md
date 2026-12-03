# The fuel study's experiments

These files back `docs/fuel-modularity.md`. They are not part of the library's build.

After `lake build`, `scripts/fuel-study/all.sh` runs everything from the repository root and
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

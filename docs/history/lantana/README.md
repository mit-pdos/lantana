# Records of Lantana

These files are records of the port of Lantana to the logic without step-indexing, kept as they
were written; they are not maintained, and the names, paths and line numbers they cite may not
exist. The current account is the repository's `README.md` and the documents it lists. Dates are
those of the first and the last commit of each file.

- `port-without-step-indexing.md`: account of the port from the step-indexed development
  (`e26bde2`), 2026-12-10 to 12-16: the interface and its two models, the decisions, the changes
  layer by layer, proofs at one world, the statements of the examples, what was not carried
  over, the open decisions, and the two foundations in the port (§9). Superseded by the README
  and the topic documents.
- `port-redesign.md`: design and plan of the second redesign of the port, on the package of
  `no-step-index/`, 2026-12-12 to 12-16: the common interface and the map of the four parts
  (§3), the trace layer with levels, claims about code, the user's interface at one world (§7),
  and the status of each phase, all done. Superseded by the code and the README.
- `review-guide.md`: review guide of the branches `agent/machine` and `agent/fuel-study`
  (`effc218..3bb28fd`), 2026-12-06, with rows kept up to date until 2026-12-16: every file the
  ranges changed with its diff, the cleanup's renames, moves and deletions. Superseded by the
  generated file map `docs/review-guide.md`.
- `trace-without-step-indexing.md`: design of records, guarantees and registered temporal
  formulas, as piloted in the package (the pilot is in the tree of `7ac9ebc^`), 2026-12-08 to
  12-13; §8 says how Lantana's trace layer differs. Superseded by `docs/adequacy.md`.
- `fuel-modularity.md`: study note, 2026-12-03, on the library at `db43651`: what callee specs
  cost in the context of a proof, and four ways to state the fuel a spec asks for. Superseded
  by `docs/budget.md`.
- `fuel-clocks.md`: study note, 2026-12-03 to 12-10: one unit per call, with depths, gas and
  clocks, on prototypes over the library at `e82e6da`. Superseded by `docs/budget.md`.
- `fuel-study/`: the experiments and prototypes of the two study notes, with the output of the
  run that `fuel-modularity.md` quotes (`results-2026-12-03.txt`). They were written against the
  step-indexed library of those commits.
- `budget-questions.md`: the 27 questions on the budget framework that were open with the owner,
  2026-12-05 to 12-13, each with what the work did meanwhile. Superseded by `docs/budget.md`.
- `budget-machcsl.md`: each budgeted rule of ToyMach with the declaration of MachCSL (the `toy/`
  overlay of xv6iris-lean at `e7b53f7cf`) that it would replace, and what the port showed for
  MachCSL, 2026-12-05 to 12-13. Not superseded; the line numbers it cites are of that date.
- `knowledge-only-proposal.md`: proposal of a version on consistent knowledge alone, with a flat
  world and no resource hierarchy, 2026-12-12; not carried out. The library keeps both
  foundations (`docs/two-foundations.md`).
- `knowledge-only-plan.md`: the plan of that proposal, 2026-12-12; not started.
- `ghost-state-review-guide.md`: reading guide, for the Iris reader, to the ghost-state redesign
  of the package's prototype at `374ca94`: how a stored callback uses the invariant that stores
  it, 2026-12-12. Superseded by `docs/two-foundations.md` and `docs/consistent-knowledge.md`.
- `resource-stratification-and-knowledge.md`: study note on whether consistent knowledge makes
  the tower of ranks redundant, with six Lean files that are in no branch of this repository,
  2026-12-12. Superseded by `docs/two-foundations.md`.
- `performance.md`: the build-time profile of the step-indexed development at `f281253`,
  measured 2026-10-16. The present library has not been measured; `scripts/profile.py` measures
  it.
- `iris-lean-proposal.md`: proposal to the maintainer of Iris-Lean, 2026-10-16, revised until
  2026-12-11: what Lantana copied or worked around, and the upstream change that would remove
  it; the files that items (1) and (4) name are of the step-indexed development.

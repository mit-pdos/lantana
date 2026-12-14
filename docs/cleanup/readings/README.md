# The readings behind the cleanup plan

Ten read-only readings of the tree at `8a4f3bca`, one per lane. Together they cover every file of
`no-step-index/` and every document of the prototype. The plan and the inventory are condensed
from them; open a reading when an entry of the inventory needs its detail.

| Reading | Scope |
|---|---|
| `T1-order-logic-tower-ghost.md` | `Model/Order`, `Logic`, `Tower`, `Ghost` |
| `T2-invariants-heap-tokens-labels.md` | `Model/Inv`, `InvTower`, `Heap`, `Saved`, `Tokens`, `Scoped`, `Labels` |
| `T3-knowledge-claims-formula.md` | `Model/Knowledge`, `Regimes`, `Contracts`, `Combined`; `ProgramLogic/Coinduction`, `Knowledge`, `Combined`, `Stored`, `Formula` |
| `T4-judgment-heaplang.md` | `ProgramLogic/Judgment`, `Level`, `Tokens`, `Scoped`; `HeapLang` |
| `E1-examples-model-basics.md` | `Examples/Model`; `Examples/ProgramLogic/Basics`, `Foundations`, `Knowledge` |
| `E2-examples-formula-modules-library.md` | `Examples/ProgramLogic/Formula`, `Modules`, `Library`, `Compose` |
| `E3-examples-kernel-static-scoped.md` | `Examples/ProgramLogic/Kernel`, `Static`, `Scoped` |
| `E4-examples-tokens-stored-contracts.md` | `Examples/ProgramLogic/Tokens`, `Stored`, `Labels`, `Contracts` |
| `D1-readme-scripts-names.md` | the README, the scripts of the gate, the root import file, the review guide, names |
| `D2-documents.md` | `docs/`, `NOTICE` |

How to read them:

- **The plan holds where a reading differs.** The readings were written before the owner's
  decisions, and each lane saw only its own scope. Their verdicts ("the owner decides", "keep",
  "essential") are inputs to the plan, not instructions.
- **The rounds are numbered R0 to R5 in the plan.** `D1` numbers them R1 to R6 (its R1 is the
  plan's R0). Other readings name the rounds in words. "R1" to "R6" also name the rules of
  `scripts/check-layers.py`.
- **The data they cite.** `usage.tsv`, `graph.json` and `unused-mentions.tsv` are the outputs of
  `../tools/survey.sh`; `naming/lint5.txt` is the output of `../tools/naming-lint.sh`. "The
  brief" is the common instruction of the lanes; its content is the plan's §2.
- **Line numbers** are those of `8a4f3bca`.

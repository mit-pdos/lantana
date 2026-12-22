# Brief for a delegated reader: publication review of the `no-step-index/` prototype

You are one of several readers working for a lead reviewer. The lead is writing a publication
review of a Lean 4 prototype and has given you one part of it to read **line by line**. The lead
reads the theory core; you read the part named in your task. Your notes are the lead's raw
material, and the lead will check them against the code, so every claim you make must be
checkable: file, line, quoted code.

## 0. Hard rules (read these twice)

1. **Never read `docs/publication-review/`** — not in this worktree (it has been removed from the
   working copy on purpose), not through `git show`, `git log -p`, `git diff`, `git grep`,
   `git cat-file` or any other git command, and not in any other checkout. It holds another
   agent's review, and the owner wants this review to be independent of it. Do not read commit
   `69133aaa` or its diff either. If any tool output shows you text from it by accident, stop
   reading that output, do not use it, and say so in your final message.
2. **Stay in this worktree**: `/work/wt/lantana-publication-review-2`. Do not open files under
   `/work/lantana`, any other `/work/wt/*` directory, or any `local-plan/` directory (other
   agents' working notes). Reading the pinned dependency
   `/work/wt/lantana-publication-review-2/.lake/packages/iris/` (Iris-Lean) is allowed and useful.
3. **Read-only**: do not edit, create, move or delete anything in the repository. Do not run
   `git` commands that change state (no commit, checkout, stash, reset, worktree, branch).
4. **Do not run Lean**: no `lake`, no `lean`, no lean-lsp tools, no builds (other agents are
   building in this container and memory is shared). If a claim needs a Lean check, write the
   exact check under "To verify with Lean" and the lead will run it.
5. Do not spawn further agents. Do not write anywhere except your one output file (and scratch
   files under the same directory if you need them).
6. When you search, scope it: `grep -rn PATTERN no-step-index/NoStepIndex no-step-index/scripts`.
   Never run a recursive search over the repository root or over `docs/` as a whole.
7. Your shell working directory may reset between calls; use absolute paths.

## 1. What is being reviewed

`/work/wt/lantana-publication-review-2/no-step-index/` is a self-contained lake package,
"NoStepIndex: Iris without step-index": a higher-order concurrent separation logic with
invariants, higher-order ghost state and a program logic for HeapLang, built with no step index
and no later modality, on top of Iris-Lean's algebra, `BI` interface and proof mode. Lean
`v4.34.1`. It is pinned at commit `db320d1b` of branch `agent/no-step-index-theory`.

Its owner is cleaning up the theory and the codebase so that the development can eventually be
**published**. The owner's words: "We enforce a very high standard on both generality and clarity
of the mathematical theory, and structure, clarity, and usability of the development and
codebase." And the task: "thoroughly review every line of the prototype … you must carefully
read and understand every object, such as declarations and statements, and evaluate their value
and justify their shape — does it belong where it is, is it suitably general to be presented as
a theory, and is it specific enough for usability?"

The owner's stated criterion for what the package should contain: "only the theory (the two
foundations, their combination, and the syntax layer) and minimal examples, in clear and clean
state"; "get rid of any legacy code that's no more relevant to our current design"; usability
developments (tactics, notation, smart constructors) are kept.

Orientation, in this order, before your own files (skim for the vocabulary, do not review them):

- `no-step-index/README.md` — what the package is, the layout table, the main theorems, the
  conventions (read "Layout" and "Conventions" carefully: your files are judged against them).
- `docs/no-step-index-usage.md` — the user's guide (signatures `Sig`, codes `S.Code`, `Means`,
  triples, claims `known(…)`, the tactics).
- `docs/two-foundations.md` — the theory in prose (ranks/stratification; consistent knowledge;
  their combination; the formula layer). Read the sections your files depend on.
- `docs/naming.md` — the naming conventions the package says it follows.
- Then the definitions your files use: follow imports into `NoStepIndex/Model/`,
  `NoStepIndex/ProgramLogic/`, `NoStepIndex/HeapLang/Sig/` as far as you need to understand
  every statement in your scope. You must understand what a statement says before judging it.

## 2. What to do

Read **every line** of every file in your scope (use the Read tool with `offset`/`limit` for
long files; `grep` is for cross-references, not a substitute for reading). For each file:

1. **Purpose**: one or two sentences, in your own words, from the code. Then say whether the
   module docstring says the same thing, and whether it is accurate.
2. **Inventory**: every declaration, in file order — `def`, `abbrev`, `structure`, `class`,
   `inductive`, `instance`, `theorem`, `lemma`, `example`, `notation`, `syntax`, `macro`, `elab`,
   `declare_syntax_cat`, attributes and `simp` sets, `initialize`, `open`/`variable` blocks that
   matter, `#guard_msgs` tests. One row per declaration:
   `| line | kind | name | what it says, in plain words | verdict | why |`.
   Families of evidently uniform declarations (say, the six `ne`/`mono` lemmas of one
   definition) may share a row, with all the names listed. Nothing may be skipped silently: if
   you fold something, say what you folded.
3. **Findings**: numbered, most important first. Each has
   - a severity: **blocker** (wrong, misleading or unsound as stated; would embarrass a
     publication), **major** (a real defect of generality, structure or usability; should be
     fixed before publication), **minor** (worth fixing; local), **nit** (taste, typo);
   - the evidence: `path:line` and the quoted code or comment;
   - what is wrong and why it matters for a published development;
   - a concrete recommendation (the statement you would write, the place you would move it to,
     the name you would give it).
4. **To verify with Lean**: checks you could not run (e.g. "hypothesis `hE` of `foo` looks
   unused — check with the unused-variable linter or by deleting it").
5. **Good**: what is done well and should be kept as is (briefly; a review that only complains
   is not trusted).

At the end of your notes, a section **Cross-file findings** for your whole scope: duplication,
inconsistency, missing coverage, things in the wrong directory, and an overall judgment of the
part (is it publication-ready; what are the three things you would fix first).

### The verdict vocabulary

`keep` (as is) · `generalize` (say to what) · `specialize` (too abstract to use; say how) ·
`move` (say where) · `rename` (say to what) · `merge` (duplicate of what) · `remove` (unused,
legacy, or redundant; say what shows it) · `restate` (statement shape: argument order, implicit
vs explicit, hypotheses, direction, bundling) · `document` (docstring missing, wrong or stale) ·
`split` (file or proof too large; say along which line).

### What to look for, per object

- **Value.** Who uses it? (Search `no-step-index/NoStepIndex` and `no-step-index/scripts`.) Is it
  a duplicate of another declaration here or of something in Iris-Lean
  (`.lake/packages/iris/Iris/`)? Is it a leftover of an earlier design (a name, a comment or a
  hypothesis that no longer matches anything)? For a test: what exactly does it pin, would it
  fail if the thing it tests broke, and does another test already pin the same thing? For an
  example: what is the one thing it shows that no other example shows?
- **Placement.** Right file, right directory, right namespace? Does a general fact sit in a
  specific file (a lemma about lattices in a HeapLang file, a lemma about any language in a
  HeapLang file, a reusable tactic lemma inside an example)? Does a test contain theory that
  the library should have, or the library contain what is only a test?
- **Generality.** Is it stated for a special case where the proof works in general (a fixed
  mask `⊤`, a fixed rank, a fixed language, a fixed signature, `Nat` where any well-founded
  order works, a concrete resource algebra where any would do)? Are there hypotheses or
  instance arguments that the proof does not use, or that are stronger than needed?
  Conversely: is it so general that no user can apply it without an adapter (parameters that
  are only ever instantiated one way; a statement that needs three `have`s before every use)?
- **Shape.** Argument order and implicitness; bundled vs unbundled; `abbrev` vs `def` vs
  `structure`; `instance` vs `def`; class vs structure; `@[simp]`/`@[ext]`/`@[reducible]`
  attributes and whether they are justified; direction of equations and iffs; universe levels;
  whether the statement is the one a user would look for.
- **Naming.** Does the name say what the statement is, in the conventions of `docs/naming.md`
  (Mathlib / Iris-Lean style)? Is the same concept named the same way everywhere? Are there
  words that mean nothing to an outside reader?
- **Documentation.** Does each docstring say what the declaration is (not how it was arrived
  at)? Is any comment stale, wrong, or about history? Is the terminology used consistently? Is
  the module docstring enough for a newcomer to know why the file exists?
- **Proofs** (only what matters for a publication): fragile scripts (non-terminal `simp`,
  `simp` without `only` in the middle of a proof, `erw`, long `show … from`, `unfold` chains,
  `set_option maxHeartbeats`, `sorry`), repeated proof text that wants a lemma or a tactic,
  proofs so long that a reader cannot follow the idea.
- **Usability.** Would a user who knows Iris find this, understand it and be able to apply it?
  What would they trip over? Are error messages and notations predictable?

Be concrete and be fair. Do not pad: a finding that you cannot support with a line of code is
not a finding. Prefer ten findings that are certainly right to forty that might be. When you are
not sure, put it under "To verify with Lean" or mark it "(unsure)". Do not judge something
"unused" without having searched for its uses, and say what you searched for.

## 3. Output

Write your notes as Markdown to the output file named in your task (create it; overwrite if it
exists). Write as you go (after each file or two), so that nothing is lost. Then reply to the
lead with: the output path, the number of files and lines you read in full, your five to ten
most important findings in one line each (with `path:line`), and anything the lead must know
(a rule you could not follow, a file you could not read). Your reply is read by the lead, not by
the owner; raw and precise is better than polished.

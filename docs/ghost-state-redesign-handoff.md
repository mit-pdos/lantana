# Handoff: the redesign of the prototype on general higher-order ghost state

This is for the agent that carries out the redesign. It says what to read, where things are,
how to start, what is decided, what was met on the way, and what to report.

## 1. The task

The package `no-step-index/NoStepIndex/` on the branch `agent/no-step-index-theory` is a
separation logic without step-indexing, in Lean 4: a model, a program logic on it, an instance
for HeapLang, and examples. Its world has one kind of higher-order ghost state built in, the
registry of invariants.

Redesign it so that the world is built over any ghost state, and invariants are one library of
ghost state among others. The design is done and most of it is compiled. Your work is to apply
it to the package, finish the examples, bring the scripts and the documents of the package up to
date, and leave the gate of the package green.

No theorem of the package is given up. If you find one that cannot be kept, stop and report it.

## 2. What to read, in this order

| Document | What it is | Read |
|---|---|---|
| `docs/ghost-state-redesign-proposal.md` | what the package becomes, and the decisions | all of it |
| `docs/ghost-state-redesign-plan.md` | the phases, file by file, and the rules of the port | all of it |
| `docs/stratified-higher-order-ghost-state.md` | the theory | §1 to §8 before Phase 1; the rest when writing the documents |
| `docs/ghost-state-check/README.md` | the compiled overlay and its tools | before Phase 1 |
| `no-step-index/README.md` on the branch of the theory | the package as it is, "How to read this" and "Layout" first | before Phase 1 |
| `docs/prototype-redesign-review-guide.md` on the branch of the theory | the first redesign, bottom-up | skim |

Where the theory and the proposal differ, the proposal is right: it was written later. The
theory does not have the structure of the base (the proposal, §4), the class `LabelGS`, or
saved predicates. Its §13 and §14 say what was added since it was written.

## 3. Where things are

| Thing | Place |
|---|---|
| The package to redesign | branch `agent/no-step-index-theory`, directory `no-step-index/`, read at `374ca94` |
| Its worktree, which belongs to its lane | `/work/wt/lantana-no-step-index-theory` |
| The proposal, the plan, the theory, this handoff, the check | branch `agent/no-step-index-port`, directory `docs/`; worktree `/work/wt/lantana-no-step-index-port` |
| The check | `docs/ghost-state-check/` on that branch |
| The rules of the container | `/work/AGENT-ENV.md` |

The documents and the check are on another branch than the package. To have them in your
branch, take the files and do not merge the branch:

    git checkout agent/no-step-index-port -- docs/ghost-state-check \
      docs/ghost-state-redesign-proposal.md docs/ghost-state-redesign-plan.md \
      docs/ghost-state-redesign-handoff.md docs/stratified-higher-order-ghost-state.md

and say in the commit message which commit of `agent/no-step-index-port` they come from.

## 4. How to start

1. Work in a worktree of your own, on a branch of your own that starts at the tip of the
   branch of the theory, unless the owner gave you that branch itself:

       /work/bin/wt-new lantana ghost-state agent/no-step-index-theory

   gives `/work/wt/lantana-ghost-state` on the branch `agent/ghost-state`. The owner merges
   it into `agent/no-step-index-theory`. Do not edit another lane's worktree.
2. Take the documents and the check (§3).
3. Run the gate on the unchanged tree and keep its output:

       cd no-step-index && scripts/check-all.sh

   It builds the package, checks the layering, the names cited in the documents, the review
   guide, the linters and the axioms. It must print `all checks passed`.
4. Follow the plan, phase by phase.

## 5. The check, and how to use it

`docs/ghost-state-check/NoStepIndex/` is an overlay over the package at `374ca94`: a file
there replaces the file of the same path, or is new. It has the new core, the libraries, the
program logic, the two adequacy files of HeapLang, and the examples that the port script
finishes. All of them compile.

    docs/ghost-state-check/check.sh <a copy of no-step-index/> <an empty output directory>

compiles the overlay over a copy of the package, file by file, and prints `check: ok`. Run it
from the root of the repository. It does not use `lake build`, so it does not touch the
`.lake` directory of the package.

`docs/ghost-state-check/status.txt` lists every module of the ported package with its state:
compiled, failed with its first error, or blocked behind a failed one.

`docs/ghost-state-check/tools/port.py` is the mechanical port (the plan, §5.1).
`docs/ghost-state-check/tools/build.py` compiles modules from an overlay over a package, with
their dependencies, and recompiles only what changed. It is the fast loop for one file while
the package as a whole does not build.

To apply the overlay, copy a file over the file of the package, compare it with what the
branch has now if the branch has moved (the plan, Phase 0), and build its phase.

The check is a starting point. What is owed on its files is in the plan, Phase 7: comments
that still describe the present design, three test sections that were cut, the terms of the
theory.

## 6. What is decided, and what is yours

**Decided. Do not reopen without the owner.**

- The general form of the world, and the layers (the theory, §2 and §3).
- The names (the proposal, §6.1 and §9). The owner accepted the first list. The names of §9 are
  proposed with this plan, and the owner may rename them. Use them as they are.
- Invariants are a library of the model. `Model/Inv/` does not change.
- The base has components and names like the ghost state (the proposal, §4).
- Labels and decoders are a layer of the core, in `Model/Ghost/Labels.lean`. They are not a
  part of invariants.
- The redesign is done whole. There is no staged or reduced variant: a general and clean
  theory comes first, and its cost is not a constraint.

**Yours to decide.**

- The text of proofs, the order inside a phase, the splitting of `variable` lines.
- The shape of the rewritten examples (the plan, §6.2 and §6.3), as long as each still shows
  what it showed.
- Helper lemmas. Put a lemma of general use in the library, and say so in the report.

**Ask the owner.**

- A theorem that cannot be kept, or kept only with a stronger hypothesis.
- A change of a statement of `Model/Inv/`, `ProgramLogic/Judgment/` or
  `ProgramLogic/Coinduction/`. The plan changes none.
- A new axiom, or a `sorry` that you cannot remove.
- A change of `lean-toolchain`, `lakefile.toml` or `lake-manifest.json`.

## 7. What was met in Lean

These cost time while the check was written.

1. **Out-parameters and components.** An instance whose class has out-parameters (`Registry`
   with its type of labels, `HeapG` with `Loc` and `Val`, `TokenG` with `H`) cannot take a
   general component as hypothesis: Lean reports "cannot find synthesization order". This is
   why `InvIn`, `HeapIn` and `TokenIn` exist. If a new library has an interface with
   out-parameters, give it such a class, with `extends` and the three instances.
2. **A class that extends a component must use `extends`.** A field of class type with
   `attribute [instance]` gives a warning about reducibility.
3. **`•` is ambiguous** between the composition of an algebra and scalar multiplication of
   core Lean when the types of its operands have metavariables. Ascribe both operands, state
   the lemma on families, or rewrite with `World.op_snd`.
4. **`iexact` and `iapply` do not unfold definitions** such as `tagAt`, `disAt`, `savedFam`.
   Use `unfold` before them, or state a lemma for the definition.
5. **Implicit `GF`.** `GhostIn.valid_inj_iff`, `GhostIn.ord_of_inj_ord` and `GhostIn.inj_unit`
   need `(F := …) (GF := GF)` when the goal does not fix them.
6. **A constant signature.** With `X := fun _ => K`, give `(GF := Over X RegF) (U := X)`
   together. With `GF` alone the unifier looks for `U` and times out.
7. **Two signatures in one section.** `U` is an out-parameter of `InvIn` and of `LabelGS`. A
   section that has `[InvIn GF U]` and states a theorem at `NoLabels` finds the wrong
   instance. Use a section for each.
8. **Explicit positional arguments.** `@Solves I _ B _ GF _ U V …`, `@Restricts …` and
   `@Solves.mk …` take `GF` and its instance after `B` and its instance.
9. **Universes.** `GF : Type (max u v) → Type (max u v)` for ranks in `Type u` and a base in
   `Type v`. A signature that does not use its argument should be written at one universe
   variable (`SelfU : Type w → Type w`), or the linter reports it.
10. **Unused section variables.** `[InvIn GF U]` in a `variable` line is included in every
    theorem of the section, and a theorem that does not use it gives a warning. The gate has
    no warning.
11. **Prose is text too.** The port script rewrites `IProp I B U` and the like by pattern. It
    only rewrites a pattern whose first argument starts with a capital or a parenthesis, so
    that "World satisfaction over the cut" is left alone. Read the comments of a ported file
    once.
12. **`GenMap` has no instance of discreteness.** The updates of the theory are stated for the
    validity without index (`UpdV`), which needs none. `UpdV.of_update` and `UpdV.of_updateP`
    bring the usual updates.

## 8. The rules of the lane

From `/work/AGENT-ENV.md`. Read it. The ones that matter here:

- Work only in your own worktree. Commit to your own branch freely. Never push, never change
  remotes, never force-push, never rewrite a main branch. Merge into another branch only when
  the owner asks.
- Do not change `lean-toolchain`, `lakefile.toml` or `lake-manifest.json`, and do not run
  `lake update`.
- Never run two lake builds in the same tree at once. `LEAN_NUM_THREADS=8` is the default. A
  killed build or "out of memory" means fewer threads, not a retry.
- Report every `declaration uses 'sorry'` warning and any new `axiom` to the owner.
- If you lead subagents: read-only work goes to ordinary subagents; parallel proof edits go to
  `lean-prover-1`, `-2`, `-3`, at most three at once, a different one per task; commit before
  you start them; review and merge each branch `agent/sub-<name>` into your own, rebuild, then
  remove its worktree and branch. Phase 4 divides well: the examples of one directory are one
  task, after the roots that they import are done.

## 9. When the work is done

All of these hold.

1. `cd no-step-index && scripts/check-all.sh` prints `all checks passed`: the build has no
   error, no warning and no `sorry`; the layering holds for the new table; every name cited in
   `README.md`, `docs/consistent-knowledge.md` and `docs/no-step-index-review-guide.md`
   exists; the guide lists every file once with its number of lines; the linters report only
   their intended findings; no axiom is declared, and `propext`, `Classical.choice` and
   `Quot.sound` are the ones used.
2. `Model/Tower/` and `Model/Ghost/` import neither `Model/Inv/`, `Model/InvTower/` nor the
   cell algebra. `Model/Algebra/` does not exist.
3. Every declaration of the package at `374ca94` exists, under its name or under the name
   that the plan gives it, or the report says why not. `docs/ghost-state-check/removed.txt`
   lists the declarations of the replaced files that the check does not have, with their
   users.
4. The examples of §6.2 and §6.3 of the plan exist and show what the plan says.
5. The documents of the package describe the redesigned package (the plan, Phase 6).
6. The comments of the ported files are true (the plan, Phase 7).

## 10. The report

At the end, and at any point where you stop, report to the owner:

- the branch and the commit, and the output of the gate;
- for each phase, what was done and what differs from the plan, with the reason;
- every `sorry` warning and every new axiom, even if you removed it later;
- the declarations that were removed, renamed, or restated with a different hypothesis;
- the examples whose base was not made a variable (the plan, §6.4), with the reason;
- the names you introduced;
- what you did not do.

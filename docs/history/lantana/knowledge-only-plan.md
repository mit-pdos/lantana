# A version on consistent knowledge alone: plan

The proposal is `docs/history/lantana/knowledge-only-proposal.md`; section numbers below marked § refer to it.
This plan assumes the recommendations of its §8. Nothing has been started.

## Overview

| Phase | Content | Ends with |
|---|---|---|
| 0 | Branch, empty tree, baseline | a green build of an empty package |
| 1 | The flat model: logic, world, registry, invariants, knowledge | gate G1: the model-level examples |
| 2 | The program logic: judgment, linking, claims, HeapLang, adequacy | gate G2: stored code, closed safety theorems |
| 3 | Signatures and the prototype's libraries | boundary report 1, **decision point D1** |
| 4 | Pilot of the trace layer on an abstract system | **decision point D2** |
| 5 | Lantana's core layers | gate G5: `Lantana` core and its tests |
| 6 | HeapLang and its examples, by increasing risk | boundary report 2, **decision point D3** |
| 7 | ToyMach, then the budget framework | gate G7 |
| 8 | The account and the hand-back | the final boundary report |

Phases 1 and 2 are a selection of existing files and are the cheap part. Phases 3 and 4 answer
the two open questions of the design (does one signature of formulas serve; what becomes of
stored records) and can run side by side once G2 holds. Phase 5 does not start before D2.

Sizes below are lines of Lean from the surveys behind the proposal's §7. "Copy" means: take the
file from the named branch with `git show <branch>:<path>`, make it a module (the port's files
are modules, and a module cannot import a file that is not one), and change nothing else.

## Rules of work

- One worktree, `/work/wt/lantana-knowledge-only`, on `agent/knowledge-only`. Working notes
  (plan of the day, log, briefs for subagents) are in its `local-plan/knowledge-only/`, which
  git does not track. The tracked documents are this plan, the proposal, the boundary log and,
  at the end, the account.
- The tree is green at every commit: `lake build` of the default targets and of `LantanaTest`
  once it exists, no `sorry`, no new `axiom`. The root files import only what has been redone.
  `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` are not changed.
- A file that is copied is committed as copied, and edited in a later commit, so that the
  history separates what was taken from what was changed.
- An integrator does the design work and the merges. Proof work that splits into independent
  files goes to at most three prover subagents at a time, each in its own worktree, on a brief
  that names the statement, the port's or the prototype's proof to follow, and the standard for
  done. Their branches are merged with `--no-ff`, rebuilt, and removed.
- A statement that cannot be proved as designed is not weakened quietly. It goes to the boundary
  log with what failed, and the integrator decides between a changed interface and "not
  expressible".
- Nothing is pushed or merged into a main branch.

## The boundary log

`docs/knowledge-only-boundary.md` is the result of the experiment. It starts as the predicted
tables of the proposal's §6, one row per example file, and each row is filled in when the
example is done:

| Column | Content |
|---|---|
| example, lines before and after | from the prototype or the port, and here |
| route | unchanged / labels found by instance search / labels of a client / claim / kind / monotone equation / not expressible |
| interface | the statements that changed, old and new |
| parametric | how much of the proof is stated at an arbitrary knowledge |
| yardstick | for "not expressible": what would have been enough (a table, one stratum above the base, the full tower) |
| note | what was harder or easier than on the tower |

Two running totals are kept with it: the rank machinery removed (`HasRank`, `RankLe`, floors,
`IPropAt`) and the label machinery added (`Coded` conditions, label types, claim types,
precondition labels).

## Phase 0: branch and baseline

1. Take the owner's decisions 1, 2 and 6 of §8.
2. `/work/bin/wt-new lantana knowledge-only agent/no-step-index-port`.
3. One commit removes `Lantana/`, `LantanaTest/` and `no-step-index/` from the tree and leaves
   root files that import nothing. Check that the default targets build.
4. Create the boundary log from §6, and `local-plan/knowledge-only/`.

## Phase 1: the flat model

1. **Copy the part of the prototype's model that does not mention the tower** (about 3,900
   lines): `Model/Order/{Lattice,BIFix}`, `Model/Logic/{Pred,Instance,Own}`,
   `Model/Algebra/Cell`, `Model/Inv/{Registry,NSet,WSat,FUpd,Invariants,Plain,WorldOrder}`,
   `Model/Knowledge/{Knowledge,Cut,BIKnowledge}`, `Model/Regimes/{Monotone,BIMonotone,Measure}`.
   The optional libraries (`Regimes/{Antitone,Strata}`, `Contracts/*`) are copied when an
   example needs them.
2. **The flat world** (new, `Model/Flat/`): the world `B × (Name → Cell U)` with names sorted by
   kind, its point elements, the `Registry` instance with `admits` by kind, the initial resource
   and the soundness of updates. The proofs of cell ownership are adapted from
   `Model/Tower/Registry.lean` and `Model/Tower/World.lean` with the rank index removed.
3. **The base** (new): `lift`, `restrict`, `Base` and its closure under the connectives, the
   basic update and ownership.
4. **First-order ghost state**: the port's `Ghost/{Res,Own}` and `Ghost/Lib/*` on the flat
   world, rank-zero instances turned into `Base`. `docs/ghost-state-check/` has a second design
   for named ghost state in the base; take whichever is smaller to adapt.
5. **Model-level examples**, each a row of the boundary log: `NegativeFixpoint`,
   `InvNotCovariant`, a self-key invariant by `inv_alloc_dep`, `StoredUpdate`, `MeasuredUpdate`,
   and the limit of §4.1 (the owner's `FlatLimit.lean`, or the diagonal of `NoUniversalTable`
   restated for a decoder).

**Gate G1.** The package builds without any file of `Model/Tower/`. `StoredUpdate` and
`MeasuredUpdate` are proved on the flat world with no floor and no fitting lemma. The limit is
a theorem of the package. A decoder that differs only above a set of kinds gives the same world
satisfaction below it.

## Phase 2: the program logic

1. **Copy** `Model/Heap/{HeapCam,Heap}`, `ProgramLogic/Coinduction/*`,
   `ProgramLogic/Judgment/*`, `ProgramLogic/Knowledge/{Licence,Claims,ClaimsTotal}` and the
   seven model-independent files of `HeapLang/` (about 8,300 lines).
2. **Rewrite on the flat world** the heap instance and the adequacy of HeapLang
   (`Model/Heap/HeapTower`, `ProgramLogic/Level/Adequacy`, `HeapLang/Adequacy`; about 600 lines
   on the tower).
3. **Stored code**: the flat exchange of §3.4 (`exchange_task`, `demo_safe`; the owner's
   `FlatExchange.lean` or `StoredTaskFlat` on flat types), `StoredTask` with its knot,
   `StoredTaskTotal`, `KnotFactorial` partial and total.
4. **Claims beyond the present structure** (§2.5): a claim with a precondition label; a
   persistent function specification (`isFn`, the decoder holding `□ ∀ a, Pre x a -∗ G (f, x, a)`);
   a claim that carries its interface. Each is tried on the example that needs it
   (`StoredCodeFloor`, `Closures`, `TaskQueue`) and kept only if used.
5. **Examples that should carry over unchanged**: `HeapLangBasic`, `SameInvariantWP`,
   `SlotContract`, `ContinuationInvariant`.

**Gate G2.** `demo_safe` and the `main_safe` theorems of the knowledge examples are closed
statements about executions from the empty heap, and `#print axioms` shows the standard axioms
only. No statement of this phase mentions a rank, a floor or `AtLevel`.

## Phase 3: signatures and the prototype's libraries

1. **The signature layer** (§2.3, §3.2, §3.3): `LabelIn`, `Decodes`, `Coded`, `invP`; the
   formulas `Fml` with their interpretation and the `Coded` instances; monotone equations
   (blocks) on the flat world; a closed world as the formulas at a type of claims.
2. **Libraries that take a proposition of their client**: `Lock`, `LockedQueue`, `WithLock`,
   `ModifyOnWithLock`, `NodeInvariants`, `Lookup`, `LabelSum`. Each is done once with a label
   type of its own (§3.1) for `Lock`, and otherwise through the formulas (§3.3), to compare.
3. **Libraries that store code**: `TaskQueue` in its interface form and in a claim form,
   `TaskQueueFloor`, `StoredCodeFloor`, `OneShot`, the static and token libraries (`LockStatic`,
   `TaskQueueStatic`, `Closures`, `TokenQueue` and their clients).
4. **Staging** (§3.5): `TwoLevels` with kinds; the kernel's `Store` with its continuations one
   kind above the invariants they open, then the kernels above it.
5. **The predicted losses**: `Labels/Saved`, `SavedFn`, `TokenQueueSaved`, `Submit`. Each is
   either restated over a table or a signature, or recorded as not expressible with its
   yardstick.

**Boundary report 1 and decision point D1.** The log has a row for every example of the
prototype. The owner decides on its evidence: whether the formulas are the default route for
Lantana or libraries get label types; whether kinds stay; whether assertions about the base
stay labels; which generalizations of `Claims` are kept.

## Phase 4: pilot of the trace layer

A small abstract system in the package, as `NoStepIndex/Pilot/` was for the port (seven files at
`7ac9ebc^`, which is the place to start from): a history, a registry of first-order entries with
levels, records, the one-step property, `always` and `until`, and the adequacy step.

1. **The level as data.** The one-step property by induction on a natural number, with no rank.
   This part is expected to be routine and is done first.
2. **Design B of §5.3**: handles first-order, guarantees and records kept by the interpretation
   of the registry. The test is whether the rules that the port states on handles
   (`guarAt_alwaysI`, `guarAt_untilI`, `always_record`, `until_record`, and the discharge of an
   until) can be stated and proved when the guarantee is read from the registry.
3. **Design A of §5.3**: records as measured claims, a guarantee as a formula. The test is
   `always_record`, `until_record` and the closing by `le_of_le_measured`, and then the
   combination rules by introduction.
4. **Capture.** In the design that survives, a stored task that holds the handle of an `always`
   and of an `until` (the shape of `HandoffClient`), proved as a claim.
5. **Nesting.** An `always` whose content holds an `until` whose right side is an `always` (the
   shape of `FlagStable`).

**Decision point D2.** One of: B works; A works; neither works. In the last case the owner
decides between keeping stored records as the yardstick case (one stratum above the base for
this layer only) and stopping before Lantana. The proposal's §5.3 is rewritten to what was
found before Phase 5 starts.

## Phase 5: Lantana's core layers

Bottom-up, as the port did it. Each step ends with a green build of what exists.

1. **Unchanged layers** (copy): `Prelude`, `Algebra`, `Temporal`, and the files of
   `BaseLogic`, `ProgramLogic` and `Trace` that have no rank name (51 files, 12,601 lines).
2. **`BaseLogic`**: `IProp` at a world signature without ranks; `InvGS` as the decoder; `inv`,
   `cinv`, invariant locations, the ghost libraries, lock levels; the obligation model with
   `Base` instances; `oinv` over coded contents.
3. **`ProgramLogic`**: the judgment, interfaces, calls, the coinduction tactic and lifting
   (copy); the history and the temporal registry with a level in each entry; the obligation
   interface with `Obl.inv` over coded contents; claims for `lWP` and their closing (§5.4).
4. **`Trace`**: guarantees at a level and their rules; inference; the temporal formulas, their
   rules and their run lemmas in the design chosen at D2; adequacy; the crash registry with the
   formulas of a promise given by its tag; saved guarantees as agreement on a label.
5. **`LantanaTest`** for these layers, including the tests of idioms (`IrisIdioms`,
   `GuaranteeSaved`, the crash registry tests), which are rows of the boundary log.

**Gate G5.** `Lantana`'s core and its tests build. The adequacy theorems are stated with a level
and no rank. No file imports `Model/Tower`, because none exists.

## Phase 6: HeapLang and its examples

The language first (syntax, semantics, laws, tactics: copy, with the laws and the proof mode
adjusted to the new invariant rules). Then one closed world for the examples, and the examples
in this order, each a row of the boundary log. The 24 ports under `Budget/HeapLang` wait for
Phase 7.

1. **Bodies about the base** (10 files, 3,466 lines): the flag's clients, `CertDischarge`,
   `Coin`, `Nondet`, `NonstrictMove`, the clients of `TicketLock2`.
2. **Temporal formulas inside a body** (3 files, 1,430 lines): `Flag`, `FlagStable`, `Paradox`.
3. **Generic libraries** (5 files, 6,049 lines): `TicketLock2` and its interface form, then
   `TicketLock`, `TicketLockMono`, then `Queue`.
4. **Stored code** (7 files, 3,496 lines): `Task`, `Handoff` and its two clients, `TaskQueue`
   and its two clients, each in the claim form and, where the port has it, the interface form.

**Boundary report 2 and decision point D3.** The log has a row for every HeapLang example. The
owner decides whether ToyMach and the budget framework are worth doing in this version, or
whether the answer is already clear.

## Phase 7: ToyMach, then the budget framework

1. **ToyMach** (25 files, 9,025 lines): the machine, its rules and resources (copy and instance
   edits); the invariants, the era registry and the programs, which depend on the trace layer
   and the crash registry only; its tests. What is done here is what will also be tried on
   MachCSL, so a change that ToyMach needs is recorded as a change that MachCSL will need.
2. **The budget framework**: `Budget/Core` (copy), `Budget/HeapLang` with its 24 example ports,
   `Budget/ToyMach`. The bodies are those of the originals plus first-order fuel, so the work is
   repetition of Phase 6, and it is the part to give to subagents.

**Gate G7.** Everything that the port builds either builds here or has a row in the boundary log
that says why not.

## Phase 8: the account

1. `docs/knowledge-only.md`: what the version is, the core theory as built, and the boundary:
   what carried over, what changed its interface, what was lost, with the yardstick for each
   loss.
2. A comparison with the stratified version on the same examples: side conditions, sizes of
   proofs, what a client of a generic library writes.
3. The proposal's design marks are resolved: each **[design]** statement is replaced by the Lean
   name that realizes it or by the reason it was dropped.
4. The hand-back: branch, head, what builds, the decisions that are still the integrator's.

## Risks to the plan

- **Phase 4 can fail.** It is placed before the large phases for that reason. Its three
  outcomes are spelled out at D2.
- **Instance search for labels** may not scale to the bodies of the obligation model. The
  fallback is to write those labels by hand once, in the core, where the bodies are fixed.
- **Parametric proofs** may spread further than §4.2 expects: a lemma used inside the proof of
  a claim must be stated at an arbitrary knowledge, and so must what it uses. Phase 3, step 3
  is where this shows first; if most of a library ends up parametric, that is a finding for the
  log and for D1.
- **The copies age.** The prototype and the port are both still being changed on their
  branches. Files are copied at `374ca94` and `cce96b1`; a later change there is taken only
  when a phase needs it.

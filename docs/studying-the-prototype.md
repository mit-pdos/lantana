# Studying the prototype: a handoff for the port revision

This note is for the agent who revises the port of Lantana to the model without step-indexing
(branch `agent/no-step-index-port`). It says how to study the prototype (`no-step-index/` on
`agent/no-step-index-theory`) so that it can serve as the model implementation for that
revision: what to set up, in what order to read, what to check for yourself, how the
prototype's notions correspond to the port's, and what not to take from it. That branch
continues `agent/no-step-index-proto`, the branch on which the prototype was first written:
the same package, divided since into a model and a program logic, with HeapLang as their
instance.

It does not repeat the two documents it sits beside, both on the prototype branch.
`no-step-index/README.md` describes the design and maps every claim to a theorem.
`docs/simplifying-the-port.md` is the proposal for the port: what to change and the evidence
for each change. Read this note first; it says when to open each of them.

State described: the prototype on 2026-12-11, after its division into `Core/`, `Lang/` and
`Lib/`, the port at `fd52916`, the trial branch at `126dce0`. On 2026-12-12 the prototype was
reorganized (the tip of its branch): its directories are now `Model/`, `ProgramLogic/`,
`HeapLang/`, `Examples/Model/` and `Examples/ProgramLogic/`, its theory of self-reference was
redesigned on knowledge at a cut (`Model/Knowledge/Cut.lean`), and two examples of the model
with no program were added. The paths, the sizes of files and the checks below are of that
state; the comparison with the port in §1 was measured on 2026-12-11. If a tip has moved, the
commands below still work and the counts may differ.

## 1. What you are looking at

There are four trees, and two of them use the same directory name.

| Tree | Where | What it is |
|---|---|---|
| the prototype | `no-step-index/NoStepIndex/` on `agent/no-step-index-theory` (worktree `/work/wt/lantana-no-step-index-theory`) | 163 files, about 55,000 lines in two parts and an instance: the model (a logic with no later modality and no step index, stratified storage, and the theory of self-reference at one rank), the program logic (one judgment, interfaces, linking), each a core with libraries over it, HeapLang, and examples closed by adequacy, divided as the theory is. Safety only. A lake package of its own. |
| the port's library | `no-step-index/NoStepIndex/` on `agent/no-step-index-port` | 80 files: a fork of the prototype taken on 2026-12-08 (at `d3fe795`) and extended for the port (`Ghost/`, `Mask/`, `Pilot/`). A library of the port's root package. |
| the ported Lantana | `Lantana/`, `LantanaTest/` on `agent/no-step-index-port` | Lantana over the port's library: `lWP`, obligations, fuel, guarantees, the examples. |
| the trials | `agent/no-step-index-port-trials` (no worktree) | the port at `fd52916` plus twenty-one commits: five trials of the proposals, compiled. |

So a file and its counterpart are at different paths: the floor is `Model/Tower/Floor.lean` in
the prototype (487 lines) and `Tower/Floor.lean` in the port's library (74). **In this note a
path without a branch is the prototype's**, relative to `no-step-index/NoStepIndex/`.

How far apart the two libraries were on 2026-12-11, measured at the tips above:

- 56 files of the port's library have a counterpart in the prototype (each at a new path,
  see the README's Layout). None is textually identical; most share 80% to 98% of their
  lines. The ones that diverged most are `ProgramLogic/Judgment/WeakestPre.lean` and
  `HeapLang/HeapLang.lean` (in the prototype these only import the parts),
  `Model/Tower/Floor.lean`, `Model/Tower/FitsFix.lean`, `Model/Tower/Cut.lean`, `Model/Heap/Heap.lean`,
  `Model/Order/BIFix.lean`, `Model/Heap/HeapCam.lean` and `Model/Order/Lattice.lean`.
- 24 files exist only in the port: `Ghost/` (9), `Mask/` (4), `Pilot/` (7),
  `Program/GWeakestPre.lean`, `Program/TotalAdequacy.lean` (in the prototype:
  `ProgramLogic/Judgment/Total/Adequacy.lean`), `Fixpoint/GPacoTest.lean`, `Examples/TraverseCoind.lean`.
- 96 files existed only in the prototype on 2026-12-11. In today's directories: 19 of the
  core (12 in `ProgramLogic/Judgment/`: the parts of the judgment, interfaces, calls, linking,
  implementations, `twp`; `WeakestPre`, `Compose` and `Level` in `ProgramLogic/Level/`;
  `ProgramLogic/Coinduction/Simulation.lean`; `RankLe` and `WorldOrder` in `Model/Tower/`,
  `Model/Inv/WorldOrder.lean`), 8 in `HeapLang/` (the parts of HeapLang, `Adequacy`,
  `TokensAdequacy`), 17 libraries (all of `Model/Tokens/`, `ProgramLogic/Tokens/`,
  `ProgramLogic/Stored/`, `ProgramLogic/Knowledge/` and `ProgramLogic/Scoped/`, the files
  `Knowledge.lean` and `BIKnowledge.lean` of `Model/Knowledge/`, `Model/Labels/Signature.lean`,
  and the two files `Knowledge.lean` of the labels and the contracts, which have since
  dissolved into `Model/Labels/Block.lean` and `Model/Contracts/Antitone.lean`), and 52
  examples. The reorganization of 2026-12-12 added 13 files, none with a counterpart in the
  port: `Cut.lean` and `Tower.lean` of `Model/Knowledge/`, the five files of `Model/Regimes/`,
  `Model/Scoped/Instance.lean`, `ProgramLogic/Coinduction/Closing.lean`, `HeapLang/Scoped.lean`,
  `Examples/Model/Order/MixedFixpoint.lean` and the two files of `Examples/Model/Knowledge/`.

On the port, Lantana imports from the library the model (through `Tower/Saved`, `Tower/Floor`,
`Tower/Cut`), `Mask/`, `Ghost/`, `Inv/Plain`, `Fixpoint/GPaco` and `Fixpoint/BIFix`. It does
not import the library's `Program/`: its judgment `lWP` is defined in
`Lantana/ProgramLogic/WeakestPre.lean`.

That gives the frame for the whole study:

- The prototype's model (`Model/Order/`, `Model/Logic/`, `Model/Algebra/`, `Model/Inv/`,
  `Model/Tower/`, the heap in `Model/Heap/`, the libraries of labels and of contracts)
  has counterpart files in the port's library. What is new there can be **taken as
  files**, after a diff. Its theory of self-reference (`Model/Knowledge/`, `Model/Regimes/`),
  its tokens (`Model/Tokens/`) and the logic of scopes (`Model/Scoped/`) have no counterpart
  there, and mention no program.
- The prototype's program logic (`ProgramLogic/`, but for `ProgramLogic/Coinduction/GPaco.lean`,
  whose counterpart `Fixpoint/GPaco` Lantana imports), HeapLang (`HeapLang/`) and its examples
  have no counterpart that Lantana uses. They are **models to restate** on `lWP`.

What the prototype is not. It has no obligations, fuel, measures, layers, trace guarantees or
fairness: it proves safety, and termination for `twp`. Its masks are predicates on names
(`NSet`), the port's are `CoPset` (`Mask/`). Its language interface and HeapLang are
Iris-Lean's, the port's are Lantana's own (thread identifiers, stuckness). The only evidence
about liveness is the fifth trial, on the trial branch.

## 2. Setup

**Reading without a build.** From any worktree of the repository:

```
git show agent/no-step-index-theory:no-step-index/README.md
git show agent/no-step-index-theory:no-step-index/NoStepIndex/ProgramLogic/Judgment/Judgment.lean
git grep -n "theorem pwp_link" agent/no-step-index-theory -- no-step-index/NoStepIndex
git ls-tree -r --name-only agent/no-step-index-theory -- no-step-index/NoStepIndex/Examples
```

The files can also be read in `/work/wt/lantana-no-step-index-theory`. That worktree belongs to
the prototype's lane: read it, do not edit it, and do not run `lake` or a language server in
it.

**A study worktree**, for goal states, `#check`, `#print axioms` and experiments. This recipe
was tested on 2026-12-11:

```
/work/bin/wt-new lantana proto-study agent/no-step-index-theory
rsync -a /work/wt/lantana-no-step-index-theory/no-step-index/.lake/ \
         /work/wt/lantana-proto-study/no-step-index/.lake/
cd /work/wt/lantana-proto-study/no-step-index && lake build
```

The first line makes `/work/wt/lantana-proto-study` on a new branch `agent/proto-study` at the
prototype's tip, with the dependencies (the package reads them from `../.lake/packages`). The
second copies the prototype's build, which lake reuses: the third line then prints
`Build completed successfully` without compiling anything. Without the copy the
whole package is compiled. Experiments stay on that branch; nothing from it is merged into
the port or into the prototype.

**The checks**, from the package directory, with what each prints (`scripts/check-all.sh`
runs them all):

| Command | Output |
|---|---|
| `lake build` | no warning, no `sorry` |
| `python3 scripts/check-layers.py` | the rules R1 to R5 of its header and the table of the layers: one line per directory with its tier (core, library, instance, examples), its number of modules and the directories it imports, then `layering: ok` |
| `python3 scripts/check-citations.py` | 89 lines, all intended (names of the Rocq proof of concept and of Lantana in comparison tables) |
| `lake env lean scripts/LintAll.lean` | 4 findings, all intended (an instance `HasRank P r` that only fixes a rank) |
| `lake env lean scripts/Axioms.lean` | no axiom declared; the closed theorems depend on `propext`, `Classical.choice` and `Quot.sound` only |

To see what a theorem rests on, put `import NoStepIndex` and
`#print axioms NoStepIndex.TaskQueue.main_safe` in a file and run `lake env lean` on it. The
answer is `[propext, Classical.choice, Quot.sound]` for each of the 87 theorems of the
package whose name contains `safe`, `adequacy` or `soundness`, and the package declares no
axiom.

## 3. How to read a file

The package has two parts, the model (`Model/`) and the program logic (`ProgramLogic/`), each a
core with libraries over it; HeapLang is their instance (`HeapLang/`), and the examples are
divided as the theory is (`Examples/Model/`, `Examples/ProgramLogic/`). The model is the logic,
stratified storage and the theory of self-reference at one rank, consistent knowledge as
knowledge at a cut (`Model/Knowledge/`); blocks of labels, anchored fixed points, strata and
the measure are libraries derived from it. The program logic is the judgment relative to
hypotheses and an interface, with one closing theorem, and adds a guard to the model (README,
"Design"). Consistent knowledge is new since this note was first written; its theory is
`docs/consistent-knowledge.md`, and its licence and claims are in `ProgramLogic/Knowledge/`.
The families of interfaces over tokens and the handles (`CallSpec.family`,
`CallSpec.Implements.family`, `CallSpec.handle`) are there too, in
`ProgramLogic/Knowledge/Licence.lean`, as the licence of a knowledge. A review guide with a
brief on each file, bottom-up, is `docs/no-step-index-review-guide.md`.

The package is too large to read through, and nothing requires it. Every file starts with a
module docstring that says what the file holds and what it builds on. For each file:

1. Read the module docstring.
2. Take the outline:
   `grep -n "^theorem\|^def\|^abbrev\|^class\|^structure\|^instance\|^/-! ##" <file>`.
3. Read the statements that this note or the README names, with their docstrings.
4. Read a proof only when you will have to redo it on `lWP`, and then with goal states in the
   study worktree, not as text.

Conventions that shorten the reading:

- A rule of the program logic is stated once, for `gwp S d J r g E e Φ`: world `(S, d)`,
  interface `J`, a hypothesis `r` usable at once and a hypothesis `g` usable after a step.
  `pwp S d J X` abbreviates `gwp S d J ⊥ X` and has no rules of its own, so `gwp_bind` is the
  bind rule. A plain specification is at the empty hypothesis, written `⊥` or `noHyp`.
- The laws of an interface are instance arguments, asked only where they are used:
  `[J.MaskMono]`, `[J.Composable]`, `[J.PersFrame]`, `[J.NotValue]`. A lemma without such an
  argument holds against every interface.
- Rank side conditions are found by instance search: `[HasRank P r]`, `[J.FitsAt r]`.
  `Fits r P` is the proposition; `HasRank P r` is the class that finds `r`.
- `ProgramLogic/Judgment/WeakestPre.lean`, `ProgramLogic/Judgment/Compose.lean` and `HeapLang/HeapLang.lean` declare
  nothing: they import the parts and give the overview. A citation of one of them means "see
  the parts".
- Names follow `docs/naming.md`, not the Rocq development. A theorem about a closed program
  has `safe` in its name (`main_safe`, `Lock.client_safe`).

## 4. The study, in six passes

Each pass has an aim, what to read (with line counts, to plan by), a way to check yourself,
and what to compare with on the port. After pass 1, pass 2 is independent of passes 3 and 4;
pass 4 builds on pass 3.

### Pass 1: the claims and the boundaries

*Aim:* know what is claimed and what is impossible, before any proof.

*Read:* `docs/stratified-model-and-anchored-fixed-points-digest.md`; in the README, "How to
read this" and "For the port revision"; in `docs/simplifying-the-port.md`, §1 (the six
proposals) and §2 (the four facts they rest on).

Then read the negative results, statements and docstrings only. They say what not to attempt:

| Statement | File | What it rules out |
|---|---|---|
| `floor_invP`, `not_fits_invP` | `Model/Tower/Invariants.lean` | storing the handle of an invariant of rank `r` at rank `r`: it does not fit there, and its floor at `r` is false |
| `not_fits_isQueue` | `Examples/ProgramLogic/Library/LockedQueue.lean` | an element of a queue that owns the queue's handle: the handle does not fit at the rank of the elements (it fits one rank above) |
| `curry`, `no_negative_fixpoint` | `Examples/Model/Basics/NegativeFixpoint.lean` | a proposition equivalent to `□ (P -∗ Q)` of itself, which is what a task that receives its own queue would need |
| `exists_not_entry` | `Examples/Model/Tokens/NoUniversalTable.lean` | a table of propositions of a level that contains all of them |
| `not_invCovariant` | `Examples/ProgramLogic/Basics/InvNotCovariant.lean` | turning an invariant of `P` into an invariant of a weaker `Q` |
| the module docstring of `ProgramLogic/Judgment/Link.lean` | | linking against an interface that is not monotone in the mask (an argument in prose, not a Lean theorem) |

*Check yourself:* for each of the six proposals, name the fact of §2 it rests on and the files
of Lantana it removes.

### Pass 2: storage (proposals 1, 4 and 6)

*Aim:* understand what can be stored where, and why the floor replaces the judgments over a
cut.

*Read:* `Model/Tower/Rank.lean` (204 lines), `Model/Tower/World.lean` (625; the docstring and
`World`, `proj`, `glue`, `sect`), `Model/Tower/Fits.lean` (408), `Model/Tower/HasRank.lean` (396),
`Model/Tower/RankLe.lean` (165), `Model/Tower/Floor.lean` (487), `ProgramLogic/Stored/Judgment.lean` (199),
`Model/Tower/Invariants.lean` (435).

*Statements:* `Fits`, `HasRank`, `RankLe`, `FitsBelow`; `floor`, `floor_intro`, `floor_elim`,
`floor_iff_exists`, `modalityFloor`; `invP_alloc`, `invP_acc`; `pwpAt_floor`.

*Check yourself:* say why `floor r P` asks nothing of `P` while `invP N P` asks for
`HasRank P r`. In the study worktree, step through the proof-mode tests at the end of
`Model/Tower/Floor.lean` (section `FloorTest`) and say why `imodintro` is not available in the last
one.

*Compare with:* the port library's `Tower/Floor.lean`; `IPropAt`
(`Lantana/BaseLogic/IProp.lean`); `InvDomain`, `FullDomain`, `InDomain`
(`Lantana/BaseLogic/FUpd.lean`); `lwpCut` (`Lantana/ProgramLogic/Cut.lean`). On the trial
branch: `no-step-index/NoStepIndex/Tower/FloorModality.lean`, `Tower/RankLe.lean` (the class
is named `RankLeq` there) and the changed `Lantana/HeapLang/Examples/Handoff.lean`. For
universes: the `variable` line of `Model/Tower/World.lean`, `Examples/ProgramLogic/Basics/OrdinalHeap.lean`, and
§8 of the proposal.

### Pass 3: the judgment (proposal 3)

*Aim:* see why one closure gives every structural rule at all hypotheses, and where
coinduction is stated.

*Read, in this order:* `ProgramLogic/Judgment/Core.lean` (419), `ProgramLogic/Judgment/Iface.lean` (316),
`ProgramLogic/Judgment/CallSpec.lean` (291), `ProgramLogic/Judgment/Closure.lean` (430),
`ProgramLogic/Judgment/Judgment.lean` (813); `ProgramLogic/Coinduction/GPaco.lean` (242).

*Statements:* `wpPre`, `wpStep`, `wpClo`, `gwp`, `pwp`; `gwp_bind`, `gwp_strong_mono`,
`iface_gwp`; `gwp_cofix`, `gwp_cofix_indexed`, `gwp_coind`; `wpClo_wcompatible`, `pwp_eq_gfp`,
`pwp_unfold`, `gwp_bind_guarded`.

*Check yourself:* list the constructions that are in the closure `wpClo`, and say why that
makes bind, frame and consequence hold at any `r` and `g`. Say exactly which statements need
`[J.Composable]`.

*Compare with:* `Lantana/ProgramLogic/WeakestPre.lean` (`lwp.pre`, `lwp.step`, `lwp_coind`;
the port's `lWP⟨r, g⟩` already carries the two hypotheses), `Lantana/ProgramLogic/Coind.lean`,
the port library's `Program/GWeakestPre.lean` (which Lantana does not use), and §5 of the
proposal. `ProgramLogic/Coinduction/GPaco.lean` came from the port; the prototype added `gpaco_bot_eq_step`.

### Pass 4: interfaces, calls and linking (proposal 2)

*Aim:* be able to state the linking theorem and what a library owes per operation.

*Read:* `ProgramLogic/Coinduction/Simulation.lean` (171), `ProgramLogic/Judgment/World.lean` (382),
`ProgramLogic/Judgment/Call.lean` (186), `ProgramLogic/Judgment/Link.lean` (453), `ProgramLogic/Judgment/Implements.lean`
(411).

*Statements:* `gpaco_sim`, `gpaco_bot_sim`; `gwp_sim`, `pwp_bot_sim`, `gwp_mono_world`;
`CallSpec.Callable`; `linked`, `linkMap`, `pwp_link_frame`, `pwp_link`,
`CallSpec.pwp_link_call`; `CallSpec.Implements`.

Then follow one small library from end to end, `Examples/ProgramLogic/Library/Lock.lean` (654): `lockCalls`
(the specification of its calls), `Lock.call` (the obligation of one call), `Lock.implements`,
`Lock.callable`, `Lock.client_safe`.

*Check yourself:* state `pwp_link` in words. Say what the two hypotheses do in `Implements`,
and why `pwp_link` asks for `[J.MaskMono]` and `pwp_link_frame` does not.

*Compare with:* on the trial branch, `Lantana/ProgramLogic/Interface.lean` (`LIface`, `lwpI`,
`lwpI_link`, `lwpI_link_closed`, `lwpI_of_lwp_guarded`, `lwpI_cofix`) and
`Lantana/HeapLang/Examples/InterfaceTrial.lean`; §4 of the proposal. The trial does not have
the frame rules of `lwpI` or an indexed coinduction lemma (§10 of the proposal, item 1).

### Pass 5: the level layer, adequacy, and the examples as models

*Aim:* see the form a client writes, and one complete model for each example of Lantana.

*Read:* `ProgramLogic/Level/WeakestPre.lean` (310: `fits_pwp_bot`, `Iface.FitsAt`),
`ProgramLogic/Level/Level.lean` (215: `pwpAt`, `pwpAt_adequacy`), `HeapLang/Adequacy.lean` (98).

Then the examples, by the README's table "The model for each of Lantana's examples". The two
to read whole:

- the task queue: `Examples/ProgramLogic/Library/TaskQueueCode.lean` (154), `LockedQueue.lean` (374),
  `TaskQueue.lean` (884), `TaskQueueClient.lean` (493); then its version with floors,
  `Examples/ProgramLogic/Stored/TaskQueueFloor.lean` (668). The floor version is the closest to proposals 1
  and 2 together: the stored task is the floor of client code against the interface of the
  library that stores it (`storedTask`).
- the handoff: `Examples/ProgramLogic/Stored/StoredCodeFloor.lean` (1018), part B (`isTask`, `send_spec`,
  `recv_spec`, `mainB_safe`).

Read an example in this order: the specification of calls (`…Calls`), the invariant and the
handle, the implementation (`…implements`), the client's specification, the closed theorem.

*Check yourself:* in `TaskQueueFloor.lean`, give the rank of `storedTask`, and say why the
reentrant client needs no class of tasks. Compare with `TaskClass`, `isTaskOf` and
`TaskContract` in `Lantana/HeapLang/Examples/Task.lean` and `putPerm` in `TaskQueue.lean`.

The older examples (`Examples/ProgramLogic/Library/TaskQueue.lean` and its family, the closures table,
`Examples/ProgramLogic/Kernel/Store.lean`) store judgments over a cut with `Fits`. They are instances of
the floor by `pwpAt_floor` and were not rewritten. For new code on the port the floor versions
are the model.

### Pass 6: the trials, or the prototype's statements in Lantana's judgment

*Aim:* for each statement you will rely on, know its form on `lWP` and where the trial stops.

```
git log --oneline fd52916..agent/no-step-index-port-trials
git diff --stat fd52916 agent/no-step-index-port-trials
git show agent/no-step-index-port-trials:Lantana/ProgramLogic/Interface.lean
```

*Read:* §3 to §6 of the proposal with the trial's files open. The second table of its §12 maps
each trial to its files and statements, §10 says where each trial stops, §11 suggests an
order of work. The trials are stacked on one branch; all but the first add files and change
none.

*Check yourself:* pair each prototype statement with its counterpart and note what changed.
For example `pwp_link` with `lwpI_link`, `gwp_cofix` with `lwpI_cofix`, `storedTask` with
`taskAt` and `isTask` of the trial's `Handoff.lean`, `Lock.implements` with `lockX_link`
(`Lantana/HeapLang/Examples/TicketLock2Iface.lean`).

## 5. Concept map

| Prototype | Port at `fd52916` | Note |
|---|---|---|
| `gwp S d J r g E e Φ`, `pwp` (`ProgramLogic/Judgment/Judgment.lean`) | `lWP⟨r, g⟩ e @ s; i; E {{ Φ }}`, which is `Lwp.lwp r g s i E e Φ` (`Lantana/ProgramLogic/WeakestPre.lean`, `Notation.lean`) | the port's judgment has the two hypotheses and no interface; it adds stuckness, the thread identifier and Lantana's liveness machinery |
| the interface `J` (`ProgramLogic/Judgment/Iface.lean`) | none; on the trial branch `LIface` and `lwpI` | proposal 2 |
| `pwp_link`, `CallSpec.Implements` | none; on the trial branch `lwpI_link`, `lwpI_link_closed` | proposal 2 |
| the domain `S`, `cut b`, `pwpAt b J X` (`Model/Tower/IProp.lean`, `Model/Tower/Cut.lean`, `ProgramLogic/Level/Level.lean`) | `InvDomain`, `FullDomain`, `InDomain` (`Lantana/BaseLogic/FUpd.lean`); `lwpCut` (`Lantana/ProgramLogic/Cut.lean`), `lwpCutReg` (`Lantana/Trace/CutReg.lean`) | proposal 1 removes these on the port and stores floors |
| `floor r P`, `modalityFloor` (`Model/Tower/Floor.lean`) | the port library's `Tower/Floor.lean`; on the trial branch `Tower/FloorModality.lean` | proposal 1 |
| `Fits r P`, `HasRank P r` | the same in the port's library; the subtype `IPropAt GF r` (`Lantana/BaseLogic/IProp.lean`) | proposal 4 |
| `RankLe`, `FitsBelow` (`Model/Tower/RankLe.lean`) | `RankLe` in `Lantana/Trace/GuaranteeRules.lean`; `RankLeq` on the trial branch | to be merged (§6.3 of the proposal) |
| the decoder fixed by the class `InvGS` (`Model/Tower/Invariants.lean`) | `InvGS GF` (`Lantana/BaseLogic/FUpd.lean`) over a `WorldSig` | |
| ranks `I` with `[Rank I]` and the base in their own universes (`Model/Tower/World.lean`) | `WorldSig` (`Lantana/BaseLogic/IProp.lean`) with `ULift.{2} Nat` ranks | proposal 6 |
| masks `NSet`, `nspace r N` | `CoPset` (`Mask/` of the port's library) | restate; not interchangeable |
| a stored task: `taskWp` (`Examples/ProgramLogic/Library/TaskQueueCode.lean`), `storedTask` (`Examples/ProgramLogic/Stored/TaskQueueFloor.lean`) | `TaskClass`, `isTaskOf`, `taskAt`, `TaskContract` (`Lantana/HeapLang/Examples/Task.lean`), `putPerm` (`TaskQueue.lean`) | proposal 2 removes the class of tasks |
| coinduction: `gwp_cofix`, `pwp_coind`, `pwp_pcoind` (`ProgramLogic/Judgment/Judgment.lean`) | `lwp_coind` (`Lantana/ProgramLogic/WeakestPre.lean`), `Coind.lean` | proposal 3 |
| adequacy: `pwp_adequacy` (`ProgramLogic/Level/Adequacy.lean`), `pwpAt_adequacy` (`ProgramLogic/Level/Level.lean`) | `Lantana/Trace/Adequacy/` | the prototype's is for safety only |

## 6. What transfers, and how

**Files for the port's library.** `ProgramLogic/Coinduction/Simulation.lean` (new; the trial took it as a
module), `Model/Tower/RankLe.lean`, the laws and proof-mode instances of the floor
(`Model/Tower/Floor.lean`; the trial put them next to the port's file as `FloorModality.lean`, to
be folded in), and the universe generalization of the tower (a change of `variable` lines).
Compare before taking anything:

```
git diff agent/no-step-index-port:no-step-index/NoStepIndex/Tower/Floor.lean \
         agent/no-step-index-theory:no-step-index/NoStepIndex/Model/Tower/Floor.lean
```

Do not overwrite a file of the port's library with the prototype's. The port's copies carry
changes that `Mask/`, `Ghost/` and Lantana depend on, and the prototype's names were revised
on 2026-12-11.

**Statements to restate on `lWP`.** The README's list "What to copy, in dependency order"
(eleven items, from the step functional to the HeapLang instance, then consistent knowledge
and claims). The trial branch has restated part
of it once, in `Lantana/ProgramLogic/Interface.lean`: interfaces as a lattice (`LIface`), the
judgment against an interface with its structural rules and coinduction (`lwpI`,
`lwpI_cofix`), and linking (`lwpI_link`, `lwpI_link_closed`). It has no specifications of
calls, no counterpart of `Callable`, and no algebra of implementations.

**What does not transfer as it is.**

- Whatever depends on the judgment being a greatest fixed point, since a liveness judgment
  mixes least and greatest fixed points: the README's paragraph "What depends on the judgment
  being a greatest fixed point" lists them (unfolding, the guarded bind, fitting over a cut,
  linking, the coinductive closing of claims, the two hypotheses in `Callable` and
  `Implements`).
- Masks and the language (§1).
- The logic of scopes (`Model/Scoped/`, `ProgramLogic/Scoped/`): it needs a program logic that
  is generic in its logic, which the port's is not. Proposal 5 is a direction, not a change.
- The kernels (`Examples/ProgramLogic/Kernel/`): two harts and two processes, fixed.

## 7. Traps

- The same directory name on two branches holds two libraries (§1). Say which branch in every
  note you write.
- The prototype branch also has a directory `Lantana/`. That is the step-indexed Lantana of
  the main line, which the prototype neither imports nor changes. The port's names
  (`InvDomain`, `lwpCut`, `IPropAt`, …) exist only on the port branch.
- The copies of the prototype's documents on the port branch are older (its
  `no-step-index/README.md`, `docs/task-queue-without-step-indexing.md`, the digest, the
  report on contracts). Read documents from the prototype branch.
- Names changed on 2026-12-11: for example `lock_implements` is now `Lock.implements`,
  `fits_iff_floor_eq` is `Fits.iff_floor_eq`, `modality_floor` is `modalityFloor`. An older
  note of yours or of the port's log may cite a name that no longer exists; search with
  `git grep` before concluding that something is missing.
- Two closed theorems with the same statement in different files are two routes to it, kept
  on purpose (README, "Conventions"). They are not duplicates to remove.
- A lemma with `[J.Composable]` is not available against an arbitrary interface. A
  specification of calls taken as an interface without its closure under evaluation contexts
  loses unfolding, fitting over a cut and the guarded bind (§10 of the proposal, item 8).
- In the proposal every claim carries a mark: **[P]** proved in the prototype, **[S]** read
  from the port's sources, **[T]** compiled on the trial branch, **[A]** argued and not
  checked. Treat an **[A]** as a conjecture.
- The prototype says nothing about liveness. Do not infer from a `_safe` theorem here that the
  corresponding liveness statement of Lantana survives a change.

## 8. What the study should leave you with

Before the first change to the port, for each proposal you intend to apply:

1. its statement in the port's terms;
2. the prototype theorem that is its model, and the trial file that restates it;
3. the differences you found between the two;
4. what §10 of the proposal says is not established for it.

How much to study for what: passes 1, 2 and 6 are enough for proposal 1; passes 1, 3, 4 and 6
for proposals 2 and 3; the examples of pass 5 when the corresponding example of Lantana is
redone.

Questions for the owner, not for the documents:

- whether `lWP` itself takes the interface parameter or `lwpI` stays a second judgment (§4 of
  the proposal, "Should `lWP` itself take the parameter?");
- which proposals to apply and in which order (§11 of the proposal is a suggestion);
- the open decisions of §7 of `docs/port-without-step-indexing.md` on the port branch.

Decisions the owner gave to the prototype's lane, to confirm before relying on them: the name
"interface" is kept and the port takes the interface (2026-12-10); the rank type of the
port's `WorldSig` is fixed to ordinals, with `U` generic (2026-12-09).

If you find an error in the prototype, report it to the owner. The prototype branch is not
edited from the port's lane, and the port branch was not touched by the prototype's.

## 9. Where things are recorded

| Question | Where |
|---|---|
| What does the prototype claim, and where is each claim proved? | README, "What is confirmed" |
| In what order do I check the main statements? | README, "How to read this" |
| Which file shows mechanism X? | README, "Where each mechanism is shown" and "Layout" |
| What do I copy, and what is the model for example Y? | README, "For the port revision" |
| What should change in the port, and on what evidence? | `docs/simplifying-the-port.md`, §3 to §8 |
| Where does each trial stop? | `docs/simplifying-the-port.md`, §10 |
| Which file of the trial branch holds what? | `docs/simplifying-the-port.md`, §12 |
| What is the model, in a few pages? | `docs/stratified-model-and-anchored-fixed-points-digest.md` |
| How did the task queue get its interface? | `docs/task-queue-without-step-indexing.md` |
| What is note 3's theory for? | `docs/self-referential-contracts-without-step-indexing.md` |

# NoStepIndex: a separation logic with no step index

A higher-order concurrent separation logic with invariants, higher-order ghost state and a
program logic, built **with no step index and no later modality**, in Lean 4. It rests on two
foundations that do not depend on each other, stratification and consistent knowledge, which
meet in one theorem; above their combination, an open formula language holds the contracts that
libraries verified apart share. The program logic is general in the language, and HeapLang is
its instance. The logic proves safety, and termination with the total judgment; it has no
fairness and no liveness. The package is separate from Lantana. It uses Transfinite Iris-Lean,
at the revision Lantana pins, for its resource algebras, the `BI` interface, the proof mode and
the definition of a language, and none of its step-indexed models. It has no `sorry` and no axiom
beyond `propext`, `Classical.choice` and `Quot.sound`.

## What it is

**Stratification** says where a stored proposition lives. Ghost state of rank `r` stores only
propositions about the world below `r`, so the world is a tower built by recursion on the rank
(`Model/Tower/World.lean`). Rank `r` stores exactly the propositions that *fit* at `r`, those
that cannot tell apart two worlds that agree below `r`, and the meanings of its names (`Fits`,
`storable_iff`). Storage is exact: two saved propositions under one name are equal
(`savedProp_agree`), and an invariant opens to its body, with no later (`invP_acc`).

**Consistent knowledge** says what a proposition means that refers to itself. A specification is
a map `V` on knowledges, with no law, and what is known, `known V`, is the meet of the knowledges
that `V` generates from `⊤`. It is consistent, `known V ≤ V (known V)`
(`Lattice.known_consistent`), and a claim is established by coinduction (`Lattice.known_coind`).
For programs a guard, one step, lets a proof call the claims of its own knowledge
(`Lattice.Consistent.sound`), and a known claim runs (`Claims.known_pwp`).

**Their combination** is one induction: if `V` preserves fitting at `b`, every generated
knowledge fits at `b`, and so does `known V` (`fits_known`, `Model/Combined/Support.lean`). At
`b = succ r`, the names of rank `r` mean what is known while `V` speaks of the ghost state of
rank `r`: a proposition is stored at the rank it refers to. For programs, claims about code that
opens the invariants of rank `r` are stored in them (`Claims.AtLevel.fits_known`).

**The formula language**, one layer above, writes the contracts of a rank as formulas of an open
language: libraries contribute *fragments*, a world chooses them, and a *level* gives each an
algebra. A formula reads at every knowledge as a proposition that fits at `succ r`, with no proof
by its author (`Formula.Level.fits_eval`). A library reasons by the *local reduction law*
(`Formula.Level.reduce`), so it holds at every world that has its fragments, and a *code* carries
a formula with its meaning (`Formula.Encoded`). The pattern follows CRIS-lean (see `NOTICE`).

## Where to read

1. [`docs/two-foundations.md`](../docs/two-foundations.md): the theory, what to expect from the
   code, a glossary.
2. [`docs/consistent-knowledge.md`](../docs/consistent-knowledge.md): consistent knowledge in
   full, with its proofs on paper.
3. [`docs/no-step-index-review-guide.md`](../docs/no-step-index-review-guide.md): every file,
   bottom-up, with what it declares.

## Layout

Paths are relative to `NoStepIndex/`. The table of the layers, with the foundation of each
directory and the directories it imports, is printed by `python3 scripts/check-layers.py`.

- `Model/Order/`: complete lattices, fixed points, fixed points in the logic.
- `Model/Logic/`: upward-closed predicates on a resource algebra, their `BI` instance, ownership.
- `Model/Inv/`: invariants over an abstract registry, the masked update, the flat world.
- `Model/Tower/`: ranks, the tower of worlds, fitting, rank inference, the floor.
- `Model/Ghost/`: ghost state at a rank: components, named state, labels, saved propositions.
- `Model/InvTower/`: invariants in the tower: the registry as ghost state, the names below a rank.
- `Model/Heap/`: the resource algebra of the heap, and the heap as a component of the base.
- `Model/Knowledge/`: what is known, at a cut, its characterization, in the logic.
- `Model/Combined/`: what is known, stored at the rank it speaks of.
- `ProgramLogic/Coinduction/`: coinduction up to a closure, the closing theorem.
- `ProgramLogic/Judgment/`: the judgment over any language, interfaces, adequacy, the total one.
- `ProgramLogic/Ranks/`: the judgment over the names below a rank, and its adequacy.
- `ProgramLogic/Knowledge/`: claims, their positions, replacement; total claims.
- `ProgramLogic/Combined/`: claims in the tower.
- `ProgramLogic/Formula/`: the formula language.
- `HeapLang/`: the instance: the laws of the heap, evaluation contexts, tactics, adequacy.
- `Examples/Model/`, `Examples/ProgramLogic/`: a test of each statement and each stated limit.
- `Theory.lean`: the theory, in the order of the documents; `../NoStepIndex.lean` adds examples.

## Main theorems

The gate checks the axioms of these 53 theorems, which `scripts/Axioms.lean` lists, and of the
20 closed theorems, the statements about executions.

- Ghost state: `own_alloc`, `ownBaseNamed_alloc` (`Model/Ghost/Named.lean`); `ownIn_updV`,
  `not_fits_ownIn` (`Model/Ghost/In.lean`); `dec_native`, `storable_iff`
  (`Model/Ghost/Labels.lean`); `savedProp_alloc`, `savedProp_agree`, `savedPred_agree`
  (`Model/Ghost/Saved.lean`).
- Invariants and the heap: `instRegistry`, `fupd_soundness` (`Model/InvTower/Registry.lean`);
  `fits_fupd` (`Model/InvTower/Below.lean`); `Flat.instRegistry` (`Model/Inv/Flat.lean`);
  `instHeapG` (`Model/Heap/HeapTower.lean`).
- What is known: `Lattice.known_consistent`, `Lattice.known_coind`, `Lattice.same_known`
  (`Model/Knowledge/Knowledge.lean`); `Lattice.knownAt_consistent` (`Model/Knowledge/Cut.lean`);
  `Lattice.knownAmong_generated`, `Lattice.knownAmong_le_known` (`Model/Knowledge/Robust.lean`);
  `known_elim`, `known_coind` (`Model/Knowledge/BIKnowledge.lean`).
- The combination: `fits_known`, `fits_knownAt`, `same_on_support`, `two_routes`
  (`Model/Combined/Support.lean`).
- Positions and replacement: `Claims.known_of_plain`, `Claims.known_of_subWorld`,
  `Claims.stable_call`, `Claims.mixed_intro` (`ProgramLogic/Knowledge/Positions.lean`);
  `Moves.wand`, `Moves.comp`, `Claims.withdraw`, `Claims.deposit`, `Claims.Global.positive`
  (`ProgramLogic/Knowledge/Replacement.lean`).
- The formula language, in `ProgramLogic/Formula/`: `Formula.Level.fits_eval`,
  `Formula.Level.reduce`, `Formula.Level.read_call`, `Formula.Level.run`,
  `Formula.Level.subWorld` (`Formula.lean`); `Formula.Encoded.execute` (`Code.lean`);
  `Formula.Encoded.inv_acc` (`Invariants.lean`); `Formula.Encoded.moves_inv`,
  `Formula.Encoded.moves_read`, `Formula.Level.withdraw`, `Formula.Level.deposit`
  (`Replacement.lean`); `Formula.Level.Above.import_plain` (`Import.lean`).
- Its limits, in `Examples/ProgramLogic/Formula/`: `Formula.PlainNotKnown.not_known_of_plain`,
  `Formula.PlainNotKnown.not_negative_elim_plain`, `Formula.PlainNotKnown.not_mixed_intro_plain`
  (`PlainNotKnown.lean`); `Formula.PlainNotKnownCall.not_known_of_plain_call`
  (`PlainNotKnownCall.lean`); `Formula.NoSameRankImport.not_subWorld_top`
  (`NoSameRankImport.lean`); `Formula.NoRewriteUnderHandle.equal_reading_distinct_tags`
  (`NoRewriteUnderHandle.lean`).

## Using the logic

What a user meets, each with its shortest example.

1. **Codes carry their reading.** A `Formula.Encoded` is built with its meaning by `native`,
   `call`, `node`, `stated`, `fact`, `sep`, `wand`, `disj`, `box`, `forall`, `exists`, `bigSep`,
   `existsData`, `forallData`, `inv`. `Examples/ProgramLogic/Formula/CellList.lean`.
2. **Fragments by instance search.** `FragmentIn`, `AlgebraIn`, `Connectives` and `Handles`
   let `p.sep q` find its slot and algebra. `Examples/ProgramLogic/Formula/Link.lean` adds a
   third party's fragment (`Formula.Link.Conjunction`).
3. **A level in one line.** `Level.ground`, `MaskAt`, `Level.above`; `Level.atLevel` discharges
   the fit obligations of the claims once. `Formula.World.level`
   (`Examples/ProgramLogic/Formula/World.lean`).
4. **Replacement by composition.** One rule of `Moves` per connective and per code, and
   `Level.withdraw`, `Level.deposit` for the meaning of a code. `Formula.Decorator.moves_contract`
   (`Examples/ProgramLogic/Formula/Decorator.lean`).
5. **Rank inference.** `HasRank`, with `RankEq`, `RankLe`, `MaskBelow`, `ProgramRank`, finds the
   rank of what `invP` or `savedProp_alloc_native` stores, and that the heap fits.
   `Examples/Model/Ranks/RankInference.lean`.
6. **The floor in the proof mode.** `imodintro`, `icases`, `iexists` under a floor
   (`Model/Tower/Floor.lean`), the ranks of the hypotheses found by instance search.
   `Examples/Model/Ranks/FloorProofMode.lean`.
7. **Components by instance search.** `GhostIn`, `BaseIn`, `InvIn`, `HeapIn`, and named ownership
   (`own`, `ownBaseNamed`): a library is stated once for every world that holds it.
   `Examples/Model/Ghost/Worlds.lean`, `Examples/Model/Ghost/BaseNames.lean`.
8. **Invariants as in Iris.** `imod invP_acc … with ⟨HP, Hclose⟩` opens an invariant, and the
   masked update is in the proof mode (`Model/Inv/FUpd.lean`).
   `Examples/ProgramLogic/Basics/Nested.lean`.
9. **Call specifications.** A `CallSpec` states the precondition of a call once, with four
   one-line obligations, as an interface (`CallSpec.iface`); `Iface.Composable`, `Iface.MaskMono`,
   `Iface.NotValue` are found by instance search. `Claims.runOne`.
10. **The rules of the judgment.** `elimModal_fupd_gwp` opens an invariant around an atomic step;
    `gwp_cofix`, `gwp_cofix_indexed`, `pwp_pcoind` prove a loop or a server in one step.
    `Modules.MailboxRun.poll` (`Examples/ProgramLogic/Modules/MailboxRun.lean`).
11. **Programs as steps.** Evaluation contexts by instance search (`Reshape`), the tactics
    `hl_pures`, `hl_bind`, `hl_value`, the notation `l ↦ v`.
    `Examples/ProgramLogic/Basics/HeapLangBasic.lean`, the tour of the instance.
12. **Heap laws proved once,** for any pre-fixed point (`HeapLang/Laws.lean`), for `gwp` and
    `twp` (`HeapLang/Total.lean`). `Basics.HeapLangBasic.seq_pwp`, `Basics.HeapLangBasic.seq_twp`:
    one program under both.
13. **Adequacy closed at the instance.** `pwp_adequacy_heap`, `twp_total_heap`, `fupd_soundness`,
    `exists_heap_init`: a closed theorem is one line and names no model.
    `Formula.Factorial.factorial_result` (`Examples/ProgramLogic/Formula/Factorial.lean`).
14. **Knowledge and claims in the proof mode.** `known_intro`, `known_elim`, `Claims.known_intro`,
    `Claims.known_pwp` are entailments; `Level.Above.import_plain` imports a closed result below.
    `Examples/ProgramLogic/Formula/ImportReader.lean`.
15. **Patterns for libraries.** A proof against an interface realized on both foundations
    (`Foundations.Callback.Layout`), contracts as structures of `Prop` (`Modules.Registration`),
    the accessor of a lock (`QueueLibrary.Lock.Access`). `Modules.QueueLink.jobs`, a link.

## Limits

- No proposition `P` is equivalent to `□ (P -∗ False)`
  (`Limits.NegativeFixpoint.no_negative_fixpoint`), and an update of the world is neither
  monotone nor antitone in it (`Limits.WorldUpdate.not_monotone_worldUpd`,
  `Limits.WorldUpdate.not_antitone_worldUpd`): knowledge assumes no law of a validity.
- Storage is predicative: owning ghost state of rank `r` does not fit at `r` (`not_fits_ownIn`,
  `not_fits_savedProp`), nor the handle of an invariant at the rank of its body (`not_fits_invP`).
- Consistency alone does not choose a knowledge (`Lattice.exists_consistent_no_upper_bound`), and
  a validity may have no fixed point, where what is known exists
  (`Foundations.TwoClaims.no_solution`).
- The plain weakest precondition at what is known does not give the known claim
  (`Formula.PlainNotKnown.not_known_of_plain`, `Formula.PlainNotKnownCall.not_known_of_plain_call`);
  no import within one rank (`Formula.NoSameRankImport.not_subWorld_top`); no rewriting under a
  handle (`Formula.NoRewriteUnderHandle.equal_reading_distinct_tags`).
- Registration quantifies over every decoder: a callback that opens its own invariant is queued as
  a known claim (`Modules.QueueLink.scheduleExchange`), and the mailbox, on ranks alone, has no
  registration (`Modules.MailboxLimit.no_registration`).
- The claims of the formula language are of partial correctness only.

Not done:

- No example uses `Encoded.moves_inv`, `Level.negative` or `Claims.Global.negative`.
- The postcondition of a claim of codes is read at a global knowledge by hand (`Encoded.read`).
- `Encoded.existsData` and `Encoded.forallData` quantify one universe below the carrier only.
- Nothing finds `Moves` by instance search.

## How to check

From `no-step-index/`: `lake build` builds the package (its dependencies are read from
`../.lake/packages`), and `scripts/check-all.sh` runs seven steps, each of which can fail:

1. the build, with no warning and no `sorry`;
2. the layering (`scripts/check-layers.py`): the model reaches no program logic, the program logic
   no object language, each directory imports exactly its row of the table, `Model/Knowledge/`
   assumes no monotonicity outside its monotone case, the two foundations stay apart, and the
   root files import every module;
3. the citations (`scripts/check-citations.py`): every declaration and path cited in a comment of
   the package, in this file and in the three documents above exists;
4. the review guide lists every file once, with its length (`scripts/check-guide.py`);
5. Batteries' linters report exactly the findings listed in `scripts/LintAll.lean`;
6. no axiom is declared, nothing uses `sorry`, the closed and the main theorems use `propext`,
   `Classical.choice`, `Quot.sound` only (`scripts/Axioms.lean`), and its main theorems are these;
7. the naming lint reports exactly the findings of `scripts/naming-allow.txt`, each with its
   reason (`scripts/naming-lint.sh`).

## Conventions

- Paths in comments and documents are relative to `NoStepIndex/`.
- The theory declares in `NoStepIndex`, an example in `NoStepIndex.<Directory>.<File>`, and the
  documents cite an example so (`Knowledge.StoredTask.main_safe`). One exception, as the pattern of
  a third party's fragment: `Formula.Encoded.and` (`Examples/ProgramLogic/Formula/Link.lean`).
- Names follow Iris-Lean's conventions, which are Mathlib's (`docs/naming.md`).
- A module docstring says what its file declares; a docstring is there only where the name and
  the statement do not say it.

## Provenance

The design comes from notes on ordinal levels
(`ordinal-semantic-levels-for-higher-order-separation-logic.md`), on positive recursion
(`positive-recursion-and-wp-inside-invariants.md`) and on relational tests
(`fixed-points-of-relational-tests.md`), and from the proposals of separate foundations and of a
formula language (`separating-lantana-foundations.md`, `lantana-two-foundations-proposal.md`,
`lantana-cris-syntax.md`), kept as [records](../docs/history/no-step-index/README.md).

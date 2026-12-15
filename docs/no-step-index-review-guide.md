# Review guide: the package without step-indexing

Every Lean file of `no-step-index/` (library `NoStepIndex`) once, with its length and what it
declares. Read `no-step-index/README.md` first, then `docs/two-foundations.md`, the theory;
`docs/consistent-knowledge.md` gives the knowledge foundation in full.

- **Order.** The model, then the program logic, each from the directories that use neither
  foundation through ranks and knowledge to their combination, and last the formula language;
  then the instance, `HeapLang/`, and the examples in the same order. In the theory a directory
  imports only directories listed before it.
- **Foundations.** Under each heading of the theory, the foundation of the directory, which
  `scripts/check-layers.py` checks (R6): *common* (neither), *ranks*, *knowledge* or *combined*.
  Each module of the two `Foundations/` directories and of `Examples/ProgramLogic/Modules/` has
  its own, in its row or in the introduction of its directory.
- **The mark ★.** The 23 files marked ★ (5,146 lines) carry the design: the definitions and
  rules of each foundation, the judgment, the coinduction that closes it and the closing of a call
  specification, claims, where the foundations meet, the core of the formula language
  (`Formula.lean`, `Code.lean`), adequacy from the empty heap (`HeapLang/Adequacy.lean`), and the
  seven examples of the two `Foundations/` directories. Read them first; the others are libraries
  on them and tests.
- **Rows.** Paths are relative to `no-step-index/NoStepIndex/`, and a row's to its directory.
  Names drop `NoStepIndex.`, and `Formula.` in the formula language; a declaration of an example
  is named with its directory and file (`Knowledge.StoredTask.main_safe`). Read a file's module
  docstring, then the statements its row names. The closed theorems of the HeapLang examples on
  the tower rest on `pwp_adequacy_heap` or `twp_total_heap` (`HeapLang/Adequacy.lean`).

## How to check

From `no-step-index/`, `scripts/check-all.sh` builds the package (123 files, 23,024 lines: 71
files of the theory, 14,150 lines, and 52 examples, 8,874 lines) and runs the checks below; it
ends with `all checks passed`.

| Step | What it establishes |
|---|---|
| `lake build` | everything compiles, with no warning and no `sorry` |
| `scripts/check-layers.py` | the layering, the foundation of each directory and of each listed module (R6), and the two root files (R7) |
| `scripts/check-citations.py` | the declarations and the paths cited in the comments, in the README, in the two documents and in this guide exist |
| `scripts/check-guide.py` | this guide lists every file once, with its length (`--fix` rewrites the numbers) |
| `scripts/LintAll.lean` | Batteries' linters: three findings, all intended, an instance argument `HasRank P r` that only fixes a rank (`invP`, `Ghost.Saved.AuthPtr.mpropAuth`, `Ghost.Saved.AuthPtr.mprop`) |
| `scripts/Axioms.lean` | no axiom is declared, and the 23 closed theorems (a name that contains `safe`, `adequacy` or `soundness`) and the 50 main theorems (`mainTheorems`, the list of the README) use only `propext`, `Classical.choice` and `Quot.sound` |
| `scripts/naming-lint.sh` | the names follow the conventions, but for the findings of `scripts/naming-allow.txt`, each with its reason |

### The root (1 file, 91 lines)

`NoStepIndex.lean`, beside the directory, imports `Theory.lean` and the examples.

| File | Lines | What it declares |
|---|---|---|
| `Theory.lean` | 91 | Imports every module of the theory (`Model/`, `ProgramLogic/`, `HeapLang/`) in the order of `docs/two-foundations.md`: the base, stratification, consistent knowledge, the combination, the formula language, the instance. |

## 1. The model

`Model/` is the logic, the tower, ghost state, invariants, knowledge, and where knowledge meets
the tower, with no notion of a program.

### `Model/Order/` (1 file, 303 lines)

*common.* Complete lattices and their fixed points.

| File | Lines | What it declares |
|---|---|---|
| `Lattice.lean` | 303 | Complete lattices (`Lattice.CompleteLattice`; instances: `Prop`, functions, any BI by entailment) and monotone maps (`Lattice.Monotone`); Knaster–Tarski (`Lattice.lfp`, `Lattice.gfp`, `Lattice.lfp_ind`, `Lattice.gfp_coind`, `Lattice.gfp_unfold`) and its closure form (`Lattice.gfp_mem_of_sInf_closed`, `Lattice.lfp_mem_of_sSup_closed`); on families of propositions the order is pointwise entailment (`Lattice.pi_le_iff_entails`), which the proof mode reads as entailment (`Lattice.asEmpValid_le`), and the lattice operations are pointwise (`Lattice.pi_sup_eq`, `Lattice.pi_inf_eq`, …). |

### `Model/Logic/` (3 files, 773 lines)

*common.* The base logic, with no step index, and ownership through a component.

| File | Lines | What it declares |
|---|---|---|
| `Pred.lean` | 246 | `Pred M`: the upward-closed predicates on a unital resource algebra that hold only at valid elements; the connectives, the basic update and ownership (`Pred.ownM`), each with a characterization (`Pred.sep_holds`, `Pred.bupd_holds`, …). The later modality is `True`. |
| `BI.lean` | 184 | `Pred M` is a separation logic (`Pred.instBI`, with the basic update `Pred.instBIUpdate`), so the proof mode of Iris-Lean applies; it is sound: a valid pure proposition, alone or under a basic update, is true, and `False` is not valid (`Pred.pure_soundness`, `Pred.bupd_soundness`, `Pred.consistency`). |
| `Own.lean` | 343 | Updates for the validity without an index (`UpdV`, `UpdV.of_update`), the laws of ownership and its basic update (`Pred.bupd_ownM_updV`); components (`Component`, `Component.refl`, `Component.left`, `Component.right`, `Component.comp`) and ownership through one, with its laws proved once (`ownOf`, `ownOf_op`, `ownOf_valid`, `ownOf_updV`, `ownOf_update`); ghost names and ownership under a name (`GName`, `ownNamed`), allocated for an element that may depend on the fresh name (`ownNamed_alloc`). |

### `Model/Inv/` (10 files, 1536 lines)

*common.* Invariants over an abstract registry, with no rank. Its two models are the tower
(`Model/InvTower/`) and a flat world (`Flat.lean`).

| File | Lines | What it declares |
|---|---|---|
| `Registry.lean` | 86 | Sets of names (`NSet`) and the interface `Registry PROP Nm K` that invariants are written against: the atoms `tag`, `ownE`, `ownD`, `pend`, the labels a name admits (`admits`), and ten laws. A label is raw data, read by a decoder that is a parameter of world satisfaction. |
| `NSet.lean` | 108 | The laws of union, difference, disjointness and inclusion of sets of names (`NSet.diff_union_of_subset`, …), and infinite sets, the freshness hypothesis of allocation (`NSet.Infinite`, `NSet.infinite_univ`, `NSet.infinite_even`). |
| `Cell.lean` | 107 | `Cell K`, the resource of one invariant name: a one-shot label, a disabled and an enabled token (`Cell.fresh`, `Cell.tag`, `Cell.dis`, `Cell.en`), with the laws the registry needs (`Cell.tag_agree`, `Cell.fresh_update_tag`). |
| `Slots.lean` | 174 | `Slots K`, a cell for every name, shared by both models: one cell (`Slots.single`), the enabled tokens (`Slots.enF`), the unregistered cells (`Slots.pendF`), with the laws the registry asks of them. |
| `WSat.lean` | 262 | World satisfaction `wsat S d` over a domain `S` at a decoder `d` (`wsatEntry`: closed with its body, or open): opening and closing (`ownI_open`, `ownI_close`), allocation with a label that depends on the name (`ownI_alloc_dep`), the split of a domain (`wsat_union`), locality of the decoder (`DecAgree`, `wsat_congr_on`). |
| `FUpd.lean` | 286 | The masked update `fupd S d E₁ E₂ P`, with no except-zero: the laws of Iris's fancy update (`fupd_trans`, `fupd_frame_right`, `fupd_mask_subset`, …), a larger domain (`fupd_lift`, `fupd_mono_domain`), locality (`fupd_congr_on`), the instances for `imod` and `imodintro`. |
| `Invariants.lean` | 179 | `inv N c`: allocation at a fresh name of `N` with a label that may mention the name, from a body established once the name and its tag are known (`inv_alloc_dep`), so the body may store an update at the mask without that name; at a fixed label from a body that may use its own handle (`inv_alloc_self`), or from the body alone (`inv_alloc`); opening, which yields the body itself (`inv_acc`). |
| `Soundness.lean` | 96 | The model half of adequacy: a basic update of a pure fact proves it (`BUpdPure`), masked updates of pure facts give their conjunction (`fupd_pure_forall`); in any `Pred M` with a registry, the premise of adequacy (`Initial S P`: `P` holds in some world together with the registry at its start), from which a pure fact under a masked update from the full mask is true (`fupd_soundness_of_holds`). |
| `WorldOrder.lean` | 90 | The order on worlds `(S, d)` (`SubWorld`): a larger domain at a decoder that agrees on the labels of the smaller one (`SubWorld.of_subset_decAgree`); masked updates and the accessor of an invariant move along it (`SubWorld.fupd_mask`, `SubWorld.inv_acc`). |
| `Flat.lean` | 148 | The registry on a flat world `B × Slots K`, with no rank: ownership of base and slots through the two components of the product (`Flat.ownB`, `Flat.ownR`), the model (`Flat.instRegistry`), the premise of adequacy from a valid base (`Flat.initial_ownB`) and adequacy of masked updates (`Flat.fupd_soundness`, `Flat.fupd_soundness_mask`). Labels are first-order, so there is no native storage. |

### `Model/Tower/` (7 files, 1217 lines)

*ranks.* The stratified world, the storage test and rank inference (`docs/two-foundations.md`,
"The first foundation: stratification").

| File | Lines | What it declares |
|---|---|---|
| `Rank.lean` | 76 | `Rank`: a well-founded linear order with a maximum, a least rank and successors, on the order classes of core Lean, whose lemmas (`Std.*`) and maximum (`max`) it keeps; the laws of the successor (`Rank.lt_succ_iff`, `Rank.succ_le_iff`); the instances `Nat` and the ordinals. |
| `World.lean` | 365 | ★ The tower, by well-founded recursion on the rank: `Carrier B GF r`, the raw predicates on the world below `r` (`Hlt`), and `World I B GF`, a base and the ghost state `GF` at every rank, with no law asked of `GF`; the maps `proj`, `sect`, `glue` and the point elements (`World.point`, `World.base`), with their laws; those of `World.base` are the laws of the component of the base (`Component.base`). |
| `IProp.lean` | 34 | `IProp I B GF`, the one type of propositions: predicates on the whole world, with no rank; a resource below a rank (`LivesBelow`). |
| `Fits.lean` | 358 | ★ The storage test `Fits r P`: `P` observes only the world below `r`. It is exact (`Fits.iff_exists_lift`, `lift_repr`) and closed under every connective (`Fits.sep`, `Fits.wand`, `Fits.bupd`, …); ownership below `r` fits (`fits_ownM`), and what holds at a point world of rank `r` and not at the unit does not fit at `r` (`not_fits_of_point`). |
| `HasRank.lean` | 223 | Rank inference: `HasRank P r`, a rank at which `P` fits, found by instance search with one instance per connective and atom (through `RankEq`); `RankLe a b`, ranks compared by instance search. |
| `Floor.lean` | 78 | `floor s P`, `P` read on the world truncated below `s` (`floor_holds_sect`): the greatest proposition below `P` that fits at `s`. It fits (`fits_floor`), entails `P` (`floor_elim`), is entailed by every context that fits at `s` and entails `P` (`floor_intro`), is monotone (`floor_mono`), and is the identity exactly on what fits (`floor_of_fits`, `Fits.iff_floor_eq`). A notion of the model, not an operation of proofs: it states limits (`floor_invAt`, `floor_of_entails_exists_tag`) and characterises fitting; no decoder needs it (`DecBelow`). |
| `FitsFix.lean` | 83 | Fixed points of an operator that preserves fitting fit (`fits_gfp`, `fits_lfp`), also when it does so only at some indices (`fits_gfp_of`, `fits_lfp_of`). |

### `Model/Ghost/` (5 files, 659 lines)

*ranks.* Ghost state in the tower: its two components, the base and the ghost state of a rank,
names in them, labels and saved propositions. Every ownership is `ownOf` at a component, with the
laws of `Model/Logic/Own.lean`; what is proved here is where each fits.

| File | Lines | What it declares |
|---|---|---|
| `In.lean` | 168 | The ghost state of rank `r` is a component of the world (`Component.point`); `GhostIn F GF` puts `F` into the world's `GF` at every carrier, by instance search, so a world is a product of libraries (`GProd`); ownership of a component at a rank (`ownIn`), which fits above `r` and not at `r` (`fits_ownIn`, `not_fits_ownIn`), and at all ranks at once (`ownGhostIn`). |
| `Base.lean` | 72 | First-order ghost state: the base is a component of the world, the left factor of the product (`Component.base`); ownership of the base (`ownBase`) and of a component `Component A B` of it (`ownBaseIn`), which fits at every rank (`fits_ownBaseIn`); a base that is a product (`ownBase_pair`). |
| `Named.lean` | 84 | Named ghost state (`ownNamed`) in the tower: at a rank (`GNamed`, `own`), which fits above its rank and not at it (`fits_own`, `not_fits_own`), and in the base (`BNamed`, `ownBaseNamed`), which fits at every rank (`fits_ownBaseNamed`). |
| `Labels.lean` | 134 | ★ Labels and decoders: a label of rank `r` is a proposition of lower rank or a name (`LabelAt`); `dec D` reads it; `Stratified D` (`fits_dec`); what a rank stores is what fits at it and the meanings of its names (`Storable`, `storable_iff`, `native_exact`). |
| `Saved.lean` | 201 | ★ Saved propositions and predicates (`savedProp D r γ P`, `savedPred`): allocation is a basic update and agreement is equality, with no later (`savedProp_alloc`, `savedProp_agree`, `savedProp_alloc_native`); one of rank `r` does not fit at `r` (`not_fits_savedProp`). |

### `Model/InvTower/` (4 files, 926 lines)

*ranks.* The registry as ghost state of the tower, and invariants in the form a client writes.

| File | Lines | What it declares |
|---|---|---|
| `Registry.lean` | 348 | The ghost state of invariants (`RegF`: the slots at each rank), the worlds that have it (`InvIn`), the names below a rank (`below b`); the model of the interface (`instRegistry`); ownership of a valid base is the premise of adequacy (`initial_ownBase`), so masked updates are sound (`fupd_soundness`, `fupd_soundness_mask`). |
| `Below.lean` | 224 | What lives over the names below `b` fits at `b`: the atoms and invariants (`fits_tag`, `fits_inv`; the floor at `r` of what owns a tag of rank `r` is `False`, `floor_of_entails_exists_tag`), world satisfaction at a decoder that fits below `b` (`DecBelow`: the meaning of every label of a rank below `b` fits at `b`; `fits_wsat`), masked updates (`fits_fupd`). A stratified interpretation fits below every rank (`DecBelow.of_stratified`, an instance); `dec D` fits below `b` when the names of the ranks below `b` mean what fits at `b` (`DecBelow.dec_of_fits`), as for a decoder that reads a knowledge that fits at `b`. Masks below a rank and rank inference for masked updates (`MaskBelow`, `HasRank.fupd`). |
| `Invariants.lean` | 270 | ★ What a client writes: the invariant at a label of rank `r` (`invAt N r x`), allocated from a body that may use its own handle and opened with no later (`invAt_alloc`, `invAt_acc`), or allocated at a label that depends on the fresh name (`invAt_alloc_dep`); its two cases, `invP N P`, whose rank is found for `P`, and `invU N r u` for a name (`invP_alloc`, `invP_acc`, `invU_alloc`, `invU_acc`, `invU_alloc_self`); a handle does not fit at the rank of its body (`floor_invAt`, `not_fits_invAt`). |
| `WorldOrder.lean` | 84 | The order on worlds in the tower: decoders that agree below a rank (`decAgree_dec`), the names below a larger rank (`subWorld_below`, `subWorld_below_dec`). |

### `Model/Heap/` (3 files, 770 lines)

*ranks*; `HeapCam.lean` and `Heap.lean` use neither foundation. The heap, ghost state in the base.

| File | Lines | What it declares |
|---|---|---|
| `HeapCam.lean` | 393 | The heap algebra `HeapCam Loc Val`: fractional points-to with an authority (`HCell`, `HeapCam.auth`, `HeapCam.fragFrac`), its laws, and its frame-preserving updates (`HeapCam.auth_op_frag_update`, `HeapCam.auth_alloc_update`). |
| `Heap.lean` | 143 | The heap interface `HeapG` over any logic: the heap interpretation and fractional points-to, with their laws as fields, and the derived laws (`HeapG.pointsTo_exclusive`, `HeapG.pointsTo_combine`). |
| `HeapTower.lean` | 234 | Its model, for any base that has the heap algebra as a component (`HeapIn`, `instHeapG`), all at rank zero (`HasRank.pointsTo`); the initial resources of a run (`heapInit`, `ownBase_heapInit`, `exists_heap_init`). |

### `Model/Knowledge/` (6 files, 556 lines)

*knowledge.* Consistent knowledge, with no law of the validity (`docs/two-foundations.md`, "The
second foundation: consistent knowledge"; `docs/consistent-knowledge.md`, "Order theory").

| File | Lines | What it declares |
|---|---|---|
| `Knowledge.lean` | 157 | ★ Read it whole. Consistent knowledges (`Lattice.Consistent`), the generated, or global, ones (`Lattice.Generated`), and what is known (`Lattice.known`), the least of them (`Lattice.Generated.known_le`): consistent (`Lattice.known_consistent`), introduced by coinduction (`Lattice.known_coind`), dependent on the validity only at the generated knowledges (`Lattice.same_known`); two consistent knowledges need not have a consistent upper bound (`Lattice.exists_consistent_no_upper_bound`). |
| `Cut.lean` | 80 | Knowledge at a cut, `Lattice.knownAt u V`, what is known in the world closed at `u` (`Lattice.cutAt`): below the cut and consistent (`Lattice.knownAt_le`, `Lattice.knownAt_consistent`); every consistent knowledge is one (`Lattice.consistent_iff_exists_knownAt`). What is known (`Knowledge.lean`), its rules in a logic (`BIKnowledge.lean`) and the claims (`ProgramLogic/Knowledge/Claims.lean`) do not import it. |
| `Robust.lean` | 137 | Why this knowledge: what is known is the greatest robust knowledge among the generated ones (`Lattice.Robust`, `Lattice.knownAmong_generated`), and no class of admissible knowledges closed under the validity and meets knows more (`Lattice.knownAmong_le_known`); with every knowledge admissible, the monotone envelope (`Lattice.env`, `Lattice.exists_gfp_env_ne`). |
| `BIKnowledge.lean` | 72 | ★ The same on families `C → PROP` of a logic, where the rules of the lattice are entailments claim by claim, and the rules that say more there: introduction (`known_intro`, `known_iff`), coinduction for one claim and along a map of claims (`known_fix`, `known_coind_map`), and what is known is valid where every claim is `True` (`known_elim_true`). |
| `Monotone.lean` | 43 | A monotone validity: what is known is the greatest fixed point (`Lattice.known_generated_eq_gfp`); at a closed cut it is an exact solution (`Lattice.knownAt_eq_apply_of_monotone`), at the least closed cut the least fixed point (`Lattice.knownAt_lfp`). |
| `Measure.lean` | 67 | The measured validity: a claim may use the claims below it in a well-founded order (`Lattice.measured`); a knowledge consistent for it entails the judgment (`Lattice.le_of_le_measured`), the closing that the model has. |

### `Model/Combined/` (1 file, 128 lines)

*combined.* Where knowledge meets the tower (`docs/two-foundations.md`, "How they combine: one
induction").

| File | Lines | What it declares |
|---|---|---|
| `Support.lean` | 128 | ★ Read it whole. A validity that preserves fitting at `b` has global knowledges that fit at `b` (`fits_generated`), so what is known fits (`fits_known`), also at a cut that fits (`fits_knownAt`); a validity that agrees with it at the knowledges that fit knows the same (`same_on_support`); what is known is stored by a name and natively (`two_routes`). |

## 2. The program logic

`ProgramLogic/`, general in the object language, is one weakest precondition against a call
specification, the closing of a call specification and adequacy, claims about stored code with
their guard, and the formula language.

### `ProgramLogic/Coinduction/` (1 file, 338 lines)

*common.* Parameterized coinduction, simulation and the closing theorem.

| File | Lines | What it declares |
|---|---|---|
| `GPaco.lean` | 338 | ★ The parameterized greatest fixed point (`Lattice.pgfp`) and `Lattice.gpaco F clo r g`: coinduction with a hypothesis `r` usable at once and `g` usable after a step, up to a closure (`Lattice.gpaco_base`, `Lattice.gpaco_step`, `Lattice.clo_gpaco_le`, `Lattice.gpaco_cofix`); for a weakly compatible closure, at the empty hypotheses the greatest fixed point (`Lattice.WCompatible`, `Lattice.gpaco_bot`); simulation along an adjunction whose left adjoint maps one closure into the other (`Lattice.gpaco_sim`), and from a `gpaco` at the empty hypotheses, for a closure that need not be compatible (`Lattice.gpaco_bot_sim`); at the identity, `Lattice.gpaco_le_gpaco` and the closing theorem (`Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`). |

### `ProgramLogic/Judgment/` (9 files, 2675 lines)

*common.* The weakest precondition, over an abstract registry and any decoder, against any call
specification, the closing of a call specification, and adequacy.

| File | Lines | What it declares |
|---|---|---|
| `Core.lean` | 422 | The parameters of a program logic (`ProgramG`) and the step functional `wpPre S d`, Iris's with the laters dropped: monotonicity (`wpPre_monotone`), a step under an evaluation context with a frame, at a larger mask and in a larger world (`wpPre_bind`), of which the monotonicity in the world is a case (`wpPre_mono_world`), the empty evaluation context and the composition of two (`context_id`, `context_comp`), pure steps (`wpPre_pure_step`), the laws of a fixed point and of a pre-fixed point (`wpPre_fp_step_inv`, `wpPre_fp_lift_atomic_step`). |
| `CallSpec.lean` | 240 | `CallSpec`: the operations a program uses and does not implement, as the specification of calls, with four laws as fields (`CallSpec.mono`, `CallSpec.wand`, `CallSpec.not_value`, `CallSpec.mask_mono`); the empty one, with no call, the union, whose calls are those of either (`CallSpec.union_call`), and the order, of which the union is the least upper bound (`CallSpec.empty_le`, `CallSpec.le_refl`, `CallSpec.le_trans`, `CallSpec.le_union_left`, `CallSpec.le_union_right`, `CallSpec.union_le`); a call in an evaluation context (`CallSpec.call`), none at a value (`CallSpec.call_not_value`), and a call under a context, at a larger mask, with a frame, what the closure asks of a call (`CallSpec.call_bind`); the family over tokens, the form of the licence of a knowledge (`CallSpec.family`). |
| `Closure.lean` | 394 | One step against a call specification `J`, a step of the program or a call of `J` (`wpStep`): against `∅` a step of the program (`wpStep_empty`), monotone in `J` (`wpStep_mono_iface`) and in its world, mask and postcondition (`wpStep_mono_world_post`), with bind and weakening under it (`wpStep_bind`, `wpStep_weaken`: `wpPre_bind` under a step of the program, `CallSpec.call_bind` under a call); the closure under bind, weakening and a masked update (`wpClo`), which does not depend on `J`, weakly compatible with the step at every `J` (`wpClo_wcompatible`). |
| `Judgment.lean` | 532 | ★ The judgment `gwp S d J r g E e Φ` against a call specification `J`, and `pwp`, at the empty hypothesis; from five laws of `gpaco`, the rules against every call specification: a call (`call_gwp`), bind, consequence, updates (`gwp_bind`, `gwp_wand`, `fupd_gwp`) and coinduction (`gwp_cofix`, `gwp_cofix_indexed`, `pwp_pcoind`); at every call specification the greatest fixed point (`pwp_eq_gfp`, `pwp_unfold`), so the continuation of an expression that is not a value may use the guarded hypothesis at once (`gwp_bind_guarded`); against the empty one a fixed point of the step alone (`pwp_empty_fp`), which gives the rule of atomic expressions (`gwp_atomic`). |
| `World.lean` | 151 | Simulation along an adjunction into another complete lattice (`gwp_sim`, by `Lattice.gpaco_sim`); monotonicity in the domain, the decoder, the interface, the hypotheses and the mask at once (`gwp_mono_world`), by simulation at the identity (`Lattice.gpaco_le_gpaco`); the move to a larger world (`pwp_weaken`); `pwp` as `gpaco` (`pwp_bot_eq_gpaco`), the form in which a call specification is closed. |
| `Call.lean` | 118 | ★ The rule of a call of a call specification `C`, against every call specification that contains `C`, at all hypotheses (`CallSpec.gwp_call_le`). The closing of `C` over an ambient call specification `J`: one step against `C ∪ J`, into a family with the law of bind, is one against `J` when each call of `C` takes one (`CallSpec.wpStep_union`), so if each call of `C` takes one step against `J` into the judgment against `C ∪ J`, that judgment is one against `J` (`CallSpec.wpStep_close`, `CallSpec.pwp_close`, by the closing theorem of `gpaco`). |
| `Adequacy.lean` | 300 | Adequacy, for any language: inside the logic, the weakest preconditions of a thread pool (`wptp`) are preserved by steps (`wptp_steps`) and give progress and the postconditions (`wptp_progress_steps`, `wptp_postconditions`); in any `Pred M` with a registry, from a premise that is initial (`Initial`), no thread of a reachable thread pool is stuck and a value of the main thread satisfies the postcondition (`pwp_adequacy`, `pwp_strong_adequacy`, `pwp_progress`). |
| `Total/Judgment.lean` | 216 | `twp`, the least fixed point of the step: induction (`twp_ind`), bind and consequence (`twp_bind`, `twp_wand`); a total judgment is one against every interface (`twp_gwp`). |
| `Total/Adequacy.lean` | 302 | Termination: the total weakest precondition of a thread pool (`twptp`, `twptp_ind`), closed under concatenation (`twptp_app`), from that of a thread (`twp_twptp`), gives strong normalization (`twptp_total`); in any `Pred M` with a registry, from an initial premise, a total judgment terminates (`twp_total`). |

### `ProgramLogic/Ranks/` (1 file, 264 lines)

*ranks.* The judgment in the tower.

| File | Lines | What it declares |
|---|---|---|
| `WeakestPre.lean` | 264 | Reuse below a larger rank (`gwp_below_mono`, `pwp_weaken_below`); a configuration below `b`, whose mask lies below `b` and whose postcondition fits at `b` (`ConfBelow`), and a family that fits at `b` at those (`FitsConf`); a call specification that preserves fitting at `b` (`CallSpec.FitsAt`; the empty one and the union of two, `CallSpec.FitsAt.empty`, `CallSpec.FitsAt.union`), whose calls preserve the families that fit (`fits_call`); a judgment over the names below `b` fits at `b` (`fits_twp_of`, `fits_pwp_of`), for `pwp` against a call specification that preserves fitting; rank inference for judgments at a decoder that fits below the rank (`ProgramRank`, `DecBelow`, `HasRank.pwp`, `HasRank.twp`). |

### `ProgramLogic/Knowledge/` (4 files, 1049 lines)

*knowledge.* Claims about stored code (`docs/consistent-knowledge.md`, "Claims"), positions and
replacement (`docs/two-foundations.md`, "Positions and replacement").

| File | Lines | What it declares |
|---|---|---|
| `Claims.lean` | 439 | ★ A family of claims (`Claims`); the licence of a knowledge, a call specification (`Claims.runSpec`, `Claims.gwp_run`), joined with an ambient call specification `J`, the operations that the claims call and do not implement (`Claims.iface`); validity, one step of the judgment against `J`, a step of the program or a call of `J`, into the judgment against `Claims.iface` (`Claims.valid`, `Claims.valid_of_wpPre`), the step being the guard (`Claims.pwp_of_claim`); a consistent knowledge implements its licence (`Claims.Consistent.runSpec_step`), so the closing of a call specification removes it (`Claims.Consistent.wpStep_iface`, `Claims.Consistent.pwp_close`); what is known (`Claims.known`), proved at every global knowledge (`Claims.known_intro`, `Claims.known_fix`), is a judgment against `J` (`Claims.known_pwp`), with a rule of consequence (`Claims.known_consequence`); it runs in a larger world (`Claims.known_gwp_weaken`), and is known for another family over a larger world when each call of `J` is a call of the other's ambient specification or a run of one of its known claims (`Claims.known_le_known`). |
| `ClaimsTotal.lean` | 133 | Claims of total correctness, with a well-founded order in place of the guard (`Claims.RunsBelow`, `Claims.tvalid`, `Claims.tknown`): introduced at every global knowledge, also by coinduction for one claim (`Claims.tknown_intro`, `Claims.tknown_fix`), a known claim is a total weakest precondition (`Claims.tknown_twp`). |
| `Positions.lean` | 146 | The rules of a claim in a positive, negative or mixed position, at any family of claims and any ambient call specification, in two tables: the plain weakest precondition, the judgment against the ambient specification alone (`Claims.plain`), which is valid (`Claims.valid_of_plain`); a known claim from it at every global knowledge, or over a smaller world (`Claims.known_of_plain`, `Claims.known_of_subWorld`), or when it is stable (`Claims.stable_call`); `Claims.negative_elim`, `Claims.mixed_intro`, `Claims.mixed_elim`. |
| `Replacement.lean` | 331 | Which knowledge may replace another in a predicate of the knowledge, with no syntax: a polarity (`Polarity`, `Polarity.flip`, `Polarity.Rel`), the predicates that move along it, one rule per connective (`Moves`, `Moves.wand`, `Moves.bigSepL`, `Moves.comp`); at any family of claims and ambient call specification, withdraw and deposit with bridges (`Claims.withdraw`, `Claims.deposit`; under a persistent context, `Claims.rel_withdraw`, `Claims.rel_deposit`), and with none for one sign (`Claims.positive`, `Claims.negative`, `Claims.Global.positive`, `Claims.Global.negative`). |

### `ProgramLogic/Combined/` (1 file, 131 lines)

*combined.* Where claims meet the tower.

| File | Lines | What it declares |
|---|---|---|
| `AtLevel.lean` | 131 | ★ Claims at a level `b` of the tower (`Claims.AtLevel`): against an ambient call specification that preserves fitting at `b`, their validity fits at `b` at a knowledge that fits (`Claims.AtLevel.fits_valid`), so do the global knowledges and what is known (`Claims.AtLevel.fits_global`, `Claims.AtLevel.fits_known`): a claim is stored at the rank that it opens. The same for total claims (`Claims.AtLevel.fits_tknown`). |

### `ProgramLogic/Formula/` (6 files, 1397 lines)

*combined.* An open language for the contracts of a rank (`docs/two-foundations.md`, "One layer
above: a language for the contracts of a rank"), carried by the local reduction law
(`Level.reduce`), codes (`Encoded`), the handle (`handlesAlgebra`) and replacement on meanings
(`Moves`). Each docstring ends with a table of its statements.

| File | Lines | What it declares |
|---|---|---|
| `Formula.lean` | 453 | ★ Fragments, signatures, formulas and claims (`Fragment`, `Signature`, `FragmentIn`, `Form`, `Claim`); a level, one algebra per slot (`Algebra`, `Level`); the reading, in which a call leaf reads as the claim (`Level.eval`, `Level.read_call`), and which fits at `Rank.succ r` at a knowledge that fits (`Level.fits_eval`, `Level.stratified`); the local reduction law (`AlgebraIn`, `Level.reduce`); what is known (`Level.known`, `Level.Global`), at the empty ambient call specification, which fits (`Level.fits_known`), so the decoder at it is stratified, an instance that rank inference finds (`Level.stratified_known`); a known claim runs (`Level.plainWp`, `Level.run`); withdraw and deposit a predicate of the knowledge that moves (`Level.withdraw`, `Level.deposit`), with no bridge for one sign (`Level.positive`, `Level.negative`); `Level.subWorld`. |
| `Code.lean` | 196 | ★ Codes (`Encoded`): a formula, its meaning as a function of the knowledge, and its reading as the meaning at every knowledge; leaves, nodes, a stated meaning (`Encoded.native`, `Encoded.call`, `Encoded.node`, `Encoded.stated`); the claim of a family of codes, its run and its rule of consequence (`Encoded.claim`, `Encoded.execute`, `Encoded.known_consequence`). The meaning unfolds by `rfl`, so replacement (`Moves`) applies to it as it is, by the rule of the connective of each constructor (a table in the docstring). |
| `Logic.lean` | 217 | The connectives as one fragment over binder codes (`logic`, `logicAlgebra`), installed by `Connectives L El`; their codes, with their meanings by `rfl` (`Encoded.sep`, `Encoded.wand`, `Encoded.forall`, `Encoded.sep_pred`, …), and finite separating conjunctions (`Encoded.bigSep`). |
| `Binders.lean` | 137 | Open binder codes (`Ty`, `Ty.El`): types of data, the carrier, functions, lists, and the type constructors a development adds (`TyOps`); quantifiers over a type of data (`Encoded.existsData`, `Encoded.forallData`). |
| `Invariants.lean` | 196 | The invariant of a formula, at every level and knowledge (`Level.inv_acc`, `Level.inv_alloc_self`), and of a code (`Encoded.handle`, `Encoded.inv_acc`, `Encoded.inv_alloc`); the fragment of the handles (`handles`, `handlesAlgebra`, `Handles`), whose code means the handle at every knowledge (`Encoded.inv`, `Encoded.inv_pred`); the ground level (`MaskAt`, `Level.ground`). |
| `Import.lean` | 198 | A level above a level (`Level.Above`) imports the world of what is known below: the lower claim above (`Level.promote`); a plain weakest precondition below is a known claim above (`Level.Above.import_plain`), which runs (`Level.Above.run`); the level above in one line (`Level.above`, `Level.above_above`). |

## 3. HeapLang

### `HeapLang/` (8 files, 1337 lines)

*ranks*; seven modules use neither foundation. The instance, Iris-Lean's HeapLang; the theory
imports none of it.

| File | Lines | What it declares |
|---|---|---|
| `Basic.lean` | 71 | The heap of a state as a function (`heapOf`), the program parameters (`heapLangProgramG`), and the points-to notation `l ↦ v` (`HeapLangNotation`). |
| `Laws.lean` | 464 | The laws of the heap operations and of `fork`, proved once for any pre-fixed point of the step and stated for `gwp` at any interface and hypotheses (`gwp_load`, `gwp_store`, `gwp_cmpXchg_suc`, …); a fork whose thread enters the coinduction hypothesis (`gwp_fork_ctx`). |
| `Reshape.lean` | 298 | Evaluation contexts by instance search (`Reshape`); at the first redex, bind, pure steps and the β-step of a named function (`gwp_bind_reshape`, `gwp_pure_reshape`, `gwp_rec_reshape`, `pwp_pure_reshape_coind`). |
| `Total.lean` | 124 | The same laws for `twp` (`twp_load`, …, `twp_bind_reshape`, `twp_rec_reshape`, `twp_seq`). |
| `Tactics.lean` | 213 | The tactics for `pwp`, `gwp` and `twp` goals (`hl_pure`, `hl_pures`, `hl_rec`, `hl_bind`, `hl_value`), the normalisation `hl_norm` and its lemmas (`HeapLangSimp`), sequencing (`gwp_seq`, `pwp_seq`). |
| `Exec.lean` | 25 | A state whose heap has one cell (`cellState`, `heapOf_cellState_self`), the initial state of two limits of the formula language. |
| `HeapLang.lean` | 55 | Declares nothing: it imports the judgment and the six files above, and its docstring says how to step through a program. |
| `Adequacy.lean` | 87 | ★ Adequacy of a program from the empty heap (`pwp_adequacy_heap`, `twp_total_heap`: `pwp_adequacy` and `twp_total` at the initial world of the tower, `initial_ownBase`); the program parameters have rank zero (`heapLangProgramRank`). |

## 4. The examples

Each file tests one mechanism; a closed program ends in a theorem of safety, termination or
result. Start with the two directories `Foundations/`. `Examples/Model/` reaches no language.

### `Examples/Model/Limits/` (2 files, 182 lines)

What a logic without step-indexing cannot have, and why.

| File | Lines | What it declares |
|---|---|---|
| `NegativeFixpoint.lean` | 56 | No proposition is equivalent to the persistent statement that it entails falsity (`Limits.NegativeFixpoint.no_negative_fixpoint`, from Curry's paradox, `Limits.NegativeFixpoint.curry`): a specification that refers to itself negatively has no solution in general. |
| `WorldUpdate.lean` | 126 | An update relative to a world is neither monotone nor antitone in the world (`Limits.WorldUpdate.not_monotone_worldUpd`, `Limits.WorldUpdate.not_antitone_worldUpd`): an invariant that stores code is an equation of mixed variance. |

### `Examples/Model/Foundations/` (3 files, 550 lines)

The foundations in the model, with no program: each alone, then both.

| File | Lines | What it declares |
|---|---|---|
| `Storage.lean` | 97 | ★ *ranks.* Stratification alone, by both routes of `storable_iff`: natively (`native_exact`; `Foundations.Storage.receipt_rank`, `Foundations.Storage.save_twice`), and by a name whose meaning speaks of its own cell (`saved_alloc_dep`; `Foundations.Storage.exists_savedProp_self`, `Foundations.Storage.not_fits_selfD`). |
| `TwoClaims.lean` | 48 | ★ *knowledge.* Knowledge alone, on the lattice `Bool → Prop`: of two claims, the one valid everywhere is known, the one that refers to itself negatively is not, and no knowledge is an exact solution (`Foundations.TwoClaims.first_known`, `Foundations.TwoClaims.second_not_known`, `Foundations.TwoClaims.no_solution`). |
| `StoredUpdate.lean` | 405 | ★ *combined.* A masked update that is what is known for its validity, stored in an invariant of the rank it opens (`fits_known`, `fits_fupd`; `Foundations.StoredUpdate.fits_update`) and run by whoever takes it out (`Foundations.StoredUpdate.slot_run`); the closed instance (`Foundations.StoredUpdate.main_adequate`); at a cut (`Foundations.StoredUpdate.slot_runAt`). |

### `Examples/Model/Ghost/` (4 files, 615 lines)

Ghost state in use, and the one-shot cell that other examples share.

| File | Lines | What it declares |
|---|---|---|
| `Worlds.lean` | 161 | Worlds as products of components found by instance search (`Ghost.Worlds.TwoGF`, `Ghost.Worlds.ThreeGF`): a saved proposition of rank `0` in an invariant of rank `1`, opened, closed and read off by adequacy (`fupd_soundness`, `dec_native`). |
| `BaseNames.lean` | 120 | Named first-order ghost state in the base: tokens at fresh names, exclusive, updated, fitting at every rank (`Ghost.BaseNames.tok_alloc`, `Ghost.BaseNames.tok_update`, `Ghost.BaseNames.fits_tok`), and a base of two components (`Ghost.BaseNames.TBase`). |
| `Saved.lean` | 249 | Saved propositions in the proof mode: the ranks of nested ones (`not_fits_savedProp`), and a mutable higher-order ghost variable with agreement and sharing (`Ghost.Saved.AuthPtr.mprop_alloc`, `Ghost.Saved.AuthPtr.mprop_agree`, `Ghost.Saved.AuthPtr.mprop_update`). |
| `OneShot.lean` | 85 | The one-shot cell `Ghost.OneShot`: an exclusive pending token that may be shot, and a persistent shot token (`Ghost.OneShot.valid_shot_op_of_valid_op`). |

### `Examples/Model/Ranks/` (1 file, 263 lines)

Rank inference, in `example`s.

| File | Lines | What it declares |
|---|---|---|
| `RankInference.lean` | 263 | `HasRank` on composite propositions at `Nat` and at the ordinals, with no rank written; the handle of an invariant, ranked one above its label and not fitting at it (`not_fits_invAt`); a body whose rank depends on the bound variable, ranked by hand at `ω` (`Ranks.RankInference.hasRank_exists_flag`); `RankLe`. |

### `Examples/ProgramLogic/Basics/` (4 files, 717 lines)

The judgment on small programs, HeapLang's and one loop over any language, and ranks on programs.

| File | Lines | What it declares |
|---|---|---|
| `HeapLangBasic.lean` | 245 | Proofs at any logic: a sequential program (`Basics.HeapLangBasic.seq_pwp`, `Basics.HeapLangBasic.seq_twp`), a loop, safe by coinduction and with no total weakest precondition (`Basics.HeapLangBasic.loop_pwp`, `Basics.HeapLangBasic.loop_twp_false`), a countdown under `twp` (`Basics.HeapLangBasic.countdown_twp`), a cell shared with a forked thread (`Basics.HeapLangBasic.par_pwp`); an invariant whose label names its own name stores an update at the mask without that name, run while the invariant is open (`Basics.HeapLangBasic.stored_update_run`, by `inv_alloc_dep`). |
| `Nested.lean` | 263 | Nested invariants whose ranks are found by instance search, at `Nat` and at the ordinals; a weakest precondition stored in an invariant and reused below a higher rank (`HasRank.pwp`, `gwp_below_mono`); a judgment cannot open the invariant that stores it. |
| `OrdinalHeap.lean` | 161 | A program at the ordinal ranks, with an invariant of the limit rank `ω` ranked by hand (`Basics.OrdinalHeap.hasRank_counterBody`), verified at `Rank.succ ω` (`Basics.OrdinalHeap.counterProg_spec`), closed by adequacy (`Basics.OrdinalHeap.counterProg_safe`). |
| `BackEdge.lean` | 48 | Over any language: a loop `ctx e₀` whose head is reached again as soon as `e₀` returns, with no step of the context between, satisfies every postcondition, by coinduction (`Basics.BackEdge.loop_pwp`): its continuation uses the guarded hypothesis at once (`gwp_bind_guarded`), which that of `gwp_bind` cannot. |

### `Examples/ProgramLogic/Foundations/` (4 files, 617 lines)

One callback that stores itself, proved once against an interface and closed on each foundation.

| File | Lines | What it declares |
|---|---|---|
| `Callback.lean` | 222 | ★ *knowledge.* The callback `Foundations.Callback.exchange`, which stores itself in a cell and runs the previous occupant, proved once against a layout (`Foundations.Callback.Layout.Realizes`) by coinduction for one claim (`Claims.known_fix_pure_step`): `Foundations.Callback.Layout.Realizes.exchange_task`, `Foundations.Callback.Layout.Realizes.demo_closed`. |
| `CallbackFlat.lean` | 94 | ★ *knowledge.* That proof closed on the flat world, with no rank: the decoder is the body (`Foundations.CallbackFlat.realizes`, by `rfl`), and the program is safe (`Foundations.CallbackFlat.demo_safe`, from `Foundations.CallbackFlat.flat_safety`, by `pwp_progress`). |
| `CallbackTower.lean` | 211 | ★ *combined.* The same proof on the tower, with a decoder that reads the knowledge itself and fits below the level at a knowledge that fits (`Foundations.CallbackTower.cellDec_decBelow`, `Foundations.CallbackTower.level`), so the layout realizes the interface by `rfl` (`Foundations.CallbackTower.realizes`) and the program is safe (`Foundations.CallbackTower.demo_safe`); the body of a cell stored by a name and natively (`Foundations.CallbackTower.both_routes`); a private proposition next to a task one rank up (`Foundations.CallbackTower.outer_run`). |
| `CallbackDecoder.lean` | 90 | ★ *combined.* At rank `0` a decoder that reads the knowledge floored at the rank above each name, stratified at every knowledge (`Foundations.CallbackDecoder.flooredDec_stratified`), knows the same tasks (`Foundations.CallbackDecoder.same_tasks`, by `same_on_support`), and the decoder of `CallbackTower.lean` is stratified at the tasks (`Foundations.CallbackDecoder.plain_stratified`). |

### `Examples/ProgramLogic/Knowledge/` (5 files, 1371 lines)

Claims about stored code on HeapLang, with no formula language.

| File | Lines | What it declares |
|---|---|---|
| `StoredTask.lean` | 453 | A task stored in the invariant it opens, at a level of the tower, at a decoder that reads the knowledge itself and fits below the level at a knowledge that fits (`Knowledge.StoredTask.cellDec_decBelow`, `Knowledge.StoredTask.tasks_atLevel`; `Knowledge.StoredTask.fits_isTask`, by `Claims.AtLevel.fits_known`): Landin's knot and a task that stores itself (`Knowledge.StoredTask.knot_isTask`, `Knowledge.StoredTask.storeSelf_isTask`); closed: `Knowledge.StoredTask.main_safe`, `Knowledge.StoredTask.mainPar_safe`. |
| `KnotFactorial.lean` | 499 | Claims with an argument and a result, at a decoder that reads the knowledge itself (`Knowledge.KnotFactorial.cellDec_decBelow`): the knot computes the factorial, by the guard and with no induction on the argument (`Knowledge.KnotFactorial.fact_isFact`, `Knowledge.KnotFactorial.main_result`), and terminates, by total claims ordered by the argument (`Knowledge.KnotFactorial.fact_isFactT`, `Knowledge.KnotFactorial.main_total`). |
| `Replacement.lean` | 56 | The rules of one claim as cases of replacement, in three `example`s: a negative position deposited with no bridge (`Claims.negative`), a wand between two claims deposited with a bridge at its output (`Claims.deposit`), `Claims.mixed_elim` from `Claims.positive` and `Moves.elim`. |
| `Ambient.lean` | 157 | Stored code that calls an operation the knowledge does not implement: claims against an ambient call specification (`Knowledge.Ambient.incrSpec`), known from an ordinary weakest precondition against it (`Knowledge.Ambient.twice_known`, by `Claims.known_of_plain`) and run by a client (`Knowledge.Ambient.client_spec`, by `Claims.known_pwp`); the operation implemented and its specification closed (`Knowledge.Ambient.client_closed`, by `CallSpec.pwp_close`); `#4` from the empty heap (`Knowledge.Ambient.client_safe`). |
| `Linking.lean` | 206 | A lower library that runs the code of the library above it: the claims of `Ambient.lean` about `twice f`, known against the specification of the callback `f` from a token, for every token (`Knowledge.Linking.callbackSpec`, `Knowledge.Linking.lower_known`), are known claims of the family above (`Knowledge.Linking.upper`; `Knowledge.Linking.upper_twice`, by `Claims.known_le_known`), since at its known claims about `f` each call of the callback is a run (`Knowledge.Linking.callback_le`); a weaker claim by consequence (`Knowledge.Linking.upper_above`, by `Claims.known_consequence`); closed at `f = incrV` (`Knowledge.Linking.twice_closed`), an integer above `0` from the empty heap (`Knowledge.Linking.twice_safe`). |

### `Examples/ProgramLogic/Formula/` (13 files, 2467 lines)

The formula language at one HeapLang world (`World.lean`): a client proved once and linked
twice, positions and replacement, the import by the level above, and the limits.

| File | Lines | What it declares |
|---|---|---|
| `World.lean` | 168 | The world: the ordinal ranks, two fragments (the handles; the connectives over `Ty TyOps.none`), the ground level of rank `0` (`Formula.World.level`), what is known and the weakest precondition at it (`Formula.World.known`, `Formula.World.wp`), the claim of a task (`Formula.World.task`), the codes of a points-to and of a cell (`Formula.World.pt`, `Formula.World.makeCell`); rank inference at what is known, in two `example`s (`Level.stratified_known`). |
| `Client.lean` | 230 | The callback of `Examples/ProgramLogic/Foundations/Callback.lean` on codes, proved once at every level of rank `0` with the connectives (`Connectives L Ty.El`), by the local reduction law: a known task from the handle of its cell (`Formula.Client.exchange_known`), and safe (`Formula.Client.exchange_safe`), a statement with no syntax, knowledge or world (`Formula.Client.Safe`). |
| `Link.lean` | 256 | Linking is instantiation: the client at a second assembly, with a third party's conjunction (`Formula.Link.conjunction`, `Formula.Link.Conjunction`, `Encoded.and`) and binder codes extended by `Option` (`Formula.Link.optionOps`); the closed theorem (`Formula.Link.safety`); three fragments in one formula (`Formula.Link.read_handleAndClaim`). |
| `Factorial.lean` | 193 | Landin's factorial on codes, the one test of `Encoded.inv_alloc_self` (`Formula.Factorial.install_fact`): known at every argument (`Formula.Factorial.factorial_known`), `#120` from the empty heap (`Formula.Factorial.factorial_result`); the callback of `Client.lean` at the world (`Formula.Factorial.exchange_known`, `Formula.Factorial.exchange_safe`). |
| `Positions.lean` | 176 | A wrapper of a callback, through claims (a mixed position: `Formula.Positions.wrapper_known`) and through plain weakest preconditions (`Formula.Positions.wrapper_wp`); its output runs (`Formula.Positions.wrapper_run_known`, `Formula.Positions.wrapper_run_isolated`); the code of the wand deposited into an invariant (`Formula.Positions.deposit`). |
| `Decorator.lean` | 285 | A contract with a negative input and a returned call moves with the outputs positive and the inputs negative (`Formula.Decorator.moves_contract`); withdraw and deposit with bridges (`Formula.Decorator.withdraw_wp`, `Formula.Decorator.deposit_wp`), with none for a known input (`Formula.Decorator.withdraw_known_input`); the returned call runs by a second step (`Formula.Decorator.withdraw_run`); `Formula.Decorator.contract_decorate`. |
| `CellList.lean` | 89 | A code by recursion on a list of cells (`Formula.CellList.cells`, by `Encoded.bigSep`), with its equations by computation (`Formula.CellList.cells_cons`); every claim is positive (`Formula.CellList.moves_cells`), so it is withdrawn with no bridge (`Formula.CellList.withdraw_cells`). |
| `PrivateReader.lean` | 114 | A third party's library at any ranks, with a private invariant of the least rank, whose reader returns `#42` at every decoder (`Formula.PrivateReader.read`). It does not import the formula language. |
| `ImportReader.lean` | 221 | The reader used at every global knowledge (`Formula.ImportReader.known_of_cellInv`), and imported once by the level of rank `1` (`Formula.ImportReader.level1`, by `Level.above` and `Level.Above.import_plain`), saved in a cell there and called (`Formula.ImportReader.call_saved`); `#42` from the empty heap (`Formula.ImportReader.main_result`). |
| `PlainNotKnown.lean` | 262 | A limit: for a load, the plain weakest precondition at what is known does not give the known claim (`Formula.PlainNotKnown.not_known_of_plain`), nor negative elimination from it (`Formula.PlainNotKnown.not_negative_elim_plain`), and a wand between plain ones gives none between known claims (`Formula.PlainNotKnown.not_known_wand_of_plain_wand`); the global knowledge `Formula.PlainNotKnown.top` separates them. |
| `PlainNotKnownCall.lean` | 213 | The same limit for an application of a value with a native postcondition (`Formula.PlainNotKnownCall.not_known_of_plain_call`). |
| `NoSameRankImport.lean` | 125 | A limit: within one rank, the world at the top knowledge does not extend the world at what is known (`Formula.NoSameRankImport.not_subWorld_top`), and their decoders disagree at rank `0` (`Formula.NoSameRankImport.not_decAgree_top`). |
| `NoRewriteUnderHandle.lean` | 135 | A limit: two formulas that read alike have distinct registry tags (`Formula.NoRewriteUnderHandle.equal_reading_distinct_tags`), so a child under a handle is not rewritten by its meaning; the handle of a code whose reading changes reads alike at every knowledge (`Formula.NoRewriteUnderHandle.eval_inv_wandCode`). |

### `Examples/ProgramLogic/Modules/` (16 files, 2092 lines)

A task queue, its clients and the authors of its callbacks, verified apart, none of whom sees a
knowledge (`docs/two-foundations.md`, "What a user gets"). *common*: the first five files.
*ranks*: the four `Mailbox` files, and `QueueLibrary/` except `TaskQueue.lean`. *combined*:
`TaskQueue.lean` and the three `Queue` files.

| File | Lines | What it declares |
|---|---|---|
| `Contracts.lean` | 155 | The public contracts, structures of `Prop` over an abstract weakest precondition, queue handle and task predicate: of the queue (`Modules.Contracts.Start`, `Modules.Contracts.Send`, `Modules.Contracts.Poll`, `Modules.Contracts.Call`), of the jobs (`Modules.Contracts.Pump`, …), the facade (`Modules.Contracts.Jobs`); the plain weakest precondition of a callback (`Modules.Contracts.plainWp`). |
| `Registration.lean` | 104 | The rule that makes a callback a task when its body is safe at every instance of the program logic (`Modules.Registration`), and its form for callbacks that need each other (`Modules.Registration.GroupRegistration`). A body that opens an invariant of its own is outside it. |
| `Facade.lean` | 58 | The contract of sending and the three providers give the facade, by entailments alone (`Modules.Facade.packageJobs`). |
| `Application.lean` | 80 | The ordinary client returns `#37` from the contracts of starting, of the facade and of polling alone (`Modules.Application.application_wp`). |
| `Providers.lean` | 151 | The pump, the counter and the adapter, each made a task by registration from its body proved at an abstract program logic, one hypothesis of the rule each (`Modules.Providers.registerPump`, `Modules.Providers.registerCounter`, `Modules.Providers.registerAdapter`). |
| `Mailbox.lean` | 248 | A second backend, with ranks and no knowledge: one mailbox per queue, whose tasks are a closed grammar of jobs (`Modules.Mailbox.Job`); starting, sending and the providers (`Modules.Mailbox.start`, `Modules.Mailbox.send`, `Modules.Mailbox.pump`, …). |
| `MailboxRun.lean` | 123 | Polling and calling on the mailbox, by induction on the job and coinduction (`Modules.MailboxRun.poll`, by `gwp_cofix_indexed`; `Modules.MailboxRun.call`). |
| `MailboxLink.lean` | 37 | The same proofs of the facade and of the application, linked on the mailbox (`Modules.MailboxLink.application_safe`). |
| `MailboxLimit.lean` | 87 | The mailbox admits no registration: it rejects the safe callback `Modules.MailboxLimit.skip` (`Modules.MailboxLimit.skip_unprovable`, `Modules.MailboxLimit.no_registration`). |
| `Queue.lean` | 182 | The queue by knowledge at the formula world: its tasks are known claims (`Formula.World.task`), the body of its invariant is a code (`Modules.Queue.bodyCode`, `Modules.Queue.layout`), and the contracts hold at what is known (`Modules.Queue.start`, `Modules.Queue.send`, `Modules.Queue.poll`, `Modules.Queue.call`). |
| `QueueRegistration.lean` | 63 | The registration rule for the queue by knowledge, by the coinduction of what is known (`Modules.QueueRegistration.groupRegistration`, `Modules.QueueRegistration.registration`). |
| `QueueLink.lean` | 79 | The links on the queue by knowledge: the same client proof (`Modules.QueueLink.application_safe`), and a callback that opens its own invariant, sent into a queue (`Modules.QueueLink.scheduleExchange`, from `Formula.Factorial.exchange_known`). |
| `QueueLibrary/Code.lean` | 104 | The HeapLang programs of the task queue and of its spin lock (`QueueLibrary.Code.putV`, `QueueLibrary.Code.takeV`, `QueueLibrary.Code.workerV`, …), and the setting (`QueueLibrary.Code.QProp`, `QueueLibrary.Code.QIface`). |
| `QueueLibrary/Lock.lean` | 221 | A spin lock opened by an accessor (`QueueLibrary.Lock.Access`), with acquisition and release proved once per accessor (`QueueLibrary.Lock.Access.acquire_spec`, by `pwp_pcoind`) and client rules against every interface (`QueueLibrary.Lock.gwp_acquire`, `QueueLibrary.Lock.gwp_release`); the invariant of a name is an accessor (`QueueLibrary.Lock.Access.of_invU`). |
| `QueueLibrary/LockedQueue.lean` | 158 | The queue on a lock, for any element predicate, pushed and popped from an accessor (`QueueLibrary.LockedQueue.gwp_put`, `QueueLibrary.LockedQueue.gwp_take`). |
| `QueueLibrary/TaskQueue.lean` | 242 | The task queue whose tasks are known claims, for any family of claims with a layout (`QueueLibrary.TaskQueue.Layout`): at every global knowledge (`QueueLibrary.TaskQueue.Layout.submitG`, `QueueLibrary.TaskQueue.Layout.runG`) and at what is known (`QueueLibrary.TaskQueue.Layout.run`, by `Claims.known_pwp`; `QueueLibrary.TaskQueue.Layout.worker`). |

## What is not here

- A later or a step index (Iris-Lean gives the resource algebras, the `BI` interface, the proof
  mode, the definition of a language and HeapLang, not a model); fairness and liveness.
- An exact solution of `X = V X` in general: what is known is consistent, and a fixed point when
  the validity is monotone on the global knowledges (`Lattice.known_eq_apply`).
- Native storage on the flat world (`Model/Inv/Flat.lean`); invariant names as ghost names (an
  invariant name is allocated through `Registry`, not by `ownNamed_alloc`); formulas for claims
  of total correctness.
- What the limits of the formula language refute: a known claim from the plain weakest
  precondition at what is known (`Formula.PlainNotKnown.not_known_of_plain`; open for an
  application of a value with the postcondition `True`), an import within one rank
  (`Formula.NoSameRankImport.not_subWorld_top`), rewriting under a handle by meaning
  (`Formula.NoRewriteUnderHandle.equal_reading_distinct_tags`).
- A formula level at an ambient call specification: what is known at a level, its weakest
  precondition and the import between levels (`Level.known`, `Level.wp`, `Level.Above`) are at the
  empty one; claims of a level against any other are known in the family of the level
  (`Level.claims`), with the rules of `Claims`. A packaged theorem for two implementations that
  call each other: the closing of a call specification closes one over an ambient one
  (`CallSpec.pwp_close`).
- A relation between the worlds of two signatures (linking is instantiation), and an example that
  moves the code of a handle (`Encoded.inv_pred`, `Moves.const`) or uses `Claims.rel_withdraw`,
  `Claims.rel_deposit`, `Claims.Global.negative`, `Level.negative`, `Claims.tknown_fix` or
  `invAt_alloc_dep`, or simulates along an adjunction other than the identity (`gwp_sim`).

# Review guide: the package without step-indexing

Every Lean file of `no-step-index/` (library `NoStepIndex`) once, with its length and what it
declares. Read `no-step-index/README.md` first, then `docs/two-foundations.md`, the design;
`docs/consistent-knowledge.md` gives the knowledge foundation in full.

- **Order.** The model, then the program logic, each from the directories that use neither
  foundation through ranks and knowledge to their combination, and last the formula layer;
  then the instance, `HeapLang/`, and the examples in the same order. In the core a directory
  imports only directories listed before it.
- **Foundations.** Under each heading of the core, the foundation of the directory, which
  `scripts/check-layers.py` checks (R6): *common* (neither), *ranks*, *knowledge* or *combined*.
  Each module of the two `Foundations/` directories and of `Examples/ProgramLogic/Modules/` has
  its own, in its row or in the introduction of its directory.
- **The mark ★.** The 29 files marked ★ (5,909 lines) carry the design: the definitions and
  rules of each foundation, the names below a rank and a cut, the weakest precondition with its
  call specifications, its step and closure, the coinduction that closes it and the closing of a
  call specification, claims, where the foundations meet, the formulas, theories and codes of the
  formula layer (`Model/Formula/Syntax.lean`, `Theory.lean`, `Code.lean`) and the library of the
  calls (`ProgramLogic/Formula/Calls.lean`), adequacy from the empty heap
  (`HeapLang/Adequacy.lean`), and the seven examples of the two `Foundations/` directories. Read
  them first, in the order of `docs/two-foundations.md` §6; the others are libraries on them and
  tests.
- **Rows.** Paths are relative to `no-step-index/NoStepIndex/`, and a row's to its directory.
  Names drop `NoStepIndex.`, and `Formula.` in the formula layer; a declaration of an example
  is named with its directory and file (`Knowledge.StoredTask.main_safe`). Read a file's module
  docstring, then the statements its row names. The closed theorems of the HeapLang examples on
  the tower rest on `pwp_adequacy_heap`, `pwp_adequacy_nativeOnly` or `twp_total_heap`
  (`HeapLang/Adequacy.lean`).

## How to check

From `no-step-index/`, `scripts/check-all.sh` builds the package (153 files, 24,297 lines: 81
files of the core, 14,115 lines, and 72 examples, 10,182 lines) and runs the checks below; it
ends with `all checks passed`.

| Step | What it establishes |
|---|---|
| `lake build` | everything compiles, with no warning and no `sorry` |
| `scripts/check-layers.py` | the layering, the foundation of each directory and of each listed module (R6), and the two root files (R7) |
| `scripts/check-citations.py` | the declarations and the paths cited in the comments, in the README, in the two documents and in this guide exist |
| `scripts/check-guide.py` | this guide lists every file once, with its length (`--fix` rewrites the numbers) |
| `scripts/LintAll.lean` | Batteries' linters: six findings, all intended: an instance argument `HasRank P r` that only fixes a rank (`invP`, `Ghost.Saved.AuthPtr.mpropAuth`, `Ghost.Saved.AuthPtr.mprop`), and an installation of the calls or of the stored updates (`Formula.Calls`, `Formula.Updates`) that only fixes the mask map and the ambient call specification (`Formula.Theory.wpAt`, `Formula.Theory.fupdAt`, `Formula.Theory.knownRuns`) |
| `scripts/Axioms.lean` | no axiom is declared, and no declaration of the package depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`; it counts the 35 closed theorems (a name that contains `safe`, `adequacy` or `soundness`) and the 76 main theorems (`mainTheorems`, the list of the README) |
| `scripts/naming-lint.sh` | the names follow the conventions, but for the findings of `scripts/naming-allow.txt`, each with its reason, and no declaration name contains a part of `scripts/naming-dropped.txt`, a word the terminology does not use |

### The root (1 file, 108 lines)

`NoStepIndex.lean`, beside the directory, imports `Core.lean` and the examples.

| File | Lines | What it declares |
|---|---|---|
| `Core.lean` | 108 | Imports every module of the core (`Model/`, `ProgramLogic/`, `HeapLang/`) in the order of `docs/two-foundations.md`: the base, stratification, consistent knowledge, the combination, the formula layer and the calls, the instance. `import NoStepIndex.Core` is the entry of the library. |

## 1. The model

`Model/` is the logic, the tower, ghost state, invariants, knowledge, where knowledge meets the
tower, and the formula layer above them, with no notion of a program.

### `Model/Order/` (1 file, 272 lines)

*common.* Complete lattices and their fixed points.

| File | Lines | What it declares |
|---|---|---|
| `Lattice.lean` | 272 | Complete lattices (`Lattice.CompleteLattice`; instances: `Prop`, functions, any BI by entailment) and monotone maps (`Lattice.Monotone`); Knaster–Tarski (`Lattice.lfp`, `Lattice.gfp`, `Lattice.lfp_ind`, `Lattice.gfp_coind`, `Lattice.gfp_unfold`) and its closure form (`Lattice.gfp_mem_of_sInf_closed`, `Lattice.lfp_mem_of_sSup_closed`); on families of propositions the order is pointwise entailment (`Lattice.pi_le_iff_entails`), which the proof mode reads as entailment (`Lattice.asEmpValid_le`), and the lattice operations are pointwise (`Lattice.pi_sup_eq`, `Lattice.pi_inf_eq`, …), also along a map of the index (`Lattice.sInf_comp`). |

### `Model/Logic/` (4 files, 844 lines)

*common.* The base logic, with no step index, ownership through a component, and the
predicates of a knowledge that move along a polarity.

| File | Lines | What it declares |
|---|---|---|
| `Pred.lean` | 211 | `Pred M`: the upward-closed predicates on a unital resource algebra that hold only at valid elements; the connectives, the basic update and ownership (`Pred.ownM`), each with a characterization (`Pred.sep_holds`, `Pred.bupd_holds`, …). The later modality is `True`: with `▷ P := P` the law `later_false_impl_sExists` of the `BI` interface would be false. |
| `BI.lean` | 172 | `Pred M` is a separation logic (`Pred.instBI`, with the basic update `Pred.instBIUpdate`), so the proof mode of Iris-Lean applies; it is sound: a valid pure proposition, alone or under a basic update, is true, and `False` is not valid (`Pred.pure_soundness`, `Pred.bupd_soundness`, `Pred.consistency`). |
| `Own.lean` | 296 | Updates for the validity without an index (`UpdateV`, `UpdateV.of_update`), the laws of ownership and its basic update (`Pred.bupd_ownM_updateV`); components (`Component`, `Component.refl`, `Component.left`, `Component.right`, `Component.comp`) and ownership through one, with its laws proved once (`ownOf`, `ownOf_op`, `ownOf_valid`, `ownOf_updateV`, `ownOf_update`); ghost names and ownership under a name (`GName`, `ownNamed`), allocated for an element that may depend on the fresh name (`ownNamed_alloc`). |
| `Polarity.lean` | 165 | Which knowledge may replace another in a predicate of the knowledge `(C → PROP) → PROP`, in any BI, with no syntax, rank or program: a polarity, the claims in a positive and in a negative position (`Polarity`, `Polarity.flip`, `Polarity.Rel`), and the predicates that move along it (`Moves`), one rule per connective, under a persistent context and with no affinity of the logic (`Moves.claim`, `Moves.wand`, `Moves.imp`, `Moves.bigSepL`, …), weakening, composition and use with no context (`Moves.weaken`, `Moves.comp`, `Moves.elim`). The rules at a family of claims are in `ProgramLogic/Knowledge/Replacement.lean`, those at the claims of one fragment in `Model/Formula/Replacement.lean`. |

### `Model/Inv/` (10 files, 1405 lines)

*common.* Invariants over an abstract registry, with no rank. Its two models are the tower
(`Model/InvTower/`) and a flat world (`Flat.lean`).

| File | Lines | What it declares |
|---|---|---|
| `NSet.lean` | 113 | Sets of names as predicates (`NSet`), with union, difference, disjointness and inclusion and their laws (`NSet.diff_union_of_subset`, …); infinite sets, the freshness hypothesis of allocation (`NSet.Infinite`, `NSet.infinite_univ`, `NSet.infinite_even`). |
| `Registry.lean` | 51 | The interface `Registry PROP Nm K` that invariants are written against: the atoms `tag`, `ownE`, `ownD`, `pend`, the labels a name admits (`admits`), and ten laws. A label is raw data, read by a decoder that is a parameter of world satisfaction and never of the registry. |
| `Cell.lean` | 80 | `Cell K`, the resource of one invariant name: a one-shot label, a disabled and an enabled token (`Cell.fresh`, `Cell.tag`, `Cell.dis`, `Cell.en`), with the laws the registry needs (`Cell.tag_agree`, `Cell.fresh_update_tag`). |
| `Cells.lean` | 155 | `Cells K`, a cell for every name, shared by both models: one cell (`Cells.single`), the enabled tokens (`Cells.en`), the unregistered cells (`Cells.pend`), with the laws the registry asks of them. |
| `WSat.lean` | 261 | World satisfaction `wsat S d` over a domain `S` at a decoder `d` (`wsatEntry`: closed with its body, or open): opening and closing (`tag_open`, `tag_close`), allocation with a label that depends on the name (`tag_alloc_dep`), also open, the body given at the closing (`tag_alloc_open`), the split of a domain (`wsat_union`), locality of the decoder (`DecAgree`, `wsat_congr_on`). |
| `FUpd.lean` | 318 | The masked update `fupd S d E₁ E₂ P`, with no except-zero: the laws of Iris's fancy update (`fupd_trans`, `fupd_frame_right`, `fupd_mask_subset`, …), a larger domain (`fupd_lift`, `fupd_mono_domain`), locality (`fupd_congr_on`), the instances for `imod` and `imodintro`; the enabled tokens of a difference of masks, given off and taken back (`fupd_ownE_diff`, `ownE_diff_fupd`); pure facts under masked updates, combined by cases on whether they hold, with no property of the model (`fupd_pure_forall`, `fupd_pure_keep`, `fupd_pure_forall_keep`). |
| `Invariants.lean` | 180 | `inv N c`: allocation at a fresh name of `N` with a label that may mention the name, from a body established once the name and its tag are known (`inv_alloc_dep`), so the body may store an update at the mask without that name; at a fixed label from a body that may use its own handle (`inv_alloc_self`), or from the body alone (`inv_alloc`); open, with the handle at once at the mask without `N` and the body only at the closing (`inv_alloc_open_dep`, `inv_alloc_open`); opening, which yields the body itself (`inv_acc`). The tests are `Examples/Model/Inv/Opening.lean`. |
| `Soundness.lean` | 62 | The model half of adequacy: a logic where a basic update of a pure fact proves it (`BUpdPure`, every `Pred M`: `Pred.bupdPure`), in which a pure fact under a masked update, with world satisfaction and the enabled tokens of its mask, holds (`fupd_pure_elim`); the premise of adequacy (`Initial S P`: `P` holds in some world together with the registry at its start), from which a pure fact under a masked update from the full mask is true (`fupd_soundness_of_holds`). |
| `FUpdLe.lean` | 63 | When a domain and a decoder `(S', d')` extend `(S, d)` (`FUpdLe`): a larger domain whose masked updates include those over `(S, d)`; so it is for a decoder that agrees on the labels the smaller domain admits (`FUpdLe.of_subset_decAgree`); masked updates and the accessor of an invariant move along it (`FUpdLe.fupd_mask`, `FUpdLe.inv_acc`). |
| `Flat.lean` | 122 | The registry on a flat world `B × Cells K`, with no rank: ownership of base and cells through the two components of the product (`Flat.ownBase`, `Flat.ownR`), the model (`Flat.instRegistry`), the premise of adequacy from a valid base (`Flat.initial_ownBase`) and adequacy of masked updates (`Flat.fupd_soundness`, `Flat.fupd_soundness_mask`). Labels are data of a type given beforehand, so no decoder reads every proposition of its own world (`Examples/Model/Limits/FlatDecoder.lean`). |

### `Model/Tower/` (6 files, 1027 lines)

*ranks.* The stratified world, its propositions, the storage test and rank inference
(`docs/two-foundations.md`, "The first foundation: stratification").

| File | Lines | What it declares |
|---|---|---|
| `Rank.lean` | 70 | `Rank`: a well-founded linear order with a maximum, a least rank and successors, on the order classes of core Lean, whose lemmas (`Std.*`) and maximum (`max`) it keeps; the laws of the successor (`Rank.lt_succ_iff`, `Rank.succ_le_iff`); the instances `Nat` and the ordinals. |
| `World.lean` | 322 | ★ The tower, by well-founded recursion on the rank: `Carrier B GF r`, the raw predicates on the world below `r` (`WorldBelow`), and `World I B GF`, a base and the ghost state `GF` at every rank, with no law asked of `GF`; the maps `proj`, `sect`, `glue` and the point elements (`World.point`, `World.base`), with their laws; those of `World.base` are the laws of the component of the base (`Component.base`). |
| `Fits.lean` | 317 | ★ `IProp I B GF`, the one type of propositions: predicates on the whole world, with no rank. The storage test `Fits r P`: `P` observes only the world below `r`. It is exact (`fits_iff_exists_lift`, `lift_repr`) and closed under every connective (`Fits.sep`, `Fits.wand`, `Fits.bupd`, …); a resource below a rank (`LivesBelow`), whose ownership fits (`fits_ownM`), and what holds at a point world of rank `r` and not at the unit does not fit at `r` (`not_fits_of_point`). |
| `HasRank.lean` | 199 | Rank inference: `HasRank P r`, a rank at which `P` fits, an upper bound and not the least one, found by instance search with one instance per connective and atom (through `RankEq`); `RankLe a b`, ranks compared by instance search. |
| `Floor.lean` | 56 | `floor s P`, `P` read on the world truncated below `s` (`floor_holds_sect`): the greatest proposition below `P` that fits at `s`. It fits (`fits_floor`), entails `P` (`floor_elim`), is entailed by every context that fits at `s` and entails `P` (`floor_intro`), is monotone (`floor_mono`), and is the identity exactly on what fits (`floor_of_fits`, `fits_iff_floor_eq`). A notion of the model, not an operation of proofs: it states limits (`floor_invAt`, `floor_of_entails_exists_tag`) and characterises fitting; no decoder needs it (`DecBelow`). |
| `FitsFix.lean` | 63 | Fixed points of an operator that preserves fitting fit (`fits_gfp`, `fits_lfp`), also when it does so only at some indices (`fits_gfp_on`, `fits_lfp_on`). |

### `Model/Ghost/` (5 files, 657 lines)

*ranks.* Ghost state in the tower: its two components, the base and the ghost state of a rank,
ghost names in them, families of labels and saved propositions. Every ownership is `ownOf` at a
component, with the laws of `Model/Logic/Own.lean`; what is proved here is where each fits.

| File | Lines | What it declares |
|---|---|---|
| `In.lean` | 164 | The ghost state of rank `r` is a component of the world (`Component.point`); `GhostIn F GF` puts `F` into the world's `GF` at every carrier, by instance search, so a world is a product of libraries (`GProd`); ownership of a component at a rank (`ownIn`), which fits above `r` and not at `r` (`fits_ownIn`, `not_fits_ownIn`) and owns only what is below the unit at a section below `r` (`ord_unit_of_ownIn_holds_sect`), and at all ranks at once (`ownGhostIn`). |
| `Base.lean` | 62 | First-order ghost state: the base is a component of the world, the left factor of the product (`Component.base`); ownership of the base (`ownBase`) and of a component `Component A B` of it (`ownBaseIn`), which fits at every rank (`fits_ownBaseIn`); a base that is a product (`ownBase_pair`). |
| `Named.lean` | 73 | Named ghost state (`ownNamed`) in the tower: at a rank (`GNamed`, `own`), which fits above its rank and not at it (`fits_own`, `not_fits_own`), and in the base (`BNamed`, `ownBaseNamed`), which fits at every rank (`fits_ownBaseNamed`). |
| `Labels.lean` | 184 | ★ Labels and decoders: a label of rank `r` is an element of `U (Carrier B GF r)` for a family of labels `U` (`LabelAt`, `Label`, `Over`); `dec D` reads it by `D r` (`dec_mk`); `Stratified D` (`fits_dec`); a rank stores the image of `D` at it (`Storable`, `storable_label`, `fits_of_storable`). Native labels are a capability of a family (`NativeLabel`, `ReadsNative`), under which a rank stores what fits at it (`ReadsNative.read_repr`, `storable_of_fits`); with native labels only (`NativeOnly`, `nativeOnlyInterp`) exactly that (`storable_nativeOnlyInterp_iff`); with native labels beside the labels of `U'` (`WithNative`, `WithNative.extend`), what fits and what the interpretation reads the labels of `U'` as (`WithNative.storable_extend_iff`). |
| `Saved.lean` | 174 | ★ Saved propositions and predicates (`savedProp D r γ P`, `savedPred`), a label under a ghost name that the interpretation `D` reads: allocation is a basic update, also at a label that depends on the fresh ghost name, and agreement is equality, with no later (`savedProp_alloc`, `saved_alloc_dep`, `savedProp_agree`); with native labels and an interpretation that reads them, for every proposition whose rank is found (`savedProp_alloc_native`); one of rank `r` does not fit at `r` (`not_fits_savedProp`). |

### `Model/InvTower/` (4 files, 790 lines)

*ranks.* The registry as ghost state of the tower, and invariants in the form a client writes.

| File | Lines | What it declares |
|---|---|---|
| `Registry.lean` | 318 | The ghost state of invariants (`RegF`: the cells at each rank), the worlds that have it, over a family of labels that the world determines (`InvIn`), the names below a rank (`below b`); the model of the interface (`instRegistry`); a tag holds neither at the unit world nor at a section below its rank (`tagAt_not_holds_unit`, `tagAt_not_holds_sect`); ownership of a valid base is the premise of adequacy (`initial_ownBase`), so masked updates are sound (`fupd_soundness`, `fupd_soundness_mask`). |
| `Below.lean` | 177 | ★ What lives over the names below `b` fits at `b`: the atoms and invariants (`fits_tag`, `fits_inv`; the floor at `r` of what owns a tag of rank `r` is `False`, `floor_of_entails_exists_tag`), world satisfaction at a decoder that fits below `b` (`DecBelow`: the decoder reads every label of a rank below `b` as what fits at `b`; `fits_wsat`), masked updates (`fits_fupd`), reused over the names below a larger rank (`fupd_below_mono`). A stratified interpretation fits below every rank (`DecBelow.of_stratified`, an instance); `dec D` fits below `b` when `D` reads the labels of the ranks below `b` as what fits at `b` (`DecBelow.dec_of_fits`; beside native labels, when the labels of `U'` do: `DecBelow.extend_of_fits`), as for a decoder that reads a knowledge that fits at `b`. Masks below a rank and rank inference for masked updates (`MaskBelow`, `HasRank.fupd`). |
| `Invariants.lean` | 232 | ★ What a client writes: the invariant at a label of rank `r` (`invAt N r x`), at every family of labels and interpretation, allocated from the body or from a body that may use its own handle, and opened with no later (`invAt_alloc`, `invAt_alloc_self`, `invAt_acc`), allocated at a label that depends on the fresh name (`invAt_alloc_dep`), or allocated open, the body given at the closing (`invAt_alloc_open`, `invAt_alloc_open_dep`); its handle names a name of its rank in its namespace (`invAt_name`); at the native label of `P` for a family with native labels, `invP N P`, whose rank is found for `P`, with its rules under an interpretation that reads them (`invP_alloc`, `invP_acc`); a handle does not fit at the rank of its body (`floor_invAt`, `not_fits_invAt`). |
| `FUpdLe.lean` | 63 | Extensions of a domain and a decoder in the tower: decoders that agree over the names below a rank, for interpretations that agree on the labels of the ranks below it (`decAgree_dec`, `decAgree_dec_of_subset`), the names below a larger rank (`fupdLe_below`, `fupdLe_below_dec`). |

### `Model/Heap/` (3 files, 640 lines)

*ranks*; `HeapCam.lean` and `Heap.lean` use neither foundation. The heap, ghost state in the base.

| File | Lines | What it declares |
|---|---|---|
| `HeapCam.lean` | 332 | The heap algebra `HeapCam Loc Val`: fractional points-to with an authority (`HCell`, `HeapCam.auth`, `HeapCam.fragFrac`), its laws, and its frame-preserving updates (`HeapCam.auth_op_frag_update`, `HeapCam.auth_alloc_update`). |
| `Heap.lean` | 112 | The heap interface `HeapG` over any logic: the heap interpretation and fractional points-to, with their laws as fields, and the derived laws (`HeapG.pointsTo_exclusive`, `HeapG.pointsTo_combine`). |
| `HeapTower.lean` | 196 | Its model, for any base that has the heap algebra as a component (`HeapIn`, `instHeapG`), all at rank zero (`HasRank.pointsTo`); the initial resources of a run (`heapInit`, `ownBase_heapInit`, `exists_heap_init`). |

### `Model/Knowledge/` (7 files, 540 lines)

*knowledge.* Consistent knowledge, with no law of the validity (`docs/two-foundations.md`, "The
second foundation: consistent knowledge"; `docs/consistent-knowledge.md`, "Order theory").

| File | Lines | What it declares |
|---|---|---|
| `Knowledge.lean` | 142 | ★ Read it whole. Consistent knowledges (`Lattice.Consistent`), the generated ones (`Lattice.Generated`, of which `⊤` is one: `Lattice.generated_top`; along a map of the claims that carries the validity: `Lattice.Generated.comp`), and what is known (`Lattice.known`), which reindexing along a two-sided inverse that carries the validity carries to what is known (`Lattice.known_comp`), the least of them (`Lattice.Generated.known_le`): consistent (`Lattice.known_consistent`), introduced by coinduction (`Lattice.known_coind`), dependent on the validity only at the generated knowledges (`Lattice.same_known`), a fixed point when the validity at it is below its value at every generated knowledge (`Lattice.known_eq_apply`); two consistent knowledges need not have a consistent upper bound (`Lattice.exists_consistent_no_upper_bound`). |
| `Cut.lean` | 63 | ★ Knowledge at a cut, `Lattice.knownAt u V`, what is known in the world closed at `u` (`Lattice.cutAt`): below the cut and consistent (`Lattice.knownAt_le`, `Lattice.knownAt_consistent`); every consistent knowledge is one (`Lattice.consistent_iff_exists_knownAt`), and at `⊤` it is what is known (`Lattice.knownAt_top`). What is known (`Knowledge.lean`), its rules in a logic (`BIKnowledge.lean`) and the claims (`ProgramLogic/Knowledge/Claims.lean`) do not import it. |
| `Robust.lean` | 118 | Why this knowledge: what is known is the greatest robust knowledge among the generated ones (`Lattice.Robust`, `Lattice.knownAmong_generated`), and no class of admissible knowledges closed under the validity and meets knows more (`Lattice.knownAmong_le_known`); what is known among a class is consistent where it is admissible (`Lattice.knownAmong_consistent`); with every knowledge admissible, the monotone envelope (`Lattice.env`, `Lattice.exists_gfp_env_ne`). |
| `Strata.lean` | 67 | Knowledge along a well-founded order, each stratum with its own lattice, read at the knowledge of the strata below (`Lattice.knownStrat`, `Lattice.knownStrat_eq`): consistent at every stratum where it is admissible (`Lattice.knownStrat_consistent`), so with the generated knowledges (`Lattice.knownStrat_generated_consistent`), and when no stratum reads its own knowledge the only solution of the recursion on the stratum (`Lattice.knownStrat_eq_of_const`, `Lattice.eq_knownStrat_of_const`). |
| `BIKnowledge.lean` | 59 | ★ The same on families `C → PROP` of a logic, where the rules of the lattice are entailments claim by claim, and the rules that say more there: introduction (`Lattice.known_intro`, `Lattice.known_equiv_forall`), coinduction for one claim and along a map of claims (`Lattice.known_cofix`, `Lattice.known_cofix_map`), and what is known is valid where every claim is `True` (`Lattice.known_elim_true`). |
| `Monotone.lean` | 35 | A monotone validity: what is known is the greatest fixed point (`Lattice.known_generated_eq_gfp`); at a closed cut it is an exact solution (`Lattice.knownAt_eq_apply_of_monotone`), at the least closed cut the least fixed point (`Lattice.knownAt_lfp`). |
| `Measure.lean` | 56 | The measured validity: a claim may use the claims below it in a well-founded order (`Lattice.measured`); a knowledge consistent for it is consistent for the validity itself (`Lattice.le_of_le_measured`), the closing that the model has. |

### `Model/Combined/` (1 file, 100 lines)

*combined.* Where knowledge meets the tower (`docs/two-foundations.md`, "How they combine: one
induction").

| File | Lines | What it declares |
|---|---|---|
| `KnownFits.lean` | 100 | ★ Read it whole. A validity that preserves fitting at `b` has generated knowledges that fit at `b` (`fits_generated`), so what is known fits (`fits_known`), also at a cut that fits (`fits_knownAt`); a validity that agrees with it at the knowledges that fit knows the same (`same_known_of_fitsAll`); a body read at what is known is stored at rank `r` by a label that the interpretation reads as it, and fits one rank up, where an interpretation that reads native labels stores it (`two_routes`). |

### `Model/Formula/` (11 files, 1707 lines)

*combined.* The formula layer, with no language (`docs/two-foundations.md` §5): formulas over
two open signatures, the nodes read by the algebras of a level and the asks answered by one
knowledge for the libraries of claims of a theory; it rests on the local laws (`Level.reduce`,
`Theory.valid_inject`), codes (`Code`), the handle (`handlesAlgebra`) and replacement on
meanings (`Moves`).

| File | Lines | What it declares |
|---|---|---|
| `Syntax.lean` | 335 | ★ Fragments and signatures (`Fragment`, `Signature`); the formulas over a signature of nodes and a signature of asks, with native leaves (`Form`), an operation with its children (`Args`), and the claims, which a knowledge answers (`Claim`); a fragment in a signature (`FragmentIn`), its nodes and the claims of its local claims, by `rfl` at a concrete slot, the latter also a coercion (`Form.put`, `Claim.inject`, `Claim.inject_injective`, `Claim.inject_ne`); the restriction to the local claims (`restrictLocal`); the formulas are a family of labels whose native label is the native leaf (`Form.nativeLabel`); a level, one algebra per slot of the nodes and the reading of the formulas of the other ranks, which reads a native leaf as its lift, with no mask and no claim (`Algebra`, `Level`, `Level.rest_native`); the reading, in which an ask reads as the knowledge at its claim (`Level.eval`, `Level.eval_ofClaim`), and which fits at `Rank.succ r` at a knowledge that fits (`Level.fits_eval`), so the interpretation of the labels is stratified there (`Level.interp`, `Level.stratified`), and reads the native leaves of every rank as their lift at every knowledge (`Level.interp_native`, `Level.interp_readsNative`); the decoder and the domain of a level (`Level.dec`, `Level.domain`); the local reduction law (`AlgebraIn`, `Level.reduce`); the reading of the formulas of a rank that a level does not read otherwise, a native leaf as its lift and an ask or a node as `False` (`defaultRest`, `fits_defaultRest`), and the ground level (`Level.ground`). |
| `Masks.lean` | 83 | Mask maps, which read the mask codes of a library as sets of names below `Rank.succ r` (`MaskMap`), and the masks of a rank as codes (`MaskAt`, `MaskAt.full`, `MaskMap.ground`); the order of two mask maps that an import asks (`MaskMap.Le`), and the mask map above, which adds to every code the names of the ranks from `Rank.succ r` to the rank above, so a full mask stays full (`MaskMap.above`, `MaskMap.le_above`, `MaskMap.above_read_eq`). |
| `Theory.lean` | 220 | ★ A validity of a fragment, the validity of its local claims at a knowledge, given their injection into the claims (`Validity`), and a theory, a validity at each slot of the asks (`Theory`); the validity of a theory, which gives a claim to the validity of its slot (`Theory.valid`), its generated knowledges and what is known, one knowledge for all its libraries (`Theory.Generated`, `Theory.known`); a validity installed in a theory (`ValidityIn`) and the local dispatch law (`Theory.valid_inject`); what is known is consistent (`Theory.known_consistent`) and carries into every generated knowledge (`Theory.Generated.known_le`, `Theory.Generated.known_le_valid`), and the knowledge where every claim is `True` is generated (`Theory.generated_true`); introduction, also with the recursive hypothesis, along a map into the claims and in a mixed position (`Theory.known_intro`, `Theory.known_cofix`, `Theory.known_cofix_map`, `Theory.mixed_intro`), and the local rules at the claims of an installed validity (`Theory.known_inject_intro`, `Theory.known_inject_cofix`, `Theory.known_inject_cofix_map`, `Theory.known_inject_elim`, `Theory.Generated.known_inject_le_valid`); preserving fitting, a separate theorem: a validity that preserves fitting (`Validity.PreservesFits`) and a theory whose validities do (`Theory.PreservesFits`), whose generated knowledges and what is known fit at `Rank.succ r` (`Theory.fits_valid`, `Theory.fits_generated`, `Theory.fits_known`), so the interpretation at what is known is stratified, an instance that rank inference finds (`Theory.interp_known_stratified`). |
| `Single.lean` | 144 | One fragment alone: the signature of one fragment and its membership (`Signature.single`, `Signature.single_fragmentIn`), and the theory of one validity, installed, which preserves fitting when the validity does (`Theory.single`, `Theory.single_validityIn`, `Theory.single_preservesFits`); at one slot, the extension of a family on the local claims back to the claims, inverse to the restriction (`Claim.project`, `extendLocal`, `restrictLocal_extendLocal`, `extendLocal_restrictLocal`); the validity of an installed validity on the local claims (`Validity.onLocal`), to which the validity of the theory restricts (`Theory.restrictLocal_valid`), so the generated knowledges correspond (`Theory.generated_restrictLocal`, `Theory.generated_extendLocal`) and what is known restricts to what it knows (`Theory.restrictLocal_known`, by `Lattice.known_comp`). |
| `Code.lean` | 88 | ★ Codes (`Code`): a formula, its meaning as a function of the knowledge, and its reading as the meaning at every knowledge (`Code.read`); the code of a formula, whose meaning is its reading, a native leaf, the ask of a claim and of a local claim, whose meaning is the knowledge at its claim, a node, a stated meaning (`Code.ofForm`, `Code.native`, `Code.ofClaim`, `Code.ask`, `Code.node`, `Code.stated`), each reducible, so the proof mode sees its meaning. The meaning unfolds to connectives, so replacement (`Moves`) applies to it as it is, by the rule of the connective of each constructor. |
| `Connectives.lean` | 160 | The connectives as one fragment of nodes over type codes (`connectives`, `connectivesAlgebra`), installed by `Connectives L El`; their reducible codes, with their meanings stated as the connectives (`Code.sep`, `Code.wand`, `Code.forall`, …), and finite separating conjunctions (`Code.bigSepL`). |
| `Binders.lean` | 108 | Open type codes (`Ty`, `Ty.El`): types of data, the carrier, functions, lists, and the type constructors a development adds (`TyOps`); quantifiers over a type of data (`Code.existsData`, `Code.forallData`). |
| `Invariants.lean` | 128 | Every namespace of the rank of a level is in its domain (`Level.nspace_subset_domain`); the invariant of a formula, `invAt` at the formula as a label, at every level and knowledge (`Level.inv_acc`, `Level.inv_alloc`, `Level.inv_alloc_self`), and of a code, at its formula (`Code.handle`, `Code.handle_acc`, `Code.handle_alloc`, `Code.handle_alloc_self`); the handle of a native code is `invP` with the same body at the same rank, by `rfl` (`Code.native_handle`); the fragment of the handles (`handles`, `handlesAlgebra`, `Handles`), whose code means the handle at every knowledge (`Code.inv`). |
| `Replacement.lean` | 154 | Replacement at the claims of one fragment: a family with the claims of one fragment replaced (`replaceLocal`, `replaceLocal_inject`, `replaceLocal_of_ne`, `replaceLocal_cases`); for a predicate that moves along a polarity of the claims (`Model/Logic/Polarity.lean`), a knowledge and the same with the claims of one fragment replaced by a family on its local claims are related, given bridges at the local claims (`Polarity.rel_replaceLocal`), so the predicate goes from one to the other (`Moves.to_replaceLocal`, `Moves.of_replaceLocal`); with no claim of one sign, from what is known to every generated knowledge, or back (`Theory.Generated.positive`, `Theory.Generated.negative`). |
| `Above.lean` | 117 | A level above a level at a knowledge `G₀` (`Level.Above`): of a higher rank, it reads the formulas of the ranks below `Rank.succ r` as the lower level reads them at `G₀`; then `G₀` fits (`Level.Above.fitsAll`, `Level.Above.fits_eval`) and the domain and decoder above, at every knowledge, extend those below at `G₀` (`Level.Above.fupdLe`); the level above in one line, from algebras, at a knowledge that fits (`Level.above`, `Level.above_above`), which reads the formulas of the ranks below `Rank.succ r` as the lower level reads them at `G₀` and the others by `defaultRest` (`Level.above_rest_of_lt`, `Level.above_rest_of_not_lt`), and at what a theory that preserves fitting knows (`Theory.above`, `Theory.above_above`). |
| `Update.lean` | 170 | A library of claims with no language, the stored masked updates: the fragment, an operation the pair of mask codes and one child (`UpdateOp`, `updates`), the local claim, the local claim of a code and the code of a stored update (`storedUpdateClaim`, `Code.storedUpdateClaim`, `Code.storedUpdate`), the validity, the masked update at the decoder of the knowledge between the masks that a mask map reads (`updatesValidity`), which preserves fitting at every injection (`updatesValidity_preservesFits`), and the installation class (`Updates`); the masked update at a knowledge (`Theory.fupdAt`), the dispatch law (`Theory.valid_storedUpdate`), introduction at every generated knowledge (`Theory.storedUpdate_intro`), elimination at what is known (`Theory.storedUpdate_elim`) and at every generated knowledge for a known one (`Theory.Generated.storedUpdate_le_valid`), and the stored update at equal masks of a known claim (`Theory.storedUpdate_of_known`). A stored update of a generated knowledge is not eliminated there (`Examples/Model/Formula/UpdateLimit.lean`). |

## 2. The program logic

`ProgramLogic/`, general in the object language, is one weakest precondition against a call
specification, the closing of a call specification, linking and adequacy, claims about stored
programs with their guard, and the library of the calls over the formula layer.

### `ProgramLogic/Coinduction/` (1 file, 361 lines)

*common.* Parameterized coinduction, simulation and the closing theorem.

| File | Lines | What it declares |
|---|---|---|
| `GPaco.lean` | 361 | ★ The parameterized greatest fixed point (`Lattice.pgfp`) and `Lattice.gpaco F clo r g`: coinduction with a hypothesis `r` usable at once and `g` usable after a step, up to a closure (`Lattice.gpaco_base`, `Lattice.gpaco_step`, `Lattice.clo_gpaco_le`, `Lattice.gpaco_cofix`), monotone in the closure (`Lattice.gpaco_mono_clo`), with up-to techniques (`Lattice.gpaco_uclo`, `Lattice.gpaco_weaken`); for a weakly compatible closure, of which joins are built (`Lattice.wcompatible_sup`), at the empty hypotheses the greatest fixed point (`Lattice.WCompatible`, `Lattice.gpaco_bot`, `Lattice.gpaco_bot_unfold`); simulation along an adjunction whose left adjoint maps one closure into the other (`Lattice.gpaco_sim`), and from a `gpaco` at the empty hypotheses, for a closure that need not be compatible (`Lattice.gpaco_bot_sim`); at the identity, `Lattice.gpaco_le_gpaco` and the closing theorem (`Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`). |

### `ProgramLogic/WeakestPre/` (10 files, 2790 lines)

*common.* The weakest precondition, over an abstract registry and any decoder, against any call
specification, the closing of a call specification, linking, adequacy, and the total weakest
precondition.

| File | Lines | What it declares |
|---|---|---|
| `Core.lean` | 372 | The parameters of a program logic (`ProgramG`) and the step functional `wpPre S d`, Iris's with the laters dropped: monotonicity (`wpPre_monotone`), a step under an evaluation context with a frame, at a larger mask, over a domain and decoder whose masked updates include the first's (`wpPre_bind`), of which monotonicity in the domain and the decoder is a case (`wpPre_mono_fupdLe`), the empty evaluation context and the composition of two (`context_id`, `context_comp`), pure steps (`wpPre_pure_step`), the laws of a fixed point and of a pre-fixed point (`wpPre_fp_step_inv`, `wpPre_fold_lift_atomic_step`). |
| `CallSpec.lean` | 235 | ★ `CallSpec`: the operations a program uses and does not implement, as the specification of calls, with four laws as fields (`CallSpec.mono`, `CallSpec.wand`, `CallSpec.not_value`, `CallSpec.mask_mono`), and monotone in the postcondition (`CallSpec.mono_post`); a family of triples (`CallSpec.triples`); the empty one, with no call, the union, whose calls are those of either (`CallSpec.call_union`), and the order, of which the union is the least upper bound (`CallSpec.empty_le`, `CallSpec.le_refl`, `CallSpec.le_trans`, `CallSpec.le_union_left`, `CallSpec.le_union_right`, `CallSpec.union_le`); a call in an evaluation context (`CallSpec.call`), monotone in the specification (`CallSpec.call_le`), none at a value (`CallSpec.call_not_value`), and a call under a context, at a larger mask, with a frame, what the closure asks of a call (`CallSpec.call_bind`); the family over tokens, the form of the licence of a knowledge (`CallSpec.family`, `CallSpec.family_mono`). |
| `Step.lean` | 333 | ★ One step against a call specification `J`, a step of the program or a call of `J` (`wpStep`): against `∅` a step of the program (`wpStep_empty`), monotone in `J` (`wpStep_mono_callSpec`) and in its domain, decoder, mask and postcondition (`wpStep_mono_fupdLe_post`), with bind and weakening under it (`wpStep_bind`, `wpStep_weaken`: `wpPre_bind` under a step of the program, `CallSpec.call_bind` under a call); the closure under bind, weakening and a masked update (`wpClo`), which does not depend on `J`, weakly compatible with the step at every `J` (`wpClo_wcompatible`). |
| `WeakestPre.lean` | 423 | ★ The weakest precondition `gwp S d J r g E e Φ` against a call specification `J`, and `pwp`, at the empty hypothesis; from five laws of `gpaco`, the rules against every call specification: a call (`call_gwp`), bind, consequence, updates (`gwp_bind`, `gwp_wand`, `fupd_gwp`) and coinduction, which plays the part of Löb induction (`gwp_cofix`, `gwp_cofix_map`, `pwp_pcoind`); a weakest precondition at the empty hypothesis is one at any (`gwp_of_pwp_bot`, `gwp_of_pwp`); at every call specification the greatest fixed point (`pwp_bot_eq_gpaco`, `pwp_eq_gfp`, `pwp_unfold`), so the continuation of an expression that is not a value may use the guarded hypothesis at once (`gwp_bind_guarded`); against the empty one a fixed point of the step alone (`pwp_empty_fp`), which gives the rule of atomic expressions (`gwp_atomic`), whose inner weakest precondition is against the empty call specification at the empty hypothesis. `imod` takes a masked update at the mask of the goal (`elimModal_fupd_gwp`), and a mask-changing one at an atomic expression (`elimModal_fupd_gwp_atomic`). |
| `FUpdLe.lean` | 249 | Simulation along an adjunction into another complete lattice (`gwp_sim`, by `Lattice.gpaco_sim`); monotonicity in the domain, the decoder, the call specification, the hypotheses and the mask at once (`gwp_mono_fupdLe`, `pwp_hyp_mono_fupdLe`, `gwp_mono_domain`), by simulation at the identity (`Lattice.gpaco_le_gpaco`); the move along an extension of the domain and the decoder (`pwp_mono_fupdLe`, `pwp_wand_fupdLe`); a persistent proposition carried through a weakest precondition to another call specification (`wpClo_sep_persistent`, `gwp_mono_callSpec_persistent`). |
| `Call.lean` | 131 | ★ The rule of a call of a call specification `J'`, against every call specification that contains `J'`, at all hypotheses (`CallSpec.gwp_call_le`). The closing of `J'` over an ambient call specification `J`: one step against `J' ∪ J`, into a family with the law of bind, is one against `J` when each call of `J'` takes one (`CallSpec.wpStep_union`), so if each call of `J'` takes one step against `J` into the weakest precondition against `J' ∪ J`, that weakest precondition is one against `J` (`CallSpec.wpStep_close`, `CallSpec.pwp_close`, by the closing theorem of `gpaco`); two specifications that call each other, and a family over tokens, are closed together (`CallSpec.pwp_close_union`, `CallSpec.pwp_close_family`). |
| `Link.lean` | 321 | Linking with a library that the client does not see: a specification that keeps persistent handles above a set of names (`CallSpec.Frames`), as every one does that does not use the weakest preconditions it is given (`CallSpec.Frames.of_const`, `CallSpec.Frames.empty`), kept by unions and families (`CallSpec.Frames.union`, `CallSpec.Frames.family`); simulation along the map that adds the handles at the masks that contain the names (`linkMap`, `linkMap_galois`, `CallSpec.wpStep_link`); the closing with the handles (`CallSpec.pwp_close_frame`), and the link over the names of the client and of the library, at masks enlarged by those of the library (`CallSpec.pwp_link`). |
| `Adequacy.lean` | 258 | Adequacy, for any language: inside the logic, the weakest preconditions of a thread pool (`wptp`) are preserved by steps (`wptp_steps`) and give progress, thread by thread, and the postconditions (`pwp_not_stuck`, `wptp_progress_steps`, `wptp_postconditions`); in any `Pred M` with a registry, from a premise that is initial (`Initial`), no thread of a reachable thread pool is stuck and a value of the main thread satisfies the postcondition (`pwp_adequacy`, `pwp_strong_adequacy`, `pwp_invariance_result`, `pwp_progress`). |
| `TotalWeakestPre.lean` | 196 | `twp`, the least fixed point of the step: induction (`twp_ind`), bind and consequence (`twp_bind`, `twp_wand`); a total weakest precondition gives the weakest precondition against every call specification (`twp_gwp`). |
| `TotalAdequacy.lean` | 272 | Termination: the total weakest precondition of a thread pool (`twptp`, `twptp_ind`), closed under concatenation (`twptp_app`), from that of a thread (`twp_twptp`), gives strong normalization (`twptp_total`); in any `Pred M` with a registry, from an initial premise, a program with a total weakest precondition terminates (`twp_total`). |

### `ProgramLogic/Ranks/` (1 file, 211 lines)

*ranks.* The weakest precondition in the tower.

| File | Lines | What it declares |
|---|---|---|
| `WeakestPre.lean` | 211 | Reuse below a larger rank (`gwp_below_mono`, `pwp_mono_below`); a configuration below `b`, whose mask lies below `b` and whose postcondition fits at `b` (`ConfBelow`), and a family that fits at `b` at those (`FitsConf`); a call specification that preserves fitting at `b` (`CallSpec.PreservesFits`; the empty one and the union of two, `CallSpec.PreservesFits.empty`, `CallSpec.PreservesFits.union`), whose calls preserve the families that fit (`fits_call`), as do the step functional and one step against it (`fits_wpPre`, `fits_wpStep`); a weakest precondition over the names below `b` fits at `b` (`fits_twp`, `fits_pwp`), for `pwp` at the empty hypothesis against a call specification that preserves fitting; rank inference for weakest preconditions at a decoder that fits below the rank (`ProgramRank`, `DecBelow`, `HasRank.pwp`, `HasRank.twp`). |

### `ProgramLogic/Knowledge/` (4 files, 650 lines)

*knowledge.* Claims about stored programs (`docs/consistent-knowledge.md`, "Claims"), positions and
replacement (`docs/two-foundations.md`, "Positions and replacement").

| File | Lines | What it declares |
|---|---|---|
| `Claims.lean` | 381 | ★ A family of claims (`Claims`; best an `abbrev`); the licence of a knowledge, a call specification (`Claims.licence`, `Claims.gwp_run`), joined with an ambient call specification `J`, the operations that the claims call and do not implement (`Claims.relative`); validity, one step of the weakest precondition against `J`, a step of the program or a call of `J`, into the weakest precondition against `Claims.relative` (`Claims.valid`, `Claims.valid_of_wpPre`), the step being the guard (`Claims.pwp_of_claim`); the plain weakest precondition, against `J` alone (`Claims.plain`); a consistent knowledge implements its licence (`Claims.Consistent.licence_step`), so the closing of a call specification removes it (`Claims.Consistent.wpStep_relative`, `Claims.Consistent.pwp_close`); what is known (`Claims.known`), proved at every generated knowledge (`Claims.known_intro`, `Claims.known_cofix`, `Claims.known_cofix_pure_step`), by coinduction over a family mapped into the claims (`Claims.known_cofix_map`), is a weakest precondition against `J` (`Claims.known_plain`), with a rule of consequence, at a knowledge and at what is known (`Claims.valid_consequence`, `Claims.known_consequence`); it runs over a domain and decoder that extend those of what is known (`Claims.known_gwp_fupdLe`); validity from a first step over a domain and decoder that those of the knowledge extend, whose calls are calls of `J` or runs of claims (`Claims.valid_of_fupdLe`), so a known claim of another family over such a domain and decoder, whose calls of its ambient specification are calls of `J` or runs of known claims, is known (`Claims.known_le_known`). |
| `TotalClaims.lean` | 94 | Claims of total correctness, with a well-founded order in place of the guard (`Claims.RunsBelow`, `Claims.tvalid`, `Claims.tknown`): introduced at every generated knowledge, also by coinduction for one claim (`Claims.tknown_intro`, `Claims.tknown_cofix`), a known claim is a total weakest precondition (`Claims.tknown_total`) for a well-founded order. |
| `Positions.lean` | 85 | The rules of a claim in a positive, negative or mixed position, at any family of claims and any ambient call specification: the plain weakest precondition is valid (`Claims.valid_of_plain`); a known claim from it at every generated knowledge, or over a domain and decoder that those of every generated knowledge extend (`Claims.known_of_plain`, `Claims.known_of_fupdLe`), or when it is stable (`Claims.plain_known_of_fupdLe`); `Claims.negative_elim`, `Claims.mixed_intro`, `Claims.mixed_elim`. |
| `Replacement.lean` | 90 | Replacement at a family of claims, for the predicates that move along a polarity (`Model/Logic/Polarity.lean`): at any family of claims and ambient call specification, what is known is withdrawn to the plain weakest preconditions at what is known and deposited back, with bridges (`Claims.withdraw`, `Claims.deposit`; under a persistent context, `Claims.rel_withdraw`, `Claims.rel_deposit`), and with none for one sign (`Claims.positive`, `Claims.negative`, `Claims.Generated.positive`, `Claims.Generated.negative`). |

### `ProgramLogic/Combined/` (1 file, 111 lines)

*combined.* Where claims meet the tower.

| File | Lines | What it declares |
|---|---|---|
| `AtRank.lean` | 111 | ★ Claims at a rank bound `b` of the tower (`Claims.AtRank`): against an ambient call specification that preserves fitting at `b`, their validity fits at `b` at a knowledge that fits (`Claims.AtRank.fits_valid`, by `fits_wpStep`), so do the generated knowledges and what is known (`Claims.AtRank.fits_generated`, `Claims.AtRank.fits_known`): a claim is stored at the rank that it opens. The same for total claims (`fits_pureImp`, `Claims.AtRank.fits_tvalid`, `Claims.AtRank.fits_tgenerated`, `Claims.AtRank.fits_tknown`). |

### `ProgramLogic/Formula/` (4 files, 812 lines)

*combined.* The library of the calls, the claims about programs, over the formula layer of
`Model/Formula/`: its validity is that of the claims of `ProgramLogic/Knowledge/` frozen at a
knowledge, and a known call runs by the consistency of the call part of what is known.

| File | Lines | What it declares |
|---|---|---|
| `Calls.lean` | 463 | ★ The fragment of the calls, an operation a mask code and an expression and a position a value (`CallOp`, `calls`), and the ask signature of the calls alone, the signature of one fragment (`callsOnly`); call claims, with their parts by `rfl` (`callClaim`, `callMask`, `callExpr`, `callPost`), the claim of a family of codes and its ask (`Code.callClaim`, `Code.eval_callPost_callClaim`, `Code.call`); at a knowledge `G`, the call claims frozen at `G`, a family of claims (`callsClaims`), and the licence of `G` (`callsLicence`, `callsRelative`); the validity of the calls, the validity of that family with `G` at the injected claims as its knowledge (`callsValidity`), and the installation class (`Calls`); against a call specification that preserves fitting, the frozen claims are at the rank bound `Rank.succ r`, so the validity preserves fitting (`callsClaims_atRank`, `callsValidity_preservesFits`); the weakest precondition and the plain weakest precondition at a knowledge and at what is known (`Theory.wpAt`, `Theory.wp`, `Theory.plainAt`, `Theory.plain`, `Theory.plainAt_callClaim`, `Theory.plain_callClaim`), and the weakest precondition at a code that reads as the domain (`Theory.wp_eq_pwp_domain`); where the calls are installed, the dispatch law (`Theory.valid_call`) and the consistency of the call part of what is known for the family frozen at it (`Theory.callsClaims_consistent`), so a known call runs, with no second knowledge (`Theory.known_plain`, `Theory.known_wp`); validity and introduction from a plain weakest precondition, by a pure step, with the recursive hypothesis, or over a domain and decoder that those of every generated knowledge extend (`Theory.valid_of_plain`, `Theory.valid_of_pure_step`, `Theory.known_of_plain`, `Theory.known_intro_pure_step`, `Theory.known_cofix_pure_step`, `Theory.known_of_fupdLe`), consequence (`Theory.known_consequence`), a run over a domain and decoder that extend those of what is known (`Theory.known_gwp_fupdLe`), `Theory.mixed_elim`; at a candidate knowledge, the run of its claim against a specification that contains its licence (`gwp_run`, `gwp_run_post`), and the reason for the guard (`pwp_of_callClaim`); the theory of the calls alone, the theory of one validity (`callsTheory`, `callsTheory_calls`, `callsTheory_preservesFits`). |
| `CallsView.lean` | 63 | In a theory whose ask signature has one slot, holding the calls, the call claims as a family of claims over the local call claims, read at the extension of its knowledge (`callsView`), whose validity is that of the calls on the local claims (`callsView_valid`), so what it knows is the restriction of what the theory knows (`Theory.restrictLocal_known`): a library over a family of claims runs on the calls of a theory. |
| `Replacement.lean` | 117 | Replacement at the calls: what is known with each call claim replaced by its plain weakest precondition at what is known (`Theory.plainKnown`, `Theory.plainKnown_inject`, `Theory.plainKnown_of_ne`), which what is known entails (`Theory.known_le_plainKnown`); withdraw and deposit with bridges at the call claims of one sign (`Theory.withdraw`, `Theory.deposit`), and with none for one sign (`Theory.positive`, `Theory.negative`). |
| `Import.lean` | 169 | The import of the call claims of a lower level: a local call claim promoted to the rank above, with the native leaf of its reading at `G₀` as its postcondition (`Level.promoteCall`), which reads above as below (`Level.Above.eval_callPost_promoteCall`) and runs above (`Level.Above.known_wp`); the runs of the call claims known in a theory, a call specification whose calls a known claim answers (`Theory.knownRuns`, `Theory.knownRuns_spec_of_known`); in a theory above with the calls installed, at a mask map that reads every mask code as a larger set, a plain weakest precondition below at `G₀` gives the known promoted claim (`Level.Above.import_plain`, `Level.Above.import_plain_above`), and so does a call claim known in a theory below whose ambient calls are calls above or runs of the claims known above (`Level.Above.import_known`, `Level.Above.import_known_above`); neither theory need have the calls alone. |

## 3. HeapLang

### `HeapLang/` (7 files, 1090 lines)

*ranks*; six modules use neither foundation. The instance, Iris-Lean's HeapLang; the rest of the
core imports none of it.

| File | Lines | What it declares |
|---|---|---|
| `Basic.lean` | 74 | The heap of a state as a function (`heapOf`, `heapOf_initHeap_one`), the program parameters, whose state interpretation is the heap interpretation (`heapLangProgramG`, `stateInterp_eq`), and the points-to notation `l ↦ v` (`HeapLangNotation`). |
| `Laws.lean` | 364 | The laws of the heap operations and of `fits_forkPost`, proved once for any pre-fixed point of the step and stated for `gwp` at any call specification and hypotheses, which they keep (`gwp_load`, `gwp_store`, `gwp_cmpXchg_suc`, …); a fork in an evaluation context, after which the guarded hypothesis is usable at once in the thread and in the context (`gwp_fork_ctx`). |
| `Reshape.lean` | 288 | Evaluation contexts by instance search (`Reshape`); at the first redex, bind, pure steps and the β-step of a named function (`gwp_bind_reshape`, `gwp_pure_reshape`, `gwp_rec_reshape`, `pwp_pure_reshape_coind`), the `pwp` forms with the redex at `⊥` (`pwp_bind_reshape`); a pure step at the first redex is one of the expression (`Reshape.pure_step`), and the first step of a call `f v₁ v₂` is the β-step of `f v₁` (`pure_step_app2`); sequencing (`gwp_seq`, `pwp_seq`). |
| `Total.lean` | 106 | The same laws for `twp` (`twp_load`, …, `twp_bind_reshape`, `twp_rec_reshape`, `twp_seq`). |
| `Tactics.lean` | 155 | The tactics for `pwp`, `gwp` and `twp` goals (`hl_pure`, `hl_pures`, `hl_rec`, `hl_bind`, `hl_value`), the normalisation `hl_norm` and its lemmas (`HeapLangSimp`, `HeapLangSimp.natCast_succ_sub_one`, …). |
| `HeapLang.lean` | 20 | Declares nothing: it imports the weakest precondition and the five files above. |
| `Adequacy.lean` | 83 | ★ Adequacy of a program from the empty heap, over the heap and any first-order ghost state (`HeapBase`): `pwp_adequacy_heap`, `twp_total_heap` (`pwp_adequacy` and `twp_total` at the initial world of the tower, `initial_ownBase`), and the world with native labels only (`pwp_adequacy_nativeOnly`); the program parameters fit at the least rank (`heapLangProgramRank`). |

## 4. The examples

Each file tests one mechanism; a closed program ends in a theorem of safety, termination or
result. Start with the two directories `Foundations/`. `Examples/Model/` reaches no language.

### `Examples/Model/Limits/` (3 files, 235 lines)

What a logic without step-indexing cannot have, and what a decoder fixed in advance cannot read.

| File | Lines | What it declares |
|---|---|---|
| `NegativeFixpoint.lean` | 42 | No proposition is equivalent to the persistent statement that it entails falsity (`Limits.NegativeFixpoint.no_negative_fixpoint`, from Curry's paradox, `Limits.NegativeFixpoint.curry`): a specification that refers to itself negatively has no solution in general. |
| `WorldUpdate.lean` | 106 | An update relative to a world is neither monotone nor antitone in the world (`Limits.WorldUpdate.not_monotone_worldUpd`, `Limits.WorldUpdate.not_antitone_worldUpd`): an invariant that stores a program is an equation of mixed variance. |
| `FlatDecoder.lean` | 87 | On the flat world, with labels that are predicates on the base, one decoder reads every proposition that does not depend on the cells, which a client chooses afterwards (`Limits.FlatDecoder.base_image`, `Limits.FlatDecoder.alloc_of_base`); no decoder reads every proposition of its own world (`Limits.FlatDecoder.ne_diagonal`). |

### `Examples/Model/Foundations/` (3 files, 449 lines)

The foundations in the model, with no program: each alone, then both.

| File | Lines | What it declares |
|---|---|---|
| `Storage.lean` | 123 | ★ *ranks.* Stratification alone, at three families of labels: native labels only, where a rank stores exactly what fits (`storable_nativeOnlyInterp_iff`; `Foundations.Storage.receipt_rank`, `Foundations.Storage.save_twice`); a family with no native label, whose label speaks of its own cell (`Foundations.Storage.SelfU`, `saved_alloc_dep`; `Foundations.Storage.exists_savedProp_self`, `Foundations.Storage.not_fits_selfInterp`); and no label, where a stratified interpretation stores nothing, not even `True` (`Foundations.Storage.not_storable_emptyInterp`): native storage is a capability of a family. |
| `TwoClaims.lean` | 44 | ★ *knowledge.* Knowledge alone, on the lattice `Bool → Prop`: of two claims, the one valid everywhere is known, the one that refers to itself negatively is not, and no knowledge is an exact solution (`Foundations.TwoClaims.first_known`, `Foundations.TwoClaims.second_not_known`, `Foundations.TwoClaims.no_solution`). |
| `StoredUpdate.lean` | 282 | ★ *combined.* A masked update that is what is known for its validity, stored in an invariant of the rank it opens, at a label of a family of its own, the slots (`Foundations.StoredUpdate.SlotU`; `fits_known`, `fits_fupd`; `Foundations.StoredUpdate.fits_update`) and run by whoever takes it out (`Foundations.StoredUpdate.slot_run`); the closed instance (`Foundations.StoredUpdate.finish_adequate`); at a cut (`Foundations.StoredUpdate.slot_runAt`). |

### `Examples/Model/Ghost/` (4 files, 613 lines)

Ghost state in use, native labels beside a family of labels, and the one-shot cell that other
examples share.

| File | Lines | What it declares |
|---|---|---|
| `Worlds.lean` | 207 | Worlds as products of components found by instance search (`Ghost.Worlds.TwoGF`, `Ghost.Worlds.ThreeGF`): a saved proposition of rank `0` in an invariant of rank `1`, opened, closed and read off by adequacy (`fupd_soundness`, `ReadsNative.read_repr`, `invAt_name`); native labels beside the labels of a family (`Ghost.Worlds.SumGF`, `Ghost.Worlds.boolInterp`): the labels and the components are the sums by definition, a local bound (`DecBelow.extend_of_fits`), and an invariant at a label of the family and one with a native body, opened and closed (`invAt_alloc`, `invP_alloc`). |
| `BaseNames.lean` | 105 | Named first-order ghost state in the base: tokens at fresh names, exclusive, updated, fitting at every rank (`Ghost.BaseNames.tok_alloc`, `Ghost.BaseNames.tok_update`, `Ghost.BaseNames.fits_tok`), and a base of two components (`Ghost.BaseNames.TBase`). |
| `Saved.lean` | 223 | Saved propositions in the proof mode: the ranks of nested ones, and with native labels only no saved proposition saved again at its own rank (`not_fits_savedProp`, `storable_nativeOnlyInterp_iff`), and a mutable higher-order ghost variable with agreement and sharing (`Ghost.Saved.AuthPtr.mprop_alloc`, `Ghost.Saved.AuthPtr.mprop_agree`, `Ghost.Saved.AuthPtr.mprop_update`). |
| `OneShot.lean` | 78 | The one-shot cell `Ghost.OneShot`: an exclusive pending token that may be shot, and a persistent shot token (`Ghost.OneShot.pending_shot`, `Ghost.OneShot.valid_shot_op_of_valid_op`). |

### `Examples/Model/Inv/` (1 file, 48 lines)

Invariants over any registry, in the proof mode.

| File | Lines | What it declares |
|---|---|---|
| `Opening.lean` | 48 | Two `example`s: an invariant opened with `imod inv_acc`, its body used and the invariant closed; two nested invariants, the inner handle stored in the outer body and opened while the outer one is open. |

### `Examples/Model/Knowledge/` (1 file, 41 lines)

Knowledge along a well-founded order.

| File | Lines | What it declares |
|---|---|---|
| `Strata.lean` | 41 | Two strata of sets of claims, the upper one referring to itself negatively: the upper knowledge is what is known for its validity at the lower one (`Knowledge.Strata.upper_eq`), and holds only `0` (`Knowledge.Strata.upper_zero`). |

### `Examples/Model/Ranks/` (1 file, 272 lines)

Rank inference, in `example`s.

| File | Lines | What it declares |
|---|---|---|
| `RankInference.lean` | 272 | `HasRank` on composite propositions at `Nat` and at the ordinals, with no rank written; the handle of an invariant, ranked one above its label and not fitting at it (`not_fits_invAt`); the rank found is an upper bound, so a local bound changes the invariant that a handle denotes (`Ranks.RankInference.defaultHandle_ne_weakenedHandle`); a body whose rank depends on the bound variable, ranked by hand at `ω` (`Ranks.RankInference.hasRank_exists_flag`); `RankLe`. |

### `Examples/Model/Formula/` (5 files, 769 lines)

The formula layer with no program: small worlds, the stored updates, a third party's library of
claims beside them, and a limit of rewriting.

| File | Lines | What it declares |
|---|---|---|
| `SmallWorlds.lean` | 186 | Tests of `Model/Formula/`, in `example`s: the native label and the registry of a formula world by instance search, at a signature with no ask and at one whose data live in a smaller universe than the carrier; the injections of a fragment compute at a concrete slot, are injective and separate two installations of one fragment; two toy validities in a toy theory (`Formula.SmallWorlds.toyTheory`), with their dispatch law by `rfl`, their introduction and their use, which nest, and rank inference at the decoder of what is known. |
| `UpdateWorld.lean` | 150 | The stored updates alone, over the naturals with the one-shot cell, at every level with the handles installed, the signatures and the theory those of one fragment alone (`Formula.UpdateWorld.theory`): what a client writes, the dispatch law by `rfl`, what is known restricted to the stored updates, rank inference at what is known; from the pending token, the stored update that allocates an invariant holding the token is known (`Formula.UpdateWorld.allocCell_known`), and at what is known it runs, the invariant is opened and the token shot (`Formula.UpdateWorld.allocCell_run`); a known stored update runs at every generated knowledge, which gives the consequence of stored updates. |
| `UpdateLimit.lean` | 118 | At every theory with the stored updates installed: a stored update is eliminated at what is known and not at every generated knowledge, since at the generated knowledge where every claim is `True` the stored update of `False` would give `False` from nothing (`Formula.UpdateLimit.not_storedUpdate_elim_generated`); the two masks of a stored update are read in order, one way and back (`Formula.UpdateLimit.up`, `Formula.UpdateLimit.down`, `Formula.UpdateLimit.ownE_known_up`, `Formula.UpdateLimit.known_down`, `Formula.UpdateLimit.known_down_run`, by `fupd_ownE_diff` and `ownE_diff_fupd`); the same at the world of `UpdateWorld.lean`. |
| `ThirdParty.lean` | 214 | A library of claims by a third party, at every signature pair, level and theory where it is installed: the claims that a formula holds, with what an author writes (`Formula.ThirdParty.holds`, `Formula.ThirdParty.holdsCode`, `Formula.ThirdParty.holdsValidity`, `Formula.ThirdParty.holdsValidity_preservesFits`, `Formula.ThirdParty.Holds`, `Formula.ThirdParty.holds_intro`, `Formula.ThirdParty.holds_elim`); a lemma over every theory with the stored updates (`Formula.ThirdParty.storedUpdate_seq`), used at the stored updates alone and at a world of two slots of the asks, the stored updates and the third party's library (`Formula.ThirdParty.theory`), where the claims of the two libraries nest in both directions. |
| `NoRewriteUnderHandle.lean` | 101 | A limit, at every level with the connectives: two formulas that read alike at every knowledge have distinct registry tags (`Formula.NoRewriteUnderHandle.equal_reading_distinct_tags`), so a child under a handle is not rewritten by its meaning; the code of a handle reads alike at every knowledge (`Formula.NoRewriteUnderHandle.eval_inv_wandCode`), while the wand under it, from the ask of a claim, does not, and allocation owes the meaning of the child (`Formula.NoRewriteUnderHandle.wandCode_handle_alloc`). |

### `Examples/ProgramLogic/Basics/` (4 files, 625 lines)

The weakest precondition on small programs, HeapLang's and one rule over any language, and ranks
on programs.

| File | Lines | What it declares |
|---|---|---|
| `HeapLangBasic.lean` | 213 | Proofs at any logic: a sequential program (`Basics.HeapLangBasic.seq_pwp`, `Basics.HeapLangBasic.seq_twp`), a loop, safe by coinduction and with no total weakest precondition (`Basics.HeapLangBasic.loop_pwp`, `Basics.HeapLangBasic.loop_twp_false`), a countdown under `twp` (`Basics.HeapLangBasic.countdown_twp`), a cell shared with a forked thread (`Basics.HeapLangBasic.par_pwp`); an invariant whose label names its own name stores an update at the mask without that name, run while the invariant is open (`Basics.HeapLangBasic.stored_update_run`, by `inv_alloc_dep`). |
| `Nested.lean` | 226 | Nested invariants whose ranks are found by instance search, at `Nat` and at the ordinals, for any family with native labels and any interpretation that reads them; a weakest precondition stored in an invariant and reused below a higher rank (`HasRank.pwp`, `gwp_below_mono`); a weakest precondition cannot open the invariant that stores it. |
| `OrdinalHeap.lean` | 135 | A program at the ordinal ranks, with an invariant of the limit rank `ω` ranked by hand (`Basics.OrdinalHeap.hasRank_counterBody`), verified at `Rank.succ ω` (`Basics.OrdinalHeap.counter_spec`), closed by adequacy (`Basics.OrdinalHeap.counter_safe`). |
| `BackEdge.lean` | 51 | Over any language, a conditional lemma that shows the shape of `gwp_bind_guarded`: a loop `ctx e₀` whose head is reached again as soon as `e₀` returns, with no step of the context between, satisfies every postcondition, by coinduction (`Basics.BackEdge.loop_pwp`), since its continuation may use the guarded hypothesis at once, which that of `gwp_bind` cannot. No instance whose `e₀` returns is given. |

### `Examples/ProgramLogic/Foundations/` (4 files, 526 lines)

One callback that stores itself, proved once against an interface and closed on each foundation.

| File | Lines | What it declares |
|---|---|---|
| `Callback.lean` | 188 | ★ *knowledge.* The callback `Foundations.Callback.exchange`, which stores itself in a cell and runs the previous occupant, proved once against a layout (`Foundations.Callback.Layout.Realizes`) by coinduction for one claim (`Claims.known_cofix_pure_step`): `Foundations.Callback.Layout.Realizes.exchange_isTask`, `Foundations.Callback.Layout.Realizes.demo_closed`. |
| `CallbackFlat.lean` | 81 | ★ *knowledge.* That proof closed on the flat world, with no rank: the decoder is the body (`Foundations.CallbackFlat.realizes`, by `rfl`), and the program is safe (`Foundations.CallbackFlat.demo_safe`, from `Foundations.CallbackFlat.flat_adequacy`, by `pwp_progress`). |
| `CallbackTower.lean` | 183 | ★ *combined.* The same proof on the tower, whose labels are the cells beside the native labels (`Foundations.CallbackTower.CellU`, in `WithNative`), with an interpretation that reads the knowledge itself on the cells (`Foundations.CallbackTower.cellInterp`, extended to the native labels by `Foundations.CallbackTower.worldInterp`) and fits below the rank bound at a knowledge that fits (`Foundations.CallbackTower.worldInterp_decBelow`, `Foundations.CallbackTower.tasks_atRank`), so the layout realizes the interface by `rfl` (`Foundations.CallbackTower.realizes`) and the program is safe (`Foundations.CallbackTower.demo_safe`); the body of a cell stored at the label of the cell and natively one rank up (`Foundations.CallbackTower.both_routes`, by `two_routes`); a private proposition next to a task one rank up, in a native invariant (`Foundations.CallbackTower.outer_run`). |
| `CallbackDecoder.lean` | 74 | ★ *combined.* At rank `0` an interpretation that reads the knowledge floored at the rank above each label, stratified at every knowledge (`Foundations.CallbackDecoder.flooredInterp_stratified`) and extended to the native labels, knows the same tasks (`Foundations.CallbackDecoder.same_tasks`, by `same_known_of_fitsAll`), and the interpretation of `CallbackTower.lean` is stratified at the tasks (`Foundations.CallbackDecoder.cellInterp_stratified`). |

### `Examples/ProgramLogic/Knowledge/` (11 files, 1999 lines)

Claims about stored programs on HeapLang, all but `LinkingLimit.lean` with no formula language: stored
tasks, an ambient call specification, and the ways to link parts verified apart.

| File | Lines | What it declares |
|---|---|---|
| `StoredTask.lean` | 341 | A backend of its own, whose labels are the cells, with no native label (`Knowledge.StoredTask.CellU`; the handle of a cell is `invAt` at its label, `Knowledge.StoredTask.cellInv`): a task stored in the invariant it opens, at a rank of the tower, at a decoder that reads the knowledge itself and fits below the rank bound at a knowledge that fits (`Knowledge.StoredTask.cellInterp_decBelow`, `Knowledge.StoredTask.tasks_atRank`; `Knowledge.StoredTask.fits_isTask`, by `Claims.AtRank.fits_known`): Landin's knot and a task that stores itself (`Knowledge.StoredTask.knot_isTask`, `Knowledge.StoredTask.storeSelf_isTask`); closed: `Knowledge.StoredTask.main_safe`, `Knowledge.StoredTask.mainPar_safe`. |
| `KnotFactorial.lean` | 367 | Claims with an argument and a result, at a decoder that reads the knowledge itself (`Knowledge.KnotFactorial.cellInterp_decBelow`): the knot computes the factorial, by the guard and with no induction on the argument (`Knowledge.KnotFactorial.fact_isFact`, `Knowledge.KnotFactorial.main_safe`), and terminates, by total claims ordered by the argument (`Knowledge.KnotFactorial.fact_isFactT`, `Knowledge.KnotFactorial.main_total`). |
| `Replacement.lean` | 46 | The rules of one claim as cases of replacement, in three `example`s: a negative position deposited with no bridge (`Claims.negative`), a wand between two claims deposited with a bridge at its output (`Claims.deposit`), `Claims.mixed_elim` from `Claims.positive` and `Moves.elim`. |
| `Ambient.lean` | 147 | A stored program that calls an operation the knowledge does not implement: claims against an ambient call specification made of triples (`Knowledge.Ambient.incrSpec`), from the tokens of the calls (`Knowledge.Ambient.twice_spec_of`), known from an ordinary weakest precondition against it (`Knowledge.Ambient.twice_known`, by `Claims.known_of_plain`) and run by a client (`Knowledge.Ambient.client_spec`, by `Claims.known_plain`); the operation implemented and its specification closed (`Knowledge.Ambient.client_closed`, by `CallSpec.pwp_close`); `#4` from the empty heap (`Knowledge.Ambient.client_safe`). |
| `Linking.lean` | 129 | A lower library that runs the programs of the library above it: the claims of `Ambient.lean` about `twice f`, known against the specification of the callback `f` from a token, for every token (`Knowledge.Linking.callbackSpec`, `Knowledge.Linking.lower_known`), are known claims of the family above (`Knowledge.Linking.upper`; `Knowledge.Linking.upper_twice`, by `Claims.known_le_known`), since at its known claims about `f` each call of the callback is a run (`Knowledge.Linking.callback_le`); a weaker claim by consequence (`Knowledge.Linking.upper_above`, by `Claims.known_consequence`); closed at `f = incr` (`Knowledge.Linking.twice_closed`), an integer above `0` from the empty heap (`Knowledge.Linking.twice_safe`). |
| `HigherOrder.lean` | 180 | A call specification that uses the weakest preconditions it is given, that of `twice` (`Knowledge.HigherOrder.twiceSpec`): it states its own weakening, intermediate postconditions, a wand to the last one, a smaller mask, and with them fitting at a rank, so it preserves fitting there (`Knowledge.HigherOrder.twiceSpec_preservesFits`); a client whose callback calls `twice` itself (`Knowledge.HigherOrder.client_wp`), closed by `CallSpec.pwp_close` at the β-step of `twice` (`Knowledge.HigherOrder.twice_step`, `Knowledge.HigherOrder.client_closed`), and safe (`Knowledge.HigherOrder.client_safe`). |
| `Mutual.lean` | 238 | Two parts that call each other, `even` and `odd`, each proved against every call specification that contains the calls of the other, from any tokens, after a step of its own (`Knowledge.Mutual.even_spec`, `Knowledge.Mutual.odd_spec`), linked twice: as operations closed together (`Knowledge.Mutual.parity_close`, by `CallSpec.pwp_close_union`; `Knowledge.Mutual.ten_safe`), and as claims of one family, each part giving the validity of its own claims (`Knowledge.Mutual.even_valid`, by `Claims.valid_of_fupdLe`), known by coinduction over the family (`Knowledge.Mutual.parity_known`, by `Claims.known_cofix_map`; `Knowledge.Mutual.nine_safe`). |
| `Reentrant.lean` | 149 | A lower library that runs a callback which re-enters it: the lower program against every call specification that contains the callback, from its token (`Knowledge.Reentrant.count_spec`, by `pure_step_app2`); in the family above, a call of the callback is a run of the licence, after the step of the lower program (`Knowledge.Reentrant.count_valid`), and coinduction knows both (`Knowledge.Reentrant.upper_known`, `Knowledge.Reentrant.four_safe`). |
| `UnguardedImport.lean` | 94 | A limit: without the guard, the import of a weakest precondition whose first step may already run the licence makes every claim of a library that is the call of its own callback known (`Knowledge.UnguardedImport.known_of_unguarded`), which adequacy refutes at a stuck call, at every decoder (`Knowledge.UnguardedImport.not_unguarded`). |
| `LinkingLimit.lean` | 110 | A limit, over the formula world: a family of two claims whose licence is closed (`Knowledge.LinkingLimit.licence_closed`) and is not included in the runs of the known claims at the top knowledge (`Knowledge.LinkingLimit.not_licence_le`), so the hypothesis of `Claims.known_le_known` on the ambient specification is stronger than closing it; the first claim is known and the second is not (`Knowledge.LinkingLimit.known_call`, `Knowledge.LinkingLimit.not_known_unit`). |
| `HiddenLibrary.lean` | 198 | A client linked with a counter that it does not see, in the world with native labels only: the counter keeps its cell in a private invariant of the least rank (`Knowledge.HiddenLibrary.counterInv`) and is specified without it (`Knowledge.HiddenLibrary.counterSpec`); the client is proved against the specification alone, over any names (`Knowledge.HiddenLibrary.client_spec`), and linked over the names outside the counter's (`Knowledge.HiddenLibrary.main_closed`, by `CallSpec.pwp_link`); safe from the empty heap (`Knowledge.HiddenLibrary.main_safe`). |

### `Examples/ProgramLogic/Formula/` (18 files, 2660 lines)

The formula layer at the HeapLang world of the calls (`World.lean`): its formulas as labels and
the readings of native leaves, a client proved once and linked at three worlds, positions and
replacement, the import by the level above, an ambient call specification, the limits, and the
calls and the stored updates in one world (`MixedWorld.lean`).

| File | Lines | What it declares |
|---|---|---|
| `World.lean` | 163 | The world of the calls: the ordinal ranks, two fragments of nodes (the handles; the connectives over `Ty TyOps.none`) and the calls as the one ask (`Formula.World.nodes`, `Formula.World.asks`), whose formulas are its labels (`Formula.World.U`), so that `invP` and `Code.native` give one label to a native body; the algebras of the nodes at every rank (`Formula.World.algebrasAt`), the ground level of rank `0` made from them (`Formula.World.level`), the ground mask map and the theory of the calls alone (`Formula.World.masks`, `Formula.World.theory`); the claims and the call claims of the world (`Formula.World.Claim`, `Formula.World.CallClaim`), its generated knowledges (`Formula.World.Generated`), and a call claim of codes written by the definition of `Code.callClaim`, so that it unifies with the claims of the rules (`Formula.World.callClaim`); at the empty ambient call specification, what is known, the weakest precondition, the plain weakest precondition and what is known with the call claims run (`Formula.World.known`, `Formula.World.wp`, `Formula.World.plain`, `Formula.World.plainKnown`); the top knowledge (`Formula.World.top`), the claim of a task (`Formula.World.task`), the codes of a points-to and of a cell (`Formula.World.pt`, `Formula.World.makeCell`); that the theory preserves fitting, and rank inference at what is known, in `example`s (`Theory.interp_known_stratified`). |
| `NativeLeaves.lean` | 173 | The formulas as labels, by `rfl`: the labels and the components of a formula world are its formulas, the label of `invP` is the native leaf of the representative, and the handle of a code is `invAt` at its formula; the native label, the registry, and the reading of the native labels by the interpretation of the level are found by instance search. The readings of native leaves at every knowledge (`Level.interp_native`), with `repr r True` as the test of a spurious `False`: at the rank of the level (`Formula.NativeLeaves.level_interp_native_true`), at the rank `0` below a ground level of rank `1` (`Formula.NativeLeaves.ground_interp_native_true`), and at the rank `1` between a level of rank `2` and the level of rank `0` that it imports, which the import does not copy (`Formula.NativeLeaves.levelTwo`, `Formula.NativeLeaves.above_interp_native_true`); an ask or a node there reads as `False` (`Formula.NativeLeaves.ground_interp_call`, `Formula.NativeLeaves.ground_interp_node`, `Formula.NativeLeaves.above_interp_call`), and a formula of the rank `0` reads above as below at what is known (`Formula.NativeLeaves.above_interp_below`, `Formula.NativeLeaves.above_interp_below_call`). |
| `Client.lean` | 179 | The callback of `Examples/ProgramLogic/Foundations/Callback.lean` on codes, proved once at every level of rank `0` with the connectives (`Connectives L Ty.El`) and every theory of it with the calls installed (`Calls`), by the local reduction law: a known task from the handle of its cell (`Formula.Client.exchange_known`), and safe (`Formula.Client.demo_closed`, `Formula.Client.exchange_safe`), a statement with no syntax, knowledge or world (`Formula.Client.Safe`). |
| `Link.lean` | 226 | Linking is instantiation: the client at the world of the examples (`Formula.Link.taskCell`, `Formula.Link.exchange_known`) and at a second world, with a third party's conjunction (`Formula.Link.conjunction`, `Formula.Link.Conjunction`, `Code.and`) and type codes extended by `Option` (`Formula.Link.optionOps`); the closed theorem (`Formula.Link.exchange_safe`); three fragments in one formula (`Formula.Link.read_handleAndClaim`). |
| `Factorial.lean` | 130 | Landin's factorial on codes, the shortest complete client and the one test of `Code.handle_alloc_self` (`Formula.Factorial.install_fact`): known at every argument (`Formula.Factorial.factorial_known`), `#120` from the empty heap (`Formula.Factorial.factorial_safe`). |
| `Positions.lean` | 112 | A wrapper of a callback, through claims (a mixed position: `Formula.Positions.wrapper_known`) and through plain weakest preconditions (`Formula.Positions.wrapper_wp`); its output runs (`Formula.Positions.wrapper_run_known`, `Formula.Positions.wrapper_run_isolated`); the code of the wand deposited into an invariant (`Formula.Positions.wandCode_alloc`). |
| `Decorator.lean` | 213 | A contract with a negative input and a returned call moves with the outputs positive and the inputs negative (`Formula.Decorator.moves_contract`); withdraw and deposit with bridges (`Formula.Decorator.withdraw_wp`, `Formula.Decorator.deposit_wp`), with none for a known input (`Formula.Decorator.withdraw_known_input`); the returned call runs by a second step (`Formula.Decorator.withdraw_run`); `Formula.Decorator.contract_decorate`. |
| `CellList.lean` | 61 | A code by recursion on a list of cells (`Formula.CellList.cells`, by `Code.bigSepL`), with its equations by computation (`Formula.CellList.cells_cons`); every claim is positive (`Formula.CellList.moves_cells`), so it is withdrawn with no bridge (`Formula.CellList.withdraw_cells`) and goes from what is known to every generated knowledge (`Formula.CellList.cells_generated`). |
| `PrivateReader.lean` | 89 | A third party's library at any ranks and any family of labels with native labels, with a private invariant of the least rank, whose reader returns `#42` at every interpretation that reads the native labels (`Formula.PrivateReader.read`). It does not import the formula language. |
| `ImportReader.lean` | 167 | The reader used at every generated knowledge, at the interpretation of the level, which reads the native labels (`Level.interp_readsNative`; `Formula.ImportReader.known_of_cellInv`), and imported once by the theory of the calls at the level of rank `1` (`Formula.ImportReader.level1`, `Formula.ImportReader.theory1`, by `Theory.above`, `MaskMap.above` and `Level.Above.import_plain_above`), saved in a cell there and called (`Formula.ImportReader.readerCellInv_alloc`, `Formula.ImportReader.readerCellInv_wp`); `#42` from the empty heap (`Formula.ImportReader.main_safe`). |
| `ExactMasks.lean` | 75 | A limit and its way around: the mask map above (`MaskMap.above`) reads every mask code with all the names of the upper ranks (`Formula.ExactMasks.nspace_subset_mask`), so no code is read inside a mask that leaves out an upper namespace (`Formula.ExactMasks.not_mask_subset_diff`); the mask map whose codes are sets of names, each read as its part below, reads every mask exactly (`Formula.ExactMasks.project_mask`), reads every code above as a larger set (`Formula.ExactMasks.project_above`), and so serves the import at a level made by `Level.above` (`Formula.ExactMasks.project_import`). |
| `Ambient.lean` | 218 | The formula language against an ambient operation, with the programs of `Examples/ProgramLogic/Knowledge/Ambient.lean`: the claims of `twice f` known in the theory of the calls at the level (`Formula.Ambient.twice_known`), the reader of a cell that holds them (`Formula.Ambient.read_wp`), imported by the theory of the level of rank `1` with the same ambient specification (`Formula.Ambient.call_above`); the operation implemented and closed (`Formula.Ambient.main_closed`, by `CallSpec.pwp_close`), safe (`Formula.Ambient.main_safe`). The level above serves the calls of the level below: a theory above against the empty specification, with a mask map of its own, knows the operation of `incr` (`Formula.Ambient.incr_known`), so each ambient call below is a run of a claim known above (`Formula.Ambient.ambient_le`), and the known claims of `twice incr` are imported against the empty specification (`Formula.Ambient.twice_known_above`, by `Level.Above.import_known`) and safe (`Formula.Ambient.twice_safe`). |
| `PlainNotKnown.lean` | 183 | A limit: for a load, the plain weakest precondition at what is known does not give the known claim (`Formula.PlainNotKnown.not_known_of_plain`), nor negative elimination from it (`Formula.PlainNotKnown.not_negative_elim_plain`), and a wand between plain ones gives none between known claims (`Formula.PlainNotKnown.not_known_wand_of_plain_wand`); the top knowledge, which is generated, separates them, since the load is stuck on the empty heap; the known claim is inhabited on a heap with the cell (`Formula.PlainNotKnown.cellState`, `Formula.PlainNotKnown.known_inhabited`). |
| `PlainNotKnownTask.lean` | 236 | The limit settled: at any theory with the calls installed, for a call claim at the full mask and a knowledge whose claim runs, the plain weakest precondition gives the claim exactly when the claim holds from nothing (`Formula.PlainNotKnownTask.plain_entails_iff`); so not for the task `(λ _, !#l) #()`, whose β-redex takes a step on every heap (`Formula.PlainNotKnownTask.not_known_of_plain`), nor for the task of the queue (`Formula.PlainNotKnownTask.not_isTask_of_wp`); its handle is allocated from a cell (`Formula.PlainNotKnownTask.boxInv_inhabited`); in this world no knowledge equals at the call claims its plain weakest preconditions, and none equals its validity (`Formula.PlainNotKnownTask.ne_plain`, `Formula.PlainNotKnownTask.ne_valid`). |
| `NoSameRankImport.lean` | 91 | A limit: within one rank, the domain and decoder at the top knowledge do not extend those at what is known (`Formula.NoSameRankImport.not_fupdLe_top`), and their decoders disagree at rank `0` (`Formula.NoSameRankImport.not_decAgree_top`). |
| `MixedWorld.lean` | 138 | The world of the calls and the stored updates, two libraries that do not know each other, at two slots of the asks over the nodes, the base and the masks of `World.lean`: the slot type, the table of fragments and the ask signature, the table of validities and the theory (`Formula.MixedWorld.AskSlot`, `Formula.MixedWorld.askParts`, `Formula.MixedWorld.asks`, `Formula.MixedWorld.validity`, `Formula.MixedWorld.theory`), the two installations, found by instance search, and the instance that the theory preserves fitting, by cases on the slot, one mask map for both libraries (`Formula.MixedWorld.masks`), one knowledge for the claims of both (`Formula.MixedWorld.known`, `Formula.MixedWorld.wp`); the two dispatch laws by `rfl`, rank inference at what is known. A user writes 27 lines of code. |
| `Integration.lean` | 161 | Claims of the two libraries that mention each other, with real resources, for the program `let x := ref #0 in (λ _, !x) #()` (`Formula.Integration.client`): the load of the cell, known from its handle (`Formula.Integration.load_known`); the call of its reader, through the provisional call of the load (`Formula.Integration.wrapper_known`, by `pwp_of_callClaim`); the stored update that gives the claim of the reader, deposited from the cell by allocating its invariant under the update (`Formula.Integration.wrapperUpdate_known`); and the allocation, whose postcondition asks that stored update (`Formula.Integration.allocator_known`); the program at what is known, by the two eliminations (`Formula.Integration.client_wp`), safe from the empty heap with the result `#0` (`Formula.Integration.client_safe`); at this theory, a stored update is not eliminated at every generated knowledge, and a claim of a generated knowledge need not be known. |
| `MixedLink.lean` | 45 | The callback of `Client.lean` at the world of the calls alone and at the world of the two libraries, by the same proof terms, which never mention the stored updates, in four `example`s (`Formula.Client.exchange_known`, `Formula.Client.exchange_safe`). |

### `Examples/ProgramLogic/Modules/` (17 files, 1946 lines)

A task queue, its clients and the authors of its callbacks, verified apart, none of whom sees a
knowledge (`docs/two-foundations.md`, "What a user gets"). The contracts of the queue are safety
contracts: what runs is safe and, if the main thread returns, its value is as stated; a backend
that discards every task satisfies them. *common*: the first five files. *ranks*: the four
`Mailbox` files, and `QueueLibrary/`. *combined*: the three `Queue` files and
`RegistrationPair.lean`.

| File | Lines | What it declares |
|---|---|---|
| `Contracts.lean` | 125 | The public contracts, structures of `Prop` over an abstract weakest precondition, queue handle and task predicate: of the queue (`Modules.Contracts.Start`, `Modules.Contracts.Send`, `Modules.Contracts.Poll`, `Modules.Contracts.Call`), of the jobs (`Modules.Contracts.Pump`, …), the facade (`Modules.Contracts.Jobs`); the plain weakest precondition of a callback (`Modules.Contracts.plain`). |
| `Registration.lean` | 76 | The rule that makes a callback a task when its body is safe at every instance of the program logic (`Modules.Registration`), and its form for callbacks that need each other (`Modules.Registration.GroupRegistration`). The proof of a registered body is uniform in the registry, the domain and the decoder, so it has no rule to open an invariant that it names. |
| `Facade.lean` | 54 | The contract of sending and the three providers give the facade, by entailments alone (`Modules.Facade.packageJobs`). |
| `Application.lean` | 77 | The ordinary client returns `#37` from the contracts of starting, of the facade and of polling alone (`Modules.Application.application_wp`). |
| `Providers.lean` | 131 | The pump, the counter and the adapter, each made a task by registration from its body proved at an abstract program logic, one hypothesis of the rule each (`Modules.Providers.registerPump`, `Modules.Providers.registerCounter`, `Modules.Providers.registerAdapter`). |
| `Mailbox.lean` | 207 | A second backend, with ranks and no knowledge, whose labels are the mailboxes, with no native label (`Modules.Mailbox.SlotU`, `Modules.Mailbox.slotInv`): one mailbox per queue, whose tasks are a closed grammar of jobs (`Modules.Mailbox.Job`); starting, sending and the providers (`Modules.Mailbox.start`, `Modules.Mailbox.send`, `Modules.Mailbox.pump`, …). |
| `MailboxRun.lean` | 118 | Polling and calling on the mailbox, by induction on the job and coinduction (`Modules.MailboxRun.poll`, by `gwp_cofix_map`; `Modules.MailboxRun.call`). |
| `MailboxLink.lean` | 34 | The same proofs of the facade and of the application, linked on the mailbox (`Modules.MailboxLink.application_safe`). |
| `MailboxLimit.lean` | 70 | The mailbox admits no registration: it rejects the safe callback `Modules.MailboxLimit.skip` (`Modules.MailboxLimit.skip_unprovable`, `Modules.MailboxLimit.no_registration`). |
| `Queue.lean` | 165 | The queue by knowledge at every theory with the calls installed, at a level of the formula world's base and masks with the connectives: its tasks are known claims (`Modules.Queue.task`, `Modules.Queue.isTask`), the body of its invariant is a code, whose formula is the label of the invariant, read as the body at every knowledge (`Modules.Queue.bodyCode`, `Modules.Queue.layout`), the operations hold at every knowledge against every call specification (`Modules.Queue.sendAt`, `Modules.Queue.pollAt`, `Modules.Queue.callAt`), and the contracts hold at what is known, at the weakest precondition of the theory (`Modules.Queue.start`, `Modules.Queue.send`, `Modules.Queue.poll`, `Modules.Queue.call`); the world of the calls and the stored updates is an instance. |
| `QueueRegistration.lean` | 43 | The registration rule for the queue by knowledge, by the coinduction of what is known in the theory on the claims of the callbacks (`Theory.known_cofix_map`; `Modules.QueueRegistration.groupRegistration`, `Modules.QueueRegistration.registration`). |
| `QueueLink.lean` | 59 | The links on the queue by knowledge: the same client proof (`Modules.QueueLink.jobs`, `Modules.QueueLink.application_safe`), and a callback that opens the invariant of its cell, a known task admitted directly and sent into a queue (`Modules.QueueLink.scheduleExchange`, from `Formula.Link.exchange_known`). |
| `RegistrationPair.lean` | 147 | Two callbacks with different preconditions, each putting the other into the queue, so that a cell passes between them: their bodies proved once at every instance of the program logic (`Modules.RegistrationPair.body_wp`), registered together over `Bool` (`Modules.RegistrationPair.register_pair`); on the queue by knowledge, safe from the empty heap (`Modules.RegistrationPair.main_safe`). |
| `QueueLibrary/Programs.lean` | 94 | The HeapLang programs of the task queue and of its spin lock (`QueueLibrary.Programs.put`, `QueueLibrary.Programs.take`, `QueueLibrary.Programs.worker`, …), and the setting (`QueueLibrary.Programs.Cfg`, `QueueLibrary.Programs.Spec`). |
| `QueueLibrary/Lock.lean` | 201 | A spin lock opened by an accessor (`QueueLibrary.Lock.Access`), with acquisition and release proved once per accessor (`QueueLibrary.Lock.Access.acquire_spec`, by `pwp_pcoind`) and client rules against every call specification (`QueueLibrary.Lock.gwp_acquire`, `QueueLibrary.Lock.gwp_release`); the invariant at a label that the decoder reads as the body is an accessor, at any family of labels (`QueueLibrary.Lock.Access.of_invAt`, `QueueLibrary.Lock.lockInvAt_alloc`). |
| `QueueLibrary/LockedQueue.lean` | 151 | The queue on a lock, for any element predicate, pushed and popped from an accessor (`QueueLibrary.LockedQueue.gwp_put`, `QueueLibrary.LockedQueue.gwp_take`). |
| `QueueLibrary/TaskQueue.lean` | 194 | The task queue at a decoder and a task predicate, with a layout, a label of any family that the decoder reads as the lock over the content whose elements are the tasks (`QueueLibrary.TaskQueue.element`, `QueueLibrary.TaskQueue.Layout`): a task is put with its predicate (`QueueLibrary.TaskQueue.Layout.putAt`), and given that every task runs, a task is run (`QueueLibrary.TaskQueue.Layout.runAt`), the worker runs the queue for ever (`QueueLibrary.TaskQueue.Layout.worker_spec`), and a queue is created (`QueueLibrary.TaskQueue.init_spec`). |

## What is not here

- A later or a step index: the later of the `BI` interface is `True`, and no rule eliminates it
  (Iris-Lean gives the resource algebras, the `BI` interface, the proof mode, the definition of a
  language and HeapLang, not a model); fairness and liveness; total correctness against a call
  specification (`docs/total-correctness-calls.md` gives a design).
- An exact solution of `X = V X` in general: what is known is consistent, and a fixed point when
  the validity at it is below its value at every generated knowledge (`Lattice.known_eq_apply`).
- Invariant names as ghost names (an invariant name is allocated through `Registry`, not by
  `ownNamed_alloc`); formulas for claims of total correctness.
- What the limits refute: a stored update eliminated at every generated knowledge
  (`Formula.UpdateLimit.not_storedUpdate_elim_generated`), a known claim from the plain weakest
  precondition at what is known, for a call claim at the full mask that does not hold from nothing
  (`Formula.PlainNotKnownTask.plain_entails_iff`), an import within one rank
  (`Formula.NoSameRankImport.not_fupdLe_top`), rewriting under a handle by meaning
  (`Formula.NoRewriteUnderHandle.equal_reading_distinct_tags`), a mask code above that leaves out
  an upper namespace (`Formula.ExactMasks.not_mask_subset_diff`), the import of a weakest
  precondition with no guard (`Knowledge.UnguardedImport.not_unguarded`), a decoder of the flat world that reads every
  proposition of its world (`Limits.FlatDecoder.ne_diagonal`).
- The known claims of a lower library inside a cycle (for a cycle the lower library exports its
  guarded weakest precondition, `Knowledge.Reentrant.count_spec`); linking with a hidden library under an
  ambient specification that runs a continuation at a mask without its names (`CallSpec.Frames`).
- A relation between the worlds of two signatures (linking is instantiation), and an example that
  moves the code of a handle (`Code.inv`, `Moves.const`) or uses `Claims.rel_withdraw`,
  `Claims.rel_deposit`, `Claims.Generated.negative`, `Formula.Theory.negative`,
  `Formula.Theory.Generated.negative`, `Theory.known_inject_cofix_map`, `Theory.known_inject_cofix`,
  `Claims.tknown_cofix`, `invAt_alloc_dep`, `CallSpec.pwp_close_family`, `fupd_pure_keep` or the
  open allocation of an invariant (`inv_alloc_open`, `invAt_alloc_open`).

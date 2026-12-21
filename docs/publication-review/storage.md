# Ghost state, invariants and updates

[Review](README.md) · [Index](index.md) · Names below are grouped by source location.

Follow one resource from a point in the tower to a named receipt, then to a registered invariant. Equality of stored labels, availability of their readings, and the permission to open a cell are three different obligations. In particular an arbitrary decoder is allowed when stating the basic rules. Fit and native reading enter at specific uses. Compare the [storage witnesses](model-tests.md#file-119) before merging any of these hypotheses.

<a id="file-14"></a>

## [Model/Ghost/In.lean](../../no-step-index/NoStepIndex/Model/Ghost/In.lean)

**[1–85](../../no-step-index/NoStepIndex/Model/Ghost/In.lean#L1-L85)** Point injection updates a single coordinate against the frame at that coordinate. Pointwise inclusion of constructors needs no naturality. Keep the strict upper bound and section obstruction. Amend the header's lower bound with both hypotheses, since unit ownership fits everywhere.

> `Component.point`, `GProd`, `GhostIn`, `ownIn`, `fits_ownIn`, `not_fits_ownIn`, `ord_unit_of_ownIn_holds_sect`, `HasRank.ownIn`

**[86–167](../../no-step-index/NoStepIndex/Model/Ghost/In.lean#L86-L167)** Whole-family ownership is crucial for masks on infinitely many ranks. Keep split at one coordinate, composition, validity with a base or point and the support criterion. They spare invariant proofs any dependent casts.

> `World.ghostIn`, `World.ghostIn_op`, `World.ghostIn_valid_iff`, `World.base_op_ghostIn_valid_iff`, `World.ghostIn_eq_op_point`, `World.valid_of_ghostIn_op_point`, `ownGhostIn`, `ownGhostIn_op`, `ownGhostIn_valid`, `ownGhostIn_split`, `ownGhostIn_ownIn_valid`, `fits_ownGhostIn`


<a id="file-15"></a>

## [Model/Ghost/Base.lean](../../no-step-index/NoStepIndex/Model/Ghost/Base.lean)

**[1–65](../../no-step-index/NoStepIndex/Model/Ghost/Base.lean#L1-L65)** Keep whole base and subcomponent as reducible conveniences, with zero inference and arbitrary fitting. Product splitting is useful, but the elaborated left and right witnesses matter when the factors later coincide. Show an example with explicit witnesses.

> `Component.base`, `ownBase`, `fits_ownBase`, `HasRank.ownBase`, `ownBaseIn`, `fits_ownBaseIn`, `HasRank.ownBaseIn`, `ownBase_pair`


<a id="file-16"></a>

## [Model/Ghost/Named.lean](../../no-step-index/NoStepIndex/Model/Ghost/Named.lean)

**[1–86](../../no-step-index/NoStepIndex/Model/Ghost/Named.lean#L1-L86)** Singleton ownership sharply separates rank cost from base cost. Validity suffices for the lower bound because even a singleton of a unit occupies a name. The three constant-payload base allocators justify their repetition by inference. Refer users needing a name-dependent element to `ownNamed_alloc_strong`.

> `GNamed`, `own`, `fits_own`, `not_fits_own`, `HasRank.own`, `ownBaseNamed`, `fits_ownBaseNamed`, `HasRank.ownBaseNamed`, `ownBaseNamed_alloc_strong`, `ownBaseNamed_alloc_cofinite`, `ownBaseNamed_alloc`


<a id="file-17"></a>

## [Model/Ghost/Labels.lean](../../no-step-index/NoStepIndex/Model/Ghost/Labels.lean)

**[1–85](../../no-step-index/NoStepIndex/Model/Ghost/Labels.lean#L1-L85)** Keep the dependent pair for heterogeneous storage and the curried reading for implementations. Global stratification implies every local bound. Local admissibility cannot just be weakened because it admits new labels. Storage is image membership and does not require either property.

> `Over`, `LabelAt`, `Label`, `dec`, `Stratified`, `Stratified.mk`, `Stratified.fits`, `dec_mk`, `fits_dec`, `DecBelow`, `DecBelow.mk`, `DecBelow.fits`, `DecBelow.dec_of_fits`, `DecBelow.of_stratified`, `Storable`, `storable_label`, `fits_of_storable`

**[86–139](../../no-step-index/NoStepIndex/Model/Ghost/Labels.lean#L86-L139)** Native construction and its reading law are separate capabilities. Preserve the two universes for inference and the identity family as an exact control case. Lift cancellation explains why storage here coincides with fitting.

> `NativeLabel`, `NativeLabel.mk`, `NativeLabel.native`, `ReadsNative`, `ReadsNative.mk`, `ReadsNative.read`, `ReadsNative.read_repr`, `storable_of_fits`, `NativeOnly`, `NativeOnly.nativeLabel`, `nativeOnlyInterp`, `nativeOnlyInterp_readsNative`, `nativeOnlyInterp_stratified`, `storable_nativeOnlyInterp_iff`

**[140–191](../../no-step-index/NoStepIndex/Model/Ghost/Labels.lean#L140-L191)** Good minimal extension by a sum. Keep both reduction laws and both preservation results. The image characterization is a union, so a custom reading need neither be disjoint from native readings nor injective.

> `WithNative`, `WithNative.nativeLabel`, `WithNative.extend`, `WithNative.extend_inl`, `WithNative.extend_inr`, `WithNative.extend_readsNative`, `WithNative.extend_stratified`, `DecBelow.extend_of_fits`, `WithNative.storable_extend_iff`


<a id="file-18"></a>

## [Model/Ghost/Saved.lean](../../no-step-index/NoStepIndex/Model/Ghost/Saved.lean)

**[1–104](../../no-step-index/NoStepIndex/Model/Ghost/Saved.lean#L1-L104)** Discrete agreement on labels is the primitive. Persistence, fractional splitting, name constraints, dependence on the new name, joint validity and combination are independently useful. Offer a single predicate-constrained dependent allocator from which to derive the rest.

> `SavedF`, `saved`, `saved_persistent`, `saved_op`, `saved_fractional`, `asFractional_saved`, `saved_alloc_strong`, `saved_alloc_cofinite`, `saved_alloc_dep`, `saved_alloc`, `saved_valid`, `saved_valid_2`, `saved_agree`, `combineSepGives_saved`, `combineSepAs_saved`

**[105–136](../../no-step-index/NoStepIndex/Model/Ghost/Saved.lean#L105-L136)** Keep discard and existential recovery distinct from obtaining full write permission. The two-share update needs the sum condition. Halves are an ergonomic specialization. Qualify the rank obstruction with fraction validity.

> `saved_persist`, `saved_unpersist`, `saved_update`, `saved_update_2`, `saved_update_halves`, `fits_saved`, `not_fits_saved`

**[137–199](../../no-step-index/NoStepIndex/Model/Ghost/Saved.lean#L137-L199)** The existential hides syntax without assuming injective decoding. Combining fractions first forces equal witnesses. Keep the inferred native allocator beside explicit storage, and emphasize that agreement requires the same component, rank, name and reading.

> `savedProp`, `savedProp_intro`, `savedProp_persistent`, `savedProp_op`, `savedProp_fractional`, `asFractional_savedProp`, `savedProp_alloc_strong`, `savedProp_alloc_cofinite`, `savedProp_alloc`, `savedProp_alloc_native`

**[200–277](../../no-step-index/NoStepIndex/Model/Ghost/Saved.lean#L200-L277)** Equality is exact. Preserve both value and validity projections, the share-preserving updates and the conditional non-fitting result. In the impossible cases the assertion fits vacuously, so the header needs qualification.

> `savedProp_valid`, `savedProp_valid_2`, `savedProp_agree`, `savedProp_persist`, `savedProp_unpersist`, `savedProp_update`, `savedProp_update_2`, `savedProp_update_halves`, `fits_savedProp`, `HasRank.savedProp`, `not_fits_savedProp`

**[278–305](../../no-step-index/NoStepIndex/Model/Ghost/Saved.lean#L278-L305)** Keep predicates as agreement on one function. Choice bundles pointwise label existence at a common rank. Underlying agreement concerns the entire label function. The derived rule gives equality of readings without requiring an injective decoder. The private introduction and choice lemmas are appropriate implementation detail.

> `FunLabels`, `savedPred`, `savedPred_intro`, `exists_funLabel`

**[306–337](../../no-step-index/NoStepIndex/Model/Ghost/Saved.lean#L306-L337)** Keep discard persistence, splitting and the two proof-mode adapters together. In the reverse split direction it is essential to recover a single function witness by agreement before combining the two shares. This is a candidate for reuse with saved propositions.

> `savedPred_persistent`, `savedPred_op`, `savedPred_fractional`, `asFractional_savedPred`

**[338–367](../../no-step-index/NoStepIndex/Model/Ghost/Saved.lean#L338-L367)** Preserve predicate-constrained, cofinite and unrestricted allocation. The first gives real control over freshness, the last two aid inference. The two-share validity rule gives agreement by extensionality, while the single-share version only certifies a fraction. Keep both and the agreement projection.

> `savedPred_alloc_strong`, `savedPred_alloc_cofinite`, `savedPred_alloc`, `savedPred_valid`, `savedPred_valid_2`, `savedPred_agree`

**[368–408](../../no-step-index/NoStepIndex/Model/Ghost/Saved.lean#L368-L408)** Unpersist returns an existential fraction. It gives no full-write capability by itself. Keep the full-share update, the two-share version with sum one and the halves specialization. Factor the repeated unpacking through a private generic reading into an arbitrary type.

> `savedPred_persist`, `savedPred_unpersist`, `savedPred_update`, `savedPred_update_2`, `savedPred_update_halves`

**[409–420](../../no-step-index/NoStepIndex/Model/Ghost/Saved.lean#L409-L420)** The strict fit bound pays for the receipt independent of the predicate it describes. Keep normalization in the instance and expose the inequality in the lemma. Add a predicate counterpart to the native allocator and lower bound.

> `fits_savedPred`, `HasRank.savedPred`


<a id="file-19"></a>

## [Model/Inv/Bound.lean](../../no-step-index/NoStepIndex/Model/Inv/Bound.lean)

**[1–80](../../no-step-index/NoStepIndex/Model/Inv/Bound.lean#L1-L80)** Keep predicate sets isolated from general function instances. Full, singleton, inclusion and difference lemmas are the right basis for mask solving. Distinguish an infinite namespace for allocation from an arbitrary mask. Rank and name form a cell, but a name alone controls opening across ranks.

> `NSet`, `NSet.instLawfulSet`, `NSet.univ`, `NSet.instTop`, `NSet.mem_univ`, `NSet.subset_univ`, `NSet.singleton_subset`, `NSet.subset_diff_of_disjoint`, `Name`, `InfiniteNames`, `InfiniteNames.mk`, `InfiniteNames.predInfinite`, `InfiniteNames.univ`, `IName`

**[81–111](../../no-step-index/NoStepIndex/Model/Inv/Bound.lean#L81-L111)** The extra top avoids a fictitious largest rank. Keep below opaque enough for discrimination. Membership at a finite or limit rank bound is strict. Top is unconditional. Monotonicity requires only comparing the two cutoffs.

> `Bound`, `Bound.rank`, `Bound.top`, `instTopBound`, `below`, `mem_below_rank`, `below_top`, `below_mono`

**[112–145](../../no-step-index/NoStepIndex/Model/Inv/Bound.lean#L112-L145)** Whole-rank membership is what allocation needs. Keep both instances, extraction of a strict bound, downward closure and recovery from one cell. The last step depends on below being uniform across names at a rank. It would fail for arbitrary sets of cells.

> `RankIn`, `RankIn.mk`, `RankIn.mem`, `RankIn.top`, `RankIn.rank`, `RankIn.lt`, `RankIn.of_le`, `RankIn.of_mem`

**[146–186](../../no-step-index/NoStepIndex/Model/Inv/Bound.lean#L146-L186)** Inclusion is the right order for weakening. Keep direct reflexivity, top and rank comparison ahead of conversions through `RankIn`. Explain why the two membership routes yield both an ordinary and a successor bound. Changing decoders requires additional reasoning beyond this order.

> `BoundLe`, `BoundLe.mk`, `BoundLe.subset`, `BoundLe.refl`, `BoundLe.top`, `BoundLe.rank`, `BoundLe.of_rankIn`, `BoundLe.succ_of_rankIn`


<a id="file-20"></a>

## [ProofMode/Namespaces.lean](../../no-step-index/NoStepIndex/ProofMode/Namespaces.lean)

**[1–72](../../no-step-index/NoStepIndex/ProofMode/Namespaces.lean#L1-L72)** Keep the order, sibling and descendant facts on Iris namespaces, with the positive conversion proof of fresh names. The coercion is convenient but deserves a worked example with two nesting levels.

> `nclose`, `instCoeOutNamespaceNSetName`, `mem_nclose`, `nclose_root`, `nclose_subset`, `ndot_preserve_disjoint_left`, `ndot_preserve_disjoint_right`, `ndot_ne_disjoint`, `InfiniteNames.nclose`

**[73–119](../../no-step-index/NoStepIndex/ProofMode/Namespaces.lean#L73-L119)** Rejecting metavariables before decomposition protects callers from arbitrary mask choices. The limited recursive difference, union and ancestor solver is appropriate. Test the effect of opening NoStepIndex on unrelated uses of trivial. Consider a narrower tactic scope.

> `isNamesGoal`, `tacticSolve_ndisj`


<a id="file-21"></a>

## [Model/Inv/Cells.lean](../../no-step-index/NoStepIndex/Model/Inv/Cells.lean)

**[1–81](../../no-step-index/NoStepIndex/Model/Inv/Cells.lean#L1-L81)** The sum prevents a pending resource coexisting with a committed tag, discrete agreement enforces literal equality, and separate exclusive tokens admit pending plus enabled. Keep both validity and inclusion forms of uniqueness, the unit obstruction, conflicts and one-way update.

> `Cell`, `Cell.fresh`, `Cell.tag`, `Cell.dis`, `Cell.en`, `Cell.instCoreIdTag`, `Cell.tag_op_tag`, `Cell.tag_agree`, `Cell.eq_of_tag_inc_tag`, `Cell.not_tag_ord_unit`, `Cell.not_valid_fresh_op_tag`, `Cell.not_valid_fresh_op_fresh`, `Cell.not_valid_dis_op_dis`, `Cell.not_valid_en_op_en`, `Cell.tag_valid`, `Cell.fresh_op_en_valid`, `Cell.fresh_update_tag`

**[82–171](../../no-step-index/NoStepIndex/Model/Inv/Cells.lean#L82-L171)** Function space allows infinite masks. The cached instance needs a comment about overlap with ordinary function instances. Keep the local membership hypotheses on pending congruence and extraction. Disjointness suffices for union and follows from simultaneous enablement.

> `Cells`, `Cells.instUCMRA`, `Cells.single`, `Cells.en`, `Cells.pend`, `Cells.en_apply`, `Cells.pend_apply`, `Cells.en_union`, `Cells.disjoint_of_valid_en`, `Cells.pend_congr`, `Cells.pend_union`, `Cells.mem_of_valid_pend_op_tag`, `Cells.pend_eq_op_single`


<a id="file-22"></a>

## [Model/Inv/WSat.lean](../../no-step-index/NoStepIndex/Model/Inv/WSat.lean)

**[1–100](../../no-step-index/NoStepIndex/Model/Inv/WSat.lean#L1-L100)** The registry class gives search a preferred label family. **Uniqueness is a convention.** A product of two registries satisfies both recursive routes. Document the intended single registry and test duplicate or competing routes. Keep per-rank restriction and pending family laws internal.

> `RegF`, `InvIn`, `InvIn.mk`, `InvIn.toGhostIn`, `InvIn.refl`, `InvIn.left`, `InvIn.right`, `namesAt`, `mem_namesAt`, `pendAt`, `pendAt_congr`, `pendAt_union`, `pendAt_eq_op_single`, `pendAt_apply_fresh`, `pendAt_of_ne`

**[101–187](../../no-step-index/NoStepIndex/Model/Inv/WSat.lean#L101-L187)** Tags are persistent, open permissions share one rank-zero namespace and disabled tokens are per cell. Keep this asymmetry explicit. Difference splitting and exclusion implement mask discipline. Allocation changes just the extracted fresh cell.

> `tagAt`, `ownE`, `ownD`, `pend`, `tagAt_persistent`, `tagAt_agree`, `ownE_union`, `ownE_disjoint`, `ownE_diff_sep`, `ownD_exclusive`, `pend_congr`, `pend_union`, `pend_tag`, `pend_alloc`

**[188–271](../../no-step-index/NoStepIndex/Model/Inv/WSat.lean#L188-L271)** A finite duplicate-free list tracks registrations within an arbitrary set. Keep the general introduction with local agreement and its empty case. Opening and closing first recover membership and label equality, then rule out opposite states by exclusivity. Factor that shared lookup into an accessor.

> `exists_fresh`, `wsatEntry`, `wsat`, `wsat_intro`, `wsat_of_pend`, `tagAt_open`, `tagAt_close`

**[272–319](../../no-step-index/NoStepIndex/Model/Inv/WSat.lean#L272-L319)** Keep fresh-name dependent allocation and the open variant with its pending obligation. Both currently require a whole rank in S. A more general form needs only infinitely many eligible names with (r,i) in S. Preserve the current form as a corollary.

> `wsat_cons`, `tagAt_alloc_dep`, `tagAt_alloc_open`

**[320–381](../../no-step-index/NoStepIndex/Model/Inv/WSat.lean#L320-L381)** Keep one-way local decoder movement here and equivalence for use under a wand. Filter and append prove exactly the spatial disjoint-union law needed for extending bounds. The list bookkeeping could be private helpers.

> `wsat_mono_on`, `wsat_congr_on`, `wsat_union`


<a id="file-23"></a>

## [Model/Inv/FUpd.lean](../../no-step-index/NoStepIndex/Model/Inv/FUpd.lean)

**[1–83](../../no-step-index/NoStepIndex/Model/Inv/FUpd.lean#L1-L83)** Keep decoder and bound explicit. A single BI instance cannot select them. Basic embedding, identity, composition, frames, consequence and one-way distribution over choice or witnesses are well scoped. Same-mask product sequences effects. Generalize to composable intermediate masks if exposing the sequential rule.

> `fupd`, `fupd_eq`, `bupd_fupd`, `fupd_intro`, `fupd_mono`, `fupd_trans`, `fupd_frame_right`, `fupd_frame_left`, `fupd_elim`, `fupd_sep`, `fupd_or`, `fupd_exists`

**[84–144](../../no-step-index/NoStepIndex/Model/Inv/FUpd.lean#L84-L144)** Keep the paired mask change as the primary rule. Raw token exchange is useful internally. The pure universal and resource-preservation arguments are classical case splits, with the same mask essential to the true branch. Avoid any reading as a rule for arbitrary resourceful posts.

> `fupd_mask_intro_subset`, `fupd_mask_subset`, `fupd_ownE_diff`, `ownE_diff_fupd`, `fupd_pure_forall`, `fupd_pure_keep`, `fupd_pure_forall_keep`

**[145–164](../../no-step-index/NoStepIndex/Model/Inv/FUpd.lean#L145-L164)** Splitting off extra cells proves bound weakening without asking the postcondition to fit. Keep this semantic rule together with the derived same-mask monotonicity at the end.

> `fupd_mono_bound`

**[165–227](../../no-step-index/NoStepIndex/Model/Inv/FUpd.lean#L165-L227)** The proof-mode instances occupy nearly half the module. Put them behind a separate internal import or explicitly include them in the stated theory boundary. Prioritize literal bound matches. Preserve equal-mask restrictions on introduction, assumption, purity and splitting, and the more general choice and witness rules.

> `elimModal_fupd_fupd`, `elimModal_fupd_bound`, `elimModal_bupd_fupd`, `fromModal_fupd`, `addModal_fupd`, `fromAssumption_fupd`, `fromPure_fupd`, `fromSep_fupd`, `fromOr_fupd`, `fromExists_fupd`

**[228–330](../../no-step-index/NoStepIndex/Model/Inv/FUpd.lean#L228-L330)** Accessor elimination handles the optional return resource correctly. Keep the abstract WP helper parameterized by its two laws. Separate conditional wand matching, simplified `True` and backtracking frames as automation. The local synthesis-order exception is explained.

> `elimAcc_fupd`, `intoWand_fupd_args`, `elimAcc_of_wp`, `MakeFUpd`, `MakeFUpd.mk`, `MakeFUpd.make_fupd`, `makeFUpd_true`, `makeFUpd_default`, `frame_fupd`, `fupd_mask_mono`


<a id="file-24"></a>

## [Model/Inv/Fits.lean](../../no-step-index/NoStepIndex/Model/Inv/Fits.lean)

**[1–71](../../no-step-index/NoStepIndex/Model/Inv/Fits.lean#L1-L71)** Good factoring by token location. The list proof uses membership only where the registration condition holds. Keep the general result with positivity on the target m. The header must also require a fitting post and a positive target.

> `fits_tagAt`, `fits_ownE`, `fits_ownD`, `fits_pend`, `fits_wsatEntry`, `fits_wsat`, `fits_fupd_of_le`, `fits_fupd`

**[72–88](../../no-step-index/NoStepIndex/Model/Inv/Fits.lean#L72-L88)** The inferred rule is strictly narrower. At b = zero with a positive post rank the general theorem applies but this instance cannot. Consider checking positivity of the inferred maximum instead, with a test for zero bound and a rank-one post.

> `HasRank.fupd`


<a id="file-25"></a>

## [Model/Inv/Invariants.lean](../../no-step-index/NoStepIndex/Model/Inv/Invariants.lean)

**[1–86](../../no-step-index/NoStepIndex/Model/Inv/Invariants.lean#L1-L86)** The handle records syntax independent of D. Keep tag introduction and the private single-cell accessor. The name lemma forgets the tag and only returns a pure existence fact. Prefer a lemma retaining membership and registration or label this a nonemptiness corollary.

> `invAt`, `invAt_persistent`, `fits_invAt`, `HasRank.invAt`, `invAt_of_tagAt`, `invAt_name`, `tagAt_acc`

**[87–118](../../no-step-index/NoStepIndex/Model/Inv/Invariants.lean#L87-L118)** Keep the dependent, self and plain allocation hierarchy. None of these closed allocations requires namespace inclusion. Correct “every invariant but this one” since the name is disabled at all ranks, and E and the bound still restrict access.

> `invAt_alloc_dep`, `invAt_alloc_self`, `invAt_alloc`

**[119–198](../../no-step-index/NoStepIndex/Model/Inv/Invariants.lean#L119-L198)** Namespace access hides the witness by further mask restriction. The two open allocations postpone the body and must restore all names. Keep inferred native wrappers and show how to specify a rank when multiple upper bounds are available. The rank affects handle identity.

> `invAt_acc`, `invAt_alloc_open_dep`, `invAt_alloc_open`, `invP`, `invP_alloc`, `invP_acc`


<a id="file-26"></a>

## [Model/Inv/FUpdLe.lean](../../no-step-index/NoStepIndex/Model/Inv/FUpdLe.lean)

**[1–101](../../no-step-index/NoStepIndex/Model/Inv/FUpdLe.lean#L1-L101)** The same decoder occurs on both sides of a wand. Local equivalence is the right sufficient condition. Keep update entailment as the weaker semantic transport interface and the old-body accessor with both closing and opening transported. Describe the relation as a preorder. Values outside the old bound need not agree.

> `DecAgree`, `fupd_congr_on`, `decAgree_dec`, `FUpdLe`, `FUpdLe.mk`, `FUpdLe.boundLe`, `FUpdLe.fupd_le`, `FUpdLe.refl`, `FUpdLe.trans`, `FUpdLe.of_decAgree`, `FUpdLe.invAt_acc`, `fupdLe_below`, `fupdLe_below_dec`


<a id="file-27"></a>

## [Model/Inv/Soundness.lean](../../no-step-index/NoStepIndex/Model/Inv/Soundness.lean)

**[1–55](../../no-step-index/NoStepIndex/Model/Inv/Soundness.lean#L1-L55)** Move the unit-frame pure extraction to Logic/BI. Keep initialization existential and the decoder chosen after the basic update. These two freedoms permit client ghost allocation. The initial mask must be full for this statement, while no final restoration is required.

> `Pred.bupd_pure`, `Initial`, `fupd_soundness_of_holds`

**[56–109](../../no-step-index/NoStepIndex/Model/Inv/Soundness.lean#L56-L109)** Keep the private pointwise validity construction including the rank-zero case. Export the valid-base initializer and both mask specializations. No assumption about rank discipline of the decoder is required for soundness.

> `initW`, `initW_valid`, `initial_ownBase`, `fupd_soundness_mask`, `fupd_soundness`


<a id="file-28"></a>

## [Model/Inv/Limits.lean](../../no-step-index/NoStepIndex/Model/Inv/Limits.lean)

**[1–79](../../no-step-index/NoStepIndex/Model/Inv/Limits.lean#L1-L79)** Keep the point and section facts available for the external limits. Move the concrete obstructions alongside them in Limits if no interface term needs them. The handle result requires a nonempty namespace. A handle that fails to fit can still appear in a proof of a fitting assertion.

> `World.tagPoint`, `tagAt_holds_point`, `tagAt_not_holds_unit`, `tagAt_not_holds_sect`, `eq_of_tagAt_holds_point`, `invAt_holds_cell`, `not_fits_invAt`

**[80–137](../../no-step-index/NoStepIndex/Model/Inv/Limits.lean#L80-L137)** An incompatible fresh resource makes the update vacuous while soundness rules it out at the unit. Keep the arbitrary-bound obstruction before the top corollary. It excludes uniform closure under unbounded update. It does not show that every individual such update fails to fit.

> `fresh_wsat`, `not_fits_fupd_of_rankIn`, `not_fits_fupd_top`


<a id="file-29"></a>

## [Model/Inv/Ordinals.lean](../../no-step-index/NoStepIndex/Model/Inv/Ordinals.lean)

**[1–93](../../no-step-index/NoStepIndex/Model/Inv/Ordinals.lean#L1-L93)** Good separation of actual ordinal laws from syntactic numeral evaluation. Keep the low-priority comparisons and normalization. Linear successor recursion deserves a large-numeral test. Containment of omega is stronger than being bounded by omega. Show both situations.

> `instRankOrdinal`, `NatLe`, `NatLe.mk`, `NatLe.le`, `NatLe.zero`, `NatLe.succ`, `OrdNat`, `OrdNat.mk`, `OrdNat.eq`, `OrdNat.numeral`, `OrdNat.ofNat`, `OrdNat.zero`, `OrdNat.succ`, `RankLe.of_ordNat`, `RankLe.le_omega`, `RankIn.of_omega`, `RankEq.of_ordNat`


<a id="file-30"></a>

## [ProofMode/Invariants.lean](../../no-step-index/NoStepIndex/ProofMode/Invariants.lean)

**[1–77](../../no-step-index/NoStepIndex/ProofMode/Invariants.lean#L1-L77)** Keep the namespace locator separate from both accessors. The Unit witness and empty residual are appropriate. Document how to force the raw accessor if the higher priority native rule leaves `ReadsNative`. Both exceptions rely on the goal fixing the outputs.

> `intoInv_invAt`, `intoAcc_invAt`, `intoAcc_invP`


<a id="file-31"></a>

## [IProp.lean](../../no-step-index/NoStepIndex/IProp.lean)

**[1–26](../../no-step-index/NoStepIndex/IProp.lean#L1-L26)** A useful dependency boundary. Label the small base, universe-one constructor and fixed ordinal choice as program-logic design decisions. For the limit example require genuine sensitivity at arbitrarily high finite coordinates and independence above them. Syntactic occurrence alone proves neither.

> `iProp`

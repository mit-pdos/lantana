# Model tests and counterexamples

[Review](README.md) · [Index](index.md) · Names below are grouped by source location.

Distinguish a semantic counterexample, a witness that a sufficient condition is attainable, and a regression in instance search. For an implication intended to characterize a nonempty class, exhibit at least one inhabitant. The [upper stratum](evidence.md#even-zero-is-absent-from-the-upper-stratum) and [masked update at zero](evidence.md#fit-can-hold-at-either-exceptional-bound) show why both directions matter.

<a id="file-117"></a>

## [Tests/Model/Inv/Tower.lean](../../no-step-index/NoStepIndex/Tests/Model/Inv/Tower.lean)

**[1–57](../../no-step-index/NoStepIndex/Tests/Model/Inv/Tower.lean#L1-L57)** Keep both abstract openings. The basic-update example frames a surplus Q, and the second uses disjointness to expose two bodies simultaneously with no ordering needed between r and r′. Make that independence explicit.

**[58–91](../../no-step-index/NoStepIndex/Tests/Model/Inv/Tower.lean#L58-L91)** The `Nat` tests check a concrete maximum, actual nested allocation and a rank independent of a bound namespace. The extra Q makes a join nontrivial. Keep the mask proof visible here.

**[92–138](../../no-step-index/NoStepIndex/Tests/Model/Inv/Tower.lean#L92-L138)** The manual scoped instance is the point of the ordinal test. Show where uniform inference stops and why the existential fits at omega. Only the upper bound is established for arbitrary e, which could be trivial.

> `Tests.Model.Inv.Tower.flag`, `Tests.Model.Inv.Tower.hasRank_exists_flag`

**[139–175](../../no-step-index/NoStepIndex/Tests/Model/Inv/Tower.lean#L139-L175)** Valuable stored-update example. Closing before running the update restores the full mask. Keep the token contradiction as the reason that a second extraction cannot succeed.


<a id="file-118"></a>

## [Tests/Model/Inv/Namespaces.lean](../../no-step-index/NoStepIndex/Tests/Model/Inv/Namespaces.lean)

**[1–60](../../no-step-index/NoStepIndex/Tests/Model/Inv/Namespaces.lean#L1-L60)** Preserve both a parent mask hypothesis and the root test without hints. The two-level consequence checks inheritance and symmetry. Add a negative case for trying to open a descendant while the parent is removed.


<a id="file-119"></a>

## [Tests/Model/Foundations/Storage.lean](../../no-step-index/NoStepIndex/Tests/Model/Foundations/Storage.lean)

**[1–45](../../no-step-index/NoStepIndex/Tests/Model/Foundations/Storage.lean#L1-L45)** The negative and positive native receipt bounds and double save are an effective minimal tutorial. Keep the arbitrary rank and arbitrary fitting P.

> `Tests.Model.Foundations.Storage.receipt_rank`, `Tests.Model.Foundations.Storage.save_twice`

**[46–81](../../no-step-index/NoStepIndex/Tests/Model/Foundations/Storage.lean#L46-L81)** The constant label family and dependent allocation show how a receipt can name itself at the same rank while needing the successor to fit. Agreement needs no native projection. Promote this separation example to the theory guide.

> `Tests.Model.Foundations.Storage.SelfU`, `Tests.Model.Foundations.Storage.selfInterp`, `Tests.Model.Foundations.Storage.selfInterp_stratified`, `Tests.Model.Foundations.Storage.exists_savedProp_self`, `Tests.Model.Foundations.Storage.not_fits_selfInterp`

**[82–110](../../no-step-index/NoStepIndex/Tests/Model/Foundations/Storage.lean#L82-L110)** Empty labels give the other failed implication even for `True`. The vacuous stratification instance prevents readers attributing failure to a malformed decoder. Keep it.

> `Tests.Model.Foundations.Storage.EmptyU`, `Tests.Model.Foundations.Storage.emptyInterp`, `Tests.Model.Foundations.Storage.emptyInterp_stratified`, `Tests.Model.Foundations.Storage.not_storable_emptyInterp`


<a id="file-120"></a>

## [Tests/Model/Foundations/TwoClaims.lean](../../no-step-index/NoStepIndex/Tests/Model/Foundations/TwoClaims.lean)

**[1–37](../../no-step-index/NoStepIndex/Tests/Model/Foundations/TwoClaims.lean#L1-L37)** Excellent minimal example for the overview. Validity at false makes it universally maintainable, the other component defeats consistency if known, and the diagonal precludes equality with validity. Combine the two membership results into an exact characterization.

> `Tests.Model.Foundations.TwoClaims.valid`, `Tests.Model.Foundations.TwoClaims.first_known`, `Tests.Model.Foundations.TwoClaims.second_not_known`, `Tests.Model.Foundations.TwoClaims.no_solution`


<a id="file-121"></a>

## [Tests/Model/Foundations/StoredUpdate.lean](../../no-step-index/NoStepIndex/Tests/Model/Foundations/StoredUpdate.lean)

**[1–64](../../no-step-index/NoStepIndex/Tests/Model/Foundations/StoredUpdate.lean#L1-L64)** Keep this independent of HeapLang. The closed claim grammar, label family and rank-local decoder isolate the interaction of storage with knowledge. Emphasize that the index of the cell is r and the fit and update bound is its successor.

> `Tests.Model.Foundations.StoredUpdate.Claim`, `Tests.Model.Foundations.StoredUpdate.Claim.finish`, `Tests.Model.Foundations.StoredUpdate.Claim.copy`, `Tests.Model.Foundations.StoredUpdate.CellU`, `Tests.Model.Foundations.StoredUpdate.CellU.cell`, `Tests.Model.Foundations.StoredUpdate.WProp`, `Tests.Model.Foundations.StoredUpdate.cellInv`, `Tests.Model.Foundations.StoredUpdate.post`, `Tests.Model.Foundations.StoredUpdate.cellInterp`, `Tests.Model.Foundations.StoredUpdate.valid`, `Tests.Model.Foundations.StoredUpdate.update`

**[65–103](../../no-step-index/NoStepIndex/Tests/Model/Foundations/StoredUpdate.lean#L65-L103)** The two evaluation equations and fit chain expose every condition for storing the update. The local rank test in the decoder avoids needing bounds at unrelated ranks. These are useful steps in a worked derivation.

> `Tests.Model.Foundations.StoredUpdate.cellInterp_cell`, `Tests.Model.Foundations.StoredUpdate.cellInterp_self`, `Tests.Model.Foundations.StoredUpdate.fits_tokState`, `Tests.Model.Foundations.StoredUpdate.fits_post`, `Tests.Model.Foundations.StoredUpdate.cellInterp_stratified`, `Tests.Model.Foundations.StoredUpdate.fits_valid`, `Tests.Model.Foundations.StoredUpdate.fits_update`, `Tests.Model.Foundations.StoredUpdate.cellInterp_update_stratified`

**[104–137](../../no-step-index/NoStepIndex/Tests/Model/Foundations/StoredUpdate.lean#L104-L137)** Access and the two allocations specialize generic laws cleanly. Running requires consistency only after the handle is closed. The canonical result should remain a corollary of this general one.

> `Tests.Model.Foundations.StoredUpdate.cellInv_acc`, `Tests.Model.Foundations.StoredUpdate.cellInv_alloc`, `Tests.Model.Foundations.StoredUpdate.cellInv_alloc_self`, `Tests.Model.Foundations.StoredUpdate.cell_run_of`, `Tests.Model.Foundations.StoredUpdate.cell_run`

**[138–169](../../no-step-index/NoStepIndex/Tests/Model/Foundations/StoredUpdate.lean#L138-L169)** Finish changes the token and copy transfers the boxed claim to a fresh cell while retaining it. Neither proof invokes the ambient claim. Keep the general G in the two validity results.

> `Tests.Model.Foundations.StoredUpdate.finish_valid`, `Tests.Model.Foundations.StoredUpdate.finish_update`, `Tests.Model.Foundations.StoredUpdate.copy_valid`, `Tests.Model.Foundations.StoredUpdate.copy_update`

**[170–210](../../no-step-index/NoStepIndex/Tests/Model/Foundations/StoredUpdate.lean#L170-L210)** Self-allocation then execution is the main demonstration. The adequacy corollary also follows by shooting the initial token directly. Label it a check of the composed proof. Validity at `True` is a restriction on introduction, by itself no impossibility theorem. Include a failed introduction example. Separate cut variants from the canonical example.

> `Tests.Model.Foundations.StoredUpdate.finish_run`, `Tests.Model.Foundations.StoredUpdate.finish_adequate`, `Tests.Model.Foundations.StoredUpdate.update_valid_true`, `Tests.Model.Foundations.StoredUpdate.fits_updateAt`, `Tests.Model.Foundations.StoredUpdate.cell_runAt`


<a id="file-122"></a>

## [Tests/Model/Knowledge/Strata.lean](../../no-step-index/NoStepIndex/Tests/Model/Knowledge/Strata.lean)

**[1–29](../../no-step-index/NoStepIndex/Tests/Model/Knowledge/Strata.lean#L1-L29)** Keep the explicit finite well-founded order and dependency on lower strata. The self-dependency is negative at a successor. The lower condition alone does not fix the upper answer.

> `Tests.Model.Knowledge.Strata.Below`, `Tests.Model.Knowledge.Strata.acc_false`, `Tests.Model.Knowledge.Strata.below_wf`, `Tests.Model.Knowledge.Strata.valid`

**[30–44](../../no-step-index/NoStepIndex/Tests/Model/Knowledge/Strata.lean#L30-L44)** **Vacuous test.** `upper_zero` is true because the upper set is empty. The generated top already makes every upper claim invalid. See the checked proof in the evidence chapter. State emptiness and contrast with the lower singleton, or change the example and check membership too.

> `Tests.Model.Knowledge.Strata.Known`, `Tests.Model.Knowledge.Strata.upper_eq`, `Tests.Model.Knowledge.Strata.upper_zero`


<a id="file-123"></a>

## [Tests/Model/Ghost/Worlds.lean](../../no-step-index/NoStepIndex/Tests/Model/Ghost/Worlds.lean)

**[1–55](../../no-step-index/NoStepIndex/Tests/Model/Ghost/Worlds.lean#L1-L55)** The even-name supply and product equalities check concrete representations and instance search. Keep at least one test for reversed component order. Add repeated component types to document how selection works.

> `Tests.Model.Ghost.Worlds.even`, `Tests.Model.Ghost.Worlds.even_infiniteNames`, `Tests.Model.Ghost.Worlds.TwoGF`, `Tests.Model.Ghost.Worlds.TwoProp`

**[56–114](../../no-step-index/NoStepIndex/Tests/Model/Ghost/Worlds.lean#L56-L114)** Both runs end in a trivially inhabited proposition about even names. Their value is exercising agreement and invariant allocation through different registries. The agreement equalities are discarded. Make one post depend on an equality recovered from different presentations.

> `Tests.Model.Ghost.Worlds.ThreeGF`, `Tests.Model.Ghost.Worlds.ThreeProp`

**[115–166](../../no-step-index/NoStepIndex/Tests/Model/Ghost/Worlds.lean#L115-L166)** The sum reduction tests and `Bool` interpretation justify the native adapter and local bound. Keep the two openings sequential since their namespaces overlap.

> `Tests.Model.Ghost.Worlds.BoolU`, `Tests.Model.Ghost.Worlds.SumGF`, `Tests.Model.Ghost.Worlds.SumProp`, `Tests.Model.Ghost.Worlds.boolInterp`, `Tests.Model.Ghost.Worlds.boolInterp_stratified`

**[167–194](../../no-step-index/NoStepIndex/Tests/Model/Ghost/Worlds.lean#L167-L194)** Especially valuable. Allocate first, then existentially choose the decoder indexed by the name. Explain that the saved body uses the old interpretation and the newly allocated invariant uses the new one.

> `Tests.Model.Ghost.Worlds.savedInterp`


<a id="file-124"></a>

## [Tests/Model/Ghost/BaseNames.lean](../../no-step-index/NoStepIndex/Tests/Model/Ghost/BaseNames.lean)

**[1–59](../../no-step-index/NoStepIndex/Tests/Model/Ghost/BaseNames.lean#L1-L59)** Keep a polymorphic payload token as a fixture. Allocation, exclusion, mutation, arbitrary fit, inferred rank and native storage tell a coherent story. Cross-link the narrower production token.

> `Tests.Model.Ghost.BaseNames.Tok`, `Tests.Model.Ghost.BaseNames.tok`, `Tests.Model.Ghost.BaseNames.tok_alloc`, `Tests.Model.Ghost.BaseNames.tok_exclusive`, `Tests.Model.Ghost.BaseNames.tok_update`, `Tests.Model.Ghost.BaseNames.fits_tok`, `Tests.Model.Ghost.BaseNames.hasRank_tok`

**[60–96](../../no-step-index/NoStepIndex/Tests/Model/Ghost/BaseNames.lean#L60-L96)** The product distinguishes `Nat` and `Bool` even at one name. The final negative test proves impossibility of two counters. Also construct a valid same-name counter and flag to substantiate the positive part of the comment.

> `Tests.Model.Ghost.BaseNames.TBase`


<a id="file-125"></a>

## [Tests/Model/Ghost/Saved.lean](../../no-step-index/NoStepIndex/Tests/Model/Ghost/Saved.lean)

**[1–52](../../no-step-index/NoStepIndex/Tests/Model/Ghost/Saved.lean#L1-L52)** Keep the two agreements with the actual inner receipt. Equality of the outer descriptions alone need not exhibit any inner receipt. The full update followed by splitting checks the correct storage constraint.

**[53–87](../../no-step-index/NoStepIndex/Tests/Model/Ghost/Saved.lean#L53-L87)** The exclusive pointer records both rank and name. Its authority, fragment, empty allocation, agreement and joint update are simple enough to factor as a rank-independent variable library.

> `Tests.Model.Ghost.Saved.AuthPtr.Ptr`, `Tests.Model.Ghost.Saved.AuthPtr.WProp`, `Tests.Model.Ghost.Saved.AuthPtr.ptrAuth`, `Tests.Model.Ghost.Saved.AuthPtr.ptrFrag`, `Tests.Model.Ghost.Saved.AuthPtr.hasRank_ptrAuth`, `Tests.Model.Ghost.Saved.AuthPtr.ptrNone`, `Tests.Model.Ghost.Saved.AuthPtr.ptr_alloc`, `Tests.Model.Ghost.Saved.AuthPtr.ptr_agree`, `Tests.Model.Ghost.Saved.AuthPtr.ptr_update`

**[88–145](../../no-step-index/NoStepIndex/Tests/Model/Ghost/Saved.lean#L88-L145)** Fresh saving plus redirection supports a change of rank. Keep that distinction from in-place update. Explain why the inferred rank is part of the representation and why old discarded receipts do not authorize mutation.

> `Tests.Model.Ghost.Saved.AuthPtr.mutablePropAuth`, `Tests.Model.Ghost.Saved.AuthPtr.mutableProp`, `Tests.Model.Ghost.Saved.AuthPtr.fits_mutablePropAuth`, `Tests.Model.Ghost.Saved.AuthPtr.hasRank_mutablePropAuth`, `Tests.Model.Ghost.Saved.AuthPtr.mutableProp_alloc`, `Tests.Model.Ghost.Saved.AuthPtr.mutableProp_agree`, `Tests.Model.Ghost.Saved.AuthPtr.mutableProp_update`

**[146–173](../../no-step-index/NoStepIndex/Tests/Model/Ghost/Saved.lean#L146-L173)** Useful bounded existential under an invariant. The proof obtains equality and never uses it. Give a separate observation rule or describe the example as exchange. The stated post only returns the new fragment.


<a id="file-126"></a>

## [Tests/Model/Ghost/OneShot.lean](../../no-step-index/NoStepIndex/Tests/Model/Ghost/OneShot.lean)

**[1–72](../../no-step-index/NoStepIndex/Tests/Model/Ghost/OneShot.lean#L1-L72)** Keep a sealed test algebra for repeated countermodels, with Unit payload and explicit instances for small terms. Distinguish the algebra unit, exclusive pending and persistent shot. The frame check and exact valid extensions do the real work here.

> `Tests.Model.Ghost.OneShot`, `Tests.Model.Ghost.OneShot.instUCMRA`, `Tests.Model.Ghost.OneShot.instIsInc`, `Tests.Model.Ghost.OneShot.empty`, `Tests.Model.Ghost.OneShot.pending`, `Tests.Model.Ghost.OneShot.shot`, `Tests.Model.Ghost.OneShot.shot_coreId`, `Tests.Model.Ghost.OneShot.not_valid_pending_op_shot`, `Tests.Model.Ghost.OneShot.valid_shot_op_of_valid_op`, `Tests.Model.Ghost.OneShot.pending_shot`, `Tests.Model.Ghost.OneShot.eq_empty_of_valid_pending_op`, `Tests.Model.Ghost.OneShot.eq_pending_of_ord`, `Tests.Model.Ghost.OneShot.eq_shot_of_ord`

**[73–90](../../no-step-index/NoStepIndex/Tests/Model/Ghost/OneShot.lean#L73-L90)** The state disjunction admits an idempotent firing action in any matching world. Keep this short BI bridge beside the algebra, as shared test support.

> `Tests.Model.Ghost.OneShot.tokState`, `Tests.Model.Ghost.OneShot.tokState_shot`


<a id="file-127"></a>

## [Tests/Model/Ghost/Libraries.lean](../../no-step-index/NoStepIndex/Tests/Model/Ghost/Libraries.lean)

**[1–47](../../no-step-index/NoStepIndex/Tests/Model/Ghost/Libraries.lean#L1-L47)** Keep the combined product and projections. The ordinal signature and concrete tree map are appropriate integration fixtures. Qualify the header's “no side condition” with the native, rank and namespace assumptions.

> `Tests.Model.Ghost.Libraries.NatMap`, `Tests.Model.Ghost.Libraries.Base`

**[48–92](../../no-step-index/NoStepIndex/Tests/Model/Ghost/Libraries.lean#L48-L92)** The flag transfers a token and recombines two halves to update. Keep the impossible prior-set case and the explicit cofinite distinctness test. These test different guarantees.

> `Tests.Model.Ghost.Libraries.flag`, `Tests.Model.Ghost.Libraries.flag_alloc`, `Tests.Model.Ghost.Libraries.flag_set`, `Tests.Model.Ghost.Libraries.tokens_distinct`

**[93–152](../../no-step-index/NoStepIndex/Tests/Model/Ghost/Libraries.lean#L93-L152)** The tick proof advances the hidden authority then weakens the bound. Keep m independent of n. The map tests preserve lookup information during update and consume all fragments during deletion. Normalize the self-difference to empty for a client-facing corollary.

> `Tests.Model.Ghost.Libraries.counter`, `Tests.Model.Ghost.Libraries.counter_alloc`, `Tests.Model.Ghost.Libraries.counter_tick`, `Tests.Model.Ghost.Libraries.ghostMap_lookup_update`, `Tests.Model.Ghost.Libraries.ghostMap_alloc_delete_big`

**[153–169](../../no-step-index/NoStepIndex/Tests/Model/Ghost/Libraries.lean#L153-L169)** Useful independent test that combining fractions gives both value equality and the full spatial resource. Retain in this product fixture.

> `Tests.Model.Ghost.Libraries.pointsTo_halves`


<a id="file-128"></a>

## [Tests/Model/Ranks/Naturals.lean](../../no-step-index/NoStepIndex/Tests/Model/Ranks/Naturals.lean)

**[1–34](../../no-step-index/NoStepIndex/Tests/Model/Ranks/Naturals.lean#L1-L34)** The order on `Nat` and two comparison instances are reusable. Move to an opt-in rank module. They are global through the all-tests import and clients of Core alone do not get them.

> `instRankNat`, `RankLe.nat_zero`, `RankLe.nat_succ`


<a id="file-129"></a>

## [Tests/Model/Ranks/Omega.lean](../../no-step-index/NoStepIndex/Tests/Model/Ranks/Omega.lean)

**[1–33](../../no-step-index/NoStepIndex/Tests/Model/Ranks/Omega.lean#L1-L33)** Promote the existential bound to an ordinal helper, with a uniform upper-bound lemma for arbitrary indexed families. Keep the short finite-to-successor comparison only where actually needed.

> `Tests.Model.Ranks.Omega.ofNat_lt_succ_omega`, `Tests.Model.Ranks.Omega.hasRank_exists`


<a id="file-130"></a>

## [Tests/Model/Ranks/RankInference.lean](../../no-step-index/NoStepIndex/Tests/Model/Ranks/RankInference.lean)

**[1–66](../../no-step-index/NoStepIndex/Tests/Model/Ranks/RankInference.lean#L1-L66)** Good mix of exact upper bounds, higher-order domains and representation round trips. Replace existential search tests with specific expected ranks where the result is part of the inference contract. The later in the long term is semantically trivial here.

**[67–103](../../no-step-index/NoStepIndex/Tests/Model/Ranks/RankInference.lean#L67-L103)** Inference failure for the dependent family does not establish absence of a common semantic bound. Constant unit choices can be trivial. Keep the opaque wrapper, scoped repair and explicit local weakening. Contrast with the genuine non-fit theorem on inhabited handles.

> `Tests.Model.Ranks.RankInference.ownZero`, `Tests.Model.Ranks.RankInference.instHasRankNatOwnZeroOfNat`

**[104–125](../../no-step-index/NoStepIndex/Tests/Model/Ranks/RankInference.lean#L104-L125)** **Public API warning.** Identical `invP` text denotes unequal predicates after local weakening. Promote the last theorem into the manual and show an explicitly pinned rank for exported handles. Proof irrelevance cannot identify different indices.

> `Tests.Model.Ranks.RankInference.defaultHandle`, `Tests.Model.Ranks.RankInference.weakenedHandle`, `Tests.Model.Ranks.RankInference.fits_defaultHandle`, `Tests.Model.Ranks.RankInference.not_fits_weakenedHandle`, `Tests.Model.Ranks.RankInference.defaultHandle_ne_weakenedHandle`

**[126–186](../../no-step-index/NoStepIndex/Tests/Model/Ranks/RankInference.lean#L126-L186)** Keep the two ordinal tests and limit instance. At line 169 “exactly” describes the inferred expression. Minimality requires the later validity and non-unit hypotheses. Share the flag fixture with Tower without importing the instance into the negative test.

> `Tests.Model.Ranks.RankInference.flag`, `Tests.Model.Ranks.RankInference.hasRank_exists_flag`

**[187–199](../../no-step-index/NoStepIndex/Tests/Model/Ranks/RankInference.lean#L187-L199)** Strong semantic counterexample using one point and the unit. Only the finite coordinates are needed for validity and nontriviality. State that smaller hypothesis.

**[200–264](../../no-step-index/NoStepIndex/Tests/Model/Ranks/RankInference.lean#L200-L264)** Keep the abstract and numeric order cases. They document both sound boundaries and deliberately incomplete automation. In particular, successor syntax works where its definitionally equal numeral fails. Provide the explicit transport as a workaround.

**[265–303](../../no-step-index/NoStepIndex/Tests/Model/Ranks/RankInference.lean#L265-L303)** Keep the ordinal representations, strict boundary proof and abstract successor tests together. They show which facts are independent of numeral computation.

**[304–335](../../no-step-index/NoStepIndex/Tests/Model/Ranks/RankInference.lean#L304-L335)** **Incorrect comment at 317.** Both negative checks test elaboration. An equal-mask `True` update fits at every rank for either bound. At zero even arbitrary masks work at a positive fitting rank. See the checked proofs. Preserve the positive maximum test and add a direct theorem beside the failed synthesis.

**[336–364](../../no-step-index/NoStepIndex/Tests/Model/Ranks/RankInference.lean#L336-L364)** The final tests check normalization of comparable operands and successor through maximum in either order. Valuable because a propositionally equal answer can still break elaboration.


<a id="file-131"></a>

## [Tests/Model/Formula/Sums.lean](../../no-step-index/NoStepIndex/Tests/Model/Formula/Sums.lean)

**[1–49](../../no-step-index/NoStepIndex/Tests/Model/Formula/Sums.lean#L1-L49)** Keep separate operation wrappers even though all carry propositions. Distinct types determine installation. Unary guard versus nullary fact and refutation is a useful mixed signature.

> `Tests.Model.Formula.Sums.GuardOp`, `Tests.Model.Formula.Sums.GuardOp.mk`, `Tests.Model.Formula.Sums.GuardOp.fact`, `Tests.Model.Formula.Sums.FactOp`, `Tests.Model.Formula.Sums.FactOp.mk`, `Tests.Model.Formula.Sums.FactOp.fact`, `Tests.Model.Formula.Sums.RefutationOp`, `Tests.Model.Formula.Sums.RefutationOp.mk`, `Tests.Model.Formula.Sums.RefutationOp.fact`, `Tests.Model.Formula.Sums.guard`, `Tests.Model.Formula.Sums.facts`, `Tests.Model.Formula.Sums.refutations`

**[50–111](../../no-step-index/NoStepIndex/Tests/Model/Formula/Sums.lean#L50-L111)** Guard fit flows from the child, while both validities ignore the ambient assignment. The declared instances and two code constructors make a good library template. The guard elimination uses only validity at the installed theory. Retain that level of generality.

> `Tests.Model.Formula.Sums.guardAlgebra`, `Tests.Model.Formula.Sums.factsValidity`, `Tests.Model.Formula.Sums.refutationsValidity`, `Tests.Model.Formula.Sums.guard_algebraFor`, `Tests.Model.Formula.Sums.facts_validityFor`, `Tests.Model.Formula.Sums.refutations_validityFor`, `Tests.Model.Formula.Sums.factsValidity_preservesFitsAll`, `Tests.Model.Formula.Sums.refutationsValidity_preservesFitsAll`, `Tests.Model.Formula.Sums.guardCode`, `Tests.Model.Formula.Sums.factCode`, `Tests.Model.Formula.Sums.guard_fact`

**[112–167](../../no-step-index/NoStepIndex/Tests/Model/Formula/Sums.lean#L112-L167)** Manual assembly and slot equalities pin the associativity and choice policy. Keep the explicit Connectives instance visible as a remaining setup cost. The above-level checks belong with the extension tests.

> `Tests.Model.Formula.Sums.El`, `Tests.Model.Formula.Sums.nodes`, `Tests.Model.Formula.Sums.asks`, `Tests.Model.Formula.Sums.GF`, `Tests.Model.Formula.Sums.algebras`, `Tests.Model.Formula.Sums.level`, `Tests.Model.Formula.Sums.theory`, `Tests.Model.Formula.Sums.instConnectivesOrdinalUnitGFLevelTyNoneEl`

**[168–196](../../no-step-index/NoStepIndex/Tests/Model/Formula/Sums.lean#L168-L196)** The definitional dispatch checks make refactoring cost visible. The example ending in a handle is stronger evidence of interoperability than a reduction alone.

**[197–248](../../no-step-index/NoStepIndex/Tests/Model/Formula/Sums.lean#L197-L248)** The declared level is definitionally the manual level. Avoid duplicate Connectives instances for equal levels. Keep the singleton, empty part and right-biased duplicate tests and cross-reference explicit selection in `SmallWorlds`.

> `Tests.Model.Formula.Sums.declaredLevel`, `Tests.Model.Formula.Sums.declaredTheory`, `Tests.Model.Formula.Sums.instConnectivesOrdinalUnitGFDeclaredLevelTyNoneEl`, `Tests.Model.Formula.Sums.flag`


<a id="file-132"></a>

## [Tests/Model/Formula/TruthLibrary.lean](../../no-step-index/NoStepIndex/Tests/Model/Formula/TruthLibrary.lean)

**[1–39](../../no-step-index/NoStepIndex/Tests/Model/Formula/TruthLibrary.lean#L1-L39)** A useful complete third-party example. One child and no operative parameters suffice. The fit proof ignores injection so can supply the uniform `PreservesFitsAll` instance too.

> `Tests.Model.Formula.TruthLibrary.TruthOp`, `Tests.Model.Formula.TruthLibrary.TruthOp.truth`, `Tests.Model.Formula.TruthLibrary.truth`, `Tests.Model.Formula.TruthLibrary.truthValidity`, `Tests.Model.Formula.TruthLibrary.truthValidity_preservesFits`

**[40–67](../../no-step-index/NoStepIndex/Tests/Model/Formula/TruthLibrary.lean#L40-L67)** Keep local claim construction independent of installation. The code requires a slot and the laws require validity. Introduction is uniform on generated knowledge and elimination reads only canonical knowledge. This distinction belongs in the guide.

> `Tests.Model.Formula.TruthLibrary.Truth`, `Tests.Model.Formula.TruthLibrary.truthClaim`, `Tests.Model.Formula.TruthLibrary.truthCode`, `Tests.Model.Formula.TruthLibrary.truth_intro`, `Tests.Model.Formula.TruthLibrary.truth_elim`


<a id="file-133"></a>

## [Tests/Model/Formula/SmallWorlds.lean](../../no-step-index/NoStepIndex/Tests/Model/Formula/SmallWorlds.lean)

**[1–49](../../no-step-index/NoStepIndex/Tests/Model/Formula/SmallWorlds.lean#L1-L49)** Keep the small empty signature and large operation/position test. Use `Signature.none` for the former unless testing raw construction. A ground level with no nodes still needs a registry.

> `Tests.Model.Formula.SmallWorlds.noSlots`, `Tests.Model.Formula.SmallWorlds.bigFrag`, `Tests.Model.Formula.SmallWorlds.bigAsks`, `Tests.Model.Formula.SmallWorlds.BigGF`

**[50–83](../../no-step-index/NoStepIndex/Tests/Model/Formula/SmallWorlds.lean#L50-L83)** Excellent explicit duplicate installation. Both injection equations, recovery of children and disequality at distinct slots should inform the printer tests. Equal operation types do not identify a slot.

> `Tests.Model.Formula.SmallWorlds.flag`, `Tests.Model.Formula.SmallWorlds.twice`, `Tests.Model.Formula.SmallWorlds.flagAt`

**[84–131](../../no-step-index/NoStepIndex/Tests/Model/Formula/SmallWorlds.lean#L84-L131)** Manual dispatch, two slot witnesses and preservation by cases demonstrate the interface without sum automation. Retain one such example. Factor common pure facts with Sums if preserving the distinct universe tests.

> `Tests.Model.Formula.SmallWorlds.factFrag`, `Tests.Model.Formula.SmallWorlds.ToySlot`, `Tests.Model.Formula.SmallWorlds.ToySlot.truth`, `Tests.Model.Formula.SmallWorlds.ToySlot.fact`, `Tests.Model.Formula.SmallWorlds.toyAsks`, `Tests.Model.Formula.SmallWorlds.instFragmentInTruthToyAsks`, `Tests.Model.Formula.SmallWorlds.instFragmentInFactFragToyAsks`, `Tests.Model.Formula.SmallWorlds.factValidity`, `Tests.Model.Formula.SmallWorlds.toyTheory`, `Tests.Model.Formula.SmallWorlds.instTruthToyTheory`, `Tests.Model.Formula.SmallWorlds.instValidityInToyTheoryFactValidity`, `Tests.Model.Formula.SmallWorlds.instPreservesFitsToyTheory`, `Tests.Model.Formula.SmallWorlds.factCode`

**[132–181](../../no-step-index/NoStepIndex/Tests/Model/Formula/SmallWorlds.lean#L132-L181)** Nested elimination goes beyond dispatch and exercises both libraries. Keep decoder inference and the concrete ordinal instantiation. The final `Nat` quantification in an arbitrary higher universe is a particularly useful regression.


<a id="file-134"></a>

## [Tests/Model/Formula/UpdateWorld.lean](../../no-step-index/NoStepIndex/Tests/Model/Formula/UpdateWorld.lean)

**[1–67](../../no-step-index/NoStepIndex/Tests/Model/Formula/UpdateWorld.lean#L1-L67)** The single-ask restriction equation is stronger than a slot reduction. Keep both and distinguish a mask, which is data, from the enabled-token ownership bound. The stored body can be at zero while the update fits at its successor.

> `Tests.Model.Formula.UpdateWorld.nodes`, `Tests.Model.Formula.UpdateWorld.asks`, `Tests.Model.Formula.UpdateWorld.GF`, `Tests.Model.Formula.UpdateWorld.WProp`, `Tests.Model.Formula.UpdateWorld.theory`

**[68–104](../../no-step-index/NoStepIndex/Tests/Model/Formula/UpdateWorld.lean#L68-L104)** The native token, stored allocation, opening and shot prove the complete path. The update consequence rule is a reusable framed bind with three masks. Move it to Updates and generalize the world.

> `Tests.Model.Formula.UpdateWorld.cell`, `Tests.Model.Formula.UpdateWorld.allocCell`, `Tests.Model.Formula.UpdateWorld.allocCell_known`, `Tests.Model.Formula.UpdateWorld.allocCell_run`

**[105–121](../../no-step-index/NoStepIndex/Tests/Model/Formula/UpdateWorld.lean#L105-L121)** Retain the ground instantiation and pure consequence test as a check of soundness. The resulting proposition alone does not force use of a stored update.

> `Tests.Model.Formula.UpdateWorld.level`, `Tests.Model.Formula.UpdateWorld.instHandlesOrdinalOneShotGFLevel`


<a id="file-135"></a>

## [Tests/Model/Formula/ThirdParty.lean](../../no-step-index/NoStepIndex/Tests/Model/Formula/ThirdParty.lean)

**[1–47](../../no-step-index/NoStepIndex/Tests/Model/Formula/ThirdParty.lean#L1-L47)** The sequence theorem only uses two eliminations. Generalize beyond Ordinal and promote it with the consequence rule. Keep the one-slot instantiation as a regression.

> `Tests.Model.Formula.ThirdParty.storedUpdate_seq`

**[48–96](../../no-step-index/NoStepIndex/Tests/Model/Formula/ThirdParty.lean#L48-L96)** The hand-written slot family and preservation proof show extension beside updates without requiring handles. Contrast the boilerplate in the guide with the automatic construction in Sums.

> `Tests.Model.Formula.ThirdParty.AskSlot`, `Tests.Model.Formula.ThirdParty.AskSlot.update`, `Tests.Model.Formula.ThirdParty.AskSlot.truth`, `Tests.Model.Formula.ThirdParty.askParts`, `Tests.Model.Formula.ThirdParty.asks`, `Tests.Model.Formula.ThirdParty.nodes`, `Tests.Model.Formula.ThirdParty.GF`, `Tests.Model.Formula.ThirdParty.instFragmentInUpdatesAsks`, `Tests.Model.Formula.ThirdParty.instFragmentInTruthAsks`, `Tests.Model.Formula.ThirdParty.validity`, `Tests.Model.Formula.ThirdParty.theory`, `Tests.Model.Formula.ThirdParty.instUpdatesOrdinalUnitGFTheory`, `Tests.Model.Formula.ThirdParty.instTruthOrdinalUnitGFTheory`, `Tests.Model.Formula.ThirdParty.instPreservesFitsOrdinalUnitGFTheory`

**[97–127](../../no-step-index/NoStepIndex/Tests/Model/Formula/ThirdParty.lean#L97-L127)** Both nesting orders, known-to-stored conversion and a native premise cover different directions of interaction. Keep the arbitrary masks where they are genuinely supported.


<a id="file-136"></a>

## [Limits/Model/NegativeFixpoint.lean](../../no-step-index/NoStepIndex/Limits/Model/NegativeFixpoint.lean)

**[1–39](../../no-step-index/NoStepIndex/Limits/Model/NegativeFixpoint.lean#L1-L39)** Keep the general Curry consequence before the consistency specialization. The proof uses duplication of a boxed implication. The motivating invariant equation is an interpretation of the obstruction. Give an explicit reduction if claiming the file derives that equation from a particular program.

> `Limits.Model.NegativeFixpoint.curry`, `Limits.Model.NegativeFixpoint.no_negative_fixpoint`


<a id="file-137"></a>

## [Limits/Model/WorldUpdate.lean](../../no-step-index/NoStepIndex/Limits/Model/WorldUpdate.lean)

**[1–48](../../no-step-index/NoStepIndex/Limits/Model/WorldUpdate.lean#L1-L48)** The abstract wand and exact pending and shot characterizations set up an economical countermodel. Use the update lemma in the middle case or remove it if unused.

> `Limits.Model.WorldUpdate.worldUpd`, `Limits.Model.WorldUpdate.ownPending`, `Limits.Model.WorldUpdate.ownShot`, `Limits.Model.WorldUpdate.ownPending_holds_iff`, `Limits.Model.WorldUpdate.ownShot_holds_iff`, `Limits.Model.WorldUpdate.ownM_pending_shot`, `Limits.Model.WorldUpdate.ownPending_sep_ownShot`

**[49–87](../../no-step-index/NoStepIndex/Limits/Model/WorldUpdate.lean#L49-L87)** Keep all three worlds. Requiring pending back prevents transition, the disjunction permits firing and duplication, and `True` admits the hostile pending frame. Spell out that last frame in the theory overview.

> `Limits.Model.WorldUpdate.not_valid_worldUpd_ownPending`, `Limits.Model.WorldUpdate.valid_worldUpd_ownPending_or_ownShot`, `Limits.Model.WorldUpdate.not_valid_worldUpd_True`

**[88–103](../../no-step-index/NoStepIndex/Limits/Model/WorldUpdate.lean#L88-L103)** The two refutations are about varying W with a fixed post in this model. They do not prove a variance failure for every decoder or for the complete program transformer.

> `Limits.Model.WorldUpdate.not_monotone_worldUpd`, `Limits.Model.WorldUpdate.not_antitone_worldUpd`


<a id="file-138"></a>

## [Limits/Model/Diagonal.lean](../../no-step-index/NoStepIndex/Limits/Model/Diagonal.lean)

**[1–49](../../no-step-index/NoStepIndex/Limits/Model/Diagonal.lean#L1-L49)** A strong general impossibility theorem. `Name` zero merely picks a witness coordinate. Uniqueness at the tag point is critical. No native assumptions are needed until converting nonrepresentability into non-fit. Keep that separation.

> `Limits.Model.Diagonal.diagonal`, `Limits.Model.Diagonal.ne_diagonal`, `Limits.Model.Diagonal.not_fits_diagonal`


<a id="file-139"></a>

## [Limits/Model/FloorHandle.lean](../../no-step-index/NoStepIndex/Limits/Model/FloorHandle.lean)

**[1–44](../../no-step-index/NoStepIndex/Limits/Model/FloorHandle.lean#L1-L44)** Good general statement with an existential name and label followed by the handle case. The conclusion rules out a satisfiable native approximation entailing ownership. Qualify “no body” since `False` entails every handle.

> `Limits.Model.FloorHandle.floor_of_entails_exists_tag`, `Limits.Model.FloorHandle.floor_invAt`


<a id="file-140"></a>

## [Limits/Model/UpdateLimit.lean](../../no-step-index/NoStepIndex/Limits/Model/UpdateLimit.lean)

**[1–37](../../no-step-index/NoStepIndex/Limits/Model/UpdateLimit.lean#L1-L37)** The generated-top counterexample needs only membership in the signature. Keep the absence of an installed validity hypothesis. Generalize the rank and universes since soundness and the native `False` leaf suffice.

> `Limits.Model.UpdateLimit.falseCode`, `Limits.Model.UpdateLimit.not_storedUpdate_elim_generated`

**[38–64](../../no-step-index/NoStepIndex/Limits/Model/UpdateLimit.lean#L38-L64)** Keep the two mask directions distinct. The nested known claim is the informative result. The final `True` update could be obtained directly. Test an observable residual token or the intermediate mask if regressions are the concern.

> `Limits.Model.UpdateLimit.up`, `Limits.Model.UpdateLimit.down`, `Limits.Model.UpdateLimit.ownE_known_up`, `Limits.Model.UpdateLimit.known_down`, `Limits.Model.UpdateLimit.known_down_run`

**[65–94](../../no-step-index/NoStepIndex/Limits/Model/UpdateLimit.lean#L65-L94)** The concrete outside-mask instantiations check subtraction syntax. Add an inhabited excluded set to exercise strict difference. The final statement erases N.

> `Limits.Model.UpdateLimit.outside`


<a id="file-141"></a>

## [Limits/Model/NoRewriteUnderHandle.lean](../../no-step-index/NoStepIndex/Limits/Model/NoRewriteUnderHandle.lean)

**[1–48](../../no-step-index/NoStepIndex/Limits/Model/NoRewriteUnderHandle.lean#L1-L48)** Promote this distinction to the public code API. Extensional equality of all readings coexists with tag inequality at every name. Add the corresponding handle inequality for inhabited namespaces using the same tag point.

> `Limits.Model.NoRewriteUnderHandle.equal_reading_distinct_tags`

**[49–88](../../no-step-index/NoStepIndex/Limits/Model/NoRewriteUnderHandle.lean#L49-L88)** The wand varies between all-false and all-true assignments. Its handle has a constant reading and can be allocated from the appropriate wand. Keep these as three separate facts. They do not assert that both assignments are generated.

> `Limits.Model.NoRewriteUnderHandle.wandCode`, `Limits.Model.NoRewriteUnderHandle.eval_wandCode`, `Limits.Model.NoRewriteUnderHandle.eval_wandCode_ne`, `Limits.Model.NoRewriteUnderHandle.wandCode_handle_alloc`, `Limits.Model.NoRewriteUnderHandle.eval_inv_wandCode`

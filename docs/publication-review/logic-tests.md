# Program logic tests and counterexamples

[Review](README.md) · [Index](index.md) · Names below are grouped by source location.

The strongest tests come in pairs. Compare uniform and unrestricted transport, plain and licensed execution, and importing after a guard versus at the first call. Retain the negative examples as first-class results with explicit quantifiers. In particular the [criterion for converting a plain call to a claim](logic-tests.md#file-171) belongs with the main theory even if the concrete heap counterexample stays in this suite.

<a id="file-142"></a>

## [Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean)

**[1–61](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean#L1-L61)** The duplicate sequential proof earns its place as parallel testing of the primitive partial and total rules. In tutorial material derive partial from total once and explain the role of the empty call specification.

> `Tests.ProgramLogic.WeakestPre.HeapLangBasic.seq`, `Tests.ProgramLogic.WeakestPre.HeapLangBasic.seq_pwp`, `Tests.ProgramLogic.WeakestPre.HeapLangBasic.seq_twp`

**[62–109](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean#L62-L109)** Keep both the self-step proof and indexed count-up. The induction refutes totality given state interpretation and an update to `False`. Print that premise in the description or add a closed impossibility corollary.

> `Tests.ProgramLogic.WeakestPre.HeapLangBasic.loop`, `Tests.ProgramLogic.WeakestPre.HeapLangBasic.loopProg`, `Tests.ProgramLogic.WeakestPre.HeapLangBasic.loopProg_step`, `Tests.ProgramLogic.WeakestPre.HeapLangBasic.loop_pwp`, `Tests.ProgramLogic.WeakestPre.HeapLangBasic.countUp`, `Tests.ProgramLogic.WeakestPre.HeapLangBasic.countUp_pwp`, `Tests.ProgramLogic.WeakestPre.HeapLangBasic.loop_twp_false`

**[110–141](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean#L110-L141)** A useful measured heap loop. The `Nat` input rules out negative nonterminating cases. Strengthen the result with the unit return if presenting a specification to users.

> `Tests.ProgramLogic.WeakestPre.HeapLangBasic.countdown`, `Tests.ProgramLogic.WeakestPre.HeapLangBasic.countdown_twp`

**[142–193](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean#L142-L193)** Keep the abstract label interpretation and distinct thread masks. The two results are an upper bound on outcomes. No schedule witnesses are provided.

> `Tests.ProgramLogic.WeakestPre.HeapLangBasic.par`, `Tests.ProgramLogic.WeakestPre.HeapLangBasic.par_pwp`

**[194–247](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean#L194-L247)** The dependent allocation example explains the singleton exclusion better than a fixed namespace does. It is pure invariant theory, as the omitted heap instance confirms. Move to Inv. Keep the separate initial-state read as a HeapLang example. The nested options distinguish allocation from a freed entry.

> `Tests.ProgramLogic.WeakestPre.HeapLangBasic.stored_update_run`, `Tests.ProgramLogic.WeakestPre.HeapLangBasic.load`, `Tests.ProgramLogic.WeakestPre.HeapLangBasic.load_safe`


<a id="file-143"></a>

## [Tests/ProgramLogic/WeakestPre/Nested.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/Nested.lean)

**[1–68](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/Nested.lean#L1-L68)** The one-use token forces extraction and permits closing before changing bounds. Keep the example generic in the language. Parameterize the source bound and body rank in a reusable extraction law, retaining 3 and 6 as inference tests.

> `Tests.ProgramLogic.WeakestPre.Nested.nested`

**[69–97](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/Nested.lean#L69-L97)** Strict nonmembership applies to the computed rank, without implying semantic minimality of arbitrary WPs. Keep the boxed successor case to contrast reusable extraction with token exchange.


<a id="file-144"></a>

## [Tests/ProgramLogic/WeakestPre/OrdinalHeap.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/OrdinalHeap.lean)

**[1–59](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/OrdinalHeap.lean#L1-L59)** The local rank assigned to `emp` creates a genuinely indexed handle. The existential needs a uniform upper bound. Keep the manual omega instance and document why the mark rank is a successor.

> `Tests.ProgramLogic.WeakestPre.OrdinalHeap.WProp`, `Tests.ProgramLogic.WeakestPre.OrdinalHeap.hasRank_emp_ofNat`, `Tests.ProgramLogic.WeakestPre.OrdinalHeap.mark`, `Tests.ProgramLogic.WeakestPre.OrdinalHeap.mark_persistent`, `Tests.ProgramLogic.WeakestPre.OrdinalHeap.hasRank_mark`, `Tests.ProgramLogic.WeakestPre.OrdinalHeap.counterBody`, `Tests.ProgramLogic.WeakestPre.OrdinalHeap.hasRank_counterBody`

**[60–114](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/OrdinalHeap.lean#L60-L114)** This particular program only installs marks zero and one. Omega comes from the invariant's abstraction. Allocation under a reduced mask needs no separate opening, so both namespaces may coincide. The closed theorem only says the result is natural. Add an arbitrary input or repeated increments to exercise the unbounded design.

> `Tests.ProgramLogic.WeakestPre.OrdinalHeap.counter`, `Tests.ProgramLogic.WeakestPre.OrdinalHeap.mark_alloc`, `Tests.ProgramLogic.WeakestPre.OrdinalHeap.counter_spec`, `Tests.ProgramLogic.WeakestPre.OrdinalHeap.counter_safe`


<a id="file-145"></a>

## [Tests/ProgramLogic/WeakestPre/BackEdge.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/BackEdge.lean)

**[1–49](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/BackEdge.lean#L1-L49)** A deliberately degenerate shape test. The guard is paid by the nonvalue subexpression. In an injective context the return equality would contradict nonvalue. Test a real return to a family of related configurations, or keep the warning that the theorem models no concrete returning execution here.

> `Tests.ProgramLogic.WeakestPre.BackEdge.loop_pwp`


<a id="file-146"></a>

## [Tests/ProgramLogic/WeakestPre/HiddenLibrary.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/HiddenLibrary.lean)

**[1–94](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/HiddenLibrary.lean#L1-L94)** The two specs hide all state, constrain the literal calls and require the continuation at unit or every natural. The client proof tests union dispatch and arbitrary E. Generalize the method syntax to parameters if claiming independent replacement of implementations.

> `Tests.ProgramLogic.WeakestPre.HiddenLibrary.incr`, `Tests.ProgramLogic.WeakestPre.HiddenLibrary.read`, `Tests.ProgramLogic.WeakestPre.HiddenLibrary.client`, `Tests.ProgramLogic.WeakestPre.HiddenLibrary.incrSpec`, `Tests.ProgramLogic.WeakestPre.HiddenLibrary.readSpec`, `Tests.ProgramLogic.WeakestPre.HiddenLibrary.counterSpec`, `Tests.ProgramLogic.WeakestPre.HiddenLibrary.client_spec`

**[95–157](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/HiddenLibrary.lean#L95-L157)** Share the even-name fixture. The implementation opens separately for load and store. It can lose concurrent increments. Its proved property is preservation of natural values and the result of read can be any natural.

> `Tests.ProgramLogic.WeakestPre.HiddenLibrary.WProp`, `Tests.ProgramLogic.WeakestPre.HiddenLibrary.libNames`, `Tests.ProgramLogic.WeakestPre.HiddenLibrary.clientNames`, `Tests.ProgramLogic.WeakestPre.HiddenLibrary.libNames_infiniteNames`, `Tests.ProgramLogic.WeakestPre.HiddenLibrary.counterBody`, `Tests.ProgramLogic.WeakestPre.HiddenLibrary.counterInv`, `Tests.ProgramLogic.WeakestPre.HiddenLibrary.counter_step`

**[158–185](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/HiddenLibrary.lean#L158-L185)** Linking under the enlarged mask is the main result. Keep `main_closed` and the final empty-interface safety theorem together. The two increments yield no numerical lower bound through this interface.

> `Tests.ProgramLogic.WeakestPre.HiddenLibrary.main`, `Tests.ProgramLogic.WeakestPre.HiddenLibrary.main_closed`, `Tests.ProgramLogic.WeakestPre.HiddenLibrary.main_safe`


<a id="file-147"></a>

## [Tests/ProgramLogic/Knowledge/StoredTask.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/StoredTask.lean)

**[1–64](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/StoredTask.lean#L1-L64)** A strong minimal model without a native label. Local decoder fit suffices. The arbitrary decoder access wrapper is reused by factorial. Floor collapse requires an inhabitation argument to imply non-fit. State the nonempty namespace condition when drawing that conclusion.

> `Tests.ProgramLogic.Knowledge.StoredTask.CellU`, `Tests.ProgramLogic.Knowledge.StoredTask.CellU.cell`, `Tests.ProgramLogic.Knowledge.StoredTask.CellGF`, `Tests.ProgramLogic.Knowledge.StoredTask.Base`, `Tests.ProgramLogic.Knowledge.StoredTask.WProp`, `Tests.ProgramLogic.Knowledge.StoredTask.cellInterp`, `Tests.ProgramLogic.Knowledge.StoredTask.cellInterp_decBelow`, `Tests.ProgramLogic.Knowledge.StoredTask.cellInv`, `Tests.ProgramLogic.Knowledge.StoredTask.cellInv_acc`, `Tests.ProgramLogic.Knowledge.StoredTask.floor_cellInv`

**[65–86](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/StoredTask.lean#L65-L86)** Keep the unit thunk and `True` contract for isolating recursive storage. The rank obligation includes state and fork posts, and the fit is at the successor. The rank-r label provides a separate route to storage.

> `Tests.ProgramLogic.Knowledge.StoredTask.tasks`, `Tests.ProgramLogic.Knowledge.StoredTask.tasks_atRank`, `Tests.ProgramLogic.Knowledge.StoredTask.isTask`, `Tests.ProgramLogic.Knowledge.StoredTask.fits_isTask`

**[87–112](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/StoredTask.lean#L87-L112)** The first rule abstracts over how a token runs and the second uses the ambient licence. Keep the distinction between any guard context and an ordinary empty-interface WP.

> `Tests.ProgramLogic.Knowledge.StoredTask.gwp_run_cell_of`, `Tests.ProgramLogic.Knowledge.StoredTask.gwp_run_cell`

**[113–145](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/StoredTask.lean#L113-L145)** Calling an unknown occupant and reinstalling oneself use different introduction rules. Preserve the two short proofs side by side. Add a pointer to a closed use.

> `Tests.ProgramLogic.Knowledge.StoredTask.knot`, `Tests.ProgramLogic.Knowledge.StoredTask.storeSelf`, `Tests.ProgramLogic.Knowledge.StoredTask.knot_isTask`, `Tests.ProgramLogic.Knowledge.StoredTask.storeSelf_isTask`


<a id="file-148"></a>

## [Tests/ProgramLogic/Knowledge/KnotFactorial.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/KnotFactorial.lean)

**[1–56](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/KnotFactorial.lean#L1-L56)** The pure factorial equations and parameterized decoder prepare a stronger total example. Factor the claim-indexed cell interpolation and allocation with `StoredTask` when another example needs families of arguments.

> `Tests.ProgramLogic.Knowledge.KnotFactorial.factorial`, `Tests.ProgramLogic.Knowledge.KnotFactorial.factorial_succ`, `Tests.ProgramLogic.Knowledge.KnotFactorial.cellInterp`, `Tests.ProgramLogic.Knowledge.KnotFactorial.cellInterp_decBelow`, `Tests.ProgramLogic.Knowledge.KnotFactorial.cellInv_alloc_self`

**[57–85](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/KnotFactorial.lean#L57-L85)** Keep the exact factorial post, fit proof and explicit source expansion. The closed main duplicates the program syntax. Use a common syntax constructor or a lemma relating the closure after substitution to fact.

> `Tests.ProgramLogic.Knowledge.KnotFactorial.factClaims`, `Tests.ProgramLogic.Knowledge.KnotFactorial.factClaims_atRank`, `Tests.ProgramLogic.Knowledge.KnotFactorial.fact`, `Tests.ProgramLogic.Knowledge.KnotFactorial.fact_def`, `Tests.ProgramLogic.Knowledge.KnotFactorial.main`

**[86–123](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/KnotFactorial.lean#L86-L123)** The order depends only on the argument. This permits recursion through a different function read from the cell. Keep canonical elimination separate from the load continuation, which works for arbitrary knowledge.

> `Tests.ProgramLogic.Knowledge.KnotFactorial.factLt`, `Tests.ProgramLogic.Knowledge.KnotFactorial.factLt_wf`, `Tests.ProgramLogic.Knowledge.KnotFactorial.factKnowT`, `Tests.ProgramLogic.Knowledge.KnotFactorial.isFactT`, `Tests.ProgramLogic.Knowledge.KnotFactorial.factDecT`, `Tests.ProgramLogic.Knowledge.KnotFactorial.fits_isFactT`, `Tests.ProgramLogic.Knowledge.KnotFactorial.isFactT_twp`, `Tests.ProgramLogic.Knowledge.KnotFactorial.twp_load_cell`

**[124–152](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/KnotFactorial.lean#L124-L152)** Fix the comment. The smaller claim concerns the loaded function at k. It can differ from fact l. Arithmetic at the call and final multiplication justifies the `Nat` to `Int` encoding.

> `Tests.ProgramLogic.Knowledge.KnotFactorial.fact_isFactT`

**[153–191](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/KnotFactorial.lean#L153-L191)** The closed logical result includes 120, but `main_total` only exports strong normalization. Pair it with operational adequacy at 120 and parameterize the call by n, using five as the evaluation test.

> `Tests.ProgramLogic.Knowledge.KnotFactorial.main_twp`, `Tests.ProgramLogic.Knowledge.KnotFactorial.main_total`


<a id="file-149"></a>

## [Tests/ProgramLogic/Knowledge/Callback.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Callback.lean)

**[1–65](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Callback.lean#L1-L65)** The extra native and saved components distinguish this fixture from `StoredTask`. The demo's second call can recurse. State which theorem, if any, gives a closed guarantee for demo. Keep the decoder bound local.

> `Tests.ProgramLogic.Knowledge.Callback.exchange`, `Tests.ProgramLogic.Knowledge.Callback.skip`, `Tests.ProgramLogic.Knowledge.Callback.demo`, `Tests.ProgramLogic.Knowledge.Callback.CellU`, `Tests.ProgramLogic.Knowledge.Callback.CellGF`, `Tests.ProgramLogic.Knowledge.Callback.WProp`, `Tests.ProgramLogic.Knowledge.Callback.body`, `Tests.ProgramLogic.Knowledge.Callback.cellInterp`, `Tests.ProgramLogic.Knowledge.Callback.worldInterp`, `Tests.ProgramLogic.Knowledge.Callback.worldInterp_decBelow`

**[66–104](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Callback.lean#L66-L104)** Share the common task fields and elementary fit obligations. The full namespace makes the atomic exchange proof simple but prevents unrelated nested openings. Keep the separation between canonical execution and relative execution by licence.

> `Tests.ProgramLogic.Knowledge.Callback.tasks`, `Tests.ProgramLogic.Knowledge.Callback.tasks_atRank`, `Tests.ProgramLogic.Knowledge.Callback.isTask`, `Tests.ProgramLogic.Knowledge.Callback.taskInterp`, `Tests.ProgramLogic.Knowledge.Callback.handle`, `Tests.ProgramLogic.Knowledge.Callback.handle_acc`, `Tests.ProgramLogic.Knowledge.Callback.isTask_pwp`

**[105–122](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Callback.lean#L105-L122)** Good single-claim coinduction. Close with the claim being proved, then dispatch the previous occupant. The two uses should remain visibly separate.

> `Tests.ProgramLogic.Knowledge.Callback.exchange_isTask`

**[123–150](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Callback.lean#L123-L150)** Keep `both_routes`. The two receipt allocations use different bodies, the second a client package. A saved description certifies identity without granting the packaged resources. Explain that distinction in `save_both`.

> `Tests.ProgramLogic.Knowledge.Callback.both_routes`, `Tests.ProgramLogic.Knowledge.Callback.package`, `Tests.ProgramLogic.Knowledge.Callback.fits_package`, `Tests.ProgramLogic.Knowledge.Callback.save_both`

**[151–185](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Callback.lean#L151-L185)** The outer invariant instead takes actual resources. Its rank bound is stronger and execution happens after reclosure. Permit an arbitrary namespace and an explicitly weakened fit for a private P.

> `Tests.ProgramLogic.Knowledge.Callback.hasRank_package`, `Tests.ProgramLogic.Knowledge.Callback.outer`, `Tests.ProgramLogic.Knowledge.Callback.outer_alloc`, `Tests.ProgramLogic.Knowledge.Callback.outer_run`


<a id="file-150"></a>

## [Tests/ProgramLogic/Knowledge/CallbackDecoder.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/CallbackDecoder.lean)

**[1–43](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/CallbackDecoder.lean#L1-L43)** Flooring enforces stratification for arbitrary G. Equality with the original interpreter uses a single uniform bound at the successor of zero. Keep that restriction visible in the name or section heading.

> `Tests.ProgramLogic.Knowledge.CallbackDecoder.flooredInterp`, `Tests.ProgramLogic.Knowledge.CallbackDecoder.flooredInterp_stratified`, `Tests.ProgramLogic.Knowledge.CallbackDecoder.flooredTasks`, `Tests.ProgramLogic.Knowledge.CallbackDecoder.flooredInterp_eq_cellInterp`

**[44–64](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/CallbackDecoder.lean#L44-L64)** The equality uses agreement on fitting assignments and one-sided preservation. It does not require global equality of decoders. Keep the stratification corollary to show the practical use of replacement.

> `Tests.ProgramLogic.Knowledge.CallbackDecoder.same_tasks`, `Tests.ProgramLogic.Knowledge.CallbackDecoder.cellInterp_stratified`


<a id="file-151"></a>

## [Tests/ProgramLogic/Knowledge/Replacement.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Replacement.lean)

**[1–50](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Replacement.lean#L1-L50)** Retain the three derivations as tests connecting elementary position rules to replacement. Negative input needs no reverse bridge, positive output does, and the two-step proof freezes one occurrence to handle coincident claims. Add a concrete coincident case.


<a id="file-152"></a>

## [Tests/ProgramLogic/Knowledge/Ambient.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Ambient.lean)

**[1–80](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Ambient.lean#L1-L80)** Keep the tokenized twice theorem with distinct required and ambient masks. It tests linear use at both inputs. The `emp` operation, fixed decoder and uniform post explain why an ordinary proof can be introduced as known.

> `Tests.ProgramLogic.Knowledge.Ambient.incrSpec`, `Tests.ProgramLogic.Knowledge.Ambient.twice`, `Tests.ProgramLogic.Knowledge.Ambient.claims`, `Tests.ProgramLogic.Knowledge.Ambient.twice_spec_of`, `Tests.ProgramLogic.Knowledge.Ambient.twice_spec`, `Tests.ProgramLogic.Knowledge.Ambient.twice_known`

**[81–105](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Ambient.lean#L81-L105)** The exact result at four exercises two instantiations of the stored family. Factor the repeated conversion from known to a call with a `True` precondition.

> `Tests.ProgramLogic.Knowledge.Ambient.client`, `Tests.ProgramLogic.Knowledge.Ambient.client_spec`

**[106–139](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Ambient.lean#L106-L139)** The ordinary implementation WP and the guarded implementation obligation differ. Emphasize the initial beta step in the latter. Closure discharges the ambient calls. A final adequacy check would protect the last boundary.

> `Tests.ProgramLogic.Knowledge.Ambient.incr`, `Tests.ProgramLogic.Knowledge.Ambient.incr_wp`, `Tests.ProgramLogic.Knowledge.Ambient.incr_step`, `Tests.ProgramLogic.Knowledge.Ambient.client_closed`


<a id="file-153"></a>

## [Tests/ProgramLogic/Knowledge/Linking.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Linking.lean)

**[1–67](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Linking.lean#L1-L67)** Good reuse of the lower proof with resource-bearing callbacks. The three upper constructors separate the service, imported exact call and larger-mask consequence. Preserve the strictly weaker existential post to exercise the consequence rule.

> `Tests.ProgramLogic.Knowledge.Linking.callbackSpec`, `Tests.ProgramLogic.Knowledge.Linking.lower_known`, `Tests.ProgramLogic.Knowledge.Linking.Claim`, `Tests.ProgramLogic.Knowledge.Linking.Claim.call`, `Tests.ProgramLogic.Knowledge.Linking.Claim.twice`, `Tests.ProgramLogic.Knowledge.Linking.Claim.above`, `Tests.ProgramLogic.Knowledge.Linking.upper`

**[68–101](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Linking.lean#L68-L101)** The comparison uses the same decoder and established upper tokens. Neither upper call is derived from the import itself. Keep that dependency explicit to forestall circular interpretations. Demonstrate a concrete provider once.

> `Tests.ProgramLogic.Knowledge.Linking.callback_le`, `Tests.ProgramLogic.Knowledge.Linking.upper_twice`, `Tests.ProgramLogic.Knowledge.Linking.upper_above`


<a id="file-154"></a>

## [Tests/ProgramLogic/Knowledge/Mutual.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Mutual.lean)

**[1–78](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Mutual.lean#L1-L78)** The integer domain includes negative inputs that keep decreasing. This is a useful partial-correctness test. The shared step lemma demands a predecessor token and the parity equation even at zero where neither is used. Weaken these to nonzero inputs if promoting the lemma.

> `Tests.ProgramLogic.Knowledge.Mutual.isEven`, `Tests.ProgramLogic.Knowledge.Mutual.isOdd`, `Tests.ProgramLogic.Knowledge.Mutual.even`, `Tests.ProgramLogic.Knowledge.Mutual.odd`, `Tests.ProgramLogic.Knowledge.Mutual.partSpec`, `Tests.ProgramLogic.Knowledge.Mutual.part_spec`

**[79–119](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Mutual.lean#L79-L119)** The two specializations and union closing theorem preserve arbitrary residual J. Share the repeated continuation conversion between branches if it can keep the call inclusion visible.

> `Tests.ProgramLogic.Knowledge.Mutual.even_spec`, `Tests.ProgramLogic.Knowledge.Mutual.odd_spec`, `Tests.ProgramLogic.Knowledge.Mutual.evenSpec`, `Tests.ProgramLogic.Knowledge.Mutual.oddSpec`, `Tests.ProgramLogic.Knowledge.Mutual.parity_close`

**[120–187](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Mutual.lean#L120-L187)** Good contrast with closure by a single known family. Keep the inclusion proof free of heap and registry assumptions. Factor the last paired validity proofs via the common step lemma. Explicitly document why simultaneous coinduction needs no integer well-foundedness.

> `Tests.ProgramLogic.Knowledge.Mutual.Claim`, `Tests.ProgramLogic.Knowledge.Mutual.Claim.even`, `Tests.ProgramLogic.Knowledge.Mutual.Claim.odd`, `Tests.ProgramLogic.Knowledge.Mutual.parity`, `Tests.ProgramLogic.Knowledge.Mutual.partSpec_le_relative`, `Tests.ProgramLogic.Knowledge.Mutual.even_valid`, `Tests.ProgramLogic.Knowledge.Mutual.odd_valid`, `Tests.ProgramLogic.Knowledge.Mutual.parity_known`


<a id="file-155"></a>

## [Tests/ProgramLogic/Formula/World.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/World.lean)

**[1–67](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/World.lean#L1-L67)** Keep the fixed rank-zero calls-only world as a fixture. Explicit Boolean slots exercise manual installation. Explain the choice to import the replacement extension here, since it makes all downstream tests see it.

> `Tests.ProgramLogic.Formula.World.Base`, `Tests.ProgramLogic.Formula.World.El`, `Tests.ProgramLogic.Formula.World.nodeParts`, `Tests.ProgramLogic.Formula.World.nodes`, `Tests.ProgramLogic.Formula.World.asks`, `Tests.ProgramLogic.Formula.World.U`, `Tests.ProgramLogic.Formula.World.GF`, `Tests.ProgramLogic.Formula.World.WProp`, `Tests.ProgramLogic.Formula.World.Raw`, `Tests.ProgramLogic.Formula.World.Claim`, `Tests.ProgramLogic.Formula.World.CallClaim`, `Tests.ProgramLogic.Formula.World.Know`, `Tests.ProgramLogic.Formula.World.instFragmentInHandlesNodes`, `Tests.ProgramLogic.Formula.World.instFragmentInConnectivesTyNoneElNodes`

**[68–101](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/World.lean#L68-L101)** The algebras, theory and WP aliases give a useful short vocabulary. Preserve fine distinctions between Generated, known, `plainKnown` and top. Prefer level projections where duplicate type aliases add no unification benefit.

> `Tests.ProgramLogic.Formula.World.algebrasAt`, `Tests.ProgramLogic.Formula.World.level`, `Tests.ProgramLogic.Formula.World.instHandlesOrdinalBaseGFLevel`, `Tests.ProgramLogic.Formula.World.instConnectivesOrdinalBaseGFLevelTyNoneEl`, `Tests.ProgramLogic.Formula.World.theory`, `Tests.ProgramLogic.Formula.World.Generated`, `Tests.ProgramLogic.Formula.World.known`, `Tests.ProgramLogic.Formula.World.wp`, `Tests.ProgramLogic.Formula.World.plain`, `Tests.ProgramLogic.Formula.World.plainKnown`, `Tests.ProgramLogic.Formula.World.top`

**[102–140](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/World.lean#L102-L140)** The by-definition call wrappers expose a real ergonomics issue. Record the failing public constructor application and fix unification there. Native `True` for the precondition and coded pure `True` for the post are deliberate syntax choices. Keep `makeCell` and the inferred bounds as shared tests.

> `Tests.ProgramLogic.Formula.World.tripleClaim`, `Tests.ProgramLogic.Formula.World.callClaim`, `Tests.ProgramLogic.Formula.World.task`, `Tests.ProgramLogic.Formula.World.pt`, `Tests.ProgramLogic.Formula.World.makeCell`


<a id="file-156"></a>

## [Tests/ProgramLogic/Formula/NativeLeaves.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/NativeLeaves.lean)

**[1–58](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/NativeLeaves.lean#L1-L58)** The shape equalities and mixed universe fixture test carrier substitution and native injection. Use the empty signature API except for a deliberately raw fixture.

> `Tests.ProgramLogic.Formula.NativeLeaves.bigSig`, `Tests.ProgramLogic.Formula.NativeLeaves.FormU`, `Tests.ProgramLogic.Formula.NativeLeaves.FormGF`

**[59–91](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/NativeLeaves.lean#L59-L91)** The concrete handle equality, `ReadsNative` and rank-zero `True` case clarify the difference between a formula handle and an `invP` handle. Keep both.

> `Tests.ProgramLogic.Formula.NativeLeaves.level_interp_native_true`

**[92–120](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/NativeLeaves.lean#L92-L120)** Positive ground rank is important. Lower native leaves survive by lift while uninstalled lower asks and nodes return `False`. Preserve all three cases.

> `Tests.ProgramLogic.Formula.NativeLeaves.ground_interp_native_true`, `Tests.ProgramLogic.Formula.NativeLeaves.ground_interp_call`, `Tests.ProgramLogic.Formula.NativeLeaves.ground_interp_node`

**[121–166](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/NativeLeaves.lean#L121-L166)** The gap between zero and two distinguishes a copied lower reading from the default. Include a node in the gap as well as the call and native tests to match the header.

> `Tests.ProgramLogic.Formula.NativeLeaves.one`, `Tests.ProgramLogic.Formula.NativeLeaves.two`, `Tests.ProgramLogic.Formula.NativeLeaves.zero_lt_two`, `Tests.ProgramLogic.Formula.NativeLeaves.levelTwo`, `Tests.ProgramLogic.Formula.NativeLeaves.above_interp_native_true`, `Tests.ProgramLogic.Formula.NativeLeaves.above_interp_call`, `Tests.ProgramLogic.Formula.NativeLeaves.above_interp_below`, `Tests.ProgramLogic.Formula.NativeLeaves.above_interp_below_call`


<a id="file-157"></a>

## [Tests/ProgramLogic/Formula/Client.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Client.lean)

**[1–45](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Client.lean#L1-L45)** The signature-polymorphic client still fixes rank zero, HeapLang and empty ambient calls. Document these choices. Generalize the points-to fit and level rank if claiming every level. Unit indexing is useful for reuse with `makeCell`.

> `Tests.ProgramLogic.Formula.Client.pt`, `Tests.ProgramLogic.Formula.Client.unitClaim`, `Tests.ProgramLogic.Formula.Client.taskCell`

**[46–97](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Client.lean#L46-L97)** The proof uses the actual exchange, the induction hypothesis to refill and a licence to execute. Keep separate introduction, ordinary execution and skip initialization. The load rule correctly restores the invariant before running.

> `Tests.ProgramLogic.Formula.Client.exchange_known`, `Tests.ProgramLogic.Formula.Client.exchange_run`, `Tests.ProgramLogic.Formula.Client.skip_known`, `Tests.ProgramLogic.Formula.Client.run_cell`

**[98–135](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Client.lean#L98-L135)** Keep the abstract closed proof and the specialized operational theorem over `HeapBase`. The result promises safety only. Cross-link this theorem from the earlier demo definition.

> `Tests.ProgramLogic.Formula.Client.demo_closed`, `Tests.ProgramLogic.Formula.Client.exchange_safe`


<a id="file-158"></a>

## [Tests/ProgramLogic/Formula/Link.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Link.lean)

**[1–62](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Link.lean#L1-L62)** A third-party connective benefits from the small algebra and evaluation lemma. Giving it the global name `Formula.Code.and` in a public test reserves an obvious library name for test code. Scope the extension by import or use a dedicated namespace.

> `Tests.ProgramLogic.Formula.Link.conjunction`, `Tests.ProgramLogic.Formula.Link.conjunctionAlgebra`, `Tests.ProgramLogic.Formula.Link.Conjunction`, `Formula.Code.and`, `Formula.Code.read_and`

**[63–95](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Link.lean#L63-L95)** `Option` inside Ty tests the additional type constructor channel. Separate its small setup from the hand-built three-slot world. The three cases of nodeParts specify the arities before any interpretation has been supplied.

> `Tests.ProgramLogic.Formula.Link.optionOps`, `Tests.ProgramLogic.Formula.Link.option`, `Tests.ProgramLogic.Formula.Link.El`, `Tests.ProgramLogic.Formula.Link.NodeSlot`, `Tests.ProgramLogic.Formula.Link.NodeSlot.connectives`, `Tests.ProgramLogic.Formula.Link.NodeSlot.handles`, `Tests.ProgramLogic.Formula.Link.NodeSlot.conjunction`, `Tests.ProgramLogic.Formula.Link.nodeParts`

**[96–115](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Link.lean#L96-L115)** Keep the calls-only ask family, heap base and rank-zero raw carrier explicit. They demonstrate that adding a node does not require another claim validity. The aliases reduce a real dependent type burden but belong in this fixture.

> `Tests.ProgramLogic.Formula.Link.nodes`, `Tests.ProgramLogic.Formula.Link.asks`, `Tests.ProgramLogic.Formula.Link.Base`, `Tests.ProgramLogic.Formula.Link.GF`, `Tests.ProgramLogic.Formula.Link.Raw`, `Tests.ProgramLogic.Formula.Link.CallClaim`, `Tests.ProgramLogic.Formula.Link.Know`

**[116–139](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Link.lean#L116-L139)** The membership witnesses choose a slot and the algebra table supplies its operation. The three level instances then certify those selections by computation. Use declared sums for the default user path and keep this explicit installation as the control. The theory still discharges calls against the empty specification.

> `Tests.ProgramLogic.Formula.Link.instFragmentInConnectivesTyOptionOpsElNodes`, `Tests.ProgramLogic.Formula.Link.instFragmentInHandlesNodes`, `Tests.ProgramLogic.Formula.Link.instFragmentInConjunctionNodes`, `Tests.ProgramLogic.Formula.Link.algebras`, `Tests.ProgramLogic.Formula.Link.level`, `Tests.ProgramLogic.Formula.Link.instConnectivesOrdinalBaseGFLevelTyOptionOpsEl`, `Tests.ProgramLogic.Formula.Link.instHandlesOrdinalBaseGFLevel`, `Tests.ProgramLogic.Formula.Link.instConjunctionBaseGFLevel`, `Tests.ProgramLogic.Formula.Link.theory`

**[140–196](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Link.lean#L140-L196)** Both safety instantiations demonstrate parametric reuse. They do not transport a preexisting assertion across worlds. Keep the two nested `Option` orders, quantification over types and mixed handle-and-claim reduction as independent extension checks.

> `Tests.ProgramLogic.Formula.Link.taskCell`, `Tests.ProgramLogic.Formula.Link.exchange_known`, `Tests.ProgramLogic.Formula.Link.exchange_safe`, `Tests.ProgramLogic.Formula.Link.handleAndClaim`, `Tests.ProgramLogic.Formula.Link.read_handleAndClaim`


<a id="file-159"></a>

## [Tests/ProgramLogic/Formula/Positions.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Positions.lean)

**[1–47](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Positions.lean#L1-L47)** The wand code and isolated zero-bound callback prepare three useful views of the same wrapper. The zero bound eliminates invariant ranks while retaining a mask.

> `Tests.ProgramLogic.Formula.Positions.wandCode`, `Tests.ProgramLogic.Formula.Positions.callbackClaim`, `Tests.ProgramLogic.Formula.Positions.indirect`, `Tests.ProgramLogic.Formula.Positions.wrapperClaim`, `Tests.ProgramLogic.Formula.Positions.success`, `Tests.ProgramLogic.Formula.Positions.isolated`

**[48–76](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Positions.lean#L48-L76)** Keep the two direct derivations and two routes to a common conclusion. These display why input is contravariant and the output can be forgotten to plain. The caller spends the points-to, so no stability of future loads is implied.

> `Tests.ProgramLogic.Formula.Positions.wrapper_known`, `Tests.ProgramLogic.Formula.Positions.wrapper_wp`, `Tests.ProgramLogic.Formula.Positions.wrapper_run_plain`, `Tests.ProgramLogic.Formula.Positions.wrapper_run_known`

**[77–105](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Positions.lean#L77-L105)** The isolated import gives a meaningful sufficient bridge. Preserve the mixed elimination, allocation at arbitrary E and additive conjunction. The last result offers a choice of two uses of one cell, with no duplication.

> `Tests.ProgramLogic.Formula.Positions.known_of_isolated`, `Tests.ProgramLogic.Formula.Positions.wrapper_run_isolated`, `Tests.ProgramLogic.Formula.Positions.wandCode_alloc`, `Tests.ProgramLogic.Formula.Positions.wands_of_pt`


<a id="file-160"></a>

## [Tests/ProgramLogic/Formula/Decorator.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Decorator.lean)

**[1–63](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Decorator.lean#L1-L63)** Keep the distinction between the decorator claim and the returned call buried in its post. The polarity proof traverses the wand, quantifier and box and stops at the ask. Syntactic disjointness later permits selective replacement.

> `Tests.ProgramLogic.Formula.Decorator.input`, `Tests.ProgramLogic.Formula.Decorator.returned`, `Tests.ProgramLogic.Formula.Decorator.decorated`, `Tests.ProgramLogic.Formula.Decorator.contract`, `Tests.ProgramLogic.Formula.Decorator.contractCode`, `Tests.ProgramLogic.Formula.Decorator.polarity`, `Tests.ProgramLogic.Formula.Decorator.moves_contract`, `Tests.ProgramLogic.Formula.Decorator.input_ne_decorated`

**[64–107](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Decorator.lean#L64-L107)** The three WP aliases make the computation checkable. The post of `decoratedWp` still carries a known claim. Keep both transfer directions with the bridge on opposite sides and point to `PlainNotKnownTask` for why that premise is expensive.

> `Tests.ProgramLogic.Formula.Decorator.inputWp`, `Tests.ProgramLogic.Formula.Decorator.decoratedWp`, `Tests.ProgramLogic.Formula.Decorator.returnedWp`, `Tests.ProgramLogic.Formula.Decorator.contractWp`, `Tests.ProgramLogic.Formula.Decorator.plain_input`, `Tests.ProgramLogic.Formula.Decorator.plain_decorated`, `Tests.ProgramLogic.Formula.Decorator.contract_plain`, `Tests.ProgramLogic.Formula.Decorator.withdraw_wp`, `Tests.ProgramLogic.Formula.Decorator.deposit_wp`

**[108–141](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Decorator.lean#L108-L141)** Selective replacement is a strong example. The proof spends substantial effort selecting outputs by predicate. Offer a derived rule for disjoint positive and negative support. The subsequent step obtaining a WP for the returned function uses ordinary postcondition monotonicity.

> `Tests.ProgramLogic.Formula.Decorator.outputsWp`, `Tests.ProgramLogic.Formula.Decorator.contractKnownInput`, `Tests.ProgramLogic.Formula.Decorator.withdraw_known_input`, `Tests.ProgramLogic.Formula.Decorator.contractRun`, `Tests.ProgramLogic.Formula.Decorator.withdraw_run`

**[142–189](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Decorator.lean#L142-L189)** The closure calls its input once per invocation. “One-use” describes the linear specification of the returned call. It does not describe a runtime restriction. The provider theorem returns a WP for a future call. Add a concrete application returning 42.

> `Tests.ProgramLogic.Formula.Decorator.decorate`, `Tests.ProgramLogic.Formula.Decorator.wrapped`, `Tests.ProgramLogic.Formula.Decorator.returned_known`, `Tests.ProgramLogic.Formula.Decorator.decorated_known`, `Tests.ProgramLogic.Formula.Decorator.contract_decorate`, `Tests.ProgramLogic.Formula.Decorator.decorate_client`


<a id="file-161"></a>

## [Tests/ProgramLogic/Formula/CellList.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/CellList.lean)

**[1–59](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/CellList.lean#L1-L59)** Keep the definitional empty and cons checks and one read equation. The positive movement derivation handles arbitrary lists, including unsatisfiable duplicates. Positivity gives both withdrawal and passage to generated knowledge. No distinctness hypothesis is needed for either implication.

> `Tests.ProgramLogic.Formula.CellList.cells`, `Tests.ProgramLogic.Formula.CellList.cells_nil`, `Tests.ProgramLogic.Formula.CellList.cells_cons`, `Tests.ProgramLogic.Formula.CellList.cells_read`, `Tests.ProgramLogic.Formula.CellList.allPositive`, `Tests.ProgramLogic.Formula.CellList.moves_cells`, `Tests.ProgramLogic.Formula.CellList.withdraw_cells`, `Tests.ProgramLogic.Formula.CellList.cells_generated`


<a id="file-162"></a>

## [Tests/ProgramLogic/Formula/PrivateReader.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/PrivateReader.lean)

**[1–78](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/PrivateReader.lean#L1-L78)** This is a good formula-independent client even though its folder says Formula. Keep arbitrary native readers and masks on allocation. The location, full namespace, fixed answer and heap-only base are fixture choices. Move to shared test support or generalize to arbitrary value and namespace for reuse.

> `Tests.ProgramLogic.Formula.PrivateReader.WProp`, `Tests.ProgramLogic.Formula.PrivateReader.Interp`, `Tests.ProgramLogic.Formula.PrivateReader.reader`, `Tests.ProgramLogic.Formula.PrivateReader.readCall`, `Tests.ProgramLogic.Formula.PrivateReader.Answer`, `Tests.ProgramLogic.Formula.PrivateReader.body`, `Tests.ProgramLogic.Formula.PrivateReader.cellInv`, `Tests.ProgramLogic.Formula.PrivateReader.cellInv_alloc`, `Tests.ProgramLogic.Formula.PrivateReader.read`


<a id="file-163"></a>

## [Tests/ProgramLogic/Formula/ImportReader.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/ImportReader.lean)

**[1–64](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/ImportReader.lean#L1-L64)** The same-rank route is sound because the reader is uniform over native decoders. Preserve it beside the above-level construction, which fixes the lower knowledge once. Factor the J-indexed levels into a common fixture with Ambient.

> `Tests.ProgramLogic.Formula.ImportReader.ok`, `Tests.ProgramLogic.Formula.ImportReader.readClaim`, `Tests.ProgramLogic.Formula.ImportReader.known_of_cellInv`, `Tests.ProgramLogic.Formula.ImportReader.theoryAt`, `Tests.ProgramLogic.Formula.ImportReader.level1`, `Tests.ProgramLogic.Formula.ImportReader.instConnectivesOrdinalBaseGFLevel1TyNoneEl`, `Tests.ProgramLogic.Formula.ImportReader.above`, `Tests.ProgramLogic.Formula.ImportReader.theory1`, `Tests.ProgramLogic.Formula.ImportReader.wp1`

**[65–109](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/ImportReader.lean#L65-L109)** Here the cell stores a promoted call. Preserve the boxed lower WP required by allocation, the upper load, closing before invocation and separate lower native invariant. Explain the difference between interpreting a native label above and importing an arbitrary plain call.

> `Tests.ProgramLogic.Formula.ImportReader.readerCellCode`, `Tests.ProgramLogic.Formula.ImportReader.readerCellInv`, `Tests.ProgramLogic.Formula.ImportReader.readerCellInv_alloc`, `Tests.ProgramLogic.Formula.ImportReader.readerCellInv_wp`, `Tests.ProgramLogic.Formula.ImportReader.cellInv_alloc_above`

**[110–140](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/ImportReader.lean#L110-L140)** Strong end-to-end test with two actual cells. The local provider fixes the lower decoder. The final theorem gives an exact answer whenever the program returns.

> `Tests.ProgramLogic.Formula.ImportReader.main`, `Tests.ProgramLogic.Formula.ImportReader.main_wp`, `Tests.ProgramLogic.Formula.ImportReader.main_safe`


<a id="file-164"></a>

## [Tests/ProgramLogic/Formula/Ambient.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Ambient.lean)

**[1–67](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Ambient.lean#L1-L67)** The elementary fit proof for triples could be a derived rule. Keep the parameter f and arbitrary input family to demonstrate storage of a program with dependencies. Generalize the common load-and-reclose lemma used here and in `ImportReader`.

> `Tests.ProgramLogic.Formula.Ambient.ambient`, `Tests.ProgramLogic.Formula.Ambient.ambient_preservesFits`, `Tests.ProgramLogic.Formula.Ambient.plusTwo`, `Tests.ProgramLogic.Formula.Ambient.addTwo`, `Tests.ProgramLogic.Formula.Ambient.twice_known`, `Tests.ProgramLogic.Formula.Ambient.cell`, `Tests.ProgramLogic.Formula.Ambient.read_wp`

**[68–88](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Ambient.lean#L68-L88)** Important variation. The handle remains lower and the operation using it is imported. The allocation update is transported by `FUpdLe`. Document this next to the promoted-content alternative.

> `Tests.ProgramLogic.Formula.Ambient.call_above`, `Tests.ProgramLogic.Formula.Ambient.cell_alloc_above`

**[89–118](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Ambient.lean#L89-L118)** Keep the sequence of open program, closure by the actual operation and adequacy at two. Distinguish discharging calls from rebuilding the decoder with a different ambient specification.

> `Tests.ProgramLogic.Formula.Ambient.main`, `Tests.ProgramLogic.Formula.Ambient.main_wp`, `Tests.ProgramLogic.Formula.Ambient.main_closed`, `Tests.ProgramLogic.Formula.Ambient.main_safe`

**[119–168](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Ambient.lean#L119-L168)** The second route does rebuild the upper theory with an empty ambient interface at the same upper level. The provider at empty mask gives the inclusion for all G. Retain the exact arbitrary-n theorem.

> `Tests.ProgramLogic.Formula.Ambient.closedTheory`, `Tests.ProgramLogic.Formula.Ambient.incrClaim`, `Tests.ProgramLogic.Formula.Ambient.incr_known`, `Tests.ProgramLogic.Formula.Ambient.ambient_le`, `Tests.ProgramLogic.Formula.Ambient.twice_known_above`, `Tests.ProgramLogic.Formula.Ambient.twice_above`, `Tests.ProgramLogic.Formula.Ambient.twice_safe`


<a id="file-165"></a>

## [Tests/ProgramLogic/Formula/MixedWorld.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/MixedWorld.lean)

**[1–63](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/MixedWorld.lean#L1-L63)** The mixed world tests independent ask definitions over shared nodes. Extract common world aliases and node dispatch from World as functions of the ask signature. Keep explicit slot witnesses where definitional reduction matters.

> `Tests.ProgramLogic.Formula.MixedWorld.AskSlot`, `Tests.ProgramLogic.Formula.MixedWorld.AskSlot.calls`, `Tests.ProgramLogic.Formula.MixedWorld.AskSlot.updates`, `Tests.ProgramLogic.Formula.MixedWorld.askParts`, `Tests.ProgramLogic.Formula.MixedWorld.asks`, `Tests.ProgramLogic.Formula.MixedWorld.instFragmentInCallsExpValAsks`, `Tests.ProgramLogic.Formula.MixedWorld.instFragmentInUpdatesAsks`, `Tests.ProgramLogic.Formula.MixedWorld.U`, `Tests.ProgramLogic.Formula.MixedWorld.GF`, `Tests.ProgramLogic.Formula.MixedWorld.WProp`, `Tests.ProgramLogic.Formula.MixedWorld.Raw`, `Tests.ProgramLogic.Formula.MixedWorld.Claim`, `Tests.ProgramLogic.Formula.MixedWorld.CallClaim`, `Tests.ProgramLogic.Formula.MixedWorld.Know`

**[64–124](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/MixedWorld.lean#L64-L124)** Keep validity by cases and fit per slot. The two dispatch equations are especially useful because the call restriction still sees global knowledge via the decoder. The two rank tests guard integration with inference.

> `Tests.ProgramLogic.Formula.MixedWorld.algebras`, `Tests.ProgramLogic.Formula.MixedWorld.level`, `Tests.ProgramLogic.Formula.MixedWorld.instHandlesOrdinalBaseGFLevel`, `Tests.ProgramLogic.Formula.MixedWorld.instConnectivesOrdinalBaseGFLevelTyNoneEl`, `Tests.ProgramLogic.Formula.MixedWorld.validity`, `Tests.ProgramLogic.Formula.MixedWorld.theory`, `Tests.ProgramLogic.Formula.MixedWorld.instCallsBaseGFTheoryExpValStateObservationEmptyCollectionCallSpec`, `Tests.ProgramLogic.Formula.MixedWorld.instUpdatesOrdinalBaseGFTheory`, `Tests.ProgramLogic.Formula.MixedWorld.instPreservesFitsOrdinalBaseGFTheory`, `Tests.ProgramLogic.Formula.MixedWorld.known`, `Tests.ProgramLogic.Formula.MixedWorld.wp`


<a id="file-166"></a>

## [Tests/ProgramLogic/Formula/Integration.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Integration.lean)

**[1–59](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Integration.lean#L1-L59)** Document the dependency chain from allocator through update and wrapper to load. The claims cross library boundaries in both directions, but form an acyclic proof here. Reuse the fixed-value reader syntax.

> `Tests.ProgramLogic.Formula.Integration.reader`, `Tests.ProgramLogic.Formula.Integration.client`, `Tests.ProgramLogic.Formula.Integration.cellCode`, `Tests.ProgramLogic.Formula.Integration.isZero`, `Tests.ProgramLogic.Formula.Integration.loadClaim`, `Tests.ProgramLogic.Formula.Integration.wrapperClaim`, `Tests.ProgramLogic.Formula.Integration.wrapperUpdate`, `Tests.ProgramLogic.Formula.Integration.allocator`

**[60–97](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Integration.lean#L60-L97)** Initial load proof is uniform. The wrapper takes a beta step before the licence, the update allocates the invariant and the allocator exports the update. Preserve all four lemmas to show exactly when the known assertion is weakened to G.

> `Tests.ProgramLogic.Formula.Integration.load_known`, `Tests.ProgramLogic.Formula.Integration.wrapper_known`, `Tests.ProgramLogic.Formula.Integration.wrapperUpdate_known`, `Tests.ProgramLogic.Formula.Integration.allocator_known`

**[98–137](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/Integration.lean#L98-L137)** The operational theorem assures safety and a conditional zero result. Add totality for an unconditional return claim. The final counterexamples use the other slot at generated top. Move them to Limits to avoid a positive integration test importing negative examples.

> `Tests.ProgramLogic.Formula.Integration.client_wp`, `Tests.ProgramLogic.Formula.Integration.client_safe`


<a id="file-167"></a>

## [Tests/ProgramLogic/Formula/MixedLink.lean](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/MixedLink.lean)

**[1–35](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Formula/MixedLink.lean#L1-L35)** Keep as a cheap regression on both the symbolic claim and actual safety in a larger signature. The earlier client has fixed rank and empty ambient assumptions. No cross-world implication is used.


<a id="file-168"></a>

## [Limits/ProgramLogic/UnguardedImport.lean](../../no-step-index/NoStepIndex/Limits/ProgramLogic/UnguardedImport.lean)

**[1–56](../../no-step-index/NoStepIndex/Limits/ProgramLogic/UnguardedImport.lean#L1-L56)** Excellent guard regression. The hypothetical rule allows a first step to spend the very licence being justified. Define it adjacent to a link to the exact legitimate rule and identify the changed call argument.

> `Limits.ProgramLogic.UnguardedImport.callbackSpec`, `Limits.ProgramLogic.UnguardedImport.calls`, `Limits.ProgramLogic.UnguardedImport.Unguarded`

**[57–76](../../no-step-index/NoStepIndex/Limits/ProgramLogic/UnguardedImport.lean#L57-L76)** The circular proof feeds the present G token to the callback and obtains membership by coinduction. It proves every indexed claim in this particular family. Keep the explicit inclusion calculation.

> `Limits.ProgramLogic.UnguardedImport.known_of_unguarded`

**[77–102](../../no-step-index/NoStepIndex/Limits/ProgramLogic/UnguardedImport.lean#L77-L102)** The stuck zero application and adequacy complete the refutation at arbitrary bound and decoder over a heap base. Keep this operational witness close to the public import rules.

> `Limits.ProgramLogic.UnguardedImport.call_stuck`, `Limits.ProgramLogic.UnguardedImport.not_unguarded`


<a id="file-169"></a>

## [Limits/ProgramLogic/LinkingLimit.lean](../../no-step-index/NoStepIndex/Limits/ProgramLogic/LinkingLimit.lean)

**[1–64](../../no-step-index/NoStepIndex/Limits/ProgramLogic/LinkingLimit.lean#L1-L64)** Good minimal distinction between closing a licence and including it in upper runs. The dummy false value claim modifies the call's post at an impossible result. Preserve the positive and negative witnesses and the general closure lemma.

> `Limits.ProgramLogic.LinkingLimit.WProp`, `Limits.ProgramLogic.LinkingLimit.call`, `Limits.ProgramLogic.LinkingLimit.family`, `Limits.ProgramLogic.LinkingLimit.known`, `Limits.ProgramLogic.LinkingLimit.known_call`, `Limits.ProgramLogic.LinkingLimit.not_known_unit`, `Limits.ProgramLogic.LinkingLimit.licence_closed`

**[65–110](../../no-step-index/NoStepIndex/Limits/ProgramLogic/LinkingLimit.lean#L65-L110)** The continuation is tested even at integer zero, impossible for this unit-returning program. This shows a sufficient comparison hypothesis can exclude valid clients. Factor the impossible-result step as a short named lemma and consider a simulation relation restricted to reachable outcomes if needed.

> `Limits.ProgramLogic.LinkingLimit.not_licence_le`


<a id="file-170"></a>

## [Limits/ProgramLogic/PlainNotKnown.lean](../../no-step-index/NoStepIndex/Limits/ProgramLogic/PlainNotKnown.lean)

**[1–47](../../no-step-index/NoStepIndex/Limits/ProgramLogic/PlainNotKnown.lean#L1-L47)** Keep the empty mask after opening, value claim with native resource post and distinct load claim. They isolate exactly what the two interpretations disagree about.

> `Limits.ProgramLogic.PlainNotKnown.generated_top`, `Limits.ProgramLogic.PlainNotKnown.hole`, `Limits.ProgramLogic.PlainNotKnown.cellClaim`, `Limits.ProgramLogic.PlainNotKnown.cellInv`, `Limits.ProgramLogic.PlainNotKnown.loadClaim`

**[48–78](../../no-step-index/NoStepIndex/Limits/ProgramLogic/PlainNotKnown.lean#L48-L78)** The value claim recovers a points-to only under an update. The mask matches the open invariant. The load then restores the same claim. State that qualification when describing what the cell claim “reads as.”

> `Limits.ProgramLogic.PlainNotKnown.cellClaim_post`, `Limits.ProgramLogic.PlainNotKnown.cellClaim_known`, `Limits.ProgramLogic.PlainNotKnown.cellClaim_run`, `Limits.ProgramLogic.PlainNotKnown.cellInv_alloc`, `Limits.ProgramLogic.PlainNotKnown.plain_of_cellInv`

**[79–117](../../no-step-index/NoStepIndex/Limits/ProgramLogic/PlainNotKnown.lean#L79-L117)** At generated top the handle can be allocated without the heap cell. Validity would require actual initial reducibility with empty ambient calls. Keep this direct first-step contradiction. Share the valid empty heap setup with other stuck examples.

> `Limits.ProgramLogic.PlainNotKnown.cellInv_alloc_top`, `Limits.ProgramLogic.PlainNotKnown.load_stuck`, `Limits.ProgramLogic.PlainNotKnown.not_known_of_cellInv`

**[118–143](../../no-step-index/NoStepIndex/Limits/ProgramLogic/PlainNotKnown.lean#L118-L143)** Include the one-cell positive witness so readers see the known claim is inhabited. The same program has a known proof from ownership and only a plain proof from the displayed handle.

> `Limits.ProgramLogic.PlainNotKnown.not_known_of_plain`, `Limits.ProgramLogic.PlainNotKnown.known_of_cell`, `Limits.ProgramLogic.PlainNotKnown.cellState`, `Limits.ProgramLogic.PlainNotKnown.get?_cellState`, `Limits.ProgramLogic.PlainNotKnown.known_inhabited`

**[144–172](../../no-step-index/NoStepIndex/Limits/ProgramLogic/PlainNotKnown.lean#L144-L172)** Both negative-position reductions are useful. One picks the identity target, the other uses a separately known skip. State the quantifiers in the overview to avoid suggesting all wand conversions fail.

> `Limits.ProgramLogic.PlainNotKnown.not_negative_elim_plain`, `Limits.ProgramLogic.PlainNotKnown.skipClaim`, `Limits.ProgramLogic.PlainNotKnown.skip_known`, `Limits.ProgramLogic.PlainNotKnown.not_known_wand_of_plain_wand`


<a id="file-171"></a>

## [Limits/ProgramLogic/PlainNotKnownTask.lean](../../no-step-index/NoStepIndex/Limits/ProgramLogic/PlainNotKnownTask.lean)

**[1–68](../../no-step-index/NoStepIndex/Limits/ProgramLogic/PlainNotKnownTask.lean#L1-L68)** **Promote the criterion.** For a full mask, a formula reading as boxed G a, and a run rule, the reverse entailment is equivalent to an `emp` proof. Persistent extraction and self-allocation explain necessity. The header should name the representability premise. Generalize to a mask containing an infinite namespace.

> `Limits.ProgramLogic.PlainNotKnownTask.plain_of_inv`, `Limits.ProgramLogic.PlainNotKnownTask.free_of_inv`, `Limits.ProgramLogic.PlainNotKnownTask.plain_entails_iff`

**[69–97](../../no-step-index/NoStepIndex/Limits/ProgramLogic/PlainNotKnownTask.lean#L69-L97)** Task specialization discharges representability by syntax. Preserve the `fupd` result as the exact freely available observation. The later refutation would fail if one silently erased this update.

> `Limits.ProgramLogic.PlainNotKnownTask.boxCode`, `Limits.ProgramLogic.PlainNotKnownTask.boxInv`, `Limits.ProgramLogic.PlainNotKnownTask.task_entails_iff`, `Limits.ProgramLogic.PlainNotKnownTask.known_of_boxInv_fupd`

**[98–147](../../no-step-index/NoStepIndex/Limits/ProgramLogic/PlainNotKnownTask.lean#L98-L147)** The reader always takes one step. Adequacy refutes a free plain proof only after the load becomes stuck. This separates the issue from a first-step guard failure. Factor the repeated negative-wand consequence from `PlainNotKnown`.

> `Limits.ProgramLogic.PlainNotKnownTask.reader`, `Limits.ProgramLogic.PlainNotKnownTask.readTask`, `Limits.ProgramLogic.PlainNotKnownTask.readCall`, `Limits.ProgramLogic.PlainNotKnownTask.readCall_pure_step`, `Limits.ProgramLogic.PlainNotKnownTask.not_plain_of_emp`, `Limits.ProgramLogic.PlainNotKnownTask.not_plain_entails`, `Limits.ProgramLogic.PlainNotKnownTask.plain_of_boxInv`, `Limits.ProgramLogic.PlainNotKnownTask.not_known_of_boxInv`, `Limits.ProgramLogic.PlainNotKnownTask.not_known_of_plain`, `Limits.ProgramLogic.PlainNotKnownTask.not_negative_elim_plain`

**[148–181](../../no-step-index/NoStepIndex/Limits/ProgramLogic/PlainNotKnownTask.lean#L148-L181)** The concrete cell invariant supports the reader uniformly. A valid one-cell initial state can allocate the boxed handle by update. This is an important nonvacuity test. Keep the update in the statement.

> `Limits.ProgramLogic.PlainNotKnownTask.cellCode`, `Limits.ProgramLogic.PlainNotKnownTask.readTask_known`, `Limits.ProgramLogic.PlainNotKnownTask.boxInv_alloc`, `Limits.ProgramLogic.PlainNotKnownTask.boxInv_inhabited`

**[182–202](../../no-step-index/NoStepIndex/Limits/ProgramLogic/PlainNotKnownTask.lean#L182-L202)** The two global disequalities are major theory results for this specific calls-only formula world. A fixed point of validity would be consistent and hence runnable, while an ordinary WP at it would be valid. This contradicts the reader criterion. Highlight the actual program counterexample alongside `TwoClaims`.

> `Limits.ProgramLogic.PlainNotKnownTask.ne_plain`, `Limits.ProgramLogic.PlainNotKnownTask.ne_valid`


<a id="file-172"></a>

## [Limits/ProgramLogic/NoSameRankImport.lean](../../no-step-index/NoStepIndex/Limits/ProgramLogic/NoSameRankImport.lean)

**[1–54](../../no-step-index/NoStepIndex/Limits/ProgramLogic/NoSameRankImport.lean#L1-L54)** The value with `False` post suffices to refute decoder agreement when the bound sees zero. The proof uses the unboxed ask here and uses the box for the subsequent update argument. Reflect this distinction in the header.

> `Limits.ProgramLogic.NoSameRankImport.falseClaim`, `Limits.ProgramLogic.NoSameRankImport.boxCode`, `Limits.ProgramLogic.NoSameRankImport.not_pwp_false`, `Limits.ProgramLogic.NoSameRankImport.dec_boxCode`, `Limits.ProgramLogic.NoSameRankImport.not_decAgree_top`

**[55–83](../../no-step-index/NoStepIndex/Limits/ProgramLogic/NoSameRankImport.lean#L55-L83)** The stronger failure of `FUpdLe` needs a separate proof because agreement is only sufficient. Allocation at top, access with the canonical reading, reclosure and transport of WP yield the contradiction. Narrow the title to failure of unrestricted same-rank transport. Uniform providers and isolated calls already show successful special cases.

> `Limits.ProgramLogic.NoSameRankImport.not_fupdLe_top`

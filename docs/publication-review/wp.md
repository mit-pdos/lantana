# Weakest preconditions and adequacy

[Review](README.md) · [Index](index.md) · Names below are grouped by source location.

The most important choices are the outer step, the call specification and the two coinduction hypotheses. A rule that manipulates a mask or continuation must specify which of those parameters it preserves. Read the step and both fixed point definitions first, then return to the up-to rules in Core. The final two adequacy proofs should be presented as complementary results, since accessibility alone allows stuck configurations.

<a id="file-32"></a>

## [ProgramLogic/WeakestPre/Core.lean](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Core.lean)

**[1–96](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Core.lean#L1-L96)** `ProgramG` picks one state interpretation and fork post per instance. Observations are quantified and then forgotten, so this is safety of uninstrumented runs. Conf indexes the family by mask, expression and post. Keep both computation equations, monotonicity and absorption as the common interface.

> `ProgramG`, `ProgramG.mk`, `ProgramG.stateInterp`, `ProgramG.forkPost`, `Conf`, `wpPre`, `wpPre_of_toVal_some`, `wpPre_of_toVal_none`, `wpPre_monotone`, `fupd_wpPre`

**[97–162](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Core.lean#L97-L162)** Separate context composition from the bind simulation. The latter usefully abstracts update transport and threads a frame only through the main continuation. Its fork premise and the two monotonicity corollaries quantify over every post, though only `forkPost` is used. Weaken them and keep a wrapper for pointwise family inclusion.

> `context_id`, `context_comp`, `wpPre_bind`, `wpPre_mono_fupdLe_post`, `wpPre_mono_fupdLe`

**[163–211](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Core.lean#L163-L211)** Inhabited supplies one state to rule out a value. A Nonempty wrapper or explicit nonvalue lemma suffices. The elimination is a state-threaded partial converse. The one-step extraction belongs near pure execution.

> `wpPre_lift_pure_det_step`, `wpPre_pure_step`, `wpPre_pure_step_elim`, `PureExec.one_step`

**[212–287](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Core.lean#L212-L287)** Good shared treatment of fixed points. Weak atomicity suffices because a nonvalue irreducible successor contradicts reducibility obtained from its WP and state. Step inversion uses only the unfolding direction, so expose that weaker hypothesis.

> `wpPre_fp_of_toVal_some`, `wpPre_fp_of_toVal_none`, `wpPre_fp_value`, `wpPre_fp_fupd`, `wpPre_fp_atomic`, `wpPre_fp_step_inv`

**[288–343](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Core.lean#L288-L343)** Retain the distinction between pre-fixed folding and inversion. Atomic lifting here proves a value for every reduct and does not need a separate atomicity premise. Zero pure steps are sound because these rules do not activate the guard.

> `wpPre_fold_some`, `wpPre_fold_none`, `wpPre_fold_lift_atomic_step`, `wpPre_fold_pure_step`, `wpPre_fold_pure_steps`


<a id="file-33"></a>

## [ProgramLogic/WeakestPre/CallSpec.lean](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/CallSpec.lean)

**[1–101](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/CallSpec.lean#L1-L101)** The four fields serve distinct purposes. Callback monotonicity transports recursive uses, the wand transports the continuation with resources, nonvalues rule out spurious returns, and mask growth supports weakening. Keep the empty and union implementations. Add extensionality and a standard partial order instance for generic order reasoning.

> `CallSpec`, `CallSpec.mk`, `CallSpec.spec`, `CallSpec.mono`, `CallSpec.wand`, `CallSpec.not_value`, `CallSpec.mask_mono`, `CallSpec.instEmptyCollection`, `CallSpec.instUnion`, `CallSpec.empty_spec`, `CallSpec.union_spec`, `CallSpec.instLE`, `CallSpec.le_refl`, `CallSpec.le_trans`, `CallSpec.empty_le`, `CallSpec.le_union_left`, `CallSpec.le_union_right`, `CallSpec.union_le`

**[102–175](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/CallSpec.lean#L102-L175)** Triple specifications are a good first constructor. Explain that a value index gives an unusable branch. Separate specification from the contextual closure, which handles callbacks and returned values differently in its monotonicity proof. Keep union elimination and empty and value contradictions.

> `CallSpec.mono_post`, `CallSpec.triples`, `CallSpec.call`, `CallSpec.call_eq`, `CallSpec.call_monotone`, `CallSpec.call_le`, `CallSpec.call_empty`, `CallSpec.call_union`

**[176–241](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/CallSpec.lean#L176-L241)** Composition of contexts plus mask inclusion justifies framed bind. Global W inclusion here really matters because user callbacks can mention any configuration. The token-indexed family is an excellent interface to licences. Add joint monotonicity in tokens and per-index specifications.

> `CallSpec.call_intro`, `CallSpec.call_not_value`, `CallSpec.call_bind`, `CallSpec.family`, `CallSpec.family_mono`


<a id="file-34"></a>

## [ProgramLogic/WeakestPre/Step.lean](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Step.lean)

**[1–108](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Step.lean#L1-L108)** Keep the outer same-mask update around the choice. Physical reduction and abstract calls are two routes and a call requires later justification at closing. Equality and elimination serve rewriting and proof mode separately. Bind and weakening share the continuation transport and cover the return case differently.

> `wpStep`, `wpStep_eq`, `wpStep_elim`, `wpStep_monotone`, `wpPre_wpStep`, `call_wpStep`, `wpStep_empty`, `wpStep_mono_callSpec`, `wpStep_bind`, `wpStep_weaken`

**[109–151](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Step.lean#L109-L151)** Keep joint simulation including post movement. **Fix the weakening comment at 133–138.** The post update is at the smaller E′. One can derive a larger-mask version by first enlarging the WP mask. Keep closure independent of the call specification.

> `wpStep_mono_fupdLe_post`, `bindClo`, `weakenClo`, `fupdClo`, `wpClo`

**[152–249](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Step.lean#L152-L249)** Keep per-summand reduction, monotonicity, introductions and injections together as internal support. Update transport changes two summands. The three pointwise generalized-coinduction lemmas save cumbersome lattice coercions.

> `bindClo_eq`, `weakenClo_eq`, `fupdClo_eq`, `wpClo_eq`, `bindClo_monotone`, `weakenClo_monotone`, `fupdClo_monotone`, `wpClo_monotone`, `bindClo_intro`, `weakenClo_intro`, `bindClo_wpClo`, `weakenClo_wpClo`, `fupdClo_wpClo`, `wpClo_mono_fupdLe`, `le_gupaco_apply`, `wpStep_le_gupaco_apply`, `wpClo_gupaco_apply`

**[250–325](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Step.lean#L250-L325)** Keep compatibility proofs split by summand. Update contracts by transitivity. Bind at a value takes the continuation step, since a call cannot be a value. At a nonvalue the delayed bind is absorbed up to closure. Weakening carries its wand. This is the central justification for the combined closure.

> `fupdClo_wpStep`, `bindClo_wpStep`, `weakenClo_wpStep`, `wpClo_wcompatible`


<a id="file-35"></a>

## [ProgramLogic/WeakestPre/TotalWeakestPre.lean](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/TotalWeakestPre.lean)

**[1–74](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/TotalWeakestPre.lean#L1-L74)** Keep total correctness a least fixed point without an ambient specification here. The family wrapper pays for itself in induction. Strong induction keeps the original fork obligation alongside the predicate. The value, update and atomic laws appropriately reuse the common fixed-point rules. Qualify the header's greatest fixed point claim with empty hypotheses.

> `twp`, `twpConf`, `twp_unfold`, `twp_ind`, `twp_ind_strong`, `twp_of_toVal_some`, `twp_value_fupd`, `twp_value`, `fupd_twp`, `twp_atomic`

**[75–105](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/TotalWeakestPre.lean#L75-L105)** Retain priority for unchanged-mask elimination and require atomicity on changes. The repeated modal plumbing across WP forms could share internal helpers parameterized by the two update laws.

> `elimModal_fupd_twp`, `elimModal_bupd_twp`, `elimModal_fupd_twp_atomic`, `addModal_fupd_twp`

**[106–187](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/TotalWeakestPre.lean#L106-L187)** The quantified induction predicates explain why masks and posts can change under bind. Keep target-mask strong consequence and derive the ordinary rules. Expose the intermediate bind-with-wand rule for parity with `gwp`. Post-update absorption then yields the same-mask accessor case.

> `twp_strong_mono`, `twp_mono`, `twp_wand`, `twp_bind`, `twp_fupd`

**[188–222](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/TotalWeakestPre.lean#L188-L222)** Priority preserves non-atomic use at equal masks. The final total-to-partial theorem is stronger than the usual closed specialization because every `gwp` is pre-fixed. Consider placing the conversion alone in a bridge module, allowing the total core to avoid importing the entire partial development.

> `elimAcc_twp_atomic`, `elimAcc_twp_nonatomic`, `twp_gwp`


<a id="file-36"></a>

## [ProgramLogic/WeakestPre/WeakestPre.lean](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/WeakestPre.lean)

**[1–84](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/WeakestPre.lean#L1-L84)** Keep the immediate and guarded parameters visible at this level, with a small table of allowed inversions. The `False` abbreviation helps proof mode. Two meanings of the bottom glyph compete under open scopes. Prefer explicit `noHyp` in mixed order proofs.

> `noHyp`, `noHyp_eq_bot`, `«term⊥»`, `gwp`, `pwp`, `gwpConf`, `pwpConf`

**[85–174](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/WeakestPre.lean#L85-L174)** Distinguish advancing to (g,g) from folding at unchanged parameters. Preserve the two introduction routes and one-way value rules. Closure gives update, weakening and contextual bind without consuming a step. Keep wand, mask and pointwise corollaries for tactics.

> `gwp_base`, `gwp_step`, `wpPre_gwp`, `call_gwp`, `wpStep_gwp_fold`, `wpPre_gwp_fold`, `gwp_value_fupd`, `gwp_value`, `fupd_gwp`, `gwp_weaken`, `gwp_bind_wand`, `gwp_bind`, `gwp_mono`, `gwp_mask_mono`, `gwp_fupd`, `gwp_wand`

**[175–227](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/WeakestPre.lean#L175-L227)** Same-mask instances are valid even for open hypotheses. Hypothesis and specification monotonicity have independent axes. Keep cofix, the mapped rule and the explicit union variant. Explain the mapped one first for mutually recursive programs.

> `elimModal_fupd_gwp`, `elimModal_bupd_gwp`, `addModal_fupd_gwp`, `gwp_hyp_mono`, `gwp_mono_callSpec`, `gwp_of_empty`, `gwp_cofix`, `gwp_cofix_map`, `gwp_acc`

**[228–297](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/WeakestPre.lean#L228-L297)** Positive length matters here. Preserve the n+1 premise and the self-loop example, which establishes no termination. Reuse `wpPre_pure_step` in the single-step wrapper. Clarify that the short `pwp` consequence rules also go from empty to arbitrary guarded hypotheses.

> `gwp_lift_pure_det_step`, `gwp_pure_step`, `gwp_pure_steps`, `gwp_of_pure_step_self`, `gwp_of_pwp`, `gwp_of_pwp_bot`, `pwp_pcoind`, `pwp_mono`, `pwp_wand`

**[298–353](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/WeakestPre.lean#L298-L353)** Keep the distinction between greatest fixed point at both empty hypotheses and inversion at just the empty immediate one. Guarded bind needs a nonvalue and empty immediate hypothesis. Its proof repeats `wpStep_bind`, which can be applied after unfolding with the continuation as frame.

> `pwp_bot_eq_gpaco`, `pwp_eq_gfp`, `pwp_unfold`, `pwp_value_inv`, `gwp_bind_guarded`

**[354–404](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/WeakestPre.lean#L354-L404)** The physical fixed point requires the empty specification too. Preserve the closed inner goal on mask-changing atomic use. An arbitrary hypothesis at the inner mask need not be transportable back. Keep higher priority for the unchanged-mask accessor and test the hypotheses actually retained.

> `pwp_empty_fp`, `gwp_atomic`, `elimModal_fupd_gwp_atomic`, `elimAcc_gwp_atomic`, `elimAcc_gwp_nonatomic`


<a id="file-37"></a>

## [ProofMode/Cofix.lean](../../no-step-index/NoStepIndex/ProofMode/Cofix.lean)

**[1–53](../../no-step-index/NoStepIndex/ProofMode/Cofix.lean#L1-L53)** Keep the two equivalences as the tactic contract. The first recovers the current goal from its telescope. The second works at arbitrary hypotheses so the tactic can rebuild the same proof after coinduction. State which parameters can be recovered from the final WP.

> `IntoCofix`, `IntoCofix.mk`, `IntoCofix.into_cofix_self`, `IntoCofix.into_cofix`

**[54–107](../../no-step-index/NoStepIndex/ProofMode/Cofix.lean#L54-L107)** Configuration equality is the base, wand accumulates spatial obligations, and universal binders become existential witnesses. The latter choice lets the hypothesis be instantiated at new indices. Keep the `Sort` generality, including proofs, and document the premise order when several wands are nested.

> `intoCofix_gwp`, `intoCofix_wand`, `intoCofix_forall`

**[108–138](../../no-step-index/NoStepIndex/ProofMode/Cofix.lean#L108-L138)** The reusable context and the coinduction hypothesis are boxed. The spatial premises must be supplied again for recursive use. Keep this theorem as the trusted logical core of the tactic and expose the generalized hypothesis in one doc example. No general Löb rule is needed.

> `tac_gwp_cofix`

**[139–204](../../no-step-index/NoStepIndex/ProofMode/Cofix.lean#L139-L204)** Binder-name restoration is useful but tied to raw arities and head reduction. Isolate that dependency and test binder names through abbreviations. The many metavariables serve a single synthesis problem. Include the failed goal and expected invariant parameters in errors.

> `renameBinders`, `wpCofixStep`

**[205–253](../../no-step-index/NoStepIndex/ProofMode/Cofix.lean#L205-L253)** Good separation of context reversion and the trusted theorem. Track the copied Iris routines by pinned source. Test both dependent reversion variants, name collisions and refusal when configurations change hypothesis families.

> `wpCofixCore`, `wpCofix`


<a id="file-38"></a>

## [ProgramLogic/WeakestPre/Simulation.lean](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Simulation.lean)

**[1–49](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Simulation.lean#L1-L49)** Keep the simulation theorem as a reusable extension. Its adjunction transfers the closure and the one-step proof separately. The target lattice can be arbitrary. Give a small instantiation before the general transport proof.

> `gwp_sim`

**[50–105](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Simulation.lean#L50-L105)** Retain both hypothesis parameters and the wand version. Total correctness needs induction in place of generalized coinduction. Factor the bound variants through a pure update implication since only the update field of the comparison is used here.

> `gwp_mono_fupdLe`, `pwp_mono_fupdLe`, `pwp_wand_fupdLe`, `twp_mono_fupdLe`, `gwp_mono_bound`, `pwp_mono_bound`, `twp_mono_bound`

**[106–191](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Simulation.lean#L106-L191)** Persistence pays for the copies at forks and across continuations. The frame and wand adjunction explains the precise call assumption carrying the frame into the transformed continuation. Keep this as the main client of simulation.

> `wpPre_sep_persistent`, `wpClo_sep_persistent`, `gwp_mono_callSpec_persistent`


<a id="file-39"></a>

## [ProgramLogic/WeakestPre/Call.lean](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Call.lean)

**[1–49](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Call.lean#L1-L49)** Preserve the abstract guard and the call conclusion at both guarded parameters. Making a call must discharge the immediate obligation before recursive use.

> `CallSpec.gwp_call_le`

**[50–91](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Call.lean#L50-L91)** Keep the one-step union rule parametric in the bind-closed family. Its nonvalue condition prevents spurious progress. Closing at empty hypotheses by parameterized coinduction makes explicit where callbacks become admissible.

> `CallSpec.wpStep_union`, `CallSpec.wpStep_close`, `CallSpec.pwp_close`

**[92–117](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Call.lean#L92-L117)** The union theorem is usefully asymmetric. The first provider works against the ambient calls, the second can also use the first. Both can appeal to the combination after a step. Document this ordering as a recipe for avoiding unguarded circularity. Keep arbitrary token indices.

> `CallSpec.pwp_close_union`, `CallSpec.pwp_close_family`


<a id="file-40"></a>

## [Extensions/ProgramLogic/WeakestPre/Link.lean](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/WeakestPre/Link.lean)

**[1–69](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/WeakestPre/Link.lean#L1-L69)** Good extension boundary. A library frame must survive ambient calls including callbacks above the reserved mask. Keep the elementary empty, constant, family, union and separated-spec instances. Explain the need for persistence when returning the frame as well as using it.

> `CallSpec.Frames`, `CallSpec.Frames.of_const`, `CallSpec.Frames.empty`, `CallSpec.Frames.union`, `CallSpec.Frames.family`, `CallSpec.Frames.sep_spec`

**[70–166](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/WeakestPre/Link.lean#L70-L166)** Retain the existential submask with the hidden frame. The right adjoint tests all admissible supermasks. Closure transport and the full-mask fork case justify that quantification. Keep the auxiliary calculations internal.

> `linkMap`, `linkMap_intro`, `linkMap_galois`, `linkMap_wpClo`, `wpStep_linkMap`

**[167–218](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/WeakestPre/Link.lean#L167-L218)** The provider discharges hidden calls at the enlarged mask. The frame condition handles ambient calls. Keep the physical branch separate so the change of mask remains auditable.

> `CallSpec.wpStep_link`

**[219–260](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/WeakestPre/Link.lean#L219-L260)** Offer both closing rules. One requires the reserved mask already included, the other exposes a union. Neither needs disjointness. Clarify that this hides a specification at the same bound and gives no semantic secrecy theorem for names.

> `CallSpec.pwp_close_frame`, `CallSpec.pwp_link`


<a id="file-41"></a>

## [ProgramLogic/WeakestPre/Adequacy.lean](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Adequacy.lean)

**[1–95](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Adequacy.lean#L1-L95)** Keep the pool zip at full mask, append decomposition and replicated fork postconditions together. The external induction counts reductions and can be explained independently of any logical indexing.

> `wptp`, `wptp_singleton`, `wptp_step`, `wptp_steps_aux`, `wptp_steps`

**[96–164](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Adequacy.lean#L96-L164)** Progress changes to the empty mask per thread. Result extraction needs the full mask and gives `True` for nonvalues. Preserve these different outputs. Fix the indentation of the line with `HΦ` near line 157.

> `pwp_not_stuck`, `wptp_progress`, `wptp_progress_steps`, `wptp_postconditions`

**[165–241](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Adequacy.lean#L165-L241)** Keep erased reachability, safety of every reachable thread and the conditional head result as the public contract. The strong rule allows setup to select a decoder and posts, then uses final state and all returning posts to extract a pure conclusion at an arbitrary terminal mask. Retain the continuation and simple wrappers. Spell out the lack of termination and trace claims.

> `Adequate`, `Adequate.mk`, `Adequate.not_stuck`, `Adequate.result`, `pwp_strong_adequacy`, `pwp_invariance_result`, `pwp_progress`, `pwp_adequacy`


<a id="file-42"></a>

## [ProgramLogic/WeakestPre/TotalAdequacy.lean](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/TotalAdequacy.lean)

**[1–61](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/TotalAdequacy.lean#L1-L61)** Factor the permutation decomposition, nil and singleton step facts into language support if reused. They isolate the scheduler assumptions well.

> `step_append_inv`, `not_step_nil`, `step_singleton_inv`

**[62–104](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/TotalAdequacy.lean#L62-L104)** The least fixed point quantifies over existing steps, so a stuck pool satisfies it vacuously. State this directly at its introduction. Keep both unfolding directions and induction.

> `twptpPre`, `twptpPre_monotone`, `twptp`, `twptp_unfold`, `twptp_ind`, `twptp_ind_strong`, `twptpPre_intro`, `twptpPre_elim`

**[105–171](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/TotalAdequacy.lean#L105-L171)** Permutation invariance and nested strong induction over appended pools account for arbitrary scheduling of the two parts and new forks. Keep the list assembly lemma as the interface to this proof.

> `twptp_perm`, `twptp_nil`, `twptp_app_inner`, `twptp_app`, `twptp_of_bigSepL`

**[172–203](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/TotalAdequacy.lean#L172-L203)** Retain singleton conversion at full mask. Value steps are impossible and a reduction contributes both the residual thread and all forks.

> `twp_twptp`

**[204–245](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/TotalAdequacy.lean#L204-L245)** Moving pure universal quantification across the update gives accessibility for every erased successor. Present strong normalization alongside a safety corollary. No fairness assumption or eventual result for a stuck term follows from this theorem alone.

> `twptp_total`, `twp_total`


<a id="file-43"></a>

## [ProgramLogic/WeakestPre/Fits.lean](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Fits.lean)

**[1–67](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Fits.lean#L1-L67)** Keep configuration fit conditional on a fitting post and preservation as a property of the call specification. Supply preservation builders for the common triple and family constructors alongside empty, union and call.

> `PostFits`, `FitsConf`, `CallSpec.PreservesFits`, `CallSpec.PreservesFits.mk`, `CallSpec.PreservesFits.fits`, `CallSpec.PreservesFits.empty`, `CallSpec.PreservesFits.union`, `fits_call`

**[68–123](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Fits.lean#L68-L123)** The uniform state and fork bounds buy a reusable theorem. Keep a positive target with a possibly smaller decoder bound. Least and greatest fixed points need different arguments. The partial result uses empty hypotheses because arbitrary intermediate posts in closure are uncontrolled. Narrow the header's negative top-bound claim to the proved counterexample.

> `ProgramRank`, `ProgramRank.mk`, `ProgramRank.fits_stateInterp`, `ProgramRank.fits_forkPost`, `ProgramRank.mono`, `fits_wpPre`, `fits_twp`, `fits_wpStep`, `fits_pwp`

**[124–158](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Fits.lean#L124-L158)** The equal-bound instances repeat the stricter positivity choice in the update API. Share the maximum calculation and support positive targets above a bottom decoder bound as well.

> `HasRank.pwp`, `HasRank.twp`

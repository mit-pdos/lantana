# Tactics, signatures and notation

[Review](README.md) · [Index](index.md) · Names below are grouped by source location.

Use four checks for the interface. Does it select the intended signature, preserve the intended code, expose the correct knowledge and hypotheses, and print a form the client can read back? The [unequal bounds](evidence.md#two-provably-different-bounds-both-print-as-sbound), [nested total precondition](evidence.md#a-nested-total-wp-changes-how-a-partial-triple-opens) and [fully owned Boolean cell](evidence.md#wrong-explanation-for-a-rejected-write) isolate failures at different stages.

<a id="file-86"></a>

## [HeapLang/TacticLemmas.lean](../../no-step-index/NoStepIndex/HeapLang/TacticLemmas.lean)

**[1–53](../../no-step-index/NoStepIndex/HeapLang/TacticLemmas.lean#L1-L53)** Keep the dedicated simplifier to avoid pulling in the other WP. The anonymous and value bases, variable equality split, and shadowing by either the recursion name or parameter are the cases most worth testing individually. Both inequalities are necessary for unconditional descent into the body.

> `HeapLangSimp.subst_anon`, `HeapLangSimp.subst_ofVal`, `HeapLangSimp.subst_var_eq`, `HeapLangSimp.subst_var_neq`, `HeapLangSimp.subst_rec_eq`, `HeapLangSimp.subst_rec_neq`

**[54–75](../../no-step-index/NoStepIndex/HeapLang/TacticLemmas.lean#L54-L75)** All remaining constructors permit structural descent. Keep application, operators, branches, products and sums in shared syntax support. Their rules preserve the subexpression positions independently of the evaluation order used by WP.

> `HeapLangSimp.subst_app`, `HeapLangSimp.subst_unop`, `HeapLangSimp.subst_binop`, `HeapLangSimp.subst_if`, `HeapLangSimp.subst_pair`, `HeapLangSimp.subst_fst`, `HeapLangSimp.subst_snd`, `HeapLangSimp.subst_injL`, `HeapLangSimp.subst_injR`, `HeapLangSimp.subst_case`

**[76–94](../../no-step-index/NoStepIndex/HeapLang/TacticLemmas.lean#L76-L94)** Keep substitution for allocation, all cell operations, fork and prophecy syntax complete even where WP laws are missing. New prophecy has no children. Resolution must visit every expression. These rules concern syntax alone and should be tested separately from tactic support for a primitive.

> `HeapLangSimp.subst_allocN`, `HeapLangSimp.subst_free`, `HeapLangSimp.subst_load`, `HeapLangSimp.subst_store`, `HeapLangSimp.subst_cmpXchg`, `HeapLangSimp.subst_xchg`, `HeapLangSimp.subst_faa`, `HeapLangSimp.subst_fork`, `HeapLangSimp.subst_newProph`, `HeapLangSimp.subst_resolve`

**[95–139](../../no-step-index/NoStepIndex/HeapLang/TacticLemmas.lean#L95-L139)** Preserve folded assert and stuck. The integer `getD` equation, targeted option rules, constructor and literal arithmetic procedures keep symbolic output small. Consider moving this independent set upstream. Document exactly which operators compute on literals.

> `HeapLangSimp.subst_assert`, `HeapLangSimp.subst_stuck`, `HeapLangSimp.getD_eval_int`, `wpReduceAdd`, `wpReduceSub`, `wpReduceMul`, `wpReduceLE`, `wpReduceLT`, `wpReduceEq`, `wpReduceNe`, `wpReduceStringEq`, `wpReduceCtorEq`

**[140–179](../../no-step-index/NoStepIndex/HeapLang/TacticLemmas.lean#L140-L179)** Contextual omega tries both polarities for integer comparisons without metavariables. Useful for recursive code, potentially expensive on large local contexts. Offer a way to restrict the context. Keep the expression congruence and reusable affine read split generic BI.

> `wpDecideOmega`, `tac_wp_expr_eq`, `entails_wand_sep_of_split`

**[180–207](../../no-step-index/NoStepIndex/HeapLang/TacticLemmas.lean#L180-L207)** The high-priority binary rule chooses a computational output and guards the arbitrary default by success. Scope it to avoid changing unrelated instance searches. Keep one-step filling with an explicit simplification proof. The curried beta convenience belongs with the language facts.

> `pureExec_binop`, `tac_pure_step`, `pure_step_app2`

**[208–255](../../no-step-index/NoStepIndex/HeapLang/TacticLemmas.lean#L208-L255)** Ordinary bind retains both parameters. The guarded adapter deliberately proves a stronger focused goal with empty immediate hypotheses. Keep the positive-step requirement, both forgetting routes and both value continuations.

> `tac_gwp_bind`, `tac_gwp_bind_guarded`, `tac_gwp_pure`, `tac_gwp_of_pwp`, `tac_gwp_of_pwp_bot`, `tac_gwp_value`, `tac_gwp_value_nofupd`

**[256–329](../../no-step-index/NoStepIndex/HeapLang/TacticLemmas.lean#L256-L329)** The explicit value equality transports the continuation across a guarded bind. A read restores the original context, which is why it can use intuitionistic ownership. Keep allocation universally fresh and comparison by cases with safety outside the split. The empty-context guarded fork is an application convenience.

> `tac_gwp_atomic`, `tac_gwp_read`, `tac_gwp_alloc`, `tac_gwp_cmpXchg`, `gwp_fork_guarded`

**[330–394](../../no-step-index/NoStepIndex/HeapLang/TacticLemmas.lean#L330-L394)** The total counterparts do not consume a coinduction guard. A zero-length pure execution is logically harmless here but needs a progress check when automated. Keep read and write adapters separate, with the same comparison premises as the partial forms.

> `tac_twp_bind`, `tac_twp_pure`, `tac_twp_value`, `tac_twp_value_nofupd`, `tac_twp_atomic`, `tac_twp_read`, `tac_twp_alloc`, `tac_twp_cmpXchg`

**[395–448](../../no-step-index/NoStepIndex/HeapLang/TacticLemmas.lean#L395-L448)** Keep offset computation with expression simplification. The two block allocation continuations differ from singleton allocation mainly in the new resource. Share the proof via a parameterized fresh-location law if it stays readable.

> `HeapLangSimp.getD_eval_offset`, `tac_gwp_allocN`, `tac_twp_allocN`


<a id="file-87"></a>

## [HeapLang/Tactics.lean](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean)

**[1–104](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L1-L104)** Split this module at its existing goal, simplification, application and heap sections. Retain the quoted kind and record. They prevent irrelevant call and hypothesis arguments in total goals. Reduce only tuple projections for transparent configuration aliases.

> `HeapLangTactics.WpKind`, `HeapLangTactics.WpKind.gwp`, `HeapLangTactics.WpKind.twp`, `HeapLangTactics.Wp`, `HeapLangTactics.Wp.mk`, `HeapLangTactics.Wp.β`, `HeapLangTactics.Wp.d`, `HeapLangTactics.Wp.kind`, `HeapLangTactics.Wp.E`, `HeapLangTactics.Wp.e`, `HeapLangTactics.Wp.Φ`, `HeapLangTactics.Wp.toExpr`, `HeapLangTactics.Wp.withExp`, `HeapLangTactics.reduceProj`, `HeapLangTactics.Wp.reduce`

**[105–172](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L105-L172)** The parser matches the standard HeapLang program instance. State that restriction in the header. Preserve all the evidence fields tying the proof context to the concrete BI. Distinguish a foreign interpretation from a non-WP goal in the entry diagnostic.

> `HeapLangTactics.parseWp?`, `HeapLangTactics.WpGoal`, `HeapLangTactics.WpGoal.mk`, `HeapLangTactics.WpGoal.u`, `HeapLangTactics.WpGoal.prop`, `HeapLangTactics.WpGoal.bi`, `HeapLangTactics.WpGoal.ehyps`, `HeapLangTactics.WpGoal.hyps`, `HeapLangTactics.WpGoal.B`, `HeapLangTactics.WpGoal.iB`, `HeapLangTactics.WpGoal.GF`, `HeapLangTactics.WpGoal.iGF`, `HeapLangTactics.WpGoal.U`, `HeapLangTactics.WpGoal.IU`, `HeapLangTactics.WpGoal.HI`, `HeapLangTactics.WpGoal.wp`, `HeapLangTactics.WpGoal.hu`, `HeapLangTactics.WpGoal.hprop`, `HeapLangTactics.WpGoal.hbi`, `HeapLangTactics.WpGoal.with`, `HeapLangTactics.runTacticWp`

**[173–228](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L173-L228)** Keep the isolated expression simp set and explicit equality proof. Empty-context and empty-hypothesis recognizers control genuine proof choices. Probing modal elimination under saved state is appropriate because the probe must not instantiate the target.

> `HeapLangTactics.simpExp`, `HeapLangTactics.wrapExprEq`, `HeapLangTactics.isNil`, `HeapLangTactics.isNoHyp`, `HeapLangTactics.elimsFUpd`

**[229–299](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L229-L299)** The four value branches preserve the mask unless the goal itself accepts the update. Factor simplification and equality wrapping between finish and value. Document that finish may succeed without progress, dangerous under repeat.

> `HeapLangTactics.asVal?`, `HeapLangTactics.valueHead?`, `HeapLangTactics.wpFinish`, `HeapLangTactics.tacticWp_expr_simp`, `HeapLangTactics.tacticWp_finish`, `HeapLangTactics.tacticWp_value`

**[300–369](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L300-L369)** Empty evaluation contexts need no bind. Keep the guarded path restricted to a definitional nonvalue and empty immediate hypothesis. The explicit search works outside in, the implicit search inside out with curried applications reassembled. Document the difference with a nested call.

> `HeapLangTactics.notValue?`, `HeapLangTactics.wpBind`, `HeapLangTactics.tacticWp_bind___`, `HeapLangTactics.headRedex?`, `HeapLangTactics.headRedex?.extend`, `HeapLangTactics.tacticWp_bind`

**[370–428](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L370-L428)** Split pure-step lookup from side-condition policy. A partial step must be positive. The failure text also covers counts that cannot be recognized as successors. The strict variant solves conditions after selecting the first candidate. Its comment suggests searching for another solvable candidate.

> `HeapLangTactics.PureStep`, `HeapLangTactics.findAnyPureExec`, `HeapLangTactics.wpPureStep`, `HeapLangTactics.wpPure`, `HeapLangTactics.«tacticWp_pure+!failOnUnsolved___»`, `HeapLangTactics.tacticWp_pure`, `HeapLangTactics.«tacticWp_pure+!failOnUnsolved»`

**[429–483](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L429-L483)** Bound repeated pure stepping or detect a repeated goal. A pure recursive self-loop can keep succeeding, as can a user zero-step instance in total mode. Retain folded recursive references. The standalone tactic correctly checks a single step, side goals and target equality.

> `HeapLangTactics.tacticWp_pures`, `HeapLangTactics.recStep`, `HeapLangTactics.tacticWp_rec`, `HeapLangTactics.pureStep`, `HeapLangTactics.tacticPure_step`

**[484–514](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L484-L514)** Preserve familiar names for pure constructs, including operation and projection alternatives. Keep copied macros tracked against the pinned source. Their multi-step forms depend on the encoding of let, sequencing and matches.

> `HeapLangTactics.tacticWp_if`, `HeapLangTactics.tacticWp_if_true`, `HeapLangTactics.tacticWp_if_false`, `HeapLangTactics.tacticWp_unop`, `HeapLangTactics.tacticWp_binop`, `HeapLangTactics.tacticWp_op`, `HeapLangTactics.tacticWp_lam`, `HeapLangTactics.tacticWp_let`, `HeapLangTactics.tacticWp_seq`, `HeapLangTactics.tacticWp_proj`, `HeapLangTactics.tacticWp_case`, `HeapLangTactics.tacticWp_inj`, `HeapLangTactics.tacticWp_pair`, `HeapLangTactics.tacticWp_closure`, `HeapLangTactics.tacticWp_match`

**[515–565](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L515-L565)** The separation of proof premises, instances and tactic defaults supports useful goal order. Retry unresolved instances after further assignments and filter assigned goals at the end. Preserve runtime and interrupt exceptions. The input test needs a regression with a dependent output.

> `HeapLangTactics.SideConditions`, `HeapLangTactics.SideConditions.mk`, `HeapLangTactics.SideConditions.premises`, `HeapLangTactics.SideConditions.insts`, `HeapLangTactics.SideConditions.tactics`, `HeapLangTactics.SideConditions.close`, `HeapLangTactics.instInputsKnown`, `HeapLangTactics.synthKnownInsts`

**[566–636](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L566-L636)** Early unification of decoder, bound and calls is important before specializing wands. The manual pending-metavariable manipulation is the most fragile part. Isolate the Lean-version dependencies and test a failure followed by another proof branch with no leaked terms.

> `HeapLangTactics.ruleConclusion`, `HeapLangTactics.unifyKnowledge`, `HeapLangTactics.assertRule`

**[637–697](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L637-L697)** The ordered attempts progressively forget hypotheses. Keep both elaborator and proof-mode rollback. Preserve the error from the most relevant attempt or provide a trace. Syntactic trivial-goal closure is intentionally narrow. The filter currently retains already assigned goals.

> `HeapLangTactics.applyAtHyps`, `HeapLangTactics.trivialProof?`, `HeapLangTactics.closeTrivialGoals`, `HeapLangTactics.wpPuresUntil`

**[698–757](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L698-L757)** Smart application should have the same progress protection as repeated pure steps. Retain the distinction between failed search and errors after a step. Restore later premises after main-goal simplification and introductions. Test multiple successful focuses with unresolved instances.

> `HeapLangTactics.wpApplyCore`, `HeapLangTactics.wpApplyRaw`, `HeapLangTactics.wpApplyTactic`

**[758–801](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L758-L801)** Keep the two application forms and fork syntax, which delegates resource splitting. The heap entry currently converts all errors in preliminary pure reductions to a wrong-goal error. Restrict that fallback to actual shape failures.

> `HeapLangTactics.wpApply`, `HeapLangTactics.wpSmartApply`, `HeapLangTactics.«tacticWp_fork$$___»`, `HeapLangTactics.runTacticHeap`

**[802–871](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L802-L871)** Keep typed redex search and hypothesis identity through the split. Centralize the points-to arity and field indices. Separate location, spatial status, fraction and value mismatches. A full Boolean cell passed to `wp_faa` is diagnosed as needing full ownership even when the hypothesis has it.

> `HeapLangTactics.findRedex`, `HeapLangTactics.expLoc?`, `HeapLangTactics.PointsTo`, `HeapLangTactics.PointsTo.mk`, `HeapLangTactics.PointsTo.eΔ'`, `HeapLangTactics.PointsTo.hyps'`, `HeapLangTactics.PointsTo.name`, `HeapLangTactics.PointsTo.vid`, `HeapLangTactics.PointsTo.ty`, `HeapLangTactics.PointsTo.pf`, `HeapLangTactics.fracOfPointsTo?`, `HeapLangTactics.isPointsTo`, `HeapLangTactics.pointsToOf?`, `HeapLangTactics.takePointsTo`

**[872–913](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L872-L913)** Keeping reads in place avoids losing persistent resources. The write continuation restores the old name and presentation where possible. Extract one operation that advances the WP kind for both. The common redex wrapper is a good boundary.

> `HeapLangTactics.findPointsTo`, `HeapLangTactics.heapCont`, `HeapLangTactics.readCont`, `HeapLangTactics.heapStep`

**[914–997](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L914-L997)** Keep the load path polymorphic in the share. Store and exchange repeat the same split and rebuild, differing mainly in result and law. Share that logic and document automatic sequencing, which is selective across operations.

> `HeapLangTactics.tacticWp_load`, `HeapLangTactics.tacticWp_store`, `HeapLangTactics.tacticWp_xchg`

**[998–1054](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L998-L1054)** Fetch-add needs an integer assertion. Free reinstalls a freed-cell resource. Treat both shape errors independently of fractional ownership. Supply an example for clients operating on arrays via the offset laws since hypothesis lookup is for individual cells.

> `HeapLangTactics.tacticWp_faa`, `HeapLangTactics.tacticWp_free`

**[1055–1156](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L1055-L1156)** Keep one redex parser and separate failure as a read from success as a write. Single-branch use can leave equality and safety goals. The combined tactic needs full ownership and branch-local proof names. Test name collisions and a comparison with unknown safety.

> `HeapLangTactics.cmpXchgRedex`, `HeapLangTactics.cmpXchgStep`, `HeapLangTactics.tacticWp_cmpxchg_suc`, `HeapLangTactics.tacticWp_cmpxchg_fail`, `HeapLangTactics.tacticWp_cmpxchgWith______`

**[1157–1245](../../no-step-index/NoStepIndex/HeapLang/Tactics.lean#L1157-L1245)** The three cases for size are useful. Reject known nonpositive integers, solve positive ones, postpone unknown positivity. Explain that a syntactically recognized 1 changes the resource type. Share creation of the fresh continuation and name bookkeeping between singleton and block paths.

> `HeapLangTactics.positiveCount`, `HeapLangTactics.allocNStep`, `HeapLangTactics.tacticWp_alloc___With___`, `HeapLangTactics.tacticWp_alloc___`


<a id="file-88"></a>

## [HeapLang/HeapLang.lean](../../no-step-index/NoStepIndex/HeapLang/HeapLang.lean)

**[1–20](../../no-step-index/NoStepIndex/HeapLang/HeapLang.lean#L1-L20)** Keep the focused import with the explicit list of WP, state, law and tactic capabilities. Explain that array rules arrive transitively and that signature notation and initialization have their own imports.


<a id="file-89"></a>

## [HeapLang/Adequacy.lean](../../no-step-index/NoStepIndex/HeapLang/Adequacy.lean)

**[1–47](../../no-step-index/NoStepIndex/HeapLang/Adequacy.lean#L1-L47)** The concrete product and cached instance are reasonable for a standard heap. The helper discards the unit extension. Clarify that a key present with value none also satisfies the outer lookup condition. It yields a freed-cell assertion, insufficient for a load.

> `HeapBase`, `HeapBase.instUCMRA`, `ownBase_heapInit_stateInterp`

**[48–81](../../no-step-index/NoStepIndex/HeapLang/Adequacy.lean#L48-L81)** Keep both empty and selected-list entry points. Expose an additional version that preserves the arbitrary valid extension element already allowed by the base initializer. The total pair returns strong normalization independently of postcondition. Add the simultaneous pure-result variant.

> `pwp_adequacy_heap_pointsTo`, `pwp_adequacy_heap`, `twp_total_heap_pointsTo`, `twp_total_heap`


<a id="file-90"></a>

## [HeapLang/Sig/Basic.lean](../../no-step-index/NoStepIndex/HeapLang/Sig/Basic.lean)

**[1–58](../../no-step-index/NoStepIndex/HeapLang/Sig/Basic.lean#L1-L58)** Good concrete facade over a more general theory. Standard nodes and asks deliberately bake in a fixed type grammar, both correctness modes and updates. State upfront that this facade chooses a single ground level and an empty ambient specification.

> `Sig.El`, `Sig.stdNodes`, `Sig.stdAsks`, `Sig.StdGF`

**[59–108](../../no-step-index/NoStepIndex/HeapLang/Sig/Basic.lean#L59-L108)** The definition boundaries cache instances and prevent unfolding products on every goal. Keep the base, ghost and registry projections. Document the intended priority when an extension duplicates a core component. The supplied hypotheses do not prove disjointness.

> `Sig.BaseOf`, `Sig.BaseOf.instUCMRA`, `Sig.BaseOf.heapIn`, `Sig.BaseOf.component`, `Sig.nodesOf`, `Sig.asksOf`, `Sig.GFOf`, `Sig.GFOf.instUCMRA`, `Sig.GFOf.invIn`, `Sig.GFOf.ghostIn_saved`, `Sig.GFOf.ghostIn`

**[109–133](../../no-step-index/NoStepIndex/HeapLang/Sig/Basic.lean#L109-L133)** Direct membership shortcuts are useful at a variable signature. A repeated core fragment can give competing slot selections through the extension family. Test each standard membership on a duplicate extension, including installation of its algebra or validity.

> `Sig.handles_fragmentIn`, `Sig.connectives_fragmentIn`, `Sig.nodesOf_fragmentIn`, `Sig.calls_fragmentIn`, `Sig.totalCalls_fragmentIn`, `Sig.updates_fragmentIn`, `Sig.asksOf_fragmentIn`

**[134–161](../../no-step-index/NoStepIndex/HeapLang/Sig/Basic.lean#L134-L161)** Keep the standard assignments and whole-level and theory builders reducible at the projections used by libraries. They preserve the invariant that standard calls need no ambient contract. Separate construction from public vocabulary.

> `Sig.stdAlgebras`, `Sig.stdValidities`, `Sig.levelOf`, `Sig.theoryOf`

**[162–202](../../no-step-index/NoStepIndex/HeapLang/Sig/Basic.lean#L162-L202)** The installation witnesses show that ordinary rules still reduce by reflexivity. The fit instance composes the stronger all-map condition. Keep direct extension instances so clients do not need to unfold the signature.

> `Sig.levelOf_handles`, `Sig.levelOf_connectives`, `Sig.levelOf_algebraIn`, `Sig.theoryOf_calls`, `Sig.theoryOf_totalCalls`, `Sig.theoryOf_updates`, `Sig.theoryOf_validityIn`, `Sig.theoryOf_preservesFits`

**[203–235](../../no-step-index/NoStepIndex/HeapLang/Sig/Basic.lean#L203-L235)** **Split defaults from mathematical requirements.** The record requires at least omega and all-map fit, even though the ground construction accepts a smaller rank and the canonical execution theorems use neither constraint directly. An omega default makes every finite rank convenient. Document this choice and consider a capability for libraries needing that lower bound.

> `Sig`, `Sig.mk`, `Sig.ExtRes`, `Sig.instUCMRAExtRes`, `Sig.ExtGF`, `Sig.instUCMRAExtGF`, `Sig.extNodes`, `Sig.extAsks`, `Sig.rank`, `Sig.omega_le`, `Sig.extAlgebras`, `Sig.extValidities`, `Sig.extValidities_preservesFits`

**[236–299](../../no-step-index/NoStepIndex/HeapLang/Sig/Basic.lean#L236-L299)** Keep the six projections, user types, affine cache and knowledge wrappers. The generated class is a proof that instance search can pass implicitly. The no-index trick merits the existing comment and tests at both abstract and expanded signatures.

> `Sig.nodes`, `Sig.asks`, `Sig.Base`, `Sig.GF`, `Sig.level`, `Sig.theory`, `Sig.iProp`, `Sig.instBIAffine`, `Sig.Claim`, `Sig.Know`, `Sig.Code`, `Sig.bound`, `Sig.known`, `Sig.Generated`, `Sig.Generated.mk`, `Sig.Generated.generated`, `Sig.generated_known`

**[300–339](../../no-step-index/NoStepIndex/HeapLang/Sig/Basic.lean#L300-L339)** Distinguish the identical-looking names. `Sig.wpAt` includes the licence and `Theory.wpAt` runs against ambient calls alone. Even at a generated family the former can prove a false post for any nonvalue. Link closure and the evidence chapter from this definition. Total WP has no analogous licence.

> `Sig.fupdAt`, `Sig.fupd`, `Sig.callsAt`, `Sig.gwpAt`, `Sig.wpAt`, `Sig.wp`, `Sig.twpAt`, `Sig.twp`


<a id="file-91"></a>

## [HeapLang/Sig/Invariants.lean](../../no-step-index/NoStepIndex/HeapLang/Sig/Invariants.lean)

**[1–57](../../no-step-index/NoStepIndex/HeapLang/Sig/Invariants.lean#L1-L57)** Keep namespace ergonomics and premise defaults. Qualify the blanket “different invariants” by the observation principle and hypotheses actually proved. Lack of a uniform rewrite from equal readings is the essential point. Make the open-allocation proof an instance of a reusable code rule.

> `Sig.inv`, `Sig.inv_alloc`, `Sig.inv_alloc_self`, `Sig.inv_alloc_open`, `Sig.inv_acc`

**[58–88](../../no-step-index/NoStepIndex/HeapLang/Sig/Invariants.lean#L58-L88)** Retain the raw form bridge for third-party algebras. The storage witness buys allocation with any valid share, full update and two-half update. Point readers to the unwrapped agreement and arbitrary-split rules so they know where to find them.

> `Sig.inv_ofForm`, `Sig.savedProp`, `Sig.storable`, `Sig.savedProp_alloc`, `Sig.savedProp_update`, `Sig.savedProp_update_halves`

**[89–104](../../no-step-index/NoStepIndex/HeapLang/Sig/Invariants.lean#L89-L104)** The signature API correctly asks for uniform introduction and concludes elimination at known. Also expose elimination of a known token at a generated family using the existing stronger rule in Updates.

> `Sig.storedUpdate_intro`, `Sig.storedUpdate_elim`


<a id="file-92"></a>

## [HeapLang/Sig/Standard.lean](../../no-step-index/NoStepIndex/HeapLang/Sig/Standard.lean)

**[1–43](../../no-step-index/NoStepIndex/HeapLang/Sig/Standard.lean#L1-L43)** Keep the defaults in one constructor and the record escape route. The apparently unused search inputs synthesize the dependent fields. Include a fully explicit small signature for diagnosing failed registration and a direct link to a custom validity.

> `heapSig`


<a id="file-93"></a>

## [HeapLang/Sig/Adequacy.lean](../../no-step-index/NoStepIndex/HeapLang/Sig/Adequacy.lean)

**[1–38](../../no-step-index/NoStepIndex/HeapLang/Sig/Adequacy.lean#L1-L38)** Keep canonical partial closure explicit at both entry points. Generation alone is insufficient and consistency of the restricted calls would also suffice. State the precise selected-heap premise here too.

> `Sig.wp_adequacy_pointsTo`, `Sig.wp_adequacy`

**[39–66](../../no-step-index/NoStepIndex/HeapLang/Sig/Adequacy.lean#L39-L66)** The general total pair and canonical aliases are useful. Expose a result combining safety, pure post and strong normalization directly from a total proof at any knowledge. A short verified derivation via the empty call specification appears in the evidence chapter.

> `Sig.twpAt_total_pointsTo`, `Sig.twpAt_total`, `Sig.twp_total_pointsTo`, `Sig.twp_total`


<a id="file-94"></a>

## [HeapLang/Sig/Claims.lean](../../no-step-index/NoStepIndex/HeapLang/Sig/Claims.lean)

**[1–67](../../no-step-index/NoStepIndex/HeapLang/Sig/Claims.lean#L1-L67)** Keep all five injected constructors. Clarify the distinction between a name for a claim and a proof of it. The header should qualify the pure-step story as one introduction method for partial claims, since total claims and updates obey different rules.

> `Sig.tripleClaim`, `Sig.callClaim`, `Sig.totalTripleClaim`, `Sig.totalCallClaim`, `Sig.storedUpdateClaim`

**[68–86](../../no-step-index/NoStepIndex/HeapLang/Sig/Claims.lean#L68-L86)** Keep the generated lower bound and automatic use of known tokens. The `emp`-entailment adapter is a general proof-mode convenience. Move it out of this logical section and test its higher priority with other `AsEmpValid` instances.

> `Sig.known_le`, `Sig.fromAssumption_known`, `Sig.asEmpValid_emp_entails`

**[87–109](../../no-step-index/NoStepIndex/HeapLang/Sig/Claims.lean#L87-L109)** The generalized execution rule needs a nonvalue because it calls the licence. Show the alternative at canonical knowledge for values. Preserve implicit mask and nonvalue automation. Keep the private adapter from a polymorphic continuation specification to a wand.

> `Sig.known_wp_triple`, `Sig.wand_of_triple`

**[110–163](../../no-step-index/NoStepIndex/HeapLang/Sig/Claims.lean#L110-L163)** The wand and triple introductions match different proof styles. Keep both, using a single mapped coinduction argument under them. The map varies expressions, masks and post families. Explain why it requires an explicit family of steps while singleton proofs can use `pure_step`.

> `Sig.known_intro_pure_step_triple_wand`, `Sig.known_intro_pure_step_triple`, `Sig.known_cofix_map_pure_step_triple_wand`, `Sig.known_cofix_map_pure_step_triple`, `Sig.known_cofix_pure_step_triple_wand`

**[164–201](../../no-step-index/NoStepIndex/HeapLang/Sig/Claims.lean#L164-L201)** Keep singleton coinduction as the Unit case. Consequence changes a token, retaining its program. Its resource pays for pre- and post-conversion at different masks for every generated family. A post-only shorthand would match the formula layer.

> `Sig.known_cofix_pure_step_triple`, `Sig.known_consequence_triple`

**[202–252](../../no-step-index/NoStepIndex/HeapLang/Sig/Claims.lean#L202-L252)** Keep the short execution and pure-step rules. Consider deriving the mapped proof via the native `True` triple to share the meaning rewrites. Add an introduction adapter for an effectful first step so the public rules match the general validity.

> `Sig.known_wp`, `Sig.known_intro_pure_step`, `Sig.known_cofix_map_pure_step`, `Sig.known_cofix_pure_step`

**[253–306](../../no-step-index/NoStepIndex/HeapLang/Sig/Claims.lean#L253-L306)** Total execution starts at canonical knowledge. The runnable-smaller assumption in both introductions is long enough to merit a named reducible predicate. Keep quantification over the smaller mask, expression, code meanings and continuation. It is stronger than assuming just the recursive subroutine.

> `Sig.known_twp_triple`, `Sig.known_of_twp_triple_wand`, `Sig.known_of_twp_triple`

**[307–352](../../no-step-index/NoStepIndex/HeapLang/Sig/Claims.lean#L307-L352)** Keep the short total pair for programs without a precondition. Mention that its induction premise supplies shorter calls of that same shape. Use the triple form to consume smaller claims with resources.

> `Sig.known_twp`, `Sig.known_of_twp`


<a id="file-95"></a>

## [HeapLang/Sig/Notation.lean](../../no-step-index/NoStepIndex/HeapLang/Sig/Notation.lean)

**[1–43](../../no-step-index/NoStepIndex/HeapLang/Sig/Notation.lean#L1-L43)** **Fix the defaults table.** An omitted knowledge in a standalone WP selects known. In a top-level triple it universally quantifies over knowledge, and in a proposition it is rejected. These are three different statements. Distinguish the index inside known from the proposition the outer form denotes.

**[44–114](../../no-step-index/NoStepIndex/HeapLang/Sig/Notation.lean#L44-L114)** Delayed defaulting is good for inferable signatures and ambiguity diagnostics. Context recognition checks a literal Sig head. Decide and test whether reducible type aliases count. Share the code-level recognizer with `CodeNotation`. The scoped coercion should fall through on unrelated types.

> `Sig.sigHole`, `Sig.sigDefault`, `Sig.sigsOfContext`, `Sig.elabSigDefault`, `Sig.elabSigHole`, `Sig.codeLevel?`, `Sig.elabPropCode`, `Sig.elabCoeCode`

**[115–171](../../no-step-index/NoStepIndex/HeapLang/Sig/Notation.lean#L115-L171)** Keep explicit syntax for plain and generalized WP and measured claims. Single-mask updates and wands should expand through the two-mask form. Test the distinction between top-level entailment and BI wand on both implicit and explicit knowledge.

> `Sig.«term|={_,_}=>[_]_»`, `Sig.«term|={_}=>[_]_»`, `Sig.«term_={_,_}=∗[_]_»`, `Sig.«term_={_}=∗[_]_»`, `Sig.«termWP[_,_]___»`, `Sig.termInv___`, `Sig.«termKnown(_)»`, `Sig.«termKnown[_](_)»`, `Sig.termWP___At_`, `Sig.term_____`, `Sig.term_____At_`, `Sig.«termWP[Plain]___»`

**[172–207](../../no-step-index/NoStepIndex/HeapLang/Sig/Notation.lean#L172-L207)** Share the expression parser across all uses. Reject unsupported stuck mode, total hypotheses and plain total forms early as here. Explain that the mask after an explicit knowledge is required even when full.

> `Sig.parseWpArgs`

**[208–263](../../no-step-index/NoStepIndex/HeapLang/Sig/Notation.lean#L208-L263)** The `RET` continuation is the common invariant across the macro cases. Keep binder translation and the distinction between an external polymorphic proof and a reusable boxed internal triple. Give the expansion with all implicit parameters in this file too.

> `Sig.tripleBinders`, `Sig.tripleCont`

**[264–315](../../no-step-index/NoStepIndex/HeapLang/Sig/Notation.lean#L264-L315)** Keep claim parsing separate from proposition syntax. Enforce one location for the knowledge and require measures exactly for total claims. Explain the bare-family form because it bypasses structural code parsing of the body.

> `Sig.invOrCode`, `Sig.parseClaimPost`, `Sig.parseClaim`

**[316–376](../../no-step-index/NoStepIndex/HeapLang/Sig/Notation.lean#L316-L376)** Good specific errors on claim syntax in ordinary terms. Keep expected-type-directed invariant and claim elaboration. Only unannotated known becomes an ask by that rule. The annotated form applies the given family. Document this asymmetry in the table.

> `Sig.knownClaim`, `Sig.knownAtClaim`, `Sig.elabKnownClaim`, `Sig.elabInvOrCode`, `Sig.elabKnownAtClaim`


<a id="file-96"></a>

## [HeapLang/Sig/Printing.lean](../../no-step-index/NoStepIndex/HeapLang/Sig/Printing.lean)

**[1–77](../../no-step-index/NoStepIndex/HeapLang/Sig/Printing.lean#L1-L77)** **Incorrect display of unequal bounds.** For an unfolded level or theory, recovering the signature solely from `ExtRes` ignores rank, ghost constructor, fragments and interpretations. The decoder, bound and canonical-knowledge checks inherit the error. Reconstruct the projected level or theory and require the whole term to agree without assigning metavariables. Fall back to ordinary printing if uncertain. See the evidence chapter.

> `Sig.sigOfLevel?`, `Sig.sigOfBound?`, `Sig.sigOfDec?`, `Sig.sigOfTheory?`, `Sig.isKnownOf`

**[78–112](../../no-step-index/NoStepIndex/HeapLang/Sig/Printing.lean#L78-L112)** A Top or `EmptyCollection` head alone does not identify the selected instance. Verify the actual full mask and empty specification before hiding them. Keep explicit hypotheses unless recognized as empty. Replace unchecked path indexing by a checked accessor.

> `Sig.isFullMask`, `Sig.isEmptySpec`, `Sig.isCallsAt`, `Sig.isNoHyp`, `Sig.delabAtWith`, `Sig.delabAt`, `Sig.getAt`

**[113–190](../../no-step-index/NoStepIndex/HeapLang/Sig/Printing.lean#L113-L190)** Keep the shared rendering of signature words, lambda posts, mask equality and plain versus relative WP. The nonstandard call-specification fallback is particularly valuable for linking. Honor explicit-print options consistently with `CodeNotation`.

> `Sig.mkSigWord`, `Sig.delabTheorySig`, `Sig.delabLevelSig`, `Sig.postInner`, `Sig.mkFupd`, `Sig.mkWp`, `Sig.delabHyp`, `Sig.mkLevelGwpAt`, `Sig.mkPlainWp`, `Sig.delabKnow?`

**[191–244](../../no-step-index/NoStepIndex/HeapLang/Sig/Printing.lean#L191-L244)** Retain the four masked-update entry points and the narrowly matched wand abbreviation. Matching signature identity is necessary but not sufficient until the decoder recognizer is fixed. Test mixed signatures in one context.

> `Sig.delabFupd`, `Sig.delabFupdAt`, `Sig.delabLevelFupdAt`, `Sig.delabSigFupd`, `Sig.delabWandFupdAt`

**[245–299](../../no-step-index/NoStepIndex/HeapLang/Sig/Printing.lean#L245-L299)** The model adapter handles three arities and the crucial ambient versus relative split. Also verify the language and `ProgramG` before emitting HeapLang notation. A custom state interpretation over the same algebra can change a WP while sharing a bound and decoder.

> `Sig.delabModelWp`, `Sig.delabGwp`, `Sig.delabPwp`, `Sig.delabTwp`

**[300–350](../../no-step-index/NoStepIndex/HeapLang/Sig/Printing.lean#L300-L350)** Shared word rendering keeps defaults consistent across the five signature spelling variants. Derive argument positions from a single checked descriptor or a matched application.

> `Sig.delabWord`, `Sig.delabGwpAt`, `Sig.delabWpAt`, `Sig.delabWp`, `Sig.delabTwpAt`, `Sig.delabSigTwp`

**[351–413](../../no-step-index/NoStepIndex/HeapLang/Sig/Printing.lean#L351-L413)** Preserve level and theory fallbacks for nonstandard calls. Check complete reconstruction before printing a plain WP. The universal-mask printer is useful independently of these variants.

> `Sig.delabLevelGwpAt`, `Sig.delabTheoryWpAt`, `Sig.delabTheoryWp`, `Sig.delabLevelTwpAt`, `Sig.delabTheoryTwp`, `Sig.delabUniv`

**[414–453](../../no-step-index/NoStepIndex/HeapLang/Sig/Printing.lean#L414-L453)** Restricting abbreviated invariants to namespace closures is sound. Keep separate handle, code and signature entry points because the expected type decides what the same text reads back as. Test raw name sets with notation enabled.

> `Sig.delabInvArg`, `Sig.mkInv`, `Sig.delabHandle`, `Sig.delabCodeInv`, `Sig.delabSigInv`

**[454–472](../../no-step-index/NoStepIndex/HeapLang/Sig/Printing.lean#L454-L472)** The native `True` recognizer is deliberately syntactic. Keep it conservative. Check that unpacking `iprop` after `unpackCode` does not remove a required escape in a lambda post. A structured and native pure post may index different calls.

> `Sig.delabClaimPost`, `Sig.isTruePre`

**[473–532](../../no-step-index/NoStepIndex/HeapLang/Sig/Printing.lean#L473-L532)** Keep the direct and injected forms for partial, total and stored claims, with an unrecognized-claim fallback. Check the actual injection slot before erasing it. Duplicate fragments can have identical child types and different indices. Consolidate argument offsets with the constructors being matched.

> `Sig.delabClaim`

**[533–569](../../no-step-index/NoStepIndex/HeapLang/Sig/Printing.lean#L533-L569)** Guard the arity of `Theory.known` before accessing argument 10. The generic application printer correctly narrows to a unary local family before inspecting types. Preserve the difference between the family itself and its application and between canonical and explicit knowledge.

> `Sig.delabKnown`, `Sig.delabTheoryKnown`, `Sig.delabOfClaim`, `Sig.delabKnowAt`

**[570–614](../../no-step-index/NoStepIndex/HeapLang/Sig/Printing.lean#L570-L614)** Keep the common type projection and named nondefault arguments. When explicit printing is requested reveal inferred assignments too. A custom assignment is part of the signature even if all visible arguments look standard.

> `Sig.delabLevelWord`, `Sig.delabCode`, `Sig.delabLevelKnow`, `Sig.delabLevelClaim`, `Sig.delabLevelBound`, `Sig.delabHeapSig`

**[615–655](../../no-step-index/NoStepIndex/HeapLang/Sig/Printing.lean#L615-L655)** The unfolded `GFOf` test asks for five arguments and reads index four. `GFOf` takes three parameters before the carrier. Check all three projections and the rank type of `IProp` as well. Test a partially unfolded base and ghost constructor without the surrounding aliases.

> `Sig.sigOfBaseGF?`, `Sig.delabIProp`, `Sig.delabIProp'`


<a id="file-97"></a>

## [HeapLang/Sig/Triple.lean](../../no-step-index/NoStepIndex/HeapLang/Sig/Triple.lean)

**[1–64](../../no-step-index/NoStepIndex/HeapLang/Sig/Triple.lean#L1-L64)** Keep the general continuation parameter in introduction. The empty-hypothesis proof suffices by weakening. Both closing lemmas specialize to `emp`, full mask and identity return. Total closure already pairs normalization and adequacy. Offer a generalized version at arbitrary knowledge as in the evidence chapter.

> `Sig.triple_intro`, `Sig.triple_adequacy`, `Sig.total_triple_adequacy`

**[65–105](../../no-step-index/NoStepIndex/HeapLang/Sig/Triple.lean#L65-L105)** The nine rule names give usable dot-notation and match the proof mode. Keep arbitrary hypotheses on the partial rules. Separate this purely mathematical interface from the printer dependency.

> `Sig.gwp_of_wp`, `Sig.wp_wand`, `Sig.wp_mono`, `Sig.wp_fupd`, `Sig.fupd_wp`, `Sig.twp_wand`, `Sig.twp_mono`, `Sig.twp_fupd`, `Sig.fupd_twp`, `Sig.tacticWp_start`

**[106–135](../../no-step-index/NoStepIndex/HeapLang/Sig/Triple.lean#L106-L135)** **Fragile classification.** `wp_start` looks for any occurrence of `Sig.twpAt`, so a partial triple containing a total WP in its precondition can bypass `triple_intro`. Inspect the final WP head alone. Restrict clearing and renaming to the triple binders, and reject an arbitrary `EmpValid` containing a nested total WP.

> `Sig.TripleBinder`

**[136–169](../../no-step-index/NoStepIndex/HeapLang/Sig/Triple.lean#L136-L169)** Keep structural checks on the continuation variable and return argument. Also check binder domains for dependence on the hidden continuation and retain necessary types on output. The current traversal discards type annotations.

> `Sig.delabTripleCont`, `Sig.isTripleCont`, `Sig.isTripleBody`

**[170–211](../../no-step-index/NoStepIndex/HeapLang/Sig/Triple.lean#L170-L211)** The binder count and exact argument checks are useful safeguards. Test occurrences of all hidden variables in the expression, mask and pre/postconditions before eliding them. The current free-variable check focuses on G in two subterms. A scoped fallback is preferable to printing a free name.

> `Sig.delabTripleBody`

**[212–267](../../no-step-index/NoStepIndex/HeapLang/Sig/Triple.lean#L212-L267)** Preserve the separate recognizers for external quantification, fixed-knowledge total triples and internal boxed triples. Keep global forall matching cheap. Share post and return rendering across external and internal forms.

> `Sig.delabTripleBinders`, `Sig.delabTriple`, `Sig.delabTotalTriple`, `Sig.delabTripleProp`

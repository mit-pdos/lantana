# Knowledge and claims

[Review](README.md) · [Index](index.md) · Names below are grouped by source location.

For readers interested in the nonmonotone construction, start with `known_coind`, the example with incomparable consistent choices, and the monotone specialization. The bridge to storage is `fits_generated`. The bridge to execution is the first step of `Claims.valid`. The [two closing examples and the total corollary](evidence.md#the-two-closing-boundaries) are short tests of whether those bridges have been stated precisely.

<a id="file-44"></a>

## [Model/Knowledge/Knowledge.lean](../../no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean)

**[1–49](../../no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L1-L49)** Keep this as the mathematical entry point. Arbitrary meets supply top without an extra constructor and make the meet of all generated elements itself generated. The post-fixed inequality follows by just one application. Name that direction explicitly wherever “solves” occurs.

> `Lattice.Consistent`, `Lattice.Generated`, `Lattice.Generated.apply`, `Lattice.Generated.sInf`, `Lattice.known`, `Lattice.generated_known`, `Lattice.Generated.known_le`, `Lattice.Generated.known_le_apply`, `Lattice.known_consistent`

**[50–77](../../no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L50-L77)** Keep the induction principle for closed classes and both forms of coinduction. The image-meet characterization lets a property be checked only after application. State the reverse implication of the fixed-point criterion too. If fixed, known lies below every generated image by consistency of the construction.

> `Lattice.Generated.mem`, `Lattice.generated_top`, `Lattice.known_coind`, `Lattice.le_known`, `Lattice.known_eq_sInf`, `Lattice.known_mem`, `Lattice.known_eq_apply`

**[78–95](../../no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L78-L95)** The one-sided agreement theorem is unusually useful. Its reverse induction reconstructs membership on the original side before invoking equality. Preserve this weaker premise.

> `Lattice.same_generated`, `Lattice.same_known`

**[96–118](../../no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L96-L118)** Restriction preserves generation when validity commutes with reindexing. An isomorphism then yields equality. Add the one-way inequality for arbitrary maps, already the second half of antisymmetry, and let the two index types inhabit different universes.

> `Lattice.Generated.comp`, `Lattice.known_comp`

**[119–133](../../no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L119-L133)** Keep the Boolean counterexample close to the definition. The two singleton choices each exclude the other. A consistent upper bound would have to assert and refute the opposite bit. This rules out a greatest consistent solution.

> `Lattice.exists_consistent_no_upper_bound`


<a id="file-45"></a>

## [Extensions/Model/Knowledge/Robust.lean](../../no-step-index/NoStepIndex/Extensions/Model/Knowledge/Robust.lean)

**[1–47](../../no-step-index/NoStepIndex/Extensions/Model/Knowledge/Robust.lean#L1-L47)** Keep the admissible upper cone separate from consistency. Restricting that cone as the lower bound increases explains monotonicity without assuming it of validity. The two one-sided meet rules and post-fixed characterization suffice.

> `Lattice.Robust`, `Lattice.robust`, `Lattice.robust_le_apply`, `Lattice.le_robust`, `Lattice.robust_monotone`, `Lattice.robust_iff`

**[48–81](../../no-step-index/NoStepIndex/Extensions/Model/Knowledge/Robust.lean#L48-L81)** Keep the admissibility premise on consistency. With an empty class the operator returns top for every input. The comparison only needs containment of the generated class. Expose that lemma and derive the closure version. Promote the generated equality to the main explanation of canonical choice.

> `Lattice.knownAmong`, `Lattice.knownAmong_unfold`, `Lattice.robust_knownAmong`, `Lattice.Robust.le_knownAmong`, `Lattice.knownAmong_consistent`, `Lattice.knownAmong_const`, `Lattice.robust_known`, `Lattice.knownAmong_le_known`, `Lattice.knownAmong_generated`

**[82–120](../../no-step-index/NoStepIndex/Extensions/Model/Knowledge/Robust.lean#L82-L120)** The heterogeneous envelope is natural in order theory. Connect its endomap case to robust with all elements admissible by an equality lemma. Negation refutes fixedness for the original validity. Add a separate example if claiming strict loss from allowing all knowledges.

> `Lattice.env`, `Lattice.env_le_apply`, `Lattice.le_env`, `Lattice.env_monotone`, `Lattice.env_le`, `Lattice.le_env_of_monotone`, `Lattice.env_not`, `Lattice.gfp_env_not`, `Lattice.exists_gfp_env_ne`


<a id="file-46"></a>

## [Extensions/Model/Knowledge/Strata.lean](../../no-step-index/NoStepIndex/Extensions/Model/Knowledge/Strata.lean)

**[1–48](../../no-step-index/NoStepIndex/Extensions/Model/Knowledge/Strata.lean#L1-L48)** Retain dependent lattices, strict predecessor views and a well-founded relation. No linear order is needed. Keep the recursion equation and separate admissibility-based and generated consistency conclusions.

> `Lattice.knownStrat`, `Lattice.knownStrat_eq`, `Lattice.knownStrat_consistent`, `Lattice.knownStrat_generated_consistent`

**[49–65](../../no-step-index/NoStepIndex/Extensions/Model/Knowledge/Strata.lean#L49-L65)** Qualify uniqueness in the header with unrestricted admissibility as in the theorem. For a constant bottom validity and an empty admissible class the robust result is top even with no self-reference. The induction proof needs only agreement below.

> `Lattice.knownStrat_eq_of_const`, `Lattice.eq_knownStrat_of_const`


<a id="file-47"></a>

## [Model/Knowledge/Cut.lean](../../no-step-index/NoStepIndex/Model/Knowledge/Cut.lean)

**[1–43](../../no-step-index/NoStepIndex/Model/Knowledge/Cut.lean#L1-L43)** Cutting input and output is essential to the proof. Output gives the bound, which then removes the input cut at the chosen solution. Keep the bounded introduction principle and consistency for the original validity.

> `Lattice.cutAt`, `Lattice.knownAt`, `Lattice.knownAt_le`, `Lattice.knownAt_consistent`, `Lattice.le_knownAt`

**[44–68](../../no-step-index/NoStepIndex/Model/Knowledge/Cut.lean#L44-L68)** The self-cut result and existential characterization justify keeping cuts in the theory even without signature use. They describe all consistent choices without ordering them. Keep top simplification. The last reverse-inequality wrapper is useful mainly for the monotone extension.

> `Lattice.knownAt_self`, `Lattice.consistent_iff_exists_knownAt`, `Lattice.cutAt_top`, `Lattice.knownAt_top`, `Lattice.knownAt_eq_apply`


<a id="file-48"></a>

## [Model/Knowledge/BIKnowledge.lean](../../no-step-index/NoStepIndex/Model/Knowledge/BIKnowledge.lean)

**[1–35](../../no-step-index/NoStepIndex/Model/Knowledge/BIKnowledge.lean#L1-L35)** The BI specialization pays for itself in the true-family elimination and mapped coinduction. A map need not be injective, since the image gathers all witnesses. Say so in the library example.

> `Lattice.generated_true`, `Lattice.known_elim_true`, `Lattice.known_cofix_map`

**[36–52](../../no-step-index/NoStepIndex/Model/Knowledge/BIKnowledge.lean#L36-L52)** Retain both Unit specializations and advertise the internal universal characterization. It says exactly how much stronger than validity at one knowledge the introduction premise can be.

> `Lattice.known_intro`, `Lattice.known_cofix`, `Lattice.known_equiv_forall`


<a id="file-49"></a>

## [Extensions/Model/Knowledge/Monotone.lean](../../no-step-index/NoStepIndex/Extensions/Model/Knowledge/Monotone.lean)

**[1–25](../../no-step-index/NoStepIndex/Extensions/Model/Knowledge/Monotone.lean#L1-L25)** Keep as a short conservativity result and link it from the introduction. The monotone case recovers greatest fixed points and the greatest consistent element below any cut. Expose the latter as an iff for consistent candidates.

> `Lattice.known_generated_eq_gfp`, `Lattice.le_knownAt_of_monotone`

**[26–41](../../no-step-index/NoStepIndex/Extensions/Model/Knowledge/Monotone.lean#L26-L41)** Closure of the cut buys fixedness and the least-fixed-point lower bound. The least cut computation itself uses only consistency of that particular choice. Good separation of hypotheses.

> `Lattice.knownAt_eq_apply_of_monotone`, `Lattice.knownAt_lfp`, `Lattice.lfp_le_knownAt`


<a id="file-50"></a>

## [Model/Knowledge/Measure.lean](../../no-step-index/NoStepIndex/Model/Knowledge/Measure.lean)

**[1–32](../../no-step-index/NoStepIndex/Model/Knowledge/Measure.lean#L1-L32)** The meta-level implication defined by a meet belongs with order operations. Its two rules avoid decidability. A false antecedent contributes top, important in explaining degenerate orders.

> `Lattice.pureImp`, `Lattice.pureImp_le`, `Lattice.le_pureImp`

**[33–60](../../no-step-index/NoStepIndex/Model/Knowledge/Measure.lean#L33-L60)** Keep the measured operator and induction independent of BI. The antecedent concerns entailments at the very same knowledge. Move the cut corollary to Cut or a combination module to remove the otherwise incidental import.

> `Lattice.measured`, `Lattice.le_of_le_measured`, `Lattice.knownAt_measured_le`


<a id="file-51"></a>

## [Model/Combined/KnownFits.lean](../../no-step-index/NoStepIndex/Model/Combined/KnownFits.lean)

**[1–49](../../no-step-index/NoStepIndex/Model/Combined/KnownFits.lean#L1-L49)** Keep pointwise fit and its meet closure in a bridge module. Generation induction gives a uniform result even for negative uses of the knowledge. Any meet-closed invariant works via `Generated.mem`, so no further abstraction here.

> `FitsAll`, `FitsAll.sInf`, `fits_generated`, `fits_known`

**[50–71](../../no-step-index/NoStepIndex/Model/Combined/KnownFits.lean#L50-L71)** Both uses of the cut need fit. Reuse the binary meet helper. The implication lemma wisely asks for fit only under its antecedent. Add the measured-validity corollary so the total layer can reuse the same transfer.

> `FitsAll.inf`, `fits_knownAt`, `fits_pureImp`

**[72–98](../../no-step-index/NoStepIndex/Model/Combined/KnownFits.lean#L72-L98)** One-sided agreement on fitting families is a strong representation-independence rule. Keep the paired storage result as a worked interface. Its conclusion supplies a code and a fit proof, with native storage still conditional on a decoder reading native labels.

> `same_known_of_fitsAll`, `storable_and_fits_known`


<a id="file-52"></a>

## [ProgramLogic/Knowledge/Claims.lean](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean)

**[1–53](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L1-L53)** Explain the specialization to small ordinals at this layer. The expression and mask are fixed while decoder and both conditions vary. This is a meaningful boundary for comparing claims. Replace “solves” with the precise post-fixed guarantee. The default advice to use abbrev documents a real elaboration cost.

> `Claims`, `Claims.mk`, `Claims.dec`, `Claims.mask`, `Claims.expr`, `Claims.pre`, `Claims.post`

**[54–92](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L54-L92)** Keep the nonvalue test, increasing masks and post wand in the one-run specification. The continuation family is unused here. Keep the token-parametric expansion because later linking distinguishes the token from the family used in the conditions. Derive the licence expansion from it.

> `Claims.runOne`, `Claims.licence`, `Claims.family_runOne_spec`, `Claims.licence_spec`

**[93–144](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L93-L144)** State the guard precisely. The outer step admits a physical branch including values or an ambient call. Only the continuation gains the new licence. Plain still admits ambient calls. Keep the expansion for rewriting, relative execution and separate physical and pure introductions.

> `Claims.relative`, `Claims.valid`, `Claims.plain`, `Claims.Consistent`, `Claims.valid_eq`, `Claims.valid_pwp`, `Claims.valid_of_wpPre`, `Claims.valid_of_pure_step`

**[145–173](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L145-L173)** Keep the family argument explicit and the general result with arbitrary hypotheses, then derive the post-preserving version. The self-call lemma is a sharp warning. Even a stuck nonvalue runs against its own token, ruling out that weaker test for validity.

> `Claims.gwp_run`, `Claims.gwp_run_post`, `Claims.pwp_of_claim`

**[174–219](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L174-L219)** The token-to-valid implication, mask weakening and post wand are exactly the inputs to closure. Keep the pointwise and whole-specification conclusions, with plain as the usual elimination theorem. No global persistence assumption is needed.

> `Claims.family_runOne_step`, `Claims.Consistent.licence_step`, `Claims.Consistent.wpStep_relative`, `Claims.Consistent.pwp_close`, `Claims.Consistent.plain`

**[220–269](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L220-L269)** Preserve the generated, single-claim and mapped wrappers. Only the mapped version can introduce an arbitrary mutually dependent family in one invocation. The two pure-step conveniences are common enough to retain. Give the adjacent mapped pure-step version here if clients below the signature need it.

> `Claims.Generated`, `Claims.known`, `Claims.generated_known`, `Claims.known_intro`, `Claims.known_cofix`, `Claims.known_cofix_map`, `Claims.known_intro_pure_step`, `Claims.known_cofix_pure_step`, `Claims.known_plain`

**[270–304](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L270-L304)** Consequence preserves the expression and enlarges the mask. Keep the conversion resource spatial. The pre-update occurs at the new mask and the post-update at the old one. Explain the order and derive a version with pure entailments.

> `Claims.valid_consequence`, `Claims.known_consequence`

**[305–333](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L305-L333)** Separate transport and linking into an optional import. After closing, weakening permits arbitrary target hypotheses. Before closing there are two different call comparisons. Immediate tokens buy validity, subsequent ones buy membership. This distinction is the central safeguard against an unguarded import.

> `Claims.known_gwp_fupdLe`, `Claims.valid_of_fupdLe`

**[334–373](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L334-L373)** Keep the consistent-source theorem for custom tokens and the known-to-known corollary for ordinary clients. The precondition runs backward and the postcondition forward at every generated target. Add an example with a nonempty ambient family to the docstring.

> `Claims.Consistent.valid_fupdLe`, `Claims.known_le_known`


<a id="file-53"></a>

## [ProgramLogic/Knowledge/TotalClaims.lean](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/TotalClaims.lean)

**[1–61](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/TotalClaims.lean#L1-L61)** Good reuse of claim data. A total proof may assume entailments for smaller claims. This is a meta-level assumption on runnable claims, independent of which invariants are opened. Keep introduction and elimination independent of well-foundedness and require it on closing.

> `Claims.total`, `Claims.RunsBelow`, `Claims.tvalid`, `Claims.TConsistent`, `Claims.tvalid_intro`, `Claims.tvalid_elim`, `Claims.TConsistent.total`

**[62–91](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/TotalClaims.lean#L62-L91)** Separate the raw construction from runnable total knowledge in user documentation. A reflexive edge allows coinduction from any resource by applying the below premise to itself. Keep the warning, add that negative test and offer the mapped variant for symmetry with partial claims.

> `Claims.TGenerated`, `Claims.tknown`, `Claims.tknown_total`, `Claims.tknown_intro`, `Claims.tknown_cofix`


<a id="file-54"></a>

## [ProgramLogic/Knowledge/Positions.lean](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Positions.lean)

**[1–60](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Positions.lean#L1-L60)** Useful optional rules. Unfolding a closed plain WP supplies validity at the same family. Introduction requires that at every generated family. Keep lower-bound transport and the explicit sufficient hypotheses for equivalence. Link directly to `PlainNotKnown`.

> `Claims.valid_of_plain`, `Claims.known_of_plain`, `Claims.known_of_fupdLe`, `Claims.plain_known_of_fupdLe`

**[61–83](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Positions.lean#L61-L83)** Negative elimination alone is wand variance. Keep it as a searchable corollary with mixed elimination. The distinctive rule is mixed introduction, which can assume the generated input and must establish validity of the output.

> `Claims.negative_elim`, `Claims.mixed_intro`, `Claims.mixed_elim`


<a id="file-55"></a>

## [Extensions/ProgramLogic/Knowledge/Replacement.lean](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/Knowledge/Replacement.lean)

**[1–52](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/Knowledge/Replacement.lean#L1-L52)** Keep the two simplifications of replacement. The free direction is known to plain. The opposite direction must be paid for on negative occurrences when withdrawing and positive occurrences when depositing. The boxed versions support repeated use in compound predicates.

> `Claims.replaces_known_plain`, `Claims.replaces_plain_known`, `Claims.withdraw_persistent`, `Claims.deposit_persistent`

**[53–83](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/Knowledge/Replacement.lean#L53-L83)** Retain both entailment and empty-polarity shortcuts. Generated variants compare directly to candidate knowledge using its lower bound, so could move to a generic lattice-family transport section with no program dependency.

> `Claims.withdraw`, `Claims.deposit`, `Claims.positive`, `Claims.negative`, `Claims.Generated.positive`, `Claims.Generated.negative`


<a id="file-56"></a>

## [ProgramLogic/Knowledge/AtRank.lean](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/AtRank.lean)

**[1–46](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/AtRank.lean#L1-L46)** Fix the storage wording. Fit at b supports native coding at r when b is the successor of r. At a limit there need be no predecessor and arbitrary decoders need not read native labels. The record usefully separates uniform program data and knowledge-dependent fields.

> `Claims.AtRank`, `Claims.AtRank.mk`, `Claims.AtRank.toProgramRank`, `Claims.AtRank.decBelow`, `Claims.AtRank.fits_pre`, `Claims.AtRank.fits_post`

**[47–69](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/AtRank.lean#L47-L69)** Extract licence preservation from the local proof for other clients. Keep strict positivity and the ambient preservation premise explicit in the overview. Generated fit before known fit is needed for reasoning under coinduction.

> `Claims.AtRank.fits_valid`, `Claims.AtRank.fits_generated`, `Claims.AtRank.fits_known`

**[70–94](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/AtRank.lean#L70-L94)** The same tower argument needs neither an ambient call comparison nor well-foundedness for total fit. Preserve that generality. Well-foundedness enters execution only.

> `Claims.AtRank.fits_tvalid`, `Claims.AtRank.fits_tgenerated`, `Claims.AtRank.fits_tknown`

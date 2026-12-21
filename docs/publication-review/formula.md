# Syntax, interpretation and calls

[Review](README.md) · [Index](index.md) · Names below are grouped by source location.

This layer has two audiences. A semantics author provides operations, child positions, an algebra or validity and its preservation evidence. A client needs a code with a stable identity and an equation for its meaning. Keep raw syntax available for authors. Give clients named constructors with visible reduction equations and one explicit way to select an ambiguous slot. Test those constructors for [identity as well as meaning](evidence.md#one-proposition-two-tags).

<a id="file-57"></a>

## [Model/Formula/Syntax.lean](../../no-step-index/NoStepIndex/Model/Formula/Syntax.lean)

**[1–59](../../no-step-index/NoStepIndex/Model/Formula/Syntax.lean#L1-L59)** Keep carrier-dependent positions, distinct assertion and ask signatures, and native leaves. An ask indexes knowledge by syntax including children. A node computes on both children and their meanings. The small slot universe is a real size restriction worth stating. Remove the Limits import if only its ancestors supply names.

> `Formula.Fragment`, `Formula.Fragment.mk`, `Formula.Fragment.Op`, `Formula.Fragment.Pos`, `Formula.Signature`, `Formula.Signature.mk`, `Formula.Signature.Slot`, `Formula.Signature.part`, `Formula.Form`, `Formula.Form.native`, `Formula.Form.ask`, `Formula.Form.node`, `Formula.Args`, `Formula.Args.mk`, `Formula.Args.op`, `Formula.Args.kids`, `Formula.Claim`

**[60–107](../../no-step-index/NoStepIndex/Model/Formula/Syntax.lean#L60-L107)** Membership selects a slot. Preserve the explicit injection, coercion, slot equation, same-slot injectivity and different-slot separation. Distinct fragments are sufficient only with a slot argument. Keep native discrimination because later semantic equality cannot replace it.

> `Formula.FragmentIn`, `Formula.FragmentIn.mk`, `Formula.FragmentIn.slot`, `Formula.FragmentIn.eq_part`, `Formula.Form.put`, `Formula.Form.native_ne_put`, `Formula.Claim.inject`, `Formula.instCoeOutArgsFormClaimOfFragmentIn`, `Formula.Claim.fst_inject`, `Formula.Claim.inject_injective`, `Formula.Claim.inject_ne`

**[108–129](../../no-step-index/NoStepIndex/Model/Formula/Syntax.lean#L108-L129)** The ask conversion, restriction precomposition and native instance are the right narrow syntax API. Split syntax here so clients can define fragments without importing the invariant model.

> `Formula.Form.ofClaim`, `Formula.restrictLocal`, `Formula.Form.nativeLabel`

**[130–182](../../no-step-index/NoStepIndex/Model/Formula/Syntax.lean#L130-L182)** Algebra fit is conditional on all child meanings fitting. Access to raw children enables handles. The rest field is total even at the ignored rank and has obligations there. Document the convenience of total functions for building successive levels and keep the reducible level aliases.

> `Formula.Algebra`, `Formula.Algebra.mk`, `Formula.Algebra.eval`, `Formula.Algebra.fits`, `Formula.Level`, `Formula.Level.mk`, `Formula.Level.algebra`, `Formula.Level.rest`, `Formula.Level.fits_rest`, `Formula.Level.rest_native`, `Formula.Level.Fm`, `Formula.Level.Claim`, `Formula.Level.Know`, `Formula.Level.PredK`, `Formula.Level.Local`

**[183–219](../../no-step-index/NoStepIndex/Model/Formula/Syntax.lean#L183-L219)** The cases of evaluation explain the induction exactly. Ask ignores the induction hypotheses. Node needs every one. Expose the dispatch equation in place of requiring clients to reason about transports of dependent positions.

> `Formula.Level.eval`, `Formula.Level.eval_ofClaim`, `Formula.Level.fits_eval`, `Formula.AlgebraIn`, `Formula.AlgebraIn.mk`, `Formula.AlgebraIn.agrees`, `Formula.Level.reduce`

**[220–266](../../no-step-index/NoStepIndex/Model/Formula/Syntax.lean#L220-L266)** Keep the equality split, stratification and native law. Reading native labels is unconditional even for knowledge that fails fit. The bound is deliberately the successor, separating the label rank from the update threshold.

> `Formula.Level.interp`, `Formula.Level.interp_self`, `Formula.Level.interp_of_ne`, `Formula.Level.stratified`, `Formula.Level.interp_native`, `Formula.Level.interp_readsNative`, `Formula.Level.dec`, `Formula.Level.bound`, `Formula.Level.fupdAt`

**[267–294](../../no-step-index/NoStepIndex/Model/Formula/Syntax.lean#L267-L294)** The default is a conservative initial assignment for other ranks. Document explicitly that no other rank's compound formulas acquire their intended local semantics through this constructor.

> `Formula.defaultRest`, `Formula.fits_defaultRest`, `Formula.Level.ground`


<a id="file-58"></a>

## [Model/Formula/Theory.lean](../../no-step-index/NoStepIndex/Model/Formula/Theory.lean)

**[1–52](../../no-step-index/NoStepIndex/Model/Formula/Theory.lean#L1-L52)** Keep validity local with the slot embedding supplied as data and global knowledge available. The argument is an arbitrary function in the type. Only dispatch supplies an injection. The simultaneous construction permits cross-slot dependencies without asserting independence.

> `Formula.Validity`, `Formula.Validity.mk`, `Formula.Validity.valid`, `Formula.Theory`, `Formula.Theory.mk`, `Formula.Theory.validity`, `Formula.Theory.valid`, `Formula.Theory.Generated`, `Formula.Theory.known`

**[53–89](../../no-step-index/NoStepIndex/Model/Formula/Theory.lean#L53-L89)** Equality of installed validity is a clear contract. Keep the local equation to hide casts. The generation, true, lower-bound and consistency rules make explicit which side of validity is available at an arbitrary generated family.

> `Formula.ValidityIn`, `Formula.ValidityIn.mk`, `Formula.ValidityIn.agrees`, `Formula.Theory.valid_inject`, `Formula.Theory.generated_known`, `Formula.Theory.generated_true`, `Formula.Theory.Generated.known_le`, `Formula.Theory.Generated.known_le_valid`, `Formula.Theory.known_consistent`

**[90–108](../../no-step-index/NoStepIndex/Model/Formula/Theory.lean#L90-L108)** Keep cross-slot mapped coinduction as primary, plus single-claim and mixed forms. The latter proof is shared with Positions and belongs in `BIKnowledge` with a here-specialized forwarding lemma.

> `Formula.Theory.known_cofix_map`, `Formula.Theory.known_intro`, `Formula.Theory.known_cofix`, `Formula.Theory.mixed_intro`

**[109–144](../../no-step-index/NoStepIndex/Model/Formula/Theory.lean#L109-L144)** Local wrappers justify their number by removing transports and the global case split. Distinguish elimination at known from the stronger usable statement at every generated family in the docs.

> `Formula.Theory.known_inject_cofix_map`, `Formula.Theory.known_inject_intro`, `Formula.Theory.known_inject_cofix`, `Formula.Theory.known_inject_elim`, `Formula.Theory.Generated.known_inject_le_valid`

**[145–178](../../no-step-index/NoStepIndex/Model/Formula/Theory.lean#L145-L178)** Keep fit preservation optional and tied to the installed embedding. Generated and canonical fit then supply stratification for inference. Requiring this on every theory would exclude legitimate non-storage uses.

> `Formula.Validity.PreservesFits`, `Formula.Theory.PreservesFits`, `Formula.Theory.PreservesFits.mk`, `Formula.Theory.PreservesFits.validity_preservesFits`, `Formula.Theory.fits_valid`, `Formula.Theory.fits_generated`, `Formula.Theory.fits_known`, `Formula.Theory.interp_known_stratified`


<a id="file-59"></a>

## [Model/Formula/Single.lean](../../no-step-index/NoStepIndex/Model/Formula/Single.lean)

**[1–71](../../no-step-index/NoStepIndex/Model/Formula/Single.lean#L1-L71)** Retain the single-slot builder, but keep projection and the inverse laws under subsingleton plus membership as written. These laws work for any such presentation and support arbitrary `Sort`-valued families.

> `Formula.Signature.single`, `Formula.FragmentIn.single`, `Formula.Claim.project`, `Formula.Claim.project_inject`, `Formula.Claim.inject_project`, `Formula.extendLocal`, `Formula.extendLocal_inject`, `Formula.restrictLocal_extendLocal`, `Formula.extendLocal_restrictLocal`

**[72–113](../../no-step-index/NoStepIndex/Model/Formula/Single.lean#L72-L113)** Keep both directions of generation and the exact equality via reindexing. General restriction to a fragment among several does not have this inverse. Point to the obstruction of dependencies outside the fragment.

> `Formula.Validity.onLocal`, `Formula.Theory.restrictLocal_valid`, `Formula.Theory.generated_restrictLocal`, `Formula.Theory.generated_extendLocal`, `Formula.Theory.restrictLocal_known`


<a id="file-60"></a>

## [Model/Formula/Sum.lean](../../no-step-index/NoStepIndex/Model/Formula/Sum.lean)

**[1–47](../../no-step-index/NoStepIndex/Model/Formula/Sum.lean#L1-L47)** Keep the sum head visible to search. The right bias on duplicate fragments depends on instance order. Give the intended default an explicit priority or require distinct slots in the convenience interface. Test an explicitly selected left copy and a default right copy.

> `Formula.Signature.sum`, `Formula.«term_⊕ₛ_»`, `Formula.FragmentIn.left`, `Formula.FragmentIn.right`, `Formula.Signature.none`

**[48–100](../../no-step-index/NoStepIndex/Model/Formula/Sum.lean#L48-L100)** Keep families over parts parameterized by the whole signature so recursive children can cross components. The single, empty and sum builders plus membership propagation remove transports for clients. The ground instance is the useful endpoint.

> `Formula.Algebras`, `Formula.Algebras.sum`, `Formula.Algebras.single`, `Formula.Algebras.none`, `Formula.AlgebraOf`, `Formula.AlgebraOf.mk`, `Formula.AlgebraOf.agrees`, `Formula.AlgebraOf.single`, `Formula.AlgebraOf.left`, `Formula.AlgebraOf.right`, `Formula.Level.ground_algebraIn`

**[101–149](../../no-step-index/NoStepIndex/Model/Formula/Sum.lean#L101-L149)** The parallel validity machinery has the same shape. Consider one internal dependent family combinator if it preserves definitional reduction for both. Keep the named projections to a theory with its membership proof.

> `Formula.Validities`, `Formula.Validities.sum`, `Formula.Validities.single`, `Formula.Validities.none`, `Formula.Validities.theory`, `Formula.ValidityOf`, `Formula.ValidityOf.mk`, `Formula.ValidityOf.agrees`, `Formula.ValidityOf.single`, `Formula.ValidityOf.left`, `Formula.ValidityOf.right`, `Formula.Validities.theory_validityIn`

**[150–183](../../no-step-index/NoStepIndex/Model/Formula/Sum.lean#L150-L183)** “Every injection” here quantifies over all functions, including constant ones. This sufficient condition buys compositional search but is stronger than necessary. Retain the exact installed-map API from Theory as an alternative and document the distinction.

> `Formula.Validity.PreservesFitsAll`, `Formula.Validity.PreservesFitsAll.mk`, `Formula.Validity.PreservesFitsAll.preservesFits`, `Formula.Validities.PreservesFitsAll`, `Formula.Validities.PreservesFitsAll.mk`, `Formula.Validities.PreservesFitsAll.validity_preservesFitsAll`, `Formula.Validities.PreservesFitsAll.single`, `Formula.Validities.PreservesFitsAll.none`, `Formula.Validities.PreservesFitsAll.sum`, `Formula.Validities.theory_preservesFits`

**[184–252](../../no-step-index/NoStepIndex/Model/Formula/Sum.lean#L184-L252)** These empty classes direct inference. They assert no uniqueness. Keep both inferred and explicit assembly. Document which parameters may be inferred, especially why an ambient call specification can require manual construction.

> `Formula.AlgebraFor`, `Formula.AlgebraFor.mk`, `Formula.AlgebrasFor`, `Formula.AlgebrasFor.mk`, `Formula.AlgebrasFor.single`, `Formula.AlgebrasFor.none`, `Formula.AlgebrasFor.sum`, `Formula.ValidityFor`, `Formula.ValidityFor.mk`, `Formula.ValiditiesFor`, `Formula.ValiditiesFor.mk`, `Formula.ValiditiesFor.single`, `Formula.ValiditiesFor.none`, `Formula.ValiditiesFor.sum`, `Formula.Level.declared`, `Formula.Theory.declared`


<a id="file-61"></a>

## [Model/Formula/Code.lean](../../no-step-index/NoStepIndex/Model/Formula/Code.lean)

**[1–35](../../no-step-index/NoStepIndex/Model/Formula/Code.lean#L1-L35)** Keep the redundant predicate field. Its all-knowledge equation is what permits computationally convenient presentations without weakening the semantics. Narrow “each meaning unfolds” for opaque user predicates and raw formulas.

> `Formula.Code`, `Formula.Code.mk`, `Formula.Code.form`, `Formula.Code.pred`, `Formula.Code.read`

**[36–83](../../no-step-index/NoStepIndex/Model/Formula/Code.lean#L36-L83)** Keep the total raw wrapper and the stronger native fit premise. An ask packages child forms without evaluating them. A node evaluates the children and uses congruence pointwise. The final re-presentation changes no form. Explain that semantic equivalence alone cannot identify tags.

> `Formula.Code.ofForm`, `Formula.Code.native`, `Formula.Code.ofClaim`, `Formula.Code.ask`, `Formula.Code.node`, `Formula.Code.stated`


<a id="file-62"></a>

## [Model/Formula/Connectives.lean](../../no-step-index/NoStepIndex/Model/Formula/Connectives.lean)

**[1–67](../../no-step-index/NoStepIndex/Model/Formula/Connectives.lean#L1-L67)** Retain the universe-polymorphic two-way type and exact arities. Arbitrary decoding supports quantification over the carrier. List missing primitives, including additive conjunction, so clients know what can require an extra fragment.

> `Formula.Side`, `Formula.Side.left`, `Formula.Side.right`, `Formula.Connective`, `Formula.Connective.pure`, `Formula.Connective.sep`, `Formula.Connective.wand`, `Formula.Connective.or`, `Formula.Connective.box`, `Formula.Connective.forall`, `Formula.Connective.exists`, `Formula.Connective.Pos`, `Formula.connectives`

**[68–103](../../no-step-index/NoStepIndex/Model/Formula/Connectives.lean#L68-L103)** Keep the algebra and the case-by-case fit proof adjacent. The level determines one default type-code family by instance search. A level with several connective fragments requires an explicit selection convention.

> `Formula.connectivesAlgebra`, `Formula.Connectives`, `Formula.Connectives.mk`, `Formula.Connectives.toFragmentIn`, `Formula.Connectives.installed`, `Formula.connectives_algebraFor`

**[104–159](../../no-step-index/NoStepIndex/Model/Formula/Connectives.lean#L104-L159)** The seven wrappers earn their place by exposing BI heads definitionally. Keep the finite list fold derived with a native `emp` terminator and the induction that restates its meaning. Its precise choice of terminator matters for syntactic equality.

> `Formula.Code.pure`, `Formula.Code.sep`, `Formula.Code.wand`, `Formula.Code.or`, `Formula.Code.box`, `Formula.Code.forall`, `Formula.Code.exists`, `Formula.Code.bigSepL`


<a id="file-63"></a>

## [Model/Formula/Binders.lean](../../no-step-index/NoStepIndex/Model/Formula/Binders.lean)

**[1–57](../../no-step-index/NoStepIndex/Model/Formula/Binders.lean#L1-L57)** Keep open type operations independent from assertion algebras. Data, types of data, carrier, arrows, lists and application illustrate why a single lower universe would be too restrictive. No functorial behavior of added operations is assumed.

> `Formula.TyOps`, `Formula.TyOps.mk`, `Formula.TyOps.Op`, `Formula.TyOps.Pos`, `Formula.TyOps.act`, `Formula.TyOps.none`, `Formula.Ty`, `Formula.Ty.data`, `Formula.Ty.types`, `Formula.Ty.carrier`, `Formula.Ty.arr`, `Formula.Ty.list`, `Formula.Ty.app`, `Formula.Ty.El`

**[58–106](../../no-step-index/NoStepIndex/Model/Formula/Binders.lean#L58-L106)** The double lift is justified by the two universe boundaries. Keep the extensional lemmas private and the composed projections stable for instance search. Include an explicit-universe usage in documentation for both quantifiers.

> `Formula.exists_uLift`, `Formula.forall_uLift`, `Formula.Code.existsData`, `Formula.Code.forallData`


<a id="file-64"></a>

## [Model/Formula/Invariants.lean](../../no-step-index/NoStepIndex/Model/Formula/Invariants.lean)

**[1–51](../../no-step-index/NoStepIndex/Model/Formula/Invariants.lean#L1-L51)** Keep the formula-level allocation, self-allocation and accessor bundle as the direct use of the decoder equation. Fit of knowledge is unnecessary for these rules. Add allocation while open for parity with the underlying library if that idiom is supported.

> `Formula.Level.inv_acc`, `Formula.Level.inv_alloc_self`, `Formula.Level.inv_alloc`

**[52–91](../../no-step-index/NoStepIndex/Model/Formula/Invariants.lean#L52-L91)** Sealing keeps inference keyed on handles. Preserve the visible equation, persistence, successor estimate, three predicate-facing wrappers and native compatibility. Handle equality is about tags. Place the warning against semantic rewriting at the accessor.

> `Formula.Code.handle`, `Formula.Code.handle_eq`, `Formula.Code.handle_persistent`, `HasRank.handle`, `Formula.Code.handle_acc`, `Formula.Code.handle_alloc`, `Formula.Code.handle_alloc_self`, `Formula.Code.native_handle`

**[92–126](../../no-step-index/NoStepIndex/Model/Formula/Invariants.lean#L92-L126)** The single-child fragment is the motivating intensional algebra. Ignoring the child's meaning gives independence from knowledge and trivial fit from the handle rule. Keep it separate from built-in connectives.

> `Formula.handles`, `Formula.handlesAlgebra`, `Formula.Handles`, `Formula.handles_algebraFor`, `Formula.Code.inv`


<a id="file-65"></a>

## [Model/Formula/Meaning.lean](../../no-step-index/NoStepIndex/Model/Formula/Meaning.lean)

**[1–79](../../no-step-index/NoStepIndex/Model/Formula/Meaning.lean#L1-L79)** Keep the ranked coercion and low-priority projection fallback. The specialized native, coerced, claim, handle and conditional cases preserve readable goals, especially across aliases. This module mostly serves elaboration and can sit beside code notation.

> `Formula.Code.ofProp`, `Formula.Code.coeDep_ofProp`, `Formula.Code.Means`, `Formula.Code.Means.mk`, `Formula.Code.Means.pred_eq`, `Formula.Code.Means.pred`, `Formula.Code.Means.native`, `Formula.Code.Means.ofProp`, `Formula.Code.Means.ofClaim`, `Formula.Code.Means.inv`, `Formula.Code.Means.ite`, `Formula.Code.Means.dite`

**[80–139](../../no-step-index/NoStepIndex/Model/Formula/Meaning.lean#L80-L139)** Retain structural computation through each connective, both binder families and the list fold. Include a test which observes the displayed predicate, since truth of the fallback equation alone does not test computation.

> `Formula.Code.Means.pure`, `Formula.Code.Means.sep`, `Formula.Code.Means.wand`, `Formula.Code.Means.or`, `Formula.Code.Means.box`, `Formula.Code.Means.forall`, `Formula.Code.Means.exists`, `Formula.Code.Means.bigSepL`, `Formula.Code.Means.existsData`, `Formula.Code.Means.forallData`

**[140–177](../../no-step-index/NoStepIndex/Model/Formula/Meaning.lean#L140-L177)** Correct the assertion that a rank outside the bound precludes native encoding. An inferred upper bound can overestimate. A native encoding needs actual fit. Also document the opposite preferences of proposition coercion and direct `HasCode` search. Even for a pure assertion these can give provably distinct formulas with equal readings. See the tested witness in the evidence chapter.

> `Formula.HasCode`, `Formula.HasCode.mk`, `Formula.HasCode.code`, `Formula.HasCode.pred_eq`, `Formula.Code.ofHasCode`, `Formula.Code.Means.ofHasCode`, `Formula.Code.coeDep_ofHasCode`

**[178–219](../../no-step-index/NoStepIndex/Model/Formula/Meaning.lean#L178-L219)** Keep the rank fallback, handle and structural instances. The persistent-side condition is what justifies compiling additive conjunction to separating conjunction. Make explicit that structural search supplies a witness and no canonical normal form. Use one named code throughout any API exposing its tag.

> `Formula.HasCode.ofRank`, `Formula.HasCode.handle`, `Formula.HasCode.pure`, `Formula.HasCode.sep`, `Formula.HasCode.and`, `Formula.HasCode.or`, `Formula.HasCode.wand`, `Formula.HasCode.box`, `Formula.HasCode.bigSepL`

**[220–240](../../no-step-index/NoStepIndex/Model/Formula/Meaning.lean#L220-L240)** These instances handle data quantifiers with the same universe conditions as Binders. Keep explicit codes available for quantification at the carrier itself.

> `Formula.HasCode.exists`, `Formula.HasCode.forall`


<a id="file-66"></a>

## [ProofMode/CodeNotation.lean](../../no-step-index/NoStepIndex/ProofMode/CodeNotation.lean)

**[1–59](../../no-step-index/NoStepIndex/ProofMode/CodeNotation.lean#L1-L59)** Keep the grammar table as user documentation. Add a column for the tag chosen by structured syntax versus an escaped proposition. The leaf comment misses the `HasCode` fallback. Mark internal syntaxes as implementation details.

> `Formula.codeNotation`, `Formula.Code.codeLeaf`, `Formula.Code.codeProp`, `Formula.Code.codeExists`, `Formula.Code.codeForall`, `Formula.Code.codeRank`

**[60–102](../../no-step-index/NoStepIndex/ProofMode/CodeNotation.lean#L60-L102)** Normalizing explicit binders and folding from the right preserves scopes. The parser field offsets are version sensitive. Test unnamed, grouped and dependent binders and the reported location of implicit-binder rejection.

> `Formula.Code.binderVar`, `Formula.Code.explicitBinderList`, `Formula.Code.forallBinderList`, `Formula.Code.nestBinders`

**[103–159](../../no-step-index/NoStepIndex/ProofMode/CodeNotation.lean#L103-L159)** Macro priority puts structured forms before generic leaves. Keep unsupported BI forms on a separate diagnostic path. The accepted list and the printer's recognition predicate are parallel specifications. Generate or cross-test them together.

**[160–218](../../no-step-index/NoStepIndex/ProofMode/CodeNotation.lean#L160-L218)** Centralize expected arities and argument selection for levels and propositions. Postponing rank obligations is justified by term inference. Avoid solving the same rank problem twice for fully known terms. Protect speculative state restoration on exceptions too.

> `Formula.Code.levelOf?`, `Formula.Code.levelType`, `Formula.Code.propTypeOf`, `Formula.Code.mkNative`, `Formula.Code.rankInBound`, `Formula.Code.ofHasCode?`

**[219–284](../../no-step-index/NoStepIndex/ProofMode/CodeNotation.lean#L219-L284)** The order of rank, `HasCode` and postponement is observable in tag identity. Document how an annotation can affect it. Preserve the useful expected-type and connective errors. The broad catch around speculative elaboration can discard the better diagnostic.

> `Formula.Code.elabPropLeaf`, `Formula.Code.expectedLevel`, `Formula.Code.elabLeaf`, `Formula.Code.elabProp`

**[285–317](../../no-step-index/NoStepIndex/ProofMode/CodeNotation.lean#L285-L317)** Failure to elaborate an annotation as a type need not mean it is a type code. On two failures report both errors. Retain the shared binder elaborator.

> `Formula.Code.isTypeCode`, `Formula.Code.elabBinder`, `Formula.Code.elabExists`, `Formula.Code.elabForall`

**[318–365](../../no-step-index/NoStepIndex/ProofMode/CodeNotation.lean#L318-L365)** Distinguish unknown ranks from failed search and actual nonmembership. Check the Boolean result of unification before returning success. The synthetic sorry terms are in elaborator error recovery and do not occur as axioms in the checked results. Test this path with error recovery disabled too.

> `Formula.Code.refusal`, `Formula.Code.elabRank`

**[366–443](../../no-step-index/NoStepIndex/ProofMode/CodeNotation.lean#L366-L443)** Keep explicit escapes to prevent a native leaf from re-parsing structurally. The option guards and constructor-specific printers are useful. Prefer a shared checked arity helper to literal offsets in every printer.

> `Formula.Code.isCodeForm`, `Formula.Code.unpackCode`, `Formula.Code.delabArg`, `Formula.Code.whenNotation`, `Formula.Code.delabSep`, `Formula.Code.delabWand`, `Formula.Code.delabOr`, `Formula.Code.delabBox`, `Formula.Code.delabPure`

**[444–485](../../no-step-index/NoStepIndex/ProofMode/CodeNotation.lean#L444-L485)** **Reproducible loss of information.** The data binder printer drops the type even when the body ignores the binder. `Nat` and `Bool` examples print alike and the pasted definition fails. Print at least unused binder types and offer an always-typed mode. The type-code binder retains its annotation.

> `Formula.Code.delabDataBinder`, `Formula.Code.delabExistsData`, `Formula.Code.delabForallData`, `Formula.Code.delabTypeCodeBinder`, `Formula.Code.delabExists`, `Formula.Code.delabForall`

**[486–513](../../no-step-index/NoStepIndex/ProofMode/CodeNotation.lean#L486-L513)** Keep the lambda and code-type guards, especially on global ite. Add matching dependent-conditional coverage. Test re-elaboration as a definition, since a successful check command can leave unresolved holes.

> `Formula.Code.delabBigSepL`, `Formula.Code.delabIte`


<a id="file-67"></a>

## [ProofMode/Codes.lean](../../no-step-index/NoStepIndex/ProofMode/Codes.lean)

**[1–50](../../no-step-index/NoStepIndex/ProofMode/Codes.lean#L1-L50)** Keep the namespace selector and accessor implementation here. The goal supplies the knowledge and mask, while the handle supplies the code. Explain the local synthesis-order override with that flow and pin a failed search on a mismatched level.

> `Formula.intoInv_handle`, `Formula.intoAcc_handle`


<a id="file-68"></a>

## [Extensions/Model/Formula/Replacement.lean](../../no-step-index/NoStepIndex/Extensions/Model/Formula/Replacement.lean)

**[1–64](../../no-step-index/NoStepIndex/Extensions/Model/Formula/Replacement.lean#L1-L64)** The dependent slot update and its two equations work over arbitrary outputs. Keep the case lemma to centralize the transport. Its second disjunct promises unchanged value only, sufficient even if a local update happens to be equal.

> `Formula.replaceLocal`, `Formula.replaceLocal_inject`, `Formula.replaceLocal_of_ne`, `Formula.replaceLocal_cases`

**[65–84](../../no-step-index/NoStepIndex/Extensions/Model/Formula/Replacement.lean#L65-L84)** Keep image polarity and both injection equivalences. The claim rule is generic BI. Its dependency is injectivity for reflection of polarities, unnecessary for just the forward direction.

> `Polarity.inject`, `Polarity.inject_pos`, `Polarity.inject_neg`, `Moves.claim_inject`

**[85–130](../../no-step-index/NoStepIndex/Extensions/Model/Formula/Replacement.lean#L85-L130)** Generalize the three replacement laws to arbitrary BI and carrier. Their proofs use only the slot equations, variance and ordinary BI rules. Keep both directions and the internalized equivalence for persistent hypotheses.

> `Polarity.replaces_replaceLocal`, `Moves.to_replaceLocal`, `Moves.of_replaceLocal`

**[131–148](../../no-step-index/NoStepIndex/Extensions/Model/Formula/Replacement.lean#L131-L148)** Factor common generated-family polarity consequences with the claims version. Retain searchable aliases on each API.

> `Formula.Theory.Generated.positive`, `Formula.Theory.Generated.negative`


<a id="file-69"></a>

## [Extensions/Model/Formula/Above.lean](../../no-step-index/NoStepIndex/Extensions/Model/Formula/Above.lean)

**[1–55](../../no-step-index/NoStepIndex/Extensions/Model/Formula/Above.lean#L1-L55)** Keep strict rank increase and equivalence at all lower labels. The ask witness derives lower fit. Formula fit at the new rank and one-way update weakening are the two important applications. Add composition across three levels.

> `Formula.Level.Above`, `Formula.Level.Above.mk`, `Formula.Level.Above.lt`, `Formula.Level.Above.rest_equiv`, `Formula.Level.Above.fitsAll`, `Formula.Level.Above.fits_eval`, `Formula.Level.Above.fupdLe`

**[56–96](../../no-step-index/NoStepIndex/Extensions/Model/Formula/Above.lean#L56-L96)** The builder alone does not require a higher rank. Only its certification does. Clarify that `defaultRest` covers the gap and above, with the whole prefix through r copied. Preserve the two computation laws and instance transport.

> `Formula.Level.above`, `Formula.Level.above_rest_of_lt`, `Formula.Level.above_rest_of_not_lt`, `Formula.Level.above_above`, `Formula.Level.above_algebraIn`

**[97–115](../../no-step-index/NoStepIndex/Extensions/Model/Formula/Above.lean#L97-L115)** Keep the canonical wrapper. Fit preservation of the lower theory is sufficient. No target theory or ambient library is needed.

> `Formula.Theory.above`, `Formula.Theory.above_above`


<a id="file-70"></a>

## [Model/Formula/Updates.lean](../../no-step-index/NoStepIndex/Model/Formula/Updates.lean)

**[1–61](../../no-step-index/NoStepIndex/Model/Formula/Updates.lean#L1-L61)** A pair of masks and exactly one formula is minimal data for the claim. The raw and code-level builders preserve its syntax. It belongs in asks because the decoder varies with knowledge.

> `Formula.UpdateOp`, `Formula.UpdateOp.mk`, `Formula.UpdateOp.initial`, `Formula.UpdateOp.final`, `Formula.updates`, `Formula.storedUpdateClaim`, `Formula.Code.storedUpdateClaim`, `Formula.Code.storedUpdate`

**[62–86](../../no-step-index/NoStepIndex/Model/Formula/Updates.lean#L62-L86)** Keep fit for arbitrary installation maps. The map is ignored here. Positivity of the successor and stratification discharge the only extra obligations. Good example of a validity inferable from the level alone.

> `Formula.updatesValidity`, `Formula.updatesValidity_preservesFits`, `Formula.updatesValidity_preservesFitsAll`, `Formula.updates_validityFor`, `Formula.Updates`

**[87–126](../../no-step-index/NoStepIndex/Model/Formula/Updates.lean#L87-L126)** Retain both elimination forms, the same-mask injection of known claims and the generated-family introduction. Emphasize that the input to generated elimination is still canonical knowledge of the update. Link `UpdateLimit` at this rule.

> `Formula.Theory.valid_storedUpdate`, `Formula.Theory.storedUpdate_intro`, `Formula.Theory.storedUpdate_elim`, `Formula.Theory.storedUpdate_of_known`, `Formula.Theory.Generated.storedUpdate_le_valid`


<a id="file-71"></a>

## [ProgramLogic/Formula/WeakestPre.lean](../../no-step-index/NoStepIndex/ProgramLogic/Formula/WeakestPre.lean)

**[1–48](../../no-step-index/NoStepIndex/ProgramLogic/Formula/WeakestPre.lean#L1-L48)** These abbreviations package bound and decoder while leaving hypotheses exposed. Explain the small language and ordinal specialization before extending the formula model with them.

> `Formula.Level.gwpAt`, `Formula.Level.twpAt`

**[49–82](../../no-step-index/NoStepIndex/ProgramLogic/Formula/WeakestPre.lean#L49-L82)** Keep the dependent shape for input and value-indexed results. Freezing separates global interpretation from tokens that authorize the local execution. State the two knowledge arguments explicitly in the guide. The program bound may be strictly smaller and is raised just once.

> `Formula.CallPos`, `Formula.CallPos.pre`, `Formula.CallPos.post`, `Formula.Level.claimsAt`, `Formula.Level.claimsAt_atRank`


<a id="file-72"></a>

## [ProgramLogic/Formula/Calls.lean](../../no-step-index/NoStepIndex/ProgramLogic/Formula/Calls.lean)

**[1–81](../../no-step-index/NoStepIndex/ProgramLogic/Formula/Calls.lean#L1-L81)** Retain one operation containing mask and expression, with the precondition and all posts in child positions. General raw projections simplify reuse over arbitrary outputs. Move the common position and projection logic shared with total calls to one place if reduction is preserved.

> `Formula.CallOp`, `Formula.CallOp.mk`, `Formula.CallOp.mask`, `Formula.CallOp.expr`, `Formula.calls`, `Formula.tripleClaim`, `Formula.callMask`, `Formula.callExpr`, `Formula.callPre`, `Formula.callPost`

**[82–125](../../no-step-index/NoStepIndex/ProgramLogic/Formula/Calls.lean#L82-L125)** Keep code triples, the ask and the four evaluation equations. Document that the short claim uses native `True`. A triple with structured code(`True`) can have a different index even though it executes with the same precondition.

> `Formula.Code.tripleClaim`, `Formula.Code.callClaim`, `Formula.Code.eval_callPre_tripleClaim`, `Formula.Code.eval_callPost_tripleClaim`, `Formula.Code.eval_callPre_callClaim`, `Formula.Code.eval_callPost_callClaim`, `Formula.Code.call`

**[126–183](../../no-step-index/NoStepIndex/ProgramLogic/Formula/Calls.lean#L126-L183)** Keep the frozen family separate from its selected licence. The comparison through arbitrary tokens does the real work of translating indexed triples with mask and post weakening. The relative corollary is useful at introduction.

> `Formula.callsClaims`, `Formula.callsLicence`, `Formula.callsRelative`, `Formula.triples_le_family_runOne`, `Formula.triples_le_callsRelative`

**[184–225](../../no-step-index/NoStepIndex/ProgramLogic/Formula/Calls.lean#L184-L225)** Dispatch threads the embedding through tokens only. Keep the installation class with explicit instance recipe because language inference needs input. Document that choosing the ambient calls via output parameters presumes a distinguished installation. Fit uses every function and the ambient preservation hypothesis.

> `Formula.callsValidity`, `Formula.Calls`, `Formula.Calls.mk`, `Formula.Calls.installed`, `Formula.callsValidity_preservesFits`, `Formula.callsValidity_preservesFitsAll`

**[226–278](../../no-step-index/NoStepIndex/ProgramLogic/Formula/Calls.lean#L226-L278)** The at-knowledge and known wrappers deliberately fix both hypotheses to empty. Preserve the triple and post-only expansions, which transfer the semantic reading without rewriting the claim index.

> `Formula.Theory.wpAt`, `Formula.Theory.wp`, `Formula.Theory.plainAt`, `Formula.Theory.plain`, `Formula.Theory.plainAt_tripleClaim`, `Formula.Theory.plain_tripleClaim`, `Formula.Theory.plainAt_callClaim`, `Formula.Theory.plain_callClaim`

**[279–332](../../no-step-index/NoStepIndex/ProgramLogic/Formula/Calls.lean#L279-L332)** Keep the distinction between known tokens and conditions evaluated at a generated family. The explicit construction lemmas and triples comparison are useful to providers. Only the token comparison requires generation. Group these with linking.

> `Formula.Theory.knownRuns`, `Formula.Theory.knownRuns_spec_of_known_triple`, `Formula.Theory.knownRuns_spec_of_known`, `Formula.Theory.triples_le_knownRuns`, `Formula.Theory.Generated.knownRuns_le_callsLicence`

**[333–391](../../no-step-index/NoStepIndex/ProgramLogic/Formula/Calls.lean#L333-L391)** Preserve the short proof from local dispatch to consistency and plain execution. It uses a restriction of one simultaneous knowledge. Keep the equality adapter for promotion, triple and short executions, continuations and whole-WP closure.

> `Formula.Theory.valid_call`, `Formula.Theory.callsClaims_consistent`, `Formula.Theory.known_plain`, `Formula.Theory.known_plain_of_eq`, `Formula.Theory.known_wp_triple`, `Formula.Theory.known_wp`, `Formula.Theory.known_wp_wand_triple`, `Formula.Theory.known_wp_wand`, `Formula.Theory.wp_close`

**[392–456](../../no-step-index/NoStepIndex/ProgramLogic/Formula/Calls.lean#L392-L456)** Split the introduction API into plain, after physical progress, and after progress with recursive resources. Each code-level rule reduces to the triple using a true antecedent. Provide a compact choice table. Retain the validity rules since they are useful when introducing mixed families.

> `Formula.Theory.valid_of_wp_triple`, `Formula.Theory.valid_of_wp`, `Formula.Theory.valid_of_pure_step_triple`, `Formula.Theory.valid_of_pure_step`, `Formula.Theory.known_of_wp_triple`, `Formula.Theory.known_of_wp`, `Formula.Theory.known_intro_pure_step_triple`, `Formula.Theory.known_intro_pure_step`, `Formula.Theory.known_cofix_pure_step_triple`, `Formula.Theory.known_cofix_pure_step`

**[457–515](../../no-step-index/NoStepIndex/ProgramLogic/Formula/Calls.lean#L457-L515)** Move the guarded import and both pairs of derived introductions next to known runs. The first use of the call comparison spends known-to-valid. Subsequent uses only need known-to-member. Replacing the former by generated tokens would accept a stuck self-call.

> `Formula.Theory.Generated.valid_of_fupdLe`, `Formula.Theory.known_of_fupdLe_triple`, `Formula.Theory.known_of_fupdLe`, `Formula.Theory.known_of_knownRuns_triple`, `Formula.Theory.known_of_knownRuns`

**[516–575](../../no-step-index/NoStepIndex/ProgramLogic/Formula/Calls.lean#L516-L575)** Consequence is correctly expressed at all generated families with two update masks. Keep the short rule for clients who only change the post. Retain the target-world execution rules with both coinduction parameters. The mixed elimination rule belongs beside its introduction.

> `Formula.Theory.known_consequence_triple`, `Formula.Theory.known_consequence`, `Formula.Theory.known_gwp_fupdLe_triple`, `Formula.Theory.known_gwp_fupdLe`, `Formula.Theory.mixed_elim`

**[576–641](../../no-step-index/NoStepIndex/ProgramLogic/Formula/Calls.lean#L576-L641)** Put direct use of the licence next to its definition, before the closed rules. There is no theory parameter. Keep the nonvalue proof visible on all variants, including exactly matching posts. The final wand wrappers still allow a guarded hypothesis, unlike the adjacent exact-post abbreviations.

> `Formula.gwp_run_triple`, `Formula.gwp_run`, `Formula.gwp_run_post_triple`, `Formula.gwp_run_post`, `Formula.pwp_of_tripleClaim`, `Formula.pwp_of_callClaim`, `Formula.pwp_of_tripleClaim_wand`, `Formula.pwp_of_callClaim_wand`


<a id="file-73"></a>

## [ProgramLogic/Formula/TotalCalls.lean](../../no-step-index/NoStepIndex/ProgramLogic/Formula/TotalCalls.lean)

**[1–77](../../no-step-index/NoStepIndex/ProgramLogic/Formula/TotalCalls.lean#L1-L77)** A natural measure is a useful default, but bounds the depth of smaller claim calls beneath each fixed claim. The abstract proof supports any well-founded relation. Consider a parameterized measure type with a `Nat` abbreviation for the shipped notation. It is independent of mask, storage rank and execution length.

> `Formula.TotalCallOp`, `Formula.TotalCallOp.mk`, `Formula.TotalCallOp.mask`, `Formula.TotalCallOp.expr`, `Formula.TotalCallOp.measure`, `Formula.totalCalls`, `Formula.totalTripleClaim`, `Formula.totalCallMask`, `Formula.totalCallExpr`, `Formula.totalCallPre`, `Formula.totalCallPost`, `Formula.TotalCallsLt`, `Formula.totalCallsLt_wf`

**[78–123](../../no-step-index/NoStepIndex/ProgramLogic/Formula/TotalCalls.lean#L78-L123)** Keep the native `True` convention synchronized with partial calls. Supply the matching short precondition computation for clients that reason directly through projections.

> `Formula.Code.totalTripleClaim`, `Formula.Code.totalCallClaim`, `Formula.Code.eval_totalCallPre_totalTripleClaim`, `Formula.Code.eval_totalCallPost_totalTripleClaim`, `Formula.Code.eval_totalCallPost_totalCallClaim`, `Formula.Code.totalCall`

**[124–175](../../no-step-index/NoStepIndex/ProgramLogic/Formula/TotalCalls.lean#L124-L175)** Keep freezing, measured validity and installation separate. There is no ambient call choice, so a default declaration is appropriate. Fit needs only program rank, independent of the termination argument.

> `Formula.totalCallsClaims`, `Formula.totalCallsValidity`, `Formula.TotalCalls`, `Formula.TotalCalls.mk`, `Formula.TotalCalls.installed`, `Formula.totalCalls_validityFor`, `Formula.totalCallsValidity_preservesFits`, `Formula.totalCallsValidity_preservesFitsAll`

**[176–228](../../no-step-index/NoStepIndex/ProgramLogic/Formula/TotalCalls.lean#L176-L228)** Good placement of the three total WP abbreviations before installation. Restricting consistency and applying measure induction then yields both execution forms. Provide a continuation corollary when needed by tactics.

> `Formula.Theory.twp`, `Formula.Level.totalAt`, `Formula.Theory.total`, `Formula.Theory.totalCallsClaims_consistent`, `Formula.Theory.known_total`, `Formula.Theory.known_twp_triple`, `Formula.Theory.known_twp`

**[229–263](../../no-step-index/NoStepIndex/ProgramLogic/Formula/TotalCalls.lean#L229-L263)** The general introduction can run any smaller triple at the current generated knowledge. The short wrapper gives only smaller post-only calls. Document the route through the triple when a proof with trivial precondition calls a resource-consuming routine.

> `Formula.Theory.known_of_twp_triple`, `Formula.Theory.known_of_twp`


<a id="file-74"></a>

## [ProgramLogic/Formula/CallsAlone.lean](../../no-step-index/NoStepIndex/ProgramLogic/Formula/CallsAlone.lean)

**[1–41](../../no-step-index/NoStepIndex/ProgramLogic/Formula/CallsAlone.lean#L1-L41)** Keep this as a compatibility module. A single-slot theory installs calls with an explicit ambient specification and inherits fit under the program and ambient fit assumptions.

> `Formula.callsOnly`, `Formula.callsTheory`, `Formula.callsTheory_calls`

**[42–79](../../no-step-index/NoStepIndex/ProgramLogic/Formula/CallsAlone.lean#L42-L79)** The subsingleton hypothesis is weaker than requiring a literal single signature. Keep the validity identity and reindexing proof. The decoder and conditions now vary with local knowledge, unlike a family frozen at one global knowledge.

> `Formula.callsView`, `Formula.callsView_valid`, `Formula.callsView_known`


<a id="file-75"></a>

## [Extensions/ProgramLogic/Formula/Replacement.lean](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/Formula/Replacement.lean)

**[1–47](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/Formula/Replacement.lean#L1-L47)** Keep replacement restricted to the chosen slot and at canonical readings. The local and other-slot equations together yield the pointwise implication. Avoid suggesting this constructs a second consistent theory.

> `Formula.Theory.plainKnown`, `Formula.Theory.plainKnown_inject`, `Formula.Theory.plainKnown_of_ne`, `Formula.Theory.known_le_plainKnown`

**[48–80](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/Formula/Replacement.lean#L48-L80)** Keep both boxed bridge variants and the unboxed versions. The simplification to obligations only at injected calls follows because all other values remain unchanged.

> `Formula.Theory.replaces_known_plainKnown`, `Formula.Theory.replaces_plainKnown_known`, `Formula.Theory.withdraw_persistent`, `Formula.Theory.deposit_persistent`, `Formula.Theory.withdraw`, `Formula.Theory.deposit`

**[81–108](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/Formula/Replacement.lean#L81-L108)** Injection-specific versions are worth retaining for libraries with local polarity. The positive and negative corollaries correctly place no restrictions on other slots.

> `Formula.Theory.withdraw_inject`, `Formula.Theory.deposit_inject`, `Formula.Theory.positive`, `Formula.Theory.negative`


<a id="file-76"></a>

## [Extensions/ProgramLogic/Formula/Import.lean](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/Formula/Import.lean)

**[1–46](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/Formula/Import.lean#L1-L46)** Keep promotion by native encoding of a frozen reading. The raw constructor accepts any target rank. Put the required fit or Above hypothesis in its docstring for clients expecting a faithful reading. Both equations hold at every target knowledge.

> `Formula.Level.promoteCall`, `Formula.Level.Above.eval_callPre_promoteCall`, `Formula.Level.Above.eval_callPost_promoteCall`

**[47–77](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/Formula/Import.lean#L47-L77)** Offer the four use forms by precondition and continuation. The external pre- and postconditions remain indexed by the lower knowledge. Emphasize shared signatures and registry in the contract.

> `Formula.Level.Above.known_wp_triple`, `Formula.Level.Above.known_wp`, `Formula.Level.Above.known_wp_wand_triple`, `Formula.Level.Above.known_wp_wand`

**[78–97](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/Formula/Import.lean#L78-L97)** Plain import only needs inclusion of ambient calls. Preserve the short specialization and explain the two directions of the reading equalities.

> `Formula.Level.Above.import_plain_triple`, `Formula.Level.Above.import_plain`

**[98–120](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/Formula/Import.lean#L98-L120)** The known import allows target known runs in addition to ambient calls. Its proof closes below and unfolds inside the guarded transport. Keep it separate from plain import. A strictly higher rank suffices for this construction. It is not a universal necessity claim about every possible import.

> `Formula.Level.Above.import_known`

# Order, resources and the tower

[Review](README.md) · [Index](index.md) · Names below are grouped by source location.

The useful abstraction boundary is the projection to a lower world. The initial BI model works over a single ordered resource algebra. Ranks enter when this layer constructs the tower and proves the representation theorems. The pure order library also supports the later knowledge construction. Keep those three entry points separately importable. The first substantial simplification I would make is to [weaken the two closure comparisons](evidence.md#two-weaker-order-laws-two-registry-witnesses-and-a-missing-inference-case).

<a id="file-1"></a>

## [Prelude/Iris.lean](../../no-step-index/NoStepIndex/Prelude/Iris.lean)

**[1–98](../../no-step-index/NoStepIndex/Prelude/Iris.lean#L1-L98)** Keep the `Pos` round trip and reflexive ORA transport upstream-facing. The singleton laws isolate present versus absent keys. Validity, persistence, impossibility below unit, frame-preserving replacement and insertion of an algebraic unit solve distinct obligations. Keep `Increasing` on the converse order bound.

> `Pos.ofNat_toNat_sub_one`, `Iris.ORA.ord_of_eq`, `Iris.GenMap.singleton_valid_iff`, `Iris.GenMap.singleton_coreId`, `Iris.GenMap.not_singleton_ord_unit`, `Iris.GenMap.singleton_update`, `Iris.GenMap.unit_update_singleton`, `Iris.GenMap.unit_ord_singleton`

**[99–140](../../no-step-index/NoStepIndex/Prelude/Iris.lean#L99-L140)** Discarded authority, witness introduction and filter partition are reusable far beyond the tower. Split BI from map facts. Scope the five `Nat` instances together. Installing the additive interpretation globally for every importer is a high price for convenience. The indexed update proof here concerns the reused algebra.

> `Iris.HeapView.auth_discard_coreId`, `Iris.bupd_exists_intro_trans`, `Iris.BI.BigSepL.bigSepL_filter_split`, `Nat.instCOFE`, `Nat.instOFEDiscrete`, `Nat.instLeftCancelAdd`, `Nat.instUCMRA`, `Nat.instORADiscrete`


<a id="file-2"></a>

## [Model/Order/Lattice.lean](../../no-step-index/NoStepIndex/Model/Order/Lattice.lean)

**[1–38](../../no-step-index/NoStepIndex/Model/Order/Lattice.lean#L1-L38)** Keep both primitives for definitional reduction of arbitrary meets and joins, though either determines the other. A partial order buys literal fixed-point equalities by antisymmetry. Monotone needs only the two comparison relations. Allow independent universes for the two carriers so this definition also serves cross-universe transport.

> `Lattice.CompleteLattice`, `Lattice.CompleteLattice.mk`, `Lattice.CompleteLattice.toIsPartialOrder`, `Lattice.CompleteLattice.toLE`, `Lattice.CompleteLattice.sInf`, `Lattice.CompleteLattice.sInf_le`, `Lattice.CompleteLattice.le_sInf`, `Lattice.CompleteLattice.sSup`, `Lattice.CompleteLattice.le_sSup`, `Lattice.CompleteLattice.sSup_le`, `Lattice.Monotone`

**[39–57](../../no-step-index/NoStepIndex/Model/Order/Lattice.lean#L39-L57)** The two empty families give the extremal elements. Defining the binary operations with a pair of equalities works without decidable equality and computes well at `Prop` and function lattices. Scope the broad Top instance like the notation.

> `Lattice.bot`, `Lattice.instTop`, `Lattice.sup`, `Lattice.inf`, `Lattice.«term⊥»`, `Lattice.«term_⊔_»`, `Lattice.«term_⊓_»`

**[58–83](../../no-step-index/NoStepIndex/Model/Order/Lattice.lean#L58-L83)** Keep both injections and the joint eliminator as the primary join API. The monotonicity variants prevent noise from reflexivity proofs. The three reductions model common GPaco cases, including empty and duplicated hypotheses. Name explicitly which side is held fixed in the two single-argument rules.

> `Lattice.bot_le`, `Lattice.le_top`, `Lattice.le_sup_left`, `Lattice.le_sup_right`, `Lattice.sup_le`, `Lattice.sup_le_sup`, `Lattice.sup_le_sup_left`, `Lattice.sup_le_sup_right`, `Lattice.bot_sup_eq`, `Lattice.sup_of_le_left`, `Lattice.sup_idem`

**[84–98](../../no-step-index/NoStepIndex/Model/Order/Lattice.lean#L84-L98)** Retain the dual projections and introduction, plus both absorption orientations. The asymmetry with the larger join API is justified by the uses in induction. A general lattice library would benefit from the missing dual conveniences, but the development need not maintain them all.

> `Lattice.inf_le_left`, `Lattice.inf_le_right`, `Lattice.le_inf`, `Lattice.inf_of_le_left`, `Lattice.inf_of_le_right`

**[99–167](../../no-step-index/NoStepIndex/Model/Order/Lattice.lean#L99-L167)** `Prop`, pointwise functions and entailment supply the right three models. Keep the restriction law and image adjunction without injectivity, important for coincident claims. Separate the low-priority BI bridge from pure order.

> `Lattice.instProp`, `Lattice.prop_sInf_iff`, `Lattice.instPi`, `Lattice.set_le_iff`, `Lattice.sInf_comp`, `Lattice.image`, `Lattice.le_image`, `Lattice.image_le_iff`, `Lattice.instBI`

**[168–238](../../no-step-index/NoStepIndex/Model/Order/Lattice.lean#L168-L238)** Retain the distinction between comparison or (co)induction for arbitrary maps and unfolding or strong rules for monotone ones. **Correct the definition comments.** On `Prop`, negation has meet of pre-fixed points `True` and join of post-fixed points `False`, neither fixed. The dual closure proofs are especially valuable because they avoid iteration or continuity assumptions.

> `Lattice.lfp`, `Lattice.gfp`, `Lattice.lfp_ind`, `Lattice.gfp_coind`, `Lattice.lfp_fold`, `Lattice.gfp_unfold_le`, `Lattice.lfp_unfold`, `Lattice.gfp_unfold`, `Lattice.lfp_ind_strong`, `Lattice.gfp_coind_strong`, `Lattice.lfp_mono`, `Lattice.gfp_mono`, `Lattice.gfp_const`, `Lattice.gfp_mem_of_sInf_closed`, `Lattice.lfp_mem_of_sSup_closed`

**[239–272](../../no-step-index/NoStepIndex/Model/Order/Lattice.lean#L239-L272)** Keep the pointwise BI equations as explicit rewrites. Move the `EmpValid` instance to proof-mode support so pure order users can avoid importing it.

> `Lattice.pi_le_iff_entails`, `Lattice.asEmpValid_le`, `Lattice.pi_bot_eq`, `Lattice.pi_top_eq`, `Lattice.pi_sup_eq`, `Lattice.pi_inf_eq`


<a id="file-3"></a>

## [Model/Order/GPaco.lean](../../no-step-index/NoStepIndex/Model/Order/GPaco.lean)

**[1–81](../../no-step-index/NoStepIndex/Model/Order/GPaco.lean#L1-L81)** The parameterized operator and the inductive closure deserve independent laws. The latter is only guaranteed closed under a monotone operator. For negation on `Prop` with seed `False` the meet happens to be `True`, so use a branching lattice for a counterexample (on subsets of two points send the empty set to the full set and all others to empty). Correct the unconditional “least” gloss. Drop target monotonicity in `rclo_mono` via `lfp_mono` and `sup_le_sup_left`.

> `Lattice.pgfp`, `Lattice.monotone_apply_sup`, `Lattice.pgfp_coind`, `Lattice.pgfp_bot`, `Lattice.pgfp_unfold`, `Lattice.pgfp_monotone`, `Lattice.pgfp_mono`, `Lattice.rclo`, `Lattice.le_rclo`, `Lattice.rclo_ind`, `Lattice.rclo_monotone`, `Lattice.clo_rclo_le`, `Lattice.rclo_rclo`, `Lattice.clo_le_rclo`, `Lattice.rclo_mono`

**[82–148](../../no-step-index/NoStepIndex/Model/Order/GPaco.lean#L82-L148)** Preserve both hypotheses, the diagonal abbreviation, their separate variances and the base, step and final introductions. The guard becomes immediately available only below F. The same weaker closure comparison removes target closure monotonicity from `gpaco_mono_clo`.

> `Lattice.gpaco`, `Lattice.gupaco`, `Lattice.monotone_apply_rclo`, `Lattice.pgfp_le_gpaco`, `Lattice.gupaco_eq_rclo`, `Lattice.gpaco_monotone`, `Lattice.gupaco_monotone`, `Lattice.gpaco_mono`, `Lattice.gpaco_mono_clo`, `Lattice.gpaco_base`, `Lattice.gpaco_rclo`, `Lattice.gpaco_clo`, `Lattice.gpaco_step_gen`, `Lattice.gpaco_step`, `Lattice.gpaco_gen_guard`, `Lattice.gpaco_final`, `Lattice.gfp_le_gpaco`

**[149–231](../../no-step-index/NoStepIndex/Model/Order/GPaco.lean#L149-L231)** Accumulation and flattening justify nested coinduction. Keep the mapped form as the ergonomic rule and group weakening and up-to absorption as advanced laws. Name the intermediate inclusions in the nested sup proofs by their source summands.

> `Lattice.gpaco_unfold`, `Lattice.gpaco_cofix`, `Lattice.rclo_gpaco_le`, `Lattice.clo_gpaco_le`, `Lattice.gpaco_gupaco`, `Lattice.gpaco_uclo`, `Lattice.gpaco_gpaco`, `Lattice.gpaco_weaken`, `Lattice.gpaco_cofix_map`

**[232–281](../../no-step-index/NoStepIndex/Model/Order/GPaco.lean#L232-L281)** Weak compatibility is exactly the useful sufficient interface for eliminating the closure. Keep the joint proof for a sum of closures and distinguish the empty pair from an empty immediate hypothesis with a live guard.

> `Lattice.WCompatible`, `Lattice.WCompatible.mk`, `Lattice.WCompatible.mono`, `Lattice.WCompatible.wcompat`, `Lattice.wcompatible_sup`, `Lattice.rclo_compatible`, `Lattice.gupaco_compatible`, `Lattice.gpaco_init`, `Lattice.gpaco_bot`, `Lattice.gpaco_bot_unfold`, `Lattice.gpaco_bot_eq_step`

**[282–359](../../no-step-index/NoStepIndex/Model/Order/GPaco.lean#L282-L359)** The adjoint formulation earns its place by separating transport of closure from simulation of a step. Retain both general and empty-source results, and their identity wrappers for closing. Clarify that closure transport still applies when source compatibility is absent.

> `Lattice.rclo_le_of_adjoint`, `Lattice.gpaco_sim`, `Lattice.gpaco_bot_le_rclo_step`, `Lattice.gpaco_bot_sim`, `Lattice.gpaco_le_gpaco`, `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`


<a id="file-4"></a>

## [Model/Logic/Pred.lean](../../no-step-index/NoStepIndex/Model/Logic/Pred.lean)

**[1–81](../../no-step-index/NoStepIndex/Model/Logic/Pred.lean#L1-L81)** Keep the UORA generality. Validity as a consequence of satisfaction gives literal extensional equality even on invalid inputs. Reword “no proofs of validity” to explain where obligations remain. Universal, pure and implicative cases need validity even when vacuous, unlike disjunction and existential.

> `Pred`, `Pred.mk`, `Pred.holds`, `Pred.holds_valid`, `Pred.mono`, `Pred.ext_iff`, `Pred.ext`, `Pred.Entails`, `Pred.pure`, `Pred.and`, `Pred.or`, `Pred.imp`, `Pred.sForall`, `Pred.sExists`

**[82–119](../../no-step-index/NoStepIndex/Model/Logic/Pred.lean#L82-L119)** Keep the split below the resource, wand at every valid frame, persistence at the core, ownership as order, `emp` as ownership of unit and updates with a witness per frame. Do not silently identify `emp` and `True`. Later is a constant top operation required by BI, so qualify the README's “no later modality”.

> `Pred.sep`, `Pred.wand`, `Pred.persistently`, `Pred.later`, `Pred.ownM`, `Pred.emp`, `Pred.bupd`

**[120–154](../../no-step-index/NoStepIndex/Model/Logic/Pred.lean#L120-L154)** Isolate the BIBase and BUpd assignments from their laws. The satisfaction equations remain a useful rewrite interface even with reflexive proofs. Make the validity premise visible when deriving facts from `True` and `emp`. The latter also uses comparison with unit.

> `Pred.instBIBase`, `Pred.instBUpd`, `Pred.entails_iff`, `Pred.bientails_iff`, `Pred.pure_holds`, `Pred.true_holds`, `Pred.false_holds`, `Pred.ownM_holds`, `Pred.emp_holds`

**[155–178](../../no-step-index/NoStepIndex/Model/Logic/Pred.lean#L155-L178)** Keep the distinction between pointwise conjunction, alternative witnesses, and implication over larger valid worlds. Retain both set-based binders for lattice proofs and `Sort`-valued binders for users. The latter expose the witnesses suppressed by the BI encoding.

> `Pred.and_holds`, `Pred.or_holds`, `Pred.imp_holds`, `Pred.sForall_holds`, `Pred.sExists_holds`, `Pred.forall_holds`, `Pred.exists_holds`

**[179–209](../../no-step-index/NoStepIndex/Model/Logic/Pred.lean#L179-L209)** Keep the explicit split and framing equations as the proof interface for fit. Persistence examines the core while affinely also demands `emp`. Combining the two explains the extra condition on intuitionistically. Give a direct later-to-`True` equivalence. Preserve the order of frame and witness quantifiers in basic update.

> `Pred.sep_holds`, `Pred.wand_holds`, `Pred.persistently_holds`, `Pred.affinely_holds`, `Pred.intuitionistically_holds`, `Pred.later_holds`, `Pred.bupd_holds`


<a id="file-5"></a>

## [Model/Logic/BI.lean](../../no-step-index/NoStepIndex/Model/Logic/BI.lean)

**[1–117](../../no-step-index/NoStepIndex/Model/Logic/BI.lean#L1-L117)** Discrete OFE congruence and core validity suffice. The additive rules transfer pointwise, the multiplicative ones use validity downwards. Keep these concrete proofs together. The later laws involving `False` use an actual witness or split. Explain why identity would fail with the empty existential family.

> `Pred.instCOFE`, `Pred.emp_holds_core`, `Pred.instBI`

**[118–175](../../no-step-index/NoStepIndex/Model/Logic/BI.lean#L118-L175)** Keep affineness conditional on `IncOrd`, quantifier persistence unconditional, and the update rules independent of affineness. Framing works by passing the extra resource into the arbitrary frame. Testing `emp` at the unit and choosing the unit frame give the right separate pure, update and consistency statements.

> `Pred.instAffineOfIncOrd`, `Pred.instBIAffineOfIncOrd`, `Pred.instBIPersistentlyForall`, `Pred.instBIPersistentlyExist`, `Pred.instNonExpansiveBupd`, `Pred.instBIUpdate`, `Pred.emp_entails_iff`, `Pred.exists_holds_of_bupd`, `Pred.pure_soundness`, `Pred.bupd_soundness`, `Pred.consistency`


<a id="file-6"></a>

## [Model/Logic/Own.lean](../../no-step-index/NoStepIndex/Model/Logic/Own.lean)

**[1–79](../../no-step-index/NoStepIndex/Model/Logic/Own.lean#L1-L79)** The full-validity update separates fixed targets from existential targets. Only the latter translation needs a uniform witness, obtained here via discreteness. Keep the raw ownership order, product, validity, unit, core and existential update rules at UORA.

> `UpdateV`, `UpdateV.of_update`, `UpdateV.of_updateP`, `Pred.ownM_mono`, `Pred.ownM_op`, `Pred.ownM_valid`, `Pred.ownM_invalid`, `Pred.ownM_unit_emp`, `Pred.persistently_ownM_core`, `Pred.ownM_persistent`, `Pred.bupd_ownM_updateV`

**[80–155](../../no-step-index/NoStepIndex/Model/Logic/Own.lean#L80-L155)** Good UCMRA interface. Requiring reflection supports later lower bounds, and order preservation follows from composition. Preserve explicit composition. A repeated type in A × A admits two injections. Give a documented explicit choice or tagged wrapper, with tests that neither route silently changes when a product is reassociated.

> `Component`, `Component.mk`, `Component.inj_op`, `Component.inj_unit`, `Component.valid_inj_iff`, `Component.ord_of_inj_ord`, `Component.inj_updateV`, `Component.coreId_inj`, `Component.refl`, `Component.left`, `Component.right`, `Component.comp`, `Component.inj_ord_mono`

**[156–236](../../no-step-index/NoStepIndex/Model/Logic/Own.lean#L156-L236)** Retain the lifted ownership API. Equality, deterministic and relational variants discharge different client obligations. The three satisfaction lemmas belong in the semantic proof layer. For maps, freshness dependent on the name and a predicate is the right primitive, with cofinite and plain corollaries.

> `ownOf`, `ownOf_mono`, `ownOf_op`, `ownOf_valid`, `ownOf_updateV`, `ownOf_updateV_eq`, `ownOf_update`, `ownOf_updateP`, `ownOf_persistent`, `ownOf_unit`, `ownOf_holds_inj`, `ord_of_ownOf_holds`, `ord_unit_of_ownOf_holds`, `UpdateV.genMap_alloc`, `UpdateV.genMap_singleton`

**[237–337](../../no-step-index/NoStepIndex/Model/Logic/Own.lean#L237-L337)** Keep singleton ownership distinct from a unital component. Composition and combined validity enable updates, and unit creation is genuinely an update. Move the split, conjunction and merge instances to opt-in proof support or document the four local synthesis-order exceptions and test both directions.

> `ownNamed`, `ownNamed_mono`, `ownNamed_op`, `ownNamed_valid`, `ownNamed_valid_op`, `ownNamed_alloc_strong`, `ownNamed_alloc_cofinite`, `ownNamed_alloc`, `ownNamed_update`, `ownNamed_update_op`, `ownNamed_updateP`, `ownNamed_unit`, `intoSep_ownNamed`, `intoAnd_ownNamed`, `fromSep_ownNamed`, `combineSepAs_ownNamed`, `combineSepGives_ownNamed`

**[338–376](../../no-step-index/NoStepIndex/Model/Logic/Own.lean#L338-L376)** Keep the empty-map case visible. Component ownership distributes by equivalence while named collection needs an update in the reverse direction for the missing singleton. Clarify that the displayed reverse theorem always returns an update. A separate nonempty version would avoid it.

> `ownOf_bigOpM`, `ownNamed_bigOpM`, `bigSepM_ownNamed`


<a id="file-7"></a>

## [Extensions/Model/Knowledge/Polarity.lean](../../no-step-index/NoStepIndex/Extensions/Model/Knowledge/Polarity.lean)

**[1–59](../../no-step-index/NoStepIndex/Extensions/Model/Knowledge/Polarity.lean#L1-L59)** Independent positive and negative sets handle absence and overlap. Keep as optional BI theory. The persistent replacement relation is internal, so flip reverses the direction and separates reuse from consuming the input.

> `Polarity`, `Polarity.mk`, `Polarity.pos`, `Polarity.neg`, `Polarity.flip`, `Polarity.replaces`, `Polarity.replaces_flip`, `Moves`

**[60–136](../../no-step-index/NoStepIndex/Extensions/Model/Knowledge/Polarity.lean#L60-L136)** Keep both contravariant premises, for ordinary implication and for wand. Conjunction, disjunction, product, persistence, box, update and quantifiers preserve direction, with `BIUpdate` only at update. Membership restriction on list closure is a good example of a usable weak premise.

> `Moves.const`, `Moves.pure`, `Moves.claim`, `Moves.sep`, `Moves.wand`, `Moves.or`, `Moves.and`, `Moves.imp`, `Moves.intuitionistically`, `Moves.persistently`, `Moves.bupd`, `Moves.forall`, `Moves.exists`, `Moves.bigSepL`

**[137–185](../../no-step-index/NoStepIndex/Extensions/Model/Knowledge/Polarity.lean#L137-L185)** Weakening enlarges the demanded replacement domain. Composition with separate hypotheses by sign is the reusable abstraction. Keep pointwise elimination for clients who can prove global entailments.

> `Moves.weaken`, `Moves.comp`, `Moves.elim`


<a id="file-8"></a>

## [Model/Tower/Rank.lean](../../no-step-index/NoStepIndex/Model/Tower/Rank.lean)

**[1–32](../../no-step-index/NoStepIndex/Model/Tower/Rank.lean#L1-L32)** Retain the inherited order and maximum to reuse Lean inequalities without conversions. State that the class describes a well-order without a last element. Carrier recursion needs only well-foundedness. The two successor laws give both strict growth and leastness, essential for the later inference rules. Zero records the chosen least point.

> `Rank`, `Rank.mk`, `Rank.toIsLinearOrder`, `Rank.toLE`, `Rank.toLT`, `Rank.toLawfulOrderLT`, `Rank.toLawfulOrderMax`, `Rank.toMax`, `Rank.lt_wf`, `Rank.succ`, `Rank.lt_succ`, `Rank.succ_le_of_lt`, `Rank.zero`, `Rank.zero_le`

**[33–64](../../no-step-index/NoStepIndex/Model/Tower/Rank.lean#L33-L64)** The three equivalences turn strict cutoffs into non-strict instance goals without requiring a predecessor at a limit rank. The two zero identities simplify the most common base cases. Keep the strict maximum rule separate from successor normalization. The latter uses linearity to choose the same branch before and after taking successors.

> `Rank.le_succ`, `Rank.lt_succ_iff`, `Rank.succ_le_iff`, `Rank.succ_le_succ_iff`, `Rank.max_zero_left`, `Rank.max_zero_right`, `Rank.max_lt`, `Rank.max_succ_succ`


<a id="file-9"></a>

## [Model/Tower/World.lean](../../no-step-index/NoStepIndex/Model/Tower/World.lean)

**[1–73](../../no-step-index/NoStepIndex/Model/Tower/World.lean#L1-L73)** Correct “what no stored proposition mentions”. Every projection retains the base, so a stored proposition can mention the heap. Describe it as resources available at every level. Keep the single recursive equation, its cast inverses and the constructor without variance constraints. Put the generic unit-core law in Prelude.

> `core_unit`, `PiBelow`, `Carrier`, `WorldBelow`, `carrier_eq`, `toPred`, `ofPred`, `toPred_ofPred`, `ofPred_toPred`, `World`

**[74–125](../../no-step-index/NoStepIndex/Model/Tower/World.lean#L74-L125)** The two component reductions make the treatment of the boundary coordinate explicit. Keep projection equality, weakening and both glue round trips as the interface to the dependent product. One reconstructs the original full world. The other validates the replacement of the lower world.

> `proj`, `glue`, `proj_snd`, `glue_snd_of_lt`, `glue_snd_of_not_lt`, `proj_eq_proj_iff`, `proj_eq_of_le`, `glue_proj`, `proj_glue`

**[126–163](../../no-step-index/NoStepIndex/Model/Tower/World.lean#L126-L163)** The component operation, unit, core and order equations hide casts. Keep the total-core to partial-core reduction for downstream rewrites. These component calculations require no separate validity hypotheses. These are good internal helpers, with the two order lemmas part of the public resource API.

> `World.op_snd`, `World.unit_snd`, `World.core_eq`, `World.core_fst`, `World.core_snd`, `World.pcore_eq`, `World.ord_iff`, `World.unit_ord`, `WorldBelow.core_eq`

**[164–186](../../no-step-index/NoStepIndex/Model/Tower/World.lean#L164-L186)** Choosing a unit tail makes the section canonical. Retain the projection laws for composition, unit, core, validity and order as a group. Core commutation does actual work when transferring persistence. The reflexive equations are worth keeping so clients can avoid unfolding the dependent product.

> `sect`, `sect_eq_glue`, `proj_op`, `proj_unit`, `proj_core`, `proj_valid`, `proj_mono_ord`

**[187–225](../../no-step-index/NoStepIndex/Model/Tower/World.lean#L187-L225)** The two-input multiplication and core laws justify splitting and framing across the cutoff. Preserve the exact characterization of validity. Only the retained tail needs validity. The two one-way corollaries support insertion of a valid world and recovery of the lower witness. Monotonicity in both arguments supports reusing a fixed tail.

> `glue_op`, `glue_core`, `glue_valid_iff`, `glue_valid`, `valid_of_glue_valid`, `glue_mono_ord`

**[226–326](../../no-step-index/NoStepIndex/Model/Tower/World.lean#L226-L326)** Extension by units is the least extension in the order. Expose the adjunction of section and projection directly from monotonicity, retraction and the order inequality. The base, ghost and single-rank embeddings and their projection laws justify the later non-fitting results. Keep their coordinate calculations local.

> `op_sect`, `proj_sect`, `proj_sect_proj`, `sect_core`, `sect_valid_iff`, `sect_valid`, `sect_mono_ord`, `sect_proj_ord`, `World.base`, `World.ghost`, `World.ghost_op`, `World.ghost_valid_iff`, `World.base_op_ghost`, `World.point`, `World.point_snd_self`, `World.point_snd_of_ne`, `World.point_op`, `World.point_unit`, `World.point_core`, `World.point_valid_iff`, `World.proj_point_of_not_lt`


<a id="file-10"></a>

## [Model/Tower/Fits.lean](../../no-step-index/NoStepIndex/Model/Tower/Fits.lean)

**[1–98](../../no-step-index/NoStepIndex/Model/Tower/Fits.lean#L1-L98)** Keep literal support of a resource separate from observation by a proposition. The test needs equality only on valid fibres. Retain restriction, pullback, both cancellation directions with their asymmetric premises, injectivity and monotonicity. Offer a unique-existence statement combining the final two facts. Qualify exact storage as native storage.

> `IProp`, `LivesBelow`, `Fits`, `repr`, `lift`, `lift_holds`, `toPred_repr`, `Fits.holds_iff`, `fits_iff_holds_sect_proj`, `fits_lift`, `lift_repr`, `repr_lift`, `lift_inj`, `fits_iff_exists_lift`, `Fits.mono`

**[99–152](../../no-step-index/NoStepIndex/Model/Tower/Fits.lean#L99-L152)** The nullary and pointwise rules cover direct reasoning and instance synthesis. Implication transports a larger lower world into the original tail. Keep both set and indexed quantifiers, the former for arbitrary lattice operations.

> `fits_pure`, `fits_true`, `fits_false`, `fits_emp`, `Fits.and`, `Fits.or`, `Fits.imp`, `Fits.iff`, `Fits.forall`, `Fits.exists`, `Fits.sForall`, `Fits.sExists`

**[153–218](../../no-step-index/NoStepIndex/Model/Tower/Fits.lean#L153-L218)** Splitting assigns the whole new tail to one operand. Wand tests just a lower frame. Basic update must then glue the resulting lower witness back into the new tail. Document that difference at the proofs. Core commutation gives persistence, affineness uses the unit bound, and later needs no premise.

> `Fits.sep`, `Fits.wand`, `Fits.wandIff`, `Fits.persistently`, `Fits.affinely`, `Fits.intuitionistically`, `Fits.intuitionisticallyIf`, `fits_later`, `Fits.bupd`

**[219–267](../../no-step-index/NoStepIndex/Model/Tower/Fits.lean#L219-L267)** Keep easy uniform list, map and set rules. The member version still quantifies over every index, even impossible pairs. Add a lookup-indexed rule for heterogeneous lists. The impossible and conditional pure cases avoid needing support on dead branches.

> `Fits.bigSepL_mem`, `Fits.bigSepL`, `Fits.bigSepM`, `Fits.bigSepS`, `fits_of_forall_not_holds`, `sep_not_holds_of_left`, `fits_pure_sep`, `fits_pure_and`

**[268–307](../../no-step-index/NoStepIndex/Model/Tower/Fits.lean#L268-L307)** Literal support suffices for ownership, while the point witness gives a semantic obstruction without assuming every resource is valid. Keep these separate. Avoid reading the sufficient condition as necessary for invalid resources.

> `livesBelow_iff`, `livesBelow_base`, `livesBelow_point`, `livesBelow_ghost`, `fits_ownM`, `not_fits_of_point`


<a id="file-11"></a>

## [Model/Tower/HasRank.lean](../../no-step-index/NoStepIndex/Model/Tower/HasRank.lean)

**[1–89](../../no-step-index/NoStepIndex/Model/Tower/HasRank.lean#L1-L89)** Keep the split between an inferred upper bound, proof of comparison and normalization of a maximum. Priorities matter for overlapping results. Document left bias as a choice of representative and the fallback when neither comparison succeeds. Avoid promising completeness or termination for arbitrary added instances.

> `HasRank`, `HasRank.mk`, `HasRank.fits`, `RankLe`, `RankLe.mk`, `RankLe.le`, `RankLe.refl`, `RankLe.zero`, `RankLe.succ_right`, `RankLe.succ_succ`, `RankLe.max_left`, `RankLe.le_max_left`, `RankLe.le_max_right`, `RankEq`, `RankEq.mk`, `RankEq.eq`, `RankEq.refl`, `RankEq.max_eq_right`, `RankEq.max_eq_left`, `RankEq.max_succ_succ`

**[90–106](../../no-step-index/NoStepIndex/Model/Tower/HasRank.lean#L90-L106)** Keep raising and equality transport explicit to avoid search loops. The direct lifting equality spares users two conversions. Pairing fit at a maximum is useful where later premises require a common rank.

> `HasRank.fits_of_le`, `HasRank.mono`, `HasRank.of_eq`, `HasRank.lift_repr_of_le`, `HasRank.fits_max`

**[107–117](../../no-step-index/NoStepIndex/Model/Tower/HasRank.lean#L107-L117)** Pure facts and `emp` need no ghost coordinate. Base ownership observes the retained component. Zero for later follows independently from its degenerate semantics. Keep all four rules independent of inferred ranks of unrelated arguments.

> `HasRank.pure`, `HasRank.emp`, `HasRank.later`, `HasRank.ownM_base`

**[118–147](../../no-step-index/NoStepIndex/Model/Tower/HasRank.lean#L118-L147)** The same maximum calculation for positive, negative and mixed occurrences is a sound upper bound. Keep the normalization parameter common, including for both forms of equivalence. Avoid treating a syntactic maximum as proof of a least rank, particularly when one operand is impossible.

> `HasRank.and`, `HasRank.or`, `HasRank.imp`, `HasRank.iff`, `HasRank.sep`, `HasRank.wand`, `HasRank.wandIff`

**[148–170](../../no-step-index/NoStepIndex/Model/Tower/HasRank.lean#L148-L170)** Quantification at a uniform bound works over arbitrary sorts. The three collection rules request a bound even for absent elements. Show a manual weakening to a common rank for a varying family and offer membership-sensitive alternatives when the collection is finite.

> `HasRank.forall`, `HasRank.exists`, `HasRank.bigSepL`, `HasRank.bigSepM`, `HasRank.bigSepS`

**[171–197](../../no-step-index/NoStepIndex/Model/Tower/HasRank.lean#L171-L197)** Persistence, affineness, box and basic update reuse the bound without a new maximum. Point ownership pays for the observed coordinate with a successor. Lift and subtype projection already carry a certified bound. Keep these as distinct regression tests.

> `HasRank.persistently`, `HasRank.affinely`, `HasRank.intuitionistically`, `HasRank.bupd`, `HasRank.ownM_point`, `HasRank.lift`, `HasRank.val`


<a id="file-12"></a>

## [Extensions/Model/Tower/Floor.lean](../../no-step-index/NoStepIndex/Extensions/Model/Tower/Floor.lean)

**[1–51](../../no-step-index/NoStepIndex/Extensions/Model/Tower/Floor.lean#L1-L51)** Keep this extension and link it from `Fits`. The strongest fitting approximation under entailment is often a clearer explanation of representation than the casts. Derive idempotence and rank monotonicity as small corollaries for clients.

> `floor`, `floor_holds_sect`, `fits_floor`, `floor_elim`, `floor_intro`, `floor_mono`, `floor_of_fits`, `fits_iff_floor_eq`


<a id="file-13"></a>

## [Model/Tower/FitsFix.lean](../../no-step-index/NoStepIndex/Model/Tower/FitsFix.lean)

**[1–62](../../no-step-index/NoStepIndex/Model/Tower/FitsFix.lean#L1-L62)** Retain the local domain parameter on all closure arguments. WP configurations outside it may contain arbitrary postconditions. Arbitrary meets suffice for greatest and joins for least fixed points with preservation, and the global versions are useful wrappers.

> `fits_sInf_apply`, `fits_sSup_apply`, `fits_gfp_on`, `fits_lfp_on`, `fits_gfp`, `fits_lfp`

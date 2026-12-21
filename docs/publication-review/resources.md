# Libraries and HeapLang rules

[Review](README.md) · [Index](index.md) · Names below are grouped by source location.

The rank-zero resources provide a control case for the tower. A heap, named map or token does not become higher rank just because it appears in an invariant. For the user-facing laws the decisive details are fraction, availability of the cell, and whether forked threads also have to terminate. Keep the common operational rule close to both of its partial and total specializations.

<a id="file-77"></a>

## [Lib/Heap/Heap.lean](../../no-step-index/NoStepIndex/Lib/Heap/Heap.lean)

**[1–59](../../no-step-index/NoStepIndex/Lib/Heap/Heap.lean#L1-L59)** Keep the generic finite map, discrete agreement and unnamed base authority. One default physical heap per base is an inference convention. Document duplicate product components and let clients supply explicit projections when needed.

> `HeapR`, `HeapIn`, `HeapIn.mk`, `HeapIn.toComponent`, `HeapIn.refl`, `HeapIn.left`, `HeapIn.right`

**[60–116](../../no-step-index/NoStepIndex/Lib/Heap/Heap.lean#L60-L116)** Full authority plus discardable fragments is a useful specialization. Keep persistence on discard, owned fractional instances, validity and agreement. Extract the common agreement-and-recombine BI calculation shared with variables and map elements.

> `heapInterp`, `pointsTo`, `pointsTo_persistent`, `pointsTo_op`, `pointsTo_fractional`, `asFractional_pointsTo`, `pointsTo_valid`, `pointsTo_valid_2`, `pointsTo_agree`, `pointsTo_combine`

**[117–161](../../no-step-index/NoStepIndex/Lib/Heap/Heap.lean#L117-L161)** Combining keeps the first content and gives equality. Preserve the priority below equal-content combination. Incompatible fractions give distinct addresses. The full specialization and framing rule simplify common scripts. Recovering a fraction after discard gives only an existential amount.

> `combineSepGives_pointsTo`, `combineSepAs_pointsTo`, `pointsTo_frac_ne`, `pointsTo_ne`, `pointsTo_persist`, `pointsTo_unpersist`, `frame_pointsTo`

**[162–214](../../no-step-index/NoStepIndex/Lib/Heap/Heap.lean#L162-L214)** Lookup, full replacement, fresh insertion and disjoint bulk allocation are the minimal physical operations. Keep the map assumptions local. Factor agreement decoding and map rewrites with `GhostMap`. Both implement the same underlying `HeapView` calculations.

> `pointsTo_lookup`, `heap_update`, `heap_alloc`, `heap_alloc_big`

**[215–275](../../no-step-index/NoStepIndex/Lib/Heap/Heap.lean#L215-L275)** Keep the any-rank lemmas for explicit proofs and zero instances for inference. The initial fragment builder silently drops absent locations and collapses repeats. This is harmless for validity. Explain why extraction separately requires presence and no duplicates.

> `fits_heapInterp`, `fits_pointsTo`, `HasRank.heapInterp`, `HasRank.pointsTo`, `heapFrags`, `get?_heapFrags`, `get?_heapFrags_of_not_mem`

**[276–309](../../no-step-index/NoStepIndex/Lib/Heap/Heap.lean#L276-L309)** The pointwise validity argument and list split handle different invariants. Keep the latter's membership and distinctness hypotheses. Hide the representation of the temporary map behind the initialization interface.

> `auth_op_heapFrags_valid`, `ownBaseIn_heapFrags`

**[310–357](../../no-step-index/NoStepIndex/Lib/Heap/Heap.lean#L310-L357)** Preserve the product initializer with arbitrary valid extra resources and the existential and singleton corollaries. The fixed product order is a reasonable boundary for concrete adequacy, stricter than the generic heap laws.

> `heapInit`, `heapInit_valid`, `ownBase_heapInit`, `exists_heap_init`, `exists_heap_init_one`


<a id="file-78"></a>

## [Lib/Token.lean](../../no-step-index/NoStepIndex/Lib/Token.lean)

**[1–61](../../no-step-index/NoStepIndex/Lib/Token.lean#L1-L61)** Keep the exclusive-unit instance as the smallest example of rank-zero named allocation. Arbitrary infinite predicates support freshness constraints and the two shorter wrappers improve inference. The contradiction and combination rules express uniqueness per name. Move porting policy to the library overview.

> `TokenR`, `token`, `HasRank.token`, `token_alloc_strong`, `token_alloc_cofinite`, `token_alloc`, `token_exclusive`, `combineSepGives_token`


<a id="file-79"></a>

## [Lib/GhostVar.lean](../../no-step-index/NoStepIndex/Lib/GhostVar.lean)

**[1–76](../../no-step-index/NoStepIndex/Lib/GhostVar.lean#L1-L76)** Discrete agreement supports literal equality. Keep discard separate from fractional ownership. Scope the notation like HeapLang. The framing and splitting adapters are justified by ordinary proof-mode goals in additive fraction notation.

> `GhostVarR`, `ghostVar`, `«term_↪VAR{_}_»`, `«term_↪VAR_»`, `HasRank.ghostVar`, `ghostVar_persistent`, `ghostVar_op`, `ghostVar_fractional`, `asFractional_ghostVar`, `frame_ghostVar`, `ghostVar_split`

**[77–121](../../no-step-index/NoStepIndex/Lib/GhostVar.lean#L77-L121)** Preserve the three freshness interfaces, joint validity, agreement projection, resource-retaining combination and the two tactic instances. Explain the `IsOp` normalization and standardize relative priority across all three agreement libraries.

> `ghostVar_alloc_strong`, `ghostVar_alloc_cofinite`, `ghostVar_alloc`, `ghostVar_valid_2`, `ghostVar_agree`, `ghostVar_combine`, `combineSepGives_ghostVar`, `combineSepAs_ghostVar`

**[122–147](../../no-step-index/NoStepIndex/Lib/GhostVar.lean#L122-L147)** Keep full replacement and the more usable two-share rule which preserves the original split even with syntactically distinct old contents. Derive halves as here. Discard and existential reacquisition deserve a shared helper with the other named resources.

> `ghostVar_update`, `ghostVar_update_2`, `ghostVar_update_halves`, `ghostVar_persist`, `ghostVar_unpersist`


<a id="file-80"></a>

## [Lib/GhostMap.lean](../../no-step-index/NoStepIndex/Lib/GhostMap.lean)

**[1–74](../../no-step-index/NoStepIndex/Lib/GhostMap.lean#L1-L74)** Keep the named heap view and infer only the finite map representation from the base and key/value types. Explain that two map implementations at the same types need explicit selection. Scope the four notations.

> `GhostMapR`, `GhostMapIn`, `GhostMapIn.mk`, `GhostMapIn.toComponent`, `GhostMapIn.refl`, `GhostMapIn.left`, `GhostMapIn.right`, `ghostMapAuth`, `ghostMapElem`, `«term_↪●MAP{_}_»`, `«term_↪●MAP_»`, `«term_↪◯MAP[_]{_}_»`, `«term_↪◯MAP[_]_»`

**[75–157](../../no-step-index/NoStepIndex/Lib/GhostMap.lean#L75-L157)** These are the same fragment laws as points-to at a ghost name. Keep each public name for search. Align combination priority with points-to and test equal and merely provably equal contents. The inequality rule is per name and key.

> `HasRank.ghostMapElem`, `ghostMapElem_persistent`, `ghostMapElem_op`, `ghostMapElem_fractional`, `asFractional_ghostMapElem`, `ghostMapElem_valid`, `ghostMapElem_valid_2`, `ghostMapElem_agree`, `ghostMapElem_combine`, `combineSepGives_ghostMapElem`, `combineSepAs_ghostMapElem`, `ghostMapElem_frac_ne`, `ghostMapElem_ne`, `ghostMapElem_persist`, `ghostMapElem_unpersist`

**[158–206](../../no-step-index/NoStepIndex/Lib/GhostMap.lean#L158-L206)** Keep separate fraction, validity, extensional agreement and discard laws for authority. The note citing Timeless next to a Persistent result is confusing. Explicitly distinguish the two properties and verify the correspondence in the porting table.

> `HasRank.ghostMapAuth`, `ghostMapAuth_persistent`, `ghostMapAuth_op`, `ghostMapAuth_fractional`, `asFractional_ghostMapAuth`, `ghostMapAuth_valid`, `ghostMapAuth_valid_2`, `ghostMapAuth_agree`, `ghostMapAuth_persist`, `ghostMapAuth_unpersist`

**[207–260](../../no-step-index/NoStepIndex/Lib/GhostMap.lean#L207-L260)** Both orders of automatic lookup are useful. Keep fractional lookup separate from full insertion, deletion and change. Compare the delete-then-insert proof with direct heap replacement and centralize the underlying view lemma.

> `ghostMap_lookup`, `combineSepGives_ghostMapAuth_ghostMapElem`, `combineSepGives_ghostMapElem_ghostMapAuth`, `ghostMap_insert`, `ghostMap_insert_persist`, `ghostMap_delete`, `ghostMap_update`

**[261–316](../../no-step-index/NoStepIndex/Lib/GhostMap.lean#L261-L316)** Preserve bulk inclusion, disjoint insertion, persistent insertion, subtraction and same-domain change. Explain left-biased union in the last postcondition. Only the actual bulk updates demand decidable keys.

> `ghostMap_lookup_big`, `ghostMap_insert_big`, `ghostMap_insert_persist_big`, `ghostMap_delete_big`, `ghostMap_update_big`

**[317–350](../../no-step-index/NoStepIndex/Lib/GhostMap.lean#L317-L350)** Empty allocation needs no decidability. General allocation via disjoint insertion supplies the elements too. Keep strong, avoidance-list and unconstrained variants and a separate empty shortcut.

> `ghostMap_alloc_strong_empty`, `ghostMap_alloc_strong`, `ghostMap_alloc_cofinite`, `ghostMap_alloc`, `ghostMap_alloc_empty`


<a id="file-81"></a>

## [Lib/MonoNat.lean](../../no-step-index/NoStepIndex/Lib/MonoNat.lean)

**[1–77](../../no-step-index/NoStepIndex/Lib/MonoNat.lean#L1-L77)** Keep discarded authority distinct from persistent lower bounds. Both duplicate but only the former fixes a value. Make that distinction in the notation documentation. The fractional adapters correctly apply to owned authority only.

> `monoNatAuth`, `monoNatLb`, `«term_↪●MN{_}_»`, `«term_↪●MN_»`, `«term_↪●MN□_»`, `«term_↪◯MN_»`, `HasRank.monoNatAuth`, `HasRank.monoNatLb`, `monoNatAuth_persistent`, `monoNatLb_persistent`, `monoNat_auth_op`, `monoNatAuth_fractional`, `asFractional_monoNatAuth`

**[78–116](../../no-step-index/NoStepIndex/Lib/MonoNat.lean#L78-L116)** Keep agreement with joint validity, exclusivity, lower-bound comparison, extraction and weakening. Add reverse-order combination for symmetry with `GhostMap`. The zero rule needs an update even at an arbitrary name because ownership inserts a unit.

> `monoNat_auth_agree`, `monoNat_auth_exclusive`, `monoNat_auth_lb_valid`, `combineSepGives_monoNatAuth_monoNatLb`, `monoNat_lb_get`, `monoNat_lb_le`, `monoNat_lb_zero`

**[117–150](../../no-step-index/NoStepIndex/Lib/MonoNat.lean#L117-L150)** Allocation and growth return a duplicable witness alongside the authority. Preserve that postcondition and monotone update requirement. Keep the two discard conversions grouped with authority operations.

> `monoNat_alloc_strong`, `monoNat_alloc_cofinite`, `monoNat_alloc`, `monoNat_update`, `monoNat_persist`, `monoNat_unpersist`


<a id="file-82"></a>

## [HeapLang/Basic.lean](../../no-step-index/NoStepIndex/HeapLang/Basic.lean)

**[1–46](../../no-step-index/NoStepIndex/HeapLang/Basic.lean#L1-L46)** Document the difference between a missing cell and a present freed cell. State interpretation uses the heap projection alone. Forked threads must stay safe but need no result property. Both facts explain the rank-zero instance.

> `HeapLangIn`, `heapLangProgramG`, `stateInterp_eq`, `heapLangProgramRank`

**[47–78](../../no-step-index/NoStepIndex/HeapLang/Basic.lean#L47-L78)** Keep the explicit beta wrapper for guarding claims. Scope the four points-to forms as done here. The operator exports serve upstream printing and could move to an optional notation import to limit short-name collisions.

> `purePrimStep_beta`, `HeapLangNotation.«term_↦{_}_»`, `HeapLangNotation.«term_↦_»`, `HeapLangNotation.«term_↦□_»`, `HeapLangNotation.«term_↦#_»`


<a id="file-83"></a>

## [HeapLang/Array.lean](../../no-step-index/NoStepIndex/HeapLang/Array.lean)

**[1–58](../../no-step-index/NoStepIndex/HeapLang/Array.lean#L1-L58)** Keep list-indexed ownership with arbitrary discardable fractions and both scoped forms. Supply an explicit persistence instance for a discarded array if clients must currently unfold to infer it. Zero rank follows pointwise.

> `array`, `HeapLangNotation.«term_↦∗{_}_»`, `HeapLangNotation.«term_↦∗_»`, `array_fractional`, `asFractional_array`, `HasRank.array`

**[59–89](../../no-step-index/NoStepIndex/HeapLang/Array.lean#L59-L89)** Nil and singleton are normalization rules. Append and cons isolate pointer arithmetic. Share offset associativity across the proofs. Keep the high-priority head frame and check it on symbolic lists.

> `array_nil`, `array_singleton`, `array_app`, `array_cons`, `frame_array_cons`

**[90–105](../../no-step-index/NoStepIndex/HeapLang/Array.lean#L90-L105)** The general accessor allows an arbitrary replacement provided the same share is returned. It confers no independent write permission. Retain the same-content shortcut and hide the list update identity.

> `update_array`, `set_getElem?_self`, `update_array_read`

**[106–132](../../no-step-index/NoStepIndex/HeapLang/Array.lean#L106-L132)** The map-to-range and range-to-array steps justify the allocation API. Both inductions are reversible. Supply equivalences if clients need to split a replicated block again.

> `pointsTo_seq_array`, `allocCells_toSeq_pointsTo`


<a id="file-84"></a>

## [HeapLang/Laws.lean](../../no-step-index/NoStepIndex/HeapLang/Laws.lean)

**[1–63](../../no-step-index/NoStepIndex/HeapLang/Laws.lean#L1-L63)** Excellent factoring through a pre-fixed point. Keep the private no-fork post helper. The conversion from base to primitive steps depends on reducibility. It could serve other evaluation-context languages if lifted out of HeapLang.

> `post_value`, `wpPre_fold_lift_atomic_base_step`

**[64–123](../../no-step-index/NoStepIndex/HeapLang/Laws.lean#L64-L123)** Keep read at any fraction, full store, and fresh allocation with a universal continuation. The rules prove progress and handle every possible result. Extract the repeated lookup inversion into a named lemma.

> `wpPre_fold_load`, `wpPre_fold_store`, `wpPre_fold_alloc`

**[124–207](../../no-step-index/NoStepIndex/HeapLang/Laws.lean#L124-L207)** Fork returns unit while requiring the child at full mask. Free retains a fragment at none and does not remove a key. Exchange and integer fetch-add both return the old content. Factor the repeated state reconstruction.

> `wpPre_fold_fork`, `wpPre_fold_free`, `wpPre_fold_xchg`, `wpPre_fold_faa`

**[208–259](../../no-step-index/NoStepIndex/HeapLang/Laws.lean#L208-L259)** Keep the two compare-exchange cases separate. Failure only reads, success needs full ownership, both need comparison safety. The reduct proof uses equality of the actual old value to determine the Boolean flag.

> `wpPre_fold_cmpXchg_fail`, `wpPre_fold_cmpXchg_suc`

**[260–341](../../no-step-index/NoStepIndex/HeapLang/Laws.lean#L260-L341)** All nine specializations keep both hypotheses and arbitrary ambient calls. Retain the names for tactics. The extra contextual fork rule is substantive because it advances the guard on both continuations. Explain why ordinary bind plus the simpler fork rule does not expose this.

> `gwp_alloc`, `gwp_load`, `gwp_store`, `gwp_free`, `gwp_xchg`, `gwp_faa`, `gwp_cmpXchg_fail`, `gwp_cmpXchg_suc`, `gwp_fork`, `gwp_fork_ctx`

**[342–435](../../no-step-index/NoStepIndex/HeapLang/Laws.lean#L342-L435)** Positive length is necessary for allocation. The six list-offset rules use exactly a successful lookup plus operation-specific conditions. Share their accessor proofs across correctness modes as here. A freed cell no longer fits the array predicate, explaining the absence of a simple free-offset analogue.

> `wpPre_fold_allocN`, `wpPre_fold_load_offset`, `wpPre_fold_store_offset`, `wpPre_fold_xchg_offset`, `wpPre_fold_faa_offset`, `wpPre_fold_cmpXchg_fail_offset`, `wpPre_fold_cmpXchg_suc_offset`

**[436–526](../../no-step-index/NoStepIndex/HeapLang/Laws.lean#L436-L526)** Keep the inferred-WP wrappers. The Fin-indexed rules buy automatic bounds proofs while retaining integer-content and comparison obligations. Move the list-to-vector transports into shared pre-fixed laws for reuse in Total.

> `gwp_allocN`, `gwp_load_offset`, `gwp_store_offset`, `gwp_xchg_offset`, `gwp_faa_offset`, `gwp_cmpXchg_fail_offset`, `gwp_cmpXchg_suc_offset`, `gwp_allocN_vec`, `gwp_load_offset_vec`, `gwp_store_offset_vec`, `gwp_xchg_offset_vec`, `gwp_faa_offset_vec`, `gwp_cmpXchg_fail_offset_vec`, `gwp_cmpXchg_suc_offset_vec`


<a id="file-85"></a>

## [HeapLang/Total.lean](../../no-step-index/NoStepIndex/HeapLang/Total.lean)

**[1–73](../../no-step-index/NoStepIndex/HeapLang/Total.lean#L1-L73)** Retain the parallel primitive names. The total fork premise requires child termination even with trivial result. All wrappers use only one unfolding direction. A shared fold lemma would make the dependence clearer.

> `twp_alloc`, `twp_load`, `twp_store`, `twp_free`, `twp_xchg`, `twp_faa`, `twp_cmpXchg_fail`, `twp_cmpXchg_suc`, `twp_fork`

**[74–167](../../no-step-index/NoStepIndex/HeapLang/Total.lean#L74-L167)** The list versions preserve read shares, comparison restrictions and the positive size check. Keep parity with partial laws. The vector conversions are duplicated nearly verbatim and are the better target for deduplication than the short statements.

> `twp_allocN`, `twp_load_offset`, `twp_store_offset`, `twp_xchg_offset`, `twp_faa_offset`, `twp_cmpXchg_fail_offset`, `twp_cmpXchg_suc_offset`, `twp_allocN_vec`, `twp_load_offset_vec`, `twp_store_offset_vec`, `twp_xchg_offset_vec`, `twp_faa_offset_vec`, `twp_cmpXchg_fail_offset_vec`, `twp_cmpXchg_suc_offset_vec`

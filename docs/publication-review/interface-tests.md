# Proof mode and interface tests

[Review](README.md) · [Index](index.md) · Names below are grouped by source location.

An accepted example documents a useful path through elaboration. A rejected example tests a boundary only when the failure is attributable to that boundary. For printer fixtures, pair representative snapshots with a second elaboration where the types, masks, knowledge and slot choices are compared. For tactics, assert the resources and hypotheses that must remain after the step.

<a id="file-173"></a>

## [Tests/HeapLang/ProofMode.lean](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofMode.lean)

**[1–81](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofMode.lean#L1-L81)** Keep the isolated pure tactics and the three WP variants. The undecided operator case checks the position of the side condition. Document that ordering alongside the different allocation order.

> `Tests.HeapLang.ProofMode.succ`

**[82–134](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofMode.lean#L82-L134)** The trace guards elimination of residual substitution under assert and stuck. Prefer a structural guard on the reduced expression to copying the full environment. Keep the named call, sequence, projections, injection and closure cases for redex selection.

**[135–169](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofMode.lean#L135-L169)** Good pair of arithmetic tests for resolved and unresolved conditions. Keep the nested WP post at a value. It guards against accidentally simplifying a second goal.

**[170–256](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofMode.lean#L170-L256)** Retain the sequential heap test in both modes and unnamed partial allocation. Remove “with `wp_free`” from line 215, which only tests the exchanges. Free is separate. The undecided comparison branches use an unchanged value. Add a different replacement so a stale success resource fails.

**[257–320](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofMode.lean#L257-L320)** Keep the general free, persistent failed comparison, fractional load and persistence followed by repeated reads. Fork has three useful variants. Assert the full child mask explicitly where pure arithmetic alone would also work under E.

**[321–371](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofMode.lean#L321-L371)** Array tests cover offsets, fractional preservation, positivity inferred or deferred and vector indexing. This is good client documentation for when to use `wp_apply` for a load.

**[372–449](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofMode.lean#L372-L449)** The increment wand and smart/non-smart applications are a reusable example of resource threading. Keep paired explicit and implicit binds for the guard distinction and the curried call test.

> `Tests.HeapLang.ProofMode.incr`, `Tests.HeapLang.ProofMode.incr_spec`, `Tests.HeapLang.ProofMode.add`

**[450–508](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofMode.lean#L450-L508)** Entailment at total WP and partial rules at g or bottom test distinct application paths. Keep them. The deliberately unused mask premise below is a tactic fixture and should stay test-local.

> `Tests.HeapLang.ProofMode.incr_twp`, `Tests.HeapLang.ProofMode.incr_pwp`

**[509–578](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofMode.lean#L509-L578)** Valuable tests of delayed synthesis. The mask, `IntoSep` and `IntoPure` examples each become determined at different times. Prefer checking final goals to checking internals of metavariable scheduling.

> `Tests.HeapLang.ProofMode.masked_spec`, `Tests.HeapLang.ProofMode.split_spec`, `Tests.HeapLang.ProofMode.gwp_mask_mono_pure`

**[579–619](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofMode.lean#L579-L619)** Keep the explicit hole and omitted premise forms. Structural and named-goal checks prove that the resource inferred later reached the Lean premise. These deserve a short proof-mode manual entry.

> `Tests.HeapLang.ProofMode.exchange_spec`

**[620–674](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofMode.lean#L620-L674)** `True`, `emp` and a reducible alias have intentionally different automation. State the exact syntactic policy in the tactic docs. The final comment saying “only `True`” omits the `emp` case.

> `Tests.HeapLang.ProofMode.true_spec`, `Tests.HeapLang.ProofMode.emp_spec`, `Tests.HeapLang.ProofMode.trueByDef`, `Tests.HeapLang.ProofMode.trueByDef_spec`

**[675–758](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofMode.lean#L675-L758)** Keep the two reduct checks. The cofix tests cover spatial transfer, named multiple variables and dependent generalization. Replace the long trace preamble with a smaller assertion on the generalized hypothesis and test an attempted premature recursive call.

> `Tests.HeapLang.ProofMode.gwp_pure_step_reduct`, `Tests.HeapLang.ProofMode.count`

**[759–823](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofMode.lean#L759-L823)** Sibling invariants, an atomic load, automatic store closure and raw-label access through an abbreviated namespace exercise different dispatch paths. Add a repeated namespace ambiguity case.

> `Tests.HeapLang.ProofMode.cellN`

**[824–854](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofMode.lean#L824-L854)** Equal-mask accessors legitimately allow arbitrary expressions. Keep the direct instance tests next to a mask-changing refusal. The trivial extension test should also exercise a client outside the implementation namespace.


<a id="file-174"></a>

## [Tests/HeapLang/ProofModeErrors.lean](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofModeErrors.lean)

**[1–78](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofModeErrors.lean#L1-L78)** Preserve the off-target namespace and trivial errors. Keep value, missing, fractional and discarded ownership cases. Add a fully owned wrong-content case such as the checked fetch-and-add failure and a full share represented by two hypotheses.

**[79–110](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofModeErrors.lean#L79-L110)** Evaluation-order refusal is important. The regular and smart application failures pin the last attempted location. Prefer reporting the nearest matching expression when later attempts merely reach a value.

**[111–145](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofModeErrors.lean#L111-L145)** Keep literal, contextual and wrong-type count errors distinct. Add rejection of cofix at a total triple and a recursive application before progress. The existing malformed target is a masked update.

**[146–182](../../no-step-index/NoStepIndex/Tests/HeapLang/ProofModeErrors.lean#L146-L182)** Useful strict side-condition and no-pure-step tests. The final invariant example is positive. Check the residual mask condition without relying on a nested instance tuple if possible.


<a id="file-175"></a>

## [Tests/Interface/Par.lean](../../no-step-index/NoStepIndex/Tests/Interface/Par.lean)

**[1–64](../../no-step-index/NoStepIndex/Tests/Interface/Par.lean#L1-L64)** A practical front-door version of `HeapLangBasic.par`. Keep it at arbitrary S. Offer one shared program definition with independent proofs to make comparison easier. The result deliberately allows either read.

> `Tests.Interface.Par.par`, `Tests.Interface.Par.parN`, `Tests.Interface.Par.parBody`, `Tests.Interface.Par.par_wp`

**[65–79](../../no-step-index/NoStepIndex/Tests/Interface/Par.lean#L65-L79)** The open-allocation test immediately closes. Add a proof using the intermediate handle or a disjoint allocation to test exactly which namespace is removed.


<a id="file-176"></a>

## [Tests/Interface/Lock.lean](../../no-step-index/NoStepIndex/Tests/Interface/Lock.lean)

**[1–46](../../no-step-index/NoStepIndex/Tests/Interface/Lock.lean#L1-L46)** Promote the acquire and release consequence rules to Lock. They adapt the resource at use while preserving the identity of the protected code. Both conversions need a single wand. I checked both proofs without the boxes. Keep reusable conversions as corollaries.

> `Tests.Interface.Lock.acquire_spec_wand`, `Tests.Interface.Lock.release_spec_wand`


<a id="file-177"></a>

## [Tests/Interface/Var.lean](../../no-step-index/NoStepIndex/Tests/Interface/Var.lean)

**[1–65](../../no-step-index/NoStepIndex/Tests/Interface/Var.lean#L1-L65)** Good extension example. The direct structure instance controls search. Keep the two rank-successor witnesses, fresh allocation, exact agreement and joint update in a generic library section. Rank change would require a different representation.

> `Tests.Interface.Var.VarF`, `Tests.Interface.Var.VarF.instUCMRA`, `Tests.Interface.Var.auth`, `Tests.Interface.Var.frag`, `Tests.Interface.Var.auth_hasRank`, `Tests.Interface.Var.frag_hasRank`, `Tests.Interface.Var.alloc`, `Tests.Interface.Var.agree`, `Tests.Interface.Var.update`

**[66–131](../../no-step-index/NoStepIndex/Tests/Interface/Var.lean#L66-L131)** The client stores an arbitrary rank-s carrier and proves agreement twice to recover the cell. Extract the repeated lift of the representation. The needed rank in the bound is the successor of s. The zero corollary relies on the signature bound including one.

> `Tests.Interface.Var.varClient`, `Tests.Interface.Var.varN`, `Tests.Interface.Var.varBody`, `Tests.Interface.Var.cell`, `Tests.Interface.Var.varClient_wpAt`, `Tests.Interface.Var.varClient_wp`


<a id="file-178"></a>

## [Tests/Interface/Extended.lean](../../no-step-index/NoStepIndex/Tests/Interface/Extended.lean)

**[1–67](../../no-step-index/NoStepIndex/Tests/Interface/Extended.lean#L1-L67)** Preserve the abstract instance smoke test. An explicit projection per failed synthesis would be easier to diagnose than the long conjunction. The mixed mailbox signature tests a node, resource and ghost extension together.

> `Tests.Interface.Extended.mailSig`

**[68–103](../../no-step-index/NoStepIndex/Tests/Interface/Extended.lean#L68-L103)** Keep the adequate clients and independent ask signature. The fact projection and injection rules are useful generic laws to share with Sums. This fixture proves no interference for these particular added components.

> `Tests.Interface.Extended.varClient_adequate`, `Tests.Interface.Extended.factSig`, `Tests.Interface.Extended.factClaim`, `Tests.Interface.Extended.known_fact`, `Tests.Interface.Extended.fact_of_known`

**[104–155](../../no-step-index/NoStepIndex/Tests/Interface/Extended.lean#L104-L155)** The invariant renews a true fact after store and eliminates it after load. The final existential result intentionally forgets exact value. Prefer a small derived pure-existential closing rule over repeating the wand conversion.

> `Tests.Interface.Extended.evenN`, `Tests.Interface.Extended.evenCell`, `Tests.Interface.Extended.evenClient`, `Tests.Interface.Extended.evenClient_wp`, `Tests.Interface.Extended.evenClient_adequate`

**[156–195](../../no-step-index/NoStepIndex/Tests/Interface/Extended.lean#L156-L195)** Keeping a variable at omega exercises a strictly larger bound. This section exports a WP only. Add a closing instance to match the file header. Preserve the missing-resource failure and duplicate heap priority test, supplemented by a definitional projection check.

> `Tests.Interface.Extended.omegaSig`, `Tests.Interface.Extended.varClient_omega_wp`


<a id="file-179"></a>

## [Tests/Interface/Total.lean](../../no-step-index/NoStepIndex/Tests/Interface/Total.lean)

**[1–54](../../no-step-index/NoStepIndex/Tests/Interface/Total.lean#L1-L54)** Keep the total syntax at arbitrary E and all G with the stronger unit post. This is the interface counterpart of the lower-level countdown. A proof by induction on n is the right generality here.

> `Tests.Interface.Total.countdown`, `Tests.Interface.Total.countdown_spec`


<a id="file-180"></a>

## [Tests/Interface/Saved.lean](../../no-step-index/NoStepIndex/Tests/Interface/Saved.lean)

**[1–61](../../no-step-index/NoStepIndex/Tests/Interface/Saved.lean#L1-L61)** The descriptions of physical ownership and known calls can be saved without resources. Keep equality, full update with persistence and two-half update. Expose that `saved_write`'s input location is absent from the conclusion since the first description was overwritten.

> `Tests.Interface.Saved.saved_pointsTo`, `Tests.Interface.Saved.runs`, `Tests.Interface.Saved.saved_runs`, `Tests.Interface.Saved.saved_write`, `Tests.Interface.Saved.saved_halves`

**[62–102](../../no-step-index/NoStepIndex/Tests/Interface/Saved.lean#L62-L102)** By contrast the stored update allocating the invariant needs the actual cell. Keep the three-stage client. The final nested-handle extraction works without disjointness since only the outer invariant opens.

> `Tests.Interface.Saved.cellN`, `Tests.Interface.Saved.storedInv`, `Tests.Interface.Saved.storedInv_known`, `Tests.Interface.Saved.storedInv_run`, `Tests.Interface.Saved.load_wp`, `Tests.Interface.Saved.stored_handle`


<a id="file-181"></a>

## [Tests/Interface/Linking.lean](../../no-step-index/NoStepIndex/Tests/Interface/Linking.lean)

**[1–56](../../no-step-index/NoStepIndex/Tests/Interface/Linking.lean#L1-L56)** The alias and twice proof repeat Ambient at the signature's generalized WP. Either reuse the earlier theorem or identify which tactic behavior requires replay. Keep arbitrary G and E for the external client.

> `Tests.Interface.Linking.incrSpec`, `Tests.Interface.Linking.twice_wp`

**[57–82](../../no-step-index/NoStepIndex/Tests/Interface/Linking.lean#L57-L82)** Two applications and actual closure illustrate how empty ordinary calls embed into the signature WP. Document that this logical theorem at arbitrary G is not an operational closing rule.

> `Tests.Interface.Linking.client_wp`, `Tests.Interface.Linking.client_closed`


<a id="file-182"></a>

## [Tests/Interface/Iterate.lean](../../no-step-index/NoStepIndex/Tests/Interface/Iterate.lean)

**[1–66](../../no-step-index/NoStepIndex/Tests/Interface/Iterate.lean#L1-L66)** A good public example of a higher-order precondition. Nonnegative n counts calls and nonnegative m establishes the first precondition. Guarded recursion preserves the persistent contract. Add a more general invariant-on-iterates law and a total version if this becomes a library.

> `Tests.Interface.Iterate.iter`, `Tests.Interface.Iterate.iter_spec`


<a id="file-183"></a>

## [Tests/Interface/Adequacy.lean](../../no-step-index/NoStepIndex/Tests/Interface/Adequacy.lean)

**[1–57](../../no-step-index/NoStepIndex/Tests/Interface/Adequacy.lean#L1-L57)** Parallel load tests are reasonable. The singleton points-to extraction, distinctness and domain proof repeat lower-level plumbing. Derive a public one-location adequacy wrapper that takes the actual lookup equality.

> `Tests.Interface.Adequacy.load`, `Tests.Interface.Adequacy.load_wpAt`, `Tests.Interface.Adequacy.load_twpAt`, `Tests.Interface.Adequacy.initial_pointsTo`, `Tests.Interface.Adequacy.initial_nodup`, `Tests.Interface.Adequacy.initial_allocated`

**[58–95](../../no-step-index/NoStepIndex/Tests/Interface/Adequacy.lean#L58-L95)** Separate return correctness from normalization in the names. The arbitrary-G countdown and closed allocation are good evidence for extending the combined total theorem to arbitrary G. Include an instance proving the resulting value as well.

> `Tests.Interface.Adequacy.load_adequate`, `Tests.Interface.Adequacy.load_terminates`, `Tests.Interface.Adequacy.countdown_terminatesAt`, `Tests.Interface.Adequacy.allocLoad`, `Tests.Interface.Adequacy.allocLoad_terminatesAt`


<a id="file-184"></a>

## [Tests/Interface/Printing.lean](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean)

**[1–101](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L1-L101)** Keep a representative default and explicit case for updates, update wands and each WP mode. These are output tests. Add round trips with distinct r and g and a noncanonical G.

**[102–146](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L102-L146)** The nested handles and the failing direct allocation arguments are valuable. Add the successful explicit code form for self-allocation too. Show that workaround in the public error.

**[147–203](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L147-L203)** The measured total forms, stored update, triple and native-`True` abbreviation check different syntax. Test a structural `True` that must retain its precondition. Compare reconstructed forms in addition to checking pretty text.

**[204–233](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L204-L233)** The two internal expansion guards are stronger than snapshots. Keep them. The total pair example drops `Bool` and `Int`. Require re-elaboration with those types before accepting that omission.

**[234–278](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L234-L278)** Good conservative cases for a continuation occurring in unexpected positions, a different final family and missing knowledge. Add a dependency hidden in a binder type. The rejection message for a boxed triple as code should suggest the corresponding known triple claim.

**[279–352](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L279-L352)** Preserve distinctions between empty calls, signature calls and unrelated calls, including a mismatched G. Add deliberately mismatched level, decoder and bound expressions. The false abbreviation in the evidence chapter slips past all these positive checks.

**[353–467](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L353-L467)** The direct signature, level and theory paths exercise distinct heads. Keep the family-as-function example and tests of primitive types, handle, total post and bound. Add a generic theory with different validities on the same level.

**[468–507](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L468-L507)** The standard and extended constructors need a nonstandard assignment case. Lines 483–506 already demonstrate loss of information. The typed two-signature form prints without its disambiguating type, although the untyped two-signature input is rejected just above it.

**[508–588](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L508-L588)** Preserve representative public displays of delayed lock initialization, acquire and release, callback, twice, recursive mailbox and both total styles. Check that canonical total and universally quantified total remain different on readback.

**[589–647](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L589-L647)** Saved and nested handles should keep the body names. Linking should retain the custom call specification until closure. Higher-order Twice and Iterate give useful nested triple examples. Prefer full statement tests for one representative per behavior.

**[648–696](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L648-L696)** All three knot forms matter. Generated knowledge, a stored rule and a total smaller-input hypothesis impose different obligations. Preserve the difference between known at G and a claim code that will be read at G.

**[697–772](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L697-L772)** The partial elimination, pure introduction and cofix snapshots guard which variables the client must supply. Avoid matching generated `autoParam` names and universe suffixes by exact text. Pair with typed applications inferring each omitted argument.

**[773–832](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L773-L832)** The family tests must preserve indexed masks and expressions. Keep both closing results, the general WP wand and consequence at two masks. Test consequence with actually different masks and a nontrivial frame.

**[833–884](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L833-L884)** Total elimination and measured introduction merit separate tests. Ensure the strict inequality and canonical conclusion survive, while letting local binder names change.

**[885–963](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L885-L963)** The fork trace catches the plain atomic subgoal and its reclosure. The state strings include incidental locals. Replace those with checks on the goal, mask and resource that changes at each step.

**[964–1061](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L964-L1061)** The concrete lock tests are good evidence that opening interprets R at G and successful CAS transfers the token. Keep the before-and-after views. Use fewer copies of full proof contexts.

**[1062–1138](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L1062-L1138)** The transition from bottom to a guarded hypothesis is critical. Preserve both states. The failure at a plain WP concerns applying this relative rule. Canonical elimination into plain remains possible by another theorem. Remove numbered metavariables from that diagnostic test.

**[1139–1204](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L1139-L1204)** The generated-knowledge traces and the concrete post and pre tests protect delayed meaning inference. Keep a test where the precondition is exposed as a pure goal.

**[1205–1275](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L1205-L1275)** The two generic openings test selection by name and namespace, and the callback body tests nested quantification. Assert that the closing wand restores the same G. The exact synthesized variable name x is incidental.

**[1276–1407](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L1276-L1407)** Keep the spatial specialization and higher-order input traces. Distinguish displaying a boxed internal triple under a binder from its unboxed body after introduction. Split the goals suite from forms and rule snapshots.


<a id="file-185"></a>

## [Tests/Interface/Codes.lean](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean)

**[1–57](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L1-L57)** Strong structural guards for precedence, leaves, native fallback and the explicit `iprop` escape. Add paired guards for one proposition admitting both `HasRank` and `HasCode`. The choice can affect the stored tag.

**[58–86](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L58-L86)** Keep typed, inferred, grouped and carrier binders, list, propositional and dependent conditionals and pointwise families. Add an unused typed binder and a dependent branch that uses the proof argument.

**[87–151](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L87-L151)** Association and escaping are semantically relevant. Keep the invariant rendering tests and native escape. Re-read and compare the AST. The typed data quantifiers here all have usable occurrences, missing the domain-erasure bug.

**[152–207](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L152-L207)** The output should expand to meanings, in particular the supplied P and Q, known at G and a handle independent of G. Most of these checks can assert the inferred expression with a typed example. Preserve distinct ordinary and dependent conditional cases.

**[208–250](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L208-L250)** The arbitrary-form fallback to pred is sound. The carrier cases still show child pred despite native leaves. Test an explicit meaning for these if readable goals are a priority. Keep the rank-zero abbreviation test under a second binder.

> `Tests.Interface.Codes.pointsToZero`

**[251–359](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L251-L359)** The local handle and rfl test compare written and named bodies. The traces and two allocations exercise interpretation at opening and explicit code arguments in tactics and terms. A structural test plus a single live opening would preserve most of this coverage.

> `Tests.Interface.Codes.isLock`

**[360–404](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L360-L404)** The abstract lock API gives `HasCode`. It does not imply that all implementations lack a fitting rank. The coercion tests and handle-in-handle examples guard structural use when rank is unavailable. Retain the explicit proposition annotation case.

**[405–472](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L405-L472)** Keep preservation of handle names, persistent conjunction and the existential opening and reclosure. The nested acquisition is an especially short public example showing why a named meaning is needed.

**[473–526](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L473-L526)** The form equality relies on persistence for the additive-to-separating conversion. Keep this syntactic check and the coverage of both concrete and abstract handles, including the linear join handle. Add a meaning assertion for each counter under a signature containing only its own component.

**[527–576](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L527-L576)** The constructor equality is a better protection than checking the inferred names. Retain the actual opening and reclosure of the persistent universal claim.

**[577–647](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L577-L647)** All wrapper fixtures serve the same transparency experiment. Keep a case per constructor, with two layers where search previously failed. Use a truly dependent conditional and an opaque definition as controls.

> `Tests.Interface.Codes.again`, `Tests.Interface.Codes.nativeCode`, `Tests.Interface.Codes.pureCode`, `Tests.Interface.Codes.claimCode`, `Tests.Interface.Codes.invCode`, `Tests.Interface.Codes.sepCode`, `Tests.Interface.Codes.wandCode`, `Tests.Interface.Codes.orCode`, `Tests.Interface.Codes.boxCode`, `Tests.Interface.Codes.existsCode`, `Tests.Interface.Codes.forallCode`, `Tests.Interface.Codes.existsTyCode`, `Tests.Interface.Codes.forallTyCode`, `Tests.Interface.Codes.listCode`, `Tests.Interface.Codes.iteCode`, `Tests.Interface.Codes.diteCode`, `Tests.Interface.Codes.counterCode`, `Tests.Interface.Codes.boundCode`

**[648–744](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L648-L744)** The three-way repetitions for native, pure, claim, invariant, sep, wand, disjunction and box test generic and concrete specialization. Compare inferred predicates to expressions and keep a few printed diagnostics. The important variation is whether G occurs.

**[745–807](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L745-L807)** The data, type-code and finite-list families test higher-order instantiation. The repeated full points-to in the list is intentionally a syntax test. Use distinct locations for any semantic example.

**[808–881](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L808-L881)** Keep conditional reductions under aliases and the specialized family of counters. Test each actual counter separately. The mock bound zero is trivial, so add a symbolic bound if testing arithmetic use.

**[882–938](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L882-L938)** Missing rank, out-of-bound rank and missing code are different diagnostics. Use “could not infer” for synthesis failure. The negated handle test gives no proof of its minimal rank. A new extension may supply a code.

**[939–1005](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L939-L1005)** Keep unsupported connective, later, unapplied family, wrong target and universe errors. Replace numbered metavariables with a stable type-domain diagnostic. Explain why a native proposition under conjunction works where a raw Code argument fails.

**[1006–1035](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L1006-L1035)** Direct rule application and tactic application fail at different layers for the same reason. Show explicit coercion and code in the first error. A low-level `IntoWand` failure sends clients to the wrong part of the proof.

**[1036–1086](../../no-step-index/NoStepIndex/Tests/Interface/Codes.lean#L1036-L1086)** Keep parity of explicit and notation diagnostics and the final successful type ascription. Share the explanation for the two failures with the preceding section and avoid matching unstable metavariable numbering.


<a id="file-186"></a>

## [Tests/Interface/ClaimFamily.lean](../../no-step-index/NoStepIndex/Tests/Interface/ClaimFamily.lean)

**[1–41](../../no-step-index/NoStepIndex/Tests/Interface/ClaimFamily.lean#L1-L41)** The two branch bodies are separately written, but the pure step theorem checks their connection to the programs. Keep the pair layout explicit. A shared selector could shorten the source if it still reduces by `pure_step`.

> `Tests.Interface.ClaimFamily.member`, `Tests.Interface.ClaimFamily.memberBody`, `Tests.Interface.ClaimFamily.member_beta`, `Tests.Interface.ClaimFamily.pairArg`

**[42–67](../../no-step-index/NoStepIndex/Tests/Interface/ClaimFamily.lean#L42-L67)** Good family-inference regression. The claim carries nonnegative ownership and the next call gets n minus one. The coinductive proof establishes partial correctness, even though total correctness is available by a natural measure. Include a unit return in the post for a stronger test.

> `Tests.Interface.ClaimFamily.member_known`

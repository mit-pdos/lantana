# Publication review of NoStepIndex

Reviewed [the prototype](../../no-step-index/) on `agent/no-step-index-theory` at `c82abbd7289bdd4115a71a73fe752dbd5fd82595`. This is a review of the existing development. All proposed changes below are recommendations.

**Keep the mathematical core. Hold the public interface until the printed statements, import behavior and claims about the examples are corrected.** The strongest reason to publish is the combination of exact storage, consistent knowledge for arbitrary validity, and an execution theorem with an explicit account of when a recursive specification may be used. The strongest reason to wait is that a reader can see two provably different bounds printed as the same term. There are also places where the text attributes a semantic impossibility to a failed instance search, or a behavioral guarantee to a safety specification.

I found no counterexample to the four closing theorems as stated. The [full gate and axiom scan](evidence.md) passed. Several of the most important findings below are themselves small Lean theorems. They distinguish what was proved from what a reader might infer.

[Find a file](index.md) · [Reproduce the checks and counterexamples](evidence.md) · [Review the package and scripts](package.md)

## Decisions before release

### 1. Make the printed theorem trustworthy

**Confirmed misprint.** [`sigOfLevel?`](../../no-step-index/NoStepIndex/HeapLang/Sig/Printing.lean#L39-L75) recovers the signature of a constructed level from its first argument alone. Take the resources of `S`, choose no extra fragments, and set the rank to zero. The printer displays the resulting bound as `S.bound`. It prints the actual `S.bound` identically. Every `S` has rank at least ω, and [Lean proves the bounds unequal](evidence.md#two-provably-different-bounds-both-print-as-sbound). This affects how users read goals and copy terms. Kernel conversion remains sound.

* Verify the entire reconstructed projection before abbreviating the level, theory, decoder or knowledge. Fall back to the expanded term on uncertainty. Do this without assigning metavariables. Apply the same standard to inferred slots, masks, ambient calls and program interpretations. See the [printer review](interface.md#file-96).
* Preserve binder domains and signature annotations when needed. An [unused existential over Nat or Bool](evidence.md#copying-printed-binders) prints identically and the untyped result fails to elaborate. A [test with two signatures](../../no-step-index/NoStepIndex/Tests/Interface/Printing.lean#L483-L506) demonstrates why an explicit annotation can matter.
* Keep golden messages for readability. For a smaller set of representative terms, also elaborate the printed text in the original context. Compare bounds and indices, including `Code.form`, before comparing logical meanings. Require a conservative fallback for the unequal pair.

### 2. Make importing a library a deliberate choice

[`import NoStepIndex`](../../no-step-index/NoStepIndex.lean) exports the 89 modules of tests, limits and examples as well as the 116 modules in [`NoStepIndex.Core`](../../no-step-index/NoStepIndex/Core.lean). This changes instance search. For example, [Naturals](model-tests.md#file-128) installs a rank on `Nat` and [TaskQueue.Closed](../../no-step-index/NoStepIndex/Examples/TaskQueue/Closed.lean#L25-L43) chooses the mailbox for `TaskQueue heapSig`. Two example aliases for the token extension also install lock instances. Even Core imports all extensions and concrete libraries.

Give the conventional import a documented client surface. Keep a separate build target importing the exhaustive suite, with local or scoped implementation choices in the examples. Update the [root checks and scanners](package.md) together. As a downstream test, import just the supported surface, instantiate a signature, choose a lock and prove one triple. Check that the example mailbox and test rank are absent. Repeat with the desired instances explicitly imported. The same proof should work without depending on the order in which examples were compiled.

### 3. State which knowledge permits execution

| What the reader has | What it buys |
|---|---|
| `Generated V G` | Induction and the comparisons `known V ≤ G` and `known V ≤ V G`. The empty meet gives top. |
| `Consistent V G` | The implication `G ≤ V G`. For a call family this is the premise used to discharge its licences, with ambient calls still to account for. |
| `S.wpAt G` | Partial reasoning in a world where the selected claims of `G` are available. A relative proof alone need not imply safety. |
| `S.theory.wpAt G` | Plain reasoning with the specified ambient calls only. The standard signature chooses the empty specification. |
| `S.known` | A generated, consistent choice. At the standard signature the partial closing theorem uses this choice, full mask, initialization and the indicated postcondition. |
| `S.twpAt G` | The total WP does not grant the partial call licence. For a pure result at full mask, safety and strong normalization can be extracted at arbitrary `G`. |

The [checked boundary case](evidence.md#the-two-closing-boundaries) proves the relative partial WP of **every nonvalue with postcondition False** at the generated all-true knowledge. This includes stuck expressions. The licence can be spent on the very expression under discussion. The current [partial closing theorem](interface.md#file-93) correctly avoids this. A proof *uniform over all generated families* may be specialized to the canonical one. A proof *at one generated family* generally cannot.

Put this distinction at the definitions and in the first proof tutorial. [Omitting the knowledge](interface.md#file-95) selects canonical knowledge for an ordinary standalone WP. An external triple quantifies over knowledge, and an internal triple requires it explicitly. A partial external triple also quantifies over both coinduction hypotheses. [`wp_start`](../../no-step-index/NoStepIndex/HeapLang/Sig/Triple.lean#L103-L128) currently searches for any occurrence of a total WP. The [checked examples](evidence.md#a-nested-total-wp-changes-how-a-partial-triple-opens) show that it accepts a disjunction and skips the usual introduction for a partial triple with a total precondition. Classify the final WP in the triple body.

### 4. Separate semantics, inference and choice of representation

| Point to correct | Decisive case | Proposed change |
|---|---|---|
| [Masked updates](../../no-step-index/NoStepIndex/Tests/Model/Ranks/RankInference.lean#L304-L335) | The [equal-mask True update](evidence.md#fit-can-hold-at-either-exceptional-bound) fits **every** rank at every bound. Even with arbitrary masks a positive target can cover a zero bound. | Label negative search tests as search tests. Add the direct proof beside them and cite the [genuine non-fit result](storage.md#file-28) with its postcondition. |
| [Rank of a WP](../../no-step-index/NoStepIndex/Examples/LockedCallback.lean#L1-L18) | [Nested](../../no-step-index/NoStepIndex/Tests/ProgramLogic/WeakestPre/Nested.lean#L25-L40) infers rank three for a body containing a bounded WP. | Give the state, decoder, call and post bounds. Explain why direct native storage at the intended rank is difficult in this example. |
| [Upper stratum](../../no-step-index/NoStepIndex/Tests/Model/Knowledge/Strata.lean#L24-L40) | `upper_zero` is vacuous. [Even zero is absent](evidence.md#even-zero-is-absent-from-the-upper-stratum) because validity at generated top rejects every successor test. | State emptiness, or change the zero clause and prove membership as well as the upper bound. |
| [Rank inference under an invariant](../../no-step-index/NoStepIndex/Tests/Model/Ranks/RankInference.lean#L104-L125) | A local upper bound on `emp` changes the rank in `invP`. The file proves the resulting predicates unequal. | Pin the rank in shared protocols. Show the inferred constructor and an explicit equivalent spelling. |
| [From propositions to codes](formula.md#file-65) | [Coercion and class-based conversion](evidence.md#one-proposition-two-tags) can give equal readings with distinct tags. [NoRewriteUnderHandle](model-tests.md#file-141) isolates the obstruction to general rewriting. | Publish one recommended construction per kind of leaf. Reuse the code itself as the identity of a protocol. Use conversion wands at the boundary. |

### 5. Name the guarantees of the verified libraries

The [queue class](libraries.md#file-112) transfers evidence that **if** a task is returned it can be run. [A checked implementation](evidence.md#a-queue-that-discards-every-task) discards every put and always takes the empty branch. This explains why a last-in-first-out [locked queue](libraries.md#file-113) and an overwriting [mailbox](libraries.md#file-114) both qualify. Keep this common contract for task safety. A stronger specification would need observable abstract contents, operations relating old and new contents, and a separate progress argument for eventual service. Even the [closed result 37](examples.md#file-196) cannot witness a successful take.

Apply the same test to the rest of the gallery. [TicketLock](libraries.md#file-101) supplies the lock rules without establishing FIFO service. [LockedCallback](examples.md#file-205) permits zero after the main call. [Quicksort](libraries.md#file-110) has a substantive sortedness and permutation specification conditional on return. Lead with [Landin’s knot](examples.md#file-188) and [EvenOdd](examples.md#file-198) to show exactly what changes when a total proof is added. Label each final result by its observable postcondition, whether it implies termination, and what remains internal to the logical proof.

## The theory worth presenting

### Two independent constructions and their intersection

**Storage.** Start with [the tower](foundations.md#file-9). The resource below `r` contains the entire base and precisely the ghost coordinates strictly below `r`. The first fact is why a stored assertion can mention the heap. The [header](../../no-step-index/NoStepIndex/Model/Tower/World.lean#L8-L19) says otherwise. The strict inequality is what makes recursion on carriers possible without a variance law on `GF`. Keep the projection, extension by units and gluing equations together. The proof for basic update needs to restore a tail after choosing a witness in the lower world.

The right representation theorem is [`fits_iff_exists_lift`](../../no-step-index/NoStepIndex/Model/Tower/Fits.lean#L63-L97), together with injectivity of `lift`. A predicate insensitive to the omitted part on valid worlds has a unique native representative. A literal support property of a resource is a useful sufficient premise for its ownership predicate. It has a different domain and purpose.

* For [native-only decoding](storage.md#file-17), storage at `r` is equivalent to `Fits r`.
* For a decoder reading native labels, fit at `r` still suffices. In general `Storable D r` means membership in the image of `D r`. An empty label family can miss even True.
* With stratification, storage at `r` implies fit at `succ r`. A named receipt can attain this bound. The [storage examples](model-tests.md#file-119) are an unusually short proof of why all three statements deserve to exist. A handle for a nonempty namespace has its own strict lower bound. An update also consumes mask resources at zero, which explains the positive target premise.

**Knowledge.** Present [`Generated`, `known` and `known_coind`](../../no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L25-L88) before BI. For an arbitrary endomap `V` of a complete lattice, close under `V` and arbitrary meets. The meet `K` of that class belongs to it, hence `V K` belongs to it and `K ≤ V K`. To derive `X ≤ K`, prove `X ≤ V Y` whenever `Y` is generated and `X ≤ Y`. The meet case of the induction is automatic. No step, positivity or continuity premise belongs in this theorem. The [monotone specialization](knowledge.md#file-49) recovers the ordinary greatest fixed point. The [robust formulation](knowledge.md#file-45) explains the choice of admissible inputs.

Two negative results have different force. The Boolean example rules out a greatest consistent element in general. The [HeapLang reader](logic-tests.md#file-171) rules out **any fixed point of the specified validity** in a concrete calls-only world. Publish the second alongside the first. The general [`plain_entails_iff`](../../no-step-index/NoStepIndex/Limits/ProgramLogic/PlainNotKnownTask.lean#L24-L66) says that, for a full-mask call, a formula interpreting `□ G a` and a rule running `G a` as the plain specification, the converse entailment holds exactly when `⊢ G a`. The proof opens and restores that invariant, then uses self-allocation. The reader can take a beta step on every heap, yet the next load can be stuck. A one-cell setup also establishes that the invariant can be obtained by update. This makes the [failure of fixedness](../../no-step-index/NoStepIndex/Limits/ProgramLogic/PlainNotKnownTask.lean#L182-L202) much more informative than an example with an immediately stuck call.

**Combination.** [`fits_generated`](knowledge.md#file-51) is the short proof to show in full. Pointwise fit is closed under arbitrary meets. Preservation by the selected validity therefore implies fit of every generated family and in particular of `known`. This is where rank bounds become relevant to consistent knowledge. It does not imply every interpretation is stratified. Likewise [`Code`](formula.md#file-61) pays for carrying both syntax and a presented predicate by proving their equation for every knowledge. Literal syntax survives storage, while the predicate makes the proof mode practical. [RecursiveMailbox](examples.md#file-202) shows a real use of an added node and its interpretation equation.

### What guards a program proof

Separate the order theorem just given from [generalized parameterized coinduction](foundations.md#file-3) for the partial WP. Bind, framing and mask manipulation are closure operations. After the appropriate step one can advance the guarded hypothesis. With empty hypotheses the fixed point can be exposed, and with no ambient call alternative the step is physical. The [partial rules](wp.md#file-36) carefully distinguish empty immediate hypotheses from an entirely closed proof.

In [`Claims.valid`](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L93-L124) the outer layer is `wpStep` against the ambient specification. It can use the physical rule, including value handling, or an ambient call. Only the continuation sees the additional licence. A pure reduction is a convenient sufficient guard in the common examples. A uniform requirement that every claim take a machine step would misdescribe this definition. Keep the [unguarded import refutation](logic-tests.md#file-168) adjacent to the rule it justifies. For same-rank import, pair the [successful uniform reader](logic-tests.md#file-163) with [failure of unrestricted transport](logic-tests.md#file-172). At higher ranks, specify exactly which prefix and reading are preserved.

The [adequacy proof](wp.md#file-41) establishes progress of each reachable thread and the head postcondition on return. The [total argument](wp.md#file-42) uses a least fixed point and accessibility of erased successors. A stuck configuration alone has no successors and is trivially strongly normalizing. Present safety and normalization together whenever claiming total correctness. The well-founded order on [total claims](knowledge.md#file-53), the storage rank, and the length of an execution play different roles.

Finally, qualify “without step index” once. Satisfaction here is a predicate of resources without a logical step counter. [`Pred.later`](../../no-step-index/NoStepIndex/Model/Logic/Pred.lean#L101-L102) implements the inherited BI field as constant True. The existing algebra interfaces still use indexed laws, and induction over finite executions still counts steps. The proofs of recursion and invariant access reveal what has been replaced.

## How I would refactor

1. **Protect observable statements first.** Add the small cases in [evidence](evidence.md) to dedicated tests. Turn the two deliberate elaboration failures into targeted diagnostic tests. Pin the bounds, tags and knowledge defaults through the supported import. Address the misleading output before refreshing snapshots.
2. **Keep genuine mathematical boundaries.** Retain a pure order library with the BI instances separately importable, the rank-polymorphic tower, and the knowledge construction independent of the language. Keep `DecBelow`, native reading, consistency, preservation of fit and well-foundedness as separate hypotheses where used. Clarify [`lfp` and `gfp`](foundations.md#file-2) for arbitrary maps. Negation on Prop yields True and False respectively from the defining meets and joins, neither a fixed point.
3. **Generalize where a proof already witnesses the gain.** [Two closure comparisons](evidence.md#two-weaker-order-laws-two-registry-witnesses-and-a-missing-inference-case) can drop target monotonicity. [Lock conversions](evidence.md#one-use-lock-conversions) need only one spatial wand. [Total closure](evidence.md#the-two-closing-boundaries) can give the paired result at arbitrary knowledge. Keep the convenient specializations. In contrast, preserve strict rank growth for the general promotion construction and the outer guard on relative calls.
4. **Separate chosen defaults from hypotheses of the model.** [`Sig`](interface.md#file-90) selects a small language, ordinals, a standard heap, a ground formula level of at least ω and a strong preservation condition for extensions. This is a useful default. Identify which clients really need ω or preservation for every map of local claims into the global claim type before changing the record. Keep the general constructors usable below that interface. Make selection explicit for duplicate components or fragments. An output parameter guides search, and [two registry choices can coexist](evidence.md#two-weaker-order-laws-two-registry-witnesses-and-a-missing-inference-case).
5. **Split by what can change independently.** Separate [call validity and dispatch](formula.md#file-72) from user introductions, linking and transport. Give the [tactic implementation](interface.md#file-87) distinct goal parsing, simplification, application and heap operations. Keep theorem statements importable without installing every printer. Share small language facts and test fixtures where doing so leaves instance search unchanged. Keep the first example of each proof pattern in full.
6. **Report evidence at its actual strength.** The [59-module import check](evidence.md#what-depends-on-the-foundations) is useful for architecture. Following references through types and proofs from all signature modules reaches no constant from five of those modules. The counts for the four theorem statements answer yet another question. Keep all three measures clearly labeled. Neither an unused import nor a proof-only dependency is by itself a reason to delete a theorem.

## Reading the detailed review

I read all **222 tracked files, 39,481 lines** under `no-step-index/`, including headers, proofs, expected errors, notation, documentation and the package checks. The [file index](index.md) maps the 205 constituent modules to 736 consecutive source ranges within their files. The [package chapter](package.md) covers the remaining 17 files including both import manifests. In each range I discuss related declarations together when they share a design argument. The quoted names locate definitions, fields, instances and lemmas. A name in that list records coverage, with the judgment in the paragraph above it. Annotations, tactics and anonymous tests often have no stable declaration name.

| Review chapter | Question to use it for |
|---|---|
| [Order, resources and the tower](foundations.md) | Which assumptions buy representation and coinduction? |
| [Ghost state, invariants and updates](storage.md) | What can be stored, opened and transported? |
| [Weakest preconditions and adequacy](wp.md) | What can advance a hypothesis or close a program? |
| [Knowledge and claims](knowledge.md) | Where are monotonicity, admissibility and consistency used? |
| [Syntax, interpretation and calls](formula.md) | Which indices and equations must remain explicit? |
| [Resource libraries and HeapLang rules](resources.md) | Which algebra and operational premises reach clients? |
| [Tactics, signatures and notation](interface.md) | Which defaults, coercions and printed forms can be trusted? |
| [Verified libraries](libraries.md) | Does the specification expose what the implementation is for? |
| [Model tests and counterexamples](model-tests.md) | Which boundaries are semantic, and which concern inference? |
| [Program logic tests and counterexamples](logic-tests.md) | When do linking, substitution or fixed-point principles fail? |
| [Proof mode and interface tests](interface-tests.md) | Which regressions would a passing snapshot miss? |
| [Closed programs](examples.md) | Which effects can an external observer conclude? |

The source inventory contains 3,785 positioned names from the declaration dump, cross-checked with the compiler’s source ranges. This count includes constructors, projections and parser entries. Compiler-generated support without a source location is covered with its parent. The naming lint filters a different set and the axiom check traverses all package constants. The line links refer to the reviewed revision. The external dependencies, design papers and parent documentation are context, outside the line-by-line scope. The package gate separately checks the external total-calls file. The reproductions establish particular claims at this revision. Broader reorganizations and proposed API changes have yet to be implemented and tested.

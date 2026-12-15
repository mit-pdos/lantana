# Same-rank specifications across independent libraries

**Revised proposal for Lantana’s two foundations** · December 2026 · Accompanies `lantana-kwp-evidence.zip`

## Decision

**Use one generic, unstratified formula language for stored contracts. Give ordinary clients native WP specifications. Give authors of new callbacks a separate rule for establishing an abstract task predicate.** Keep the resource tower and the knowledge construction independent of the language. Combine them once in the implementation of that rule.

The experiment answers the modularity question in three parts.

| What an independently verified library exports | What its consumer can do | Checked result |
|---|---|---|
| An ordinary specification for a named operation | Call it, frame around it and bind its result | The same application and packaging proofs link to two different implementations, one with no knowledge in its storage. |
| A constructor for an abstract task `T f a` | Pass, wrap, store or submit the callback without seeing how it was validated | A counter, a pump, an adapter and a callback using both named jobs compose. A pair of mutually dependent providers closes together. |
| A WP valid only in the final world | Run the program in that world | This alone cannot in general certify it for same-rank storage. Two HeapLang counterexamples establish different restrictions. A preserved lower world gives a useful positive result. |

The distinction is visible at the point where one library accepts another library’s code. A call to `scheduleCounter` can have a completely ordinary specification. A general `submit f a` has to say what makes arbitrary code admissible. We can hide the construction of admissibility behind a predicate, or accept a suitable ordinary WP from a stable world. In the tested model this distinction is provably necessary for general WP specifications. The narrower value-application case with post `True` is still open (§6).

**What changed since the first proposal.** The earlier template remains a useful control. The direct xv6 resumption contract needed a new kind of template entry. A nested return contract needed a decision about the depth of keys. Formulas express both structures by composition. The HeapLang instance now also supports a proved traversal for variance. The revised knowledge implementation uses formulas alone for application labels. It keeps the old template experiments in the archive for comparison.

**Evidence boundary.** Unless marked otherwise, checked results concern the [safety prototype][theory] at `ec61f34`. The liveness experiments check abstract entailments over the actual BI and floors. Appendix A separates these from the work remaining in the [Lantana port][portref]. Section 8 distinguishes the xv6 proof of concept from the [full kernel development][xv-root]. No upstream repository changes are required to replay the new modules.

**Reading guide.** For the main new result read §§1 and 4, especially the nested client in §4.5. For an implementation review start with §§2–3, then use the rule table in §5. Sections 6–7 give the counterexamples and working alternatives. Sections 8–9 and Appendix A cover migration.

## 1. What a user should see

Suppose library A owns a queue implementation. Library B offers a counter that increments a private cell and enqueues itself again. Library C wants to submit the counter. Write `H q` for a queue handle and `T f a` for the resource that admits one execution of `f a`. These are abstract native assertions.

```text
Send       □ H q ∗ T f a ∗ Φ () ⊢ WP put q (f,a) { Φ }
Call       T f a ⊢ WP f a { _, True }
Counter    □ H q ∗ (∃ n, y ↦ n) ⊢ T (repeatInc put) (q,y)
```

By composing `Counter` with `Send` and duplicating only the boxed handle, library B can export the following specialization.

```text
scheduleCounter
  □ H q ∗ y ↦ 0 ∗ Φ () ⊢ WP put q (repeatInc put, (q,y)) { Φ }
```

That is the entire proof interface C needs for this operation. C never sees `T`. The client pays for the cell once. It cannot both submit the resource and keep using it privately. The occurrence of `Φ ()` is the continuation passed to the submission proof. It says nothing about the counter having run when submission returns.

### Four separate roles

| Role | Import | Reasoning required |
|---|---|---|
| Ordinary client | `Start`, `Jobs`, `Poll` | Ordinary HeapLang WP rules, handles and points-to. |
| Library combining jobs | `Send`, `Pump`, `Counter`, `Adapter` | BI entailments over abstract `H` and `T`. The packaging proof needs no WP rules. |
| Author of a new callback | A registration rule plus the operations used by its body | Verify a genuine first step and a body that works with abstract task permissions. |
| Queue and logic implementers | The shared model, decoder, support and knowledge proofs | Implement operations uniformly, specialize registration and close provisional calls. |

`Contracts.lean` spells out the contracts. `Application.lean` and `Facade.lean` each import only `Contracts`. The application theorem is parameterized by the usual ambient program logic, including a registry, invariant domain, decoder and interface. Their values are abstract. There is no hypothesis about their being generated, consistent or ranked. The packaging theorem is abstract even in the WP operation.

This is proof-level separate compilation. The experiments share Lean, the HeapLang language and the upstream logic. A linked theorem specializes compatible parameters. They do not transfer assertions between unrelated semantic types or add new ghost resources to a running program.

## 2. What pays for the abstraction

### 2.1 The resource tower pays for storage

Write `P` for the native `IProp` and `X r` for the raw carrier at rank `r`. A rank bounds the portion of the resource world an assertion can inspect. The [support predicate][fits] and [floor laws][floor] give

```text
repr r   : P → X r
lift r   : X r → P
floor r A = lift r (repr r A)
floor r A ⊢ A
Fits r A → floor r A = A
```

A native points-to fits at zero. A [registered label][labels] at rank `r` uses the carrier `X r`. Its body can depend on the larger world up to `b = succ r`. A call using that same world can therefore occur in the body if its interpretation fits at `b`. A raw pointer to an arbitrary proposition of the completed world would make the definition of the resource type circular. A code over `X r` avoids this.

### 2.2 Knowledge pays for the recursive proof

For the safety instance in `Shared.lean` the active label rank is zero, the support bound is one, and `S = cut 1`. Here are the objects whose names tend to disappear from the client proof.

```text
C         = Key (X 0)
Key X     = { mask : Mask, expr : Exp, post : Val → Form X }
Know      = C → P
G         : Know
dec G     : Label → P
post G c v = eval G (c.post v)
V         : Know → Know
V G c     = claims.valid S ∅ G c
```

A key describes the program and its intended result. `G c` is the assertion currently offered for that key. It need not yet justify execution. [Validity][validity] performs a mask-preserving update and unfolds the operational WP once. Values owe their post. A non-value must justify the actual program step, including the state and fork obligations. Residual WPs are checked in the same decoder with an additional provisional call interface for `G`. A pure β step is a useful sufficient way to satisfy this guard for a callback.

Order families by pointwise entailment. The following is the [construction in the prototype][known].

```text
Generated V : Know → Prop
  apply   Generated V G → Generated V (V G)
  meet    (∀ G ∈ A, Generated V G) → Generated V (⋀ A)

K = ⋀ { G | Generated V G }
```

The all-true family is generated as the empty meet. `K` is generated. Consequently `K ≤ G` for every generated `G`, including `V K`. This yields consistency `K ≤ V K`. The [closing theorem][closing] discharges provisional calls and gives

```text
K c ⊢ W c
W c = WP under dec K, at c.mask, for c.expr, with post (post K c)
```

There is no use of monotonicity of `V` here. In particular, an invariant can affect the precondition for a program step as well as its result. A one-way consistency proof is enough for execution. Section 6 shows why identifying `K` with `W` would lose information.

The reusable introduction rule is stronger than merely checking each body in isolation. For any family `X : C → P`,

```text
(∀ G, Generated V G → X ≤ G → X ≤ V G) → X ≤ K
```

Induct on generation to show `X ≤ G`. The meet case is immediate from the induction hypotheses. At an application `V G` the induction hypothesis gives exactly `X ≤ G`, so the displayed premise applies. Taking the meet finishes the proof. The implementation uses `Claims.known_coind`, or its single-key specialization `known_fix_pure_step`. No client has to invent the induction.

### 2.3 Their single point of contact

`Form.wp E e Q` decodes as `floor 1 (G ⟨E,e,Q⟩)`. This gives the support proof for *every* family, even before generation is known. The [combined support theorem][level] proves `FitsAll 1 G` for generated families from support of world satisfaction, masks, posts, heap interpretation and fork post. Hence `wp_read` removes the floor precisely when the user needs it.

A task queue stores an unboxed `G (task f a)` for each element. The worker removes a task under the lock and releases the lock before invoking it. At `K` it uses `K ≤ W`. In a residual body proof it uses `Claims.pwp_of_claim` and the provisional interface. Thus a callback can operate on the very queue that contained it. The common rank does not decrease during that call.

The distinction from Iris matters at just one place in this example. Opening returns the certified call. Converting an already established final-world WP in the opposite direction is a separate obligation. Bind, framing, sequencing, atomic heap steps and closing the invariant use the existing relative WP rules.

## 3. Why choose generic unstratified syntax

In the old survey, all five directly identified claim bodies fit a tiny template. A table with native coefficients, a list of spatial requirements and a boxed family already covered the main examples. The reason to change the default is **how the interface grows when different libraries compose**.

| Desired operation | What the earlier table needed | Formula encoding |
|---|---|---|
| A linear task or a reusable family | T0 already sufficed | A call, and `□ ∀ a, call a` |
| A future caller chooses one argument and pays a precondition | T1 added a family of guarded requests | `∀ a, Pre a -∗ call a` |
| A resumption consumes a peer claim, then supplies a run claim | A further mixed request containing an optional input key | `peer -∗ run` inside the actual record |
| A constructor returns a callable closure whose result has its own specification | A policy on key nesting and postcondition representation | A call inside the outer call’s post |
| Change the public reading across all the preceding constructions | A separate argument for each representation | One recursion over formulas, described in §5 |

The distinctions are mathematical as well as ergonomic. T0 only inspects subresources of the current resource. At the unit it cannot distinguish `G c = False` from `G c = own t` for an exclusive token `t`. Yet `own t -∗ G c` distinguishes them. T1 fixes this by allowing a future native resource. Both tables are monotone in `G`, so neither generically denotes `G c -∗ False`. Even the positive expression `(□ (G c -∗ False)) -∗ False` can detect a token invisible to every native guard. The archived `Negative.lean` and finite experiments separate these cases under fixed keys and uniform readback. This does not rule out re-encoding a particular program.

### 3.1 The small language that actually runs

Here is the essential signature, with `X` abstract while constructing the resource model.

```lean
inductive Form (X : Type) : Type where
  | native (p : X)
  | fact (p : Prop)
  | sep (p q : Form X)
  | wand (p q : Form X)
  | disj (p q : Form X)
  | box (p : Form X)
  | all (t : Ty) (p : Ty.El X t → Form X)
  | ex (t : Ty) (p : Ty.El X t → Form X)
  | handle (N : Name → Prop) (p : Form X)
  | wp (E : Mask) (e : Exp) (Q : Val → Form X)
```

The label functor is exactly `U X = Form X`. There is no sum of application-specific label variants in this instance. `Mask` includes a proof of containment in the domain. The upper-world experiment reuses this code and extends masks explicitly.

The syntax is unstratified in the sense that a post or wand contains another `Form X` directly. It is still an inductive type. Its binders range over `Nat`, values, raw carriers, unit, lists and functions between these small types. In particular a predicate-valued lower-world argument can be represented by a function into the raw carrier. A binder over all `T : Type` would enlarge this universe. Quantification over `Form X` in a constructor of shape `(Form X → Form X) → Form X` violates strict positivity. Embedding the completed semantic `IProp` into the functor would restore the original circularity. Native BI quantification is a separate matter. A native assertion can be packaged if it has the support required by its embedding.

The language covers the tested contracts. Production code should parameterize the small data universe and the family of callable specifications. For Lantana, give measured calls their actual preconditions, thread, mask, budget and post. For xv6, support the relevant machine data. A new data type may require registration even if the logical connectives suffice. A stable handle refers to the same code. Arbitrary recursive binders would require additional machinery.

### 3.2 Keep syntax local

`Builder.lean` pairs a formula with its denotation theorem. For example,

```text
Compiled P  contains form : Form Raw
            and read : ∀ G, Global G → eval G form = P G
```

`Compiled.native` asks once for `Fits 0`. `pt` proves it for points-to. `use` invokes `wp_read`. `sep`, `wand`, `box`, binders and finite separating folds compose the equalities. `endBody` exposes allocation and opening over the specified native predicate. The user who opens the invariant works with that predicate.

The shared cell builder implements `∃ f, l ↦ f ∗ □ ∀ a, G (key f a)`. Instantiating the argument type and key gives exchange and knot-tied factorial. The queue builder uses a list and unboxed tasks inside the lock body. The declaration of those bodies still uses smart constructors. Fully automatic quotation of arbitrary native Lean terms is outside this experiment.

## 4. The separate compilation experiment

### 4.1 Treat a callback proof as a reusable theorem

Here is the single-task rule from `Registration.lean`, with ambient typeclass arguments elided. `R` ranges over instances of the existing relative program logic. `U` is an abstract task predicate in that instance.

```text
f a →β e
For every R and U, assume
  Send R H U put                  Poll R H run
  Call R U                        ∀ g b, T g b ⊢ U g b
  D ⊢ U f a
and prove
  D ⊢ R e { _, True }
────────────────────────────────────────────────────
D ⊢ T f a
```

The author chooses the resource `D` that should be enough to admit the call. The caller can supply that resource without seeing any model-specific premise. The proof of the body can import already admitted tasks and resubmit itself when it restores `D`. No one gets `U f a` for free. For a linear capture every use of the entailment still consumes its antecedent.

The implementation in `QueueInstance.lean` is short. Set `T f a = K (task f a)`. Inside `known_fix_pure_step`, instantiate `U f a` by `G (task f a)` and `R` by the relative WP under `dec G` with provisional calls. Obtain `Send` from the lock proof, `Call` from the provisional rule for a non-value, and `Poll` from the worker operation parameterized by that call rule. The import premise follows from `K ≤ G`. The self premise is the coinduction hypothesis. Each operation is proved in this world, so no theorem changing the interpretation of a closed WP is needed.

There is a real cost. Proving an extensible body requires uniformity. In this experiment the author can see `S,d,J,U` as abstract parameters, plus the queue laws. The body lemmas are factored so they explicitly request only the operations they use. The implementation of `Registration` itself supplies all three operations. A production elaborator can introduce these parameters and infer the standard laws. The uniform body theorem must still exist.

### 4.2 Independent positive, negative and mixed uses

| Module | Proof dependencies beyond ordinary HeapLang reasoning | What it achieves |
|---|---|---|
| `PumpBody` | `Poll` | Poll twice, including a non-tail call. The second poll uses the same persistent handle. |
| `CounterBody` | `Send` and a permission to repost with the restored capture | Load, increment, store, existentially hide the new integer, and submit the callback back to the same queue. |
| `AdapterBody` | `Call` | Load an unknown function from a privately owned pointer and invoke it. |
| `Providers` | The three body theorems and `Registration` | Establish `Pump`, `Counter` and `Adapter`. The last theorem consumes `x ↦ f ∗ T f a` and produces `T through (x,a)`. |
| `Facade` | The provider interfaces and `Send` | Expose two ordinary submission specifications. |
| `Application` | `Start`, `Jobs` and `Poll` | Initialize a queue, allocate two private cells, submit the counter and adapted pump, poll, then return 37. |

The adapter is useful evidence for higher-order composition. Its proof knows neither the function nor its provider. In the linked application the provider is itself a queue user. The theorem `schedule_exchange` in `Link.lean` separately connects the exchange cell to the queue. The cell and queue builders agree on the same application key by definition. Their proofs never import one another.

In the locked implementation, `initV` forks the worker. The queue invariant contains a lock and a list of calls each carrying the resources for its invocation. `app_result` proves every thread safe after every finite execution from the empty heap and that every main-thread return equals 37. The 37 is a literal in the client. It is deliberately a weak observation. The evidence of interaction is in the proof of each operation and the preservation of worker safety. No assertion of termination, FIFO order, exactly-once execution or eventual delivery follows.

### 4.3 Cyclic dependencies across two libraries

A linker cannot always register libraries in topological order. Test the following callbacks. A packet contains the queue, both function values and a cell. Neither function mentions its partner by name.

```text
L(packet) = poll q; send q (packet.right, packet)
R(packet) = x := !x + 1; send q (packet.left, packet)
D         = □ H q ∗ ∃ n, x ↦ n
```

`RelayLeft.lean` assumes `D ⊢ U right packet`. `RelayRight.lean` assumes `D ⊢ U left packet`. Both import only `Relay`, which defines the packet and resources. The left proof frames the cell around polling. The right proof reestablishes the existential with `n+1`. Each transfers the unique cell to its partner. Neither assumes its partner’s final WP.

`Family.lean` generalizes registration to an index type `I`. Choose functions `f i`, arguments `a i`, captures `D i` and the corresponding reducts. In the body proof assume `∀ j, D j ⊢ U (f j) (a j)`. Verify one real first step and one residual body per index. `FamilyInstance.lean` proves the rule by choosing

```text
X c = ∃ i, ⌜c = task (f i) (a i)⌝ ∗ D i.
```

Under `X ≤ G`, packing the witness `j` gives each advertised permission. Unpack a candidate, run the corresponding body proof after its β step and obtain `X ≤ V G`. Coinduction gives all final permissions simultaneously. The index need not be finite or injectively encoded in a key. Different implementations or proof states may justify the same key with different resources.

`RelayPair.lean` takes `I = Bool` and discharges both bodies by applying the two independently compiled theorems. `RelayLink.lean` gives the concrete ordinary scheduling specification `Relay.Schedule W H putV runTaskV`. This is a theorem about admitting and launching that pair. The closed program returning 37 tests the other providers. No execution trace of an infinite alternation is claimed.

### 4.4 Change the implementation while retaining the client

The second implementation uses a single atomic mailbox and a closed grammar of job descriptions. Its invariant has a location label. A description determines a function, an argument and a capture. For example, a wrapping description owns the pointer and the capture of its nested job. There is no WP or knowledge in the mailbox body. The proof of polling justifies recursive execution by guarded program coinduction.

`Alternate.safe` in `AlternateLink.lean` instantiates the exact `application_wp` and `packageJobs` theorems with new function values and a different world. It supplies its own job constructors. The registration-based providers and the mutual-registration rule are **not** assumptions of this shared application.

Two controls tell us what this success means.

1. A later write can erase the pending counter. The same client theorem still holds. Add a protocol about queue contents and a progress or delivery specification if clients rely on them.
2. `AlternateLimit.lean` proves an ordinary WP for a no-op and proves the mailbox cannot admit that job. A uniform registration rule would admit it from `emp` by one β step and a trivial value proof. Hence `¬ Registration H T put run` for this implementation. A minimal job interface genuinely has less power than the extension interface.

This is a reason to expose registration separately. Clients that only schedule named jobs should not force every implementation to support arbitrary new code.

### 4.5 Where uniformity still propagates

The hardest client in this experiment is itself a new callback. `batch q` allocates the counter and function cells, then invokes both operations of `Jobs` on the same queue. Its body proof in `BatchBody.lean` imports only `Contracts`. It sees an ordinary named job service. There is no task predicate anywhere in that module’s theorem statements.

How can the linker supply this service **inside** a registration proof? Write `R₀` for the completed WP, `R` for the current ambient WP and `A` for the operations a helper needs.

```text
Specialized helper   D ⊢ R₀ (helper x) Φ
Reusable helper      ∀ R, A R → D ⊢ R (helper x) Φ
```

The second theorem can be instantiated in a callback body if the current implementation supplies `A R`. The first theorem has already fixed `R₀`. This difference matters even when both statements contain ordinary WP exclusively.

Here is the actual registration proof from `BatchProvider.lean`. The four input proofs specify an extensible queue and already registered jobs. No implementation code is inspected.

```lean
theorem registerBatch (r : Registration H T put run)
    (p : Pump H T run) (c : Counter H T put) (a : Adapter T) (q : Val) :
    □ H q ⊢ T (batch put run) q := by
  apply r.register _ _ _ _ (batch_beta put run q)
  intro Nm L reg S d J U send poll call embed self
  exact batch_body (packageJobs (importSend send embed) p c a) q
```

The last line is the key. The current queue accepts `U`. Previously registered jobs produce `T`. The embedding `T ≤ U` and contravariance of the argument to `Send` give

```text
Send R H U put    ∀ f a, T f a ⊢ U f a
────────────────────────────────────────
Send R H T put
```

Now `packageJobs` builds `Jobs R H put run` using the **existing** task constructors. This is the same packaging theorem used by the ordinary application and by the alternate implementation. There is no need to turn `Adapter T` into `Adapter U`, which would require consuming arbitrary provisional inputs. Complete each job at `T` and pass it to the queue exactly once. The theorem `launchBatch` in `BatchLink.lean` hides the task predicate again. The caller supplies only the boxed handle and ordinary continuation.

**Which proofs need attention in a large program?** Start at newly registered code and follow the functions whose specifications the body proof uses. Stop at a parameterized ordinary theorem with its premises discharged, an abstract operation implemented at each required interpretation, or a proved transport from a stable world. An existing dependency that exports only a specialized WP and meets none of these conditions is a dependency requiring a new proof or a stronger published theorem. Hiding the evidence in a public wrapper helps downstream clients. It does not solve that upstream problem.

The three contract, packaging and application files total 169 lines. Twelve other files for abstract extension, provider and relay proofs add 498. These fifteen files use only other members of this set and the upstream HeapLang tactics import. The source audit in `audit_public.py` follows that import through 18 modules in the prototype. None belongs to the knowledge, tower, combined or example directories. The existing relative judgment and its call interface are available independently of those constructions. Five concrete specialization and linking files total 221 lines. Counts include comments and formatting and exclude the underlying logic and queue proof. They describe where obligations occur.

**Practical recommendation.** Prove reusable helpers polymorphically once, export a convenient specialized corollary, and keep the polymorphic theorem available to callback authors. Give abstract dependencies ordinary operation laws. Reserve the registration interface for code that is actually admitted for future execution.

## 5. A rule for each polarity

Here `W a` is the ordinary WP with the **original decoded post** and `K a` is the certified call. An arrow between assertions below is entailment. `P` is fixed across the conversion. Depositing means establishing the invariant payload at the final interpretation. Withdrawing means deriving the advertised assertion after opening, subject to the usual obligation to close the invariant. Neither operation duplicates a linear payload.

| Intended public assertion | Stored assertion | To deposit | To withdraw |
|---|---|---|---|
| `W a` | `K a` | Prove `D ⊢ K a` from the capture, or supply a bridge for the available WP. | Apply `run a`. |
| `W a -∗ P` | `K a -∗ P` | Apply the original wand to the result of `run a`. | Given `D ⊢ K a`, recover `D -∗ P`. To recover the literal input `W a` by this route, take `D = W a`. |
| `W a -∗ W b` | `K a -∗ K b` | Prove the transformer with an abstract input task, or supply a bridge on the **output** of the original wand. | Supply a bridge on the **input** to get the original wand, or keep `D` and get `D -∗ W b`. |

These are sufficient, compositional conditions. For a particular `P` the desired conclusion may follow more directly. For instance a wand returning `True` needs no information about its input. The quantifier over all `P` changes the question, as §6 shows.

### 5.1 Positive deposit

Given an implementation resource `D`, prove one of the following.

1. Apply the callback registration rule with `D`. For self-submission restore `D` before using the recursion permission. For a cycle use joint registration.
2. Supply a theorem `∀ G, Global G → D ⊢ V G a`. A uniform ordinary proof at each of these decoders suffices by `known_of_plain`.
3. Reuse a theorem from a world preserved in every validation world, as in §7.

The new counter provider uses the first method. Its public task constructor accepts actual resources. An arbitrary ordinary WP offers no general replacement for such a constructor.

### 5.2 Negative recovery

Suppose the queue or a one-shot slot hands out `K a -∗ P`. Ask which inputs real clients use. If every client obtains `D` from some verified library with `D ⊢ K a`, compose that theorem contravariantly. The public type can mention the application resource `D` alone. Examples include a queue handle with an owned counter, an abstract task, or a lower-world WP.

If exact ordinary input is important, `Stable.lean` proves `stable_call` from world extension at every generated decoder and pointwise weakening of the closed post to every corresponding post. `fixed_call` covers the case where both are constant. `recover_negative` works with a common smaller domain. The check concerns the world available to the WP, including world satisfaction. Merely shrinking the mask or reserving a different namespace is insufficient justification.

### 5.3 Mixed deposit from code

For a transformation implemented by a resource `F`, the general rule in `Polarity.mixed_in` is

```text
∀ G, Global G → F ∗ G a ⊢ V G b
────────────────────────────────
F ⊢ K a -∗ K b
```

Take `K a` as input, use `K ≤ G` at the chosen world and apply positive introduction for `b`. This never needs `W b ⊢ K b`. If instead all we possess is an opaque `W a -∗ W b`, compose `K a ⊢ W a` on the left and `W b ⊢ K b` on the right. Only the latter is missing in general.

`Slot.lean` compares two real one-shot invariants. Both use an atomic exchange of the full flag to false. A successful exchange hands out a resource, a failed one hands out no resource.

- Store the **mixed contract** for a wrapper that loads `f` from `x` then calls it. From `x ↦ f` prove `K a -∗ K b`. On withdrawal `take_wand` gives `small f -∗ W b`, where `small` is an ordinary WP with empty invariant domain and mask. The empty domain is preserved by all the generated worlds.
- Store the **implementation resource** `x ↦ f` as a native leaf. On withdrawal rederive the ordinary wrapper theorem using load and bind. `take_impl` gives the full `W a -∗ W b`. This works because the implementation argument is still available. It cannot be applied to an opaque wand after throwing its implementation evidence away.

The second interface is often preferable for a library that owns its implementation. Hide the resource existentially or behind a native predicate, with a proved elimination rule at the desired world.

### 5.4 Let the language compute the obligations

`Variance.lean` implements a proved traversal with two directions, `out` for withdrawal and `into` for deposit. At a wand flip the direction on the left. Preserve it under separation, disjunction, boxes and the supported binders. Preserve it in the WP post and apply ordinary WP monotonicity. A handle retains its exact code. Rewriting an invariant body by one-way entailment would be unsound.

For a fully ordinary reading of a call, `out` needs no local lemma. `into` asks for `Bridge c := W c ⊢ K c`. The recursive obligations for the post are separate. A different strategy can retain a certified input or require a stronger public resource. `Strategy.lift` specifies what such a reading has to prove. `sound` proves the traversal correct. It computes sufficient obligations. A particular proof may require fewer.

An example in the file is the higher-order decorator `m = λ f, λ _, f (); 42`. Its stored contract is

```text
□ ∀ f, K(f () {True}) -∗ K(m f {g, K(g () {v, v = 42})})
```

Here nested `K` abbreviates a call in the post syntax. The implementation proves the contract directly. To withdraw an entirely ordinary contract it suffices to bridge the input for each `f`. To deposit an already ordinary one the sufficient bridges are for the maker and its returned closure. `to_certified_input` keeps the input abstract and exposes ordinary WP for both outputs with **zero reverse bridges**. The checked client specializes the input to a provider’s resource. This is the main usability benefit of computing variance once.

## 6. Why an ordinary final WP is insufficient

The following are counterexamples in the same formula-only HeapLang instance used by the positive proofs. These do not rely on a rival implementation choosing an artificially small task set.

### 6.1 A non-value with a trivial post

Let `item x` describe the value `()` with native post `x ↦ 0` and a mask excluding the invariant’s namespace. Let `H x` be a handle whose body decodes to `G (item x)` for generated `G`. Let `a` describe `!x {_, True}`.

1. In the closed world, `x ↦ 0` suffices to certify the item and allocate the handle. Open the handle, eliminate `K (item x)` at its value to recover the points-to under the reduced mask, perform the load, re-certify the item and close. Thus `H x ⊢ W a`.
2. Suppose `H x ⊢ K a`. The all-true family `⊤` is generated. Hence `H x ⊢ V ⊤ a`.
3. At that decoder the same label’s body is true. Allocate the handle without the cell on an empty heap. Validating the first step of `!x` would require the load to be reducible there. It is stuck.

This proves `¬ (W a ⊢ K a)`. Both specifications have real uses. Owning the cell directly suffices to certify the load. The proof uses two independent allocations in two interpretations. It does not transport a physical invariant across worlds.

`Opaque.no_negative` now follows by taking `P = K a` and the identity wand. Universal negative recovery would imply `W a ⊢ K a`. `no_mixed_in` chooses a free, certified no-op as input and this load as output. A generic ordinary-to-certified transformer would again certify the impossible load.

### 6.2 A value application with a native post

A callback has a β step even on an empty heap. The preceding first-step argument alone would miss that case. `OpaqueCall.lean` uses `a = (λ _, ()) () {_, x ↦ 0}`. For distinct `x,y` take

```text
D = inv (G (item x) ∨ y ↦ 0) ∗ y ↦ 0.
```

At `K` the external ownership of `y` rules out the second branch. Redeem the item, close with `y ↦ 0` and retain `x ↦ 0`. This proves the ordinary WP for the application. At `⊤` the invariant is freely allocatable on a heap containing only `y`. The β step immediately returns a value. Value elimination would force ownership of the missing `x`. The checked contradiction uses heap lookup and update soundness.

| Universal claim about this particular `K` | Result |
|---|---|
| All non-values with post `True` convert | Refuted by `!x`. |
| All applications of values with arbitrary native posts convert | Refuted by `(λ _, ()) ()` with a points-to post. |
| All applications of values with post `True` convert | **Open in this investigation.** Neither witness has both restrictions. |
| Every useful queue needs such a universal conversion | The linked applications avoid it. |

In particular, the no-op rejection in the alternate mailbox concerns its *own* predicate. It is evidence about the abstract interface only. Neither argument establishes impossibility for all models of same-rank storage.

## 7. Reusing a library with a private invariant

A consumer should ask what form of theorem its dependency actually ships. `PrivateRead.lean` has a private invariant for `x ↦ 42` and proves an ordinary WP for `(λ _, !x) ()`. It imports no receiver code. The experiment exercises two different uses of this one proof.

### Route A · delay specialization

If the library exposes its theorem for an abstract decoder, instantiate it at each required decoder. `WorldClient.lean` proves `direct` at the original rank using `known_of_plain`. The private invariant uses a stable native label. Its access proof can be replayed at each interpretation without identifying their world satisfactions.

### Route B · preserve a closed lower world

Suppose the consumer sees only the specialization at the final lower decoder. `Claims.known_of_subworld` in `Stable.lean` has the following premises, expressed here schematically.

```text
∀ generated G, SubWorld S₀ d₀ S (dec G)
E₀ ⊆ mask c
∀ generated G v, Φ₀ v ⊢ post G c v
──────────────────────────────────────────
WP[S₀,d₀,E₀] (expr c) {Φ₀} ⊢ K c
```

Weaken the post, use the actual WP world-extension theorem, then invoke `known_of_plain`. `WorldLink.lean` makes this nontrivial by taking `S₀ = cut 1` and `S = cut 2`. Every upper decoder uses exactly the closed lower interpretation on **all** rank-zero labels. The upper mask adds all rank-one names to the old mask. The promoted key stores the old post as `.native (repr 1 (eval K (c.post v)))`. Support at one proves exact readback even when the old post mentions old knowledge.

`import_plain` accepts the matching ordinary lower WP. `import_known` also accepts a lower certificate. `recover` turns this into a negative-input adapter. The consumer stores a callable value in a rank-one invariant and later loads and executes it.

```text
let x := ref 42
let y := ref (λ _, !x)
(!y) ()
```

`save` accepts `y ↦ f ∗ □ WP_lower (f ()) {42}`. The box is needed for this reusable cell. The underlying import theorem is unboxed. `result` proves safety and that every returned value equals 42 from the empty heap. This time the answer actually comes from the privately protected location.

**Why keep the tower.** It lets the caller freeze a substantial existing world and import its closed specifications unchanged at a higher boundary. Knowledge handles genuinely recursive use within one world. These are different benefits, demonstrated on the same reader.

**Why namespace separation alone did not solve it.** `NoShadow.no_agreement` refutes full decoder agreement on any name set containing a rank-zero name in this instance. The registry admits labels by rank. At a permitted name the agreement test can still see a label containing an impossible call. `no_extension` separately refutes `SubWorld` from the final decoder to the all-true decoder on the whole original domain. Under such an extension a freely allocated assertion could be redeemed as a closed claim for `() {False}`, contradicting adequacy. A more selective registry would require its own proof.

The upper construction fixes a common BI, heap and registry signature before linking. It is one-way. A lower library cannot use a new upper invariant through this rule. For a genuine cross-library cycle choose shared abstract permissions and joint registration. For an acyclic dependency prefer an ordinary polymorphic theorem, and preserve the lower world when the proof is already specialized.

## 8. What changes for xv6 and for live tasks

### 8.1 A switch imports a peer chosen in the future

In [the Iris record][xv-record] the parked process owns a saved image, a stack and an unboxed continuation. A process yielding on one hart can resume on another. Its future peer is an argument, so it cannot capture today’s scheduler at deposit time. Suppressing register fields, the continuation has the shape

```text
∀ future, Restored x future -∗
  (∃ y back, (if back then Token y ∗ ▷ Record y else RawCells y)
             ∗ Pay x y future back) -∗ wpLoop future.hart
```

Two questions require different proofs.

- **Negative recursive occurrence.** The incoming `Record y` is to the left of a wand. After removing Iris’s later, how can we define the family of records? A formula can describe an open record given a peer predicate. This supplies no automatic fold from the open record into the peer predicate.
- **Caller-supplied wand.** The [outgoing proof][xv-park] already owns a continuation for a particular closed interpretation. Even with an exact solution for peers, how can that existing wand produce the required certified run? It might rely on the final peer’s strength. A proof valid for all required peers is extra evidence.

The archived `DirectKnown.lean` shows that generic folding can fail even at the final family. The incoming peer pays for the run at the final interpretation, but was free earlier. `BoundaryStep.lean` gives the analogous failure with an actual β-step WP. This is independent of the representation of labels.

For the [alternating scheduler and process protocol][xv-pay], fix the loop interpretation and write `F` for the record operator. Under the hypothesis that each returning edge changes roles, `F` reverses entailment and `F ∘ F` preserves it. Take `L = ν(F ∘ F)` and `M = F L`. Use `L` on scheduler addresses and `M` on process addresses. On either side `F` consults only the opposite component. Thus the combined record solves the equation exactly. The raw exit branch is independent of either component.

`Layered.lean` applies this argument at each provisional run family, then takes knowledge for the runs. The exact peer equation has **certified runs** as its conclusions. The execution theorem gives ordinary WP at the very decoder storing those records. This does not imply the stronger equation in which the record itself ends in an arbitrary ordinary WP. Nor does alternating polarity hold for every payload accepted by the general [switch specification][xv-spec].

**Proposed user rule.** Export a one-use predicate `Resume outer` and prove `frame ∗ Resume outer ⊢ Resume inner` for each epilogue. The `Stack.lean` experiment also accepts a uniform family of outer wands. This is the mixed adapter pattern of §4. Discharge both roles together with the actual restored registers, ownership and future peer as execution inputs. Keep the capture separate. A fresh global validation at every caller would defeat the point.

The earlier evidence bundle contains a closed two-hart, one-saved-register safety proof with migration, plus a separate check of all 29 switch instructions in a fault-free word model. Neither is a proof of the full xv6 kernel. The next tests are the actual process slot, `intrResP` support, the [scheduler back edge][xv-repark] and the [caller frame][xv-frame]. Trace the interface through yield, sleep and kernel-trap yield. Record which callers own only the old wand. A syntax translation cannot repair a missing introduction proof.

### 8.2 A live callback that only submits can be simpler

The pinned [enqueue specification][live-put] is polymorphic in its task family. It does not require the worker’s `Runs` theorem. This matters for the decreasing Lantana example. The callback needs to **enqueue** its successor. Only the worker needs to **execute** it.

For this class, choose a family of private descriptions and captures before allocation. Provide a ticket constructor from each capture. Prove each body assuming abstract enqueue and its peers’ ticket constructors. At link time combine the indices, specialize the body theorems to the final handle and prove `Runs`. There is no cycle through execution of a provisional callback in this argument. `LiveLink.lean` checks the generic composition, including a branch for already ordinary submissions and a conditional hybrid with certified work.

If a callback calls an unknown task directly or polls the same queue, a ticket with only a submission rule is insufficient. In the safety experiment `PumpBody` and `AdapterBody` need exactly those extra powers. A live analogue must account for the call’s execution resources and progress. Appendix A gives a migration plan and the precise conditional results.

## 9. Implementation plan and review criteria

### 9.1 Where each piece belongs

| Destination in a prototype integration | Adapt from | Review boundary |
|---|---|---|
| Model and tower | Existing [tower][fits] and [knowledge][known] modules | Neither imports formulas, queues or application tactics. |
| Generic program-logic knowledge | `Stable.lean` and existing `Claims` | Ordinary-to-known rules carry visible hypotheses. No tower dependency is needed for the generic entailments. |
| Combined program logic | `Shared`, `Builder`, `Variance`, `WorldLink` | Factor out the concrete language, active rank and data universe. Prove support, readback and variance once for the chosen instance. |
| Program library | `Contracts`, `Registration`, `Family` and provider theorems | Separate the minimum service interface from open extension. Expose smaller operation sets for callbacks that cannot call peers. |
| Concrete implementations and tests | `QueueBody`, `QueueInstance`, `FamilyInstance`, `Link`, `RelayLink`, `Alternate*` | Perform specialization here. Preserve substitution tests and counterexamples. |

The experimental `Shared` file imports prototype examples for their existing base and code definitions. A production generic module should depend only on the actual logic modules and receive those parameters from the example. The sample language fixes one rank, one heap model and one WP key. The registration theorem fixes full-mask, single-argument safety tasks with post `True`. Generalize those parameters explicitly when a real client needs them. Keep the abstract single-task rule as a convenient derived interface to the family rule.

### 9.2 How to choose the smallest public contract

1. If a client invokes a named operation, publish the resource-to-WP theorem. Keep the registration evidence in the provider.
2. If a client forwards arbitrary code, expose `T f a` plus its elimination and the required constructors. Accept ordinary inputs at stable boundaries. Avoid making clients supply `Global`, `FitsAll`, decoder equations or a validity proof.
3. If clients define new recursive code, offer the single or family registration rule. Separate the body theorem from its registration. For a cycle, link precisely the mutually dependent providers. Acyclic providers can submit tasks already constructed.
4. If a negative input cannot be recovered, try a provider-specific resource, then a stable ordinary WP, then retaining the implementation evidence. If all fail, document the changed interface. A failed structural proof alone does not prove impossibility.
5. If a callback only resubmits work, test a ticket with no call rule before paying for execution knowledge. If a client relies on delivery, specify its observation and progress before choosing a storage representation.

### 9.3 Reproduction and acceptance

The accompanying archive contains the revision in its top directory. Use a checkout of `mit-pdos/lantana` at `ec61f3451a20958cb06181d07449c82cdb088a6c` with the pinned Lake dependencies and Lean 4.34.1. From the extracted directory run

```sh
sha256sum -c SHA256SUMS
python3 audit_public.py /absolute/path/to/lantana/no-step-index
bash check.sh /absolute/path/to/lantana/no-step-index
```

The recorded clean replay disables both implicit declaration options to match the prototype. It passed **42 modules and 155 printed axiom checks**. The only dependencies permitted in those reports are `propext`, `Classical.choice` and `Quot.sound`. Every module compiles in a new directory containing only its source and the compiled transitive closure of its local imports, plus upstream Lake dependencies. Fifteen public and provider modules have a restricted import set. The check also rejects selected model names in their sources. This checks proof dependencies and catches regressions. It does not establish semantic parametricity by scanning strings. The quantification in the theorems and the two separate instantiations supply the substantive evidence.

The archives under `archive/` keep the previous template comparison, the previous step-by-step polarity experiments and the xv6 comparison. Their original logs and counts are historical. The current replay covers only the revised modules. Appendix B records the earlier case inventory and the limits of that sampling.

**Acceptance for the next revision.** Keep the same application proof against both implementations. Add a provider after compiling the queue, including one that consumes another library’s abstract task. Retain the mutual example, the two fixed-world counterexamples and the nonempty subworld example. Require the original live trace theorem before reporting a Lantana port. Report the actual callers that require adaptation before claiming preservation of the xv6 interface.

## Appendix A. Taking the experiment to Lantana’s liveness logic

**Recommended sequence.** Replay the existing live callback with generic formulas. For the queue, first test the lighter submission-only proof in §A.4.0. Use §§A.4.1–A.4.4 to understand the execution envelope and the variant with knowledge. Attempt a common knowledge construction only for clients that need it. Keep the worker, ticket lock, task representation and original linking proof as controls.

**Evidence boundary.** Links in this appendix pin the [port at a9ea7a9e][port]. Existing results describe that tree. `Bridge.lean` and `LiveLink.lean` check the BI and support portions of §A.4 in the safety prototype with explicit program-logic hypotheses. The proposed port code, callback body proofs, operational resources and trace theorems still require verification in the port.

### A.1. What the port already supplies

In Iris terms, distinguish the resource certifying a piece of code from the resources passed to it on a particular invocation. Lantana makes the second group explicit. The worker owns the current thread expression, a set of obligations and fuel. These do not exist in their eventual form when the callback is enqueued.

The existing [`lwp.Claims`][claims] has the following essential fields, abbreviated here for a chosen world `GF`. Write `P = IProp GF`, `C` for the type of claims, and `G : C → P` for a candidate interpretation.

```text
dec            : (C → P) → DecGS P GF.Labels
mask           : C → CoPset
expr           : C → Exp
expr_not_value : ∀ c, toVal (expr c) = none
pre            : (C → P) → C → ThreadId → P
post           : (C → P) → C → ThreadId → Val → P
```

An arbitrary expression may be a value. Use a non-value subtype for generic keys. A full HeapLang application meets this requirement directly. The mask here is an ordinary `CoPset`. The port's [design notes][design] explain why the prototype's cut on the ranks of invariant names cannot be inserted into this `lWP` without changing the fancy update and temporal registry.

For stuckness `s`, ambient interface `J`, and support bound `b`, the existing [guarded validity][valid] and [ranked construction][ranked] give the following equations.

```text
A.valid s J G c =
  ∀ i, A.pre G c i -∗
    lWP⟨⊥, client s (A.iface J G)⟩ (A.expr c) @ s; i; A.mask c {{ A.post G c i }}

A.validAt b s J G c = floor b (A.valid s J G c)
K = A.knownAt b s J = known (A.validAt b s J)
```

Use the decoder `A.dec G` in the first equation. The left hypothesis of `lWP` is empty. Only after a program step can the proof call a claim under the provisional interface. Replacing the guarded judgment by the unguarded client judgment would allow a claim to justify itself immediately, as [`lwp_of_claim`][self] shows.

Three existing rules do most of the work.

| Rule | What it gives the implementer |
|---|---|
| [`knownAt_coind`][coind] | Choose `D : C → P` with `∀ c, Fits b (D c)`. At every generated `G`, assume `∀ c, D c ⊢ G c` and prove `∀ c, D c ⊢ A.valid s J G c`. Conclude `∀ c, D c ⊢ K c`. |
| [`A.lwp_run`][provisional] | After a step, use `G c`, the current precondition and a continuation when the interface contains the provisional licence and the mask includes the claim mask. |
| [`knownAt_consistent`][coind] with [`Consistent.client`][close] | Obtain `K c ∗ A.pre K c i ⊢ client s J (i, A.mask c, A.expr c, A.post K c i)`. With `J = ∅`, [`lwpI_empty`][empty] yields plain `lWP`. |

There are two floors to keep separate. The **validity floor** at `b` is how `K` obtains support despite full-world `lWP`. The **decoder floor** in [`WorldClaims`][world] bounds the interpretation of a name at rank `a` by `succ a`. Its `fits_body` field requires the body to fit at the fixed `b` for every name rank whenever `G` fits at `b`. [`Global.dec_label`][dec] removes the decoder floor for generated `G` when `b ≤ succ a`. This gives no equality eliminating the validity floor. Neither the generic template nor a formula datatype should assert that arbitrary plain `lWP` fits at `b`.

### A.2. First experiment · Preserve the callback's liveness proof

**Existing.** [`Callback.lean`][callback] stores a reusable family. The same cell can be reopened by what it contains.

```text
Call  = (task : Val, arg : Int, ctx : List ECtxItem, bill : OblIds)
cost n = 5 * n.toNat + 3
cell G l = ∃ t, l ↦ some t ∗ □ ∀ n C B, G ⟨t,n,C,B⟩
pre c i  = threadExpr i c.ctx c.expr ∗ thCarriers i c.bill ∗
           Obl.fuels c.bill (cost c.arg)
post c i v = ⌜v = ()⌝ ∗ threadExpr i c.ctx (.val v) ∗ thCarriers i c.bill
```

The [tower proof][tower] uses a name at rank zero, knowledge at rank one, and a candidate `∃ l, ⌜c.task = task l⌝ ∗ Mask.invL N (lab l)`. In [`task_valid`][exchange], after the pure steps and fuel split, the exchange opens the cell, obtains the old task's reusable family, inserts the current task using the coinduction inclusion, and closes the cell. It then calls the old task under the licence at the smaller argument. The decrease pays for execution. The knowledge construction alone gives no fuel.

**Proposed implementation.** Keep `Call` as the key while changing the representation of the label. Adapt the generic formula language to the port’s data universe. Give it a call atom keyed by this type and small binder codes for values, integers, contexts and bills. Use the generic builders to encode the following expression. Here `use` reads a key, `pt` stores a supported native atom and the quantifiers stand for small binders.

```text
cellCode l =
  ex Val (fun t =>
    sep (pt l (some t))
        (box (all Int (fun n => all Ctx (fun C => all Bill
          (fun B => use ⟨t,n,C,B⟩))))))
```

Prove that decoding at each generated `G` gives exactly `cell G l`, including at `K`. The replacement task can meet the box because the handle is persistent. An arbitrary `G c` need not be persistent. The current `Form.wp` encodes the safety key directly. For the port generalize the atom to the live key above before adding nested posts. This adaptation to live keys remains to be implemented.

For a label functor that depends on the carrier, use [`WorldSig`][sig] with `U : Type (u+1) → Type (u+1)` and `F := Over U RegF`. [`closedWith`][closed] supplies a constant name type and is appropriate for the existing `Loc` example. To start with a single active rank `a`, set `b = succ a`. At a name rank `j`, transport the label along `j = a` before evaluating it. Interpret other application names by `False` and issue no public constructors for them. Leave the native label path unchanged. This restriction lets the proof discharge `fits_body` at one fixed bound. Lifting arbitrary higher-rank native literals at every `j` would require an additional support argument.

Then replace `Call` by a generic key with `mask`, a non-value application, `pre : ThreadId → X`, and `post : ThreadId → Val → X`, using `X = Carrier a`. Encode each of the displayed native preconditions and posts with `repr` after proving `Fits a`, and decode by `lift`. If a rank-zero instance fails, identify the particular operand before changing ranks. Keep the three small binders unchanged and change only the key under `use`. Include all information determining operational costs in the key or its interpretation. When the key map is `key : Call → Code`, define the candidate at a generic key `d` by `∃ c, ⌜d = key c⌝ ∗ handle c`. Prove validity by unpacking the witness. This avoids assuming injectivity of a function-valued encoding.

**Acceptance.** Reuse the program, the fuel bound, and the [late-decoder adequacy proof][live] that selects the interpretation after initializing the heap. Re-establish the original [`liveness_safety`][livesafe] for every integer argument and the same fair traces, with both `returnsUnit 0 τ` and safety for unit. Count hand-written support proofs and decoder rewrites that escape the wrapper. The desired user proof should mention the callback's resources and program steps.

### A.3. What a real queue demands

**Existing.** The [port explicitly uses linking][baseline] for its queue. [`taskQ`][link] is client code against the queue's own `putTask` interface. This already supports a reentrant client. A replacement experiment must preserve that result.

The useful abstraction boundary is [`Task.taskAt` and `Task.isTask`][task]. Use `B` for the obligations transferred with the callback, `H` for the thread's bill and `T` for the parent's children. Write `x = (H,p,T,Ctx)` for the data the worker chooses after dequeue. For `d = (f,a,B,ℓt,μ)` let `e = f a` denote the HeapLang application.

```text
R(d,x,i) =
  threadExpr i Ctx e ∗ thKids i H ∗ thCarriers i H ∗
  ([∗set] g ∈ H, Obl.fuel g ℓt μ) ∗ Par.kids p T ∗ ⌜B ⊆ T⌝

S(d,x,i,v) =
  threadExpr i Ctx (.val v) ∗ thKids i H ∗ thCarriers i H ∗ Par.kids p (T ∖ B)

taskAt X d = ∀ i x, R(d,x,i) -∗ X(i,⊤,e,S(d,x,i,·))
isTask r X ℓ f a B =
  ∃ ℓt, ⌜ℓt < ℓ⌝ ∗ ∃ μ, floor r (taskAt X (f,a,B,ℓt,μ))
```

This universal is **unboxed**. The same resource can handle whichever execution context the worker eventually chooses. It cannot be split into one resource for every context. The list of spatial claims and the set of boxed claims in the basic template serve different purposes. Neither implements this choice directly. A template with an unboxed family of wands can express the shape. The following bridge leaves the entire universal in native `IProp`.

The payload lives in the [linked cells under `queueLock`][storage]. The separate `queueInv` tracks the inbox, disjointness, and fuel at rank zero. The [ticket lock's live handle][ticket] adds two ranks, so [`isTaskQueueOf r X`][runs] has a rank bound `r+2`. In the [reentrant client][client], the task rank is 2 and the handle bound is 4. These are support bounds. The ordering of obligation layers and the amount of fuel are separate concerns.

The worker already supplies the high-rank handle to the stored judgment. It demands

```text
Runs r X q γ ℓ =
  ∀ i E e Φ, isTaskQueueOf r X q γ ℓ ∗ X(i,E,e,Φ) ⊢ lWP e @ i; E {{ Φ }}
```

This is exactly the proof obligation to exploit. Trying to store the entire handle among rank-`r` captures would require a stronger support proof than the available instances give. Raising `r` also raises the handle bound.

### A.4. Linking live providers at a fixed decoder

#### A.4.0 Start with independent providers that only enqueue

**Try this before the coinduction in §A.4.3.** A callback that enqueues its successor needs permission to *submit* it. Proving that the successor runs can wait until the linker has assembled every body proof. In the [pinned port's enqueue theorem][live-put], the family `X` is arbitrary. There is no `Runs X` premise. The [worker][live-worker] separately needs that theorem. This separation lets the linker close a class of reentrant clients with ordinary liveness proofs alone.

**What Lean checks**

`LiveLink.lean` imports `Bridge.lean` and uses the prototype's actual BI and floors. It parameterizes the program judgment, enqueue law, callback proofs and postcondition rule. None of these hypotheses have been instantiated against the port in this experiment.

| Boundary | Obligation |
|---|---|
| Queue library | `PutLaw` implements enqueue for every chosen family, consuming the corresponding handle, ticket, and operational resources. |
| Callback provider | For each private request, prove its capture fits at rank `r` and its task layer is below the queue's. Prove the body under abstract handle `Q` and tickets `T`, with enqueue, ordinary submissions, own tickets and the peer's advertised API available. This is `Against`. |
| Peer | Import just an entailment such as `R ⊢ T q ℓ t`. The provider proves it by packing caller resources `R` into its private capture and using the ticket rule. `publish` and `use_public` give the two sides. |
| Linker | Combine descriptor indices by sum. Instantiate both proofs with the same final handle and tickets. `public_two` gives the worker's `Runs` for every fresh ghost name. |

The entailment remaining after `use_public` is

```text
Q q γ ℓ ∗ R ∗ enqueuePre ⊢ wp i ⊤ (put q t) enqueuePost
```

A peer need not import the descriptor type, measure, concrete capture or proof. The abstract ticket remains in the separately verified callback theorem. A specialized client wrapper can hide it. The minimal interface consumes one handle per enqueue. For repeated puts in one body, expose the port's [persistence instance][live-handle] as a law of the abstract handle.

**Why mutual submission works**

For a collection of requests `D`, a registry entry asserts that the key matches one request and owns its capture. The worker chooses the run data later. The linked family is the disjunction of plain lWP and the envelope of these entries from §A.4.1. `capture_offers` applies the floor introduction rule to the capture alone, before receiving the worker's payment. This obtains all tickets independently of all body proofs. Each body can now use the other module's ticket to enqueue. `closed` supplies the worker's handle and payment to the appropriate body. The envelope's postcondition wand adapts its result. No body gets a rule for executing an arbitrary ticket.

`ordinary_offers` preserves [already floored tasks][live-task]. `relink` specializes body proofs at any larger family from the outset. `hybrid` handles a third branch of knowledge-certified callbacks, **provided** its execution law is proved at the enlarged handle. This neither transports allocated queues nor converts arbitrary final-world lWP into knowledge. The abstract body theorem and its resource obligations also preclude inferring progress just from a cycle of imports.

**First migration test**

1. Fix one decoder and one choice of `putMeasure r`. Curry [the port's task judgment][live-task] as in Appendix A.3. Derive `PutLaw` by specializing [the measured triple][live-put] at the concrete post. Preserve the entire bill, parent, children and fuel. Choose the family [before allocation][live-init].
2. In [the decreasing callback][live-body], index requests by queue value, flag location, obligation and counter. Keep `decrRes`, rank 2, task layer 1, queue layer 2, return unit and the exact measure `100 + (μset + putMeasure r)`. Replace the [recursive use][live-step] by splitting off one fuel unit, packing the remaining resources at counter `n - 1`, and invoking enqueue. Replay the base case. The queue handle has rank bound 4 and arrives from the worker.
3. Check [ordinary submission][live-ordinary], direct return via `direct`, and the [joint trace theorem][live-joint] using [the polymorphic queue guarantee][live-guar]. Keep the existing [client linking proof][live-old] as a baseline. These are open port tests.
4. For Appendix A.5, instantiate these statements uniformly under the **same** decoder in each world. Recompute decoder-dependent captures and measures there. This experiment proves no equality across decoders and no shared knowledge construction. A callback needing to run a provisional peer directly still needs an independently justified execution rule.

**When to move to knowledge.** The next construction supplies a stronger route for execution. The envelope and worker arguments can be shared by both routes. For submission-only clients replace the provisional claim by the existential capture selected by the request. For callbacks that directly invoke arbitrary peers, validate execution under the appropriate provisional interface and account for the step guard and the bill.

**Knowledge variant.** Work under the current arbitrary `[InvGS GF]`. Take `s = .NotStuck` and `J = ∅`. Use [`lwp.Claims.knownAt`][ranked] directly with a constant decoder. Its coinduction and consistency theorems precede the extra `AtLevel` hypotheses. No new name, formula, or invariant decoder is needed for this experiment.

#### A.4.1 Define the envelope before the queue precondition

Add a test module such as `LantanaTest/HeapLang/QueueClaims.lean`. The following is a dependency-ordered recipe for definitions. The key's result predicate records facts useful to the direct caller, such as returning unit. The worker only needs the weaker post `S`.

```text
QueueKey =
  (q : Val, ℓ : Layer, d : TaskData, x : RunData, ret : Val → Prop)
TaskData = (f : Val, a : Val, B : OblIds, ℓt : Layer, μ : Measure)
RunData  = (H : OblIds, p : Parent, T : OblIds, Ctx : List ECtxItem)

expr c   = app c.d.f c.d.a
R₀ c i   = R(c.d,c.x,i)
S₀ c i v = ⌜c.ret v⌝ ∗ S(c.d,c.x,i,v)

X_G q ℓ (i,E,e,Φ) =
  ∃ c, ⌜c.q = q ∧ c.ℓ = ℓ ∧ E = ⊤ ∧ expr c = e⌝ ∗
       G c ∗ R₀ c i ∗ (∀ v, S₀ c i v -∗ Φ v)

Q_G q γ ℓ = isTaskQueueOf r (X_G q ℓ) q γ ℓ

A.dec  _     = the fixed InvGS.toDecGS
A.mask _     = ⊤
A.expr c     = expr c
A.pre  G c i = (∃ γ, Q_G c.q γ c.ℓ) ∗ R₀ c i
A.post G c i = S₀ c i
K            = A.knownAt r .NotStuck ∅
```

There is no recursive Lean definition. `X_G` mentions an arbitrary predicate `G`. Then `Q_G` uses `X_G`, and only the claim precondition uses `Q_G`. The code index excludes `γ` because [`init_spec`][init] demands a family `Val → lwp.Hyp` **before** choosing the fresh ghost name. The worker later presents the actual witness. In `X_G` the continuation is a wand so the execution rule works for the arbitrary postcondition required by `Runs`.

#### A.4.2 Prove the two generic lemmas first

**Execution.** Prove `∀ q γ ℓ, Runs r (X_K q ℓ) q γ ℓ`. Unpack `X_K`, substitute the equalities, and supply `γ` and the worker's handle to `A.pre K c i`. Apply `A.knownAt_consistent.client`, rewrite `lwpI_empty`, and use [`lwp_wand_right`][wandport] with the stored continuation. This proof only uses consistency at `K`. Requiring `Runs` at a provisional `G` would break the argument.

**Submission.** For any `G`, fixed `q,ℓ,d,ret`, and captured resource `P₀`, prove

```text
Fits r P₀
d.ℓt < ℓ
∀ x, P₀ ⊢ G ⟨q,ℓ,d,x,ret⟩
───────────────────────────────────────────────────
P₀ ⊢ isTask r (X_G q ℓ) ℓ d.f d.a d.B
```

Choose the layer and measure witnesses, then apply `floor_intro` to `P₀` **before** introducing `i,x` and receiving the worker's resources. Specialize the last premise at that one `x`. Pack the claim and `R₀` into `X_G`. The continuation forgets the extra pure result fact. The proof uses `P₀` exactly once. Combine with [`putTask_spec`][put] and its normal payment and parent-transfer premises. The callback can submit a new task without having the right to run an arbitrary provisional claim.

Together these lemmas let the [existing two execution branches][worker] continue to choose different bills and discharge their worker obligations. Keep both branches unchanged. The new adapter proves precisely the hypothesis they use.

#### A.4.3 Validate the reentrant client as a comparison with §A.4.0

Take `r = taskRank GF`. Fix `μset` from `Flag.set_spec`, and use [`putMeasure r`][chosen] from the same decoder. Let `μ* = 100 + (μset + putMeasure r)`. Reuse the port's definitions `ℓq = 2` and `ℓf = ℓq.succ.succ`. Use a different variable `z` for the flag location so `x` continues to mean execution data.

```text
decrRes k z n =
  Obl.fuel k ℓf n.toNat ∗ flagTk z k ∗ oblKids k ∅ ∗ isFlag z k ℓf

d(q,z,k,n) = (decrReentrant, vArg q z n, {k}, 1, μ*)
key(q,z,k,n,x) = ⟨q,ℓq,d(q,z,k,n),x,(· = unit)⟩

D c = ∃ z k n, ⌜c = key(c.q,z,k,n,c.x)⌝ ∗ decrRes k z n
```

1. Prove `FitsAll r D`. Use the [rank bounds for the flag and setter token][flag] and the rank-zero first-order resources. Neither the queue handle nor the worker's bill belongs to `D`.
2. Apply `knownAt_coind`. Fix a generated `G` and `ih : ∀ c, D c ⊢ G c`. Unpack the candidate, introduce `i`, unpack the precondition and keep the handle as persistent. Both the handle and the submission family now refer to this very `G`.
3. This callback only **deposits** another task. Try proving plain `lWP` for its body under these premises and using [`lwp_plain`][plain] to weaken to the guarded judgment. This works as a proof strategy because `putTask_spec` takes an arbitrary family `X` without requiring `Runs X`. A callback invoking another provisional task directly would still have to take a step before applying `A.lwp_run`.
4. For `n ≤ 0`, replay the flag-setting branch. For `n > 0`, follow the existing [fuel split][split]. Pay one unit of the flag's fuel to enqueue `{k}`. Retain exactly `decrRes k z (n−1)`. For any future execution data `x′`, the new resource entails `D (key(q,z,k,n−1,x′))`, hence the required `G` claim by `ih`. Apply the submission lemma at that `G` and invoke `putTask_spec_putMeasure` with `X_G q ℓq` and the supplied `Q_G`. Return unit, the thread state, and the reduced parent set.
5. At `K`, invoke the initial call directly with `knownAt_consistent.client` and `lwpI_empty`. Keep its result fact to match [`decrReentrant_spec`][direct]. In [`main_spec`][main] replace the initialization arguments with `fun q => X_K q ℓq` and the proof of `Runs`. Update `isDecrReentrant`, `flagAndQueue`, and their dependent proofs to refer to `Q_K`. Reuse [`guar_isTaskQueueOf`][guar], which is polymorphic in `X`.

The submission lemma is generic over callbacks meeting its premise. This validation would give one concrete reentrant example. The worker supplies the high-rank handle at execution. An unrestricted conversion from final-world `lWP`, or storing that entire handle among the low-rank captured resources, would require a further argument.

#### A.4.4 Preserve ordinary submissions alongside certified ones

The port has a useful [nonrecursive regression test][ordinary]. Its `putTask_set` works for **any** family `X` satisfying `Task.lwpFamily ≤ X`. The envelope in §A.4.1 alone offers no such inclusion. Test a second configuration with a pointwise disjunction.

```text
X⁺_G q ℓ y = Task.lwpFamily y ∨ X_G q ℓ y
Q⁺_G q γ ℓ = isTaskQueueOf r (X⁺_G q ℓ) q γ ℓ
```

Use `Q⁺_G` in the claim precondition from the start and reconstruct `K⁺` for this changed family. Prove `Runs` by cases. On the left the result already is plain `lWP`. On the right use the execution proof with the new handle. In the submission lemma inject into the right branch. The left injection discharges the premise of `putTask_set` and, through `Task.isTask_mono`, admits already floored ordinary tasks. Keep the outer floor on `taskAt`. This preserves a concrete ordinary API without claiming an unrestricted conversion to knowledge. Check that the reentrant validator still uses the right branch.

### A.5. Optional experiment · Share one knowledge construction

**Proposal, contingent on the first two experiments.** Running the second experiment under the final decoder of the first is useful in its own right. That arrangement still has two knowledge constructions. For a genuine single `K`, use one `WorldClaims` with a sum of keys and a **single support bound** `b`.

Resolve the rank mismatch explicitly. A callback stored at rank zero normally uses `b = 1`. The queue experiment needs `b = 2`. Use `b = 2` for both and move the callback name to rank one. Reprove its support and decoder equations there, including the native lifts and late-decoder adequacy. Simply retaining the rank-zero name would fail the premise `b ≤ succ 0` of `Global.dec_label`.

A shared decoder introduces a second problem. [`putMeasure`][chosen] is selected by `Classical.choose` from a theorem in a context with `InvGS`. The [flag predicates][flag] use [`untilI` and `alwaysI`][temporal], whose [canonical guarantees][canon] are defined relative to a decoder. Support bounds do not supply equalities of these expressions between two decoders. Instead, validate code separately from its current state.

1. Construct `GF` using only the callback label functor and its common key type. After `GF` exists, define a queue key `QCode GF b` like the previous key, replacing `μ` with `cost : InvGS GF → Measure` and adding `capture : InvGS GF → IPropAt GF b`. [`IPropAt`][sig] packages a native proposition and its `Fits` proof.
2. Take `C = CommonCode ⊕ QCode GF b`. Give the callback formula’s call atoms the interpretation `fun c => G (.inl c)`. Define the body independently of the queue key, then set `I_G = floorInvGS body G`. Use this exact local instance when forming the queue and its program judgments. Ensure the decoder in `W.family` reduces to `I_G.toDecGS`. Route queue references through `G (.inr c)`.
3. Evaluate `cap_G c = (c.capture I_G).val` and `μ_G c = c.cost I_G`. The code fields for the decreasing client compute `decrRes` and `μ*` under the supplied instance. Evaluate the resource functions `R_G,S_G` locally as well. Modify the previous envelope and precondition as follows.

```text
X_G q ℓ (i,E,e,Φ) =
  ∃ c, ⌜matchCall c q ℓ E e⌝ ∗ G (.inr c) ∗ cap_G c ∗
       R_G c i ∗ (∀ v, S_G c i v -∗ Φ v)

Q_G q γ ℓ = isTaskQueueOf b (X_G q ℓ) q γ ℓ
pre G (.inr c) i = (∃ γ, Q_G c.q γ c.ℓ) ∗ cap_G c ∗ R_G c i
```

4. For this client choose a **pure** candidate recognizing its code keys, with the indicated capture and cost functions. The validator obtains `cap_G c` at execution from the precondition. To submit the successor, apply `floor_intro` to the smaller capture under `I_G`, choose `μ_G` in the native task, use the inclusion of the pure candidate for the successor code, and pack the remaining linear state alongside the code. The specialized submission lemma uses `∀ x, emp ⊢ G (.inr (key x))` and a fixed capture across the choices of `x`. At `K`, execution receives `cap_K` from the envelope. No step asks that `cap_G = cap_K` or `μ_G = μ_K`.
5. For the callback proof, perform coinduction on the common summand and set the other candidate to `False`, or prove both validations together. Use the shared licence with explicit sum injections. Re-establish each trace theorem in the resulting signature. Require a test instantiating both APIs under exactly the same `W.invGS` and `W.known`.

The code proof in this particular client may be reusable. The task remains linear because the capture contains the flag token and fuel. A reusable code proof for arbitrary callbacks is a separate obligation.

**Boundary of the semantic alternative.** The type `QCode GF b` can mention `InvGS GF` because `GF` is already fixed. Feeding this type back into the functor `GF.U` used to form that very world would recreate the dependency cycle. In this design the common callback labels can refer to common codes. Queue codes travel through the existing native task storage. If a later client needs a *named* invariant constructed before `GF` that refers to arbitrary such semantic queue keys, count that as a new requirement. Test a smaller pre-world representation or an explicit formula constructor for the required operation. The single-`K` experiment alone would not establish unrestricted cross-references.

### A.6. Hand-off and acceptance criteria

| Suggested first change | Required evidence | Failure to diagnose |
|---|---|---|
| `LantanaTest/Foundations/FormulaCallback.lean` | Original integer-indexed callback theorem including fair liveness, no per-call support rewrites in the client | Missing native support or the wrong generated decoder equation |
| `LantanaTest/HeapLang/QueueProviders.lean` | Submission-only providers with peer tickets and plain lWP bodies, composed at the final handle | Using an execution rule for a ticket, relying on `Runs` inside submission, or losing a fuel unit |
| `LantanaTest/HeapLang/QueueClaims.lean` | Generic execution and submission lemmas, for all `γ` and all future run data respectively | A proof asking for `Runs G`, a boxed task, or `Fits r Q_G` |
| `LantanaTest/HeapLang/QueueClaimsClient.lean` | Reentrant client at unchanged costs, layers, and task rank, plus the original [joint theorem][joint] | Lost unit fact, duplicated fuel, omitted branch, or weakened trace guarantee |
| `LantanaTest/Foundations/SharedLive.lean` | One `W`, one `K`, both clients at the common support bound | Two nested knowledge constructions, hidden decoder transport, or circular label definitions |

The joint theorem must recover `(rMain 0 τ ∧ rQueue τ) ∧ safetyIris 0 (fun _ v => v = v1) τ` with the same behavior, fairness, initial position, and initial configuration hypotheses. [`rMain` and `rQueue`][trace] describe the return of 1, the flag behavior, and progress of the queue lock. They are not a general fairness theorem about arbitrary submitted callbacks.

Keep application experiments in tests first. Move reusable rank-independent claim rules into `ProgramLogic/Knowledge/` and rank-dependent wrappers into `ProgramLogic/Combined/` only when their signatures have stabilized. The port's [foundation checker][check] enforces this separation. Register new modules in the test aggregate. Add the new combined foundations tests to the checker’s `FOUNDATIONS` map and include user-facing tower proofs in `FOUNDATIONS_USER` in `scripts/check-surface.py` as for `CallbackTower`. Mirror the [axiom checks][axioms] and run the [port gate][gate] from the pinned port root.

```sh
lake build --wfail Lantana NoStepIndex LantanaTest
scripts/audit.sh
scripts/check-imports.sh
scripts/check-foundations.py --strict
scripts/check-surface.py
lake test
scripts/naming/lint.sh
# For each changed repository document, pass its path as an argument.
scripts/check-doc-paths.py README.md
```

Make the final target explicit. For a behavior `τ` under the original fairness, position and initial configuration premises, recover the exact [queue client conclusion][joint].

```text
(rMain 0 τ ∧ rQueue τ) ∧ safetyIris 0 (fun _ v => v = v1) τ
```

Record the number of new user-defined keys, decoders, support lemmas, temporal transport lemmas, and syntax constructors per client. Compare the queue variant with the existing linking proof on the same trace statement. If it only moves complexity into a second layer of callback-specific machinery, keep the linked queue and expose the simpler common callback API. A successful semantic bridge would show that this live client can reuse native quantification and resource transfer without extending the label syntax.

## Appendix B. Earlier source audit

This is the baseline behind the original template recommendation. The data and source checks are in `archive/v1/`. The current formula implementation is a separate experiment. The earlier classification concerns the shape of each candidate assertion. It does not assert that each example was ported.

The audit enumerated 82 files under `NoStepIndex/Examples`, comprising 59 program-logic and 23 model files. The script detects direct `Claims … where` definitions and checks source anchors. I classified the bodies by hand. Aliases, separate validity notions and proposed replacements need individual attention. The 23 rows are a case inventory, not 23 independent applications or a random sample.

| Existing claim definition | Dependence of the stored body on the varying interpretation | Additional obligation |
|---|---|---|
| [Callback][cb] | One boxed call paired with points-to | The abstract layout needs a concrete decoder. |
| [StoredTask][stored] | One boxed call | Preserve the self-store proof. |
| [KnotFactorial][fact] | A boxed universal over natural arguments | Preserve the functional post. Its total proof needs the order as well. |
| [StoredTaskTotal][total] | One boxed measured call | Preserve the measure in the key and the measured validity construction. |
| [TwoLevels][two] | One boxed call at each level | Freeze the lower interpretation and prove the required world extension. |

All five **body shapes** fit the basic template. The claim key, validity and proof of execution are separate. A single safety key cannot identify two different measures of the same call.

The additional rows give a more demanding comparison.

| Group | Count | What was learned |
|---|---:|---|
| Other knowledge constructions | 2 | The same template can store the occurrence of a claim in an update logic. The update logic retains its own validity. |
| Possible redesigns using a direct spatial call | 3 | The queue and single-slot cases fit the basic shape with suitable keys and native payloads. |
| Possible redesigns with a precondition | 4 | The extended template fits the stored triple, boxed closure, armed closure and kernel resumption shapes under the indicated native-support assumptions. |
| Native controls | 6 | Keep the existing native representation. A ticket, footprint or proof about a contextual peer serves a different purpose from a stored claim. |
| Specialized recursive labels | 3 | Cyclic nodes, a self-naming saved fact and recursive lookup need extra machinery even with the tested formula type. |

In `archive/v1/corpus.csv`, “yes” means that the indicated occurrence of knowledge has the stated shape, subject to that row's assumptions. For the formula column this includes supplying the relevant small data types for the binders. The finite `Ty` in the pilot does not itself include all kernel data. “No” means there is no uniform encoding for the whole indicated pattern under the stated representation. It does not exclude a specialized encoding for fixed resources or keys.

The four wand rows are design translations. For example, in [StoredCodeFloor][floorcode] an outer floor can enclose an entire triple. A code for `□∀a, Pre(a) -∗ G(call(a))` establishes a decoder equation for a **new** assertion. It does not imply that such a triple recovers every admissible use of the old floor. The [kernel example][kernel] also needs a proof about machine steps and continuation deposit. The word `kwp` in that example has its own definition.

[axioms]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/LantanaTest/HeapLang/ExamplesQueue.lean#L141
[baseline]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/docs/port-redesign.md#L578
[callback]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/LantanaTest/Foundations/Callback.lean#L50
[canon]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/Trace/Guarantee.lean#L481
[cb]: https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/Examples/ProgramLogic/Foundations/Callback.lean#L86
[check]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/scripts/check-foundations.py#L4
[chosen]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueue.lean#L502
[claims]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/ProgramLogic/Knowledge/Claims.lean#L55
[client]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueueClient.lean#L103
[close]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/ProgramLogic/Knowledge/Claims.lean#L253
[closed]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/BaseLogic/Ranks/ClosedWorld.lean#L26
[closing]: https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L275
[coind]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/ProgramLogic/Combined/Claims.lean#L104
[dec]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/ProgramLogic/Combined/WorldClaims.lean#L101
[design]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/docs/port-redesign.md#L555
[direct]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueueClient.lean#L251
[empty]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/ProgramLogic/Interface.lean#L165
[exchange]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/LantanaTest/Foundations/Callback.lean#L90
[fact]: https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/Examples/ProgramLogic/Knowledge/KnotFactorial.lean#L192
[fits]: https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/Model/Tower/Fits.lean#L82
[flag]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/Flag.lean#L72
[floor]: https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/Model/Tower/Floor.lean#L96
[floorcode]: https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/Examples/ProgramLogic/Stored/StoredCodeFloor.lean#L153
[gate]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/README.md#L29
[guar]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueue.lean#L593
[init]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueue.lean#L404
[joint]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueueClient.lean#L668
[kernel]: https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/Examples/ProgramLogic/Kernel/Store.lean#L156
[known]: https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L60
[labels]: https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/Model/Ghost/Labels.lean#L49
[level]: https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/ProgramLogic/Combined/Claims.lean#L61
[link]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueue.lean#L520
[live]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/LantanaTest/Foundations/CallbackTower.lean#L155
[live-body]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueueClient.lean#L114-L147
[live-guar]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueue.lean#L593
[live-handle]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueue.lean#L73-L88
[live-init]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueue.lean#L407
[live-joint]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueueClient.lean#L669
[live-old]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueue.lean#L538-L576
[live-ordinary]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/LantanaTest/HeapLang/TaskQueueUse.lean#L54
[live-put]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueue.lean#L506-L517
[live-step]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueueClient.lean#L202-L237
[live-task]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/Task.lean#L37-L61
[live-worker]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueue.lean#L144
[livesafe]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/LantanaTest/Foundations/CallbackTower.lean#L195
[main]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueueClient.lean#L295
[ordinary]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/LantanaTest/HeapLang/TaskQueueUse.lean#L52
[plain]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/ProgramLogic/WeakestPre.lean#L561
[port]: https://github.com/mit-pdos/lantana/tree/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef
[portref]: https://github.com/mit-pdos/lantana/tree/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef
[provisional]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/ProgramLogic/Knowledge/Claims.lean#L171
[put]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueue.lean#L97
[ranked]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/ProgramLogic/Combined/Claims.lean#L81
[runs]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueue.lean#L72
[self]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/ProgramLogic/Knowledge/Claims.lean#L183
[sig]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/BaseLogic/Ranks/IProp.lean#L33
[split]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueueClient.lean#L201
[storage]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/Queue.lean#L162
[stored]: https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/Examples/ProgramLogic/Knowledge/StoredTask.lean#L193
[task]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/Task.lean#L33
[temporal]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/Trace/Ranks/TemporalFormula.lean#L53
[theory]: https://github.com/mit-pdos/lantana/tree/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index
[ticket]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TicketLock.lean#L368
[total]: https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/Examples/ProgramLogic/Knowledge/StoredTaskTotal.lean#L151
[tower]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/LantanaTest/Foundations/CallbackTower.lean#L34
[trace]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueueClient.lean#L536
[two]: https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/Examples/ProgramLogic/Knowledge/TwoLevels.lean#L155
[valid]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/ProgramLogic/Knowledge/Claims.lean#L146
[validity]: https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L153
[wandport]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/ProgramLogic/WeakestPre.lean#L1011
[worker]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/HeapLang/Examples/TaskQueue.lean#L205
[world]: https://github.com/mit-pdos/lantana/blob/a9ea7a9e3fdfbc0ab1fda3cbc74d6c955c8f8fef/Lantana/ProgramLogic/Combined/WorldClaims.lean#L31
[xv-frame]: https://github.com/mit-pdos/xv6iris/blob/5cb9df992c45829f6210b3e4176962d7b7a4c408/Xv6/ProofSched.lean#L787
[xv-park]: https://github.com/mit-pdos/xv6iris/blob/5cb9df992c45829f6210b3e4176962d7b7a4c408/Xv6/ProofSwtch.lean#L292
[xv-pay]: https://github.com/mit-pdos/xv6iris/blob/5cb9df992c45829f6210b3e4176962d7b7a4c408/Xv6/SchedCtx.lean#L1079
[xv-record]: https://github.com/mit-pdos/xv6iris/blob/5cb9df992c45829f6210b3e4176962d7b7a4c408/MachCSL/SwtchCtx.lean#L169
[xv-repark]: https://github.com/mit-pdos/xv6iris/blob/5cb9df992c45829f6210b3e4176962d7b7a4c408/Xv6/ProofScheduler.lean#L720
[xv-root]: https://github.com/mit-pdos/xv6iris/tree/5cb9df992c45829f6210b3e4176962d7b7a4c408
[xv-spec]: https://github.com/mit-pdos/xv6iris/blob/5cb9df992c45829f6210b3e4176962d7b7a4c408/Xv6/SpecSwtch.lean#L35

# Lantana without step-indexing · pre-review audit

**15 December 2026** · [Reviewed source at bbf81d8](https://github.com/mit-pdos/lantana/tree/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index) · Branch `agent/no-step-index-theory`

**Recommendation — proceed with the foundations review. Revise the claims about the API before circulating the guide.** I found no soundness failure in the closed safety or termination results. The most consequential finding is a new impossibility theorem for the actual formula world. It resolves an open question in the guide and explains why the queue needs an admission proof.

## Decisions for the review

| Priority | Finding | Action |
|---|---|---|
| First | In the current full-mask task API, plain WP entails the known task **iff the task is already provable from emp**. The failure includes a genuine function with a satisfiable precondition and postcondition `True`. | Add the theorem and witness in §1. Keep the one-way execution rule and the separate registration interface. |
| First | The rank theorem proves support. Same-rank storage also needs a name whose decoder gives the intended body. | Put these two premises side by side wherever the combination is explained (§2). |
| First | The queue proof genuinely composes libraries and permits recursive use. The public application theorem also holds for a backend that discards every task. | Preserve the application file’s explicit safety qualification. Add an observable functional test before claiming delivery or preservation (§4). |
| First | The default axiom check selects transitive roots by name and a curated list. It misses termination results. | Use every package declaration as a root. This broader check passed here (§6). |
| Before relying on the API | Local instances can affect invariant identity. Stock imports restrict masks. Closing an interface need not satisfy the library transfer hypothesis. | Stabilize exported identities, document mask policy and test linking with dependent posts (§§3–5). |
| Editorial and maintenance | A few comments overstate the guard, the meaning of `▷` and the registration restriction. Two scripts can miss regressions. | Use the concrete revisions and failing fixtures in §§5–6. |

**Evidence.** The companion `lantana-audit-probes.zip` contains 15 Lean files, a reproduction script, build and checker logs, a module inventory and two script tests. A filename such as `RealCallback.lean` without a source link refers to a new file in that archive. Source links in this report point at the audited commit. The checkout was left unchanged.

**Scope.** I examined the nested Lean package, the three documents used by its gate, and the dependency interfaces relevant to the proofs. I built the entire package, checked the import graph, replayed the package declarations with Lean, and traced the critical proofs through the examples. I did not independently rederive every proof term or audit the parent Lantana implementation. This is a review of the specific semantics and statements at this revision. It gives no liveness, fairness or extraction guarantee beyond those statements.

## 1. A precise answer for the queue

The [guide’s open case](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/docs/two-foundations.md#L727) and [the application example](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/PlainNotKnownCall.lean#L31) ask about applying a value to a value with postcondition `True`. The answer is **no in general, even for a function that takes a pure β-step on every heap**. The exact criterion below is stronger than a single counterexample.

### 1.1 What the two assertions mean

Fix the [actual HeapLang formula world](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/World.lean#L139). Let `S` be its domain, `A` its claims and `K = A.known S ∅`. For a candidate `G : C → Logic` define

```lean
W G c := A.plain S ∅ G c
       -- pwp S (A.dec G) ∅ ⊥ (A.mask c) (A.expr c) (A.post G c)

V G c := A.valid S ∅ G c
c     := task f a  -- expression f a, full mask, post True
```

Here `K c` is [exactly the queue’s `isTask K f a`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/Queue.lean#L60). The queue runs it by `K c ⊢ W K c`. We are testing whether the client can **deposit** an arbitrary proof of `W K c` as that token. This is an entailment between assertions, with no update modality around the target.

The following statements are checked in `RealCallback.lean`. The first uses schematic names for readability. Throughout, `⊢ P` abbreviates `emp ⊢ P`.

```lean
criterion (fullMask : A.mask c = S) (use : G c ⊢ W G c) :
  (W G c ⊢ G c) ↔ (⊢ G c)

task_iff (g a : Val) :
  (plain (task g a) ⊢ World.known (task g a)) ↔
  (⊢ World.known (task g a))
```

The right side is validity from `emp`, so the assertion requires no resources. A closed proof of a safe callback without resources can satisfy this condition. A callback that needs a cell generally cannot. The criterion applies to every full-mask claim of this world, including claims with other postconditions. It uses the availability of particular invariant bodies and allocation rules. It does not follow from the abstract lattice construction alone.

### 1.2 Why a reverse entailment collapses the precondition

Fix `c` and `G`. Use the existing smart constructors to name the invariant

```lean
box c := (Encoded.call c).box.stated (fun G => iprop(□ G c))
H c   := (box c).handle NSet.univ
```

The handle is persistent. Its name is fixed. At decoder `G` its body is `□ G c`. Two operations of the [existing invariant API](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Formula/Invariants.lean#L107) suffice.

1. **Read.** From `H c`, open the invariant, keep a copy of `G c` and close it using the boxed token. The full mask is restored. Apply `use` and absorb the same-mask update into WP. This proves `H c ⊢ W G c`. So far the token obtained by opening was available **under an update**.
2. **Assume conversion.** Composing with `W G c ⊢ G c` yields a bare entailment `H c ⊢ G c`. As `H c` is persistent, it also gives `□ G c`.
3. **Allocate from the handle itself.** `Encoded.inv_alloc_self` accepts a proof of `H c -∗ □ G c`. Step 2 supplies it from `emp`. This allocates `H c` under an update with no cell or other precondition.
4. **Read again.** Use step 1 and absorb the update into WP. Now `⊢ W G c`. The assumed conversion gives `⊢ G c`. The converse of the criterion follows by affinity.

This is the critical place to look for circularity. Allocation with a provisional handle is sound in the current model. The unsound strengthening would be adding the missing conversion. The example uses the positive occurrence `□ G c` throughout the stored body. There is no stored negative occurrence of the task and no continuation wand in the body.

### 1.3 An inhabited, genuinely callable counterexample

Take any heap location `x` and the following task.

```text
f   = λ _, !#x
a   = #()
cₓ  = task f a
```

| Checked declaration | What it establishes |
|---|---|
| `beta`, `step` | The call performs a real β-step to `!#x` in the singleton thread pool, leaving the heap unchanged. |
| `not_free` | For **every** candidate `G`, a precondition-free `W G cₓ` would make the load safe on the empty heap. Heap adequacy and the operational stuckness lemma contradict this. |
| `from_cell`, `allocate`, `inhabited` | From `x ↦ #0`, allocate a native cell invariant. Its persistent handle proves the task uniformly by performing the β-step and opening the cell around the load. Allocate `H cₓ` using that proof. An explicit valid initial base resource supplies the one-cell state and this allocation. |
| `plain_of_handle`, `not_known_of_handle` | That **same handle** entails the plain WP at `K` and fails to entail the known claim. The failure is at the level of BI entailment. |
| `no_queue_conversion` | The concrete `Modules.Queue.closedWp` for this call with `True` post does not entail `Modules.Queue.isTask World.known f #()`. |
| `via_update` | The handle **does** yield `G c` at `G = K` under a same-mask fancy update. This follows just by opening and closing. |

This last distinction matters. The proof refutes the general **bare** conversion. It leaves open a general conversion with an update in the conclusion. In particular, the exhibited handle cannot refute an update-based rule. Ordinary same-rank registration still works, as the proof from the native cell invariant demonstrates.

### 1.4 Exact fixed points and scope

The audit proves more than `K ≠ V K`. For the actual `World.claims`, **there is no `G` with either `G = W G` or `G = V G`**. Here `W` is the whole family of plain WPs evaluated at the candidate’s own decoder, and `V` is the guarded validity above. The results are `no_plain_fixed` and `no_exact`. Even pointwise bi-entailment in the two required directions fails at the witness.

For the second equation, consistency at `G` gives `G c ⊢ W G c` by [closing the licence](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L301). Conversely `W G c ⊢ V G c` by [`valid_of_plain`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Positions.lean#L84). A reverse entailment `V G cₓ ⊢ G cₓ` would complete the impossible conversion. This rules out fixing the problem merely by choosing a different consistent solution for this operator.

**How far this generalizes.** `NoFixedPoint.lean` reduces the obstruction to one claim for a load, a constant `True` post and one user label interpreted as `□ G ()`. The family satisfies `AtLevel 1`. The richer syntax is unnecessary. Conversely this argument uses a standalone boxed claim, a persistent handle, self-allocation, access at the claim’s mask and the WP update law. It does **not** settle a redesigned world whose only recursive label is a lock and a concrete queue with mandatory physical ownership. It also does not decide the original Lantana liveness WP equation. Those are different operators.

**Recommended edit.** Replace the open case with `task_iff` and `no_queue_conversion`. Keep the original [voucher proof](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/PlainNotKnownCall.lean#L12) as an independent argument using the top knowledge. Its explanation of which claims change meaning between worlds is useful. Specify “β-redex” wherever the text assumes an application always steps. HeapLang values also include non-functions.


## 2. Soundness of the foundations and the combination

### 2.1 The rank construction is genuinely independent

Read [World](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Tower/World.lean#L47), [Fits](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Tower/Fits.lean#L36) and [Labels](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Ghost/Labels.lean#L58) together. Suppressing universes, the defining equations are

```text
Hlt r       = B × Π s < r, GF (Carrier s)
Carrier r   ≃ Hlt r → Prop
World       = B × Π s, GF (Carrier s)
IProp       = Pred World
```

Only strictly smaller carriers enter the right-hand side of the first equation. The base `B` remains visible at every rank. Assertions are upward closed on valid worlds. `Fits r P` means that, on valid worlds, agreement of `proj r` makes `P` indistinguishable. This is a property of one semantic assertion type, independent of how many steps a program takes.

Two proof obligations deserve special attention.

* A split of the lower projection must give a usable split of a whole world. The tower’s `glue` operation supplies the upper tail. Conversely, a lower frame used to test a wand or update is lifted by the unit-tail section `sect`. This is why support through `∗`, `-∗` and updates is meaningful. Testing pure formulas alone would miss the difficult part.
* Native representation uses `repr r P`, which evaluates `P` on the section. `lift` upward-closes a raw predicate and pulls it back along the projection. The round trip gives `P` when `Fits r P`. In general `floor r P = lift r (repr r P)` **entails** `P`. It is a stronger precondition, possibly `False`. The phrase “weakens it” in [Floor](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Tower/Floor.lean#L13) reverses the ordinary assertion-level reading.

The review should distinguish native storage at rank `r`, name-based storage at `r`, and observing the handle of a rank-`r` invariant. The handle observes a tag at `r` and generally needs support at `succ r`. An inhabited namespace matters for the negative result. In an empty namespace the handle is false and fits everywhere.

### 2.2 The common invariant logic carries part of the soundness argument

The combined theory also depends on a third **shared implementation layer**, the abstract registry. It supplies tags, enabling and disabling resources and pending allocation. Neither foundation alone explains how a client gets back from a masked update to a pure statement.

In [WSat](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Inv/WSat.lean#L28) and [FUpd](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Inv/FUpd.lean#L27), the central definitions reduce to

```text
entry d k       = ∃ c, tag k c ∗ ((d c ∗ ownD k) ∨ ownE {k})
fupd S d E F P  = wsat S d ∗ ownE E -∗ |==> wsat S d ∗ ownE F ∗ P
```

`wsat` tracks a duplicate-free finite list of registered names in `S` and pending space for others. A closed entry carries the body. Opening exchanges resources so the client gets the body, loses the relevant mask and owes a close. The agreement is about a **label**. Reading that label uses the ambient decoder. A change of decoder requires a theorem about the affected world. The distinction is exactly what prevents an arbitrary candidate world from inheriting all results proved at `K`.

I found the separation of [abstract registry](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Inv/Registry.lean), [pure soundness](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Inv/Soundness.lean), [flat implementation](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Inv/Flat.lean) and [tower implementation](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/InvTower/Invariants.lean) convincing. For review, check initialization, tag agreement, disjointness of open and closed resources, freshness and frame preservation before focusing on surface invariant notation. In particular, an assertion inhabited at a valid tag-only world need not be compatible with an initialized physical state and world satisfaction. The witness in §1 establishes the stronger operationally useful allocation premise.

**Sharpen the flat-world comparison.** The [guide](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/docs/two-foundations.md#L378) is too categorical about client choice. `FlatBoundary.lean` fixes the label type to `Pred B` and supplies one decoder that covers every flat assertion independent of the slot component. A client can choose any such predicate later and allocate its invariant. The same file proves that **no fixed decoder covers every assertion about its own flat world**. For each label `k`, test its interpretation at the valid world with exactly its tag at slot zero, then upward-close the diagonal disagreement. Agreement prevents a different label from witnessing that same point. The tower systematically repeats native support over lower worlds, including lower ghost state. That is the concrete benefit worth defending.

### 2.3 Knowledge is a robust post-fixed point

The small core in [Knowledge](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L50) is the cleanest part of the design. On a complete lattice and arbitrary `V : L → L`,

```text
Generated V   is the least class closed under arbitrary meets and application of V
K             = infimum of Generated V
Consistent V x means x ≤ V x
```

The empty meet generates top. Closure under meets gives `Generated V K`. Application gives `Generated V (V K)`. Hence `K ≤ V K`. For any generated `G` both `K ≤ G` and `K ≤ V G` follow the same way. The order for claim families is pointwise entailment. Top thus makes every token available, which does not make top consistent.

The introduction rule `known_coind` says that if `x ≤ V y` for every generated `y` with `x ≤ y`, then `x ≤ K`. Induct on generation to prove `x ≤ y`. The meet case takes all induction hypotheses. The application case uses the premise. There is no variance assumption on `V` here.

Three qualifications matter for the review.

* [Robust](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Knowledge/Robust.lean) characterizes `K` as greatest among the robust candidates for the generated class. Arbitrary consistent candidates may have no consistent common upper bound. The robust form is monotone even when `V` is not.
* [Cut](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Knowledge/Cut.lean#L25) uses `cutAt u V y = V (y ⊓ u) ⊓ u`. `knownAt_self` for a consistent cut recovers the cut as knowledge for this **modified** operator. It does not prove the reverse implication for the original `V`.
* Exactness is available under additional conditions, for example [`known_eq_apply`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L112). The condition compares `V K` with `V y` at all generated `y`. A syntactically positive occurrence in a stored body does not prove this condition for the complete validity operator, which also consults the decoder through world satisfaction.

### 2.4 The exact scope of the bridge

[Support](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Combined/Support.lean#L56) proves preservation of support by generation. [AtLevel](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Combined/AtLevel.lean#L56) instantiates it for claims. In simplified notation,

```text
FitsAll b G := ∀ c, Fits b (G c)

(∀ G, FitsAll b G → FitsAll b (V G))
  ⇒ FitsAll b (known V)

A.AtLevel b ∧ J.FitsAt b
  ⇒ ∀ c, Fits b (A.known (below b) J c)
```

`AtLevel` requires support of world satisfaction and posts at supported candidates, the mask bound, and support of the state interpretation and fork post. The proof constructs the support of `runSpec G`, joins it with `J` and uses support of the step and WP. This is a substantial proof. Its conclusion makes `K c` eligible as a meaning at the preceding rank.

What is missing from [the README’s shorthand](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/README.md#L34) and [the guide’s summary](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/docs/two-foundations.md#L412) is a **representation witness**. For a fixed user decoder `D` the exact theorem is

```lean
Storable D r P ↔ Fits r P ∨ ∃ u, D r u = P
```

`Storage.lean` checks a counterexample with a user name at every rank, always decoded as `True`. A load claim satisfies `AtLevel 1` and `Fits 1 (K x)`. A native rank-zero cell handle gives that claim, so it holds at the tag point. It fails at the unit by empty-heap adequacy. Those worlds agree below zero, ruling out `Fits 0`. The sole user meaning is `True`, which also fails to represent the claim. Lean proves `¬ Storable D 0 (K x)`.

**Suggested replacement for the central statement.** If validity preserves support at `succ r`, then each known claim fits there. To store it at `r`, supply a code of rank `r` and a decoder equation. In the formula language `.call` supplies this code. For composite assertions `Encoded.read` supplies the equation. Native storage is available at `succ r`. The existing [`two_routes` theorem](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Combined/Support.lean#L115) already makes both premises explicit.

### 2.5 An independent stress test without programs

The current [StoredUpdate](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/Model/Foundations/StoredUpdate.lean) is unusually valuable. `StoredGap.lean` proves for the actual `V = valid 0` that no exact `G = V G` exists and that `V` is neither monotone nor antitone **even on generated candidates**. A copy to an empty destination is a legal claim, although the successful copy rule requires freshness. A reverse implication at that claim would allow a source slot in an infinite namespace to justify its own allocation, then execution would have to return a handle in the empty namespace. `StoredCollision.lean` also rules out the two required reversals for colliding singleton destinations by tag agreement. Neither argument resolves the restricted fragment where every destination is infinite.

`UniformRun.lean` shows that a real allocated slot at generated top cannot in general be run. `Guards.lean` separately excludes arbitrary raw-token execution. A proof of a particular step from a handle and a proof that every generated token may run have different hypotheses. The closed pending-to-shot endpoint alone can also be proved by a basic update. Keep the internal slot and copy lemmas visible in the review, since the endpoint alone does not test the need for recursive storage.


## 3. Program logic, closure and linking

### 3.1 Which recursion is justified where

Three different recursive constructions share notation. Keeping them distinct prevents most apparent paradoxes.

| Construction | What varies | Justification |
|---|---|---|
| `Carrier r` | The lower resource world | Well-founded recursion on strictly smaller ranks |
| `gwp` and `pwp`, or `twp` | The continuation judgment, with domain, decoder and interface fixed | Monotonicity of the step in that judgment, with generalized coinduction for safety and induction for total correctness |
| `known V` | The candidate meanings, which can change the decoder, post and available calls | Closure under meets and application, giving one-way consistency without monotonicity of `V` |

The [physical step](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Judgment/Core.lean#L61) sends values to an update of the postcondition. For a non-value it quantifies over compatible states, demands reducibility, considers every primitive step and reestablishes state, the reduct at the original mask and **all** forked children at the domain mask. [`wpStep`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Judgment/Closure.lean#L35) adds a same-mask update and an alternative for an ambient call in context. These quantifiers and the masks are the key adequacy checks.

[`gwp S d J r g E e Φ`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Judgment/Judgment.lean#L97) has a hypothesis `r` usable immediately and `g` usable after a step. These letters are unrelated to a storage rank. `pwp` sets the immediate hypothesis to bottom. At both hypotheses empty, `pwp_eq_gfp` identifies the result with the greatest fixed point of `wpStep`. The [closure proof](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Judgment/Closure.lean) and [GPaco construction](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Coinduction/GPaco.lean) are therefore more important to audit than the convenience tactics.

For [claims](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L157), the order of operations is essential.

```text
valid G c = wpStep S (dec G) J
              (pwp S (dec G) (runSpec G ∪ J) ⊥)
              (mask c, expr c, post G c)
```

The first judgment step can use `J`. Only the continuation gains `runSpec G`. A provisional token `G c` can then be used via `gwp_run_post` when the claim expression is a non-value, the mask contains its mask, and the current interface includes the run specification. This is the exact rule that permits recursive callbacks. There is no general elimination of an arbitrary generated `G` into closed WP.

To close, [`CallSpec.pwp_close`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Judgment/Call.lean#L100) demands that each added call can take a step against the residual interface into a judgment that may again use the union. Consistency supplies that witness for the run specification. [`Claims.known_pwp`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L351) removes the provisional licence. It **retains** `J`. Adequacy is applied after the remaining interface is closed. The [HeapLang endpoints](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/HeapLang/Adequacy.lean#L61) check all reachable threads, the main return if present, or strong normalization for the total judgment. There is no fair-scheduling hypothesis or eventual callback execution in the safety result.

### 3.2 Three easy-to-misread rules

**The guard.** [The self-run argument](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L223) works for non-values. The claim that removing the guard makes *every* family consistent needs this qualification. In `Guards.lean`, a claim about `#()` with post `False` and the everywhere-true candidate fails even the unguarded judgment. Inversion at a value yields an impossible update to false. The motivating danger remains real for stuck non-values, which could invoke their own specification. Also, for open `J` a judgment step can be an ambient call. A physical step is obtained only after discharging the relevant assumptions and treating the value case separately.

**Bind and atomicity.** Usual context composition is available. [`gwp_bind_guarded`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Judgment/Judgment.lean#L421) uses a non-value premise to make the guarded hypothesis available in the continuation. [`gwp_atomic`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Judgment/Judgment.lean#L473) uses a weaker interface inside the mask change. Its essential shape is

```text
fupd E₁ E₂ (pwp S d ∅ ⊥ E₂ e (λ v, fupd E₂ E₁ (Φ v)))
  ⊢ gwp S d J r g E₁ e Φ
```

The inner computation must be justified without the ambient interface and without coinduction hypotheses. The atomic elimination instance is `elimModal_fupd_gwp_atomic`. The [README](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/README.md#L274) names the same-mask instance. This affects which proof scripts work while an invariant is open.

**Total claims.** [`twp`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Judgment/Total/Judgment.lean#L30) is the least fixed point of `wpPre`. [`tknown`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Knowledge/ClaimsTotal.lean#L103) is parameterized by a relation. Extraction by `tknown_twp` requires `WellFounded lt`. The distinction is necessary. `Guards.self_edge` proves `lt c c → (P ⊢ A.tknown lt S c)` for arbitrary `P`, using the self-assumption as its own smaller call. This is safe because the extraction theorem blocks such a relation. Export a well-founded relation bundled with any token advertised as a termination guarantee. The [factorial example](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Knowledge/KnotFactorial.lean#L492) reaches a genuine total theorem.

### 3.3 Closing one library versus transferring a proof to another

The [linking example](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Knowledge/Linking.lean#L132) is a positive control. A lower library calls an upper callback and the final theorem is closed. Its callback post is independent of the candidate, the decoder is fixed, and the concrete final instance does not require a change in domain. These choices make the central transfer conditions tractable.

[`known_le_known`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L409) demands expression and mask compatibility, a world extension and post weakening at every generated target candidate, and in particular

```lean
∀ G', A'.Global S' J' G' →
  J ≤ CallSpec.family (A'.known S' J') (A'.runOne G') ∪ J'
```

**This last hypothesis is strictly stronger than implementability in the closed target.** `LinkBoundary.lean` constructs a fixed decoder and two Boolean-indexed claims.

* The false key is a value with post `False`. `K false` cannot hold from `emp`.
* The true key is a trivial function call returning unit. Its post is `v = () ∨ G false`. The first branch gives `⊢ K true` uniformly.
* `J = runSpec K` is fully closable by consistency. At generated top, however, inclusion would need a continuation transporting `v = () ∨ True` to `v = () ∨ K false`. At the hypothetical result `#0` that would give `⊢ K false`. The other key cannot match the expression.

The unreachable return value is intentional. Order on call specifications tests every continuation result. Operational correctness of the call only needs the real return. This refutes automatic discharge of that hypothesis, leaving other linking strategies available. For a library boundary, prefer a stable public postcondition or supply an explicit adapter. A useful next test would link two independently defined fragments where one callback actually returns a token governed by the other and the lower code calls back into the upper one.

## 4. What the client examples establish

### 4.1 The queue is a real positive example

Trace [`Queue.elementCode` through `layout`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/Queue.lean#L70). In a candidate world the unlocked queue contains a cell encoding the list and, for each pair `(f,a)` in the list, `G (task f a)`. Its code is positive in these tokens. The handle is stable as syntax while opening recovers the decoder-specific meaning. The [generic queue proof](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/QueueLibrary/TaskQueue.lean#L97) takes the decoder equation, mask, expression and post as a layout. It proves submission and execution separately. At the closed implementation the worker gets its call rule from `known_pwp`. The worker’s looping proof uses program coinduction.

[Group registration](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/QueueRegistration.lean#L33) uses a candidate family

```text
X c = ∃ j, ⌜c = task (f j) (a j)⌝ ∗ D j
```

At a generated `G` above `X`, the recursive hypotheses give `D j ⊢ G (task (f j) (a j))`. The body receives abstract send, poll and call operations and an embedding of existing tasks. The supplied β-step validates the call. Coinduction then discharges the assumption. This explains how the [counter job](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/Contracts.lean#L93) can put itself back in the same queue without any global conversion from ordinary WP.

There are two distinct kinds of modularity.

* A [registered provider](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/Registration.lean#L66) proves its body uniformly in the abstract registry, decoder and call interface. That interface gives no generic right to decode a private invariant. It can still delegate to an already admitted task that opens one. “Cannot open its own invariant” is too broad as a statement about callback behavior.
* [`scheduleExchange`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/QueueLink.lean#L70) uses a directly proved formula-world claim and the ordinary send theorem. It shows that the queue can take an invariant-using callback. The proof of that callback knows more about the world than a generic provider does.

Keep both tests. Add a genuinely mutual two-member registration with distinct preconditions. The general theorem quantifies over a small index type. Its single-member specialization does not exercise collisions, index dependence or the transfer of resources across two members.

### 4.2 A control experiment for specification strength

The [contracts](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/Contracts.lean#L66) let `Send` consume a task and return unit, `Poll` establish safety with post `True` and `Call` run a supplied task. The [application](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/Application.lean#L28) returns the literal `#37`. Its file header correctly calls this a safety theorem. The [linked theorem](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/QueueLink.lean#L60) says that every reachable thread is safe and **if** the main thread returns, its value is `#37`.

In `Discard.lean`, initialization, submission and polling immediately return unit. The handle is `True` and the task predicate is the plain WP in the mailbox world. The implementation discards every submitted task, yet proves the four operation contracts, instantiates the three provider body lemmas, packages the jobs and uses the unchanged `application_wp` plus heap adequacy to recover the same conclusion. This control uses the provider interfaces directly. It does not test the stronger registration premise. It says nothing adverse about the behavior of the real queue implementation.

**Scheduling matters even for the real implementation.** The [concrete list is LIFO](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/QueueLibrary/Code.lean#L9). Consider a single worker, an older pending task and a newer callback that puts itself back before returning. The worker can repeatedly take that callback while the older one remains buried. This is a scheduling argument from the code, separate from the mechanized control. Fair scheduling of the worker thread alone would not imply fairness among jobs.

**A better functional regression.** Keep the existing reusable safety API. For a second test, expose a queue state or a receipt related to a worker-visible event. With no competing worker, prove a successful enqueue followed by one successful dequeue returns the same job and transfers its resource. Require evidence that the success branch occurs in this controlled run. For concurrent clients, give a conservation statement relating acceptance, queued items, in-flight ownership and completed events. A test assuming only “if a task runs” still admits the discard implementation. Eventual execution of every accepted job needs separate progress assumptions.


## 5. Formula language and public API

### 5.1 A good abstraction boundary, with two different proof obligations

The current [formula type](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Formula/Formula.lean#L148) is one open grammar over `X`, with native leaves, call leaves and nodes of a fragment identified by its slot. A claim contains a mask code, an expression and a post `Val → Form … X`. There is no recursive family of syntactic levels. The rank enters through the carrier chosen for `X`, the level’s algebra and the decoder.

A fragment declares operations and positions. Its [algebra](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Formula/Formula.lean#L228) can inspect both the raw child codes and their interpreted assertions. It proves that support of the children at `succ r` implies support of the result there. The level handles native leaves by lifting, and **the call equation is direct**.

```lean
L.eval G (.call c.mask c.expr c.post) = G c
```

This equality holds for every candidate. [`fits_eval`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Formula/Formula.lean#L277) separately assumes `FitsAll (succ r) G`. Any earlier account with a floor inserted into every call leaf should be retired for this branch. Off-support agreement can be justified by `same_on_support` under its hypotheses. It does not permit replacing the decoder in an arbitrary client judgment.

[`Encoded L`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Formula/Code.lean#L86) carries a formula, a semantic family `pred` and `read : ∀ G, L.eval G form = pred G`. The first proof obligation is thus **reading and support**. Constructors and installed algebras handle much of it. The second is **admission or transport**. The user still owes a program proof, a uniformity premise or a suitable bridge. The impossibility theorem in §1 precludes synthesizing that last obligation for arbitrary full-mask tasks.

[Binder codes](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Formula/Binders.lean#L53) include small data, the universe of such data, the lower carrier, arrows, lists and extension operations. In the example the formulas and propositions live in `Type 1`, while the base language values live in `Type`. The code `.lower` denotes `Carrier r`, a raw predicate representation. The lift covers every fitting assertion, but distinct representatives can have identical lifts. Clients that compare raw codes or apply arbitrary functions to them can distinguish representatives. State an extensionality requirement if a library advertises quantification over **semantic assertions modulo equality**. The supplied syntax does not quantify over arbitrary same-universe types including its own formula type by a generic binder.

### 5.2 Precise rules for positive, negative and mixed uses

For the [replacement theory](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Replacement.lean#L40), let `W c` abbreviate the plain WP at `K`. “Deposit” means replacing `W` by `K` inside the formula, and “withdraw” means replacing `K` by `W`.

| Occurrence | What follows from `K c ⊢ W c` | What needs extra evidence |
|---|---|---|
| Positive, e.g. `R ∗ K c` | Withdraw as `R ∗ W c` | Deposit from a bare WP. Usually prove `D ⊢ K c` directly by registration or uniform validity. |
| Negative, e.g. `K c -∗ R` | Deposit a wand that already accepts `W c` | Use a stored wand on a bare WP. Supply `D ⊢ K c` or an appropriate bridge under the available context. |
| Mixed, e.g. `K a -∗ K b` | Given an admitted input, get a runnable output | Replacing both ends in one direction requires evidence at the opposing polarity. A direct mixed proof can avoid general conversion. |

[`mixed_intro`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Positions.lean#L133) asks for `F ∗ G a ⊢ valid G b` at every generated `G`. [`stable_call`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Positions.lean#L111) is a sufficient condition for exact conversion when every candidate world extends the closed world and the post weakens appropriately. The [same-rank counterexample](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/NoSameRankImport.lean) explains why that condition is substantive. In `RealCallback.no_general_negative` the continuation asking for the very token recovers the failed positive conversion. An arbitrary wand supplied by a caller and a negative occurrence in a recursive record are separate issues. Polarity says which implication is needed. The proposed interface determines whether it can be proved.

### 5.3 Three identities that should be explicit at library boundaries

These are observed elaboration or representation hazards. Lean still proves exactly the term it elaborates.

| Witness in the archive | Mechanism and consequence | Recommended interface |
|---|---|---|
| `RankIdentity.different_handles` | [`HasRank`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Tower/HasRank.lean#L34) is an upper bound. A local valid bound of 1 changes the elaboration of the same [`invP NSet.univ emp`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/InvTower/Invariants.lean#L171). One handle fits at 1 and the other does not. | Define each public handle once and fix `(r := …)` at its definition. Keep inference for local proofs. |
| `RankIdentity.different_components` | [Product ownership](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Ghost/Base.lean#L60) elaborated at independent types selects distinct projections. Re-elaborating `ownBaseIn pending ∗ ownBaseIn shot` after specializing to two identical one-shot components selects the same route twice. The latter entails false despite validity of the pair. | Tag duplicate components or export explicit projections. Test specialization with repeated component types. |
| `DuplicateSlots.by_route` | Installing the same [fragment](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Formula/Formula.lean#L170) at two slots yields equal `.pred` but unequal `.form` for the same `Encoded.fact True`. Handles observe the code. | Share an exported code or a canonical installation across libraries. Make deliberately distinct slots explicit. |

Equal interpretation is enough for ordinary rewriting of the interpreted assertion. It need not identify two resources that carry distinct labels. Keep [`NoRewriteUnderHandle`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/NoRewriteUnderHandle.lean) alongside the duplicate-slot test.

### 5.4 Imports and masks

[`Level.Above`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Formula/Import.lean#L76) requires a strict rank increase, agreement with the lower closed decoder on lower names, and enlargement of each mask. It gives a useful theorem about importing a closed lower result. A general lower ambient specification still needs separate treatment.

**The stock constructor makes a stronger choice.** [`Level.above`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Formula/Import.lean#L146) adds every newly admitted rank to every mask code. Thus even the smallest coded upper mask contains every upper namespace. `UpperMask.no_code` proves that, after removing an inhabited upper namespace, no code can have its meaning contained in the residual mask. This obstructs a coded call whose claim mask must fit there. Closing before calling works, as in [ImportReader](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/ImportReader.lean#L154). Changing the mask policy alone will not change the empty inner interface of `gwp_atomic`.

**A checked alternative.** Choose sets of invariant names as codes from the beginning and interpret `E` at rank `r` by `E ∩ below (succ r)`. `UpperMask.exact_mask` proves exact representation of every in-domain mask. `still_above` preserves the existing `Above` relation. This construction changes the chosen mask representation. It does not automatically migrate existing codes or client proofs. Consider offering it alongside the full-access policy.

**Make promotion safe by construction.** [`Level.promote`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Formula/Import.lean#L89) computes `repr r'` of the old post even if `r' = r`. `Promote.lean` proves a same-rank handle post can become `False` and is genuinely different for an inhabited namespace. The correctness theorem `Above.post_eq` has the right hypotheses. Expose promotion through `Above` or require a strict rank witness on the ordinary constructor. Retain raw truncation under an explicit name if useful.


## 6. Code structure and reproducibility

### 6.1 What to preserve

The cleanup has largely achieved the intended separation. The theory can be read in four directions, with a small number of joining modules.

| Layer | Modules | What a reviewer should trace |
|---|---:|---|
| Shared model | 14 | Order, affine predicates, registry, masks, allocation, flat instance and soundness |
| Rank-dependent model directories | 19 | Tower, ghost state, tower invariants and heap. Two heap modules themselves use neither foundation. |
| Knowledge model | 6 | Generation, robustness, cuts, BI specialization, monotone case and measure |
| Model combination | 1 | `Support` imports both foundations and proves preservation under generation. |
| Shared program logic | 10 | Generalized coinduction, judgment, calls, worlds, safety and total adequacy |
| Program-specific extensions | 6 | One ranks module, four knowledge modules and one joining module |
| Formula façade | 6 | Signature, interpretation, smart constructors, connectives, binders, invariant rules and imports |
| HeapLang | 8 | Concrete rules, tactics, context inference and adequacy |
| Examples | 52 | Ten model tests and 42 program tests |
| Aggregators | 2 | [Theory](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Theory.lean) imports 70 theory modules. [NoStepIndex](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex.lean) adds the examples. |

The repository’s [review guide](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/docs/no-step-index-review-guide.md) counts the 123 files inside `NoStepIndex/`, including `Theory.lean`, for 23,024 lines. Including the 79-line outer aggregator gives **124 files and 23,103 lines**. The independent inventory found 347 direct internal import edges including aggregators. Every module is reachable from the outer root. The theory root reaches no examples. The script directory is additional tooling. Relative to the previously discussed `8a4f3bc`, the package-only Git diff reports 252 changed paths, 8,465 insertions and 52,966 deletions. Those numbers include moved and rewritten code.

The strongest structural evidence is the same callback proof exercised [abstractly](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Foundations/Callback.lean), [on the flat registry](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Foundations/CallbackFlat.lean), [in the tower](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Foundations/CallbackTower.lean) and [against a different decoder](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Foundations/CallbackDecoder.lean). The [second formula assembly](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/Link.lean) also tests a third-party fragment and a binder extension. Preserve these examples when simplifying the directory tree.

### 6.2 Where the structure still costs reviewers time

* **Import roots.** Document `import NoStepIndex.Theory` as the normal library entry and reserve `import NoStepIndex` for the full suite. The latter imports every example and its instances. Keep the existing split.
* **Concentrated dependencies.** Excluding the aggregators, 87 modules transitively import `Registry`, 84 import `WSat`, 83 import `FUpd`, 70 import `Judgment/Core` and 66 import `Judgment/Judgment`. Freeze these interfaces early. The independent `modules.csv` reports direct imports and transitive users for each file.
* **Long proof paths.** `Judgment.lean` has 532 lines, `Formula.lean` 453 and `Claims.lean` 439. Consider grouping the public rules by immediate assumptions, guarded assumptions and closure. In `Formula.lean`, separating the grammar and algebra from the program-facing wrappers would let reviewers check universe bounds before they inspect WP. File size alone does not justify a split.
* **Proof automation.** Several [scoped notation declarations](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Formula/Formula.lean#L201) deliberately turn hygiene off and rely on local variable names. Keep a small downstream test using different binder names and explicit types. In particular, test proof scripts with duplicated component types and with a locally weakened rank. The identity examples in §5 are higher priority than cosmetic naming fixes.
* **Unexercised generality.** I found no concrete leaf call specification in the examples whose result genuinely depends on the recursive judgment argument `W`. The generic combinators do forward it. Add a nontrivial instance with its own [`FitsAt` proof](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/ProgramLogic/Ranks/WeakestPre.lean#L113), use it under bind and close it. This would test whether the exported obligations match a higher-order library.
* **The back-edge example.** [`loop_pwp`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Examples/ProgramLogic/Basics/BackEdge.lean#L28) assumes that any returned value satisfies `ctx (ofVal v) = ctx e₀` while `e₀` is a non-value. For injective syntactic filling, any such return is impossible. Partial correctness still permits divergence. The theorem is generic and does not exhibit a returning instance. Supply one in an appropriate machine model or label it a conditional lemma. Also qualify the comment that a pure step always follows a return in HeapLang. A return of a location in a load context can be followed immediately by a heap operation.

### 6.3 Trust and gate results

The following were run on Linux with Lean 4.34.1, the pinned [Iris dependency](https://github.com/dongjaelee1/iris-lean/tree/439abbbb32bd4986c5b47174c9ce51adb1f6f01f), Python 3.12.16 and the checked-in manifests. The parent checkout supplies the shared package directory, documentation and naming scripts.

| Check | Observed outcome |
|---|---|
| Fresh `lake build` | 379 jobs completed, no build warnings |
| [`scripts/check-all.sh`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/scripts/check-all.sh) | All seven stages passed. The subsequent build reported 377 jobs. Layers, references and guide passed. |
| Batteries and naming checks | Three expected unused `HasRank` arguments. 41 naming findings in 2,193 declarations, all allow-listed. The lint log’s “3 errors” is the expected baseline. |
| Package [axiom gate](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/scripts/Axioms.lean#L79) | 3,603 constants, no package axioms and no direct `sorryAx`. The 23 name-selected and 50 curated roots depended only on the standard three. These sets need not be disjoint. |
| Independent `EveryDecl.lean` | Walked all 3,603 imported package declarations including 2,152 theorem entries in the environment, with 120 modules contributing declarations. Transitive axiom union exactly `propext`, `Classical.choice` and `Quot.sound`. |
| `lake env leanchecker -v NoStepIndex` | All 124 package modules replayed successfully from imports. |
| `lake env leanchecker --fresh -v NoStepIndex` | Root and imported declarations replayed successfully in a fresh environment. This uses Lean’s own kernel. |
| Independent Lean probes | All 15 files compiled with both implicit-variable options disabled and warnings treated as errors. The logs include `#print axioms` for the main results. |

**Coverage gap in the standard axiom gate.** [`closedName`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/scripts/Axioms.lean#L29) matches the strings `safe`, `adequacy` or `soundness`. [The actual transitive loop](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/scripts/Axioms.lean#L97) adds the explicit main list. This misses `twp_total`, `twp_total_heap`, `Knowledge.KnotFactorial.main_total`, `Formula.Factorial.factorial_result` and `Formula.ImportReader.main_result`. The guide mentions the name convention but the [README](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/README.md#L108) describes the result more broadly. Use [the existing module-origin filter](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/scripts/Axioms.lean#L23) to run `collectAxioms` for every package constant, as in `EveryDecl.lean`. Keep the curated list for discoverability. This change would close the selection gap. I found no actual extra axiom.

**Two reproducible tooling defects.** `gate_tests.py` creates temporary copies, checks that the binders elaborate in Lean, then changes only the spelling or layout of the added hypothesis. It also introduces a missing row and a phantom row in a copied guide.

| Fixture | Actual result | Repair |
|---|---|---|
| [Layer rule R5](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/scripts/check-layers.py#L349) | `(h : Monotone V)` fails as expected. A line break after the colon or the qualified name `NoStepIndex.Lattice.Monotone` passes. | Inspect elaborated declaration binders in Lean. If keeping a lexical lint, call it a heuristic and test common formatting variants. |
| [Guide repair](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/scripts/check-guide.py#L75) | `--fix` exits zero and reports differences fixed. An immediate ordinary run exits one with two unresolved differences. | Rewrite counts, then rerun validation and return its status. Ordinary validation already catches the errors. |

The import and citation tests are valuable maintenance checks. They cannot establish that a cited theorem proves the prose claim. For portability, specify Python 3.12 or newer for the [nested f-string](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/scripts/check-layers.py#L363) or change the quoting, and eliminate the [GNU-style in-place sed invocation](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/scripts/naming-lint.sh#L27) if supporting macOS. Running the gate from the nested directory in CI on a fresh checkout would also exercise its dependence on the parent repository.

### 6.4 One terminology correction for Iris readers

[`Pred.later`](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Logic/Pred.lean#L117) is the constant true predicate. In particular `▷ False` holds at every valid resource. The [BI instance](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Logic/BI.lean#L101) implements the interface with that interpretation. Some [resource algebra proofs](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/no-step-index/NoStepIndex/Model/Heap/HeapCam.lean#L190) quantify over the imported `SI`. The [guide’s phrase “anywhere”](https://github.com/mit-pdos/lantana/blob/bbf81d8d207c6b5f3d7bfa25c34b9b14dda35bb8/docs/two-foundations.md#L845) is therefore inaccurate.

Suggested text for the introduction follows.

> The semantic assertion model has no step index. Its Iris BI compatibility instance interprets later as True. Program proofs gain recursive hypotheses through guarded program steps or well-founded descent. The implementation reuses the resource algebra interfaces of Transfinite Iris-Lean.

In particular, do not expose a general rule eliminating this dummy later. The absence of a meaningful step-indexed later is compatible with the explicit guarding in §3.

## 7. Suggested review sequence and acceptance criteria

| Pass | Read together | Decision or regression to require |
|---|---|---|
| 1 · Resource model | `Pred`, `Registry`, `WSat`, `FUpd`, `Soundness`, `World`, `Fits` and `Labels` | Check the unit-tail and gluing arguments and the exact image of a decoder. Retain `FlatBoundary` and `Storage`. |
| 2 · Knowledge | `Knowledge`, `Robust`, `Cut`, `Measure` and `StoredUpdate` | State precisely what is maximal. Check the strict gap and both failed variances in `StoredGap`. |
| 3 · Program logic | `Core`, `Closure`, `GPaco`, `Judgment`, `Call`, `Claims` and both adequacies | Check that the first step excludes the new licence, residual interfaces survive closing, and total elimination requires well-foundedness. |
| 4 · Combination and syntax | `Support`, `AtLevel`, `Formula`, `Code`, `Invariants`, `Import` | Pair support with actual decoder witnesses. Run `RealCallback`, `Promote`, `DuplicateSlots` and `UpperMask`. |
| 5 · Clients | `TaskQueue`, `Queue`, `Registration`, `QueueRegistration`, `QueueLink` and `Linking` | Check the proof that re-enters the same queue. Read `Discard` and `LinkBoundary` next to the positive examples. |
| 6 · Release gate | `check-all.sh`, `Axioms.lean`, `check-layers.py` and `check-guide.py` | Run the all-declaration check and convert the mutation fixtures into regressions with the corrected expected outcomes. |

**Reproduction.** From the nested package in a checkout at the reviewed revision, set `kit` to the absolute directory containing the extracted `check.sh`. The archive README lists the full replay and fixture commands. For the central result alone, run

```bash
lake build
lake env lean "$kit/RealCallback.lean"
```

**Bottom line.** Keep the two independent foundations, the explicit support theorem, the unstratified formula grammar and the proof-carrying constructors. The most valuable improvement is to make three promises visibly separate in the interface. A proposition can have a rank bound. A decoder can represent it at a particular rank. A program proof can admit a runnable token. The current implementation has real examples of all three, and the checked counterexamples show exactly where one promise fails to imply another.


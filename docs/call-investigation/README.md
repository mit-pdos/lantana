# Closing call specifications and proving stored claims

Study of [Call.lean](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Call.lean)
at `db320d1b`. The Lean files in this directory are experiments. The study itself left the
package, its API and its build configuration unchanged; the work that followed the evaluation
added extension modules to the package and nothing else ([Results.md](Results.md)).

**Implementing the guarded interface?** Start with the
[agent handoff](Handoff.md). It includes two checked Lean examples,
a callback test and the remaining work.

**Evaluated on 2026-12-22.** [Evaluation.md](Evaluation.md) reviews this study for
mathematical generality and for usability, and narrows the decision below.
[Alternatives.md](Alternatives.md) sorts the ways of supporting impredicative proofs
without a step index into four families, proposes one that this study did not try
(a continuation's proof parked in the weakest precondition's own pool), and
holds the plan of the work that follows. [Results.md](Results.md) records its outcome.
[Parked.md](Parked.md) is a second round on that proposal alone: how far parked proofs go,
and which of their restrictions are necessary.

## Accepted interface decision

Use ordinary guarded WP hypotheses as the **primary proof interface** for stored
claims. Hide the library parameter `J` on the default path by specializing it to
`∅`. A user proving a callback should see its token, precondition, guard and
continuation. The library argument should require no inference or explicit input.

Keep both mechanisms in the underlying theory and let clients opt into an
explicit `CallSpec`. Guarded hypotheses describe provisional proof obligations.
An ambient library describes available operations, including operations with
callbacks. A proof may need both. Keep the existing meaning of canonical
knowledge and the guard on the first step. This decision concerns the public
interface. The files here prototype it for review without changing the package.

[The expressivity study](Expressivity.md) tests this decision on literal
mixed-polarity invariants and xv6-style context switching. For nonreturning
harts, the two ways to invoke local claims give **equal validity at every
proposal**. The choice of saved evidence is a separate issue. An opaque
final WP wand need not certify a continuation at every proposal. The study
checks that separation and a two-role construction that can preserve the wand
at a fixed WP.

[Certified knowledge, exact recursion and the invariant decoder](Decoder.md)
continues the study with the decoder recomputed from the recursive
interpretation. It gives necessary and sufficient tests for preserving an
interface or accepting all final callers, then applies them to the process
lock and switch. It also checks which resources the earlier machine actually
needs.

[Can xv6 suspend and resume its own proofs without step indices?](Feasibility.md)
asks what a port needs when the callers can change. It separates immediate
creation of saved work from guarded execution, tests nested suspension,
and gives a criterion for ruling out a proposed division of ownership.
It recommends two MachCSL experiments before a full port.

### Revision after the evaluation

The decision stands in substance: `known`, validity and the guard keep their
meaning, and a claim may be proved as an ordinary weakest precondition with the
claims as guarded hypotheses. Its form is narrowed
([reasons](Evaluation.md#usability)).

* **No second judgment at `Sig`.** The guarded rule is a derived introduction at
  `Claims`, for every `J`. At `Sig` its premise is the existing judgment
  `S.gwpAt G ⊥ O`, where the licence already runs a token anywhere, so the public
  interface is unchanged. A judgment at `J = ∅` could not call the library's
  triples, which are stated at the licensed judgment.
* **The default path that hides `J` is for languages with no return value.** There
  the guarded form equals validity (`tail_valid`), and neither a `CallSpec` nor a
  licence is needed.
* **The retained knowledge `E` is recommended for the second review's decision D1**,
  as a library beside `known` until the theory lane decides.
* **The xv6 port is not committed to tickets and wrappers** before the parked-proof
  alternative has been tested.

## Conclusions

**Universal closing is exact.** If the goal is to remove an interface from every
partial WP over a fixed ambient library, the hypothesis of `pwp_close` is both
necessary and sufficient. Testing callbacks in the **source** WP matters. The same
result holds with an arbitrary common coinduction guard. For ordinary triples the
test reduces further to one target WP per nonvalue operation.

**The six rules are a useful derived API.** They do not exhaust comparison of open
WPs. In particular `gwp_call_le` imposes an inclusion on all instances to justify one
use. A smaller set of semantic principles derives all six and also compares unrelated
interfaces. Individual programs, resource-bearing links, and total correctness have
different specifications of success.

**The primary rule for stored claims** places the declared triples in the physical WP's existing guarded
parameter. It proves the same-rank examples below. Using that rule as the *definition*
of knowledge can change the theory, as a checked four-expression countermodel shows.
If separating the physical WP from the library layer is a design priority, a different
construction with an outer greatest fixed point gives exactly today's semantics.

| For this task | Start here |
|---|---|
| Prove an implementation of ordinary triples | [`triples_target_iff`](CallStudy/Rules.lean#L240) |
| Implement mutually dependent operations using a guard | [`close_iff`](CallStudy/Rules.lean#L86), [`staged_iff`](CallStudy/Rules.lean#L162) |
| Change interfaces, guards or decoders | [`compare_guarded_iff`](CallStudy/Comparison.lean#L109) |
| Justify the two distinct recursive constructions | [`relative_eq`](CallStudy/Factor.lean#L64), [`known_eq`](CallStudy/Contracts.lean#L91) |
| Write a stored-callback proof | [`cofix_step`](CallStudy/Direct.lean#L132), [`run`](CallStudy/Direct.lean#L62), [`swap_task`](CallStudy/Stored.lean#L58) |
| Hide the ambient library and keep a physical guard | [`establish` and `resume`](CallStudy/Tail.lean#L106) |
| Store one WP in both polarities | [Literal body and accessor](CallStudy/Mixed.lean#L145), [uniform limit](CallStudy/Boundary.lean#L30) |
| Compare the two ways to prove a context switch | [Handoff](CallStudy/Switch.lean#L106), [hart proof](CallStudy/Machine.lean#L302), [migration and safety](CallStudy/Boot.lean#L54) |
| Evaluate opaque continuations | [Exact criterion](CallStudy/Switch.lean#L131), [counterexample](CallStudy/Opaque.lean#L183), [two roles](CallStudy/Contrast.lean#L101) |
| Check the limits | [HeapLang](CallStudy/Limits.lean), [canonical knowledge](CallStudy/Separation.lean) |

## 1. What counts as complete?

Use pointwise entailment on families indexed by a mask, expression and postcondition.
Suppress the bound and decoder when they are fixed. The following abbreviations are
local to this report.

```text
F X          = wpPre X
B_J X        = wpStep J X
G_J(r,g)     = gwpConf J r g
P_J(g)       = G_J(⊥,g)
D_J(g)       = G_J(g,g)
```

`F` handles return, physical reduction and fork obligations. `B_J X` permits a
same-mask fancy update followed by either `F X` or `J.call X`. The immediate
hypothesis `r` is available now. After progress both `g` and `r` are available.
The structural rules `wpClo` are bind, weakening of mask and postcondition, and
same-mask fancy updates. In particular,
`P_J(g) = B_J (D_J(g))` by
[`pwp_unfold`](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/WeakestPre.lean#L314).
Unfolding a general `G_J(r,g)` must also account for immediate assumptions and
structural rules.

There are two appearances of recursion in
[`CallSpec.call`](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/CallSpec.lean#L136).
A bare operation `S.spec X E e Q` may inspect a callback configuration in `X`.
A call at `K e` also supplies the postcondition
`fun v => X (E, K (ofVal v), Φ)`. Even a triple that ignores its explicit `X`
uses this continuation. In the prototype, the empty interface, ordinary triples,
`Claims.runOne` and the concrete hidden counter specifications ignore the explicit
argument. Union and family pass it through. The new `forward` example exercises it.

I use three tests of generality.

* **All configurations.** Does one family entail another pointwise? An iff gives
  a complete test for that order. The proof may still require semantic reasoning.
* **Arbitrary continuations.** Does one step entail another at a given family `W`?
  This need not be a WP or admit bind and return.
* **A single client.** Does one particular entailment hold? A failing operation
  elsewhere can be irrelevant. A universal closing theorem is a sufficient method here.

No result here asserts completeness of a proof calculus for all valid Hoare triples
or definability of every semantic family by a `CallSpec`.

## 2. A basis for the six rules

### All open hypotheses

[`generators_iff`](CallStudy/Comparison.lean#L91) gives the most general test in the
study for a structurally closed recipient `Z`. Assume `wpClo Z ≤ Z` for the source
updates. Put `D = D_S(g ⊔ r)`. Then

```text
G_S(r,g) ≤ Z    iff    r ≤ Z   and   F D ≤ Z   and   S.call D ≤ Z.
```

For necessity, use the base rule and `gpaco_step_gen`. For sufficiency, unfold
GPaco once. The two progress tests absorb the disjunction. Closure under fancy updates
absorbs its outer modality, and induction on the structural closure finishes the proof.
All three obligations are local to the indicated families. The cost of this generality
is that the third test still mentions contexts, and the second tests the physical step.

### Unrelated interfaces and changing guards

[`compare_iff`](CallStudy/Comparison.lean#L79) and
[`compare_guarded_iff`](CallStudy/Comparison.lean#L109) remove the physical and
context obligations for the common comparison problem. Let the source and target
use the same language and program interpretation. Assume each source fancy update
entails the corresponding target update at **every** pair of masks and proposition.
Assume also `u ≤ D_T(v)`. The following are equivalent, with `X = P_S(u)`.

```text
X ≤ P_T(v)
∀ E e Q, S.spec (D_S(u)) E e Q ⊢ P_T(v)         (E,e,Q)
∀ E e Q, S.spec (D_S(u)) E e Q ⊢ P_T(v ⊔ X)     (E,e,Q)
```

The last formulation supports recursion. Adding the candidate to the target guard
is sound by parameterized coinduction. For a larger guard `g'` covering both `v`
and `X`, the target diagonal covers `u` and `X`, hence all of `D_S(u)` by
[`diagonal_le`](CallStudy/Comparison.lean#L46). The physical step then transports,
including the fork obligations. Each operation is a nonvalue, so guarded bind
allows the continuation to use that diagonal. Conversely, a bare operation runs
in the source by supplying a return proof and the identity context. Apply the proposed
comparison to that run. This gives the middle test, and guard weakening gives the last.

The update and guard hypotheses delimit this reduction to bare tests. They are
sufficient environmental conditions. There is no requirement that `S ≤ T`.

### Exact closing

Specialize to `S ∪ J` versus `J`, with a common guard `g`. Let `W = D_(S ∪ J)(g)`.
The exact test is [`close_iff`](CallStudy/Rules.lean#L86).

```text
P_(S ∪ J)(g) ≤ P_J(g)
    iff
∀ E e Q, S.spec W E e Q ⊢ B_J W (E,e,Q)
```

* For necessity, invoke the operation in the source, transfer the resulting WP to
  the target and unfold it. Enlarge its continuation from `D_J(g)` to `W` using
  the right injection into the union.
* For sufficiency, use guarded comparison. Implement the added operations by the
  assumed step, transport the continuation to the enlarged guard, and invoke
  ambient operations directly. An ambient call is a legitimate guard.
* The opposite inclusion always holds by monotonicity in the call specification.
  Thus universal elimination gives equality. At `g = ⊥` the test is precisely the
  premise of the original `pwp_close`.

Here is how [the independent derivations](CallStudy/Rules.lean) account for every
declaration of [the original file](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/Call.lean).

| Original declaration | Scope, derivation and API judgment |
|---|---|
| `gwp_call_le` | Supply the included operation, introduce return, and call in the identity context. [`invoke_context`](CallStudy/Rules.lean#L19) admits an arbitrary context and the joint guard `g ⊔ r`. [`invoke_at`](CallStudy/Rules.lean#L37) requires only the instance being used. Keep the inclusion wrapper for proof mode. |
| `wpStep_union` | Split the contextual call of the union. The ambient summand is immediate. Bind lifts the added bare operations. [`step_iff`](CallStudy/Rules.lean#L48) compares contextual calls at any `W`, even without union. [`step_bare_iff`](CallStudy/Rules.lean#L67) gives a bare iff under bind and return. Keep the one-way version with just bind. |
| `wpStep_close` | After closing, fold the source step, transfer and weaken to **any** target guard. This eliminates the coverage premise in the conclusion's proof. In the original proof order coverage is useful to establish closing. [`auxiliary_iff`](CallStudy/Rules.lean#L261) proves the family of conclusions at all covering guards is itself equivalent to closing. Treat this as a proof helper. |
| `pwp_close` | Project the closed instance of `close_iff` to one configuration. Make the family iff the main theory statement and keep the pointwise lemma for application. |
| `pwp_close_union` | [`union_iff`](CallStudy/Rules.lean#L125) proves the **pair** of original premises exact. The second implementation can delegate to the first immediately. Eliminate that delegation by `wpStep_union`. Necessity follows by injecting each disjunct and enlarging the second target. Keep the ergonomic two-group instance. |
| `pwp_close_family` | [`family_iff`](CallStudy/Rules.lean#L147) introduces or eliminates the existential index, retaining the token as a separating resource. This is an exact indexed presentation, derivable directly from closing. |

[`staged_iff`](CallStudy/Rules.lean#L162) combines token families with immediate
delegation to any predecessor `j` of `i` in a well-founded relation. Induction on
`i` removes those delegations. **After a guard, every member is available again.**
No measure on physical recursion is needed. This is useful for aliases and wrappers
in the same library as mutually recursive implementations.

## 3. Which obligations should clients see?

For a callback-independent added interface, [`close_at_target_iff`](CallStudy/Rules.lean#L226)
gives a simpler test. It is enough that `S.spec W` entails `S.spec (D_J(g))` at
the two families in question. Under this hypothesis, elimination is equivalent to
invocability at the target. No such restriction is needed on the ambient library.
For ordinary triples, the entire right side is

```lean
∀ i, toVal (op i) = none → P i ⊢ pwp β d J g (mask i) (op i) (post i)
```

See [`triples_target_iff`](CallStudy/Rules.lean#L240). A triple for a value has no
call instance by construction. For a nonvalue, the original triple is the generating
instance with the identity wand. Mask enlargement and postcondition weakening
derive the other instances. [`triples_iff`](CallStudy/Rules.lean#L195) gives a second
equivalent form using a single target step with the source continuation, often
easier for mutual recursion.

[`licence_iff`](CallStudy/Direct.lean#L29) applies the same idea to
[`Claims.licence`](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L75).
At fixed `G` the test for eliminating all its runs is exactly
`G c ∗ A.pre G c ⊢ P_J(g) (A.mask c, A.expr c, A.post G c)` for every runnable
claim. Tokens need no persistence here. A claim about a value still has a validity
obligation even though it cannot contribute a call. Thus closing a licence alone
does not validate such a claim.

### Checked boundaries in HeapLang

[`Limits.lean`](CallStudy/Limits.lean) uses actual HeapLang reduction and adequacy.

| Tempting inference | Witness and outcome |
|---|---|
| Invocability forces inclusion | [`real_call` and `no_inclusion`](CallStudy/Limits.lean#L120) use a beta-redex returning unit. It runs under the empty library for all its specified inputs and both hypotheses. Its inhabited specification cannot be included in the empty one. |
| Comparison of steps always implies the bare test | [`step_at_empty` and `bare_at_empty_fails`](CallStudy/Limits.lean#L99) take `W = ⊥`. Every contextual call of a stuck triple promising True would have to turn True into False on return. The contextual test therefore passes. The bare triple at post True is inhabited and cannot take a physical step. |
| Transfer of one client implies closing | [`local_transfer`](CallStudy/Limits.lean#L92) transfers every value and postcondition under an interface that [cannot close](CallStudy/Limits.lean#L86). |
| The target callback test always suffices | [`target_test`](CallStudy/Limits.lean#L60) passes for every target. [`self_enabled`](CallStudy/Limits.lean#L73) proves a stuck program in the extended WP. [`no_bad`](CallStudy/Limits.lean#L50) rules it out in the empty WP by adequacy. |

The last example explains the polarity. Let `bad` be the application `#0 #0`.
At the full mask, `forward op body` requires the callback proof
`W (⊤, body, True)` and promises True for `op`, with the usual postcondition wand.
Set both expressions to `bad`. Testing at the target simply reuses the target
proof supplied as a precondition. In the source an abstract step can justify the
very same callback forever. The singleton coinduction hypothesis at `bad` makes
this precise. As a positive control, [`thunk_closes`](CallStudy/Limits.lean#L142)
wraps **any** body in a thunk applied to unit. Now the real beta step before the
callback suffices, for every ambient interface and guard.

This also explains why the target test in
[`twpJ_close_iff`](../total-correctness-calls/TotalCalls.lean#L249)
works for total correctness. Its least fixed point admits induction. Partial
correctness permits the infinite abstract derivation above. In the other direction
[`no_guarded_total_close`](../total-correctness-calls/TotalCalls.lean#L675)
already refutes transferring the partial guard rule to total correctness.

### Where the current API earns its place

The direct uses at the reviewed revision give practical priorities.

* `gwp_call_le` runs claims via [`Claims.gwp_run`](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L148).
  It also appears in the ambient, mutual, hidden-library and interface tests, and
  the unguarded-import limit.
* `wpStep_union` has an independent role in
  [guarded validity import](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L318).
  A closing-only interface would lose that one-step argument.
* `pwp_close` feeds [`Consistent.plain`](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L218)
  and the [formula layer](../../no-step-index/NoStepIndex/ProgramLogic/Formula/Calls.lean#L388).
  [Parity](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/Mutual.lean#L102)
  uses the binary helper. I found no direct proof use of the family helper outside its
  declaration. The licence itself is a family, so the indexed statement has a clear use.
* [Framed linking](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/WeakestPre/Link.lean#L219)
  can carry a persistent resource and enlarge a mask. Its conclusion changes the
  judgment being compared. Keep that separate simulation principle. The iff tests
  above concern pointwise entailment at unchanged configurations.

## 4. Separating calls from the physical WP

There are two independent recursions. At fixed knowledge `G`, the program WP
is monotone in its recursive continuation. Across proposed knowledges, the
decoder, preconditions and postconditions may depend on `G` with mixed variance.
[`Lattice.known`](../../no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L40)
takes the meet of proposals generated by validity and arbitrary meets, including
the empty meet. It guarantees `known V ≤ V (known V)`. None of the experiments
assumes monotonicity of this outer validity or a two-way unfolding for knowledge.

### Design A. A physical WP with recursive assumptions

Define `Phys(r,g) = gpaco F wpClo r g`. It contains only `wpPre` in its step.
A library is a monotone function `A` from configuration families to configuration
families. Think of `A X` as what the library permits immediately, with recursive
uses and continuations interpreted at `X`. Define

```text
After_A(h)    = ν X. Phys(h ⊔ A X, h ⊔ A X)
Open_A(r,g)   = Phys(r ⊔ A (After_A(g ⊔ r)), g)
```

For `A = J.call`, [`openWP_eq`](CallStudy/Physical.lean#L53) proves
`Open_A(r,g) = G_J(r,g)` for arbitrary, possibly unequal hypotheses.
At empty hypotheses [`assumeWP_eq`](CallStudy/Physical.lean#L66) reduces this to
`ν X. Phys(A X, A X) = P_J(⊥)`. Using `g` immediately at entry would lose the guard.

The proof is an abstract lattice identity in [`Factor.lean`](CallStudy/Factor.lean).
Let `C` be the structural rules and `B` the combined step. Both `F X` and `A X`
must lie below `B X`. Any `C`-closed upper bound of those two must cover `B X`.
This is [`Split`](CallStudy/Factor.lean#L45), satisfied here because same-mask
updates belong to `wpClo`. For the diagonal, unfold the combined step once and
coinduct into the physical WP, spending a call as an immediate assumption. In the
other direction each recursive assumption is a combined step, so GPaco
accumulation discharges it. Use that diagonal result at `g ⊔ r` to handle an
arbitrary entry. The factorization requires monotonicity and the split. Weak
compatibility is used elsewhere to identify the ordinary closed WP with a
greatest fixed point.

For stored claims, [`runs`](CallStudy/Contracts.lean#L22) is a direct definition of
`A X`. At `(E,e,Q)` it existentially selects a claim `c` and a context `K` with
`e = K (expr c)`, a permitted mask and a nonvalue operation. It requires

```text
G c ∗ pre G c ∗ (∀ w, post G c w -∗ X (E, K (ofVal w), Q)).
```

This generator has no `CallSpec` fields. The experimental `valid` requires the
precondition to give **one physical step** into `assumeWP (runs A G)` at the
claim's configuration. [`valid_eq`](CallStudy/Contracts.lean#L86) proves equality
with `Claims.valid β ∅` as functions, including inconsistent proposals. Therefore
the generated classes and the canonical knowledges agree. [`fits_known`](CallStudy/Contracts.lean#L96)
transfers the existing rank theorem. [`ambient_eq`](CallStudy/Contracts.lean#L73)
also factors a licence out of a WP over an arbitrary ambient library, using the
ambient step as the base.

**Trade-off.** This is a viable semantic decomposition. The raw closing lemma
[`close_raw`](CallStudy/Physical.lean#L76) can even discharge a monotone generator
by a physical guard without operation laws. But raw generators need a separate
argument for each desired structural property, especially value inversion,
well-behaved contexts and fitting at a rank. The existing `CallSpec` packages
precisely useful operations on bare calls. The outer fixed point also adds proof
overhead. I would use this factorization as a representation theorem, keeping the
structured interface for general libraries.

### Design B. A guarded triple assumption per claim

At a fixed proposal `G`, form `H_G` by taking the image of the following indexed
family. If multiple claims have the same configuration, the image takes their join.

```text
configuration  (mask c, expr c, post G c)
resource       ⌜toVal (expr c) = none⌝ ∗ G c ∗ pre G c
```

Use [`direct`](CallStudy/Direct.lean#L55) as a proof obligation. It is equivalent
to `pre G c -∗ P_∅(H_G) (mask c, expr c, post G c)`. An initial step is still
required for a nonvalue. After it, the existing GPaco base rule makes each
declared triple available. Contexts and postcondition weakening are ordinary
physical WP reasoning. No extra fixed point over abstract calls is involved.

[The checked comparison](CallStudy/Direct.lean#L80) for the empty ambient library is

```text
plain G ≤ direct G ≤ valid G
G ≤ plain G   iff   G ≤ direct G   iff   G ≤ valid G.
```

The first inequality uses guard weakening. For the second, run each obligation
in the exact relative WP, then flatten nested GPaco proofs. Independent soundness of
`direct` follows by coinducting on the image of **all** declared triples, including
values. The nonvalue obligations used after a step are contained in that candidate.
The reverse implication for `valid` uses the package's `Consistent.plain`.

The two equivalences about *consistent* proposals are insufficient for replacing
validity inside `known`. Generated proposals can be inconsistent. We checked both
a sufficient condition for replacement and a counterexample to unrestricted use.

#### When replacement works

[`tail_valid`](CallStudy/Tail.lean#L71) handles any ambient library when
runnable local claims have impossible return postconditions. This includes
every claim when `Val = Empty`. The [follow-up study](Expressivity.md)
applies this theorem to the hart language and distinguishes the evidence
needed to *produce* a continuation from the rule used to *invoke* it.

[`Returns A next now`](CallStudy/Returns.lean#L20) means that an abstract call
at `now = K (expr c)` returns an arbitrary value `w` to give
`next = K (ofVal w)`. If that relation is well-founded, [`body_direct`](CallStudy/Returns.lean#L25)
coinducts across physical steps and inducts across consecutive abstract returns.
At a call, run the bare obligation, then use the induction hypothesis in the
continuation. The result gives equality of the validities and
[of the canonical knowledges](CallStudy/Returns.lean#L60).

This is a sufficient condition. It quantifies over **all** semantic `Context`
instances and return values. A size argument for syntactic evaluation contexts
alone would leave a gap. I have not established this condition or a separation
of the two knowledges specifically for HeapLang.

#### Why replacement can fail

[`Separation.lean`](CallStudy/Separation.lean) uses the actual program logic and
knowledge construction with a tiny language. The only physical reductions are
`tick → stuck` and `ret → val`. There is one state and one value.
The map `loop` sends `val` and `stuck` to `stuck`, and `ret` and `tick` to
`tick`. It satisfies the package's context laws. In particular
`loop stuck = loop val = stuck`. An abstract return can take the surrounding
program straight back to the same configuration.

| Claim | Expression | Precondition | Postcondition |
|---|---|---|---|
| `op` | `stuck` | True | True |
| `client` | `tick` | `□ G op` | False |

* [`original_client`](CallStudy/Separation.lean#L130) proves the original
  conditional client claim from no resources. After the physical step, its persistent
  premise can pay for the contextual `op` on every visit. The open semantics admits
  this infinite chain of calls.
* [`body_test`](CallStudy/Separation.lean#L172) bounds the direct body at a
  terminal expression by a fancy update of the unique value's postcondition.
  The `ret` step forces the image of the value under *every* context to be
  terminal, which makes this test closed under bind. The bare `op` promises
  True. It cannot establish the client's False postcondition in this model.
* The top proposal is generated. There the persistent precondition is free.
  Thus a direct known claim would give an update to False at the full mask,
  contradicting update soundness. [`different`](CallStudy/Separation.lean#L220)
  proves genuine inequality of the canonical knowledges.
* [`no_token`](CallStudy/Separation.lean#L231) proves that no consistent
  proposal supplies the `op` token for free. The conditional claim gives no
  closed proof of safety for `stuck`.

The distinction is between coinductive abstract returns and finite applications
of the ordinary structural rules between physical steps. A publication should
state whether infinite abstract returns are intended. Changing the admissible
contexts or the meaning of validity would require a separate design decision.

### Using the smaller rule today

The two client lemmas [`cofix_step`](CallStudy/Direct.lean#L132) and
[`run`](CallStudy/Direct.lean#L62) keep the **original** canonical knowledge.
The former asks for a deterministic initial pure step and a proof at every
proposal, assuming the provisional token for the claim being proved. It is
deliberately sufficient. A client needing facts special to generated proposals
can keep using `Claims.known_cofix`. The latter spends a token and the precondition
after the guard. Both interoperate with the existing HeapLang tactics via `gwp ∅`.

[Stored.lean](CallStudy/Stored.lean) uses the existing
[stored-task family](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/StoredTask.lean)
and its generic heap accessor. The new proofs use the short rules directly.

1. `knot_task` runs whichever task it reads from the invariant.
2. `store_task` uses its own provisional claim to close that invariant.
3. `swap_task` installs itself, restores the invariant, calls the previous
   occupant, then returns 7. The callback is in non-tail position.
4. `client_wp` allocates the cell, installs the self-storing task, establishes the
   invariant and invokes the swapping task. [`safe`](CallStudy/Stored.lean#L117)
   proves adequacy from **any initial heap state** and return value 42 on termination.
   This is a safety result. It does not assert termination.

## 5. Recommendation and verification

For the publication branch I would prioritize three changes, in order.

1. Present `close_iff` with the common guard and its short necessity proof, next
   to the existing pointwise corollary. Give `triples_target_iff` as the first user
   example. Keep the source test for interfaces inspecting callbacks, with
   `forward` and `gate` as regression tests.
2. Offer the direct obligation rule at the knowledge layer, as a rule about
   `Claims` and not as a judgment of the public signature
   ([revision](#revision-after-the-evaluation)). Keep the general
   licence for semantic closure, guarded import, and ambient libraries. Moving the
   direct rule into the definition of `known` would change accepted claims.
3. Keep the general comparison and factorization in a theory or design section.
   The exact split is attractive if a future physical core must have no operation
   parameter. Before changing the core, check the effects on proof-mode
   elaboration, fitting, guarded import and framed linking. These experiments
   establish equalities and proof examples, with no claim of faster elaboration or
   a completed port of those layers.

Adjacent designs have different scopes. The historical
[relational tests](../history/no-step-index/fixed-points-of-relational-tests.md)
investigate exact fixed points via admissible tests. Ordinary accessor premises
also suffice for many higher-order clients. For unrestricted same-rank storage,
[`PlainNotKnownTask`](../../no-step-index/NoStepIndex/Limits/ProgramLogic/PlainNotKnownTask.lean)
already separates ordinary execution from a stored claim, and
[`UnguardedImport`](../../no-step-index/NoStepIndex/Limits/ProgramLogic/UnguardedImport.lean)
explains why an initial guard is necessary.

### Reproduction

Run these commands in order from the repository root, using the pinned toolchain.

```bash
LEAN_NUM_THREADS=8 no-step-index/scripts/check-all.sh
LEAN_NUM_THREADS=8 docs/call-investigation/check.sh
```

* The package gate passed on the base and again after the experiments. The build
  reported 464 jobs. Its axiom check covered 5,941 roots including 118 main
  theorems. The lint gate found exactly the 13 entries in its existing
  [expected list](../../no-step-index/scripts/LintAll.lean#L33).
  The existing total-calls checks passed.
* [The study runner](check.sh) builds with `--wfail` and compiles 44 standalone
  modules in a fresh temporary output directory with warnings fatal. It removes
  that output on exit. It checks the dependency graph of `Rules` excludes
  `NoStepIndex.ProgramLogic.WeakestPre.Call`. Applications may import it through
  the package's knowledge layer.
* After the extended investigation the same two commands pass with 471 build jobs,
  6,042 audited package declarations, 57 study modules and 2,186 study declarations
  ([Results.md](Results.md#checks)). The figures in this list are those of the
  original study.
* [The separate audit](Audit.lean) walked all 1,127 experimental declarations,
  including generated helpers. Both audits reported only `propext`,
  `Classical.choice` and `Quot.sound`. The final checks found no new axioms, `sorry`
  dependencies or disabled checks.

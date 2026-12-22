# Evaluation of the guarded-claims proposal

An independent review of the study in this directory (the
[front page](README.md), [Expressivity](Expressivity.md), [Decoder](Decoder.md),
[Feasibility](Feasibility.md) and the [handoff](Handoff.md)) against the prototype
`no-step-index/` at tree `953296bb`, written on 2026-12-22 at study commit `e6d45912`.
It asks two questions of the proposal: what it adds in **mathematical generality**, and what it
adds in **usability**. [Alternatives.md](Alternatives.md) then asks whether the problem behind
both, impredicative proofs without a step index, has solutions of another kind.

**Verdict.** The study is correct and its checks reproduce. It mostly *characterizes* the
prototype instead of extending it: its strongest results are exact statements of what the
prototype's device can and cannot do. The case that motivated it, storing a caller's finished
weakest precondition as xv6's `swtch` does, stays impossible, and the study proves that it must
for every solution of the prototype's kind. The interface decision is sound but changes little
that a user of `Sig` sees; this review narrows it (see [the revised decision](#revised-decision)).

## What was checked

- All 44 study modules and `Audit.lean` were recompiled against a build of the package, with
  warnings as errors: 1,127 declarations, no `sorry`, no axiom other than `propext`,
  `Classical.choice` and `Quot.sound`.
- The statements cited below were read in Lean, not only in the reports.
- Not rechecked: the package gate `no-step-index/scripts/check-all.sh` (the second publication
  review, `2d95a1e6:docs/publication-review-2/README.md`, records it passing at the same tree),
  and the line references into `xv6iris-lean` in [Decoder §9](Decoder.md).

## Notation

For a family of claims `A` and a table `G` of proposed meanings, the study compares three ways
in which a claim `c` can hold at `G`:

| | Name | Meaning |
|---|---|---|
| `P(G) c` | plain | `A.pre G c -∗` a weakest precondition with no hypothesis |
| `H(G) c` | guarded (`direct`) | `A.pre G c -∗` a weakest precondition with the claims of `A` as guarded hypotheses, at `J = ∅` |
| `V(G) c` | licensed (`A.valid`) | `A.pre G c -∗` one step, then a weakest precondition against `J ∪ licence G` |

`P ≤ H ≤ V`. The prototype's canonical knowledge is `K = known V`.

## Mathematical generality

**The interface decision is conservative.** `P`, `H` and `V` have the same consistent tables
and the same fixed points ([Exact.lean](CallStudy/Exact.lean)). `H = V` pointwise when a claim
cannot return a value (`Tail.tail_valid`, hence `empty_valid`, `empty_known` and `empty_fits`
for `Val = Empty`, the case of MachCSL's harts), and when the relation `Returns A` is
well-founded (`direct_eq_valid`). Putting `H` in the place of `V` inside `known` can change
what is known (`Separation.different`), so the study keeps `known` and offers `H` as an
introduction rule only. That is the right call, and it means the decision adds no theorem that
`V` did not already give.

**For HeapLang the guarded rule is complete.** When this evaluation was written the study
proved neither `H = V` for HeapLang nor a separation: `Returns A` quantifies over every function
of the semantic class `Context`, so the syntactic argument (a return replaces a non-value by a
value) did not apply as it stood. Milestone M4 closed the question
([HeapReturns.lean](CallStudy/HeapReturns.lean)): on HeapLang every `Context` is an evaluation
context `fill Ks` (`context_fill`, by probing the context with a load from the heap), so
`Returns A` is well-founded for every family of claims (`wf_returns`) and
`direct A β = valid A β` (`heap_direct_eq_valid`). The guarded rule loses nothing in HeapLang,
and there the guarded form could even stand inside `known` (`direct_eq_known`).

**The call rules are more general than the prototype's six.** `close_iff`,
`compare_guarded_iff`, `union_iff`, `family_iff`, `staged_iff` and `triples_target_iff`
allow a common guard, need no inclusion between the two interfaces, and prove the converse
directions; the six rules of `Call.lean` are instances. [Limits.lean](CallStudy/Limits.lean)
refutes four tempting shortcuts in real HeapLang. These are theorems the prototype lacks.

**The reframing `F(X) ≤ X ≤ P(X)` is the best idea in the study.** A table has to be closed
under the producers that a program must be able to run (`F`) and must be runnable (`P`); asking
for `X = P(X)` also promises to accept every final proof, which is more than a client needs.
Under it, the retained knowledge `E = known (fun Y => Y ⊓ V Y)` has a rule that `known V`
lacks (`Retain.build`: closure under any monotone constructor, stage by stage),
`known V ≤ E` (`Retain.includes`), and `E` is strictly larger in a real weakest precondition
([Revival.lean](CallStudy/Revival.lean)). This is the deflationary construction of the second
review's decision D1, reached independently and with a use case the review did not have.

**The central limit is untouched, and now proved.** A resource yields a ticket only if it
proves validity at *every* generated table (`Switch.deposit_iff`). A finished weakest
precondition is a proof at one table. [Opaque.lean](CallStudy/Opaque.lean) (`no_free_ticket`,
`no_deposit`, `no_deposit_direct`) and [Selected.lean](CallStudy/Selected.lean) show that it
can be stored neither at `known V` nor at `E`, even at a constant decoder and with no return
value; [Probe.lean](CallStudy/Probe.lean) and [Roles.lean](CallStudy/Roles.lean) show that
real examples have no exact same-rank solution. So a source-compatible proof of the generic
`SWTCH` stays out of reach: the study's answer is to change every producer, so that a caller of
`sched`, `yield` or `sleep` passes a ticket or a wrapper proved at every stage
(`Frame.adapter`, `Frame.group`) where the Iris proof passes its continuation `HΦ`.

| Component | More general than the prototype? |
|---|---|
| Guarded introduction `valid_of_guarded` | No: a sound specialization; equal to validity for `Val = Empty` and for HeapLang |
| Exact call rules | Yes: converses, common guards, unrelated interfaces |
| Factorization (Design A) | A representation theorem; no new provable statement |
| Exactness theory ([Decoder](Decoder.md)) | Yes as theory: necessary and sufficient tests, with counterexamples |
| Retained knowledge `E` | Yes: strictly more is known, same rules plus `build` |
| Tickets and wrappers for `swtch` | A new capability at the price of uniform proofs at every producer |
| Storing a finished weakest precondition | No, and proved impossible in this family |

## Usability

**At `Sig` nothing visible changes.** `Sig.known_cofix_pure_step` and `Sig.known_wp` already
show the user a token, a precondition, one step and a continuation; `J` and the licence are
inside `S.gwpAt`. At raw `Claims` the saving is one inclusion argument: the study's
`Stored.store_task` and the package's `storeSelf_isTask` are otherwise the same script, and
running a claim becomes `run tasks rfl` where it was
`A.gwp_run_post CallSpec.le_union_left subset_refl rfl`.

**A second judgment at `Sig` would cost more than it saves.** The handoff (§2 of its first
implementation) defines new judgments through `S.level.gwpAt G ∅`. Library triples are stated
at the licensed judgment `S.gwpAt G`, and only the direction from `∅` to a larger library
holds, so a proof at the new judgment cannot call them.
`Examples/LockedCallback.lean` (`tick_known`) calls `Lo.acquire_spec` and `Li.release_spec`
inside the proof of a claim and would not port. The handoff's acceptance test, `StoredTask`,
calls no library triple and so does not detect this. The second review's finding H18 (a rule
that takes a computation of the user takes it at no coinduction hypothesis) would have to be
fixed first, and its decision D3 asks for fewer knowledge interfaces, not one more.

**At `Sig` the guarded rule needs no new judgment.** `valid_of_guarded` holds for every `J`.
At `J = S.callsAt G` its premise is the existing judgment `S.gwpAt G ⊥ O`, with the claims as
the guarded hypothesis `O`. There the licence already runs a token anywhere, so the rule adds
nothing; this is the precise sense in which the interface was already the one the decision
asks for.

**The real gain is for languages with no return value.** For MachCSL the guarded form *is*
validity, so the hart logic needs neither a `CallSpec` nor a licence, with no loss. This is
worth having as a library rule at `Claims`.

**The route to `swtch` makes specifications heavier.** Tickets and wrappers turn the
specifications along `usertrap → yield → sched → swtch` into certificate-passing style, with
a proof uniform in the stage at every suspension site. That is a real cost for the port, to be
weighed against the alternatives.

## Revised decision

The accepted decision of the [front page](README.md#accepted-interface-decision) is kept in substance
and narrowed in form:

1. **Keep `known`, validity and the guard as they are.** Unchanged from the study.
2. **Install the guarded rule as a derived introduction at `Claims`**, for every `J`, with the
   equality for `Val = Empty`. Do **not** add a second judgment at `Sig`.
3. **Install the exact call rules and the exactness theorems** beside the six rules.
4. **Recommend D1 in favour of the retained knowledge `E`**: make it available with its rule
   set and the comparison `known V ≤ E`, so that the theory lane can decide with the cost of
   the change in hand. Redefining `known` itself is that lane's decision.
5. **Do not commit the xv6 port to tickets and wrappers yet.** First test the alternative of
   [Alternatives.md](Alternatives.md) that accepts the caller's continuation as it is. That
   test has since succeeded on two small machines ([Results.md](Results.md)), and then with
   one generic `swtch` over saved contexts, in HeapLang, and with duplicable tokens
   ([Parked.md](Parked.md)).

The work that follows from this is planned in
[Alternatives.md](Alternatives.md#plan-and-milestones).

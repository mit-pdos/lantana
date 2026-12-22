# What can a stored WP promise?

[Accepted interface decision and original investigation](README.md#accepted-interface-decision) ·
[Decoder and exact recursion](Decoder.md) ·
[Reproduction](README.md#reproduction)

Use guarded WP hypotheses by default, with `J = ∅` hidden. Keep `CallSpec`
available for explicit operations and callbacks. The most important distinction
for context switching is **what evidence the caller gives us when it parks**.
Changing how we invoke a claim cannot make that evidence stronger.

| Question | Guarded hypotheses | Claim licence in `CallSpec` |
|---|---|---|
| May one invariant use the same WP as both output and input? | Yes, with a checked two-wand HeapLang example | Yes, with the same label, code and WP |
| Can every mixed contract freely exchange a certified claim and its final WP? | No | No |
| Do the validity and canonical knowledge agree for nonreturning harts? | Yes, for every proposal and even with an ambient library | Same theorem |
| Can we save, resume, migrate and retire contexts through a same-rank invariant? | Yes in the small machine, given uniform producers | Yes in the same machine |
| Can the switch take **any** opaque final resumption wand and make a canonical ticket? | No, even for an inhabited input and a constant decoder | No, with the same counterexample |
| Can we keep a literal fold for two roles at a fixed WP? | A separate construction works alongside either interface | Same construction |

The machine results are conditional guidance for a MachCSL port. The proofs use
the prototype’s heap resources, invariant model, WP, knowledge construction
and adequacy theorem. The instruction semantics in the experiment are
small. There is no completed port of the xv6 instruction or scheduler proofs here.

## 1. Two ways to use the same evidence

Fix the rank bound `β`. A proposed interpretation `G` assigns each claim `c` an
assertion. Write `d(G)`, `P(G,c)`, `Q(G,c)`, `E(c)` and `e(c)` for its decoder,
precondition, postcondition, mask and expression. A decoder gives a body to
each invariant label. Both approaches allow `G` to occur in that body and in
the contract, in either polarity.

The guarded approach places one assumption per runnable claim in the existing
guarded hypothesis family `O(G)`. At the indicated configuration the assumption
requires all of

```text
⌜toVal e(c) = none⌝ ∗ G(c) ∗ P(G,c)
at (E(c), e(c), Q(G,c)).
```

The definition takes the image over all claims, so two claims may share a
configuration. The user's initial goal and the rule available after progress are

```text
P(G,c) -∗ pwp β d(G) ∅ O(G) E(c) e(c) Q(G,c)

G(c) ∗ P(G,c) ⊢ gwp β d(G) ∅ O(G) O(G) E(c) e(c) Q(G,c)
```

The two hypothesis arguments of `gwp` track what is available immediately
and what becomes available after progress. In `pwp` the immediate family is
empty. The second line requires a nonvalue. With the empty library the
first line must
justify a real reduction of a nonvalue before it can invoke these assumptions.
Structural rules still handle evaluation contexts, frames and mask changes.
[The proposed front end](CallStudy/Tail.lean#L106) names the two judgments
`initialWP` and `resumeWP` and the proof rules `establish` and `resume`.
The claim token can be linear. A user may keep private resources across the
guard. Hiding `J` leaves this evidence and the guard visible.

The existing [claim licence](CallStudy/Contracts.lean#L20) installs those
operations in the body WP. Its use at a context `C[e(c)]` consumes the token,
the precondition and a continuation for every returned value. That continuation
can itself invoke the licence. The original validity still checks the first
step against the **ambient** library. Writing `J` explicitly lets a client
keep that library while choosing either treatment of its local claims.

### Exact scope of the comparison

[Theorem `guarded_valid`](CallStudy/Tail.lean#L39) says that the guarded proof
always suffices for the existing validity. The proof interprets each assumption
as a licensed use. Conversely, suppose every runnable local claim has an
impossible return postcondition, at every proposal.

```text
∀ G c, toVal e(c) = none → ∀ v, Q(G,c)(v) ⊢ False

guarded A β J = A.valid β J
known (guarded A β J) = A.known β J
```

[The reverse simulation](CallStudy/Tail.lean#L44) follows physical steps and
ambient calls coinductively. At a local call it invokes the ordinary assumption
at the declared expression, applies bind, and discharges each context
continuation from the impossible postcondition. This is why the argument
requires no order assumption on `G ↦ d(G)` or on the precondition. The equality
is pointwise, even at proposals that could never be used as a sound library.
For `Val = Empty` the condition is automatic.
[`empty_valid`, `empty_known` and `empty_fits`](CallStudy/Tail.lean#L84)
specialize the statement to the direct rule, including its rank guarantee.

For returning claims with no ambient library,
[well-founded abstract returns](CallStudy/Returns.lean#L20) also suffice.
[The four-expression separation](CallStudy/Separation.lean) shows why we
retain the original meaning of `known` in general. A licensed call can return
straight to another licensed call with no intervening physical guard. That
changes a conditional claim at the canonical knowledge. The required cyclic
token cannot be supplied for free at any consistent proposal. This separates
proof specifications and gives no execution of stuck code.

These claims compare two treatments of the **same declared triples**. A
custom `CallSpec` may inspect the entire future WP family. Neither the
empty-value theorem nor the separation classifies every such interface.
The [outer fixed point construction](CallStudy/Contracts.lean#L73) remains
available if an exact decomposition is needed for arbitrary returns.

## 2. One WP in both polarities at the same rank

There are three different obligations here. Forming a mixed body over `G`
is easy. Using that body in a guarded proof requires a program step. Showing
that the stored body really equals one written with **literal WPs** requires
another proof.

### A cell that invokes its own contract

[Mixed.lean](CallStudy/Mixed.lean#L17) uses the following HeapLang code and
contract. Write `I` for the handle of the cell's own invariant at label rank
`r`. The WP bound is `rank (succ r)`, which includes that very label. No
smaller-rank interpretation is used for the stored WP. The fitting theorem
is at `succ r`. In particular, the handle itself cannot be moved below `r`
by [flooring it](../../no-step-index/NoStepIndex/Tests/ProgramLogic/Knowledge/StoredTask.lean#L61).

```text
pass     ≜ λ f, f ()
reader ℓ ≜ λ _, pass (!ℓ)
entry ℓ  ≜ reader ℓ ()
relay ℓ  ≜ pass (reader ℓ)

body(X) ≜ ℓ ↦ reader ℓ
        ∗ □ (I -∗ X(entry ℓ))
        ∗ □ (X(entry ℓ) -∗ X(relay ℓ))
```

The first wand produces precisely the argument of the second. Its client
supplies `I`. The cell owns a real points-to fragment. The wands are reusable
so that opening the invariant leaves enough to restore it. At the proposed
decoder, the two occurrences are the **same index of the same family**.

1. [Enter](CallStudy/Mixed.lean#L64) by β-reduction. Open `I` at the load,
   read the function, and close with the points-to and both wands. Apply the
   first wand to `I`, then the second to the resulting `G(entry ℓ)`. Run
   `G(relay ℓ)` under the guard.
2. [Build the transformer](CallStudy/Mixed.lean#L97) in the other direction.
   `relay ℓ` takes a real β-step to `entry ℓ`. The certified entry claim
   is available at every generated proposal. Both proof routes check these
   two steps independently.
3. Let `K` be the canonical knowledge. Define `W(e)` to be the actual
   `pwp β d(K) ∅ ⊥ ⊤ e (λ _, True)`. The experimental decoder uses `body(K)`.
   [`body_eq_of`](CallStudy/Mixed.lean#L115) proves `body(K) = body(W)`.
   For the forward direction, execute the first result and rebuild the
   second wand by the β-step on plain WPs. For the reverse direction,
   rebuild both certified wands using the proofs above. No general
   `W(e) ⊢ K(e)` is used.
4. [`literal` and `access`](CallStudy/Mixed.lean#L145) check storability,
   fitting and an accessor exposing the literal body on both open and
   close. [The clients](CallStudy/Mixed.lean#L175) allocate from the cell
   and execute the two wands. Adequacy follows when the cell initially
   holds the reader. From the empty heap even the entry WP is unprovable,
   since its first step exposes a stuck load.

This example establishes a real recursive use of the invariant. It is a safety
proof for a loop. Both closed transformations can be proved from the program
and the handle premise, so their proofs are reconstructible. It gives no way
to preserve an unknown client's arbitrary transformer by inspection.

### Why a general conversion fails

Write `W(c)` here for the whole plain triple at the final decoder, including
the precondition wand. [Consistency](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean)
gives `K(c) ⊢ W(c)`. A wand reverses the order in its argument.

| Moving a body | Positive occurrence | Negative occurrence |
|---|---|---|
| Withdraw from `body(K)` to `body(W)` | Use `K ⊢ W` | Need a way back from `W` to `K` |
| Deposit from `body(W)` to `body(K)` | Need a way back from `W` to `K` | Use `K ⊢ W` |

These are sufficient componentwise rules. The package already has
[polarity lemmas](../../no-step-index/NoStepIndex/Extensions/ProgramLogic/Knowledge/Replacement.lean)
and [local bridges](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Positions.lean).
A caller who can rebuild the field can do better at one particular body.

For a **uniform** rule there is an exact converse. In affine BI define

```text
C(U,X,V) ≜ □ (U -∗ X) ∗ □ (X -∗ V)

(∀ U V, C(U,X,V) ⊢ C(U,Y,V)) ↔ (X ⊣⊢ Y).
```

[The proof](CallStudy/Boundary.lean#L30) takes `U = V = X`. Both source
wands are identities. The target supplies both directions between `X`
and `Y`. This is the precise two-wand shape used above. The [linear
variant](CallStudy/Boundary.lean#L18) only needs the tests
`(X -∗ Z) ∗ (Z -∗ X)` for all `Z`.

[The full-mask reader counterexample](../../no-step-index/NoStepIndex/Limits/ProgramLogic/PlainNotKnownTask.lean#L105)
has a handle that enables the plain read yet does not certify the task.
The handle can be allocated from a real cell. The read is stuck on an empty
heap. A general reverse entailment would make the read available for free.
[`cannot_withdraw`, `cannot_deposit` and `no_uniform_contract`](CallStudy/Boundary.lean#L55)
instantiate the two tests with that reader. Both universal conversions fail.
The package goes further for this rich label language with
[`ne_plain` and `ne_valid`](../../no-step-index/NoStepIndex/Limits/ProgramLogic/PlainNotKnownTask.lean#L184).
Requiring an exact simultaneous equation at every label can have no solution.
This explains why the proof of one literal body did not proceed by solving
a universal equation.

## 3. What the xv6 switch demands

I traced the local `xv6iris-lean` tree at
`050cf08084dd3dd60b26459afb8bfa8604708f91` on `lean-lantana`.
Paths and line numbers in this section refer to that revision.

* **The WP boundary.** `MachCSL/Lang.lean` lines 349 and 756–764 use
  `Val = Empty` and `toVal _ = none`. In `MachCSL/Wp.lean` lines 73–74
  and 153–157, `hartWP` uses the full mask, `wpHart` takes a generation
  certificate, and `wpLoop h` starts at the cycle boundary `pure ()`.
  The hart runs forever. A `ret` instruction changes control within that
  execution. A returning Sail computation or a higher-level triple may
  still have a result. Apply the empty-value theorem to the hart language.
* **The record.** `MachCSL/SwtchCtx.lean` lines 88–118 and 157–186 index a
  record by admissibility, save address, process and context identity.
  It owns fourteen saved words and stack space. Its linear continuation
  accepts a future admissible hart, a matching register image, restored
  kernel context and PC, its cells, the peer and the payload. A process
  may migrate. A scheduler is pinned. The adjacent token is respectively
  `ctxParked` or `ownCtx`.
* **The recursive occurrence.** A live peer carries `parkTokAt ∗ ▷ validCtx`
  inside the continuation's input. A dead peer passes raw cells. The live
  occurrence is negative. Lines 187–232 use contractiveness to obtain an
  exact fold and unfold. A proof that one machine instruction has happened
  does not by itself supply this equation.
* **The critical line.** `Xv6/SpecSwtch.lean` lines 37–62 takes the old
  continuation `HΦ` when `back = true`. It is already a wand with result
  `wpLoop h`. `Xv6/ProofSwtch.lean` lines 236–315 save the caller, unpack
  the target, move resources across contexts and pass the outgoing package.
  The load of `sp` and `ret` occur at lines 155 and 207.
  The stores give the first guard at lines 243–245. A separate `inext`
  at line 305 puts the outgoing record under its later. Lines 285–287
  handle raw cells. Lines 302–315 build the live record and finish with
  **`iexact HΦ`**. This line requires a fold that accepts a proof whose
  implementation is opaque to the switch.
* **Who calls it.** `Xv6/ProofScheduler.lean` lines 657–689 dispatch a
  migratable process and save a pinned scheduler. `Xv6/ProofSched.lean`
  lines 607–652 and 829–835 do the converse. With `parkOk`, the live
  states are `RUNNABLE` and `SLEEPING`. `ZOMBIE` takes the raw path.
  `needsCtx` also includes `USED`, which `parkOk` excludes
  (`Xv6/SchedCtx.lean` lines 67–80). The future-hart choice in
  `Xv6/SpecSched.lean` line 66 and the initial record in
  `Xv6/ProofForkretPark.lean` line 267 matter when changing the interface.
* **Why role separation is plausible.** `Xv6/SchedCtx.lean` lines
  1103–1117, 1162–1195 and 1204–1235 separate the two address forms and
  describe the scheduler and process records. The payload also transports
  trap CSRs, interrupt resources, lock ownership, tags and process state.
  A proof specialized to those role restrictions would be narrower than
  the generic `SWTCH` theorem quantified over `VcPay`.

### The checked interface at the crossing

[Switch.lean](CallStudy/Switch.lean#L18) abstracts the proof at the point
where the machine has saved the old image and prepared the restored resources.
Use `i` for a context index, `m` for the saved image including stack depth,
and `a` for the entire restoration choice. A claim has index `q = (i,m,a)`.
Grouping arguments of the wands by separating conjunction gives

```text
ticket(G,i,m) ≜ ∀ a, ⌜admissible(i,m,a)⌝ -∗ G(i,m,a)
record(G,i)   ≜ ∃ m, ⌜good(i,m)⌝ ∗ cells(i,m) ∗ stack(i,m) ∗ ticket(G,i,m)

offer(R,i,j,true)  ≜ park(i,j) ∗ R(j)
offer(R,i,j,false) ≜ raw(i,j)

input(R,q) ≜ restored(q) ∗ cells(i,m)
           ∗ ∃ j b, offer(R,i,j,b) ∗ payload(i,a,j,b)
```

For a port, `good` can express image length and aligned PC,
`admissible` includes image agreement and the hart restriction, and
`restored` holds the reconstituted context and PC. The generation certificate
can be passed through the precondition when exposing the underlying hart WP.
The target stack has already entered the restored context. A switch must
prove this transfer separately. It may consume the universal ticket once,
at the selected restoration. There is no `□` on it.

Set the claim precondition to `input(record(G),q)`, with a full mask and a
nonreturning hart expression. [`park_caller` and `leave`](CallStudy/Switch.lean#L76)
build the two offers. [`resume_direct` and `resume_licence`](CallStudy/Switch.lean#L106)
consume the target ticket and transferred resources in the two open WPs.
`resume_final` yields an ordinary closed hart WP. The live record contains the
peer's ticket, which appears under the input wand of the other claim.
The precondition is allowed to depend on `G` in just this way.

### A running check with a changing decoder

[Machine.lean](CallStudy/Machine.lean#L39) gives the hart two identities and
makes a mismatched start stuck. A full exclusive fragment witnesses which
hart is active. The state interpretation owns the opposite fragment. The
[physical step rule](CallStudy/Machine.lean#L211) excludes the wrong state
and exchanges those fragments when the active hart changes. Each party
also owns separate fragments for cells, stack, parking authority and private
evidence captured by its ticket. The saved image type is `Unit` here.

At the same rank as the claims the decoder stores

```text
empty-slot fragment ∨ record(G, process).
```

[`put` and `get`](CallStudy/Machine.lean#L151) exchange the whole process
record for the empty-slot fragment and back. Two full cell fragments rule
out overwriting a parked process. Two empty-slot fragments rule out a
spurious withdrawal. A scheduler record stays local. [The round
proof](CallStudy/Machine.lean#L248) saves the outgoing context and invokes
the incoming ticket. A physical step separates deposit from recovery.
An initial step guards the recursive use. The two [coinduction proofs](CallStudy/Machine.lean#L302)
share the physical reasoning and instantiate the final invocation differently.

[The three entry paths](CallStudy/Machine.lean#L365) cover repeated live
handoffs, migration with the process inside the invariant while the active
hart changes, and retirement followed by scheduler idle. Retirement asks for
no private process proof or process stack. [Boot.lean](CallStudy/Boot.lean#L34)
constructs eleven disjoint fragments from a valid initial resource. Its
`paths` theorem proves adequacy on either hart with either coinduction proof.
`wrong_hart` refutes the corresponding start on the other hart without the
migration step, even with the rest of the boot resources.

This checks a migrating control transfer in a single active-hart semantics.
It leaves concurrent scheduling, register arithmetic, context rehoming and the
full lock protocol to a port. It gives no fairness or wakeup guarantee.

A [follow-up proof](CallStudy/Active.lean) finds a limitation of this
particular machine. Its active-hart token alone suffices to run from
any restored entry, so all the tickets can be issued for free. The
transfer proof checks that the protocol can be followed. The
[state-sensitive experiments](Decoder.md#8-what-the-checked-switch-models-distinguish)
separate several stronger requirements on stored evidence.

## 4. The price of accepting an opaque continuation

A **producer** can explain why the saved code works when the interpretation
changes. An **opaque wand** is a spatial assumption that promises the result
at the final interpretation. Its recipient has no access to the derivation.

Let `A` be the chain of Section 3 and `K = A.known β ∅`. Let `Wₖ(q)` be
the ordinary hart WP at `d(K)` and define

```text
Pₖ(q) ≜ input(record(K),q) -∗ Wₖ(q).
```

[`redeem`](CallStudy/Switch.lean#L149) gives
`ticket(K,i,m) ⊢ ticket(Pₖ,i,m)`. The reverse is exactly the extra obligation
at the xv6 fold. For an arbitrary captured resource `R`,
[`deposit_iff`](CallStudy/Switch.lean#L131) proves

```text
R ⊢ ticket(K,i,m)
  ↔ ∀ G generated by A.valid β ∅, ∀ a admissible for i,m,
      R ⊢ direct A β G (i,m,a).
```

Here `R` is fixed before either choice. A producer can retain linear private
data in `R`. It supplies its proof at the meta level for every generated
proposal. Setting `R = ticket(Pₖ,i,m)` gives
[`opaque_iff`](CallStudy/Switch.lean#L155), with the same answer for the
licensed validity. This criterion permits more than a literal translation
of the old wand. A fresh implementation at each proposal also suffices.

The [knowledge construction](../../no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L31)
takes the meet of the least class closed under validity and arbitrary meets.
Consequently `K ≤ G` and `K ≤ valid(G)` for every generated `G`. The
latter gives necessity. Knowledge introduction gives sufficiency.
The direction `K ≤ G` lets us offer a certified peer to a proposed
interpretation. If an old wand expects a certified peer and receives a
proposed one, it needs the opposite direction. This problem can persist
when the decoder is constant.

### A live counterexample with no return values

[Opaque.lean](CallStudy/Opaque.lean#L14) uses a second machine to isolate
that last point. Its Boolean state means ready or blocked. The action
`check` steps to an infinite spin only when ready. In the blocked state
the state interpretation owns an exclusive fragment `u`. In the ready
state it is `True`. Owning `u` therefore suffices to prove the WP, because
the blocked state would require two copies. The decoder is constant.
Both roles resume at `check`.

* The process requires a live scheduler record. The scheduler can also
  receive raw cells. For this test the other fields cost `True`.
* At `K`, the process has a [free final wand](CallStudy/Opaque.lean#L126).
  Extract the scheduler ticket from the input, redeem it, and feed it the
  raw case. This yields precisely the required WP. The scheduler ticket
  can be built with `u`. [`inhabited`](CallStudy/Opaque.lean#L146) gives
  an actual initial resource and adequacy in the ready state. The wand
  has a usable argument.
* Now choose `G = ⊤`, generated by the empty meet. The process input is
  free because the proposed scheduler ticket is free. A free certified
  process ticket would have to justify the first step here. Supply the
  blocked state interpretation using `u`. There is no step. Fancy-update
  soundness gives a contradiction.
* Therefore [`no_deposit` and `no_deposit_direct`](CallStudy/Opaque.lean#L183)
  refute both general conversions. The failure is already present without
  same-rank decoder recursion, returns, register arithmetic or migration.

This example rules out a generic adaptor for the canonical chain. It does
not prove the particular xv6 payload fails the criterion. Its additional
resources or a more precise contract could justify an implementation.

## 5. Keeping an exact fold for two roles

There is another way to represent the records if the resumption WP and
the rest of the environment are fixed while defining them.
[Paired.lean](CallStudy/Paired.lean#L57) forms a **literal** continuation

```text
kont(R,q) ≜ input(R,q) -∗ W(q).
```

Let `F(Y)` make a process record whose input uses scheduler records `Y`.
Let `T(X)` make the scheduler record using process records `X`. The
conventions and the two WPs may differ. The input is monotone in the
peer, so each record constructor is antitone. Seek

```text
X = F(Y)     Y = T(X).
```

Two reversals make `F ∘ T` monotone. To require particular process tests
`p` and scheduler tests `s` to be present, the [solver](CallStudy/Paired.lean#L35)
uses the following sufficient hypotheses and construction.

```text
p ≤ F(T(p))      s ≤ T(F(s))      p ≤ F(s)
X ≜ μ x. p ⊔ F(T(x))
Y ≜ T(X)
```

The construction gives `p ≤ X`, so monotonicity and the first hypothesis
give `p ≤ F(T(p)) ≤ F(T(X))`. This makes the extra join redundant.
The other two hypotheses make `F(s)` an upper bound on `X`. Reversing
that order with `T` gives `s ≤ T(F(s)) ≤ T(X) = Y`. Both equations hold.
The chosen `X` is least above `p` with
`F(T(X)) ≤ X`. Bottom tests suffice for existence alone. To use the
solution, exhibit the peers actually needed, including compatible private
resources. There is no general uniqueness claim. [`fits_pair`](CallStudy/Paired.lean#L125)
preserves a rank bound under the corresponding closure conditions.

[`deposit`, `recover`, `cross` and `exit`](CallStudy/Paired.lean#L76)
now implement the desired linear fold, unfold, live transfer and raw exit.
The live transfer consumes the caller's opaque wand **as given** when its
peer type matches the equation. It needs no certification at a different
proposal.

### The same counterexample, with the same wand

[Contrast.lean](CallStudy/Contrast.lean#L53) keeps the program, resource
model, roles and decoder of Section 4. Use the WP of `check` as the lower
test on both sides. The [ranked witness](CallStudy/Contrast.lean#L101)
proves all of

```text
⊢ X(process)
Y(scheduler) ⊣⊢ WP(check)
u ⊢ Y(scheduler)        ¬ (⊢ Y(scheduler)).
```

The scheduler can be tested with a raw exit, which recovers its WP.
Conversely the WP supplies either record regardless of its input.
For the process, `feed` turns this scheduler WP into the original
scheduler ticket, since the code and decoder are fixed. Thus
`fold_original` can consume the original final wand with the original
input type. The experiment checks an explicit separation.

```text
ticket(Pₖ,process,()) ⊢ X(process)
¬ (X(process) ⊢ ticket(K,process,())).
```

This is a difference in the record equation. The two ways to run a
certified claim still agree.

### Where this leaves the port

The result with two equations assumes that all recursive peer occurrences
go to the opposite role and that `W`, the payload and the other fields
stay fixed during the construction. In particular, a scheduler invariant
containing these very records can make the decoder depend on `X,Y`. If
`W` itself uses that decoder, the proof of antitonicity no longer covers
the composite definition. A rank bound alone does not fix this. The
[historical switch study](../history/no-step-index/xv6-switch-poc.md)
also distinguishes admitting useful peers from merely finding equations.

I would port the certified route first. Keep the same-rank scheduler
invariant and package private continuation resources with the producer
theorem at the three sites that create them. Keep `back = false` free of
that burden. The switch then consumes a prepared ticket. Reuse the
ordinary guarded rules inside the hart proof and expose an ambient library
only where it has a client.

For an unchanged opaque `SWTCH` interface, first try the exact
`opaque_iff` obligation with the actual resources. If it fails, a
role-specific exact fold is promising where the WP can be held fixed.
Check that the address and payload facts enforce the two roles, that the
decoder can be fixed independently or a joint interpretation can be proved,
and that the chosen tests admit real restored contexts. A proof would still
need the fourteen stores and loads, stack exchange, authority movement,
`CtxMorph`, lock and interrupt resources, generation certificates and
the higher-level resumption obligations. The change from `▷` must be
justified at each use. In particular, removing the later at an instruction
boundary and obtaining an exact recursive record equation are separate
tasks.

The supported conclusion today is a checked **yes** for both methods on
the certified switching pattern, a checked **no** for unrestricted conversion
of an opaque wand, and a conditional **yes** for literal folds in the two-role
construction. A source-compatible proof of the entire generic xv6 switch
under its own same-rank decoder remains open.

The [follow-up investigation](Decoder.md) treats varying decoders. It
shows when the original opaque wand can be accepted together with the
surrounding resources, or by the receiver directly. The
[MachCSL analysis](Decoder.md#9-what-this-means-for-machcsl-and-xv6)
traces both roles through the same process lock and gives the resulting
proof obligations.

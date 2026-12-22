# Can xv6 suspend and resume its own proofs without step indices?

[Interface decision](README.md#accepted-interface-decision) ·
[Exact recursion and decoders](Decoder.md) · [Reproduction](README.md#reproduction)

**I would start a targeted MachCSL pilot and defer the full port.** The
model can express a running program that saves a continuation in an
invariant, runs its peer and later returns through nested suspensions.
There is also a way to justify an immediate operation that creates future
clients of that same operation. The principal uncertainty is whether the
real callers can all supply the resources these rules require.

In the current xv6 proof, the later modality (`▷`) helps both to define a
recursive assertion and to justify recursive reasoning about execution. The
proposed separation gives each job its own argument. Define what can
be saved by how it is built. Prove what happens when it runs by guarded
coinduction. Quantification over clients, resource predicates and future
continuations can remain in the interface. The cost is a stronger
obligation at the point where a client makes a new suspension.

The question I would ask about xv6 is **who can create a suspended
computation, what do they leave with it, and who may resume it?** A thread
can be interrupted before its next instruction. The handler can yield.
If the scheduler dispatches the thread again, the handler must
be able to finish, the original private resources must come back, and the same
instruction must again be safe to interrupt. Safety must allow any number
of these trips, including infinitely many with no completed client instruction.

```text
client at pc, holding R
   │ trap
   ▼
handler carrying the right to resume that client
   │ yield, save handler together with that right
   ▼
process lock ⇄ scheduler                     other work can run here
   │ dispatch on an allowed hart
   ▼
handler finishes → client at pc, holding R again
```

A thread that forks poses a different challenge. Its child must be
parked **now**, possibly before the child has taken a single step. When
the child eventually runs it must have the right to do the same thing.
Counting instructions executed by the child cannot justify the first park.

## 1. The minimum promise

Think of a saved computation as a one-use ticket. Its producer gives up
real resources. Its consumer can keep it opaque, restore the context at
an allowed hart, and spend it together with everything the entry requires.
The consumer can also enclose the ticket in a new suspension. This last
operation matters when the handler itself yields.

Write `X i` for the assertion owning such a ticket at entry `i`. A table
`X` covers all roles and restoration choices. The decoder `d(X)` tells
the logic what each invariant label contains, including tickets. Write
`≤` for entailment, pointwise on tables. A larger table accepts more
ways to supply evidence. Let `F(X)` describe the resources from which
the program promises to issue tickets and `P(X)` the **ordinary** WP
contracts for using them.

```text
F(X) ≤ X ≤ P(X)                    issue, then run
P(X) i = input(X,i) -∗ WP[d(X)] code(i) {post(X,i)}
```

Every execution proof below is a safety proof. A one-use ticket grants
permission to run. It guarantees neither eventual dispatch nor termination.

A producer might contribute `private ∗ X old` at a new entry. The input
when it runs might require a live peer `X peer`. That peer occurs
negatively through the wand. The lock may store either role, so the WP
itself depends on both. The two inequalities permit all three dependencies.

This is the useful sense in which the proof can remain impredicative.
A caller can choose a resource predicate that itself describes suspended
work at the same rank. A handler can quantify over such callers without
knowing their implementations. The requirement on a new wrapper is a
uniform way to transform that evidence. If a caller keeps only a proof
of execution at the final decoder, the proof may have forgotten how
to make this transformation.

Requiring `X = P(X)` additionally promises to turn **every** final
execution proof into a ticket. An API taking an arbitrary final wand and
storing it directly can require precisely this extra direction. A kernel
whose suspension sites we control can instead commit to the producers
it actually uses. It still has to serve every client, private resource
and future restoration allowed by its revised API. Making the set of
producers empty or omitting a branch proves nothing about xv6.

This changes the proof interface, with no change to the execution semantics.
At a consistent table the ordinary WP, guarded WP and licensed validity
agree. In the nonreturning hart language even the two provisional validity
tests agree. Choosing `CallSpec` cannot by itself fix an issuance failure.
See [the comparison](Decoder.md#1-three-operators-and-a-canonical-choice).
The proposed user interface uses ordinary guarded hypotheses with `J = ∅`.

## 2. How to get the two inequalities

### A whole program can choose its representation

If `F` is monotone, take `L = μF`, the least family closed under the
promised constructors. Then `L = F(L)`. It suffices to check once that
the resources of each constructor run at `d(L)` with the required input.
This is exact recursion on the *saved data*. Execution can still be
coinductive and the contract can still mention a peer negatively.
A finite stack of saved frames can support an infinite computation.
Monotonicity alone does not imply that all elements of an arbitrary `μF`
have finite derivations.

[Evidence.lean](CallStudy/Evidence.lean) proves this argument and a way
to combine separately verified groups. Groups checked uniformly under
their own introduction rules can be joined, even over an arbitrary
collection under the stated rank closure assumptions. A group can refer
to earlier groups. It is also possible to choose a representation directly
and prove the two inequalities without forming a least fixed point.

### An open interface can accept opaque frames

Here is a second construction for modules that should compose without
enumerating their callers. Let `V` be the package's provisional validity
check. At proposal `Y` it checks the entry with decoder `d(Y)`, requiring
a real step before it can run a provisional claim. The old check can
discard a ticket and later admit it again after its environment has
changed. To let a wrapper keep its input, use the existing knowledge
construction on a function that can only remove evidence.

```text
K = known(V)                         original canonical choice
D(Y) = Y ∧ V(Y)                      retain only evidence passing the check
E = known(D)                         proposed alternative
```

The conjunction is additive. It gives two ways of using the same resources,
never two copies. A **stage** is any table generated from arbitrary meets
(including `⊤`) and application of `D`. Their meet `E` is itself a stage.
These are proof cases. The running program has one decoder `d(E)` and
carries no stage counter.

[Retain.build](CallStudy/Retain.lean) gives the key rule. Suppose `F` is
monotone. At each stage `Y`, assume the proposed issuance rules `F(Y) ≤ Y`
and verify the corresponding guarded programs `F(Y) ≤ V(Y)`. Then every
stage satisfies the issuance rules, including `E`. Here is the entire
induction.

* At a meet, evidence constructed from the meet can be constructed at each
  constituent by monotonicity. The induction hypotheses give the meet.
* At `D(Y)`, the old issuance rules and the verification give
  `F(D(Y)) ≤ F(Y) ≤ Y ∧ V(Y) = D(Y)`.

Also `E ≤ V(E) = P(E)` by consistency. Only the **resources captured by
the constructors** need to be monotone for this rule. There is no such
assumption on the whole WP, decoder or entry precondition. This explains
why negative peer inputs are compatible with saving an earlier ticket.
The program proof still owes a concrete verification for each proposal.
There is no assumption that the program can run a provisional claim at
the entry itself. Reissuing a ticket at that point only proves a fact
about ownership. A caller of `Frame.group` proves ordinary guarded WP
obligations for the entries it produces. The rule hides the lattice
induction and closes the group together.

One can now give an opaque one-use wrapper an assertion type. For a
fixed private resource `R`, [Frame.exact_iff](CallStudy/Frame.lean) proves

```text
R ⊢ ∀ Y : stage, Y i -∗ Y j
    ⇔
∀ Y : stage, R ∗ (Y i ∧ V(Y) i) ⊢ V(Y) j.
```

This is an exact test for that **uniform** wrapper. The simpler sufficient
test uses just `R ∗ Y i`. Wrappers compose by separating conjunction and
can be applied to any incoming ticket, including one whose implementation
the recipient has never seen. [Handoff.lean](CallStudy/Handoff.lean)
extends this to a whole ticket quantified over future restorations and
proves rank fitting given fitting of the convention and captures.
Quantification stays inside a specified family of well-scoped assertions.

### Why immediate operations are possible

A producer may need an operation now whose recipients will need the same
operation later. [Service.link](CallStudy/Service.lean) splits its proof.

1. Assuming issuance at `Y`, derive the immediate operation by resource
   manipulation. This derivation cannot assume the operation itself.
2. When verifying the guarded entries at `Y`, use that derived operation,
   including before the first step. Running a provisional ticket still
   requires the step.

The preceding induction discharges the issuance assumption. In
`Service.children` the operation turns raw resources into returned
authority and a parked child by a basic update. Its run proof covers
every admissible restoration and can use the operation for any next
child. This theorem is conditional on the preparation and execution proofs.
A circular argument that simply invokes the immediate operation while
trying to implement it supplies neither proof.

## 3. What would constitute a real obstruction?

**A complete test for one class of workarounds.** Hold the decoder `w`
fixed. For the [switch convention](CallStudy/Switch.lean), enlarging
`X` admits more live peers. The code, restoration requirements and WP
answer are fixed. Hence `P_w` is antitone. For monotone mandatory
constructors `F` and `L = μF`, [Demand.switch_iff](CallStudy/Demand.lean)
proves

```text
(∃ X, F(X) ≤ X ≤ P_w(X))  ⇔  L ≤ P_w(L).
```

Indeed `L ≤ X ≤ P_w(X) ≤ P_w(L)`. Conversely choose `X = L`.
If the decoder depends on the table, every solution still implies
`L ≤ P_{d(X)}(L)`. A proof at `d(L)` suffices. A **refutation for every
possible decoder** rules out the whole design with those mandatory
promises. Failure at `d(L)` alone leaves other decoders open. A failed
tactic is never a refutation. This test concerns the ticket inequalities,
with initialization, rank and resource transfer still to establish.

For a concrete conflict, take two roles that can only resume with a
live peer. The code checks a state condition. One permission rules out
the bad state. Either role can carry that permission, letting the other
role issue its ticket for free. Both arrangements work. A table accepting
both arrangements would allow two free tickets to meet, licensing the
check in the bad state. `Demand.either` and `Demand.conflict` verify
this for **every decoder** using the real WP. There is no greatest
consistent table here. A choice of who carries the permission must be
shared across modules.

Three other limits matter for interpreting this result.

* **The choice of evidence matters.** `K ≤ E` since every retained stage
  is generated for `V` as well. Equality holds for monotone `V`.
  [Revival.lean](CallStudy/Revival.lean) proves strict inclusion in a
  real three-entry WP. An intermediate proposal for `V` revives a source
  ticket without its target. Retention preserves the conversion and
  admits a client with a usable input. This compares assertions only.
  It provides no transport of a WP or update from `d(K)` to `d(E)`.
* **Even `E` can be too restrictive.** In [Selected.lean](CallStudy/Selected.lean)
  the scheduler evidence is stored persistently alongside a linear slot.
  There is no exact WP solution at any table, and a final process wand
  at `E` fails to convert. Nevertheless, choose `X = (True, permit)`.
  The scheduler supplies the permission required by the process.
  The same decoder *function* applied to this choice supports actual
  initialization and resumption from the handle. This sustains the
  program-specific route even where both stronger requirements fail.
* **Dropping monotonicity breaks this rule.** With `F(Y) = V(Y) = ¬Y` on propositions
  the local test passes trivially, but issuing `¬E` as `E` is impossible
  ([Handoff.negative](CallStudy/Handoff.lean)). A negative field may need
  to become an entry input, a separately supplied service, or a uniform
  wrapper. Each change requires proof that real clients can use it.

## 4. A test that can actually go wrong

[Suspension.lean](CallStudy/Suspension.lean) uses the prototype WP, a
small machine, and a decoder depending jointly on both roles. At depth
`n` there is a process `Pₙ` and a scheduler `Sₙ`. Either can switch to the
other. At a positive depth the process may instead return to `Pₙ₋₁`.
An invariant holds one of

```text
(marker Pₙ ∗ X Pₙ) ∨ (marker Sₙ ∗ X Sₙ).
```

The active role owns its exclusive marker. It may receive the other
ticket directly or through the lock. On a switch it reissues its own
ticket and exchanges it for the peer. The outside marker excludes the
wrong arm. A new process layer captures the **whole opaque older ticket**,
the means to restore it, and its own private cell. Returning through that
layer uses the older ticket. The same proof covers both successors.
`Suspension.link` instantiates the immediate service rule for issuance and
exchange. The stored body and tickets fit a single rank bound, with the
cell label at rank zero.

The machine can be stuck at a designated entry. Its state interpretation
then owns that entry's private cell. [Nesting.lean](CallStudy/Nesting.lean)
proves the following for every natural number `n`.

* `resources`, `prepare`, `safe` initialize from `4(n+1)` distinct cells
  and prove ordinary adequacy. There is no bound on the number of switches.
* Remove only the bottom process cell. The remaining resources are
  compatible with a fault at `P₀`. Take a round trip and return once at
  each outer layer. After `3n` steps the bottom is stuck. `necessary`
  rules out the WP from those resources under **any** decoder.

This isolates a real cost of suspension. The bottom resource must survive
even when it will only be needed arbitrarily far in the future. Other
encodings may preserve it too. The test prepares an arbitrary finite depth
in advance and uses one scheduler per depth. Dynamic stack growth, concurrent
harts, actual RISC-V events and a fork implementation remain outside it.

## 5. Where the argument meets xv6

Source references are to `xv6iris-lean` at
`050cf08084dd3dd60b26459afb8bfa8604708f91`. These are assessments of
the source. The Lean experiments use the no-step-index package and do
not import or verify MachCSL. [The earlier trace](Decoder.md#9-what-this-means-for-machcsl-and-xv6)
describes the switch resources in detail.

### Switching and sleeping

`MachCSL/SwtchCtx.lean` 157–186 makes the resume promise universal over
matching restorations. `Xv6/ProofSwtch.lean` 299–316 places a caller's
already finished wand `HΦ` straight into a newly parked record.
**Change what the caller supplies.** Ask for a ticket or a wrapper
taking the live caller's saved resources to a ticket. The switch can
still be generic in the caller. It must retain the restoration choice,
cells, stack, context authority, generation certificate and payload.
A context movement law alone cannot certify the wrapper.

`Xv6/SchedCtx.lean` 1103–1117 and 1204–1246 show why one ownership
agreement is essential. A parked process can migrate. The saved scheduler
in the running arm is pinned. Both affect the same process lock. A zombie
can leave raw cells. A live sleeping or runnable process must be
resumable. The revised premise must reach through `SpecSched`, `SpecYield`
and `SpecSleep` to their callers. Otherwise the last caller still holds
only the old wand. In this kernel `sleep` rechecks the channel under the
process lock. It must handle both a cleared channel and a return from
`sched` with the resources to release that lock.

### Interrupts before the next instruction

One part already has the desired shape. At fixed WP, `ihsF` has
a monotonicity proof and a greatest fixed point in `MachCSL/KCtx.lean`
938–978. The incoming handler context has interrupts off. The restored
context contains the handler again, under two contravariant arrows.
The installed environment is existential and carries a movement law
(489–510). It need not be an enumeration of all possible clients.

`MachCSL/WpSmodeCycle.lean` 108–161 uses Löb induction across allowed
harts and passes the private `I` into the trap path. Try a ticket for
the interrupted entry, with `I` still private to its producer. Supply
it to the handler, wrap it if the handler yields, and recover it on
return. The hart language takes individual machine events and cycle
restarts as primitive steps (`MachCSL/Lang.lean` 636–643, 736–742).
The port must exhibit a step on **every** cycle using provisional execution,
including the trap path before instruction retirement. Opening a lock,
moving authority and spending a later credit cannot serve as this step.
`ProofKernelvec` 42–65 also needs the installed handler again on the
resuming hart. This is a joint proof with scheduling.

### User execution and trap return

The simple channel in `Xv6/UexecWp.lean` 65–82 has the shape

```text
((trapFrame ∗ X) -∗ answer) -∗ answer.
```

With fixed surrounding fields and answer the two negative positions
cancel. `Handoff.return_channel` proves this for indexed returns. The
richer `UexecRetSlot.lean` 50–98 has the same outer pattern. One must
also prove positivity of its return package. In `UexecRet.lean` 494–516,
643 and 686–694 the parent and child have separate payments (`∗`),
kill and resume are alternatives (`∧`), and one existential choice ties
the families together. The concrete exec continuations conclude with a
new slot (`UexecExecInst.lean` 506–537, `SpecKexec.lean` 121–132).

Nonexpansiveness in `UexecSG` alone gives
no order proof. In particular, keep the token access law for `Rut`, the
descriptor resources `Rfd`, and rank fitting for all quantified families.
If the answer changes through `d(X)`, the fixed-answer calculation by
itself is insufficient.

### Fork is the highest-risk immediate operation

`Xv6/ParkCap.lean` 174–260 packages a closer for the resumer, a repeated
park capability and a channel sharing an existential residue. The token
is itself an input to rebuilding the child's environment. In
`ProofKfork.lean` 2519–2548 the caller pays for the child's slot and
changes its key. `ProofForkretPark.lean` 223–273 builds the new context
and 341–383 selects the actual residue and ties the token together.

At linking time try choosing that residue explicitly. Give the syscall
proof an immediate park theorem for all children. Move the *use* of
that theorem by a future child into the verification of the child entry.
Keep the actual child slot, descriptor fragments, stack, resumer choice
and key transition in the construction. Where the closer consumes the
repeated service, try passing the service as a parameter of the run proof
instead of storing a negative occurrence in the child's private fields.
`Service.children` justifies this split if the immediate preparation
can be proved independently. It leaves precisely that separation and
the real resource transfers to be demonstrated. A theorem given to
linked code also changes the interface of clients expecting a first-class
existential token.

## 6. Decision before a full port

I would ask for two connected demonstrations with the real context and
lock definitions.

1. **Interrupt a symbolic caller.** Keep a private resource chosen by
   that caller. Let the handler yield, exchange both roles through the
   process lock, and resume at the same PC on any permitted hart with
   the resource and the right to be interrupted again. Also check the
   pinned case. Require the proof to work without inspecting the caller.
2. **Park a newborn.** Start with the actual paid child slot, return
   the parent's authority immediately and recover the child's syscall
   environment on first dispatch. Verify that the child can invoke the
   same theorem for a fresh grandchild. Keep the parent's continuation
   usable independently.

Success would justify proceeding with this approach to safety. A failed
uniform wrapper first warrants trying a concrete representation of the
kernel's suspension sites. If the required producers jointly allow an
unpaid crossing, or an execution cycle has no machine step and no
independent well-founded argument, revisit the protocol before porting
more code. A negative result for a particular representation has the
scope of its assumptions. Nothing here settles liveness, fairness or
the existence of an exact interpretation of the original xv6 contracts.

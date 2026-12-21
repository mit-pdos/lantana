# Closed programs

[Review](README.md) · [Index](index.md) · Names below are grouped by source location.

I read the final execution theorem as the public contract of each example. The local proof often establishes a much stronger internal invariant, then forgets it at the last call. This is fine for examples of safe transfer. When an example is advertised for a specific effect, check whether a program omitting that effect could meet the same final postcondition. The factorial and parity examples also permit a direct comparison of partial and total proofs.

<a id="file-187"></a>

## [Examples/LockClient.lean](../../no-step-index/NoStepIndex/Examples/LockClient.lean)

**[1–77](../../no-step-index/NoStepIndex/Examples/LockClient.lean#L1-L77)** Good first client for the Lock interface. The shared code is knowledge-independent. Both threads re-establish the bit disjunction and the main result admits either interleaving. Use “bit cell” to distinguish this from the incrementing Counter library.

> `Examples.LockClient.cellBody`, `Examples.LockClient.counterClient`, `Examples.LockClient.counterClient_spec`

**[78–149](../../no-step-index/NoStepIndex/Examples/LockClient.lean#L78-L149)** The unboxed call resource matters. The reader replaces the callback with idle before spending its claim. The other thread may discard the old claim. Keep both provider proofs and explain why Generated appears here. Calling while holding a lock proves no reentrancy or progress guarantee.

> `Examples.LockClient.runs`, `Examples.LockClient.callbackCode`, `Examples.LockClient.idle`, `Examples.LockClient.alloc`, `Examples.LockClient.callbackClient`, `Examples.LockClient.known_idle`, `Examples.LockClient.known_alloc`, `Examples.LockClient.callbackClient_spec`

**[150–168](../../no-step-index/NoStepIndex/Examples/LockClient.lean#L150-L168)** Keep the two operational consequences. Localize the implementation instance. Several example signatures reduce to the same token extension and need not commit all downstream users to this lock.

> `Examples.LockClient.lockSig`, `Examples.LockClient.instLockLockSig`, `Examples.LockClient.counterClient_adequate`, `Examples.LockClient.callbackClient_adequate`


<a id="file-188"></a>

## [Examples/LandinsKnot.lean](../../no-step-index/NoStepIndex/Examples/LandinsKnot.lean)

**[1–44](../../no-step-index/NoStepIndex/Examples/LandinsKnot.lean#L1-L44)** Factorial, the open functional and the two codes make a good introductory sequence. State why the post is universally conditional on a representation of the input. Reuse the pure factorial from a shared example fixture.

> `Examples.LandinsKnot.factorial`, `Examples.LandinsKnot.factF`, `Examples.LandinsKnot.natPre`, `Examples.LandinsKnot.factPost`

**[45–77](../../no-step-index/NoStepIndex/Examples/LandinsKnot.lean#L45-L77)** The split on n needs only the known callback. Preserve this contrast with the measured proof. Name the two inversion steps on integer encodings and share them between proofs.

> `Examples.LandinsKnot.factF_spec`

**[78–95](../../no-step-index/NoStepIndex/Examples/LandinsKnot.lean#L78-L95)** The exact five-to-120 case is a useful computation check. State the main correctness result for a parameter n and specialize. Preserve the generated hypothesis in the partial client.

> `Examples.LandinsKnot.main`, `Examples.LandinsKnot.main_spec`, `Examples.LandinsKnot.main_adequate`

**[96–155](../../no-step-index/NoStepIndex/Examples/LandinsKnot.lean#L96-L155)** The fallback value of the measure is harmless under `natPre`. The total proof uses the ordinary recursive triple with a strict decrease. Keep the canonical closure and expose the combined operational result alongside the separate derivations.

> `Examples.LandinsKnot.natOf`, `Examples.LandinsKnot.factF_total_spec`, `Examples.LandinsKnot.main_total_spec`, `Examples.LandinsKnot.main_terminates`


<a id="file-189"></a>

## [Examples/TwoLocks.lean](../../no-step-index/NoStepIndex/Examples/TwoLocks.lean)

**[1–40](../../no-step-index/NoStepIndex/Examples/TwoLocks.lean#L1-L40)** Worth retaining both one-line specializations. They verify implementation independence of the clients, with their original weak posts. Make the ticket implementation selection local.

> `Examples.TwoLocks.ticketSig`, `Examples.TwoLocks.instLockTicketSig`, `Examples.TwoLocks.counterClient_ticket_adequate`, `Examples.TwoLocks.callbackClient_ticket_adequate`

**[41–81](../../no-step-index/NoStepIndex/Examples/TwoLocks.lean#L41-L81)** Explicit Lo and Li style arguments avoid ambiguous instances when both implementations share S. Two sequential critical sections per thread do not form one atomic pair. The independent bit constraints are the right consequence of these resources.

> `Examples.TwoLocks.twoLockClient`, `Examples.TwoLocks.twoLockClient_spec`

**[82–129](../../no-step-index/NoStepIndex/Examples/TwoLocks.lean#L82-L129)** The four repeated transfers can use generic locked read and write rules. Preserve the concrete closing theorem with both resource components to test coexistence.

> `Examples.TwoLocks.twoLockSig`, `Examples.TwoLocks.twoLockClient_adequate`


<a id="file-190"></a>

## [Examples/CounterClient.lean](../../no-step-index/NoStepIndex/Examples/CounterClient.lean)

**[1–58](../../no-step-index/NoStepIndex/Examples/CounterClient.lean#L1-L58)** Good example of why a persistent lower bound suffices. The unjoined fork contributes no guaranteed increment to the read. The abstract proof uses no invariant implementation details. Preserve the component requirement on the proof alone.

> `Examples.CounterClient.counterN`, `Examples.CounterClient.counterClient`, `Examples.CounterClient.counterClient_spec`

**[59–71](../../no-step-index/NoStepIndex/Examples/CounterClient.lean#L59-L71)** The minimal concrete extension closes the result for every state. Link this example to `ParClient` for the change in guarantee when both contributions are recovered.

> `Examples.CounterClient.counterSig`, `Examples.CounterClient.counterClient_adequate`


<a id="file-191"></a>

## [Examples/ParClient.lean](../../no-step-index/NoStepIndex/Examples/ParClient.lean)

**[1–50](../../no-step-index/NoStepIndex/Examples/ParClient.lean#L1-L50)** Keep the fork/join and exact result. Generalize split and join to a lemma for arbitrary amounts with two half shares in Counter. These two fixed numerical corollaries can then be private.

> `Examples.ParClient.contribN`, `Examples.ParClient.parClient`, `Examples.ParClient.ccounter_split`, `Examples.ParClient.ccounter_join`

**[51–83](../../no-step-index/NoStepIndex/Examples/ParClient.lean#L51-L83)** The asymmetric pair of postconditions makes the code requirement visible. Both halves are recovered before exact read. Keep the concrete signature with exactly the needed components. State the result conditionally on return.

> `Examples.ParClient.parClient_spec`, `Examples.ParClient.parSig`, `Examples.ParClient.parClient_adequate`


<a id="file-192"></a>

## [Examples/ArrayClient.lean](../../no-step-index/NoStepIndex/Examples/ArrayClient.lean)

**[1–59](../../no-step-index/NoStepIndex/Examples/ArrayClient.lean#L1-L59)** Useful stress test combining initialization, cloning, offset access, parallelism and cleanup. Keep the generalized n in the independent double lemma. A mapped range representation would avoid the hand-written doubles list.

> `Examples.ArrayClient.double`, `Examples.ArrayClient.arrayClient`, `Examples.ArrayClient.doubles`, `Examples.ArrayClient.double_wp`

**[60–79](../../no-step-index/NoStepIndex/Examples/ArrayClient.lean#L60-L79)** Extract a general rule turning a pure indexed big separation plus length into a list equality. The three-way inversion and individual lookups otherwise fix the client at length three.

> `Examples.ArrayClient.arrayClient_spec`

**[80–133](../../no-step-index/NoStepIndex/Examples/ArrayClient.lean#L80-L133)** Keep the two branches as evidence that fractions survive and can be reassembled for freeing. Abstract the paired reads over offsets. The final theorem ensures the sum, while the proof itself checks the frees. It makes no final heap assertion.

> `Examples.ArrayClient.arraySig`, `Examples.ArrayClient.arrayClient_adequate`


<a id="file-193"></a>

## [Examples/ReadOnlyCell.lean](../../no-step-index/NoStepIndex/Examples/ReadOnlyCell.lean)

**[1–60](../../no-step-index/NoStepIndex/Examples/ReadOnlyCell.lean#L1-L60)** Excellent smallest fork tutorial. Discarding permits three reads but forecloses ordinary reclamation. Explain that cost alongside array halves. Add a total proof for “returns from every state” or describe the conditional operational guarantee.

> `Examples.ReadOnlyCell.readOnlyCell`, `Examples.ReadOnlyCell.readOnlyCell_spec`, `Examples.ReadOnlyCell.readOnlyCell_adequate`


<a id="file-194"></a>

## [Examples/RwLockClient.lean](../../no-step-index/NoStepIndex/Examples/RwLockClient.lean)

**[1–52](../../no-step-index/NoStepIndex/Examples/RwLockClient.lean#L1-L52)** The fractionality proof needs agreement of the existential witnesses. Generalize to any pure property of a shared value and include that lemma with heap fractions. Avoid an unrestricted existential instance.

> `Examples.RwLockClient.evenCell`, `Examples.RwLockClient.evenCell_fractional`

**[53–103](../../no-step-index/NoStepIndex/Examples/RwLockClient.lean#L53-L103)** Keep reader and writer separately specified over arbitrary `RwLock`. Readers need exactly the share returned and the writer preserves parity. The exclusive protocol is hidden from clients.

> `Examples.RwLockClient.reader`, `Examples.RwLockClient.writer`, `Examples.RwLockClient.rwClient`, `Examples.RwLockClient.reader_spec`, `Examples.RwLockClient.writer_spec`

**[104–152](../../no-step-index/NoStepIndex/Examples/RwLockClient.lean#L104-L152)** The paired result allows different even observations. The writer is forked without joining. No eventual write or snapshot is established. Keep the combined resource signature and localize its instance.

> `Examples.RwLockClient.rwClient_spec`, `Examples.RwLockClient.rwLockSig`, `Examples.RwLockClient.instRwLockRwLockSig`, `Examples.RwLockClient.rwClient_adequate`


<a id="file-195"></a>

## [Examples/TaskQueue/Clients.lean](../../no-step-index/NoStepIndex/Examples/TaskQueue/Clients.lean)

**[1–75](../../no-step-index/NoStepIndex/Examples/TaskQueue/Clients.lean#L1-L75)** The adapter consumes ownership, the pump uses a persistent queue and the counter carries its cell into the next task. These are three useful resource patterns. Say “attempt to run twice” since either take can be empty.

> `Examples.TaskQueue.Clients.twice`, `Examples.TaskQueue.Clients.repeatInc`, `Examples.TaskQueue.Clients.through`, `Examples.TaskQueue.Clients.through_known`, `Examples.TaskQueue.Clients.twice_known`, `Examples.TaskQueue.Clients.repeatInc_known`

**[76–109](../../no-step-index/NoStepIndex/Examples/TaskQueue/Clients.lean#L76-L109)** The application result is a constant after the run. Generated lets independently proved canonical tasks be submitted at G. This checks safety of higher-order scheduling. It cannot confirm either increment or delivery.

> `Examples.TaskQueue.Clients.application`, `Examples.TaskQueue.Clients.application_spec`

**[110–152](../../no-step-index/NoStepIndex/Examples/TaskQueue/Clients.lean#L110-L152)** Preserve the explicit beta equality and parity-indexed resource in the mutually submitted pair. Here the family rule does real work. One task transfers the only cell to its opposite. Factor the parity flip from the proof for readability.

> `Examples.TaskQueue.Clients.member`, `Examples.TaskQueue.Clients.memberBody`, `Examples.TaskQueue.Clients.member_beta`, `Examples.TaskQueue.Clients.pairArg`, `Examples.TaskQueue.Clients.member_known`

**[153–181](../../no-step-index/NoStepIndex/Examples/TaskQueue/Clients.lean#L153-L181)** The last program establishes safety only. Use the parity claim as the advertised invariant. Avoid implying that both tasks necessarily execute.

> `Examples.TaskQueue.Clients.pairMain`, `Examples.TaskQueue.Clients.pairMain_spec`


<a id="file-196"></a>

## [Examples/TaskQueue/Closed.lean](../../no-step-index/NoStepIndex/Examples/TaskQueue/Closed.lean)

**[1–39](../../no-step-index/NoStepIndex/Examples/TaskQueue/Closed.lean#L1-L39)** Reusing identical client proofs is the payoff for the weak interface. Scope both instances to this file or pass them explicitly. `queueSig` and `LockClient.lockSig` have the same resource extension.

> `Examples.TaskQueue.Closed.queueSig`, `Examples.TaskQueue.Closed.instLockQueueSig`, `Examples.TaskQueue.Closed.instTaskQueueQueueSig`, `Examples.TaskQueue.Closed.application_adequate_queue`, `Examples.TaskQueue.Closed.pairMain_adequate_queue`

**[40–54](../../no-step-index/NoStepIndex/Examples/TaskQueue/Closed.lean#L40-L54)** The mailbox closure on bare `heapSig` illustrates loss tolerance. Its global `TaskQueue` instance leaks an implementation choice to every user importing the examples. Keep the four adequacy checks even if sharing signature definitions.

> `Examples.TaskQueue.Closed.instTaskQueueHeapSigUnitULiftNoneOmega`, `Examples.TaskQueue.Closed.application_adequate_mailbox`, `Examples.TaskQueue.Closed.pairMain_adequate_mailbox`


<a id="file-197"></a>

## [Examples/Twice.lean](../../no-step-index/NoStepIndex/Examples/Twice.lean)

**[1–46](../../no-step-index/NoStepIndex/Examples/Twice.lean#L1-L46)** Strong generality in G, E and the resource family. Integer stages and addition are incidental to applying twice. Generalize the core to a state type and a step function or three predicates. Preserve the arithmetic wrapper for direct application.

> `Examples.Twice.twice`, `Examples.Twice.twice_spec`

**[47–98](../../no-step-index/NoStepIndex/Examples/Twice.lean#L47-L98)** The pure nested use changes the stage interpretation to twice the index. Keep incr, `addTwo` and the exact client to explain instantiation. The final addition also tests binding a higher-order result.

> `Examples.Twice.incr`, `Examples.Twice.addTwo`, `Examples.Twice.incr_spec`, `Examples.Twice.addTwo_spec`, `Examples.Twice.twiceClient`, `Examples.Twice.twiceClient_spec`, `Examples.Twice.twiceClient_adequate`

**[99–126](../../no-step-index/NoStepIndex/Examples/Twice.lean#L99-L126)** The stateful client ignores the old value returned by fetch-and-add and threads ownership instead. The tick alias is absent from the client proof. Use it in a separate callback rule or inline the explanatory definition.

> `Examples.Twice.tick`, `Examples.Twice.tickClient`, `Examples.Twice.tickClient_spec`, `Examples.Twice.tickClient_adequate`

**[127–161](../../no-step-index/NoStepIndex/Examples/Twice.lean#L127-L161)** The stored variant requires actual syntax for both stages and the callback claims. Preserve the separation between the external triple and a claim introduced by the first step. The cell quantifies over every application of t and keeps the family persistent.

> `Examples.Twice.twiceClaim`, `Examples.Twice.twice_known`, `Examples.Twice.twiceN`, `Examples.Twice.twiceCell`

**[162–208](../../no-step-index/NoStepIndex/Examples/Twice.lean#L162-L208)** The consequence removes the callback obligation using the independently known provider, then weakens the answer. Rename “above” to indicate a numerical lower bound, which could otherwise suggest a rank import.

> `Examples.Twice.intStage`, `Examples.Twice.incr_known`, `Examples.Twice.twice_known_above`, `Examples.Twice.aboveClient`, `Examples.Twice.aboveClient_spec`, `Examples.Twice.aboveClient_adequate`

**[209–263](../../no-step-index/NoStepIndex/Examples/Twice.lean#L209-L263)** The two reads may yield different implementations. Extract a single load-and-apply lemma parameterized by stage that makes no identity assumption. Preserve the exact four in the closed result.

> `Examples.Twice.storedClient`, `Examples.Twice.storedClient_spec`, `Examples.Twice.storedClient_adequate`


<a id="file-198"></a>

## [Examples/EvenOdd.lean](../../no-step-index/NoStepIndex/Examples/EvenOdd.lean)

**[1–54](../../no-step-index/NoStepIndex/Examples/EvenOdd.lean#L1-L54)** Keep the two closures and common invariant. It stores the exact function values. The mutual claims are proved outside the cell. State this difference from examples storing the claims themselves.

> `Examples.EvenOdd.even`, `Examples.EvenOdd.odd`, `Examples.EvenOdd.parity`, `Examples.EvenOdd.parityN`, `Examples.EvenOdd.cells`

**[55–122](../../no-step-index/NoStepIndex/Examples/EvenOdd.lean#L55-L122)** The sum type permits simultaneous coinduction for all integers. Negative inputs need no decreasing argument for a partial result. Keep both projection lemmas. Share the pure parity switch and the duplicated load/reclose pattern.

> `Examples.EvenOdd.parityCall`, `Examples.EvenOdd.parityAnswer`, `Examples.EvenOdd.parityBody`, `Examples.EvenOdd.parity_known`, `Examples.EvenOdd.even_known`, `Examples.EvenOdd.odd_known`

**[123–147](../../no-step-index/NoStepIndex/Examples/EvenOdd.lean#L123-L147)** Keep the partial closed theorem as a test of generated knowledge. Generalize the top program to a numeric argument with ten as the test input.

> `Examples.EvenOdd.parity_spec`, `Examples.EvenOdd.parity_adequate`

**[148–204](../../no-step-index/NoStepIndex/Examples/EvenOdd.lean#L148-L204)** Natural inputs suffice for measured total claims. The proof uses both Lean induction to produce smaller claims and hrun to execute them. Document those separate roles. Consolidate the symmetric arithmetic obligations.

> `Examples.EvenOdd.parity_total_known`

**[205–234](../../no-step-index/NoStepIndex/Examples/EvenOdd.lean#L205-L234)** The canonical total triple already supplies both operational properties. Keep the separate partial derivation for pedagogy and expose the combined consequence for arbitrary natural input.

> `Examples.EvenOdd.parity_total_spec`, `Examples.EvenOdd.parity_terminates`


<a id="file-199"></a>

## [Examples/Reentrant.lean](../../no-step-index/NoStepIndex/Examples/Reentrant.lean)

**[1–52](../../no-step-index/NoStepIndex/Examples/Reentrant.lean#L1-L52)** Strong example of reentrancy. The callback triple quantified over all integers can be supplied by a family of claims. The arithmetic identity is a partial specification, including for negative inputs that move away from zero.

> `Examples.Reentrant.count`, `Examples.Reentrant.step`, `Examples.Reentrant.count_spec`

**[53–82](../../no-step-index/NoStepIndex/Examples/Reentrant.lean#L53-L82)** Keep the beta step and rebuilding of the persistent internal triple visible. Export adequacy for all integers and a total version restricted to natural inputs if promising a return at four.

> `Examples.Reentrant.step_known`, `Examples.Reentrant.step_spec`, `Examples.Reentrant.step_adequate`


<a id="file-200"></a>

## [Examples/Callback.lean](../../no-step-index/NoStepIndex/Examples/Callback.lean)

**[1–55](../../no-step-index/NoStepIndex/Examples/Callback.lean#L1-L55)** Good primary example for the signature guide. The shared cell stores the function with a boxed claim. Explain that the low-level Client test verifies a version of the same program.

> `Examples.Callback.exchange`, `Examples.Callback.skip`, `Examples.Callback.demo`, `Examples.Callback.taskN`, `Examples.Callback.runs`, `Examples.Callback.taskCell`

**[56–104](../../no-step-index/NoStepIndex/Examples/Callback.lean#L56-L104)** Keep exchange and skip introduction together. Coinduction justifies storing the current function and the prior boxed claim authorizes the call after the close. The demonstration proves safety without a termination result.

> `Examples.Callback.exchange_known`, `Examples.Callback.skip_known`, `Examples.Callback.demo_spec`, `Examples.Callback.demo_adequate`

**[105–128](../../no-step-index/NoStepIndex/Examples/Callback.lean#L105-L128)** The private code may vary with G. Preserve both the masked extraction and subsequent client. They need no generation hypothesis because the opened body already supplies the token at that G. Generalize to arbitrary namespace and a mask containing it for extraction.

> `Examples.Callback.keepN`, `Examples.Callback.keep_known`, `Examples.Callback.keep_run`


<a id="file-201"></a>

## [Examples/StoredTask.lean](../../no-step-index/NoStepIndex/Examples/StoredTask.lean)

**[1–75](../../no-step-index/NoStepIndex/Examples/StoredTask.lean#L1-L75)** Correct the description. `storeSelf` writes, `callCell` reads and invokes, and the storer installs both. The two introduction proofs distinguish self-reference from dispatch through a loaded claim.

> `Examples.StoredTask.storeSelf`, `Examples.StoredTask.callCell`, `Examples.StoredTask.storer`, `Examples.StoredTask.mainPar`, `Examples.StoredTask.storeSelf_known`, `Examples.StoredTask.callCell_known`

**[76–137](../../no-step-index/NoStepIndex/Examples/StoredTask.lean#L76-L137)** Opening separately at each write permits interference. The storer discards the return continuation, so it can expose a `False` post. Share the task-cell allocation and load/use proof with Callback. The main thread can also read the initial skip.

> `Examples.StoredTask.storer_spec`, `Examples.StoredTask.mainPar_spec`, `Examples.StoredTask.mainPar_adequate`

**[138–174](../../no-step-index/NoStepIndex/Examples/StoredTask.lean#L138-L174)** The knot uses a different program, pure forwarding through a reference, with `True` at both ends. Move it beside `LandinsKnot` or describe it separately from the concurrent storer. Its operational theorem is safety.

> `Examples.StoredTask.loopF`, `Examples.StoredTask.loop`, `Examples.StoredTask.trueCode`, `Examples.StoredTask.loopF_spec`, `Examples.StoredTask.loop_spec`, `Examples.StoredTask.loop_adequate`


<a id="file-202"></a>

## [Examples/RecursiveMailbox.lean](../../no-step-index/NoStepIndex/Examples/RecursiveMailbox.lean)

**[1–59](../../no-step-index/NoStepIndex/Examples/RecursiveMailbox.lean#L1-L59)** **Feature this example.** The nullary location operation denotes a body mentioning another tag without evaluating that tag recursively. Clarify that finite structural codes alone do not directly provide this recursive equation. Line 47 should distinguish rank r of the label from successor fit of the handle.

> `Examples.RecursiveMailbox.mailN`, `Examples.RecursiveMailbox.mailboxes`, `Examples.RecursiveMailbox.mailboxForm`, `Examples.RecursiveMailbox.mailboxAlgebra`, `Examples.RecursiveMailbox.mailboxes_algebraFor`

**[60–81](../../no-step-index/NoStepIndex/Examples/RecursiveMailbox.lean#L60-L81)** The custom meaning instance connects a raw node to the familiar user predicate and reduces for every G. Keep it visible as the extension recipe. Reuse the library namespace constant to prevent accidental divergence.

> `Examples.RecursiveMailbox.mailboxCode`, `Examples.RecursiveMailbox.isMailbox`, `Examples.RecursiveMailbox.mailboxCode_means`

**[82–139](../../no-step-index/NoStepIndex/Examples/RecursiveMailbox.lean#L82-L139)** The new/send/take proofs replay Mailbox because the recursive body has its own syntax. Factor the elementary protocol over a body with an interpretation equation. Equality of readings alone cannot identify the two invariant tags.

> `Examples.RecursiveMailbox.newMailbox_spec`, `Examples.RecursiveMailbox.send_spec`, `Examples.RecursiveMailbox.take_spec`

**[140–185](../../no-step-index/NoStepIndex/Examples/RecursiveMailbox.lean#L140-L185)** A finite chain does not require recursion in the data. Add self-send and a cycle as sharper tests. The current post even admits empty and discards the final mailbox handle. Keep the handle in the logical post and derive the shape result for adequacy.

> `Examples.RecursiveMailbox.mailClient`, `Examples.RecursiveMailbox.mailClient_spec`, `Examples.RecursiveMailbox.mailboxSig`, `Examples.RecursiveMailbox.mailClient_adequate`


<a id="file-203"></a>

## [Examples/NestedLocks.lean](../../no-step-index/NoStepIndex/Examples/NestedLocks.lean)

**[1–62](../../no-step-index/NoStepIndex/Examples/NestedLocks.lean#L1-L62)** The worker releases the outer lock before taking the inner, so these are nested resources and no simultaneous acquisitions by the worker. The description of “three invariants” needs a third invariant identified. The code shows two lock interfaces around a points-to resource.

> `Examples.NestedLocks.work`, `Examples.NestedLocks.replace`, `Examples.NestedLocks.nestedLocks`

**[63–98](../../no-step-index/NoStepIndex/Examples/NestedLocks.lean#L63-L98)** The outer existential links location, implementation and counter. Persistence keeps a retrieved inner handle valid across replacement. A positive result can therefore refer to an older counter. State this behavior prominently.

> `Examples.NestedLocks.counterCode`, `Examples.NestedLocks.cellCode`, `Examples.NestedLocks.work_spec`

**[99–154](../../no-step-index/NoStepIndex/Examples/NestedLocks.lean#L99-L154)** Replacement does not reclaim old cells. The mixed closing theorem is valuable because it commits to distinct implementations without proving freshness of the chosen worker snapshot. Factor the repeated fresh-counter allocation.

> `Examples.NestedLocks.replace_spec`, `Examples.NestedLocks.nestedLocks_spec`, `Examples.NestedLocks.nestedLocks_adequate`


<a id="file-204"></a>

## [Examples/SentHandles.lean](../../no-step-index/NoStepIndex/Examples/SentHandles.lean)

**[1–77](../../no-step-index/NoStepIndex/Examples/SentHandles.lean#L1-L77)** The queue stores a persistent lock handle next to its location. Reuse the bit code from `LockClient`. Sending leaves the original sender able to use the lock. The empty pop and a zero read coincide in the external result.

> `Examples.SentHandles.sendLock`, `Examples.SentHandles.bitCode`, `Examples.SentHandles.lockedCell`, `Examples.SentHandles.sendLock_spec`

**[78–103](../../no-step-index/NoStepIndex/Examples/SentHandles.lean#L78-L103)** Keep both implementation specializations. If delivery matters, return an explicit option and prove a property conditional on successful reception.

> `Examples.SentHandles.sendLock_adequate`, `Examples.SentHandles.sendLock_ticket_adequate`

**[104–158](../../no-step-index/NoStepIndex/Examples/SentHandles.lean#L104-L158)** The second example genuinely moves the linear join token through a stored handle. The two possible results precisely distinguish an empty take from successful completion. Use a token-only signature name independent of lock implementation.

> `Examples.SentHandles.answer`, `Examples.SentHandles.sendJoin`, `Examples.SentHandles.spawnN`, `Examples.SentHandles.joinCode`, `Examples.SentHandles.sendJoin_spec`, `Examples.SentHandles.sendJoin_adequate`


<a id="file-205"></a>

## [Examples/LockedCallback.lean](../../no-step-index/NoStepIndex/Examples/LockedCallback.lean)

**[1–62](../../no-step-index/NoStepIndex/Examples/LockedCallback.lean#L1-L62)** Correct “a weakest precondition has no rank.” Nested proves a rank under suitable bounds. The difficulty here is native storage at the same level. State that tick takes both locks, while call releases the outer before invoking the potentially reentrant function.

> `Examples.LockedCallback.tick`, `Examples.LockedCallback.skip`, `Examples.LockedCallback.call`, `Examples.LockedCallback.ticks`

**[63–104](../../no-step-index/NoStepIndex/Examples/LockedCallback.lean#L63-L104)** The protected code combines the callback's repeatable safety claim with an existential inner handle. Keep the coinductive refill. It depends only on the outer handle. Share runs, skip and the nonnegative counter with earlier examples.

> `Examples.LockedCallback.runs`, `Examples.LockedCallback.counterCode`, `Examples.LockedCallback.cellCode`, `Examples.LockedCallback.skip_known`, `Examples.LockedCallback.tick_known`

**[105–117](../../no-step-index/NoStepIndex/Examples/LockedCallback.lean#L105-L117)** The wrapper releases before running and only promises `True`. This loses the counter effect. Keep this as the general safety interface and provide a stronger protocol if the numerical change is intended as the demonstration.

> `Examples.LockedCallback.call_spec`

**[118–164](../../no-step-index/NoStepIndex/Examples/LockedCallback.lean#L118-L164)** The closed theorem permits zero despite the main call. It would survive an ineffective callback. To show a positive contribution, distinguish the initialized callback phase and return a persistent lower bound from its known claim. Keep the current conditional result clearly labeled as preservation of nonnegativity.

> `Examples.LockedCallback.ticks_spec`, `Examples.LockedCallback.ticks_adequate`

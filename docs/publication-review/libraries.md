# Verified libraries

[Review](README.md) · [Index](index.md) · Names below are grouped by source location.

Read each contract before reading the implementation. A useful test is to construct a weaker implementation that would still satisfy the same fields. This exposes exactly which behavior the clients can depend on. The [discarding queue](evidence.md#a-queue-that-discards-every-task) and [spatial lock conversions](evidence.md#one-use-lock-conversions) test the strength of conclusions and premises respectively.

<a id="file-98"></a>

## [HeapLang/Lib/Lock.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/Lock.lean)

**[1–49](../../no-step-index/NoStepIndex/HeapLang/Lib/Lock.lean#L1-L49)** Keep the three Val programs, opaque name and persistent handle. This lets a client choose a protocol without exposing the lock representation. The protected resource must be storable. Explain why the exclusive token has rank zero and whether clients just need a code for it. Rank and timelessness have different uses.

> `HeapLang.Lock`, `HeapLang.Lock.mk`, `HeapLang.Lock.newlock`, `HeapLang.Lock.acquire`, `HeapLang.Lock.release`, `HeapLang.Lock.name`, `HeapLang.Lock.isLock`, `HeapLang.Lock.locked`, `HeapLang.Lock.isLock_persistent`, `HeapLang.Lock.isLock_hasCode`, `HeapLang.Lock.locked_hasRank`, `HeapLang.Lock.locked_exclusive`

**[50–87](../../no-step-index/NoStepIndex/HeapLang/Lib/Lock.lean#L50-L87)** Keep delayed initialization as primitive. It lets the resource depend on the newly minted name. Derive ordinary creation once. Document the mask asymmetry between initialization and use and the freedom to choose G. No scheduling guarantee follows.

> `HeapLang.Lock.newlock_spec_delay_init`, `HeapLang.Lock.acquire_spec`, `HeapLang.Lock.release_spec`, `HeapLang.Lock.newlock_spec`


<a id="file-99"></a>

## [HeapLang/Lib/SpinLock.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/SpinLock.lean)

**[1–41](../../no-step-index/NoStepIndex/HeapLang/Lib/SpinLock.lean#L1-L41)** The `Bool` CAS, retry loop and store make the implementation small enough to teach. Expose the fixed namespace restriction if combining protocols under masks.

> `HeapLang.SpinLock.newlock`, `HeapLang.SpinLock.tryAcquire`, `HeapLang.SpinLock.acquire`, `HeapLang.SpinLock.release`, `HeapLang.SpinLock.spinLockN`

**[42–73](../../no-step-index/NoStepIndex/HeapLang/Lib/SpinLock.lean#L42-L73)** The named token and existential location hide the representation correctly. Keep structural codes for the two alternatives. In the held state the client owns the token and protected resource. In the free state the invariant does.

> `HeapLang.SpinLock.locked`, `HeapLang.SpinLock.locked_hasRank`, `HeapLang.SpinLock.lockInv`, `HeapLang.SpinLock.isLock`, `HeapLang.SpinLock.isLock_persistent`, `HeapLang.SpinLock.isLock_hasCode`, `HeapLang.SpinLock.locked_exclusive`

**[74–124](../../no-step-index/NoStepIndex/HeapLang/Lib/SpinLock.lean#L74-L124)** Name the delayed constructor consistently with Lock. The conditional post on `tryAcq` is useful for nonblocking clients. The proof transfers ownership at exactly the successful CAS.

> `HeapLang.SpinLock.newlock_spec`, `HeapLang.SpinLock.tryAcquire_spec`

**[125–177](../../no-step-index/NoStepIndex/HeapLang/Lib/SpinLock.lean#L125-L177)** The cofix establishes partial correctness only. Release can discard the impossible free branch using affinity. Showing the two-token contradiction would explain the protocol better. Keep the reducible explicit implementation choice so importing both locks does not select one arbitrarily.

> `HeapLang.SpinLock.acquire_spec`, `HeapLang.SpinLock.release_spec`, `HeapLang.SpinLock.instLock`


<a id="file-100"></a>

## [HeapLang/Lib/LandinsKnot.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/LandinsKnot.lean)

**[1–44](../../no-step-index/NoStepIndex/HeapLang/Lib/LandinsKnot.lean#L1-L44)** A strong worked specification of recursion through a reference. Document the order of the arguments of q, result before input. The boxed family in the invariant is a known claim. Qualify the header about storing WP to account for the required fit of the parameters.

> `HeapLang.LandinsKnot.landinsKnot`, `HeapLang.LandinsKnot.landinN`, `HeapLang.LandinsKnot.knotInv`

**[45–78](../../no-step-index/NoStepIndex/HeapLang/Lib/LandinsKnot.lean#L45-L78)** Preserve the generality in generated G. The beta step pays for recursion, and the load finishes with the invariant closed before the client function runs. Explain why allocation uses self-reference.

> `HeapLang.LandinsKnot.landinsKnot_spec`

**[79–117](../../no-step-index/NoStepIndex/HeapLang/Lib/LandinsKnot.lean#L79-L117)** The internal version makes the assumption on F available as a persistent resource. Share the invariant setup and extraction between the external and internal forms.

> `HeapLang.LandinsKnot.wp_landinsKnot`

**[118–168](../../no-step-index/NoStepIndex/HeapLang/Lib/LandinsKnot.lean#L118-L168)** The measured canonical theorem is worth keeping separately. It gives F ordinary total triples only on smaller inputs. Expose the measure and the restriction to canonical knowledge in the module summary.

> `HeapLang.LandinsKnot.knotTotalInv`, `HeapLang.LandinsKnot.landinsKnot_total_spec`


<a id="file-101"></a>

## [HeapLang/Lib/TicketLock.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/TicketLock.lean)

**[1–56](../../no-step-index/NoStepIndex/HeapLang/Lib/TicketLock.lean#L1-L56)** Keep separate ticket and service locations, CAS retry and `Nat` indices. Explain the embedding into unbounded machine-language integers and the absence of overflow.

> `HeapLang.TicketLock.waitLoop`, `HeapLang.TicketLock.newlock`, `HeapLang.TicketLock.acquire`, `HeapLang.TicketLock.release`, `HeapLang.TicketLock.Tickets`, `HeapLang.TicketLock.TicketR`, `HeapLang.TicketLock.ticketLockN`

**[57–115](../../no-step-index/NoStepIndex/HeapLang/Lib/TicketLock.lean#L57-L115)** The authoritative issued prefix supplies distinct tickets. The disjoint set and optional exclusive owner have separate jobs. Keep these protocols private. The free disjunct alone does not maintain a service counter bounded by the issue counter.

> `HeapLang.TicketLock.own`, `HeapLang.TicketLock.auth`, `HeapLang.TicketLock.owner`, `HeapLang.TicketLock.ticket`, `HeapLang.TicketLock.lockInv`, `HeapLang.TicketLock.isLock`, `HeapLang.TicketLock.issued`, `HeapLang.TicketLock.locked`, `HeapLang.TicketLock.isLock_persistent`, `HeapLang.TicketLock.isLock_hasCode`, `HeapLang.TicketLock.locked_hasRank`, `HeapLang.TicketLock.own_owner_exclusive`, `HeapLang.TicketLock.own_ticket_exclusive`, `HeapLang.TicketLock.locked_exclusive`

**[116–172](../../no-step-index/NoStepIndex/HeapLang/Lib/TicketLock.lean#L116-L172)** Delayed initialization matches the abstract interface. Waiting can rule out the matching occupied case using the issued fragment. The retry proof needs no fairness.

> `HeapLang.TicketLock.newlock_spec`, `HeapLang.TicketLock.waitLoop_spec`

**[173–210](../../no-step-index/NoStepIndex/HeapLang/Lib/TicketLock.lean#L173-L210)** On success the CAS issues a fresh fragment beyond the prefix. Failure restarts with the old client resources. Extract a named issuance update so the set algebra can be tested independently.

> `HeapLang.TicketLock.acquire_spec`

**[211–261](../../no-step-index/NoStepIndex/HeapLang/Lib/TicketLock.lean#L211-L261)** **Scope of the theorem.** The two openings in release do not identify the first observed service number with the ticket of the holder in the second opening. The proof can write the successor of the former while dropping the latter. This suffices for the stated lock interface. For FIFO claims add agreement about the current ticket, ordering and progress assumptions.

> `HeapLang.TicketLock.release_spec`, `HeapLang.TicketLock.instLock`


<a id="file-102"></a>

## [HeapLang/Lib/Counter.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/Counter.lean)

**[1–104](../../no-step-index/NoStepIndex/HeapLang/Lib/Counter.lean#L1-L104)** The generic increment and read proofs isolate exchange of ghost resources at a successful CAS and preserve P through failure. Consider exposing this protocol. Requiring rank zero of an assertion that need only be stored excludes some useful codes. State exactly where the bound is used.

> `HeapLang.Counter.newcounter`, `HeapLang.Counter.incr`, `HeapLang.Counter.read`, `HeapLang.Counter.counterInv`, `HeapLang.Counter.incr_spec`, `HeapLang.Counter.read_spec`

**[105–175](../../no-step-index/NoStepIndex/HeapLang/Lib/Counter.lean#L105-L175)** Keep the namespace parameter and persistent lower bound. Increment advances the bound and read learns a potentially stronger one. Factor the reflexive update for obtaining a witness through the existing lower-bound projection where possible.

> `HeapLang.Counter.mcounterAuth`, `HeapLang.Counter.mcounterFrag`, `HeapLang.Counter.mcounterInv`, `HeapLang.Counter.mcounter`, `HeapLang.Counter.mcounter_persistent`, `HeapLang.Counter.newcounter_mono_spec`, `HeapLang.Counter.incr_mono_spec`, `HeapLang.Counter.read_mono_spec`

**[176–261](../../no-step-index/NoStepIndex/HeapLang/Lib/Counter.lean#L176-L261)** Keep the fractional authoritative alternative separate. A contribution splits in both amount and share. Increment preserves the share. State the distinction between an arbitrary lower bound and exactness with full ownership in the public overview.

> `HeapLang.Counter.ccounterAuth`, `HeapLang.Counter.ccounterInv`, `HeapLang.Counter.ccounterCtx`, `HeapLang.Counter.ccounter`, `HeapLang.Counter.ccounter_op`, `HeapLang.Counter.newcounter_contrib_spec`, `HeapLang.Counter.incr_contrib_spec`, `HeapLang.Counter.read_contrib_spec`, `HeapLang.Counter.read_contrib_spec_1`


<a id="file-103"></a>

## [HeapLang/Lib/Spawn.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/Spawn.lean)

**[1–57](../../no-step-index/NoStepIndex/HeapLang/Lib/Spawn.lean#L1-L57)** The empty or completed result cell, one-use token and coded postcondition give a compact protocol. Preserve the namespace parameter. The handle must stay linear even though the invariant is persistent.

> `HeapLang.Spawn.spawn`, `HeapLang.Spawn.join`, `HeapLang.Spawn.spawnInv`, `HeapLang.Spawn.joinHandle`, `HeapLang.Spawn.joinHandle_hasCode`

**[58–89](../../no-step-index/NoStepIndex/HeapLang/Lib/Spawn.lean#L58-L89)** Keep the fork proof local to creation. It establishes the coded result using the thunk WP. Describe which resources belong to the child and which return in the handle.

> `HeapLang.Spawn.spawn_spec`

**[90–118](../../no-step-index/NoStepIndex/HeapLang/Lib/Spawn.lean#L90-L118)** The empty branch retries, the full branch exchanges the token, and exclusivity excludes repeated collection. Excellent safety example. Do not imply eventual completion.

> `HeapLang.Spawn.join_spec`


<a id="file-104"></a>

## [HeapLang/Lib/Par.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/Par.lean)

**[1–46](../../no-step-index/NoStepIndex/HeapLang/Lib/Par.lean#L1-L46)** Keep the asymmetry visible. Only the first thunk crosses the spawn boundary and needs a code. The second takes an ordinary predicate. Document the fixed namespace.

> `HeapLang.Par.parN`, `HeapLang.Par.par`, `HeapLang.Par.«hl_exp_‖_»`

**[47–87](../../no-step-index/NoStepIndex/HeapLang/Lib/Par.lean#L47-L87)** The continuation with an arbitrary output guard and paired result is useful. Explain the empty guards on the two inputs. Offer a wrapper matching the syntax directly so clients need not construct the closure forms for `wp_par`.

> `HeapLang.Par.par_spec`, `HeapLang.Par.wp_par`


<a id="file-105"></a>

## [HeapLang/Lib/Assert.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/Assert.lean)

**[1–47](../../no-step-index/NoStepIndex/HeapLang/Lib/Assert.lean#L1-L47)** Keep both partial and total rules at arbitrary E with the true input result and unit output. Narrow “stuck otherwise” to a false or malformed result. The condition itself can diverge.

> `HeapLang.Assert.wp_assert`, `HeapLang.Assert.twp_assert`


<a id="file-106"></a>

## [HeapLang/Lib/Unwrap.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/Unwrap.lean)

**[1–34](../../no-step-index/NoStepIndex/HeapLang/Lib/Unwrap.lean#L1-L34)** The successful option eliminator is useful but highly specialized. Match Assert with an arbitrary-mask rule and a total version. Keep the success premise explicit.

> `HeapLang.Unwrap.unwrap`, `HeapLang.Unwrap.unwrap_spec`


<a id="file-107"></a>

## [HeapLang/Lib/Diverge.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/Diverge.lean)

**[1–34](../../no-step-index/NoStepIndex/HeapLang/Lib/Diverge.lean#L1-L34)** Arbitrary E, G and post give a clean partial-correctness example of guarded recursion. A closed `False` post excludes return under adequacy. Supply a separate infinite execution if claiming one operationally.

> `HeapLang.Diverge.diverge`, `HeapLang.Diverge.wp_diverge`


<a id="file-108"></a>

## [HeapLang/Lib/NondetBool.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/NondetBool.lean)

**[1–25](../../no-step-index/NoStepIndex/HeapLang/Lib/NondetBool.lean#L1-L25)** A minimal shared-cell race. Keep the write in the fork and separate the implementation from the invariant.

> `HeapLang.NondetBool.nondetBool`, `HeapLang.NondetBool.nondetBoolN`

**[26–50](../../no-step-index/NoStepIndex/HeapLang/Lib/NondetBool.lean#L26-L50)** The result theorem restricts returned values to Booleans. Add schedules witnessing both values if using this program to demonstrate nondeterminism. The partial theorem alone supplies neither schedule nor termination.

> `HeapLang.NondetBool.nondetBool_spec`


<a id="file-109"></a>

## [HeapLang/Lib/Arith.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/Arith.lean)

**[1–44](../../no-step-index/NoStepIndex/HeapLang/Lib/Arith.lean#L1-L44)** Keep integer min at arbitrary E as the main API. The branch split belongs in its proof.

> `HeapLang.Arith.minimum`, `HeapLang.Arith.maximum`, `HeapLang.Arith.minimum_spec`

**[45–77](../../no-step-index/NoStepIndex/HeapLang/Lib/Arith.lean#L45-L77)** `Nat` wrappers via casts reduce client arithmetic. Keep corresponding max rules together and derive total versions for these bounded pure programs.

> `HeapLang.Arith.minimum_spec_nat`, `HeapLang.Arith.maximum_spec`, `HeapLang.Arith.maximum_spec_nat`


<a id="file-110"></a>

## [HeapLang/Lib/Quicksort.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/Quicksort.lean)

**[1–97](../../no-step-index/NoStepIndex/HeapLang/Lib/Quicksort.lean#L1-L97)** Append copies the left spine and reuses the right. Partition preserves order. Document allocation, discarded cells and the partial meaning of “returns true” for the final checker.

> `HeapLang.Quicksort.nil`, `HeapLang.Quicksort.cons`, `HeapLang.Quicksort.append`, `HeapLang.Quicksort.partition`, `HeapLang.Quicksort.quicksort`, `HeapLang.Quicksort.makeList`, `HeapLang.Quicksort.checkSorted`

**[98–142](../../no-step-index/NoStepIndex/HeapLang/Lib/Quicksort.lean#L98-L142)** Full ownership in `isList` makes the two constructor rules effective. Move the spine and append API to a generic payload representation. Only partition and checking need integers.

> `HeapLang.Quicksort.isList`, `HeapLang.Quicksort.isList_nil`, `HeapLang.Quicksort.isList_cons`, `HeapLang.Quicksort.nil_spec`, `HeapLang.Quicksort.cons_spec`

**[143–195](../../no-step-index/NoStepIndex/HeapLang/Lib/Quicksort.lean#L143-L195)** Good use of cofix over changing input lists and continuations. Preserve the exact append and filter results. They avoid a separate stability argument at client sites.

> `HeapLang.Quicksort.append_spec`, `HeapLang.Quicksort.partition_spec`

**[196–225](../../no-step-index/NoStepIndex/HeapLang/Lib/Quicksort.lean#L196-L225)** Sortedness and permutation together cover duplicates and content. Extract the pure combination argument from grind as a reusable list theorem.

> `HeapLang.Quicksort.quicksort_spec`

**[226–277](../../no-step-index/NoStepIndex/HeapLang/Lib/Quicksort.lean#L226-L277)** Ordinary induction suffices for building. The checker is proved to accept an already sorted list under a predecessor bound and to preserve it. Add the converse or an iff for a checker API and consolidate the repeated traversal proof.

> `HeapLang.Quicksort.wp_makeList`, `HeapLang.Quicksort.wp_checkSorted`

**[278–308](../../no-step-index/NoStepIndex/HeapLang/Lib/Quicksort.lean#L278-L308)** The closed test uses only sortedness and would miss an implementation dropping elements without the separate permutation theorem. Move it to examples. A total variant could recurse on length using bounds on filtered tails.

> `HeapLang.Quicksort.sortAndCheck`, `HeapLang.Quicksort.sortAndCheck_spec`, `HeapLang.Quicksort.sortAndCheck_adequate`


<a id="file-111"></a>

## [HeapLang/Lib/Array.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/Array.lean)

**[1–68](../../no-step-index/NoStepIndex/HeapLang/Lib/Array.lean#L1-L68)** Keep the small programs together. The init loop's equality stop presumes an initial index at most n. State the domain there. Share the two private location lemmas with the array connective API if clients repeat the casts.

> `HeapLang.Array.arrayFree`, `HeapLang.Array.arrayCopyTo`, `HeapLang.Array.arrayClone`, `HeapLang.Array.arrayInitLoop`, `HeapLang.Array.arrayInit`, `HeapLang.Array.loc_add_ofNat_succ`, `HeapLang.Array.loc_add_nat_zero`

**[69–141](../../no-step-index/NoStepIndex/HeapLang/Lib/Array.lean#L69-L141)** Free and copy work even at zero. The separating precondition gives a disjoint destination and permits discarded or fractional sources. Document this restriction on overlapping copies. Align the orientation of the length equations with clone, whose strict positivity is forced by allocn.

> `HeapLang.Array.arrayFree_spec`, `HeapLang.Array.arrayCopyTo_spec`, `HeapLang.Array.arrayClone_spec`

**[142–213](../../no-step-index/NoStepIndex/HeapLang/Lib/Array.lean#L142-L213)** Good compositional loop theorem with an offset, a remaining count, a per-index post and a common G and mask. The separating conjunction of calls requires their resources up front. An accumulator rule would also support sequential dependence. Keep the zero-offset allocation wrapper.

> `HeapLang.Array.arrayInitLoop_spec`, `HeapLang.Array.arrayInit_spec`

**[214–259](../../no-step-index/NoStepIndex/HeapLang/Lib/Array.lean#L214-L259)** The witness collection lemma needs no heap semantics and could live with generic big operators. Keep the mapped-list rule. It works even with noninjective g.

> `HeapLang.Array.bigSepL_exists_eq`, `HeapLang.Array.arrayInit_spec_fmap`


<a id="file-112"></a>

## [HeapLang/Lib/TaskQueue.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/TaskQueue.lean)

**[1–42](../../no-step-index/NoStepIndex/HeapLang/Lib/TaskQueue.lean#L1-L42)** Keep the pair and claim together and explain the chosen full mask and syntactic `True` post. It is a specific known claim, so plain call safety cannot be directly enqueued.

> `HeapLang.TaskQueue.task`, `HeapLang.TaskQueue.taskCode`

**[43–76](../../no-step-index/NoStepIndex/HeapLang/Lib/TaskQueue.lean#L43-L76)** **Name the guarantee.** The persistent coded handle transfers a safe task if one is returned. An implementation discarding every put and returning empty on every take satisfies these specs by affinity. No order, retention or provenance is required. Describe this explicitly as the common interface for lossy and LIFO implementations.

> `HeapLang.TaskQueue`, `HeapLang.TaskQueue.mk`, `HeapLang.TaskQueue.newQueue`, `HeapLang.TaskQueue.put`, `HeapLang.TaskQueue.take`, `HeapLang.TaskQueue.isQueue`, `HeapLang.TaskQueue.isQueue_persistent`, `HeapLang.TaskQueue.isQueue_hasCode`, `HeapLang.TaskQueue.newQueue_spec`, `HeapLang.TaskQueue.put_spec`, `HeapLang.TaskQueue.take_spec`

**[77–134](../../no-step-index/NoStepIndex/HeapLang/Lib/TaskQueue.lean#L77-L134)** Keep the derived run, worker and start programs generic. Projection of the call and use of `known_wp` explain the role of G. The worker's `False` post rules out a return. Starting a worker does not promise it will service a task.

> `HeapLang.TaskQueue.run`, `HeapLang.TaskQueue.worker`, `HeapLang.TaskQueue.start`, `HeapLang.TaskQueue.run_spec`, `HeapLang.TaskQueue.worker_spec`, `HeapLang.TaskQueue.start_spec`


<a id="file-113"></a>

## [HeapLang/Lib/LockedQueue.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/LockedQueue.lean)

**[1–71](../../no-step-index/NoStepIndex/HeapLang/Lib/LockedQueue.lean#L1-L71)** The representation is a stack. Push and pop both use the head. Use a name reflecting LIFO or emphasize that Queue means a work collection. The existential list and per-element codes are an appropriate lock invariant for the weak interface.

> `HeapLang.LockedQueue.listVal`, `HeapLang.LockedQueue.newQueue`, `HeapLang.LockedQueue.push`, `HeapLang.LockedQueue.pop`, `HeapLang.LockedQueue.content`, `HeapLang.LockedQueue.isQueue`, `HeapLang.LockedQueue.isQueue_persistent`, `HeapLang.LockedQueue.isQueue_hasCode`

**[72–144](../../no-step-index/NoStepIndex/HeapLang/Lib/LockedQueue.lean#L72-L144)** Keep the `Means` bridge for ergonomics. Construction hides the empty list, push adds an element under the lock and both pop branches restore the lock. Expose a separate abstract sequence or history if order is to be observable in proofs.

> `HeapLang.LockedQueue.newQueue_spec`, `HeapLang.LockedQueue.push_spec`, `HeapLang.LockedQueue.pop_spec`

**[145–200](../../no-step-index/NoStepIndex/HeapLang/Lib/LockedQueue.lean#L145-L200)** The paired task packaging and elimination repeat in Mailbox. Derive both adapters once from generic send and option-return rules over `taskCode`. Keep selection of the concrete implementation explicit.

> `HeapLang.LockedQueue.put_spec`, `HeapLang.LockedQueue.take_spec`, `HeapLang.LockedQueue.instTaskQueue`


<a id="file-114"></a>

## [HeapLang/Lib/Mailbox.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/Mailbox.lean)

**[1–59](../../no-step-index/NoStepIndex/HeapLang/Lib/Mailbox.lean#L1-L59)** The store deliberately overwrites and exchange removes. This is a good example of affine disposal. The handle needs both persistence and a code to travel as a message. Consider a configurable namespace.

> `HeapLang.Mailbox.newMailbox`, `HeapLang.Mailbox.send`, `HeapLang.Mailbox.take`, `HeapLang.Mailbox.mailboxN`, `HeapLang.Mailbox.mailboxInv`, `HeapLang.Mailbox.isMailbox`, `HeapLang.Mailbox.isMailbox_persistent`, `HeapLang.Mailbox.isMailbox_hasCode`

**[60–124](../../no-step-index/NoStepIndex/HeapLang/Lib/Mailbox.lean#L60-L124)** Keep the empty allocation and the two atomic rules. The dropped old payload at line 89 is semantically important. For clients needing delivery, a try-send operation that returns the unsent payload would have a different contract.

> `HeapLang.Mailbox.newMailbox_spec`, `HeapLang.Mailbox.send_spec`, `HeapLang.Mailbox.take_spec`

**[125–179](../../no-step-index/NoStepIndex/HeapLang/Lib/Mailbox.lean#L125-L179)** Use the common task adapter suggested for `LockedQueue`. Keep this lossy implementation as a test of the exact strength of `TaskQueue`.

> `HeapLang.Mailbox.put_spec`, `HeapLang.Mailbox.take_task_spec`, `HeapLang.Mailbox.instTaskQueue`


<a id="file-115"></a>

## [HeapLang/Lib/RwLock.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/RwLock.lean)

**[1–65](../../no-step-index/NoStepIndex/HeapLang/Lib/RwLock.lean#L1-L65)** The fractional family must be meaningful at every G if a persistent handle can be used at any G. Explain how the implicit P is recovered. Split token exclusivity from the stronger rank-zero storage assumption if implementing alternate locks.

> `HeapLang.RwLock`, `HeapLang.RwLock.mk`, `HeapLang.RwLock.newlock`, `HeapLang.RwLock.acquireReader`, `HeapLang.RwLock.releaseReader`, `HeapLang.RwLock.acquireWriter`, `HeapLang.RwLock.releaseWriter`, `HeapLang.RwLock.name`, `HeapLang.RwLock.isRwLock`, `HeapLang.RwLock.readerLocked`, `HeapLang.RwLock.writerLocked`, `HeapLang.RwLock.isRwLock_persistent`, `HeapLang.RwLock.isRwLock_hasCode`, `HeapLang.RwLock.readerLocked_hasRank`, `HeapLang.RwLock.writerLocked_hasRank`, `HeapLang.RwLock.writerLocked_exclusive`, `HeapLang.RwLock.writerLocked_not_readerLocked`

**[66–98](../../no-step-index/NoStepIndex/HeapLang/Lib/RwLock.lean#L66-L98)** Fractionality is paid once on creation. Preserve the existential reader share and exact share required back. The writer gets the whole. These laws give no ability to combine reader tokens or choose a share. This matches the implementation.

> `HeapLang.RwLock.newlock_spec`, `HeapLang.RwLock.acquireReader_spec`, `HeapLang.RwLock.releaseReader_spec`, `HeapLang.RwLock.acquireWriter_spec`, `HeapLang.RwLock.releaseWriter_spec`


<a id="file-116"></a>

## [HeapLang/Lib/RwSpinLock.lean](../../no-step-index/NoStepIndex/HeapLang/Lib/RwSpinLock.lean)

**[1–78](../../no-step-index/NoStepIndex/HeapLang/Lib/RwSpinLock.lean#L1-L78)** Keep the one-cell protocol with try operations. The multiset counts even repeated fractions. Document the two conservation equations, why a positive residual is always retained, and why the writer owns strictly more than half of the empty authority.

> `HeapLang.RwSpinLock.newlock`, `HeapLang.RwSpinLock.tryAcquireReader`, `HeapLang.RwSpinLock.acquireReader`, `HeapLang.RwSpinLock.releaseReader`, `HeapLang.RwSpinLock.tryAcquireWriter`, `HeapLang.RwSpinLock.acquireWriter`, `HeapLang.RwSpinLock.releaseWriter`, `HeapLang.RwSpinLock.ReaderFracs`, `HeapLang.RwSpinLock.RwSpinLockR`, `HeapLang.RwSpinLock.rwLockN`, `HeapLang.RwSpinLock.own`, `HeapLang.RwSpinLock.rwStateInv`

**[79–132](../../no-step-index/NoStepIndex/HeapLang/Lib/RwSpinLock.lean#L79-L132)** The pure global fractionality law in the handle is essential for reusing a code at another knowledge. Keep the token abbreviations for framing. The membership observation and excess-authority contradiction deserve a reusable multiset ghost lemma, with the two exclusions as corollaries.

> `HeapLang.RwSpinLock.isRwLock`, `HeapLang.RwSpinLock.isRwLock_persistent`, `HeapLang.RwSpinLock.isRwLock_hasCode`, `HeapLang.RwSpinLock.readerLocked`, `HeapLang.RwSpinLock.writerLocked`, `HeapLang.RwSpinLock.readerLocked_hasRank`, `HeapLang.RwSpinLock.writerLocked_hasRank`, `HeapLang.RwSpinLock.auth_valid_singleton`, `HeapLang.RwSpinLock.own_auth_singleton_2`, `HeapLang.RwSpinLock.own_auth_auth_false`, `HeapLang.RwSpinLock.writerLocked_exclusive`, `HeapLang.RwSpinLock.writerLocked_not_readerLocked`

**[133–177](../../no-step-index/NoStepIndex/HeapLang/Lib/RwSpinLock.lean#L133-L177)** Good private reconstruction lemmas isolating `Means` rewrites. Keep initialization as their empty case. Give the writer state a similar constructor if the implementation evolves.

> `HeapLang.RwSpinLock.rwStateInv_readLocked`, `HeapLang.RwSpinLock.rwStateInv_unlocked`, `HeapLang.RwSpinLock.newlock_spec`

**[178–246](../../no-step-index/NoStepIndex/HeapLang/Lib/RwSpinLock.lean#L178-L246)** Only a successful CAS splits the residual and creates a fragment. The proof correctly reopens on the current state and uses equality of counts, with no assumption about unchanged reader identities. The retry wrapper has no fairness requirement.

> `HeapLang.RwSpinLock.tryAcquireReader_spec`, `HeapLang.RwSpinLock.acquireReader_spec`

**[247–285](../../no-step-index/NoStepIndex/HeapLang/Lib/RwSpinLock.lean#L247-L285)** Membership justifies decrement, removal of one copy and recombination. Extract the fold and size arithmetic into pure lemmas on inserting or deleting a singleton. They obscure the otherwise short exchange.

> `HeapLang.RwSpinLock.releaseReader_spec`

**[286–385](../../no-step-index/NoStepIndex/HeapLang/Lib/RwSpinLock.lean#L286-L385)** At zero size the multiset is empty and the residual is one. Keep that argument explicit. Acquisition splits authority, release reassembles it, and a full competing authority contradicts validity. The final instance hides the choice of shares and the two try rules, appropriately.

> `HeapLang.RwSpinLock.tryAcquireWriter_spec`, `HeapLang.RwSpinLock.acquireWriter_spec`, `HeapLang.RwSpinLock.releaseWriter_spec`, `HeapLang.RwSpinLock.instRwLock`

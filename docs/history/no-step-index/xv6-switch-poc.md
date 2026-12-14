# Storing a resumption WP across a context switch

**Result.** In a two-level model of the xv6 process/scheduler calling convention, the sender can deposit its opaque resumption wand and the receiver can recover that wand from the saved record. The proof constructs admissible tests for both roles. It also gives a counterexample showing how a difference between installed interrupt handlers can defeat *every* proposed lower representation. Both results are checked in Coq 8.20.1.

### The theorem to read first

In `SwitchInstance.v`, `opaque_wands_of_any_anchored_solution` gives both directions even when the sender uses an independently specified upper contract. Its two role-specific instances have the following meaning. Write $i$ for the role, $k$ for the saved control state, $r$ for the caller's private ownership, and $q$ for the entire saved record footprint. Let $g$ be any upper registry frame. Provided that $q$ splits into the saved context cells, stack, and $r$ according to the calling convention,

$$
\underbrace{H_i(k,r,g)}_{\text{upper resumption wand}}
\quad\Longleftrightarrow\quad
\underbrace{D_i(k,q)}_{\text{lower saved record}}.
$$

The caller supplies the cells and stack separately. The forward direction accepts the wand opaquely. The backward direction restores the same contract, including quantification over admissible peers and compatible resource extensions. Because the right side is independent of $g$, the upper registry frame can differ between deposit and resumption. The footprint is fixed before testing any peer.

Only two levels of the tower are needed. At the lower level an assertion describes the saved control point and spatial resources. At the upper level it may also inspect the registry of handler credentials. The projection forgets that registry. The lower assertion $D_i$ is constructed independently from the code and ownership; its lift solves the upper record equation whose argument is the opposite role's record. The construction uses induction on finite fault prefixes and order-theoretic reasoning. It requires no global Löb rule or per-instruction fuel.

This is the property needed at the line in xv6iris that fills the outgoing record's final field with `iexact HΦ`. In the model, a slot can register the **lower** body saying that its parked packet satisfies $D_i$. After opening the slot, the resumed code may switch through it again. The result concerns this particular body and exchange protocol. [Actual deposit][deposit] · [Actual record definition][record]

### Why the test peers are admissible

The machine follows one physical hart at a time. There are two hart identifiers. A process record accepts restoration on either. Each scheduler record is pinned to its own hart. The machine retains the parked party's control state, so switching to a broken peer can fault even when the active code was healthy. Its WP is safety of **all finite execution prefixes**, with no bound on length. A scheduler may scan forever. A timer may yield through the same slot.

| Record being tested | An admissible returning test | What it exposes |
|---|---|---|
| Process | The healthy scheduler for the chosen hart, with its saved resources and the restoration bundle | An immediate fault, or a process that saves a faulty residual while falling asleep. A legal wake followed by dispatch resumes that residual. |
| Scheduler | A healthy process parking as runnable on the scheduler's pinned hart, with the corresponding resources | A scheduler that faults when it receives control. Other legal inputs include a sleeping process and a zombie with raw cells and no resumption wand. |

These are families of **logical resumption bundles**. Each includes the physical resources required to restore control and a compatible handler package. Caller-private atoms are separate from the restored hart, lock, peer record, and saved cells. This separation makes it possible to exhibit a test at the caller's *actual* private footprint. Demanding the same result for arbitrary footprints that already own the exclusive resources required of the tester could make the wand vacuous. [xv6 calling convention][payload] · [Scheduler dispatch test][dispatch]

The process has a protected read at its resumption boundary. A favorable caller might supply the read capability in the restoring frame. The canonical scheduler test withholds it. Passing that test proves that the process's **own captured footprint** supplies the capability. The very same saved PC therefore has a valid resumption wand with the capability and an invalid one without it. The model checks the read at entry and then uses the hart transition system for continued execution.

For the sleeping example, start the process at `ParkFault`. It parks a continuation at `Fault` with state `SLEEPING`. An environmental wake marks it `RUNNABLE`, the healthy scheduler dispatches it, and it faults. This **possible** bad prefix suffices to disprove its safety WP. The proof never asks a scheduler to run a sleeping process or assumes that all sleeping processes eventually wake.

The choice of solution matters. At the code level, admitting every process and no scheduler also satisfies the two recursive equations. The healthy scheduler is a distinguished admissible test. Among pairs containing it, the code-level solution is unique. A greatest fixed point of the composed role operators alone could select the wrong solution.

The strongest result is `full_pair_unique_from_tests`. Start with **arbitrary upper** process and scheduler predicates satisfying the two record equations. The two concrete admission requirements are the healthy process with its private read capability and the healthy scheduler on hart 0, both with empty upper frames. The proof forces both predicates to equal the lifted lower records on **every** footprint and upper frame. Thus even if we define the caller's wand using an independently chosen upper solution, its meaning is pinned down by the two tests. We do not assume in advance that this solution forgets the upper registry.

### Why the upper wand has a lower meaning

The upper machine has an instrumented interrupt rule. Handling an interrupt requires authorization for the current hart and increments a hidden counter. Unprepared interrupt handling can reach an instrumentation fault even at a physically safe control state. Thus one cannot erase the upper state from the hart WP everywhere.

The resumption interface supplies the authorization. Its handler package existentially hides a semantic predicate $E$ about credential resources. A legal package satisfies $E$, preserves it under extension, and can use it to establish authorization. On a **prepared** state the proof projects every upper bad prefix into a lower bad prefix and lifts every lower bad prefix to an upper one. This proves the agreement of the WPs on precisely the inputs used by the wand.

There is a second obligation. For **each** lower test, there must be a compatible upper test even when the caller already owns upper resources. The construction takes the same restored state, the same physical ownership split, and the same peer, then supplies a certificate under a fresh logical name. The name is fresh with respect to the caller's finite registry. No physical hart, held lock, save address, or interrupt vector is freshly manufactured by this argument. A successful upper wand must pass this test, which gives deposit. Conversely, every admissible upper test projects to a legal lower one and supplies authorization, which gives resumption. This reasoning applies to arbitrary opposite-role candidates lifted from below, before selecting the two records.

### A boundary with a fixed installed handler

`FixedHandler.v` keeps the saved PC, the healthy scheduler peer, and the entire lower packet fixed. Both upper worlds have an admissible scheduler. In one world the installed handler can wake the sleeping process. In the other it can only tick. The program that parks a faulty continuation is unsafe in the first world and safe in the second because the continuation stays asleep. **No predicate on the unchanged lower packet can equal both wands.** This failure persists even though both worlds have real tests.

The same file proves a positive result for a *fixed* waking handler. Its transition relation realizes the prescribed lower transitions, so its WP equals the lower WP at every control state. A fresh logical certificate is one way to realize tests. For a fixed physical service, proving that it exposes the required behavior is another.

### What transfers to xv6iris

| Feature | Scope of the proof of concept |
|---|---|
| Opaque deposit and recovery, separate ownership of saved cells and stack, opposite-role record as an argument to a wand | Proved for the model's resource semantics and hart WP. The zombie arm bypasses a returning process record. |
| Migration and scheduling | The wand is quantified over both possible resuming harts; schedulers are pinned. Each execution models one physical hart, one process, and abstract control boundaries. |
| Interrupts and higher-order state | The upper package quantifies over assertion-valued environments with a specified authorization interface. The operational proof includes timer yield and wake. |
| Actual xv6iris dependency | Its installed environment carries the process-table invariant and device capabilities. The generic handler ranges over assertion-valued environments. A port must show that admissible restorations at the actual installed vector project and can expose the relevant low failures, uniformly with those resources and its hart WP. |

The modeled instruction boundaries abstract the register image, address arithmetic, kernel lock implementation, and concurrent device behavior. The handoff uses an explicit owned slot and a two-level interpretation. Extending it to general Iris-style invariant allocation, masks, the full collection of captured ghost resources, or liveness of xv6 would require additional results. The fixed-handler counterexample identifies an observational distinction one must preserve when translating the existing guarded proof. [xv6 handler contract][handler] · [Concrete handler environment][environment] · [MachCSL paper, §6.3][paper]

### Reproduce

Extract the source archive, enter its directory, and run `make check` with Coq 8.20.1, `coqchk`, and Python 3.10 or later on the path. The build checks four Coq files and runs an independent finite spatial model. In that finite model, 15 indexed fields over 4,096 upper ownership worlds give 61,440 field comparisons and 61,440 whole-record comparisons. A deliberately mismatched handler produces two equal lower projections with different upper wand truth values. The finite audit uses its own instruction model and supplements the proofs.

| File | What to inspect |
|---|---|
| `SwitchInstance.v` | `full_pair_unique_from_tests`, `process_deposit_resume`, `scheduler_deposit_resume`, and `switch_with_opaque_caller` |
| `HartSafety.v` | `hart_wp_prepared`, `parked_fault_can_be_exposed`, `unique_above_scheduler_anchor`, `vacuous_code_pair` |
| `SwitchCore.v` | General test reflection, paired fixed-point transfer, spatial separating conjunction, and a semantic handler-certificate construction |
| `FixedHandler.v` | `fixed_waker_wp` and `fixed_handler_not_representable` |

[deposit]: https://github.com/mit-pdos/xv6iris/blob/5cb9df992c45829f6210b3e4176962d7b7a4c408/Xv6/ProofSwtch.lean#L292-L316
[record]: https://github.com/mit-pdos/xv6iris/blob/5cb9df992c45829f6210b3e4176962d7b7a4c408/MachCSL/SwtchCtx.lean#L168-L183
[payload]: https://github.com/mit-pdos/xv6iris/blob/5cb9df992c45829f6210b3e4176962d7b7a4c408/Xv6/SchedCtx.lean#L1075-L1089
[dispatch]: https://github.com/mit-pdos/xv6iris/blob/5cb9df992c45829f6210b3e4176962d7b7a4c408/Xv6/ProofScheduler.lean#L878-L915
[handler]: https://github.com/mit-pdos/xv6iris/blob/5cb9df992c45829f6210b3e4176962d7b7a4c408/MachCSL/KCtx.lean#L462-L473
[environment]: https://github.com/mit-pdos/xv6iris/blob/5cb9df992c45829f6210b3e4176962d7b7a4c408/Xv6/HandlerEnv.lean#L131-L148
[paper]: https://arxiv.org/html/2609.04043v3#S6.SS3

# Findings of lane E3: `Examples/ProgramLogic/Kernel/`, `Static/`, `Scoped/`

The scope is 20 files and 10,421 lines:

| Directory | Files | Lines |
|---|---|---|
| Kernel | 13 | 6,385 |
| Static | 6 | 2,976 |
| Scoped | 1 | 1,060 |

**Path conventions.**
- `Kernel/…`, `Static/…` and `Scoped/…` are under `/work/wt/lantana-no-step-index-theory/no-step-index/NoStepIndex/Examples/ProgramLogic/`.
- Theory paths (`Model/…`, `ProgramLogic/…`, `HeapLang/…`) are under `no-step-index/NoStepIndex/`.
- `README` is `no-step-index/README.md`, `2F` is `docs/two-foundations.md`, and `RG` is `docs/no-step-index-review-guide.md`.
- Line numbers are those of a declaration's keyword line.

**How "used by nothing" was checked.** I looked in `usage.tsv` first, then ran `git grep` on the name in `no-step-index/NoStepIndex/`, which also catches anonymous `example` blocks. Where a grep hit turned out to be only a docstring citation, I say so.

## 0. Verdicts at a glance

| File | Lines | Verdict | Class | Reason |
|---|---|---|---|---|
| Kernel/Machine | 403 | USEFUL (keep if any kernel is kept; trim) | CURRENT BUT PERIPHERAL | the only `Language`/`ProgramG` instance besides HeapLang |
| Kernel/Rules | 919 | USEFUL (with Machine; trim) | CURRENT BUT PERIPHERAL | footprint rules for the toy machine, `exec_tac` |
| Kernel/Smoke | 331 | USEFUL only in option "second instance"; otherwise DROP | CURRENT BUT PERIPHERAL | the smallest end-to-end adequacy check at the second instance |
| Kernel/Store | 737 | USEFUL (core; trim the withdraw operation) | CURRENT BUT PERIPHERAL | a judgment stored natively at a rank; a composable interface that is not a call specification |
| Kernel/SwtchRoutine | 137 | USEFUL, MERGE with CoopRoutine | CURRENT BUT PERIPHERAL | a second implementation of `swtch` |
| Kernel/Sched | 710 | USEFUL (core) | CURRENT BUT PERIPHERAL | the scheduler and its state invariant |
| Kernel/Boot | 247 | USEFUL (core) | CURRENT BUT PERIPHERAL | boot, and `safe_of_wp` |
| Kernel/Coop | 418 | USEFUL (core; the payoff) | CURRENT BUT PERIPHERAL | `CoopCode.safe`: one proof for every implemented switch |
| Kernel/CoopRoutine | 72 | USEFUL, MERGE with SwtchRoutine | CURRENT BUT PERIPHERAL | closes Coop on the routine with no new proof |
| Kernel/Fork | 369 | DROP | CURRENT BUT PERIPHERAL | a variant of Coop with a deposit |
| Kernel/Preempt | 893 | DROP | CURRENT BUT PERIPHERAL | a variant with a timer handler |
| Kernel/LockSched | 708 | DROP | CURRENT BUT PERIPHERAL | a variant: xv6's `p->lock` held across the switch |
| Kernel/LockKernel | 441 | DROP | CURRENT BUT PERIPHERAL | closes LockSched |
| Static/TaskQueueStatic | 564 | DROP (keep only if the owner keeps the tokens library) | LEGACY | a static library over tokens; superseded by `Modules/Queue` |
| Static/TaskQueueStaticClient | 385 | DROP | LEGACY | `main_static_safe` has the statement of `TaskQueue.main_safe` |
| Static/TaskQueueCompose | 263 | DROP | LEGACY | a limit of per-instance linking, stated only in prose |
| Static/LockStatic | 723 | DROP | LEGACY | a static lock over a table, plus the `AtHandle` handles |
| Static/TaskQueueLockStatic | 362 | DROP | LEGACY | `main3S_safe` has the statement of `main3_safe` |
| Static/LockHandle | 679 | DROP | LEGACY | handles indexed by propositions; a "What was awkward" section |
| Scoped/LockScoped | 1,060 | DROP | LEGACY (medium confidence; the documents still call scopes a library) | run-time instances in a second model of the judgment |

**Counts, recommended option** (keep the kernel core, drop everything else in scope):
- keep and trim 6 files: Machine, Rules, Store, Sched, Boot, Coop (3,434 lines);
- merge 2 into 1: SwtchRoutine and CoopRoutine (209 lines);
- drop 12 files (6,778 lines).

**Counts, fully minimal option:** drop all 20 files (10,421 lines).

In either option, 4 theory modules (518 lines) and about 40 theory declarations lose their last user (§5).

## 1. Facts common to the scope

- **No main theorem is in scope, and none depends on it.**
  - None of the 54 `mainTheorems` of `scripts/Axioms.lean` is in scope.
  - The only names from that list that scope files use are the instances `instRegistry`, `instHeapG` and `instTokenG`. Each has 10 or more other example users.
- **20 of the gate's 97 closed theorems are here:**

  | Directory | Closed theorems |
  |---|---|
  | Kernel | `Smoke.count_safe` (Smoke:264), `trap_safe` (:298), `safe_of_wp` (Boot:227), `CoopCode.safe` (Coop:403), `coop_safe` (:412), `coopRoutine_safe` (CoopRoutine:66), `fork_safe` (Fork:362), `preempt_safe` (Preempt:886), `LockSched.LockCode.safe`, `lock_safe`, `lockRoutine_safe` (LockKernel:365, :401, :434) |
  | Static | `mainSpawn_safe`, `mainPing_safe`, `main_static_safe` (TaskQueueStaticClient:336, :351, :369), `main2_safe` (TaskQueueCompose:247), `main3S_safe` (TaskQueueLockStatic:341), `mainSlot_safe`, `mainBoth_safe` (LockHandle:521, :657) |
  | Scoped | `mainFork_safe` (LockScoped:1039), `mainSpawn_safe` (:1049) |

- **Each directory is self-contained.** No example outside the three directories imports a scope module.
- **Round.** Every file entered between 2026-12-09 and 12-11 (the first prototype). Every file was last changed on 12-12, by mechanical ports ("examples ported by the script", "§6.4 … at any base", "Combined/"). None was touched in the two formula-language rounds of 12-14.
- **Foundations used.**
  - Kernel uses ranks only. Its single import from the knowledge side is `Model/Ghost/Labels`, for `NoLabels`.
  - Static and Scoped use ranks, tokens and the licence.
  - Nothing in scope uses `known`, `Claims`, `Formula` or replacement.

## 2. `Kernel/` (13 files, 6,385 lines)

### 2.1 What it is

**The program.**
- A toy machine with two harts.
  - Instructions (Machine:105): li, addi, load, store, casi, beqz, j, jal, ret, swtch, rdepc, wrepc, iret, di, ei.
  - A timer trap through `tvec`.
  - The state is a heap `MCell → Nat` (:86, :102).
  - Expressions are `MExpr = boot | run h` (:286).
- It gives a `Language` instance (:301) and a `ProgramG` instance (:384). These are the only instances besides HeapLang's (`HeapLang/Basic.lean:48`).

**The specifications.**
- **The context store** (Store), one invariant of rank `b`:
  - the store itself: `store` :253;
  - its interface `storeIface` (:233), with three operations: `swtchSpec` :167, `depositSpec` :180, `withdrawSpec` :187;
  - thread code is verified by `kwp := pwp (cut b) (dec D) (storeIface…) ⊥` (:241).
- **The scheduler** (Sched): `yield_spec` :254, `release_spec` :435, `try_spec` :488, `sched_spec` :698, and the state invariant `stInv` :360 at rank 0.
- **Boot** (Boot): `boot_spec` :96, `boot_wp` :198, `safe_of_wp` :227.
- **Four closed kernels:**
  - cooperative, `CoopCode.safe`/`coop_safe`, also closed on the routine by `coopRoutine_safe`;
  - fork;
  - preemptive;
  - lock held across the switch.

**Theory exercised.**

| Area | Declarations |
|---|---|
| Judgment | `pwp`, `gwp`, `gwp_cofix`, `pwp_pcoind`, `pwp_acc`, `pwp_idem`, `iface_gwp`, `wpPre_gwp`, `wpPre_pwp`, `gwp_mask_mono` |
| Linking | `linked`, `linked_intro`, `wpPre_linked`, `pwp_link_mask_union` |
| Interfaces | `Iface.Composable`/`NotValue`/`MaskMono`, with instances written by hand at Store:265 and :274; `World.pwp_mono_domain` |
| Ranks | `fits_pwp_bot` and `fits_wpPre` (both through `fits_kwp`, Store:358); `invP_alloc`, `invP_acc`, `nspace`, `cut`, `Stratified`, `noLabelDec` |
| Heap and invariants | `exists_heap_init`, `HasRank.pointsToFrac`, `HeapG.pointsTo_split`/`combine`/`exclusive`, `WSat.bigSepL_mem_acc₂`, `HasRank.wand`/`forall` |
| Adequacy | `pwp_adequacy` |

Not used: `CallSpec`, `Call`, `Implements`, `Licence`, `Compose`, `Closure`, and anything of knowledge.

**Dependency order.**
- Machine → Rules → {Smoke, Store}
- Store → {SwtchRoutine, Sched}
- Sched → {Boot, LockSched}
- Boot → {Coop, Preempt, LockKernel}
- Coop → {CoopRoutine (which also imports SwtchRoutine), Fork}
- LockKernel also imports LockSched and SwtchRoutine.

### 2.2 What only Kernel keeps alive (checked with `git grep`)

| Declaration | Where | Survives without Kernel? |
|---|---|---|
| `pwp_link_mask_union` | `ProgramLogic/Judgment/Link.lean:380` | no |
| `wpPre_pwp` | `Judgment/Judgment.lean:610` | no |
| `HeapG.pointsTo_split`, `pointsTo_combine` | `Model/Heap/Heap.lean:121`, `:129` | no (LockSched is the user) |
| `HasRank.pointsToFrac` | `Model/Heap/HeapTower.lean:135` | no |
| `bigSepL_mem_acc₂` | `Model/Inv/WSat.lean:396` | no |
| `HasRank.wand`, `HasRank.forall` | `Model/Tower/HasRank.lean:145`, `:155` | no |
| `fits_pwp_bot` | `Level/WeakestPre.lean:160` | yes (`fits_pwp_iface` uses it at :236) |
| `gwp_cofix`, `pwp_acc`, `exists_heap_init`, `pwp_mono_domain` | — | yes (users in their own modules) |

- No theory module has Kernel as its only user.
- Kernel is the only judgment against a composable interface that is not a call specification. Three theory docstrings cite it for that: `Judgment/Compose.lean:25`, `Level/Compose.lean:21`, `Judgment/Licence.lean:238`.

### 2.3 Per file

**Kernel/Machine.lean (403 lines).** CURRENT BUT PERIPHERAL; USEFUL.
- **Shows:**
  - the instances (:301, :384);
  - `context_eq` (:344);
  - the scoped notation `↦ₘ` (:396–399).
- **Alone keeps alive:** nothing in the theory.
- **Overlap:** none.
- **Depends on:** nothing in scope.
- **Verdict:** USEFUL. It is the only evidence of the layer rules R1/R2 ("no theory file mentions HeapLang") beyond HeapLang.
- **Trim:**
  - used by nothing: `writeAll_nil` (~:161), `writeAll_cons` (:165), `stateInterp_eq` (:389), `forkPost_eq` (:392);
  - the derived `Repr` instances are unused.

**Kernel/Rules.lean (919 lines).** CURRENT BUT PERIPHERAL; USEFUL alongside Machine.
- **Shows:**
  - footprint rules: `cells` :143, `Access` :245, `Slot` :281, `step_run` :378, `step_instr_fupd` :468, `step_instr` :596, `step_instr_trap` :609;
  - the macro `exec_tac` (:628), used 24 times, all inside Rules;
  - the per-instruction rules (:706–907);
  - the pairs `pwp_bot_hstep` :662, `pwp_hstep` :671, `gwp_hstep` :681, and `step_boot` :638.
- **Alone keeps alive:** `wpPre_pwp`.
- **Overlap:** none. HeapLang has its own rules in `HeapLang/Laws.lean`.
- **Depends on:** Machine.
- **Verdict:** USEFUL.
- **Trim:**
  - The module docstring runs from :1 to :126, which is long.
  - Used by nothing (grep finds only docstring mentions): `step_li_fupd` (:698), `step_j_trap_fupd` (:898), `Access.written_ofOption` (:265).
  - Rules' own docstring (:17–20) says `pwp_bot_hstep` and `pwp_hstep` are instances of `gwp_hstep`.
    - README:372–374 states the convention that `pwp` has no rules of its own.
    - Keeping only `gwp_hstep` would mean rewriting 18 uses, so this is not a plain drop.

**Kernel/Smoke.lean (331 lines).** CURRENT BUT PERIPHERAL.
- **Shows:** `count_safe` (:264) and `trap_safe` (:298). They check the instance, the state interpretation and `exists_heap_init` end to end.
- **Alone keeps alive:** nothing in the theory.
- **Overlap:** `coop_safe` also closes a program on the machine.
- **Depends on:** Machine, Rules.
- **Verdict:**
  - USEFUL if only "a second instance" is kept (Machine, Rules and Smoke together are about 1,650 lines);
  - DROP if the kernel core is kept.
- **Trim:** `MProp` (:244) is unused.

**Kernel/Store.lean (737 lines).** CURRENT BUT PERIPHERAL; USEFUL (core).
- **Shows:**
  - A judgment stored natively in an invariant of rank `b`: `fits_kwp` :358 (by `fits_pwp_bot`), `hasRank_store` :375, `store_alloc` :388, `store_acc` :396, `slots_exchange` :411.
  - A composable interface that is not a call specification: `composable_storeIface` :274.
  - Linking: `store_wp` :562, by `pwp_link_mask_union`.
  - The switch as a parameter: `SwtchLinked` :474, `IsSwtch` :579, `swtch_linked` :588.
  - Client rules: `pwp_hsw` :643, `pwp_hdep` :652, `gwp_hsw` :671, `step_swtch_iface` :684, `step_deposit_iface` :705.
- **Alone keeps alive:**
  - the theory declarations `pwp_link_mask_union`, `pointsToFrac`, `bigSepL_mem_acc₂`, `HasRank.wand` and `HasRank.forall`;
  - it is also the only example user of `fits_pwp_bot`.
- **Overlap:** `Tokens/Closures.lean:59` and `Tokens/OneShot.lean:18` describe their slots as "the kernel's store".
- **Depends on:** Machine, Rules.
- **Verdict:** USEFUL.
- **Trim:**
  - No kernel uses the withdraw operation, which README:2036 confirms. Unused: `withdrawSpec` :187, `withdraw_linked` :517, `pwp_hwd` :661, `step_withdraw_iface` :721.
  - Also used by nothing: `kwp_mono_world` :298 and `store_wp_swtch` :625.
  - The remark at :11 ("With step-indexing …") compares with Iris; it is acceptable.

**Kernel/SwtchRoutine.lean (137 lines).** CURRENT BUT PERIPHERAL; USEFUL, MERGE.
- **Shows:** a routine of instructions that satisfies `SwtchLinked` (`routineCode` :46, `RoutineAt` :51, `routine_linked` :79).
- **Overlap:** `Modules/QueueLink`/`MailboxLink` `application_safe` show the same idea of one client with two implementations.
- **Depends on:** Machine, Rules, Store.
- **Verdict:** merge with CoopRoutine.
- **Trim:** `store_wp_routine` (:129) is unused.

**Kernel/Sched.lean (710 lines).** CURRENT BUT PERIPHERAL; USEFUL (core).
- **Shows:**
  - the memory layout and the code (:77–124);
  - payloads: `procPay` :136, `schedPay` :195;
  - `KernelCtx` :213, `yield_spec` :254;
  - the state invariant: `stInv` :360, `nspace_zero_subset_cut_one` :364;
  - `release_spec` :435, `try_spec` :488, `sched_spec` :698.
- **Depends on:** Machine, Rules, Store.
- **Nothing to trim.**

**Kernel/Boot.lean (247 lines).** CURRENT BUT PERIPHERAL; USEFUL (core).
- **Shows:** `boot_spec` :96, `boot_wp_of` :139, `boot_wp` :198, and `safe_of_wp` :227 (by `exists_heap_init` and `pwp_adequacy`).
- **Fix:** the naming lint (`lint5.txt`:8–9) flags `stateN` (:109) and `storeN` (:112): Prop-valued definitions in lowerCamelCase.

**Kernel/Coop.lean (418 lines).** CURRENT BUT PERIPHERAL; USEFUL (core).
- **Shows:**
  - the two processes, `procA_spec` :141 and `procB_spec` :261, by `pwp_pcoind`;
  - `CoopCode` :295, `CoopCode.wp` :357 and `CoopCode.safe` :403: one proof for every program that contains the code and every implemented switch;
  - `coop_safe` :412.
- **Cited by:** README:246.

**Kernel/CoopRoutine.lean (72 lines).** CURRENT BUT PERIPHERAL; MERGE with SwtchRoutine.
- **Shows:** `coopRoutine_safe` :66, with no new proof.
- **Trim:** `coopRoutineProg_not_isSwtch` (:52) is unused.

**Kernel/Fork.lean (369 lines).** CURRENT BUT PERIPHERAL; DROP.
- **Shows:** a parent creates a child by a deposit: `fork_spec` :123, `child_spec` :95, `parent_spec` :235, `fork_safe` :362.
- **Overlap:** Coop.
- **Effect of dropping:** the deposit operation of Store would have no user either.
- **Cited by:** README:246 and :2344.

**Kernel/Preempt.lean (893 lines).** CURRENT BUT PERIPHERAL; DROP.
- **Shows:**
  - the timer handler: `handlerCode` :112, `handler_spec` :208;
  - interruptible user instructions: `step_instr_user_trap` :345, `step_user` :401, the macro `uexec_tac` :464, and `step_*_user` :482–534;
  - `preempt_safe` :886.
- **Alone keeps alive:** it is the only example user of `step_instr_trap`.
- **What a reviewer loses:** the only proof of code that may be interrupted at every instruction.
- **Naming:** `procACode`, `procBCode`, `procA_spec` and `procB_spec` (:574–716) are namesakes of Coop's declarations.

**Kernel/LockSched.lean (708 lines) and Kernel/LockKernel.lean (441 lines).** CURRENT BUT PERIPHERAL; DROP.
- **Show:**
  - `lockInv` :156;
  - `acquire_spec` :198 (by `gwp_cofix`) and `release_spec` :269;
  - `curHalf` :308, which uses `pointsTo_split`/`combine`;
  - `yield_spec` :410, `try_spec` :525, `sched_spec` :695;
  - `LockCode.safe`, `lock_safe` and `lockRoutine_safe`.
- **Alone keep alive:** `HeapG.pointsTo_split` and `pointsTo_combine`. README:2036 cites them.
- **Naming:**
  - LockKernel.lean declares everything in namespace `Kernel.LockSched`.
  - LockSched redefines `releaseCode`, `yieldCode`, `tryCode`, `schedCode`, `yield_spec`, `try_spec`, `sched_spec` and `release_spec`, and LockKernel redefines `boot_spec`. These are one name for two things.
  - The lint flags `lockN` (LockKernel:282).

## 3. `Static/` (6 files, 2,976 lines)

### 3.1 What it is

**The programs.** The task queue and the spin lock of `Library/`, used as *static libraries*: one interface fixed before the program runs, whose creation call returns an instance together with a token.

**Theory exercised.**

| Area | Declarations |
|---|---|
| Call specifications | `CallSpec`, `FirstOrder`/`PersFrame`, `Iface.Sub` found by instance search, `pwp_call_sub` |
| `Judgment/Licence.lean` | `family`, `Implements.family`, `gwp_of_instance` :261, `handle` :309, `handle_intro` :329, `gwp_of_handle` :340 |
| `Judgment/Implements.lean` | `of_closed`, `union_shared`, `mono`, `pwp_link_residual_names` :402, `KeepsNames` |
| `Level/Level.lean` | `pwpAt_link_names` :115, `pwpAt_link_union_names` :142 |
| `Level/Compose.lean` | `Iface.FitsAt.callSpec_iface`, `CallSpec.FitsAt.union` |
| `Level/Licence.lean` | `CallSpec.FitsAt.family` |
| `Tokens/Table.lean` | `Implements.invFam` |
| Tokens and adequacy | `Model/Tokens/`, `HeapLang/TokensAdequacy` |

**Dependency order.**
- TaskQueueStatic → {TaskQueueStaticClient, TaskQueueCompose}.
- TaskQueueStatic, LockStatic and `Compose/TaskQueueLock` → TaskQueueLockStatic → LockHandle.

**Why the class is LEGACY** (medium-high confidence):
- Static belongs to the first prototype (12-10; `Judgment/Licence` and `Tokens/Table` date from 12-11).
- It was written against the per-instance `Library/` interfaces, plus tokens and the licence.
- Its question is how an instance created at run time can get a specification when what is stored must be fixed before the program runs. Its answer is a table fixed by the development; README:2352–2356 lists the limit of that answer.
- The current design answers the same question with invariants whose body is a code:
  - `Modules/Queue.lean`: `init` creates a queue at run time (`start`), and its handle is the invariant of a name;
  - `Modules/QueueLink.lean:71` and `Modules/MailboxLink.lean:32` link and close it (`application_safe`).

### 3.2 What only Static keeps alive (checked with `git grep`)

| Declaration or module | Survives without Static? |
|---|---|
| module `ProgramLogic/Tokens/Table.lean` (63 lines), `CallSpec.Implements.invFam` :48 | no. README:450 and :2046 cite it as a result, so **its only test goes** |
| `Licence.lean` `handle` :309, `handle_intro` :329, `gwp_of_handle` :340 | `handle` keeps only own-module users, and those are already unused |
| `CallSpec.gwp_of_instance` :261 | only by the module's own anonymous `example` (:275–280) |
| `persFrame_family` :180, `firstOrder_family` :175 | no |
| `pwp_link_residual_names` (`Implements.lean:402`) | no |
| `pwpAt_link_names`, `pwpAt_link_union_names` | own-module users only |
| `CallSpec.firstOrder_union` :239, `iface_le_of_spec` :211, `persFrame_union` :257, `persFrame_of_firstOrder` :262, `iface_le_union_right` :206 | no |
| `Iface.Sub.union` :190, `Iface.persFrame_union` :99 | no |
| `pwp_fupd` (`Judgment.lean:655`) | no |
| `pwpAt_adequacy_tokAuth_noLabels` :89, `pwpAt_adequacy_tokFree_noLabels` :77 | no (the module survives through `Tokens/Closures`) |

Example declarations kept alive only by Static (no use in their own module):
- `TaskQueue.isQueue_alloc` (`Library/TaskQueue.lean:491`);
- `persFrame_queueCalls` (:299);
- `helper2_spec_sub` (`Library/TaskQueueClient.lean:380`);
- `noop_taskWp` (`Library/TaskQueueCode.lean:155`), whose other user is Scoped.

### 3.3 Per file (all six are LEGACY)

**Static/TaskQueueStatic.lean (564 lines).** DROP, unless the owner keeps the tokens library; then this is the one Static file to keep (README:2046 cites `queueLib_implements`).
- **Shows:**
  - the library: `initCalls` :168, `queueLib` :194, `queueLibIface` :206;
  - side conditions found by instance search: `queueLib_fitsAt` :221, `firstOrder_initCalls` :239, `persFrame_queueLib` :246;
  - rules: `pwp_init` :275, `pwp_put_tok` :289, `pwp_runTask_tok` :311, `pwp_worker_tok` :360;
  - the bridge `pwp_of_queue` :381 and the handle `queueFam` :414;
  - the implementation `queueLib_implements` :505, by `Implements.invFam`;
  - linking: `queueLib_link` :533, `queueLib_closed` :547.
- **Alone keeps alive:** `Tokens/Table.lean`.
- **Overlap:** `Modules/Queue`, and `Tokens/Closures`.
- **If kept:**
  - "original" at :121 means the `Library/` client; say so;
  - the docstring (:1–163) is long.

**Static/TaskQueueStaticClient.lean (385 lines).** DROP.
- **Shows:** `spawn_spec` :123, `ping_spec` :185, `main_static_spec` :313, and three closed theorems.
- **Overlap:** `main_static_safe` has the statement of `TaskQueue.main_safe` (`lint5.txt`:73–74).
- **Text and naming:**
  - `decr/forever/helper/helper2_spec_tok` (:279–297) are unused;
  - "original" appears at :8, :307, :364;
  - `pingV` and `ping_spec` have namesakes in TaskQueueCompose.

**Static/TaskQueueCompose.lean (263 lines).** DROP.
- **Shows:**
  - two queues whose tasks call each other;
  - per instance they can be linked (`queue_link_union` :164) but not created by `init`, stated in prose only (:28–32);
  - the closed program goes through the static library: `main2_spec` :188, `main2_safe` :247.
- **Overlap:** `Modules/RelayPair.lean` is the current form of mutually referring callbacks.
- **Judgment:** the limit is a limit of per-instance `Library/` linking, not of the theory.
- **Naming:** the file uses namespace `TaskQueue` although it sits in `Static/`.
- **Trim:** `queue_link_union` and `main2_spec_cut` (:228) are unused.
- **Cited by:** `Library/TaskQueue.lean:73`, `:99`, `Library/TaskQueueClient.lean:48`, `Tokens/TokenQueueTwo.lean:6–7`.

**Static/LockStatic.lean (723 lines).** DROP.
- **Shows:**
  - a static lock over a table `Res`: `lockTok` :131, `newLockCalls` :140, `lockLib` :184;
  - rules :247–311, and `lockLib_implements` :408;
  - the section `AtHandle` (:460–718):
    - handles indexed by the protected proposition: `isLockAt` :493, and `isLockAt_handle` :565 via `CallSpec.handle`;
    - the class `InTable` :576;
    - `Table.ofLoc`/`sum`/`const` :647–659, with instances :669–713;
    - `pwp_*_at` :594–636.
- **Alone keeps alive:** `CallSpec.handle`, `handle_intro` and `gwp_of_handle`, shared with LockHandle.
- **Trim:**
  - unused: `lockLib_closed` :445, `isLockAt_congr` :527, `InTable.of_equiv` :582, `Table.inTable_const` :681, `Table.hasRank_const` :713;
  - :97–104 sketch a design that was never built ("A table of *saved* propositions would lift this …").

**Static/TaskQueueLockStatic.lean (362 lines).** DROP.
- **Shows:**
  - the table `counterTab` :118;
  - the example at :138–141: `Composable ∧ PersFrame ∧ FitsAt` of a union of two libraries, by `inferInstance`;
  - the bridge `pwp_of_counterLock` :146 and the client `main3S_spec` :177;
  - `qlLib_link` :287, by `pwpAt_link_union_names`;
  - `main3S_safe` :341.
- **Overlap:** `main3S_safe` has the statement of `main3_safe` and `main3_safe_labels` (`lint5.txt`:66–68).
- **Trim:** `client3_static` (:257) is unused.

**Static/LockHandle.lean (679 lines).** DROP.
- **Shows:**
  - `pwp_of_isLock` :134, via `pwp_link_residual_names`;
  - one client lemma obtained three ways: `crit_spec` :177, `crit_at` :201, `crit_isLock` :222, `crit_linked` :240;
  - `maker_spec` :476 and `mainSlot_safe` :521;
  - `bothTab` :543, and `mainBoth_spec` :588, which needs `Iface.composable_union` by hand;
  - `mainBoth_safe` :657.
- **Text:** the section "## What was awkward" (:82–100) lists difficulties met:
  - the instance-search order forces explicit `(γ := …)` arguments;
  - `rw` rewrites a handle's index so that it "no longer matches the rule" (:89);
  - `synthInstance.maxSize` is exceeded (:91–93).
- **Trim:** `crit_at` and `crit_linked` are unused.
- **Blind spot of the usage data:** `keepsNames_queueLib` (:151) and `newCrit_spec` (:267) are used by the anonymous `example` at :291–295, although the usage data said "nothing".

## 4. `Scoped/` (1 file, 1,060 lines)

**What it is.**
- Locks created at run time for any proposition of the library's rank, used with ordinary specifications.
- It works through the logic of scopes: `MonPred` over a preorder of scopes.

**Theory exercised.**
- `ProgramLogic/Scoped/Instance.lean`: `pwp_embed_closed` :210, `monPred_at_wpPre_liftDec_elim_frame` :75.
- `Model/Scoped/Instance.lean`: `registryMonPred`, `heapGMonPred`, `liftDec`, `monPred_at_fupd_liftDec`, `embed_pointsTo` :104.
- `HeapLang/Scoped.lean`: `liftsProgramG_heapLang` :21.
- `CallSpec.pwp_call` (`Judgment/Call.lean:62`), which has no other user.
- `pwp_coind_bot_strong` (`Judgment.lean:534`), which has no other user.

**Round and documents.**
- It entered on 12-10 (the first prototype).
- README:550 calls it "a second model of the judgment".
- 2F:561 and 2F:595 call `Model/Scoped/` a library "for instances that are created while it runs".
- 2F:523 places `Model/Scoped/` and `ProgramLogic/Scoped/` under "neither" foundation.

**What only Scoped keeps alive.** Three theory modules, 455 lines, have LockScoped as their only transitive user:
- `HeapLang/Scoped.lean` (28 lines);
- `ProgramLogic/Scoped/Instance.lean` (249 lines);
- `Model/Scoped/Instance.lean` (178 lines).

The HeapLang instance reaches `ProgramLogic/Scoped/` only through `HeapLang/Scoped.lean`, whose only importer is LockScoped. That dependence is incidental: dropping the 28-line file cuts it.

Already unused in those modules:
- `monPred_at_pwp_closed` (:195), which README:2047 cites;
- `liftsProgramG_monPred`;
- in `Model/Scoped/Instance.lean`: `tag_`, `ownD_`, `ownE_`, `pend_`, `pointsTo_`, `pointsToFrac_monPred`, `inv_liftDec`, `heapInterp_monPred`, `wsat_liftDec`.

**Scoped/LockScoped.lean.** LEGACY (medium confidence). If the owner keeps scopes as a library, the class becomes CURRENT BUT PERIPHERAL and this is the library's only example. Verdict: DROP.
- **Shows:**
  - scopes: `Scope` :59, `scopeLE` :63, `SProp` :76;
  - `knows` :103, and `not_objective_knows` :121 (knowledge is not objective);
  - `realOne` :135, `real` :141, `real_cons` :187;
  - the call specification `lockScopedCalls` :205;
  - rules :279/:294/:309;
  - clients: `twoCounters_spec` :402, `mainFork_spec` :469, `mainSpawn_spec` :552, `mainSlot_spec` :692;
  - the link `pwp_scoped_link` :996, a proof spanning :717–1030;
  - two closed theorems.
- **Overlap:** `Modules/Queue.lean` creates instances at run time; `Library/Lock.lean` covers per-instance locks.
- **Depends on:** `Library/Lock`, `Library/TaskQueueCode`.
- **Text and naming:**
  - the client sections are ordered 1 (:327), 3 (:436), 4 (:447), 2 (:560);
  - `scope_le_iff` (:97) and `real_mono` (:170) are unused;
  - `twoCounters_spec` and `mainSlot_spec` are final statements that are never closed.

## 5. If all three directories are dropped

**Theory modules left with no user (518 lines):**
- `HeapLang/Scoped.lean` (28)
- `ProgramLogic/Scoped/Instance.lean` (249)
- `Model/Scoped/Instance.lean` (178)
- `ProgramLogic/Tokens/Table.lean` (63)

`Level/Licence.lean`, `Model/Tokens/InvFam.lean` and `HeapLang/TokensAdequacy.lean` keep users through `Tokens/Closures` and `ClosuresSpec`.

**Theory declarations left with no user** (checked with `git grep`):

| Module | Declarations |
|---|---|
| `Judgment/Judgment.lean` | `pwp_fupd`, `pwp_coind_bot_strong`, `wpPre_pwp` |
| `Judgment/Link.lean` | `pwp_link_mask_union` |
| `Judgment/Call.lean` | `CallSpec.pwp_call` |
| `Judgment/CallSpec.lean` | `firstOrder_union`, `iface_le_of_spec`, `persFrame_union`, `persFrame_of_firstOrder`, `iface_le_union_right` |
| `Judgment/Iface.lean` | `Sub.union`, `persFrame_union` |
| `Judgment/Implements.lean` | `pwp_link_residual_names` |
| `Judgment/Licence.lean` | `gwp_of_handle`, `handle_intro`, `persFrame_family`, `firstOrder_family`. `handle` and `gwp_of_instance` keep only own-module users; the handle part of the file is left with no example |
| `Tokens/Table.lean` | `Implements.invFam` |
| `HeapLang/TokensAdequacy.lean` | the two `_noLabels` corollaries |
| Scoped modules | `liftsProgramG_heapLang`, `pwp_embed_closed`, `monPred_at_wpPre_liftDec_elim_frame`, `embed_pointsTo` |
| `Model/Heap/Heap.lean` | `pointsTo_split`, `pointsTo_combine` |
| `Model/Heap/HeapTower.lean` | `HasRank.pointsToFrac` |
| `Model/Inv/WSat.lean` | `bigSepL_mem_acc₂` |
| `Model/Tower/HasRank.lean` | `HasRank.wand`, `HasRank.forall` |

Keeping only own-module users: `fits_pwp_bot`, `pwpAt_link_names`, `pwpAt_link_union_names`, `pwp_mono_domain`.

**Main statements that lose their only test:**
- None of the 54 main theorems.
- Results the README lists that lose their only test:
  - `CallSpec.Implements.invFam` (README:450, :550, :2046);
  - the judgment against a composable interface that is not a call specification (README:2036);
  - the closed kernels of README:246.
- The second `Language` instance also loses its only example.

**Citations to edit if dropped:**
- 2F:579.
- README:132, :140, :143, :150, :246, :357–360, :375–377, :450, :550, :1168, :1440–1456, :1890, :1927, :1962–1971, :2030–2036, :2046–2047, :2341–2356, :2393, :2411, :2454–2456.
- RG:222, :319, :389, :589–637.
- Theory docstrings:
  - `Judgment/Compose.lean:25`
  - `Level/Compose.lean:21`
  - `Judgment/Licence.lean:50`, `:238`
  - `Tokens/Table.lean:22–24`
  - `Model/Inv/WSat.lean:391`
- Example docstrings:
  - `Library/TaskQueue.lean:73`, `:99`, `:177`, `:181`, `:303`
  - `Library/TaskQueueClient.lean:48`, `:57`, `:404`
  - `Library/TaskQueueCode.lean:106`
  - `Tokens/Closures.lean:59`
  - `Tokens/OneShot.lean:18`
  - `Tokens/TokenQueueTwo.lean:6–7`
  - `Examples/Model/Tokens/NoUniversalTable.lean:8`
- `docs/consistent-knowledge.md` cites none of these files.

## 6. Cross-cutting findings

1. Nothing in scope tests knowledge, the combination or the syntax layer.
   - Kernel tests foundation 1 and the judgment at a second language.
   - Static and Scoped test libraries, which 2F:561–563 and :595 call derived or separate.
2. Static and Scoped are two first-prototype answers to one question: run-time instances with stored specifications. `Modules/Queue.lean` is the current design's answer.
3. Closed statements that duplicate others: `main_static_safe` and `main3S_safe` (`lint5.txt`:66–68, 73–74). README:375–377 keeps them "on purpose".
4. Kernel uses one name for two things across `Kernel`, `Kernel.LockSched` and `Kernel.Preempt`, and LockKernel's namespace does not match its file name. Dropping the variants removes both problems.
5. Static's namespaces do not follow the directory: `TaskQueueStatic` (two files), `TaskQueue`, `LockStatic`, `TaskQueueLockStatic`, `LockHandle`.
6. Text a reviewer would trip over:
   - "What was awkward" (LockHandle:82–100);
   - the design sketch (LockStatic:97–104);
   - the 126-line docstring of Rules.lean;
   - "original" in TaskQueueStaticClient:8, :307, :364 and TaskQueueStatic:121.
7. The usage data's blind spot showed up once in scope: at LockHandle:291–295 an anonymous `example` uses `keepsNames_queueLib` and `newCrit_spec`.

## 7. Smallest set of examples of this scope

**Strict answer: the empty set** (high confidence). No main statement and no stated limit of the theory depends on these files. The limits stated here belong to libraries:
- `not_objective_knows` (LockScoped:121);
- the prose limit in TaskQueueCompose:28–32;
- the limit of tables, whose theorem is `Examples/Model/Tokens/NoUniversalTable.lean`, outside scope;
- "two harts and two processes" (README:2349), a restriction of the example.

**Option "second instance":** Machine, Rules (trimmed) and Smoke, about 1,550 lines, as one group.

**Option "the case study that 2F:579 cites"** (my recommendation): one group "Kernel".
- Files: Machine, Rules, Store, Sched, Boot, Coop, and a single Routine file made from SwtchRoutine and CoopRoutine.
- Size: 3,643 lines, about 3,450 after the trims.
- What it shows:
  - foundation 1 storing a judgment natively (`fits_kwp`);
  - a composable interface that is not a call specification;
  - linking (`pwp_link_mask_union`);
  - a second instance, with adequacy;
  - one client proof closed on two implementations.
- What goes: Fork, Preempt, LockSched, LockKernel and Smoke (2,742 lines).

Static and Scoped: none kept.

## 8. Worth keeping beyond the bare theory

**W1. Footprint rules and `exec_tac`** (Kernel/Rules).
- **What:** `step_instr` :596, `step_instr_trap` :609, `exec_tac` :628, the per-instruction rules :706–907, `gwp_hstep` :681.
- **Gain:**
  - a machine step becomes `iapply step_li hi …` with the cells' points-to, instead of unfolding `wpPre`, `MStep` and `exec`;
  - each instruction rule is one `exec_tac` line.
- **Used by:** every Kernel file. **Size:** 919 lines.
- **State:** needs trimming (the docstring and 3 unused lemmas).
- **Verdict:** KEEP AND TIDY if a kernel is kept; otherwise NOT WORTH KEEPING, since it fits only the toy machine.

**W2. An interface that hides a rank** (Kernel/Store).
- **What:** `storeIface` :233, `kwp` :241, `pwp_hsw` :643, `gwp_hsw` :671, `step_swtch_iface` :684, `SwtchLinked` :474.
- **Gain:**
  - thread code proves `kwp` and switches with one rule;
  - it never names the invariant `store`, its rank `b` or `fits_kwp`;
  - the switch's implementation is a parameter (`hSw`).
- **Used by:** 8 Kernel files. **Size:** 737 lines.
- **State:** clean, apart from the unused withdraw operation.
- **Verdict:** KEEP AND TIDY together with the core.

**W3. One proof closed on two implementations** (Kernel/Coop and CoopRoutine).
- **What:** `CoopCode` :295, `CoopCode.safe` :403, `coop_safe` :412, `coopRoutine_safe` :66.
- **Gain:** the kernel's proof is reused unchanged for the instruction and for the routine.
- **State:** clean.
- **Verdict:**
  - KEEP AS IT IS with the core;
  - if the kernel goes, `Modules/QueueLink.lean:71` and `Modules/MailboxLink.lean:32` (`application_safe`) show the same idea at the user's world and are the ones to keep.

**W4. Closed adequacy at a second instance** (Kernel/Smoke).
- **What:** `count_safe` :264, `trap_safe` :298, in 331 lines.
- **Verdict:** KEEP ONE OF SEVERAL: Smoke if only the instance is kept, Coop if the core is kept.

**W5. Proof-carrying call specifications with side conditions found by instance search** (Static).
- **What:**
  - TaskQueueStatic `firstOrder_initCalls` :239, `persFrame_queueLib` :246, `queueLib_fitsAt` :221;
  - the shortest demonstration is the four-line example at TaskQueueLockStatic:138–141.
- **Where it really lives:** the instances are theory (`Judgment/CallSpec.lean`, `Level/Compose.lean`), and `Library/` (TaskQueue, Lock, WithLock) already shows them. `Modules/Contracts.lean` uses `Prop` structures instead.
- **Verdict:** NOT WORTH KEEPING from Static; nothing to carry over.

**W6. Handles indexed by propositions, with table membership found by instance search** (Static/LockStatic `AtHandle`, :460–718).
- **What:** `InTable`, `Table.*` and `isLockAt`; demonstrated at LockHandle:549–554.
- **Gain:** a client names `P` and `[InTable T P]` is found, instead of giving an index and an equation.
- **State:** half-finished. LockHandle's "What was awkward" lists the problems, and 4 declarations are unused.
- **Superseded by:** codes whose reading is found by instance search (`FragmentIn`/`AlgebraIn`, `Formula.Encoded`), with no table fixed in advance.
- **Verdict:** NOT WORTH KEEPING.

**W7. Closed multi-module programs over static libraries.**
- **What:** `main3S_safe`, `main_static_safe`, `main2_safe`, `mainBoth_safe`.
- **State:** they duplicate other closed statements.
- **Superseded by:** `Modules/QueueLink`/`MailboxLink` `application_safe`.
- **Verdict:** NOT WORTH KEEPING.

**W8. Ordinary specifications for run-time instances through scopes** (Scoped/LockScoped).
- **What:** `pwp_*_scoped` :279–309 and `pwp_scoped_link` :996.
- **Cost:** a second model of the judgment (455 theory lines) and a linking proof of about 300 lines.
- **Verdict:** NOT WORTH KEEPING (medium confidence). `Modules/Queue.lean` creates instances at run time in the current design.

**W9. Interruptible instructions** (Kernel/Preempt).
- **What:** `step_user` :401, `uexec_tac` :464, `handler_spec` :208.
- **Verdict:** NOT WORTH KEEPING unless the owner wants the preemptive kernel.

**In short:** drop Static and Scoped with nothing to carry over. Their usability ideas already live in the theory or in `Library/`, or `Modules/` and `Formula/` do them better. From Kernel, the pieces worth a reviewer's time are W2 and W3, with W1 supporting them.

## 9. Questions for the owner

1. **Kernel.** Which option:
   - keep the core case study that 2F:579 cites (about 3,450 lines after trims);
   - keep only a second instance (about 1,550 lines);
   - or drop it all (6,385 lines)?

   Fork, Preempt, LockSched and LockKernel (2,411 lines) go in every option.
2. **Tokens, tables and the licence's handles: are they part of the current design?**
   - If not, drop:
     - all of Static/;
     - `Tokens/Table.lean`;
     - the handle part of `Judgment/Licence.lean`;
     - the two `_noLabels` corollaries;
     - `Implements.invFam` from README:450, :550 and :2046.
   - If yes, keep `TaskQueueStatic.lean`, and perhaps `TaskQueueStaticClient.lean`. The lane that covers `Tokens/` should agree.
3. **The logic of scopes: keep it as a library, or drop it?** Dropping removes LockScoped (1,060 lines) and the three theory modules (455 lines). It also removes HeapLang's dependence on `ProgramLogic/Scoped/` (README:143).
4. **"Two routes kept on purpose" (README:375–377).** With Static gone, `main_static_safe` and `main3S_safe` go too. Is one route enough?
5. **The prose limit about two mutually calling queues** (TaskQueueCompose:28–32). Keep it as a remark in `Library/TaskQueue.lean`, or drop it?

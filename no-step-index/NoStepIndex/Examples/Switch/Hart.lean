/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Fixpoint.Reflection

/-! # One hart at the process/scheduler interface

The Rocq file `HartSafety.v` of the xv6 switch proof of concept (`docs/xv6-switch-poc.md`): a
transition system of one hart, a process and a scheduler, with a lower machine and an upper
machine whose interrupts need authorization; the weakest precondition is safety of every finite
execution prefix (`lowSafe`, `highSafe`; `FiniteBad` is the inductive predicate of a finite bad
prefix). There is no bound on prefix lengths, no fairness and no termination assumption: a
scheduler may scan forever and the environment may wake a sleeping process.

* *Prepared states.* On a state authorized for the hart, the upper and lower weakest
  preconditions agree (`hart_wp_prepared`): every upper bad prefix projects to a lower one and
  every lower one lifts. Unprepared, they differ (`unprepared_service_fails`).
* *Detection.* The healthy scheduler exposes a broken process, even one that parks a faulty
  continuation while falling asleep (`parked_fault_can_be_exposed`: sleep, an environmental wake,
  dispatch, fault), and a zombie or a runnable healthy process exposes a broken scheduler.
* *The code-level role operators.* `processTest Y` (the process codes safe against every
  scheduler code in `Y`) is the relational operator `passes` of §1.2; `schedulerTest X` adds to
  `passes` a fixed zombie arm, so it sends unions to intersections except the empty one.
* *Theorem 1 for two roles* (note 3, §2.5). `anchored_code_pair`: the pair `(goodProc, goodSched)`
  is anchored for `cross processTest schedulerTest` above `(∅, {schedulerService})`, by
  `process_code_fold` and `scheduler_code_fold` (internal compatibility) and the detection lemmas
  (sufficiency). `code_pair_unique` is then `Anchored.pair_unique`. The anchor matters:
  `vacuous_code_pair` (every process, no scheduler) is another exact pair, not above the anchor,
  and it is the one that the greatest fixed point of the composed role operators selects
  (`gfpPair_code`, `gfpPair_code_ne`).

| Rocq (`HartSafety.v`) | Lean |
|---|---|
| `hart`, `pc`, `slot`, `sched_pc`, `phase` | `Hart`, `Pc`, `Slot`, `SchedPc`, `Phase` |
| `Run`, `Scan` | `run`, `scan` |
| `ordinary`, `interrupt`, `low_step` | `Ordinary`, `Interrupt`, `LowStep` |
| `high_state`, `upper`, `high_step` | `HighState`, `HighState.mk`, `HighStep` |
| `finite_bad`, `low_bad`, `high_bad` | `FiniteBad`, `lowBad`, `highBad` |
| `low_safe`, `high_safe` | `lowSafe`, `highSafe` |
| `ordinary_available`, `low_not_stuck`, `high_not_stuck` | same names |
| `project_step`, `lift_step`, `project_prefix`, `lift_prefix` | same names |
| `hart_wp_prepared` | `hart_wp_prepared` |
| `prepared_timer_yields`, `healthy`, `healthy_step`, `healthy_safe` | same names (`Healthy`) |
| `repeated_service_safe`, `unprepared_service_fails` | same names |
| `parked_fault_can_be_exposed` | `parked_fault_can_be_exposed` |
| `bad_scheduler_exposed_on_yield`, `bad_process_exposed_on_dispatch` | same names |
| `sleeping_cannot_dispatch`, `zombie_cannot_dispatch` | same names |
| `good_proc`, `good_sched` | `goodProc`, `goodSched` |
| `process_test`, `scheduler_test` | `processTest`, `schedulerTest` |
| `clean_scheduler_detects_process` | `clean_scheduler_detects_process` |
| `zombie_detects_scheduler`, `runnable_service_detects_scheduler` | same names |
| `ready_service_safe`, `sleeping_service_safe`, `zombie_payload_safe` | same names |
| `process_code_fold`, `scheduler_code_fold` | same names, as set equalities |
| `unique_above_scheduler_anchor` | `anchored_code_pair` and `code_pair_unique` |
| `vacuous_code_pair` | `vacuous_code_pair`; with `gfpPair_code`, `gfpPair_code_ne` |

Naming: sets of states or codes, and the role operators, are lowerCamelCase (`lowSafe`,
`goodProc`, `processTest`); inductive relations are UpperCamelCase. -/

@[expose] public section

namespace NoStepIndex
namespace Switch

open Lattice

/-! ## The machine -/

/-- The two hart identifiers. -/
inductive Hart
  | /-- The first hart. -/ hart0
  | /-- The second hart. -/ hart1

/-- The process code points. -/
inductive Pc
  | /-- The healthy service loop. -/ service
  | /-- Parks a faulty continuation while falling asleep. -/ parkFault
  | /-- Faults when executed. -/ fault

/-- The parked process record of the scheduler's slot. -/
inductive Slot
  | /-- A runnable process at the given code point. -/ runnable (k : Pc)
  | /-- A sleeping process at the given code point. -/ sleeping (k : Pc)
  | /-- A zombie: no process code point. -/ zombie

/-- The scheduler code points. -/
inductive SchedPc
  | /-- The healthy scheduler. -/ schedulerService
  | /-- Faults when it receives control. -/ schedulerFault

/-- The control state of the hart: a running process with the parked scheduler, a running
scheduler with the parked process, or a trap. -/
inductive Phase
  | /-- The process runs at `k`; the scheduler is parked at `scheduler`. -/
    startProc (k : Pc) (scheduler : SchedPc)
  | /-- The scheduler runs at `scheduler`; the process is parked in `saved`. -/
    startSched (scheduler : SchedPc) (saved : Slot)
  | /-- The hart has trapped. -/
    trapped

/-- A process running against the healthy scheduler. -/
abbrev run (k : Pc) : Phase := .startProc k .schedulerService

/-- The healthy scheduler scanning its slot. -/
abbrev scan (saved : Slot) : Phase := .startSched .schedulerService saved

/-- The ordinary instructions. Every park restores precisely the parked scheduler's code point,
and a dispatch restores the code point of the runnable record. -/
inductive Ordinary : Phase → Phase → Prop
  | /-- The service does private work. -/
    work (sc : SchedPc) : Ordinary (.startProc .service sc) (.startProc .service sc)
  | /-- The service yields. -/
    yield (sc : SchedPc) : Ordinary (.startProc .service sc) (.startSched sc (.runnable .service))
  | /-- The service sleeps. -/
    sleep (sc : SchedPc) : Ordinary (.startProc .service sc) (.startSched sc (.sleeping .service))
  | /-- The service exits. -/
    exit (sc : SchedPc) : Ordinary (.startProc .service sc) (.startSched sc .zombie)
  | /-- `parkFault` falls asleep, parking a faulty continuation. -/
    suspendFault (sc : SchedPc) :
      Ordinary (.startProc .parkFault sc) (.startSched sc (.sleeping .fault))
  | /-- `fault` traps. -/
    executeFault (sc : SchedPc) : Ordinary (.startProc .fault sc) .trapped
  | /-- The healthy scheduler scans again. -/
    scanAgain (saved : Slot) :
      Ordinary (.startSched .schedulerService saved) (.startSched .schedulerService saved)
  | /-- The healthy scheduler dispatches a runnable process. -/
    dispatch (k : Pc) :
      Ordinary (.startSched .schedulerService (.runnable k)) (.startProc k .schedulerService)
  | /-- The broken scheduler traps. -/
    brokenScheduler (saved : Slot) : Ordinary (.startSched .schedulerFault saved) .trapped

/-- The interrupts: a tick, a timer yield through the same slot, and an environmental wake that
preserves the saved code point. -/
inductive Interrupt : Phase → Phase → Prop
  | /-- A tick leaves control unchanged. -/
    tick (s : Phase) : s ≠ .trapped → Interrupt s s
  | /-- The timer makes the service yield. -/
    timerYield (sc : SchedPc) :
      Interrupt (.startProc .service sc) (.startSched sc (.runnable .service))
  | /-- The environment wakes a sleeping process. -/
    wake (sc : SchedPc) (k : Pc) :
      Interrupt (.startSched sc (.sleeping k)) (.startSched sc (.runnable k))

/-- The lower machine: ordinary instructions and interrupts. -/
inductive LowStep : Phase → Phase → Prop
  | /-- An ordinary instruction. -/
    ord {s t : Phase} : Ordinary s t → LowStep s t
  | /-- An interrupt. -/
    irq {s t : Phase} : Interrupt s t → LowStep s t

/-- The upper machine state: the control state, the harts authorized to take interrupts, and an
audit counter of the interrupts. -/
structure HighState where
  /-- The control state. -/
  control : Phase
  /-- The harts authorized to take interrupts. -/
  authorized : Hart → Prop
  /-- The number of interrupts taken. -/
  irqCount : Nat

/-- The upper machine on hart `h`: an interrupt needs authorization for `h` and increments the
counter; an unauthorized interrupt is a fault of this instrumented machine. -/
inductive HighStep (h : Hart) : HighState → HighState → Prop
  | /-- An ordinary instruction. -/
    ord {s t : Phase} {perm : Hart → Prop} {n : Nat} :
      Ordinary s t → HighStep h ⟨s, perm, n⟩ ⟨t, perm, n⟩
  | /-- An authorized interrupt. -/
    irq {s t : Phase} {perm : Hart → Prop} {n : Nat} :
      Interrupt s t → perm h → HighStep h ⟨s, perm, n⟩ ⟨t, perm, n + 1⟩
  | /-- An unauthorized interrupt traps. -/
    irqFault {s t : Phase} {perm : Hart → Prop} {n : Nat} :
      Interrupt s t → ¬ perm h → HighStep h ⟨s, perm, n⟩ ⟨.trapped, perm, n⟩

/-- A finite bad prefix: a bad state is reachable in finitely many steps. -/
inductive FiniteBad {S : Type _} (step : S → S → Prop) (bad : S → Prop) : S → Prop
  | /-- The state is bad. -/
    here {s : S} : bad s → FiniteBad step bad s
  | /-- A step leads to a state with a finite bad prefix. -/
    after {s t : S} : step s t → FiniteBad step bad t → FiniteBad step bad s

/-- A finite bad prefix of a smaller transition relation is one of a larger one. -/
theorem FiniteBad.mono {S : Type _} {a b : S → S → Prop} {bad : S → Prop}
    (hab : ∀ s t, a s t → b s t) {s : S} (h : FiniteBad a bad s) : FiniteBad b bad s := by
  induction h with
  | here hs => exact .here hs
  | after hst _ ih => exact .after (hab _ _ hst) ih

/-- The bad lower states: the trap. -/
def lowBad : Phase → Prop := fun s => s = .trapped

/-- The bad upper states: the trap. -/
def highBad : HighState → Prop := fun x => lowBad x.control

/-- The lower weakest precondition: no finite execution prefix traps. -/
def lowSafe : Phase → Prop := fun s => ¬ FiniteBad LowStep lowBad s

/-- The upper weakest precondition on hart `h`: no finite execution prefix traps. -/
def highSafe (h : Hart) : HighState → Prop := fun x => ¬ FiniteBad (HighStep h) highBad x

/-- Every state but the trap has an ordinary instruction. -/
theorem ordinary_available {s : Phase} (hs : s ≠ .trapped) : ∃ t, Ordinary s t := by
  cases s with
  | startProc k sc => cases k <;> exact ⟨_, by constructor⟩
  | startSched sc saved =>
    cases sc
    · exact ⟨_, .scanAgain saved⟩
    · exact ⟨_, .brokenScheduler saved⟩
  | trapped => exact absurd rfl hs

/-- The lower machine is stuck only at the trap. -/
theorem low_not_stuck {s : Phase} (hs : s ≠ .trapped) : ∃ t, LowStep s t :=
  (ordinary_available hs).elim fun t ht => ⟨t, .ord ht⟩

/-- The upper machine is stuck only at the trap. -/
theorem high_not_stuck (h : Hart) {x : HighState} (hx : x.control ≠ .trapped) :
    ∃ y, HighStep h x y :=
  (ordinary_available hx).elim fun t ht => ⟨⟨t, x.authorized, x.irqCount⟩, .ord ht⟩

/-! ## Prepared states -/

/-- An upper step from an authorized state is a lower step and keeps the authorization. -/
theorem project_step {h : Hart} {x y : HighState} (hst : HighStep h x y) (ha : x.authorized h) :
    LowStep x.control y.control ∧ y.authorized h := by
  cases hst with
  | ord ho => exact ⟨.ord ho, ha⟩
  | irq hi _ => exact ⟨.irq hi, ha⟩
  | irqFault _ hn => exact absurd ha hn

/-- A lower step lifts to an upper step from an authorized state, keeping the authorization. -/
theorem lift_step (h : Hart) {x : HighState} {t : Phase} (hst : LowStep x.control t)
    (ha : x.authorized h) : ∃ y, HighStep h x y ∧ y.control = t ∧ y.authorized h := by
  obtain ⟨s, a, n⟩ := x
  cases hst with
  | ord ho => exact ⟨⟨t, a, n⟩, .ord ho, rfl, ha⟩
  | irq hi => exact ⟨⟨t, a, n + 1⟩, .irq hi ha, rfl, ha⟩

/-- An upper bad prefix from an authorized state projects to a lower bad prefix. -/
theorem project_prefix {h : Hart} {x : HighState} (hb : FiniteBad (HighStep h) highBad x) :
    x.authorized h → FiniteBad LowStep lowBad x.control := by
  induction hb with
  | here hb => exact fun _ => .here hb
  | after hst _ ih =>
    exact fun ha => .after (project_step hst ha).1 (ih (project_step hst ha).2)

/-- A lower bad prefix lifts to an upper bad prefix from every authorized state above it. -/
theorem lift_prefix (h : Hart) {s : Phase} (hb : FiniteBad LowStep lowBad s) :
    ∀ x : HighState, x.control = s → x.authorized h → FiniteBad (HighStep h) highBad x := by
  induction hb with
  | here hb => exact fun x hx _ => .here (show lowBad x.control from hx ▸ hb)
  | after hst _ ih =>
    intro x hx ha
    obtain ⟨y, hxy, hy, hya⟩ := lift_step h (hx ▸ hst) ha
    exact .after hxy (ih y hy hya)

/-- On a prepared (authorized) state, the upper and lower weakest preconditions agree. -/
theorem hart_wp_prepared {h : Hart} {x : HighState} (ha : x.authorized h) :
    highSafe h x ↔ lowSafe x.control :=
  ⟨fun hs hb => hs (lift_prefix h hb x rfl ha), fun hs hb => hs (project_prefix hb ha)⟩

/-- A prepared timer interrupt yields. -/
theorem prepared_timer_yields {h : Hart} (sc : SchedPc) {perm : Hart → Prop} (n : Nat)
    (hp : perm h) :
    HighStep h ⟨.startProc .service sc, perm, n⟩
      ⟨.startSched sc (.runnable .service), perm, n + 1⟩ :=
  .irq (.timerYield sc) hp

/-! ## Healthy states and detection -/

/-- The healthy states: the service against the healthy scheduler, and the healthy scheduler
with a healthy or zombie record. -/
inductive Healthy : Phase → Prop
  | /-- The service runs. -/ run : Healthy (run .service)
  | /-- The service is runnable. -/ ready : Healthy (scan (.runnable .service))
  | /-- The service sleeps. -/ sleep : Healthy (scan (.sleeping .service))
  | /-- A zombie is parked. -/ zombie : Healthy (scan .zombie)

/-- The healthy states are closed under the lower steps. -/
theorem healthy_step {s t : Phase} (hs : Healthy s) (hst : LowStep s t) : Healthy t := by
  cases hs <;> rcases hst with h | h <;> cases h <;> constructor

/-- The healthy states are safe. -/
theorem healthy_safe {s : Phase} (hs : Healthy s) : lowSafe s := by
  intro hb
  induction hb with
  | here hb => cases hb; cases hs
  | after hst _ ih => exact ih (healthy_step hs hst)

/-- The service against the healthy scheduler is safe. -/
theorem repeated_service_safe : lowSafe (run .service) := healthy_safe .run

/-- The domain restriction of `hart_wp_prepared` is material: unprepared, the service faults on
the first interrupt. -/
theorem unprepared_service_fails (h : Hart) (n : Nat) :
    ¬ highSafe h ⟨run .service, fun _ => False, n⟩ :=
  fun hs => hs (.after (.irqFault (.tick _ fun e => Phase.noConfusion e) id) (.here rfl))

/-- `parkFault` is unsafe: it sleeps with a faulty continuation, the environment wakes it, the
healthy scheduler dispatches it, and it faults. -/
theorem parked_fault_can_be_exposed : ¬ lowSafe (run .parkFault) :=
  fun hs => hs (.after (.ord (.suspendFault _)) (.after (.irq (.wake _ _))
    (.after (.ord (.dispatch _)) (.after (.ord (.executeFault _)) (.here rfl)))))

/-- The broken scheduler is exposed by a yield of the service. -/
theorem bad_scheduler_exposed_on_yield : ¬ lowSafe (.startProc .service .schedulerFault) :=
  fun hs => hs (.after (.ord (.yield _)) (.after (.ord (.brokenScheduler _)) (.here rfl)))

/-- A runnable faulty process is exposed by a dispatch. -/
theorem bad_process_exposed_on_dispatch : ¬ lowSafe (scan (.runnable .fault)) :=
  fun hs => hs (.after (.ord (.dispatch _)) (.after (.ord (.executeFault _)) (.here rfl)))

/-- A sleeping process is never dispatched. -/
theorem sleeping_cannot_dispatch (k k' : Pc) : ¬ LowStep (scan (.sleeping k)) (run k') := by
  intro h
  rcases h with h | h <;> cases h

/-- A zombie is never dispatched. -/
theorem zombie_cannot_dispatch (k : Pc) : ¬ LowStep (scan .zombie) (run k) := by
  intro h
  rcases h with h | h <;> cases h

/-! ## The code-level role operators -/

/-- The healthy process code. -/
def goodProc : Pc → Prop := fun k => k = .service

/-- The healthy scheduler code. -/
def goodSched : SchedPc → Prop := fun sc => sc = .schedulerService

/-- The process codes safe against every scheduler code of `Y`: the relational operator of §1.2. -/
def processTest : (SchedPc → Prop) → Pc → Prop := passes fun k sc => lowSafe (.startProc k sc)

/-- The scheduler codes safe with a zombie, and with every process code of `X` parked runnable
or sleeping: the relational operator of §1.2 together with a fixed zombie arm. -/
def schedulerTest (X : Pc → Prop) : SchedPc → Prop := fun sc =>
  lowSafe (.startSched sc .zombie) ∧
    passes (fun sc k => lowSafe (.startSched sc (.runnable k)) ∧
      lowSafe (.startSched sc (.sleeping k))) X sc

/-- The process role operator is antitone. -/
theorem antitone_processTest : Antitone processTest := antitone_passes _

/-- The scheduler role operator is antitone. -/
theorem antitone_schedulerTest : Antitone schedulerTest :=
  fun _ _ h _ hsc => ⟨hsc.1, antitone_passes _ h _ hsc.2⟩

/-- The healthy scheduler detects every unhealthy process. -/
theorem clean_scheduler_detects_process (k : Pc) : lowSafe (run k) ↔ goodProc k := by
  cases k
  · exact ⟨fun _ => rfl, fun _ => repeated_service_safe⟩
  · exact ⟨fun h => absurd h parked_fault_can_be_exposed, fun h => Pc.noConfusion h⟩
  · exact ⟨fun h => absurd (.after (.ord (.executeFault _)) (.here rfl)) h,
      fun h => Pc.noConfusion h⟩

/-- A zombie detects every unhealthy scheduler. -/
theorem zombie_detects_scheduler (sc : SchedPc) :
    lowSafe (.startSched sc .zombie) ↔ goodSched sc := by
  cases sc
  · exact ⟨fun _ => rfl, fun _ => healthy_safe .zombie⟩
  · exact ⟨fun h => absurd (.after (.ord (.brokenScheduler _)) (.here rfl)) h,
      fun h => SchedPc.noConfusion h⟩

/-- A runnable service detects every unhealthy scheduler. -/
theorem runnable_service_detects_scheduler (sc : SchedPc) :
    lowSafe (.startSched sc (.runnable .service)) ↔ goodSched sc := by
  cases sc
  · exact ⟨fun _ => rfl, fun _ => healthy_safe .ready⟩
  · exact ⟨fun h => absurd (.after (.ord (.brokenScheduler _)) (.here rfl)) h,
      fun h => SchedPc.noConfusion h⟩

/-- The healthy scheduler with a runnable service is safe. -/
theorem ready_service_safe : lowSafe (scan (.runnable .service)) := healthy_safe .ready

/-- The healthy scheduler with a sleeping service is safe. -/
theorem sleeping_service_safe : lowSafe (scan (.sleeping .service)) := healthy_safe .sleep

/-- The healthy scheduler with a zombie is safe. -/
theorem zombie_payload_safe : lowSafe (scan .zombie) := healthy_safe .zombie

/-- Internal compatibility and sufficiency in the process role: the process codes safe against
the healthy scheduler are the healthy ones. -/
theorem process_code_fold : processTest goodSched = goodProc :=
  funext fun k => propext ⟨fun h => (clean_scheduler_detects_process k).1 (h _ rfl),
    fun h sc hsc => by cases h; cases hsc; exact repeated_service_safe⟩

/-- Internal compatibility in the scheduler role: the scheduler codes safe with a zombie and the
healthy process are the healthy ones. -/
theorem scheduler_code_fold : schedulerTest goodProc = goodSched :=
  funext fun sc => propext ⟨fun h => (zombie_detects_scheduler sc).1 h.1, fun h => by
    cases h
    exact ⟨zombie_payload_safe, fun k hk => by cases hk; exact ⟨ready_service_safe,
      sleeping_service_safe⟩⟩⟩

/-- Theorem 1 for two roles at the code level: the healthy pair is anchored above the healthy
scheduler (and no process). -/
theorem anchored_code_pair :
    Anchored (cross processTest schedulerTest) ((fun _ => False), (· = .schedulerService))
      (goodProc, goodSched) where
  admissible := ⟨fun _ h => h.elim, fun _ h => h⟩
  compatible := ⟨ge_of_eq process_code_fold, ge_of_eq scheduler_code_fold⟩
  sufficient := ⟨fun k h => (clean_scheduler_detects_process k).1 (h _ rfl),
    fun sc h => (zombie_detects_scheduler sc).1 h.1⟩

/-- Every exact code pair whose scheduler class contains the healthy scheduler is the healthy
pair (Rocq's `unique_above_scheduler_anchor`): `Anchored.pair_unique` of `anchored_code_pair`. -/
theorem code_pair_unique (X : Pc → Prop) (Y : SchedPc → Prop) (hX : X = processTest Y)
    (hY : Y = schedulerTest X) (h : Y .schedulerService) : X = goodProc ∧ Y = goodSched :=
  anchored_code_pair.pair_unique antitone_processTest antitone_schedulerTest hX hY
    (fun _ h => h.elim) (fun _ e => e ▸ h)

/-- A second exact code pair, every process and no scheduler, which is not above the anchor. -/
theorem vacuous_code_pair :
    ((fun _ => True, fun _ => False) : (Pc → Prop) × (SchedPc → Prop)) =
        cross processTest schedulerTest (fun _ => True, fun _ => False) ∧
      ¬ (· = SchedPc.schedulerService) ≤ fun _ => False := by
  refine ⟨eq_cross_iff.2 ⟨?_, ?_⟩, fun h => h _ rfl⟩
  · exact funext fun _ => propext ⟨fun _ _ h => h.elim, fun _ => trivial⟩
  · refine funext fun sc => propext ⟨False.elim, fun ⟨hz, h⟩ => ?_⟩
    cases (zombie_detects_scheduler sc).1 hz
    exact bad_process_exposed_on_dispatch (h .fault trivial).1

/-- The greatest fixed point of the composed role operators selects the vacuous pair. -/
theorem gfpPair_code :
    gfpPair processTest schedulerTest = ((fun _ => True), (fun _ => False)) := by
  have h := eq_cross_iff.1 vacuous_code_pair.1
  have htop : (gfp fun x => processTest (schedulerTest x)) = fun _ => True :=
    le_antisymm (fun _ _ => trivial)
      (le_gfp_of_eq (show processTest (schedulerTest _) = _ by rw [← h.2, ← h.1]))
  refine Prod.ext htop ?_
  change schedulerTest (gfp fun x => processTest (schedulerTest x)) = _
  rw [htop, ← h.2]

/-- The greatest fixed point of the composed role operators is not the intended pair. -/
theorem gfpPair_code_ne : gfpPair processTest schedulerTest ≠ (goodProc, goodSched) := by
  rw [gfpPair_code]
  intro h
  have e : (fun _ : Pc => True) = goodProc := congrArg Prod.fst h
  exact Pc.noConfusion ((congrFun e .fault).mp trivial)

end Switch
end NoStepIndex

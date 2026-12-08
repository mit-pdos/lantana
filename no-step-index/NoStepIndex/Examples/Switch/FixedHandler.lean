/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Examples.Switch.Hart

/-! # A fixed installed handler: the boundary of the positive result

The Rocq file `FixedHandler.v` of the xv6 switch proof of concept (`docs/xv6-switch-poc.md`). The
machine is the one of `Hart.lean` with its interrupts replaced by an installed handler policy:
`ticksOnly` only ticks, `mayWake` may also wake a sleeping process. The policy belongs to the
upper world; the saved code point, the healthy scheduler peer and the whole lower packet are
fixed.

*Descent along a projection (note 3, §2.6).* Over the one fixed lower packet, the upper worlds are
the two policies, and the projection that forgets the installed handler sends both to the same
point. A predicate on the upper worlds is representable on the lower carrier iff it is constant on
this fibre. The resumption wand of the program that parks a faulty continuation
(`fixedHandlerWand`) is not: it holds with the ticking handler, where the continuation stays
asleep, and fails with the waking one, where it is woken, dispatched and faults
(`fixed_handler_separates`). Hence it is the lift of no lower predicate
(`fixed_handler_not_representable`), although both worlds have real scheduler peers. In
`Instance.lean` the opposite happens because every lower test is realized upstairs by a fresh
certificate (the realization hypothesis of `test_reflection`); an installed handler cannot be
replaced by a test frame, so here that hypothesis fails.

*The positive side.* A fixed waking handler realizes exactly the lower transitions
(`fixed_waker_steps`), so its weakest precondition is the lower one at every control state
(`fixed_waker_wp`): realization by a fixed physical service instead of a fresh certificate.

| Rocq (`FixedHandler.v`) | Lean |
|---|---|
| `policy`, `installed_step`, `installed_wp` | `Policy`, `InstalledStep`, `installedWp` |
| `fixed_waker_steps` | `fixed_waker_steps` |
| `map_bad` | `FiniteBad.mono` (`Hart.lean`) |
| `fixed_waker_wp` | `fixed_waker_wp` (a set equality) |
| `dormant`, `dormant_closed`, `dormant_safe` | `Dormant`, `dormant_closed`, `dormant_safe` |
| `waking_exposes_residual` | `waking_exposes_residual` |
| `fixed_handler_wand`, `peers_inhabited` | `fixedHandlerWand`, `peers_inhabited` |
| `fixed_handler_separates` | `fixed_handler_separates` |
| `fixed_handler_not_representable` | `fixed_handler_not_representable` |

Deviation: `fixed_handler_not_representable` is stated as "not a preimage along the projection
`Policy → Unit`" (for every lower predicate `Q`), which is the Rocq statement `¬ ∃ Q, ∀ m, … ↔ Q`
in the vocabulary of §2.6. -/

@[expose] public section

namespace NoStepIndex
namespace Switch

open Lattice

/-- The installed interrupt handler policy, part of the forgotten upper world. -/
inductive Policy
  | /-- The handler only ticks. -/ ticksOnly
  | /-- The handler may also wake a sleeping process. -/ mayWake

/-- The machine with an installed handler policy: ordinary instructions, ticks, and wakes when
the policy allows them. -/
inductive InstalledStep (m : Policy) : Phase → Phase → Prop
  | /-- An ordinary instruction. -/
    ord {s t : Phase} : Ordinary s t → InstalledStep m s t
  | /-- A tick. -/
    tick {s : Phase} : s ≠ .trapped → InstalledStep m s s
  | /-- A wake, when the policy allows it. -/
    wake (sc : SchedPc) (k : Pc) :
      m = .mayWake → InstalledStep m (.startSched sc (.sleeping k)) (.startSched sc (.runnable k))

/-- The weakest precondition with an installed handler: no finite execution prefix traps. -/
def installedWp (m : Policy) : Phase → Prop := fun s => ¬ FiniteBad (InstalledStep m) lowBad s

/-- The waking handler realizes exactly the lower transitions; a timer yield is an ordinary
yield. -/
theorem fixed_waker_steps {s t : Phase} : InstalledStep .mayWake s t ↔ LowStep s t := by
  constructor
  · intro h
    cases h with
    | ord ho => exact .ord ho
    | tick hs => exact .irq (.tick _ hs)
    | wake sc k _ => exact .irq (.wake sc k)
  · intro h
    cases h with
    | ord ho => exact .ord ho
    | irq hi =>
      cases hi with
      | tick _ hs => exact .tick hs
      | timerYield sc => exact .ord (.yield sc)
      | wake sc k => exact .wake sc k rfl

/-- The weakest precondition with the waking handler is the lower one. -/
theorem fixed_waker_wp : installedWp .mayWake = lowSafe :=
  funext fun _ => propext ⟨fun h hb => h (hb.mono fun _ _ => fixed_waker_steps.2),
    fun h hb => h (hb.mono fun _ _ => fixed_waker_steps.1)⟩

/-- The states of `parkFault` before and after it falls asleep with a faulty continuation. -/
inductive Dormant : Phase → Prop
  | /-- Before falling asleep. -/ beforeSleeping : Dormant (run .parkFault)
  | /-- Asleep, with the faulty continuation parked. -/
    afterSleeping : Dormant (scan (.sleeping .fault))

/-- With the ticking handler, the dormant states are closed under the steps. -/
theorem dormant_closed {s t : Phase} (hs : Dormant s) (hst : InstalledStep .ticksOnly s t) :
    Dormant t := by
  cases hst with
  | ord ho => cases hs <;> cases ho <;> constructor
  | tick _ => exact hs
  | wake _ _ h => cases h

/-- With the ticking handler, the dormant states are safe. -/
theorem dormant_safe {s : Phase} (hs : Dormant s) : installedWp .ticksOnly s := by
  intro hb
  induction hb with
  | here hb => cases hb; cases hs
  | after hst _ ih => exact ih (dormant_closed hs hst)

/-- With the waking handler, `parkFault` faults: it sleeps, is woken, dispatched, and faults. -/
theorem waking_exposes_residual : ¬ installedWp .mayWake (run .parkFault) :=
  fun h => h (.after (.ord (.suspendFault _)) (.after (.wake _ _ rfl)
    (.after (.ord (.dispatch _)) (.after (.ord (.executeFault _)) (.here rfl)))))

/-- The resumption wand of `parkFault` with the installed handler `m`, against the healthy
scheduler on either hart. -/
def fixedHandlerWand : Policy → Prop := fun m =>
  ∀ (_ : Hart) (sc : SchedPc), sc = .schedulerService → installedWp m (.startProc .parkFault sc)

/-- Both worlds have an admissible scheduler peer on each hart. -/
theorem peers_inhabited (_ : Hart) : ∃ sc : SchedPc, sc = .schedulerService := ⟨_, rfl⟩

/-- The wand holds with the ticking handler and fails with the waking one. -/
theorem fixed_handler_separates : fixedHandlerWand .ticksOnly ∧ ¬ fixedHandlerWand .mayWake :=
  ⟨fun _ _ e => by subst e; exact dormant_safe .beforeSleeping,
    fun h => waking_exposes_residual (h .hart0 _ rfl)⟩

/-- The wand is not constant on the fibre of the projection that forgets the installed handler,
so no predicate on the unchanged lower packet represents it (§2.6). -/
theorem fixed_handler_not_representable (Q : Unit → Prop) :
    fixedHandlerWand ≠ preimage (fun _ => ()) Q := fun h =>
  fixed_handler_separates.2
    ((congrFun h .mayWake).mpr ((congrFun h .ticksOnly).mp fixed_handler_separates.1))

end Switch
end NoStepIndex

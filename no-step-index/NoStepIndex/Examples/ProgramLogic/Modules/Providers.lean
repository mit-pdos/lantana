import NoStepIndex.Examples.ProgramLogic.Modules.Registration
import NoStepIndex.Examples.ProgramLogic.Modules.PumpBody
import NoStepIndex.Examples.ProgramLogic.Modules.CounterBody
import NoStepIndex.Examples.ProgramLogic.Modules.AdapterBody

/-! # Three providers by registration

The pump, the counter and the adapter, each made a task by one use of the registration rule
(`NoStepIndex/Examples/ProgramLogic/Modules/Registration.lean`) with the proof of its body
(`NoStepIndex/Examples/ProgramLogic/Modules/PumpBody.lean`,
`NoStepIndex/Examples/ProgramLogic/Modules/CounterBody.lean`,
`NoStepIndex/Examples/ProgramLogic/Modules/AdapterBody.lean`). The author of a provider sees the
contracts, the rule and the body; not the representation of the queue, nor the knowledge by which it
admits callbacks. Each provider picks from the instance that registration gives what its body uses.

| Statement | Resource `D` | The body uses | Here |
|---|---|---|---|
| `Pump` | `□ H q` | `Poll` | `registerPump` |
| `Counter` | `□ H q ∗ ∃ n, x ↦ #n` | `Send`, and `D` admits the counter again | `registerCounter` |
| `Adapter` | `x ↦ f ∗ T f a` | `Call`, and the task `T f a` embeds | `registerAdapter` | -/

noncomputable section

namespace NoStepIndex
namespace Modules
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]
  {H : Handle PROP} {T : Task PROP} {put run : Val}

/-- **The pump by registration**: its body polls the queue twice. -/
theorem registerPump (r : Registration H T put run) : Pump H T run where
  ready q := by
    apply r.register _ _ _ _ (twice_beta run q)
    intro Nm K reg S d J U send poll call embed self
    exact twiceBody_wp poll q

/-- **The counter by registration**: its body puts the counter back by the hypothesis that `D`
admits it again. -/
theorem registerCounter (r : Registration H T put run) : Counter H T put where
  ready q x := by
    apply r.register _ _ _ _ (repeatInc_beta put q x)
    intro Nm K reg S d J U send poll call embed self
    exact repeatIncBody_wp send q x self

/-- **The adapter by registration**: its body calls the task that it wraps, embedded at the
instance. -/
theorem registerAdapter (r : Registration H T put run) : Adapter T where
  wrap x f a := by
    apply r.register _ _ _ _ (through_beta x a)
    intro Nm K reg S d J U send poll call embed self
    exact (sep_mono_right (embed f a)).trans (throughBody_wp call x f a)

end Modules
end NoStepIndex

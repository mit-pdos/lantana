import NoStepIndex.Examples.ProgramLogic.Modules.BatchBody
import NoStepIndex.Examples.ProgramLogic.Modules.Registration
import NoStepIndex.Examples.ProgramLogic.Modules.Facade

/-! # A registered callback that uses the jobs

The callback `batch put run` of `NoStepIndex/Examples/ProgramLogic/Modules/BatchBody.lean` made a
task by registration (`NoStepIndex/Examples/ProgramLogic/Modules/Registration.lean`). Its body is a
client of the facade `Jobs` (`NoStepIndex/Examples/ProgramLogic/Modules/Facade.lean`), so the proof
must give the facade *inside* the instance that registration gives, where the queue accepts the
tasks `U` and not `T`. It does so with the providers already made, at `T`: the tasks embed
(`T ≤ U`), and `Send` is contravariant in its tasks (`importSend`), so the queue at the instance
accepts the tasks `T`, and `packageJobs`, the theorem of the facade, gives `Jobs` there. No provider
is made again at `U`.

| Statement | Here |
|---|---|
| `Send` at the tasks `U` is `Send` at any `T` that embeds into `U` | `importSend` |
| `batch put run` on `q` is a task, from `□ H q` | `registerBatch` |

The author sees the contracts, the rule, the facade and the body; no representation of the
queue, no knowledge. -/

noncomputable section

namespace NoStepIndex
namespace Modules
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]
  {W : Wp PROP} {H : Handle PROP} {T U : Task PROP} {put run : Val}

omit [BIAffine PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)] in
/-- **`Send` is contravariant in its tasks**: a queue that accepts the tasks `U` accepts every
task `T` that embeds into `U`. -/
theorem importSend (send : Send W H U put) (embed : ∀ f a, T f a ⊢ U f a) :
    Send W H T put where
  send q f a Φ := (sep_mono_right (sep_mono_left (embed f a))).trans (send.send q f a Φ)

/-- **`batch` by registration.** Its body uses the facade, given at the instance by
`packageJobs` from the queue's `Send` there, made to accept `T`, and the providers at `T`. -/
theorem registerBatch (r : Registration H T put run)
    (pump : Pump H T run) (counter : Counter H T put) (adapter : Adapter T) (q : Val) :
    □ H q ⊢ T (batch put run) q := by
  apply r.register _ _ _ _ (batch_beta put run q)
  intro Nm K reg S d J U send poll call embed self
  exact batchBody_wp (packageJobs (importSend send embed) pump counter adapter) q

end Modules
end NoStepIndex

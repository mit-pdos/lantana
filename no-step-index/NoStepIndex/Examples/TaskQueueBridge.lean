import NoStepIndex.Examples.TaskQueueClient

/-! # Client lemmas of the task queue against a static interface

The client lemmas of `Examples/TaskQueueClient.lean` are stated against every interface that
contains the interface `queueIface r q` of the one queue `q` (`forever_spec_sub`,
`helper2_spec_sub`). This file checks that they carry over, with no new proof, to a *static*
interface: any interface `J'` that contains the interface of the family of queues
`CallSpec.family tok (queueCalls r)` over a persistent token `tok : Val → QProp I U` and frames
persistent propositions (`Iface.PersFrame`), given the token `tok q` of the queue. The client lemma
is taken at the interface `queueIface r q ∪ J'`, which contains the queue's interface, and the
bridge `CallSpec.gwp_of_instance` turns it into the judgment against `J'`: under the token, the
queue's interface is contained in the family, and the token enters every step, every forked
thread and every task handed to `put` (`persFrame_queueCalls`). The token is a variable: no ghost
registry is used, and `J'` need not be composable. -/

noncomputable section

namespace NoStepIndex
namespace TaskQueue
open Iris Iris.BI Iris.ProofMode ORA
open Iris.HeapLang (Val)

variable {I : Type} [Rank I] {U : Type → Type} [InvGS I QBase U] {r : I} {q : Val}
  {tok : Val → QProp I U} [∀ q, Persistent (tok q)] {J' : QIface I U} [J'.PersFrame]
  [Iface.Sub (CallSpec.family tok (queueCalls r)).iface J']

/-- The self-putting task against a static interface of a family of queues, given the token of
its queue: `forever_spec_sub` at the interface `queueIface r q ∪ J'`, then
`CallSpec.gwp_of_instance`. -/
theorem forever_spec_family : tok q ⊢ taskWp r J' foreverV q :=
  (sep_emp.2.trans (sep_mono_right (forever_spec_sub (J := queueIface r q ∪ J')))).trans
    CallSpec.gwp_of_instance

/-- The task that runs two other tasks, one of them under an evaluation context, against a
static interface of a family of queues, given the token of its queue: `helper2_spec_sub` at the
interface `queueIface r q ∪ J'`, then `CallSpec.gwp_of_instance`. -/
theorem helper2_spec_family : tok q ⊢ taskWp r J' helper2V q :=
  (sep_emp.2.trans (sep_mono_right (helper2_spec_sub (J := queueIface r q ∪ J')))).trans
    CallSpec.gwp_of_instance

end TaskQueue
end NoStepIndex

end

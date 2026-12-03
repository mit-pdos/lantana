import BudgetTree
import Lantana.HeapLang.Examples.TicketLock
import Lantana.HeapLang.Examples.Queue
import Lantana.HeapLang.Examples.TaskQueueClient
import Lantana.HeapLang.Examples.HandoffClient
import Lantana.HeapLang.Examples.Nondet

/-! What `nat%` costs: the time of one evaluation of `bodySteps f`, for functions of the examples
and for a synthetic body of a given number of nodes. -/

open Lean Meta Elab Term Command Lantana.HeapLang Lantana.HeapLang.Examples

namespace Proto

/-- A body of `n` nodes, nested `n` deep. -/
def chain : Nat → Exp
  | 0 => hl(#())
  | n + 1 => .fst (chain n)

/-- Prints the value of a closed natural number term and the time `nat%` takes to compute it. -/
elab "#size_time " t:term : command => liftTermElabM do
  let e ← instantiateMVars (← elabTerm t (some (mkConst ``Nat)))
  let t0 ← IO.monoNanosNow
  let n ← evalNatTerm e
  let t1 ← IO.monoNanosNow
  logInfo m!"{t} = {n}, {(t1 - t0) / 1000} µs"

#size_time bodySteps Flag.set
#size_time bodySteps Flag.wait
#size_time bodySteps FlagClient.writer
#size_time bodySteps tree
#size_time bodySteps TicketLock.acquire
#size_time bodySteps Queue.enqueue
#size_time bodySteps Queue.dequeue
#size_time bodySteps Nondet.nest
#size_time bodySteps TaskQueueClient.main
#size_time bodySteps HandoffClient.main
#size_time bodyCalls HandoffClient.main
#size_time size (chain 100)
#size_time size (chain 1000)
#size_time size (chain 10000)

end Proto

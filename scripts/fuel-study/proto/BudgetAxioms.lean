import Budget
import BudgetFlag
import BudgetLoop
import BudgetObl
import BudgetMach
import BudgetTree
import BudgetApply

/-! The axioms the `Budget` prototypes depend on. -/

#print axioms Proto.Wait.layer_lt_level
#print axioms Proto.Wait.level_lt_layer
#print axioms Proto.Depth.lt_above
#print axioms Proto.Cost.rep_le
#print axioms Proto.Budget.pay
#print axioms Proto.Fund.call
#print axioms Proto.Fund.lower
#print axioms Proto.Fund.loop
#print axioms Proto.Fund.pass
#print axioms Proto.Fund.wait
#print axioms Proto.Fund.fairWait
#print axioms Proto.Budget.two
#print axioms Proto.Budget.ofLevels
#print axioms Proto.Budget.enter
#print axioms Proto.Budget.callee
#print axioms Proto.GasBelow.take
#print axioms Proto.GasBelow.next
#print axioms Proto.GasBelow.adopt
#print axioms Proto.GasBelow.forward
#print axioms Proto.Budget.jump
#print axioms Proto.Budget.callLoopWait
#print axioms Proto.Clock.tick
#print axioms Proto.set_thread_spec
#print axioms Proto.wait_spec
#print axioms Proto.writer_spec
#print axioms Proto.reader_spec
#print axioms Proto.pre
#print axioms Proto.countdown_spec
#print axioms Proto.init_thread_spec
#print axioms Proto.initSet_spec
#print axioms Proto.tree_spec
#print axioms Proto.grow_spec
#print axioms Proto.twice_spec
#print axioms Proto.wpHartAt_jump_unit
#print axioms Proto.wpHartAt_jump_variant
#print axioms Proto.wpHartAt_wait
#print axioms Proto.wpHartAt_jump_clock
#print axioms Proto.wpHartAt_loop_enter

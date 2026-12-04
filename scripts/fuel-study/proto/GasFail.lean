import BudgetTree

/-! What the gas refuses: a step into code whose size is not known.  The step into the recursive
call of `tree` leaves more code than there was, so the gas gives no unit for it.  The example
checks the message; its hypothesis `stop` ends it at the refused step. -/

noncomputable section
namespace Proto

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language Ordinals
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]
set_option linter.unusedSectionVars false

/--
error: the code that is left has the size 36, which is not below 21: a spec has to pay for it
-/
#guard_msgs in
example (w : Layer) (i : ThreadId) (G : OblIds) (lc : Fuel) (C : List ECtxItem) (n : Int)
    (hn : ¬ n ≤ 0) (stop : False) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&tree) #n) ∗ thCarriers i G ∗
          Budget G w (treeDepth 1) }}}
        hl(v(&tree) #n) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thCarriers i G }}} := by
  iintro %Φ !> ⟨HT, HG, HB⟩ HΦ
  imod Budget.gas G w (D := treeDepth 1) (d := treeDepth 0)
    (Depth.nat_lt (Nat.lt_succ_self 1)) $$ HB with ⟨HGas, HB⟩
  unfold tree
  gas_step HT HB HGas
  lwp_expr_simp
  rw [← tree.eq_1]
  gas_step HT HB HGas
  rw [decide_eq_false hn]
  gas_step HT HB HGas
  gas_step HT HB HGas
  -- the step into the first recursive call
  unfold tree
  gas_step HT HB HGas
  -- the example ends at the refused step
  exact stop.elim

end Specs
end Proto

import BudgetTree

/-! What the gas refuses.  The step into the recursive call of `tree` leaves more code than there
was, so the gas gives no unit for it.  The first example checks the message; its hypothesis
`stop` ends it at the refused step.  The last two compare code whose size is not a numeral. -/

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

/-- Code with a function that is a variable has a size that is not a numeral.  The check then
compares the sizes with the function's size left as it is, and refuses code that is not
smaller. -/
example (f : Val) :
    ((size hl(v(&f) #()) : Nat) : Measure) < ((size hl(v(&f) #(); v(&f) #()) : Nat) : Measure) := by
  size_lt

/--
error: the size of the code is not known: a spec has to pay for it
  size hl(v(&f) #(); v(&f) #())
-/
#guard_msgs in
example (f : Val) :
    ((size hl(v(&f) #(); v(&f) #()) : Nat) : Measure) < ((size hl(v(&f) #()) : Nat) : Measure) := by
  size_lt

/-- `λ x, x + 1`. -/
def inc : Val := hl_val(λ x, x + #1)

/-- `λ g, g 1`: the rest of `let g := inc in g 1` when `inc` is a value. -/
def letInc : Val := hl_val(λ g, g #1)

-- A function that is bound to a variable is counted where it is applied and not where it is
-- bound: the step that binds it leaves code that is not smaller.
/--
error: the code that is left has the size 2, which is not below 2: a spec has to pay for it
-/
#guard_msgs in
example :
    ((size hl(v(&inc) #1) : Nat) : Measure) < ((size hl(v(&letInc) v(&inc)) : Nat) : Measure) := by
  size_lt

end Proto

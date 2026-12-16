import BudgetFlag

/-! A recursion whose variant is in its depth.  `tree n` calls itself twice, so no pass of a loop
pays for it; each call takes the unit of a lower depth, and `tree n` has the depth `n + 1`.
`grow` chooses `n` with `chooseNat`, so its depth is above `ℵ`. -/

noncomputable section
namespace Proto

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language Ordinals
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- `rec tree n := if n ≤ 0 then () else (tree (n - 1); tree (n - 1))`. -/
def tree : Val := hl_val(rec tree n := if n ≤ #0 then #() else (tree (n - #1); tree (n - #1)))

/-- `λ _, let n := chooseNat (); tree n`. -/
def grow : Val := hl_val(λ _, let n := chooseNat(); v(&tree) n)

/-- The depth of `tree n`. -/
abbrev treeDepth (n : Nat) : Measure := ((n + 1 : Nat) : Measure)

/-- The depth of `grow`: it calls `tree n` for every `n`, and all their depths are below `ℵ`. -/
abbrev growDepth : Measure := Depth.above [ℵ]

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]
set_option linter.unusedSectionVars false

/-- `tree n` at the depth `n + 1`: each of its two calls takes the unit in hand, which is the
unit of the depth `n`. -/
theorem tree_spec (w : Layer) (i : ThreadId) (G : OblIds) (m : Nat) :
    ∀ (lc : Fuel) (C : List ECtxItem) (n : Int), n.toNat = m →
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&tree) #n) ∗ thCarriers i G ∗
          Budget G w (treeDepth m) }}}
        hl(v(&tree) #n) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thCarriers i G }}} := by
  induction m with
  | zero =>
    intro lc C n hn
    iintro %Φ !> ⟨HT, HG, HB⟩ HΦ
    imod Budget.gas G w (D := treeDepth 0) (d := ((0 : Nat) : Measure))
      (Depth.nat_lt Nat.zero_lt_one) $$ HB with ⟨HGas, HB⟩
    unfold tree
    gas_step HT HB HGas
    lwp_expr_simp
    gas_step HT HB HGas
    rw [decide_eq_true (by omega : n ≤ 0)]
    gas_step HT HB HGas with Hlc : lc
    iapply lwp_value'
    iapply HΦ
    iframe
  | succ m IH =>
    intro lc C n hn
    iintro %Φ !> ⟨HT, HG, HB⟩ HΦ
    imod Budget.gas G w (D := treeDepth (m + 1)) (d := treeDepth m)
      (Depth.nat_lt (Nat.lt_succ_self (m + 1))) $$ HB with ⟨HGas, HB⟩
    unfold tree
    gas_step HT HB HGas
    lwp_expr_simp
    rw [← tree.eq_1]
    gas_step HT HB HGas
    rw [decide_eq_false (by omega : ¬ n ≤ 0)]
    gas_step HT HB HGas
    gas_step HT HB HGas
    lwp_bind hl(v(&tree) #((n - 1 : Int))) HT
    -- the first call takes the unit in hand
    iapply IH 0 _ (n - 1) (by omega) $$ [HT HG HB]
    · iframe
    iintro ⟨HT, -, HG⟩
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    gas_next HT HB HGas
    gas_step HT HB HGas
    gas_step HT HB HGas
    lwp_expr_simp
    gas_step HT HB HGas
    -- the second call takes the next one
    iapply IH lc C (n - 1) (by omega) $$ [HT HG HB] HΦ
    iframe

/-- `grow` at a depth above `ℵ`: the depth of `tree n` is below `ℵ` for every `n`. -/
theorem grow_spec (w : Layer) (lc : Fuel) (i : ThreadId) (G : OblIds) (C : List ECtxItem)
    (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ i) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&grow) #()) ∗ thCarriers i G ∗ Budget G w growDepth }}}
        hl(v(&grow) #()) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thCarriers i G }}} := by
  iintro %Φ !> ⟨HT, HG, HB⟩ HΦ
  imod Budget.enter G w [ℵ] $$ HB with ⟨HGas, HB⟩
  unfold grow
  gas_step HT HB HGas
  lwp_expr_simp
  lwp_bind Exp.chooseNat HT
  imod Budget.step G w _ $$ HB with HF1
  iapply lwp_chooseNat (o := 0) (G := G) (R := ∅) hi $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %n ⟨HT, ⟨-, HG, -⟩⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_next HT HB HGas
  gas_step HT HB HGas
  gas_step HT HB HGas
  lwp_expr_simp
  -- the unit in hand is a unit of the depth of `tree n`, which is below `ℵ`
  imod Budget.mono G w (d' := treeDepth n) (d := Depth.sum [ℵ])
    (Depth.le_trans (Depth.le_of_lt (Depth.nat_lt_large (n + 1))) (Depth.le_sum (by simp)))
    $$ HB with HB
  iapply tree_spec w i G n lc C n (Int.toNat_natCast n) $$ [HT HG HB] HΦ
  iframe

end Specs
end Proto

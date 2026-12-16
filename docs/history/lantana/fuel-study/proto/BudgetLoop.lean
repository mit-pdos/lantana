import BudgetFlag

/-! A loop against `Budget`.  The unit pays the gas of one pass times `ℵ` at the account's own
layer, the loop starts at the rank of its variant, and each step down of the variant pays one
pass.  The depth does not grow with the loop. -/

noncomputable section
namespace Proto

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language Ordinals
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- `rec loop n := if n ≤ 0 then () else loop (n - 1)`. -/
def countdown : Val := hl_val(rec loop n := if n ≤ #0 then #() else loop (n - #1))

/-- The depth of `countdown`: it calls nothing but itself. -/
abbrev countdownDepth : Measure := Depth.above []

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]
set_option linter.unusedSectionVars false

/-- The loop at the rank `m` of its variant, with one pass in hand. -/
theorem countdown_loop (w : Layer) (lc : Fuel) (i : ThreadId) (G : OblIds) (C : List ECtxItem)
    (m : Nat) : ∀ n : Int, n.toNat = m →
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&countdown) #n) ∗ thCarriers i G ∗
          Fund G w ((Cost.gas (Depth.sum [])).measure * ⟪Nat.lt_wfRel.wf, m⟫) ∗
          Fund G w (Cost.gas (Depth.sum [])).measure }}}
        hl(v(&countdown) #n) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thCarriers i G }}} := by
  induction m with
  | zero =>
    intro n hn
    iintro %Φ !> ⟨HT, HG, -, HF⟩ HΦ
    icases (Fund.gas G w _).1 $$ HF with ⟨HGas, HB⟩
    unfold countdown
    gas_step HT HB HGas
    lwp_expr_simp
    gas_step HT HB HGas
    rw [decide_eq_true (by omega : n ≤ 0)]
    gas_step HT HB HGas with Hlc : lc
    iapply lwp_value'
    iapply HΦ
    iframe
  | succ m IH =>
    intro n hn
    iintro %Φ !> ⟨HT, HG, HV, HF⟩ HΦ
    icases (Fund.gas G w _).1 $$ HF with ⟨HGas, HB⟩
    unfold countdown
    gas_step HT HB HGas
    lwp_expr_simp
    rw [← countdown.eq_1]
    gas_step HT HB HGas
    rw [decide_eq_false (by omega : ¬ n ≤ 0)]
    gas_step HT HB HGas
    gas_step HT HB HGas
    -- the variant goes down: one more pass
    imod Fund.pass G w Nat.lt_wfRel.wf (Nat.lt_succ_self m) _ $$ HV with ⟨HV, HF'⟩
    iapply IH (n - 1) (by omega) $$ [HT HG HV HF'] HΦ
    iframe

/-- The loop at any wait level: the statement names neither the variant nor a count. -/
theorem countdown_spec (w : Layer) (lc : Fuel) (i : ThreadId) (G : OblIds) (C : List ECtxItem)
    (n : Int) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&countdown) #n) ∗ thCarriers i G ∗
          Budget G w countdownDepth }}}
        hl(v(&countdown) #n) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thCarriers i G }}} := by
  iintro %Φ !> ⟨HT, HG, HF⟩ HΦ
  imod Budget.enterLoop G w [] $$ HF with HF
  imod Fund.loop G w Nat.lt_wfRel.wf n.toNat _ $$ HF with ⟨HV, HF⟩
  iapply countdown_loop w lc i G C n.toNat n rfl $$ [HT HG HV HF] HΦ
  iframe

end Specs
end Proto

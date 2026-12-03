import BudgetFlag

/-! A loop against `Budget`.  The unit pays `b * ℵ` at the account's own layer, the loop starts at
the rank of its variant, and each step down of the variant pays one pass. -/

noncomputable section
namespace Proto

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language Ordinals
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- `rec loop n := if n ≤ 0 then () else loop (n - 1)`. -/
def countdown : Val := hl_val(rec loop n := if n ≤ #0 then #() else loop (n - #1))

example : (nat% bodySteps countdown) = 5 := rfl

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]
variable {κ : Layer}
set_option linter.unusedSectionVars false

/-- At the entry of a loop, the unit becomes the cost `Cost.loop (.steps n)`. -/
theorem Budget.payLoop (G : OblIds) (c : Class κ) (n : Nat) :
    Budget (GF := GF) G c ⊢ |==> Fund G c ((n : Measure) * ℵ) :=
  Budget.pay G c (.loop (.steps n))

/-- The loop at the rank `m` of its variant, with one pass in hand. -/
theorem countdown_loop (c : Class κ) (lc : Fuel) (i : ThreadId) (G : OblIds) (C : List ECtxItem)
    (m : Nat) : ∀ n : Int, n.toNat = m →
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&countdown) #n) ∗ thCarriers i G ∗
          Fund G c (((nat% bodySteps countdown : Nat) : Measure) * ⟪Nat.lt_wfRel.wf, m⟫) ∗
          Fund G c ((nat% bodySteps countdown : Nat) : Measure) }}}
        hl(v(&countdown) #n) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thCarriers i G }}} := by
  induction m with
  | zero =>
    intro n hn
    iintro %Φ !> ⟨HT, HG, -, HF⟩ HΦ
    ihave HF := Fund.steps G c _ $$ HF
    unfold countdown
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_step HT HG HF
    rw [decide_eq_true (by omega : n ≤ 0)]
    lwp_step HT HG HF with Hlc : lc
    iapply lwp_value'
    iapply HΦ
    iframe
  | succ m IH =>
    intro n hn
    iintro %Φ !> ⟨HT, HG, HV, HF⟩ HΦ
    ihave HF := Fund.steps G c _ $$ HF
    unfold countdown
    lwp_step HT HG HF
    lwp_expr_simp
    rw [← countdown.eq_1]
    lwp_step HT HG HF
    rw [decide_eq_false (by omega : ¬ n ≤ 0)]
    lwp_step HT HG HF
    lwp_step HT HG HF
    -- the variant goes down: one more pass
    imod Fund.pass G c Nat.lt_wfRel.wf (Nat.lt_succ_self m) _ $$ HV with ⟨HV, HF'⟩
    iapply IH (n - 1) (by omega) $$ [HT HG HV HF'] HΦ
    iframe

/-- The loop at any class: the statement names neither the variant nor a count. -/
theorem countdown_spec (c : Class κ) (lc : Fuel) (i : ThreadId) (G : OblIds) (C : List ECtxItem)
    (n : Int) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&countdown) #n) ∗ thCarriers i G ∗ Budget G c }}}
        hl(v(&countdown) #n) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thCarriers i G }}} := by
  iintro %Φ !> ⟨HT, HG, HF⟩ HΦ
  imod Budget.payLoop G c (nat% bodySteps countdown) $$ HF with HF
  imod Fund.loop G c Nat.lt_wfRel.wf n.toNat _ $$ HF with ⟨HV, HF⟩
  iapply countdown_loop c lc i G C n.toNat n rfl $$ [HT HG HV HF] HΦ
  iframe

end Specs
end Proto

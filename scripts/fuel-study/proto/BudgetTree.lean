import BudgetFlag

/-! A depth that is not a natural number.  `tree n` calls itself twice, so no loop variant pays
for it; each call takes one unit of a lower class, and `tree n` has the depth `n`.  `grow` chooses
`n` with `chooseNat`, so its depth is infinite. -/

noncomputable section
namespace Proto

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language Ordinals
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- `rec tree n := if n ≤ 0 then () else (tree (n - 1); tree (n - 1))`. -/
def tree : Val := hl_val(rec tree n := if n ≤ #0 then #() else (tree (n - #1); tree (n - #1)))

/-- `λ _, let n := chooseNat (); tree n`. -/
def grow : Val := hl_val(λ _, let n := chooseNat(); v(&tree) n)

example : (nat% bodySteps tree) = 9 := rfl
example : (nat% bodyCalls tree) = 2 := rfl
example : (nat% bodySteps grow) = 5 := rfl
example : (nat% bodyCalls grow) = 1 := rfl

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]
variable {κ : Layer}
set_option linter.unusedSectionVars false

/-- `tree n` at the depth `n`: each of its two calls takes one unit of the depth below. -/
theorem tree_spec (hκ : ω ≤ κ) (w : Layer) (i : ThreadId) (G : OblIds) (m : Nat) :
    ∀ (lc : Fuel) (C : List ECtxItem) (n : Int), n.toNat = m →
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&tree) #n) ∗ thCarriers i G ∗
          Budget G (Class.ofNat hκ w m) }}}
        hl(v(&tree) #n) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thCarriers i G }}} := by
  induction m with
  | zero =>
    intro lc C n hn
    iintro %Φ !> ⟨HT, HG, HB⟩ HΦ
    imod Budget.enter G _ (nat% bodySteps tree) (nat% bodyCalls tree) $$ HB with ⟨HF, -⟩
    unfold tree
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_step HT HG HF
    rw [decide_eq_true (by omega : n ≤ 0)]
    lwp_step HT HG HF with Hlc : lc
    iapply lwp_value'
    iapply HΦ
    iframe
  | succ m IH =>
    intro lc C n hn
    iintro %Φ !> ⟨HT, HG, HB⟩ HΦ
    imod Budget.enter G _ (nat% bodySteps tree) (nat% bodyCalls tree) $$ HB with ⟨HF, Hcalls⟩
    unfold tree
    lwp_step HT HG HF
    lwp_expr_simp
    rw [← tree.eq_1]
    lwp_step HT HG HF
    rw [decide_eq_false (by omega : ¬ n ≤ 0)]
    lwp_step HT HG HF
    lwp_step HT HG HF
    lwp_bind hl(v(&tree) #((n - 1 : Int))) HT
    -- the first call: one unit of the depth below
    imod Fund.callNat G _ (Class.ofNat_lt hκ w (Nat.lt_succ_self m)) 1 $$ Hcalls with ⟨Hcalls, HB₁⟩
    iapply IH 0 _ (n - 1) (by omega) $$ [HT HG HB₁]
    · iframe
    iintro ⟨HT, -, HG⟩
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_step HT HG HF
    -- the second call: one more
    imod Fund.callNat G _ (Class.ofNat_lt hκ w (Nat.lt_succ_self m)) 0 $$ Hcalls with ⟨-, HB₂⟩
    iapply IH lc C (n - 1) (by omega) $$ [HT HG HB₂] HΦ
    iframe

/-- `grow` at any class of an infinite depth: the depth of `tree n` is below it for every `n`. -/
theorem grow_spec (c : Class κ) (hc : ω ≤ c.depth) (lc : Fuel) (i : ThreadId) (G : OblIds)
    (C : List ECtxItem) (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ i) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&grow) #()) ∗ thCarriers i G ∗ Budget G c }}}
        hl(v(&grow) #()) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thCarriers i G }}} := by
  iintro %Φ !> ⟨HT, HG, HB⟩ HΦ
  imod Budget.enter G c (nat% bodySteps grow) (nat% bodyCalls grow) $$ HB with ⟨HF, Hcalls⟩
  unfold grow
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind Exp.chooseNat HT
  icases Obl.fuels_succ G _ $$ HF with ⟨HF, HF1⟩
  iapply lwp_chooseNat (o := 0) (G := G) (R := ∅) hi $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %n ⟨HT, ⟨-, HG, -⟩⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  imod Fund.callNat G c (Class.ofNat_lt_of_omega_le hc n) 0 $$ Hcalls with ⟨-, HB⟩
  iapply tree_spec _ c.wait i G n lc C n (Int.toNat_natCast n) $$ [HT HG HB] HΦ
  iframe

/-- A class of the depth `ω`, in a development whose depths are below `ω + 1`. -/
def growClass : Class (Ordinal.succ ω) := ⟨0, ω, Ordinal.lt_succ ω⟩

example (lc : Fuel) (i : ThreadId) (G : OblIds) (C : List ECtxItem)
    (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ i) :=
  grow_spec (GF := GF) growClass Ordinal.le_rfl lc i G C hi

end Specs
end Proto

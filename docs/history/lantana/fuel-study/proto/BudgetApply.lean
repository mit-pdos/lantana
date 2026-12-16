import BudgetFlag

/-! A function that calls a function it is given.  The callee is a variable, so its depth is a
parameter of the spec and the size of the code is not a numeral: the size check compares the
sizes with the callee's size left as it is. -/

noncomputable section
namespace Proto

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language Ordinals
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- `λ f, (f (); f ())`. -/
def twice : Val := hl_val(λ f, (f #(); f #()))

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]
set_option linter.unusedSectionVars false

/-- The function `f` runs on one unit of the depth `d`, at the wait level `w`. -/
def runsAt (w : Layer) (d : Measure) (f : Val) : IProp GF :=
  iprop(∀ (lc : Fuel) (i : ThreadId) (G : OblIds) (C : List ECtxItem),
    l{{{ threadExpr i C hl(v(&f) #()) ∗ thCarriers i G ∗ Budget G w d }}}
        hl(v(&f) #()) @ i
      l{{{ (rv : Val), RET rv; threadExpr i C hl(&rv) ∗ £ₒ lc ∗ thCarriers i G }}})

instance runsAt_persistent (w : Layer) (d : Measure) (f : Val) :
    Persistent (runsAt (GF := GF) w d f) := by
  unfold runsAt; infer_instance

/-- `twice f` for any function `f` of any depth `d`: its depth is the one above `d`. -/
theorem twice_spec (w : Layer) (d : Measure) (f : Val) (lc : Fuel) (i : ThreadId) (G : OblIds)
    (C : List ECtxItem) :
    runsAt w d f ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&twice) v(&f)) ∗ thCarriers i G ∗
          Budget G w (Depth.above [d]) }}}
        hl(v(&twice) v(&f)) @ i
      l{{{ (rv : Val), RET rv; threadExpr i C hl(&rv) ∗ £ₒ lc ∗ thCarriers i G }}} := by
  iintro #Hf %Φ !> ⟨HT, HG, HB⟩ HΦ
  imod Budget.enter G w [d] $$ HB with ⟨HGas, HB⟩
  unfold twice
  gas_step HT HB HGas
  lwp_expr_simp
  lwp_bind hl(v(&f) #()) HT
  -- the first call takes the unit in hand
  imod Budget.callee G w (d := d) (by simp) $$ HB with HB
  unfold runsAt
  iapply Hf $$ %(0 : Fuel) %i %G %_ [HT HG HB]
  · iframe
  iintro %rv ⟨HT, -, HG⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_next HT HB HGas
  gas_step HT HB HGas
  gas_step HT HB HGas
  lwp_expr_simp
  -- the second call takes the next one
  imod Budget.callee G w (d := d) (by simp) $$ HB with HB
  iapply Hf $$ %lc %i %G %C [HT HG HB] HΦ
  iframe

end Specs
end Proto

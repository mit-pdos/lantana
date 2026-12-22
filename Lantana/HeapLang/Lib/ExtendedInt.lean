/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Printing

/-! # Integers extended with `±∞`

The integers extended with `-∞` and `+∞` (`ExtInt`), their representation as HeapLang values (a
tag `0`, `1`, `2` paired with `()` or the integer), the strict order `LtRel`, and the program `lt`
that compares two representations. Its specification `lt_spec` takes fuel from the bill of the
calling thread for the at most `18` pure steps of the comparison and returns whether `LtRel`
holds.

## Main statements
`ExtInt`, `ExtInt.intoVal`, `ExtInt.LtRel`, `lt`, `lt_spec` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.ExtendedInt
open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana Lantana.Model Lantana.HeapLangNotation
open scoped Lantana.HeapLang.Sig Lantana.Measure

/-! ## The extended integers -/

/-- Integers extended with `±∞`. -/
inductive ExtInt where
  | negInf
  | fin (z : Int)
  | posInf
deriving DecidableEq, Inhabited, Repr

/-- An integer is a finite extended integer. -/
instance : Coe Int ExtInt := ⟨ExtInt.fin⟩

/-- `-∞`. -/
scoped notation "-∞" => ExtInt.negInf
/-- `+∞`. -/
scoped notation "+∞" => ExtInt.posInf

namespace ExtInt

/-- The representation as a value: a tag, and the integer for a finite one. -/
abbrev intoVal : ExtInt → Val
  | negInf => hl_val((#0, #()))
  | fin z => hl_val((#1, #z))
  | posInf => hl_val((#2, #()))

/-- The strict order. -/
def LtRel : ExtInt → ExtInt → Prop
  | negInf, negInf => False
  | negInf, _ => True
  | fin _, negInf => False
  | fin a, fin b => a < b
  | fin _, posInf => True
  | posInf, _ => False

/-- The strict order is decided by cases. -/
instance ltRel_decidable : (x y : ExtInt) → Decidable (LtRel x y)
  | negInf, negInf => inferInstanceAs (Decidable False)
  | negInf, fin _ => inferInstanceAs (Decidable True)
  | negInf, posInf => inferInstanceAs (Decidable True)
  | fin _, negInf => inferInstanceAs (Decidable False)
  | fin a, fin b => inferInstanceAs (Decidable (a < b))
  | fin _, posInf => inferInstanceAs (Decidable True)
  | posInf, _ => inferInstanceAs (Decidable False)

/-- The strict order as a Boolean, by cases: the result of `lt`. -/
def ltb : ExtInt → ExtInt → Bool
  | negInf, negInf => false
  | negInf, fin _ => true
  | negInf, posInf => true
  | fin _, negInf => false
  | fin a, fin b => decide (a < b)
  | fin _, posInf => true
  | posInf, negInf => false
  | posInf, fin _ => false
  | posInf, posInf => false

theorem decide_ltRel (x y : ExtInt) : decide (LtRel x y) = ltb x y := by
  cases x <;> cases y <;> rfl

end ExtInt

open ExtInt

/-! ## The comparison -/

/-- Compare the tags, then the integers of two finite ones. -/
def lt : Val :=
  hl_val(λ a b,
    let ta := fst(a);
    let tb := fst(b);
    if ta < tb then #true
    else if tb < ta then #false
    else if ta = #1 then snd(a) < snd(b)
    else #false)

section Spec
variable {S : Sig}

/-- `lt` returns whether `LtRel` holds; its steps, at most `18`, are paid by the bill `D` of the
thread with the fuel `μ` of each of its obligations. -/
theorem lt_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (x y : ExtInt),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) }}
      hl(v(&lt) v(&(intoVal x)) v(&(intoVal y))) @ i
    l{{ RET hl_val(#(decide (LtRel x y))); thCarriers i D }} := by
  refine ⟨18, fun i D x y => ?_⟩
  lwp_start
  iintro ⟨HD, HF⟩ HΦ
  ihave HF := Obl.fuels_init D 18 0 $$ HF
  rw [decide_ltRel]
  unfold lt
  rcases x with _ | a | _ <;> rcases y with _ | b | _ <;> simp only [intoVal, ltb] <;>
    lwp_pures <;> lwp_value <;> imodintro <;> iapply HΦ <;> iframe HT HD

end Spec

end Lantana.HeapLang.ExtendedInt

end

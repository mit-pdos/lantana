/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.ExtendedInt
public import Lantana.Budget.HeapLang.ProofMode
public import Lantana.Budget.Core.Ranks

/-! # Integers extended with `±∞`, with units

The specification `lt_spec` of `Lantana.HeapLang.Examples.ExtendedInt` with `Budget.unit` in place
of a measure: `lt` has a depth and holds with funds of every layer.
See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.ExtendedInt.Budgeted

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.ExtendedInt.ExtInt

/-- The depth of `lt`: it calls nothing. -/
abbrev ltDepth : Depth := Depth.above []

section Proof
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

/-- `lt` returns whether `LtRel` holds. -/
theorem lt_spec (L : Layer) (x y : ExtInt) (i : ThreadId) (G : OblIds) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&lt) v(&(intoVal x)) v(&(intoVal y))) ∗ thCarriers i G ∗
          Budget.unit G L ltDepth }}}
        hl(v(&lt) v(&(intoVal x)) v(&(intoVal y))) @ i
      l{{{ RET hl_val(#(decide (LtRel x y))); threadExpr i C hl(#(decide (LtRel x y))) ∗
        thCarriers i G }}} := by
  rw [decide_ltRel]
  iintro %Φ !> ⟨HT, HG, HB⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold lt
  rcases x with _ | a | _ <;> rcases y with _ | b | _ <;> simp only [intoVal, ltb] <;>
    gas_pures <;> iapply lwp_value' <;> iapply HΦ <;> iframe

end Proof

end Lantana.HeapLang.Examples.ExtendedInt.Budgeted

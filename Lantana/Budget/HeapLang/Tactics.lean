/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Tactics
public import Lantana.Budget.Core.Gas
public import Lantana.Budget.HeapLang.Size

/-! # HeapLang: the gas tactics

A step, the fuel of a step rule or the unit of a call taken from the gas `Budget.gas D L δ μ` of
the bill `thCarriers i D` of the thread, at a goal `Δ ⊢ glwp β d J r g i E e Φ` of the proof
mode (or a word of a signature that unfolds to it, `S.lwpAt G i E e Φ`). The gas keeps the
size `μ` above the size of the thread's code (`Exp.size`): a step records the size of the code
after it, plus one; the fuel of a step rule and the unit of a call record the size of the code as
it stands. A bill written as an insertion or a union is paid by one gas for each part, and
`S.erase k` or `S \ K` by the gases of `S`.

* `size_lt_open`: the comparison of two sizes with a part that is not known.
* `gas_step`: one pure step of the redex, paid by the gas; the goal ends at the hypotheses `g g`.
* `gas_pures`: `gas_step` until no step is left that it takes.
* `gas_fuel HF`: `HF : Obl.fuels D 1`, the fuel of a step rule applied by hand.
* `gas_unit HB [: δ'] [at L']`: `HB : Budget.unit D L δ`, the unit of a call, at a lower depth
  `δ'` or layer `L'` if given.

The steps are those of HeapLang's driver (`evalStep`, `evalPures`) with the gas as the payer
(`findGasHyps`, `runGasStep`).
See `docs/budget.md`, §7.

## Main statements
`tac_gas_step`, `findGasHyps`, `runGasStep`, the tactics `size_lt_open`, `gas_step`,
`gas_pures`, `gas_fuel`, `gas_unit` -/

@[expose] public section

namespace Lantana.HeapLang

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.Measure

section Rules

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [HeapLangIn B]
  [ThreadMapIn B] [TraceIn Exp State Empty B] {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type}
  [ModelIn Idx B] [FairChoices Idx]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Exp Val} {r g : LConf B GF Exp Val → iProp B GF} {i : ThreadId}
  {E : NSet Name} {C : List ECtxItem} {Φ : Val → iProp B GF}

/-- One pure step of the redex of `e` that observes no witness, paid by the gas of the bill `D`,
which stays the gas of the smaller size `μ'`. -/
theorem tac_gas_step {e e' : Exp} {φ : Prop} [PureExecCtx φ 1 e e'] (hφ : φ) {D : OblIds}
    {L : Layer} {δ : Depth} {μ' μ : Measure} (h : μ' < μ) :
    threadExpr i C e ⊢ thCarriers i D -∗ Budget.gas D L δ μ -∗
      (thCarriers i D -∗ Budget.gas D L δ μ' -∗ threadExpr i C e' -∗
        mupd β d E E (glwp β d J g g i E e' Φ)) -∗
      glwp β d J r g i E e Φ := by
  iintro HT HD HGas H
  imod Budget.gas_step h $$ HGas with ⟨HGas, HF⟩
  iapply tac_lwp_step hφ $$ HT HD HF
  iintro HD - HT
  iapply H $$ HD HGas HT

end Rules

end Lantana.HeapLang

end

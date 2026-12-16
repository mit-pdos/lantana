import BudgetFlag

/-! A function that gets a new obligation while it runs.  The obligation comes with one unit at
its level, and the gas takes it in: no measure is named for it. -/

noncomputable section
namespace Proto

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language Ordinals
open Lantana.HeapLang.Examples.Flag (flagTk isFlag)
open Lantana.HeapLang.Examples
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- `λ _, let x := init (); set x`. -/
def initSet : Val := hl_val(λ _, let x := v(&Flag.init) #(); v(&Flag.set) x)

/-- The depth of `initSet`: it calls `Flag.init`, which has a spec at every depth, and
`Flag.set`. -/
abbrev initSetDepth : Measure := Depth.above [setDepth]

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]
set_option linter.unusedSectionVars false

/-- The account takes the share of a new obligation. -/
theorem Fund.insert (G : OblIds) (w : Layer) {k : OblId} (hk : k ∉ G) (μ : Measure) :
    Obl.fuel (GF := GF) k (Wait.layer w) μ ∗ Fund G w μ ⊢ Fund (G.insert k) w μ := by
  unfold Fund fuelsAt
  rw [Iris.Std.insert_eq_singleton_union_extTreeSet]
  refine (sep_mono_left
      (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g (Wait.layer w) μ)).2).trans
    (BigSepS.bigSepS_union (fun x ⟨ha, hb⟩ => hk ?_)).2
  rw [Iris.Std.LawfulSet.mem_singleton] at ha
  subst ha
  exact hb

/-- A running function takes a new obligation into its bill: one unit of the obligation above
the account pays its share of the gas that is left. -/
theorem GasBelow.adopt (G : OblIds) (w : Layer) {ℓ : Layer} (h : Wait.layer w < ℓ) {k : OblId}
    (hk : k ∉ G) (d μ : Measure) :
    Obl.fuel (GF := GF) k ℓ 1 ⊢ GasBelow G w d μ -∗ |==> GasBelow (G.insert k) w d μ := by
  unfold GasBelow
  iintro Hk HGas
  imod Obl.fuel_extend k h (unit d * μ) $$ Hk with Hk
  imodintro
  iapply Fund.insert G w hk _
  isplitl [Hk]
  · iexact Hk
  · iexact HGas

/-- `Flag.init` at any depth and wait level, from the library's spec with a measure: a spec that
asks a measure at the layer `0` is a spec of every depth. -/
theorem init_thread_spec (w : Layer) (d : Measure) (lc : Fuel) (i : ThreadId) (G : OblIds)
    (ℓ : Layer) (m : Measure) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&Flag.init) #()) ∗ thKids i G ∗ thCarriers i G ∗
          Budget G w d }}}
        hl(v(&Flag.init) #()) @ i
      l{{{ (x : Loc) (k : OblId), RET hl_val(#x); threadExpr i C hl(#x) ∗ £ₒ lc ∗
        ⌜k ∉ G⌝ ∗ thKids i (G.insert k) ∗ thCarriers i (G.insert k) ∗ oblKids k ∅ ∗
        Obl.fuel k ℓ m ∗ flagTk x k ∗ isFlag x k ℓ }}} := by
  obtain ⟨μ, h⟩ := Flag.init_thread_spec (GF := GF) (Idx := Idx)
  iintro %Φ !> ⟨HT, HK, HG, HF⟩ HΦ
  imod Budget.toLayerZero G w d μ $$ HF with HF
  unfold fuelsAt
  iapply h lc i G ℓ m C $$ [HT HK HG HF] HΦ
  iframe

/-- A function that creates a flag and sets it.  The flag's obligation is born at the level `v`
with one unit, which is all the function says about its fuel. -/
theorem initSet_spec (w : Layer) {v : Layer} (hv : w ≤ v) (lc : Fuel) (i : ThreadId)
    (G : OblIds) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&initSet) #()) ∗ thKids i G ∗ thCarriers i G ∗
          Budget G w initSetDepth }}}
        hl(v(&initSet) #()) @ i
      l{{{ (k : OblId), RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗
        thKids i ((G.insert k).erase k) ∗ thCarriers i ((G.insert k).erase k) ∗
        Obl.discharged k }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HF⟩ HΦ
  imod Budget.enter G w [setDepth] $$ HF with ⟨HGas, HB⟩
  unfold initSet
  gas_step HT HB HGas
  lwp_expr_simp
  lwp_bind hl(v(&Flag.init) #()) HT
  iapply init_thread_spec w _ 0 i G (Wait.level v) 1 _ $$ [HT HK HG HB]
  · iframe
  iintro %x %k ⟨HT, -, %hk, HK, HG, Hkk, Hfk, Htk, #Hflag⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  -- the bill grows by `k`, and the gas with it
  imod GasBelow.adopt G w (Wait.layer_lt_level hv) hk _ _ $$ Hfk HGas with HGas
  gas_next HT HB HGas
  gas_step HT HB HGas
  gas_step HT HB HGas
  lwp_expr_simp
  imod Budget.callee _ w (d := setDepth) (by simp) $$ HB with HB
  iapply set_thread_spec w lc i x (G.insert k) k (Wait.level v) C $$ [HT HK HG HB Hkk Htk]
  · iframe
    isplitl
    · ipureintro
      exact Std.ExtTreeSet.mem_insert_self
    · iexact Hflag
  iintro H
  iapply HΦ $$ H

end Specs
end Proto

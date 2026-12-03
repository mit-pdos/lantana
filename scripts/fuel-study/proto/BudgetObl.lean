import BudgetFlag

/-! A function that gets a new obligation while it runs.  The obligation comes with one unit at
its level, and the account takes it in: no measure is named for it. -/

noncomputable section
namespace Proto

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language Ordinals
open Lantana.HeapLang.Examples.Flag (flagTk isFlag)
open Lantana.HeapLang.Examples
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- `λ _, let x := init (); set x`. -/
def initSet : Val := hl_val(λ _, let x := v(&Flag.init) #(); v(&Flag.set) x)

example : (nat% bodySteps initSet) = 5 := rfl
example : (nat% bodyCalls initSet) = 2 := rfl

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]
variable {κ : Layer}
set_option linter.unusedSectionVars false

/-- The account takes the share of a new obligation. -/
theorem Fund.insert (G : OblIds) (c : Class κ) {k : OblId} (hk : k ∉ G) (μ : Measure) :
    Obl.fuel (GF := GF) k c.clock μ ∗ Fund G c μ ⊢ Fund (G.insert k) c μ := by
  unfold Fund fuelsAt
  rw [Iris.Std.insert_eq_singleton_union_extTreeSet]
  refine (sep_mono_left (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g c.clock μ)).2).trans
    (BigSepS.bigSepS_union (fun x ⟨ha, hb⟩ => hk ?_)).2
  rw [Iris.Std.LawfulSet.mem_singleton] at ha
  subst ha
  exact hb

/-- A running function takes a new obligation into its bill: one unit of the obligation above
the account pays its share of the steps and of the calls that are left. -/
theorem Fund.adoptInto (G : OblIds) (c : Class κ) {ℓ : Layer} (h : c.clock < ℓ) {k : OblId}
    (hk : k ∉ G) (n j : Nat) :
    Obl.fuel (GF := GF) k ℓ 1 ⊢ Obl.fuels G (n : Measure) -∗ Fund G c (j : Measure) -∗
      |==> (Obl.fuels (G.insert k) (n : Measure) ∗ Fund (G.insert k) c (j : Measure)) := by
  iintro Hk HF Hc
  imod Obl.fuel_extend k h ((n : Measure) + (j : Measure)) $$ Hk with Hk
  icases (Obl.fuel_add k c.clock _ _).1 $$ Hk with ⟨Hk₁, Hk₂⟩
  imodintro
  isplitl [Hk₁ HF]
  · iapply Obl.fuels_insert G k c.clock _ $$ Hk₁ HF
  · iapply Fund.insert G c hk _
    isplitl [Hk₂]
    · iexact Hk₂
    · iexact Hc

/-- `Flag.init` at any class, from the library's spec with a measure: a spec that asks a measure
at the layer `0` is a spec of every class. -/
theorem init_thread_spec (c : Class κ) (lc : Fuel) (i : ThreadId) (G : OblIds) (ℓ : Layer)
    (m : Measure) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&Flag.init) #()) ∗ thKids i G ∗ thCarriers i G ∗
          Budget G c }}}
        hl(v(&Flag.init) #()) @ i
      l{{{ (x : Loc) (k : OblId), RET hl_val(#x); threadExpr i C hl(#x) ∗ £ₒ lc ∗
        ⌜k ∉ G⌝ ∗ thKids i (G.insert k) ∗ thCarriers i (G.insert k) ∗ oblKids k ∅ ∗
        Obl.fuel k ℓ m ∗ flagTk x k ∗ isFlag x k ℓ }}} := by
  obtain ⟨μ, h⟩ := Flag.init_thread_spec (GF := GF) (Idx := Idx)
  unfold Budget fuelsAt
  iintro %Φ !> ⟨HT, HK, HG, HF⟩ HΦ
  imod Obl.fuel_extend_set G (ℓ₁ := 0)
    (Ordinal.lt_of_le_of_lt (Ordinal.zero_le _) c.clock_lt_unit) μ $$ HF with HF
  iapply h lc i G ℓ m C $$ [HT HK HG HF] HΦ
  iframe

/-- A function that creates a flag and sets it.  The flag's obligation is born at the level `v`
with one unit, which is all the function says about its fuel. -/
theorem initSet_spec {c' c : Class κ} (hc : c' < c) {v : Layer} (hv : c.wait ≤ v) (lc : Fuel)
    (i : ThreadId) (G : OblIds) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&initSet) #()) ∗ thKids i G ∗ thCarriers i G ∗
          Budget G c }}}
        hl(v(&initSet) #()) @ i
      l{{{ (k : OblId), RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗
        thKids i ((G.insert k).erase k) ∗ thCarriers i ((G.insert k).erase k) ∗
        Obl.discharged k }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HF⟩ HΦ
  imod Budget.enter G c (nat% bodySteps initSet) (nat% bodyCalls initSet) $$ HF with ⟨HF, Hcalls⟩
  unfold initSet
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Flag.init) #()) HT
  imod Fund.callNat G c hc 1 $$ Hcalls with ⟨Hcalls, Hfi⟩
  iapply init_thread_spec c' 0 i G (Class.level κ v) 1 _ $$ [HT HK HG Hfi]
  · iframe
  iintro %x %k ⟨HT, -, %hk, HK, HG, Hkk, Hfk, Htk, #Hflag⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  -- the bill grows by `k`
  imod Fund.adoptInto G c (Class.clock_lt_level hv) hk _ _ $$ Hfk HF Hcalls with ⟨HF, Hcalls⟩
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  imod Fund.callNat (G.insert k) c hc 0 $$ Hcalls with ⟨-, Hfs⟩
  iapply set_thread_spec c' lc i x (G.insert k) k (Class.level κ v) C $$ [HT HK HG Hfs Hkk Htk]
  · iframe
    isplitl
    · ipureintro
      exact Std.ExtTreeSet.mem_insert_self
    · iexact Hflag
  iintro H
  iapply HΦ $$ H

end Specs
end Proto

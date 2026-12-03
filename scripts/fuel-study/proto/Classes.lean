import Lantana.HeapLang.Examples.Flag

/-! Scheme: a spec asks for a unit of a class, and the body's count stays inside the proof. -/

noncomputable section
namespace Proto.Classes

open Iris Iris.BI Iris.ProofMode Iris.Std Lantana Lantana.HeapLang Lantana.Language Lantana.HeapLang.Examples.Flag
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]
set_option linter.unusedSectionVars false

/-! ## Classes as fuel layers: derived from the existing `∃ μ` spec -/

/-- `Flag.set` asks for one unit of each bill obligation at fuel layer `1`.  The statement is closed:
no measure is quantified.  The proof is the existing spec and `Obl.fuel_extend`. -/
theorem set_spec_class (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds)
    (p : Parent) (K : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&set) #l) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 1 1) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}}
        hl(v(&set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thCarriers i G ∗
        Par.kids p (K.erase k) ∗ Obl.discharged k }}} := by
  obtain ⟨μ, h⟩ := Examples.Flag.set_spec (GF := GF) (Idx := Idx)
  iintro %Φ !> ⟨HT, HG, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  imod Obl.fuel_extend_set G (ℓ₁ := 0) (ℓ₂ := 1) Ordinals.Ordinal.zero_lt_one μ $$ HF with HF
  iapply h lc i l G p K k ℓ C $$ [HT HG HF HK Hkk HU]
  · iframe
    isplitl
    · ipureintro
      exact hk
    · iexact Hflag
  iexact HΦ

/-! ## Classes as powers of `ℵ` at one layer -/

/-- A rank scaled by `s` pays `s` when it goes down. -/
theorem fuel_rank_step (k : OblId) (ℓ : Layer) (s : Measure) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) {a₁ a₂ : A} (h : r a₁ a₂) :
    Obl.fuel (GF := GF) k ℓ (s * ⟪hwf, a₂⟫) ⊢ |==> (Obl.fuel k ℓ (s * ⟪hwf, a₁⟫) ∗ Obl.fuel k ℓ s) :=
  Obl.fuel_mul k ℓ s (Measure.rep_embed_lt ℓ hwf h)

/-- `s * ℵ` seats any rank scaled by `s`, and pays `s`. -/
theorem fuel_rank_seat (k : OblId) (ℓ : Layer) (s : Measure) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) :
    Obl.fuel (GF := GF) k ℓ (s * ℵ) ⊢ |==> (Obl.fuel k ℓ (s * ⟪hwf, a⟫) ∗ Obl.fuel k ℓ s) :=
  Obl.fuel_mul k ℓ s (Measure.rep_large_lt ℓ hwf a)

/-- The unit of class `d`. -/
def cls (d : Nat) : Measure := ℵ ^ (d : Measure)

/-- A unit of class `d + 1` is a unit of class `d` scaled by `ℵ`: it seats any rank of class-`d`
units. -/
theorem fuel_cls_down (k : OblId) (ℓ : Layer) (d : Nat) :
    Obl.fuel (GF := GF) k ℓ (cls (d + 1)) ⊢ |==> Obl.fuel k ℓ (cls d * ℵ) := by
  refine Obl.fuel_pow k ℓ ℵ ?_ ?_
  · rw [Measure.rep_nat, Measure.rep_nat]
    exact Ordinals.Ordinal.ofNat_lt_ofNat_iff.mpr (Nat.lt_succ_self d)
  · exact Ordinals.Ordinal.lt_of_le_of_lt (Ordinals.Ordinal.zero_le _)
      (Measure.rep_large_lt ℓ Nat.lt_wfRel.wf 0)

/-- One unit of class `d + 1` pays `n` units of class `d`, for any `n` the proof chooses. -/
theorem fuel_cls_pays (k : OblId) (ℓ : Layer) (d n : Nat) :
    Obl.fuel (GF := GF) k ℓ (cls (d + 1)) ⊢
      |==> (Obl.fuel k ℓ (cls d * (n : Measure)) ∗ Obl.fuel k ℓ (cls d)) := by
  iintro H
  imod fuel_cls_down k ℓ d $$ H with H
  iapply (show Obl.fuel (GF := GF) k ℓ (cls d * ℵ) ⊢
      |==> (Obl.fuel k ℓ (cls d * (n : Measure)) ∗ Obl.fuel k ℓ (cls d)) from
    fuel_rank_seat k ℓ (cls d) Nat.lt_wfRel.wf n) $$ H

/-! ## The same at the level of a bill -/

open BigSepL BigSepS in

/-- A rank scaled by `s`, of every obligation of the bill, pays `s` each when it goes down.  With
the rank `end - pc` of a code address this is a forward instruction's cost. -/
theorem fuels_rank_step (B : OblIds) (s : Measure) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) {a₁ a₂ : A} (h : r a₁ a₂) :
    Obl.fuels (GF := GF) B (s * ⟪hwf, a₂⟫) ⊢ |==> (Obl.fuels B (s * ⟪hwf, a₁⟫) ∗ Obl.fuels B s) := by
  unfold Obl.fuels
  refine (bigSepS_mono_of_forall fun k => ?_).trans
    ((bigSepS_bupd _ _).trans (BIUpdate.mono bigSepS_sep.1))
  iintro ⟨%ℓ, H⟩
  imod fuel_rank_step k ℓ s hwf h $$ H with ⟨H, H₁⟩
  imodintro
  isplitl [H]
  · iexists ℓ
    iexact H
  · iexists ℓ
    iexact H₁

open BigSepL BigSepS in
/-- `s * ℵ` of every obligation of the bill seats any rank scaled by `s`, and pays `s` each. -/
theorem fuels_rank_seat (B : OblIds) (s : Measure) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) :
    Obl.fuels (GF := GF) B (s * ℵ) ⊢ |==> (Obl.fuels B (s * ⟪hwf, a⟫) ∗ Obl.fuels B s) := by
  unfold Obl.fuels
  refine (bigSepS_mono_of_forall fun k => ?_).trans
    ((bigSepS_bupd _ _).trans (BIUpdate.mono bigSepS_sep.1))
  iintro ⟨%ℓ, H⟩
  imod fuel_rank_seat k ℓ s hwf a $$ H with ⟨H, H₁⟩
  imodintro
  isplitl [H]
  · iexists ℓ
    iexact H
  · iexists ℓ
    iexact H₁

/-- The fuel of code at address `pc` in a function that ends at `stop`, in units `s`. -/
def pcFuel (B : OblIds) (s : Measure) (stop pc : Nat) : IProp GF :=
  Obl.fuels B (s * ((stop - pc : Nat) : Measure))

/-- An instruction that moves forward pays its unit from the address alone: no count. -/
theorem pcFuel_step (B : OblIds) (s : Measure) {stop pc pc' : Nat} (h : pc < pc') (h' : pc' ≤ stop) :
    pcFuel (GF := GF) B s stop pc ⊢ |==> (pcFuel B s stop pc' ∗ Obl.fuels B s) :=
  fuels_rank_step B s Nat.lt_wfRel.wf (show stop - pc' < stop - pc by omega)

/-- At entry, one unit `s * ℵ` covers the function whatever its length. -/
theorem pcFuel_enter (B : OblIds) (s : Measure) (stop pc : Nat) :
    Obl.fuels (GF := GF) B (s * ℵ) ⊢ |==> (pcFuel B s stop pc ∗ Obl.fuels B s) :=
  fuels_rank_seat B s Nat.lt_wfRel.wf (stop - pc)

end Proto.Classes

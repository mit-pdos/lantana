import Lantana.HeapLang.Examples.FlagClient

/-! Scheme: class specs on the caller's side.  `writer` calls `Flag.set`.  Its proof holds no spec
hypothesis and names no measure of the callee. -/

noncomputable section
namespace Proto.ClassClient

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Flag (flagTk isFlag v1)
open Lantana.HeapLang.Examples.FlagClient (writer xLoc xVal vUnit writerReturnN)
open Lantana.HeapLang.Examples
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]

theorem one_lt_two : (1 : Layer) < 2 :=
  Ordinals.Ordinal.ofNat_lt_ofNat_iff.mpr (by decide)

/-- `Flag.set`, the thread's own flag, at class `1`. -/
theorem set_thread_spec_class (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds)
    (k : OblId) (ℓ : Layer) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&Flag.set) #l) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 1 1) ∗ ⌜k ∈ G⌝ ∗ oblKids k ∅ ∗
          flagTk l k ∗ isFlag l k ℓ }}}
        hl(v(&Flag.set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thKids i (G.erase k) ∗
        thCarriers i (G.erase k) ∗ Obl.discharged k }}} := by
  obtain ⟨μ, h⟩ := Flag.set_thread_spec (GF := GF) (Idx := Idx)
  iintro %Φ !> ⟨HT, HK, HG, HF, %hk, Hkk, HU, #Hflag⟩ HΦ
  imod Obl.fuel_extend_set G (ℓ₁ := 0) (ℓ₂ := 1) Ordinals.Ordinal.zero_lt_one μ $$ HF with HF
  iapply h lc i l G k ℓ C $$ [HT HK HG HF Hkk HU]
  · iframe
    isplitl
    · ipureintro
      exact hk
    · iexact Hflag
  iexact HΦ

/-- The writer at class `2`.  The statement is `FlagClient.writer_spec`'s with the fuel
`Obl.fuel g 2 1` and no quantified measure. -/
theorem writer_spec_class (i : ThreadId) (k kl : OblId) :
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&writer) #()) ∗ thActive i ∗ thKids i {k, kl} ∗
          thCarriers i {k, kl} ∗ ([∗set] g ∈ ({k, kl} : OblIds), Obl.fuel g 2 1) ∗ ⌜k ≠ kl⌝ ∗
          oblKids k ∅ ∗ oblKids kl ∅ ∗ flagTk xLoc k ∗
            finallyI writerReturnN kl 1 (exits vUnit @ i) ∗
          isFlag xLoc k 0 }}}
        hl(v(&writer) #()) @ i
      l{{{ RET vUnit; threadExpr i [] hl(#()) ∗
        lwp.liftTerm i (fun _ _ => iprop(True)) vUnit }}} := by
  iintro %Φ !> ⟨HT, HA, HK, HG, HF, %hne, Hk, Hkl, Htk, HFl, #Hflag⟩ HΦ
  -- one unit at layer 2 is, at layer 1, the body's steps and the callee's unit
  imod Obl.fuel_extend_set _ (ℓ₁ := 1) (ℓ₂ := 2) one_lt_two (4 + 1) $$ HF with HF
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Hfs⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold writer xVal
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Flag.set) #xLoc) HT
  iapply set_thread_spec_class 1 i xLoc {k, kl} k 0 _ $$ [HT HK HG Hfs Hk Htk]
  · iframe
    isplitl
    · ipureintro
      simp
    · iexact Hflag
  iintro ⟨HT, Hc, HK, HG, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  have hdiff : ∀ z, z ∈ ({k, kl} : OblIds).erase k ↔ z ∈ ({kl} : OblIds) := by
    intro z
    simp
    grind
  ihave HG := Th.carriers_congr hdiff $$ HG
  ihave HK := Par.kids_congr hdiff $$ HK
  ihave HF := Obl.fuels_subset _ (B := {kl}) (fun z hz => by simp at hz ⊢; simp [hz]) $$ HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  rw [show (hl(#()) : Exp) = .val vUnit from rfl]
  iapply lwp_value_mupd'.mpr
  ihave Hc := tlc_one_nat.mpr $$ Hc
  imod threadExpr_terminate_finally i ⊤ vUnit kl writerReturnN (fun _ _ => CoPset.mem_full)
    $$ HT Hc HA HK Hkl HFl with ⟨HT, #Hd⟩
  imodintro
  iapply HΦ
  iframe HT
  unfold lwp.liftTerm
  isplitl
  · iexact Hd
  · ipureintro
    trivial


end Proto.ClassClient

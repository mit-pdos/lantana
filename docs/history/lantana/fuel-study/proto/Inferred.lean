import Lantana.HeapLang.Examples.Flag

/-! Scheme: the measure of a spec is found by unification.  The statement is `Flag.set_spec`'s;
the proof never writes a count. -/

noncomputable section
namespace Proto.Inferred

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language Lantana.HeapLang.Examples.Flag
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]

theorem set_spec : ∃ μ : Measure, ∀ (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds)
    (p : Parent) (K : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&set) #l) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}}
        hl(v(&set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thCarriers i G ∗
        Par.kids p (K.erase k) ∗ Obl.discharged k }}} := by
  refine Exists.intro (Nat.cast (R := Measure) ?n) (fun lc i l G p K k ℓ C => ?_)
  rotate_left
  iintro %Φ !> ⟨HT, HG, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  ihave HF := Obl.fuels_init G _ 0 $$ HF
  unfold isFlag set
  icases Hflag with ⟨#Wk, #HA⟩
  lwp_step HT HG HF with Hlc : lc +ₕ 1 +ₕ 1
  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc2⟩
  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc1⟩
  lwp_expr_simp
  icases Obl.fuels_add 1 _ G $$ HF with ⟨HF, -⟩
  ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := flagInv l k)
    (fun _ _ => CoPset.mem_full) $$ HA
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hinv, Hclose⟩
  iapply lwp_credit_later $$ Hc1
  inext
  unfold flagInv flagTk
  icases Hinv with (Hinv | ⟨#Hd, -⟩)
  rotate_left
  · iexfalso
    iapply untilI_discharged_false $$ HU Hd
  ihave HU := untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ HU Hinv
  ihave HU := untilI_discharge (E := ⊤ \ ↑alwaysN) pointsToN_subset $$ HU
  ihave HU := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ HU
  imod HU
  iapply lwp_credit_later $$ Hc2
  inext
  icases HU with ⟨Hl, Hdis⟩
  iapply lwp_store (o := 0) (C := C) (G := G) (R := ∅) $$ [HT HG HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HG HF
  iintro ⟨HT, ⟨-, HG, -⟩, Hl⟩
  rw [show (hl_val(#1) : Val) = v1 from rfl]
  imod Hdis $$ %p %K %hk HK Hkk Hl %_ with H
  imod H with ⟨Hl, HK, #Hd⟩
  imodintro
  imod Hclose $$ [Hl]
  · inext
    iright
    iframe Hl
    iexact Hd
  imodintro
  iapply HΦ
  iframe
  iexact Hd
  -- the units nobody used
  all_goals exact 0

end Proto.Inferred

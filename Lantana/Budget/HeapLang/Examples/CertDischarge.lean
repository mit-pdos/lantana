/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.CertDischarge
public import Lantana.Budget.HeapLang.ProofMode

/-! # A commitment discharged in a pre-step modality, with units

The main thread of `Lantana.HeapLang.Examples.CertDischarge` with `Budget.unit` in place of a
measure.  Its two obligations are created with their seeds, so `mainRes` and `main_pre` name no
measure.
See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.CertDischarge.Budgeted

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- The depth of `main`, which calls nothing. -/
abbrev mainDepth : Depth := Depth.above []

section Spec
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx] [FullDomain GF]

/-- The main proof: `kq` is discharged in the pre-step modality of the second store, `kf` after
it. -/
theorem main_spec (L : Layer) (i : ThreadId) (kq kf : OblId) (x y : Loc) :
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&main) #x #y) ∗ thActive i ∗ thKids i {kq, kf} ∗
          thCarriers i {kq, kf} ∗ Budget.unit {kq, kf} L mainDepth ∗ ⌜kq ≠ kf⌝ ∗
          oblKids kq ∅ ∗ oblKids kf ∅ ∗ x ↦ some v0 ∗ y ↦ some v7 ∗
          finallyI qN kq 1 (cdQ x y kf) ∗ finallyI fN kf 1 iprop(x ↦ some v2) }}}
        hl(v(&main) #x #y) @ i
      l{{{ RET hl_val(#()); threadExpr i [] hl(#()) ∗
        lwp.liftTerm i (fun _ _ => iprop(True)) hl_val(#()) }}} := by
  iintro %Φ !> ⟨HT, Hact, HK, HG, HF, %hne, Hkq, Hkf, Hx, Hy, HQ, HFf⟩ HΦ
  imod Budget.enter $$ HF with HGas
  unfold main
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(#x ← #1) HT
  gas_fuel HF1
  iapply lwp_store (G := {kq, kf}) (R := ∅) x v0 hl_val(#1)
    $$ [HT HG HF1 Hx]
  · iframe HT Hx
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, Hx⟩
  rw [show (hl_val(#1) : Val) = v1 from rfl]
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(#x ← #2) HT
  imod alwaysI_alloc (E := ⊤) (N := alwaysN) (P := iprop(y ↦ some v7)) $$ Hy with #HA
  imod finallyI_discharge (E := ⊤) (.thread i) {kq, kf} (fun _ _ => CoPset.mem_full) (by simp)
    $$ HK Hkq HQ [Hx HFf] with ⟨HQ, HK, #Dq⟩
  · unfold cdQ
    iframe Hx HFf
    iexact HA
  imod Th.carriers_erase_discharged ⊤ i _ kq $$ HG Dq with HG
  have hdiff : ∀ z, z ∈ ({kq, kf} : OblIds).erase kq ↔ z ∈ ({kf} : OblIds) := by
    intro z
    simp
    grind
  ihave HG := Th.carriers_congr hdiff $$ HG
  ihave HK := Par.kids_congr hdiff $$ HK
  ihave HGas := Budget.gas_subset _ _ (B := {kf}) (fun z hz => by simp at hz ⊢; simp [hz]) $$ HGas
  unfold cdQ
  icases HQ with ⟨Hx, -, HFf⟩
  gas_fuel HF1
  iapply lwp_store (G := {kf}) (R := ∅) x v1 hl_val(#2) $$ [HT HG HF1 Hx]
  · iframe HT Hx
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, Hx⟩
  rw [show (hl_val(#2) : Val) = v2 from rfl]
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  iapply lwp_value_mupd'.mpr
  imod finallyI_discharge (E := ⊤) (.thread i) {kf} (fun _ _ => CoPset.mem_full) (by simp)
    $$ HK Hkf HFf Hx with ⟨-, HK, -⟩
  imod Th.terminate ⊤ i $$ Hact [HK] with #Hd
  · iapply Par.kids_congr _ $$ HK
    intro z
    simp
  imodintro
  iapply HΦ
  iframe HT
  unfold lwp.liftTerm
  isplitl
  · iexact Hd
  · ipureintro
    trivial

/-- The commitments of the main thread `i`, the initial heap and the resources. -/
def mainRes (x y : Loc) (i : ThreadId) : IProp GF :=
  iprop(∃ kq kf : OblId, finallyI qN kq 1 (cdQ x y kf) ∗ finallyI fN kf 1 iprop(x ↦ some v2) ∗
    x ↦ some v0 ∗ y ↦ some v7 ∗
    (thKids i {kq, kf} ∗ thCarriers i {kq, kf} ∗ oblKids kq ∅ ∗ oblKids kf ∅ ∗ ⌜kq ≠ kf⌝ ∗
      Budget.seed {kq, kf} 1))

instance mainRes_hasRank (x y : Loc) (i : ThreadId) :
    HasRank (mainRes (GF := GF) x y i) (Rank.succ (Rank.succ Rank.zero)) := by
  unfold mainRes; infer_instance

/-- From the main thread's token, the initial heap and the thread's running handle, empty set of
children and empty bill: the commitments, and the `lWP` of the thread from them. The obligation
`kf` is allocated first, as the right formula of `kq` mentions it. -/
theorem main_pre (i : ThreadId) (x y : Loc) :
    threadExpr (GF := GF) i [] hl(v(&main) #x #y) ⊢ x ↦ some v0 -∗ y ↦ some v7 -∗
      thActive i -∗ thKids i ∅ -∗ thCarriers i ∅ -∗
      |={⊤}=>m mainRes x y i ∗
        (mainRes x y i -∗
          |={⊤}=>m lWP hl(v(&main) #x #y) @ i; ⊤ {{ lwp.liftTerm i mainPost }}) := by
  iintro HT Hx Hy HA HG HB
  imod untilI_alloc (E := ⊤) (.thread i) ∅ ∅ 1 1 $$ [] HG HB with
    ⟨%kf, -, HG, HB, Hkf, Fkf, -, Akf⟩
  · iapply Par.le_thread
  imod Akf $$ %⊤ %fN %iprop(True) %iprop(x ↦ some v2) %_ %_ %_ %inferInstance %inferInstance
    %inferInstance %inferInstance [] with Uf
  · ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread i) _ _ 1 1 $$ [] HG HB with
    ⟨%kq, %hkq, HG, HB, Hkq, Fkq, -, Akq⟩
  · iapply Par.le_thread
  imod Akq $$ %⊤ %qN %iprop(True) %(cdQ x y kf) %_ %_ %_ %inferInstance %inferInstance
    %inferInstance %inferInstance [] with Uq
  · ipureintro
    trivial
  have hne : kq ≠ kf := by
    rintro rfl
    exact hkq Std.ExtTreeSet.mem_insert_self
  have hG : ∀ z, z ∈ ((∅ : OblIds).insert kf).insert kq ↔ z ∈ ({kq, kf} : OblIds) := by
    intro z
    simp
  imodintro
  isplitl [Uq Uf Hx Hy HG HB Hkq Hkf Fkq Fkf]
  · unfold mainRes finallyI
    iexists kq, kf
    iframe Uq Uf Hx Hy Hkq Hkf
    isplitl [HG]
    · iapply Par.kids_congr hG $$ HG
    isplitl [HB]
    · iapply Th.carriers_congr hG $$ HB
    isplitr
    · ipureintro
      exact hne
    iapply (Budget.seed_pair hne _).mpr
    iframe
  iintro HP
  unfold mainRes
  icases HP with ⟨%kq, %kf, HQ, HFf, Hx, Hy, HG, HB, Hkq, Hkf, %hne, HF⟩
  imod Budget.seed_unit (L := 0) (by layer_lt) mainDepth $$ HF with HF
  imodintro
  iapply main_spec 0 i kq kf x y $$ [HT HA HG HB HF Hkq Hkf Hx Hy HQ HFf]
  · iframe
    ipureintro
    exact hne
  iintro ⟨-, Hd⟩
  unfold lwp.liftTerm
  icases Hd with ⟨Hd, -⟩
  iframe Hd
  ipureintro
  rfl

end Spec

/-! ## The guarantee -/

section Guarantee
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]

theorem guar_mainRes (x y : Loc) (i : ThreadId) :
    ⊢@{IProp GF} mainRes x y i ⊨ₜ gMain x y := by
  unfold mainRes gMain
  -- The instance, with its rank side conditions, is larger than the default bound of 128.
  set_option synthInstance.maxSize 512 in
  exact (intoGuar_exists_ghost (hP := mainRes_hasRank x y i) _ _).into_guar

end Guarantee

/-! ## Adequacy -/

section Adequacy

/-- In every fair behavior from the initial configuration, eventually `x` holds `1` while `y`
holds `7` from then on and `x` later holds `2`, and eventually `x` holds `2`. -/
theorem adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain x0 y0 τ := by
  refine lwp_adequacy_temporal (GF := ExGF) σ0 tp0 (gMain x0 y0) (rMain x0 y0)
    (gMain_external_subset x0 y0) τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit ?_
  intro _ _ _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, Hh, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  rw [show List.range (List.length tp0) = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HG, HB⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  icases heap0_pointsTo $$ Hh with ⟨Hx, Hy⟩
  imod main_pre 0 x0 y0 $$ HT Hx Hy HA HG HB with ⟨HP, Hwp⟩
  imodintro
  iexists _, ⟨mainRes x0 y0 0, HasRank.fits⟩
  isplitr
  · iapply guar_mainRes
  iframe HP
  iintro HP
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

/-- Safety: in every fair behavior from the initial configuration, no thread is ever
stuck, and once the main thread has returned, its value is `()`. -/
theorem safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = hl_val(#())) τ := by
  refine lwp_adequacy_safety (GF := ExGF) σ0 tp0 0 _ τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit (by decide) ?_
  intro _ _ _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, Hh, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplit
  · ipureintro
    exact fun _ => .rfl
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  rw [show List.range (List.length tp0) = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HG, HB⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  icases heap0_pointsTo $$ Hh with ⟨Hx, Hy⟩
  imod main_pre 0 x0 y0 $$ HT Hx Hy HA HG HB with ⟨HP, Hwp⟩
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

/-- Liveness and safety together, over the same fair behaviors. -/
theorem liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain x0 y0 τ ∧ safetyIris 0 (fun _ v => v = hl_val(#())) τ :=
  ⟨adequacy τ hbeh hfair hpos hinit,
    safety_adequacy τ hbeh hfair hpos hinit⟩

end Adequacy

end Lantana.HeapLang.Examples.CertDischarge.Budgeted

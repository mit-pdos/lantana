/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TemporalFormula

/-! # Rules for the temporal formulas `alwaysI`, `untilI`, `finallyI`, `untilIDone`

Access (with the instances for `iinv`), registration, allocation, discharge and fractions, for
given and for canonical readings; the discharge of untils with their invariants open, one or a
forest (`untilIGuar_discharge_opened_forest`); the rules on an until taken apart into its share
of the assignment and its persistent part (`untilIGuar_split`, `untilIGuarPers_acc`,
`untilIGuarPers_discharge_drop`, `untilIGuarPers_discharge_forest_threads`). The invariant of a
formula is opened at the rank of its content, which must be in the domain (`InDomain`). See
`docs/adequacy.md`, §4.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Iris.Std LawfulPartialMap
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [M : ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

section Rules
variable {E : CoPset} {N : Namespace} {k : OblId} {q : Qp} {P Q : IProp GF}

/-! ## Always -/

theorem alwaysIGuar_acc {s : GF.I} [HasRank P s] [InDomain M.toInvGS s]
    {G : TrProp (EventCfg Expr State Event)} (hN : ↑N ⊆ E) :
    alwaysIGuar N P G ⊢ |={E, E \ ↑N}=> P ∗ (P ={E \ ↑N, E}=∗ True) :=
  (alwaysIGuar_inv N P G).trans (wand_entails (inv_acc hN))

theorem alwaysIAs_acc {s r : GF.I} [HasRank P s] [InDomain M.toInvGS s] {V : IProp GF}
    [HasRank V r] (hN : ↑N ⊆ E) :
    alwaysIAs (Expr := Expr) (State := State) N P V ⊢
      |={E, E \ ↑N}=> P ∗ (P ={E \ ↑N, E}=∗ True) := by
  rw [alwaysIAs_eq]; exact alwaysIGuar_acc hN

theorem alwaysI_acc {s : GF.I} [HasRank P s] [InDomain M.toInvGS s] (hN : ↑N ⊆ E) :
    alwaysI (Expr := Expr) (State := State) N P ⊢
      |={E, E \ ↑N}=> P ∗ (P ={E \ ↑N, E}=∗ True) := by
  rw [alwaysI_eq]; exact alwaysIGuar_acc hN

/-! ### Proof-mode integration: `iinv` opens the always formulas like invariants -/

instance intoInv_alwaysIGuar (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : IntoInv (alwaysIGuar N P G) N := {}

set_option synthInstance.checkSynthOrder false in
instance intoAcc_alwaysIGuar (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) (E : CoPset) :
    IntoAcc (X := Unit) (alwaysIGuar N P G) (↑N ⊆ E ∧ InDomain M.toInvGS s) iprop(True)
      (FUpd.fupd E (E \ ↑N)) (FUpd.fupd (E \ ↑N) E) (fun _ => P) (fun _ => P)
      (fun _ => none) where
  into_acc := fun ⟨hN, hD⟩ => by
    haveI := hD
    dsimp only [accessor, Option.getD]
    iintro #H -
    imod alwaysIGuar_acc hN $$ H with ⟨HP, Hclose⟩
    iexists ()
    imodintro
    isplitl [HP]
    · iexact HP
    · iintro HP
      iapply fupd_mono true_emp.1
      iapply Hclose $$ HP

instance intoInv_alwaysIAs (N : Namespace) (P V : IProp GF) {s r : GF.I} [HasRank P s]
    [HasRank V r] : IntoInv (alwaysIAs (Expr := Expr) (State := State) N P V) N := {}

set_option synthInstance.checkSynthOrder false in
instance intoAcc_alwaysIAs (N : Namespace) (P V : IProp GF) {s r : GF.I} [HasRank P s]
    [HasRank V r] (E : CoPset) :
    IntoAcc (X := Unit) (alwaysIAs (Expr := Expr) (State := State) N P V)
      (↑N ⊆ E ∧ InDomain M.toInvGS s) iprop(True) (FUpd.fupd E (E \ ↑N))
      (FUpd.fupd (E \ ↑N) E) (fun _ => P) (fun _ => P) (fun _ => none) where
  into_acc := by
    rw [alwaysIAs_eq]
    exact (intoAcc_alwaysIGuar N P _ E).into_acc

instance intoInv_alwaysI (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] :
    IntoInv (alwaysI (Expr := Expr) (State := State) N P) N := {}

set_option synthInstance.checkSynthOrder false in
instance intoAcc_alwaysI (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] (E : CoPset) :
    IntoAcc (X := Unit) (alwaysI (Expr := Expr) (State := State) N P)
      (↑N ⊆ E ∧ InDomain M.toInvGS s) iprop(True) (FUpd.fupd E (E \ ↑N))
      (FUpd.fupd (E \ ↑N) E) (fun _ => P) (fun _ => P) (fun _ => none) where
  into_acc := by
    rw [alwaysI_eq]
    exact (intoAcc_alwaysIGuar N P _ E).into_acc

/-! ### Registration and allocation -/

/-- Registering an existing invariant, with the guarantee of its content. -/
theorem alwaysIGuar_register {s : GF.I} [HasRank P s] [InDomain M.toInvGS s]
    {G : TrProp (EventCfg Expr State Event)} (hN : ↑N ⊆ E) :
    inv N P ⊢ (P ⊨ₜ G) -∗ |={E}=>m alwaysIGuar N P G := by
  rw [alwaysIGuar_unfold]
  iintro #Hinv #HG
  iapply mupd_read_fupd
  iintro %h %n %σ %tp HI TI
  imod inv_acc hN $$ Hinv with ⟨HP, Hclose⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl %g %i %Ω %W %FW %tc %crashed MI
  ihave #C := guar_elim P G h n σ tp g i Ω W FW tc crashed $$ HG [HP HI MI]
  · iframe HP HI MI
  ihave ⟨%es, #HE⟩ := historyInterp_histEvent_now h n σ tp $$ HI
  iframe MI
  imod Hcl with -
  imod Hclose $$ HP with -
  iunfold regState at TI
  imod reg_register regEntryInterp (.always s N G) h n σ tp $$ TI [] HI with ⟨HI, TI, %j, #Hj⟩
  · iintro %st -
    simp only [regEntryInterp]
    iexists ⟨P, HasRank.fits⟩
    isplitl []
    · iexact Hinv
    · iexact HG
  imodintro
  iframe HI
  isplitl [TI]
  · iunfold regState
    iexact TI
  iexists j, n, (σ, tp, es)
  iframe Hj HE Hinv HG
  iexact C

/-- Registering an existing invariant, read as a consequence `V` of its content. -/
theorem alwaysI_register {s r : GF.I} [HasRank P s] [InDomain M.toInvGS s] {V : IProp GF}
    [HasRank V r] (hN : ↑N ⊆ E) (hV : r ≤ s) :
    inv N P ⊢ □ (P -∗ V) -∗ |={E}=>m alwaysIAs (Expr := Expr) (State := State) N P V := by
  rw [alwaysIAs_eq]
  iintro #Hinv #HPV
  iapply alwaysIGuar_register hN $$ Hinv []
  iapply guar_mono hV $$ HPV
  iapply guar_canon

theorem alwaysIGuar_alloc {s : GF.I} [HasRank P s] [InDomain M.toInvGS s]
    {G : TrProp (EventCfg Expr State Event)} :
    (P ⊨ₜ G) ⊢ P -∗ |={E}=>m alwaysIGuar N P G := by
  rw [alwaysIGuar_unfold]
  iintro #HG HP
  iapply mupd_read
  iintro %h %n %σ %tp %g %i %Ω %W %FW %tc %crashed HI TI MI
  ihave #C := guar_elim P G h n σ tp g i Ω W FW tc crashed $$ HG [HP HI MI]
  · iframe HP HI MI
  ihave ⟨%es, #HE⟩ := historyInterp_histEvent_now h n σ tp $$ HI
  iframe MI
  imod inv_alloc N E P $$ HP with #Hinv
  iunfold regState at TI
  imod reg_register regEntryInterp (.always s N G) h n σ tp $$ TI [] HI with ⟨HI, TI, %j, #Hj⟩
  · iintro %st -
    simp only [regEntryInterp]
    iexists ⟨P, HasRank.fits⟩
    isplitl []
    · iexact Hinv
    · iexact HG
  imodintro
  iframe HI
  isplitl [TI]
  · iunfold regState
    iexact TI
  iexists j, n, (σ, tp, es)
  iframe Hj HE Hinv HG
  iexact C

theorem alwaysI_alloc {s : GF.I} [HasRank P s] [InDomain M.toInvGS s] :
    P ⊢ |={E}=>m alwaysI (Expr := Expr) (State := State) N P := by
  rw [alwaysI_eq]
  iintro HP
  iapply alwaysIGuar_alloc $$ [] HP
  iapply guar_canon

/-! ## Until -/

/-- The content of an obligation invariant is the same with the content of an until. -/
private theorem variant_untilContent {r r' : GF.I} [HasRank P r] {R : IProp GF} :
    Obl.variant k (untilContent P r').1 R ⊣⊢ Obl.variant k P R :=
  .rfl

/-! ### Fractions -/

theorem untilIGuar_frac_split {r r' : GF.I} [HasRank P r] [HasRank Q r']
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} {q₁ q₂ : Qp} (h : q = q₁ + q₂) :
    untilIGuar N k q P Q G₁ G₂ ⊢ untilIGuar N k q₁ P Q G₁ G₂ ∗ untilIGuar N k q₂ P Q G₁ G₂ := by
  subst h
  exact ((untilIGuar_fractional N k P Q G₁ G₂).fractional q₁ q₂).mp

theorem untilIGuar_frac_add {r r' r₁ r₁' : GF.I} [HasRank P r] [HasRank Q r']
    {G₁ G₂ G₁' G₂' : TrProp (EventCfg Expr State Event)} {q₁ q₂ : Qp} {P' Q' : IProp GF}
    [HasRank P' r₁] [HasRank Q' r₁'] (h : q = q₁ + q₂) :
    untilIGuar N k q₁ P Q G₁ G₂ ⊢ untilIGuar N k q₂ P' Q' G₁' G₂' -∗
      untilIGuar N k q P Q G₁ G₂ := by
  subst h
  simp only [untilIGuar_unfold]
  rw [Model.Qp.half_add, ((Obl.assigned_fractional k).fractional q₁.half q₂.half).to_eq]
  iintro ⟨A₁, #U⟩ ⟨A₂, -⟩
  iframe A₁ A₂
  iexact U

theorem untilI_frac_split {r r' : GF.I} [HasRank P r] [HasRank Q r'] {q₁ q₂ : Qp}
    (h : q = q₁ + q₂) :
    untilI (Expr := Expr) (State := State) N k q P Q ⊢
      untilI (Expr := Expr) (State := State) N k q₁ P Q ∗
        untilI (Expr := Expr) (State := State) N k q₂ P Q := by
  simp only [untilI_eq]; exact untilIGuar_frac_split h

theorem untilI_frac_add {r r' r₁ r₁' : GF.I} [HasRank P r] [HasRank Q r'] {q₁ q₂ : Qp}
    {P' Q' : IProp GF} [HasRank P' r₁] [HasRank Q' r₁'] (h : q = q₁ + q₂) :
    untilI (Expr := Expr) (State := State) N k q₁ P Q ⊢
      untilI (Expr := Expr) (State := State) N k q₂ P' Q' -∗
        untilI (Expr := Expr) (State := State) N k q P Q := by
  simp only [untilI_eq]; exact untilIGuar_frac_add h

/-! ### Allocation -/

/-- An until on the obligation `k`, held in full, registered with the guarantees of its
formulas. -/
theorem untilIGuar_init {r r' : GF.I} [HasRank P r] [HasRank Q r']
    [InDomain M.toInvGS (Rank.max r r')] {G₁ G₂ : TrProp (EventCfg Expr State Event)} :
    Obl.assigned k 1 ⊢ (P ⊨ₜ G₁) -∗ (Q ⊨ₜ G₂) -∗ P -∗
      |={E}=>m untilIGuar N k 1 P Q G₁ G₂ := by
  rw [untilIGuar_unfold]
  unfold untilIGuarPers
  iintro Oa #HG₁ #HG₂ HP
  icases (Obl.assigned_halves k).mp $$ Oa with ⟨Oa, Oa'⟩
  iapply mupd_read
  iintro %h %n %σ %tp %g %i %Ω %W %FW %tc %crashed HI TI MI
  ihave #C := guar_elim P G₁ h n σ tp g i Ω W FW tc crashed $$ HG₁ [HP HI MI]
  · iframe HP HI MI
  icases Obl.assigned_modelInterp_lookup k _ g i Ω W FW n tc crashed $$ [Oa MI] with %hk
  · iframe Oa MI
  obtain ⟨fu, o, hk⟩ := hk
  ihave #EA := modelInterp_eventObl hk $$ MI
  ihave ⟨%es, #HE⟩ := historyInterp_histEvent_now h n σ tp $$ HI
  iframe MI
  ihave HP := untilContent_intro (r' := r') $$ HP
  imod Obl.inv_alloc_assigned E N k (untilContent P r').1 (untilDischarged (Rank.max r r') k G₂)
    $$ Oa' HP with #OI
  iunfold regState at TI
  imod reg_register regEntryInterp (.until (Rank.max r r') N k G₁ G₂) h n σ tp $$ TI [] HI
    with ⟨HI, TI, %j, #Hj⟩
  · iintro %st -
    simp only [regEntryInterp]
    iexists untilContent P r'
    isplitl []
    · iexact OI
    · iapply guar_val (P := P) (untilContent P r') rfl (Rank.le_max_left r r') $$ HG₁
  imodintro
  iframe HI
  isplitl [TI]
  · iunfold regState
    iexact TI
  iframe Oa
  iexists j, n, (σ, tp, es), i, Ω, fu, o
  iframe Hj HE OI HG₁ HG₂ EA
  iexact C

theorem untilI_init {r r' : GF.I} [HasRank P r] [HasRank Q r']
    [InDomain M.toInvGS (Rank.max r r')] :
    Obl.assigned k 1 ⊢ P -∗ |={E}=>m untilI (Expr := Expr) (State := State) N k 1 P Q := by
  rw [untilI_eq]
  iintro Oa HP
  iapply untilIGuar_init $$ Oa [] [] HP
  · iapply guar_canon
  · iapply guar_canon

/-- The obligation and the until at once: `k` is a new child of `p`, added to the bill of `p`,
and the formulas, their ranks and the domain condition are chosen once `k` is known. -/
theorem untilIGuar_alloc (p : Parent) (K B : OblIds) (ℓ : Layer) (μ : Measure) :
    Par.le (GF := GF) p ℓ ⊢ Par.kids p K -∗ Par.bill p B -∗
      |={E}=>m ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.fuel k ℓ μ ∗ Wit.layer k ℓ ∗
        ∀ (E' : CoPset) (N : Namespace) (P Q : IProp GF) (r r' : GF.I) (_ : HasRank P r)
          (_ : HasRank Q r') (_ : InDomain M.toInvGS (Rank.max r r'))
          (G₁ G₂ : TrProp (EventCfg Expr State Event)),
          (P ⊨ₜ G₁) -∗ (Q ⊨ₜ G₂) -∗ P -∗ |={E'}=>m untilIGuar N k 1 P Q G₁ G₂ := by
  iintro Hl Kp HB
  imod Obl.new E p K B ℓ μ $$ Hl Kp HB with ⟨%k, %hk, Kp, HB, Kk, Oa, F, #W⟩
  imodintro
  iexists k
  isplitr
  · ipureintro
    exact hk
  iframe Kp HB Kk F
  isplitr
  · iexact W
  iintro %E' %N' %P' %Q' %r %r' %_ %_ %_ %G₁ %G₂ HG₁ HG₂ HP
  iapply untilIGuar_init $$ Oa HG₁ HG₂ HP

/-- Allocation: a new obligation below `p`, added to the bill of `p`, with its fuel and
witness, and the right to turn it into an until with any formulas. -/
theorem untilI_alloc (p : Parent) (K B : OblIds) (ℓ : Layer) (μ : Measure) :
    Par.le (GF := GF) p ℓ ⊢ Par.kids p K -∗ Par.bill p B -∗
      |={E}=>m ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.fuel k ℓ μ ∗ Wit.layer k ℓ ∗
        ∀ (E' : CoPset) (N : Namespace) (P Q : IProp GF) (r r' : GF.I) (_ : HasRank P r)
          (_ : HasRank Q r') (_ : InDomain M.toInvGS (Rank.max r r')),
          P -∗ |={E'}=>m untilI (Expr := Expr) (State := State) N k 1 P Q := by
  iintro Hl Kp HB
  imod Obl.new E p K B ℓ μ $$ Hl Kp HB with ⟨%k, %hk, Kp, HB, Kk, Oa, F, #W⟩
  imodintro
  iexists k
  isplitr
  · ipureintro
    exact hk
  iframe Kp HB Kk F
  isplitr
  · iexact W
  iintro %E' %N' %P' %Q' %r %r' %_ %_ %_ HP
  iapply untilI_init $$ Oa HP

/-! ### Done untils -/

/-- A done until from a fresh obligation: `k`, a childless child of `p`, is discharged at once
with `Q` at hand. -/
theorem untilIDoneGuar_init {r' : GF.I} [HasRank Q r'] {G₂ : TrProp (EventCfg Expr State Event)}
    (p : Parent) (K : OblIds) (hk : k ∈ K) :
    Obl.assigned k 1 ⊢ Par.kids p K -∗ oblKids k ∅ -∗ (Q ⊨ₜ G₂) -∗ Q -∗
      |={E}=>m untilIDoneGuar k Q G₂ ∗ Par.kids p (K.erase k) := by
  rw [untilIDoneGuar_unfold]
  iintro Oa Kp Kk #HG₂ HQ
  imod Obl.discharge_leaf E p K k hk $$ Kp Kk Oa with ⟨Kp, #D⟩
  imodintro
  iframe HQ Kp
  isplitr
  · iexact D
  · iexact HG₂

theorem untilIDone_init {r' : GF.I} [HasRank Q r'] (p : Parent) (K : OblIds) (hk : k ∈ K) :
    Obl.assigned k 1 ⊢ Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
      |={E}=>m untilIDone (Expr := Expr) (State := State) k Q ∗ Par.kids p (K.erase k) := by
  rw [untilIDone_eq]
  iintro Oa Kp Kk HQ
  iapply untilIDoneGuar_init p K hk $$ Oa Kp Kk [] HQ
  iapply guar_canon

theorem untilIDoneGuar_elim {r' : GF.I} [HasRank Q r'] {G₂ : TrProp (EventCfg Expr State Event)} :
    untilIDoneGuar k Q G₂ ⊢ Q ∗ Obl.discharged k := by
  rw [untilIDoneGuar_unfold]
  iintro ⟨HQ, D, -⟩
  iframe HQ D

theorem untilIDone_elim {r' : GF.I} [HasRank Q r'] :
    untilIDone (Expr := Expr) (State := State) k Q ⊢ Q ∗ Obl.discharged k := by
  rw [untilIDone_eq]; exact untilIDoneGuar_elim

/-! ### Discharge -/

/-- Opening the invariant of an until held in full: its content with the whole assignment of
`k`; after the closing, the half of the assignment kept rebuilds the until. -/
theorem untilIGuar_acc_assigned {r r' : GF.I} [HasRank P r] [HasRank Q r']
    [InDomain M.toInvGS (Rank.max r r')] {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hN : ↑N ⊆ E) :
    untilIGuar N k 1 P Q G₁ G₂ ⊢ |={E, E \ ↑N}=> (Obl.assigned k 1 ∗ P) ∗ (Q ⊨ₜ G₂) ∗
      (Obl.variant k P (untilDischarged (Rank.max r r') k G₂) ={E \ ↑N, E}=∗
        Obl.assigned k (Qp.half 1) -∗ untilIGuar N k 1 P Q G₁ G₂) := by
  rw [untilIGuar_unfold]
  iintro ⟨Oa, #U⟩
  ihave #OI := untilIGuarPers_inv N k P Q G₁ G₂ $$ U
  icases untilIGuarPers_guar N k P Q G₁ G₂ $$ U with ⟨-, #HG₂⟩
  imod Obl.inv_acc_assigned E N k (untilContent P r').1 (untilDischarged (Rank.max r r') k G₂) hN
    $$ OI with H
  icases H $$ %(Qp.half 1) Oa with ⟨H, ACC⟩
  imodintro
  isplitl [H]
  · icases H with ⟨Oa₁, Oa₂, HP⟩
    isplitl [Oa₁ Oa₂]
    · iapply (Obl.assigned_halves k).mpr
      iframe Oa₁ Oa₂
    · iapply untilContent_elim (r' := r') $$ HP
  iframe HG₂
  iintro V
  imod ACC $$ [V] with -
  · iapply variant_untilContent.2 $$ V
  imodintro
  iintro Oa
  iframe Oa U

/-- The record of the right formula of a discharged obligation at the current position, from
`Q`, which is given back; the record is taken at any rank above the rank of `Q`. -/
theorem untilIGuar_record_discharged {r' s : GF.I} [HasRank Q r']
    {G₂ : TrProp (EventCfg Expr State Event)} (E : CoPset) (hs : r' ≤ s) :
    (Q ⊨ₜ G₂) ⊢ Obl.discharged k -∗ Q -∗ |={E}=>m Q ∗ untilDischarged s k G₂ := by
  iintro #HG₂ #D HQ
  iapply mupd_read
  iintro %h %n %σ %tp %g %i %Ω %W %FW %tc %crashed HI TI MI
  ihave #TQ := guar_elim Q G₂ h n σ tp g i Ω W FW tc crashed $$ HG₂ [HI MI HQ]
  · iframe HI MI HQ
  icases Obl.discharged_modelInterp_lookup k g i Ω W FW n tc crashed $$ [D MI] with %hkd
  · iframe D MI
  ihave #EF := modelInterp_eventObl hkd $$ MI
  iframe MI
  imodintro
  iframe HI TI HQ
  iunfold untilDischarged
  iexists n, i, Ω
  iframe EF
  iapply recordAt_mono_rank hs $$ TQ

/-- The discharge of an until whose invariant is open, at any mask, with `Q`, which is given back
with the content that closes the invariant. -/
theorem untilIGuar_discharge_opened {r' s : GF.I} [HasRank Q r']
    {G₂ : TrProp (EventCfg Expr State Event)} (E : CoPset) (p : Parent) (K : OblIds) (hk : k ∈ K)
    (hs : r' ≤ s) :
    (Q ⊨ₜ G₂) ⊢ Obl.assigned k 1 -∗ Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
      |={E}=>m Q ∗ Par.kids p (K.erase k) ∗ Obl.discharged k ∗
        Obl.variant k P (untilDischarged s k G₂) := by
  iintro #HG₂ Oa Kp Kk HQ
  imod Obl.discharge_leaf E p K k hk $$ Kp Kk Oa with ⟨Kp, #D⟩
  imod untilIGuar_record_discharged E hs $$ HG₂ D HQ with ⟨HQ, #R⟩
  imodintro
  iframe HQ Kp D
  iapply (Obl.variant_unfold k P _).2
  iright
  iframe D R

theorem untilI_acc_assigned {r r' : GF.I} [HasRank P r] [HasRank Q r']
    [InDomain M.toInvGS (Rank.max r r')] (hN : ↑N ⊆ E) :
    untilI (Expr := Expr) (State := State) N k 1 P Q ⊢ |={E, E \ ↑N}=> (Obl.assigned k 1 ∗ P) ∗
      (Obl.variant k P
          (untilDischarged (Rank.max r r') k (TrProp.canon (Expr := Expr) (State := State) Q))
        ={E \ ↑N, E}=∗ Obl.assigned k (Qp.half 1) -∗
          untilI (Expr := Expr) (State := State) N k 1 P Q) := by
  rw [untilI_eq]
  iintro U
  imod untilIGuar_acc_assigned hN $$ U with ⟨H, -, ACC⟩
  imodintro
  iframe H ACC

theorem untilI_record_discharged {r' s : GF.I} [HasRank Q r'] (E : CoPset) (hs : r' ≤ s) :
    Obl.discharged k ⊢ Q -∗
      |={E}=>m Q ∗ untilDischarged s k (TrProp.canon (Expr := Expr) (State := State) Q) :=
  (emp_sep.2.trans (sep_mono_left (guar_canon Q))).trans
    (wand_elim (untilIGuar_record_discharged E hs))

theorem untilI_discharge_opened {r' s : GF.I} [HasRank Q r'] (E : CoPset) (p : Parent)
    (K : OblIds) (hk : k ∈ K) (hs : r' ≤ s) :
    Obl.assigned k 1 ⊢ Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
      |={E}=>m Q ∗ Par.kids p (K.erase k) ∗ Obl.discharged k ∗
        Obl.variant k P (untilDischarged s k (TrProp.canon (Expr := Expr) (State := State) Q)) :=
  (emp_sep.2.trans (sep_mono_left (guar_canon Q))).trans
    (wand_elim (untilIGuar_discharge_opened E p K hk hs))

/-- The invariant of `finallyI N k q Q` is at the rank of `Q`. -/
private theorem finallyI_inDomain {r' : GF.I} [i : InDomain M.toInvGS r'] :
    InDomain M.toInvGS (Rank.max Rank.zero r') := by
  rw [Rank.max_zero_left]; exact i

theorem finallyI_acc_assigned {r' : GF.I} [HasRank Q r'] [InDomain M.toInvGS r'] (hN : ↑N ⊆ E) :
    finallyI (Expr := Expr) (State := State) N k 1 Q ⊢ |={E, E \ ↑N}=> Obl.assigned k 1 ∗
      (Obl.variant k iprop(True)
          (untilDischarged r' k (TrProp.canon (Expr := Expr) (State := State) Q))
        ={E \ ↑N, E}=∗ Obl.assigned k (Qp.half 1) -∗
          finallyI (Expr := Expr) (State := State) N k 1 Q) := by
  have := finallyI_inDomain (M := M) (r' := r')
  have h := untilI_acc_assigned (Expr := Expr) (State := State) (P := iprop(True)) (Q := Q)
    (N := N) (k := k) hN
  rw [Rank.max_zero_left] at h
  unfold finallyI
  iintro U
  imod h $$ U with ⟨⟨Oa, -⟩, ACC⟩
  imodintro
  iframe Oa ACC

theorem finallyI_discharge_opened {r' s : GF.I} [HasRank Q r'] (E : CoPset) (p : Parent)
    (K : OblIds) (hk : k ∈ K) (hs : r' ≤ s) :
    Obl.assigned k 1 ⊢ Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
      |={E}=>m Q ∗ Par.kids p (K.erase k) ∗ Obl.discharged k ∗
        Obl.variant k iprop(True)
          (untilDischarged s k (TrProp.canon (Expr := Expr) (State := State) Q)) :=
  untilI_discharge_opened E p K hk hs

/-- Discharge: `P` is taken out, and once `Q` holds the until becomes a done until. -/
theorem untilIGuar_discharge_done {r r' : GF.I} [HasRank P r] [HasRank Q r']
    [InDomain M.toInvGS (Rank.max r r')] {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hN : ↑N ⊆ E) :
    untilIGuar N k 1 P Q G₁ G₂ ⊢ |={E, E \ ↑N}=> (P ∗
      ∀ (p : Parent) (K : OblIds), ⌜k ∈ K⌝ → Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
        ∀ E' : CoPset, |={E'}=>m |={E \ ↑N, E}=>
          (untilIDoneGuar k Q G₂ ∗ Par.kids p (K.erase k))) := by
  iintro U
  imod untilIGuar_acc_assigned hN $$ U with ⟨H, #HG₂, ACC⟩
  imodintro
  icases H with ⟨Oa, HP⟩
  iframe HP
  iintro %p %K %hk Kp Kk HQ %E'
  imod untilIGuar_discharge_opened (P := P) E' p K hk (Rank.le_max_right r r') $$ HG₂ Oa Kp Kk HQ
    with ⟨HQ, Kp, #D, V⟩
  imodintro
  imod ACC $$ V with -
  imodintro
  iframe Kp
  iunfold untilIDoneGuar
  iframe HQ
  isplitr
  · iexact D
  · iexact HG₂

theorem untilI_discharge_done {r r' : GF.I} [HasRank P r] [HasRank Q r']
    [InDomain M.toInvGS (Rank.max r r')] (hN : ↑N ⊆ E) :
    untilI (Expr := Expr) (State := State) N k 1 P Q ⊢ |={E, E \ ↑N}=> (P ∗
      ∀ (p : Parent) (K : OblIds), ⌜k ∈ K⌝ → Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
        ∀ E' : CoPset, |={E'}=>m |={E \ ↑N, E}=>
          (untilIDone (Expr := Expr) (State := State) k Q ∗ Par.kids p (K.erase k))) := by
  rw [untilI_eq, untilIDone_eq]; exact untilIGuar_discharge_done hN

/-- Discharge: `P` is taken out, and once `Q` holds `k` is discharged and `Q` is given back. -/
theorem untilIGuar_discharge {r r' : GF.I} [HasRank P r] [HasRank Q r']
    [InDomain M.toInvGS (Rank.max r r')] {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hN : ↑N ⊆ E) :
    untilIGuar N k 1 P Q G₁ G₂ ⊢ |={E, E \ ↑N}=> (P ∗
      ∀ (p : Parent) (K : OblIds), ⌜k ∈ K⌝ → Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
        ∀ E' : CoPset, |={E'}=>m |={E \ ↑N, E}=>
          (Q ∗ Par.kids p (K.erase k) ∗ Obl.discharged k)) := by
  iintro U
  imod untilIGuar_discharge_done hN $$ U with H
  imodintro
  icases H with ⟨HP, H⟩
  iframe HP
  iintro %p %K %hk Kp Kk HQ %E'
  imod H $$ %p %K %hk Kp Kk HQ %E' with H
  imodintro
  imod H with ⟨D, Kp⟩
  imodintro
  icases untilIDoneGuar_elim $$ D with ⟨HQ, Dk⟩
  iframe HQ Kp Dk

/-- Discharge: open the until, then discharge the leaf obligation `k` with `Q`. -/
theorem untilI_discharge {r r' : GF.I} [HasRank P r] [HasRank Q r']
    [InDomain M.toInvGS (Rank.max r r')] (hN : ↑N ⊆ E) :
    untilI (Expr := Expr) (State := State) N k 1 P Q ⊢ |={E, E \ ↑N}=> (P ∗
      ∀ (p : Parent) (K : OblIds), ⌜k ∈ K⌝ → Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
        ∀ E' : CoPset, |={E'}=>m |={E \ ↑N, E}=>
          (Q ∗ Par.kids p (K.erase k) ∗ Obl.discharged k)) := by
  rw [untilI_eq]; exact untilIGuar_discharge hN

end Rules

end Lantana

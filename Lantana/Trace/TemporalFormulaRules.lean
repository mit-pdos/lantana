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
`untilIGuarPers_discharge_drop`, `untilIGuarPers_discharge_forest_threads`). Allocation and
discharge register the records they make.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Iris.Std LawfulPartialMap
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS Idx GF.G]
  [TemporalGS Expr State Event GF.I GF.G] [StateInterp Expr State Event (IProp GF)]
  [Fairness.Assumptions Idx Expr State]

section Rules
variable {E : CoPset} {N : Namespace} {k : OblId} {q : Qp} {P Q : IProp GF}

/-! ## Always -/

section
variable [TemporalInterp Expr State Event (IProp GF)]

omit [TemporalInterp Expr State Event (IProp GF)] [StateInterp Expr State Event (IProp GF)] in
theorem alwaysIGuar_acc {s : GF.I} [HasRank P s]
    {G : TrProp (EventCfg Expr State Event)} (hN : ↑N ⊆ E) :
    alwaysIGuar N P G ⊢ |={E, E \ ↑N}=> P ∗ (P ={E \ ↑N, E}=∗ True) :=
  (alwaysIGuar_inv N P G).trans (wand_entails (inv_acc hN))

omit [TemporalInterp Expr State Event (IProp GF)] in
theorem alwaysIAs_acc {s r : GF.I} [HasRank P s] {V : IProp GF}
    [HasRank V r] (hN : ↑N ⊆ E) :
    alwaysIAs (Expr := Expr) (State := State) N P V ⊢
      |={E, E \ ↑N}=> P ∗ (P ={E \ ↑N, E}=∗ True) := by
  rw [alwaysIAs_eq]; exact alwaysIGuar_acc hN

omit [TemporalInterp Expr State Event (IProp GF)] in
theorem alwaysI_acc {s : GF.I} [HasRank P s] (hN : ↑N ⊆ E) :
    alwaysI (Expr := Expr) (State := State) N P ⊢
      |={E, E \ ↑N}=> P ∗ (P ={E \ ↑N, E}=∗ True) := by
  rw [alwaysI_eq]; exact alwaysIGuar_acc hN

/-! ### Proof-mode integration: `iinv` opens the always formulas like invariants -/

instance intoInv_alwaysIGuar (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : IntoInv (alwaysIGuar N P G) N := {}

set_option synthInstance.checkSynthOrder false in
instance intoAcc_alwaysIGuar (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) (E : CoPset) :
    IntoAcc (X := Unit) (alwaysIGuar N P G) (↑N ⊆ E) iprop(True)
      (FUpd.fupd E (E \ ↑N)) (FUpd.fupd (E \ ↑N) E) (fun _ => P) (fun _ => P)
      (fun _ => none) where
  into_acc := fun hN => by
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
      (↑N ⊆ E) iprop(True) (FUpd.fupd E (E \ ↑N))
      (FUpd.fupd (E \ ↑N) E) (fun _ => P) (fun _ => P) (fun _ => none) where
  into_acc := by
    rw [alwaysIAs_eq]
    exact (intoAcc_alwaysIGuar N P _ E).into_acc

instance intoInv_alwaysI (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] :
    IntoInv (alwaysI (Expr := Expr) (State := State) N P) N := {}

set_option synthInstance.checkSynthOrder false in
instance intoAcc_alwaysI (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] (E : CoPset) :
    IntoAcc (X := Unit) (alwaysI (Expr := Expr) (State := State) N P)
      (↑N ⊆ E) iprop(True) (FUpd.fupd E (E \ ↑N))
      (FUpd.fupd (E \ ↑N) E) (fun _ => P) (fun _ => P) (fun _ => none) where
  into_acc := by
    rw [alwaysI_eq]
    exact (intoAcc_alwaysIGuar N P _ E).into_acc

end

/-! ### Registration and allocation

At a temporal layer that registers entries (`TemporalRegister`), such as the registry state
(`regTemporalInterp_register`). -/

section Register
variable [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF]

/-- Registering an existing invariant, with the guarantee of its content. -/
theorem alwaysIGuar_register {s : GF.I} [HasRank P s]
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
  imod temporalInterp_register (.always s N G) h n σ tp
    $$ TI [] HI with ⟨HI, TI, %j, #Hj⟩
  · iintro %st -
    simp only [regEntryInterp]
    iexists s, ⟨P, HasRank.fits⟩
    isplitl []
    · iexact Hinv
    · iexact HG
  imod temporalInterp_register (.record s G) h n σ tp
    $$ TI [] HI with ⟨HI, TI, %j', #Hj'⟩
  · iintro %st -
    simp only [regEntryInterp]
    iexact C
  imodintro
  iframe HI TI
  iexists j, j', n, (σ, tp, es)
  iframe Hj Hj' HE Hinv

/-- Registering an existing invariant, read as a consequence `V` of its content. -/
theorem alwaysI_register {s r : GF.I} [HasRank P s] {V : IProp GF}
    [HasRank V r] (hN : ↑N ⊆ E) (hV : r ≤ s) :
    inv N P ⊢ □ (P -∗ V) -∗ |={E}=>m alwaysIAs (Expr := Expr) (State := State) N P V := by
  rw [alwaysIAs_eq]
  iintro #Hinv #HPV
  iapply alwaysIGuar_register hN $$ Hinv []
  iapply guar_mono hV $$ HPV
  iapply guar_canon

theorem alwaysIGuar_alloc {s : GF.I} [HasRank P s]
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
  imod temporalInterp_register (.always s N G) h n σ tp
    $$ TI [] HI with ⟨HI, TI, %j, #Hj⟩
  · iintro %st -
    simp only [regEntryInterp]
    iexists s, ⟨P, HasRank.fits⟩
    isplitl []
    · iexact Hinv
    · iexact HG
  imod temporalInterp_register (.record s G) h n σ tp
    $$ TI [] HI with ⟨HI, TI, %j', #Hj'⟩
  · iintro %st -
    simp only [regEntryInterp]
    iexact C
  imodintro
  iframe HI TI
  iexists j, j', n, (σ, tp, es)
  iframe Hj Hj' HE Hinv

theorem alwaysI_alloc {s : GF.I} [HasRank P s] :
    P ⊢ |={E}=>m alwaysI (Expr := Expr) (State := State) N P := by
  rw [alwaysI_eq]
  iintro HP
  iapply alwaysIGuar_alloc $$ [] HP
  iapply guar_canon

end Register

/-! ## Until -/

section
variable [TemporalInterp Expr State Event (IProp GF)]

/-! ### Fractions -/

omit [TemporalInterp Expr State Event (IProp GF)] in
theorem untilIGuar_frac_split {s r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} {q₁ q₂ : Qp} (h : q = q₁ + q₂) :
    untilIGuar s N k q P Q G₁ G₂ ⊢
      untilIGuar s N k q₁ P Q G₁ G₂ ∗ untilIGuar s N k q₂ P Q G₁ G₂ := by
  subst h
  exact ((untilIGuar_fractional s N k P Q G₁ G₂).fractional q₁ q₂).mp

omit [TemporalInterp Expr State Event (IProp GF)] in
theorem untilIGuar_frac_add {s s' r r₁ : GF.I} [HasRank P r]
    {G₁ G₂ G₁' G₂' : TrProp (EventCfg Expr State Event)} {q₁ q₂ : Qp} {P' Q' : IProp GF}
    [HasRank P' r₁] (h : q = q₁ + q₂) :
    untilIGuar s N k q₁ P Q G₁ G₂ ⊢ untilIGuar s' N k q₂ P' Q' G₁' G₂' -∗
      untilIGuar s N k q P Q G₁ G₂ := by
  subst h
  simp only [untilIGuar_unfold]
  rw [Model.Qp.half_add, ((Obl.assigned_fractional k).fractional q₁.half q₂.half).to_eq]
  iintro ⟨A₁, %hQ, #U⟩ ⟨A₂, -⟩
  iframe A₁ A₂ U
  ipureintro
  exact hQ

omit [TemporalInterp Expr State Event (IProp GF)] in
theorem untilI_frac_split {r r' : GF.I} [HasRank P r] [HasRank Q r'] {q₁ q₂ : Qp}
    (h : q = q₁ + q₂) :
    untilI (Expr := Expr) (State := State) N k q P Q ⊢
      untilI (Expr := Expr) (State := State) N k q₁ P Q ∗
        untilI (Expr := Expr) (State := State) N k q₂ P Q := by
  simp only [untilI_eq]; exact untilIGuar_frac_split h

omit [TemporalInterp Expr State Event (IProp GF)] in
theorem untilI_frac_add {r r' r₁ r₁' : GF.I} [HasRank P r] [HasRank Q r'] {q₁ q₂ : Qp}
    {P' Q' : IProp GF} [HasRank P' r₁] [HasRank Q' r₁'] (h : q = q₁ + q₂) :
    untilI (Expr := Expr) (State := State) N k q₁ P Q ⊢
      untilI (Expr := Expr) (State := State) N k q₂ P' Q' -∗
        untilI (Expr := Expr) (State := State) N k q P Q := by
  simp only [untilI_eq]; exact untilIGuar_frac_add h

end

/-! ### Allocation -/

section Register
variable [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF]

/-- The persistent part of an until on the obligation `k`, held in full, at the level `s`,
registered with the guarantee of its left formula; half of the assignment is kept. -/
theorem untilIGuarPers_init {s r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} :
    Obl.assigned k 1 ⊢ (P ⊨ₜ[s] G₁) -∗ P -∗
      |={E}=>m Obl.assigned k (Qp.half 1) ∗ untilIGuarPers s N k P G₁ G₂ := by
  unfold untilIGuarPers
  iintro Oa #HG₁ HP
  icases (Obl.assigned_halves k).mp $$ Oa with ⟨Oa, Oa'⟩
  iapply mupd_read
  iintro %h %n %σ %tp %g %i %Ω %W %FW %tc %crashed HI TI MI
  ihave #C := guarAt_elim s P G₁ h n σ tp g i Ω W FW tc crashed $$ HG₁ [HP HI MI]
  · iframe HP HI MI
  icases Obl.assigned_modelInterp_lookup k _ g i Ω W FW n tc crashed $$ [Oa MI] with %hk
  · iframe Oa MI
  obtain ⟨fu, o, hk⟩ := hk
  ihave #EA := modelInterp_eventObl hk $$ MI
  ihave ⟨%es, #HE⟩ := historyInterp_histEvent_now h n σ tp $$ HI
  iframe MI
  imod Obl.inv_alloc_assigned E N k P (untilDischarged s k G₂) $$ Oa' HP with #OI
  imod temporalInterp_register (.until s N k G₁ G₂) h n σ tp $$ TI [] HI
    with ⟨HI, TI, %j, #Hj⟩
  · iintro %st -
    simp only [regEntryInterp]
    iexists r, ⟨P, HasRank.fits⟩
    isplitl []
    · iexact OI
    · iexact HG₁
  imod temporalInterp_register (.record s G₁) h n σ tp $$ TI [] HI
    with ⟨HI, TI, %j', #Hj'⟩
  · iintro %st -
    simp only [regEntryInterp]
    iexact C
  imodintro
  iframe HI TI Oa
  iexists j, j', n, (σ, tp, es), i, Ω, fu, o
  iframe Hj Hj' HE OI EA

/-- An until on the obligation `k`, held in full, at the level `s`, registered with the
guarantee of its left formula, given the validity of the guarantee of its right formula. -/
theorem untilIGuar_init {s r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} (hQ : ⊢ Q ⊨ₜ[s] G₂) :
    Obl.assigned k 1 ⊢ (P ⊨ₜ[s] G₁) -∗ P -∗ |={E}=>m untilIGuar s N k 1 P Q G₁ G₂ := by
  rw [untilIGuar_unfold]
  iintro Oa #HG₁ HP
  imod untilIGuarPers_init (G₂ := G₂) $$ Oa HG₁ HP with ⟨Oa, #U⟩
  imodintro
  iframe Oa U
  ipureintro
  exact hQ

theorem untilI_init {r r' m : GF.I} [HasRank P r] [HasRank Q r']
    [RankEq (Rank.max r r') m] :
    Obl.assigned k 1 ⊢ P -∗ |={E}=>m untilI (Expr := Expr) (State := State) N k 1 P Q := by
  rw [untilI_eq]
  iintro Oa HP
  iapply untilIGuar_init (guarAt_canon_of_le Q (Rank.le_max_right r r')) $$ Oa [] HP
  iapply guarAt_canon_of_le P (Rank.le_max_left r r')

/-- The obligation and the until at once: `k` is a new child of `p`, added to the bill of `p`,
and the formulas and their ranks are chosen once `k` is known. -/
theorem untilIGuar_alloc (p : Parent) (K B : OblIds) (ℓ : Layer) (μ : Measure) :
    Par.le (PROP := IProp GF) p ℓ ⊢ Par.kids p K -∗ Par.bill p B -∗
      |={E}=>m ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.fuel k ℓ μ ∗ Wit.layer k ℓ ∗
        ∀ (E' : CoPset) (N : Namespace) (s : GF.I) (P Q : IProp GF) (r : GF.I)
          (_ : HasRank P r) (G₁ G₂ : TrProp (EventCfg Expr State Event)),
          ⌜⊢ Q ⊨ₜ[s] G₂⌝ -∗ (P ⊨ₜ[s] G₁) -∗ P -∗ |={E'}=>m untilIGuar s N k 1 P Q G₁ G₂ := by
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
  iintro %E' %N' %s %P' %Q' %r %_ %G₁ %G₂ %hQ HG₁ HP
  iapply untilIGuar_init hQ $$ Oa HG₁ HP

/-- Allocation: a new obligation below `p`, added to the bill of `p`, with its fuel and
witness, and the right to turn it into an until with any formulas. -/
theorem untilI_alloc (p : Parent) (K B : OblIds) (ℓ : Layer) (μ : Measure) :
    Par.le (PROP := IProp GF) p ℓ ⊢ Par.kids p K -∗ Par.bill p B -∗
      |={E}=>m ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.fuel k ℓ μ ∗ Wit.layer k ℓ ∗
        ∀ (E' : CoPset) (N : Namespace) (P Q : IProp GF) (r r' m : GF.I) (_ : HasRank P r)
          (_ : HasRank Q r') (_ : RankEq (Rank.max r r') m),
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
  iintro %E' %N' %P' %Q' %r %r' %m %_ %_ %_ HP
  iapply untilI_init $$ Oa HP

end Register

/-! ### Done untils -/

section
variable [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF]

omit [TemporalRegister Expr State Event GF] in
/-- A done until from a fresh obligation: `k`, a childless child of `p`, is discharged at once
with `Q` at hand. -/
theorem untilIDoneGuar_init {s : GF.I} {G₂ : TrProp (EventCfg Expr State Event)}
    (p : Parent) (K : OblIds) (hk : k ∈ K) (hQ : ⊢ Q ⊨ₜ[s] G₂) :
    Obl.assigned k 1 ⊢ Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
      |={E}=>m untilIDoneGuar s k Q G₂ ∗ Par.kids p (K.erase k) := by
  rw [untilIDoneGuar_unfold]
  iintro Oa Kp Kk HQ
  imod Obl.discharge_leaf E p K k hk $$ Kp Kk Oa with ⟨Kp, #D⟩
  imodintro
  iframe HQ Kp D
  ipureintro
  exact hQ

omit [TemporalRegister Expr State Event GF] in
theorem untilIDone_init {r' : GF.I} [HasRank Q r'] (p : Parent) (K : OblIds) (hk : k ∈ K) :
    Obl.assigned k 1 ⊢ Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
      |={E}=>m untilIDone (Expr := Expr) (State := State) k Q ∗ Par.kids p (K.erase k) := by
  rw [untilIDone_eq]
  exact untilIDoneGuar_init p K hk (guar_canon Q)

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
theorem untilIDoneGuar_elim {s : GF.I} {G₂ : TrProp (EventCfg Expr State Event)} :
    untilIDoneGuar s k Q G₂ ⊢ Q ∗ Obl.discharged k := by
  rw [untilIDoneGuar_unfold]
  iintro ⟨HQ, D, -⟩
  iframe HQ D

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
theorem untilIDone_elim {r' : GF.I} [HasRank Q r'] :
    untilIDone (Expr := Expr) (State := State) k Q ⊢ Q ∗ Obl.discharged k := by
  rw [untilIDone_eq]; exact untilIDoneGuar_elim

/-! ### Discharge -/

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
/-- Opening the invariant of an until held in full: its content with the whole assignment of
`k`; after the closing, the half of the assignment kept rebuilds the until. -/
theorem untilIGuar_acc_assigned {s r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} (hN : ↑N ⊆ E) :
    untilIGuar s N k 1 P Q G₁ G₂ ⊢ |={E, E \ ↑N}=> (Obl.assigned k 1 ∗ P) ∗ ⌜⊢ Q ⊨ₜ[s] G₂⌝ ∗
      (Obl.variant k P (untilDischarged s k G₂) ={E \ ↑N, E}=∗
        Obl.assigned k (Qp.half 1) -∗ untilIGuar s N k 1 P Q G₁ G₂) := by
  rw [untilIGuar_unfold]
  iintro ⟨Oa, %hQ, #U⟩
  ihave #OI := untilIGuarPers_inv s N k P G₁ G₂ $$ U
  imod Obl.inv_acc_assigned E N k P (untilDischarged s k G₂) hN $$ OI with H
  icases H $$ %(Qp.half 1) Oa with ⟨H, ACC⟩
  imodintro
  isplitl [H]
  · icases H with ⟨Oa₁, Oa₂, HP⟩
    iframe HP
    iapply (Obl.assigned_halves k).mpr
    iframe Oa₁ Oa₂
  isplitr
  · ipureintro
    exact hQ
  iintro V
  imod ACC $$ V with -
  imodintro
  iintro Oa
  iframe Oa U
  ipureintro
  exact hQ

/-- The record of the right formula of a discharged obligation at the current position,
registered from `Q`, which is given back. -/
theorem untilIGuar_record_discharged {s : GF.I} {G₂ : TrProp (EventCfg Expr State Event)}
    (E : CoPset) :
    (Q ⊨ₜ[s] G₂) ⊢ Obl.discharged k -∗ Q -∗ |={E}=>m Q ∗ untilDischarged s k G₂ := by
  iintro #HG₂ #D HQ
  iapply mupd_read
  iintro %h %n %σ %tp %g %i %Ω %W %FW %tc %crashed HI TI MI
  ihave #TQ := guarAt_elim s Q G₂ h n σ tp g i Ω W FW tc crashed $$ HG₂ [HI MI HQ]
  · iframe HI MI HQ
  icases Obl.discharged_modelInterp_lookup k g i Ω W FW n tc crashed $$ [D MI] with %hkd
  · iframe D MI
  ihave #EF := modelInterp_eventObl hkd $$ MI
  iframe MI
  imod temporalInterp_register (.record s G₂) h n σ tp $$ TI [] HI
    with ⟨HI, TI, %j, #Hj⟩
  · iintro %st -
    simp only [regEntryInterp]
    iexact TQ
  imodintro
  iframe HI TI HQ
  iunfold untilDischarged
  iexists n, i, j, Ω
  iframe EF Hj

/-- The discharge of an until whose invariant is open, at any mask, with `Q`, which is given back
with the content that closes the invariant. -/
theorem untilIGuar_discharge_opened {s : GF.I} {G₂ : TrProp (EventCfg Expr State Event)}
    (E : CoPset) (p : Parent) (K : OblIds) (hk : k ∈ K) :
    (Q ⊨ₜ[s] G₂) ⊢ Obl.assigned k 1 -∗ Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
      |={E}=>m Q ∗ Par.kids p (K.erase k) ∗ Obl.discharged k ∗
        Obl.variant k P (untilDischarged s k G₂) := by
  iintro #HG₂ Oa Kp Kk HQ
  imod Obl.discharge_leaf E p K k hk $$ Kp Kk Oa with ⟨Kp, #D⟩
  imod untilIGuar_record_discharged E $$ HG₂ D HQ with ⟨HQ, #R⟩
  imodintro
  iframe HQ Kp D
  iapply (Obl.variant_unfold k P _).2
  iright
  iframe D R

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
theorem untilI_acc_assigned {r r' m : GF.I} [HasRank P r] [HasRank Q r']
    [e : RankEq (Rank.max r r') m] (hN : ↑N ⊆ E) :
    untilI (Expr := Expr) (State := State) N k 1 P Q ⊢ |={E, E \ ↑N}=> (Obl.assigned k 1 ∗ P) ∗
      (Obl.variant k P
          (untilDischarged m k (TrProp.canon (Expr := Expr) (State := State) Q))
        ={E \ ↑N, E}=∗ Obl.assigned k (Qp.half 1) -∗
          untilI (Expr := Expr) (State := State) N k 1 P Q) := by
  obtain ⟨rfl⟩ := e
  rw [untilI_eq]
  iintro U
  imod untilIGuar_acc_assigned hN $$ U with ⟨H, -, ACC⟩
  imodintro
  iframe H ACC

theorem untilI_record_discharged {r' s : GF.I} [HasRank Q r'] (E : CoPset) (hs : r' ≤ s) :
    Obl.discharged k ⊢ Q -∗
      |={E}=>m Q ∗ untilDischarged s k (TrProp.canon (Expr := Expr) (State := State) Q) :=
  (emp_sep.2.trans (sep_mono_left (guarAt_canon_of_le Q hs))).trans
    (wand_elim (untilIGuar_record_discharged E))

theorem untilI_discharge_opened {r' s : GF.I} [HasRank Q r'] (E : CoPset) (p : Parent)
    (K : OblIds) (hk : k ∈ K) (hs : r' ≤ s) :
    Obl.assigned k 1 ⊢ Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
      |={E}=>m Q ∗ Par.kids p (K.erase k) ∗ Obl.discharged k ∗
        Obl.variant k P (untilDischarged s k (TrProp.canon (Expr := Expr) (State := State) Q)) :=
  (emp_sep.2.trans (sep_mono_left (guarAt_canon_of_le Q hs))).trans
    (wand_elim (untilIGuar_discharge_opened E p K hk))

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
theorem finallyI_acc_assigned {r' : GF.I} [HasRank Q r'] (hN : ↑N ⊆ E) :
    finallyI (Expr := Expr) (State := State) N k 1 Q ⊢ |={E, E \ ↑N}=> Obl.assigned k 1 ∗
      (Obl.variant k iprop(True)
          (untilDischarged r' k (TrProp.canon (Expr := Expr) (State := State) Q))
        ={E \ ↑N, E}=∗ Obl.assigned k (Qp.half 1) -∗
          finallyI (Expr := Expr) (State := State) N k 1 Q) := by
  unfold finallyI
  iintro U
  imod untilI_acc_assigned hN $$ U with ⟨⟨Oa, -⟩, ACC⟩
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
theorem untilIGuar_discharge_done {s r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} (hN : ↑N ⊆ E) :
    untilIGuar s N k 1 P Q G₁ G₂ ⊢ |={E, E \ ↑N}=> (P ∗
      ∀ (p : Parent) (K : OblIds), ⌜k ∈ K⌝ → Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
        ∀ E' : CoPset, |={E'}=>m |={E \ ↑N, E}=>
          (untilIDoneGuar s k Q G₂ ∗ Par.kids p (K.erase k))) := by
  iintro U
  imod untilIGuar_acc_assigned hN $$ U with ⟨H, %hQ, ACC⟩
  imodintro
  icases H with ⟨Oa, HP⟩
  iframe HP
  iintro %p %K %hk Kp Kk HQ %E'
  imod untilIGuar_discharge_opened (P := P) E' p K hk $$ [] Oa Kp Kk HQ
    with ⟨HQ, Kp, #D, V⟩
  · iapply hQ
  imodintro
  imod ACC $$ V with -
  imodintro
  iframe Kp
  iunfold untilIDoneGuar
  iframe HQ D
  ipureintro
  exact hQ

theorem untilI_discharge_done {r r' m : GF.I} [HasRank P r] [HasRank Q r']
    [RankEq (Rank.max r r') m] (hN : ↑N ⊆ E) :
    untilI (Expr := Expr) (State := State) N k 1 P Q ⊢ |={E, E \ ↑N}=> (P ∗
      ∀ (p : Parent) (K : OblIds), ⌜k ∈ K⌝ → Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
        ∀ E' : CoPset, |={E'}=>m |={E \ ↑N, E}=>
          (untilIDone (Expr := Expr) (State := State) k Q ∗ Par.kids p (K.erase k))) := by
  have hD : untilIDoneGuar (Expr := Expr) (State := State) (Rank.max r r') k Q
      (TrProp.canon Q) ⊢ untilIDoneGuar r' k Q (TrProp.canon Q) := by
    rw [untilIDoneGuar_unfold, untilIDoneGuar_unfold]
    exact sep_mono_right (sep_mono_right (pure_mono fun _ => guar_canon Q))
  rw [untilI_eq, untilIDone_eq]
  iintro U
  imod untilIGuar_discharge_done hN $$ U with ⟨HP, H⟩
  imodintro
  iframe HP
  iintro %p %K %hk Kp Kk HQ %E'
  imod H $$ %p %K %hk Kp Kk HQ %E' with H
  imodintro
  imod H with ⟨D, Kp⟩
  imodintro
  iframe Kp
  iapply hD $$ D

/-- Discharge: `P` is taken out, and once `Q` holds `k` is discharged and `Q` is given back. -/
theorem untilIGuar_discharge {s r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} (hN : ↑N ⊆ E) :
    untilIGuar s N k 1 P Q G₁ G₂ ⊢ |={E, E \ ↑N}=> (P ∗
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
theorem untilI_discharge {r r' m : GF.I} [HasRank P r] [HasRank Q r']
    [RankEq (Rank.max r r') m] (hN : ↑N ⊆ E) :
    untilI (Expr := Expr) (State := State) N k 1 P Q ⊢ |={E, E \ ↑N}=> (P ∗
      ∀ (p : Parent) (K : OblIds), ⌜k ∈ K⌝ → Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
        ∀ E' : CoPset, |={E'}=>m |={E \ ↑N, E}=>
          (Q ∗ Par.kids p (K.erase k) ∗ Obl.discharged k)) := by
  rw [untilI_eq]; exact untilIGuar_discharge hN

/-! ### Sets of untils

A set of untils opened at once, and a forest of them discharged in one model update. The
contents of the set share their ranks. -/

section Sets
open BigSepS LawfulSet
variable {S : OblIds} {E' : CoPset} {N : OblId → Namespace} {P Q : OblId → IProp GF}

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
/-- Opening the invariants of a finite set of untils held in full, whose namespaces are pairwise
disjoint and outside `E'`, with one closing for all. -/
theorem untilIGuar_acc_assigned_set {s r : GF.I} [∀ k, HasRank (P k) r]
    {G₁ G₂ : OblId → TrProp (EventCfg Expr State Event)} (hE' : E' ⊆ E)
    (hN : ∀ k, k ∈ S → ↑(N k) ⊆ E \ E')
    (hdisj : ∀ k k', k ∈ S → k' ∈ S → k ≠ k' → (↑(N k) : CoPset) ## ↑(N k')) :
    ([∗set] k ∈ S, untilIGuar s (N k) k 1 (P k) (Q k) (G₁ k) (G₂ k)) ⊢ |={E, E'}=>
      ([∗set] k ∈ S, (Obl.assigned k 1 ∗ P k) ∗ ⌜⊢ Q k ⊨ₜ[s] G₂ k⌝) ∗
      (([∗set] k ∈ S, Obl.variant k (P k) (untilDischarged s k (G₂ k))) ={E', E}=∗
        [∗set] k ∈ S, (Obl.assigned k (Qp.half 1) -∗
          untilIGuar s (N k) k 1 (P k) (Q k) (G₁ k) (G₂ k))) := by
  induction S using FiniteSet.set_ind generalizing E with
  | hemp =>
    iintro -
    iapply fupd_mask_intro hE'
    iintro Hclose
    isplitr
    · iapply bigSepS_empty.2
      iempintro
    · iintro -
      imod Hclose with -
      imodintro
      iapply bigSepS_empty.2
      iempintro
  | hadd x T hx ih =>
    have hNx' := hN x (mem_insert.2 (.inl rfl))
    have hNx : ↑(N x) ⊆ E := fun p hp => (mem_diff.1 (hNx' p hp)).1
    have hE'x : E' ⊆ E \ ↑(N x) := fun p hp =>
      mem_diff.2 ⟨hE' p hp, fun hpN => (mem_diff.1 (hNx' p hpN)).2 hp⟩
    have hNT : ∀ k, k ∈ T → ↑(N k) ⊆ (E \ ↑(N x)) \ E' := fun k hk p hp => by
      have hkx : k ≠ x := fun h => hx (h ▸ hk)
      have hp' := mem_diff.1 (hN k (mem_insert_of_mem hk) p hp)
      exact mem_diff.2 ⟨mem_diff.2 ⟨hp'.1, fun hpN =>
        hdisj k x (mem_insert_of_mem hk) (mem_insert.2 (.inl rfl)) hkx p ⟨hp, hpN⟩⟩, hp'.2⟩
    have hdisjT : ∀ k k', k ∈ T → k' ∈ T → k ≠ k' → (↑(N k) : CoPset) ## ↑(N k') :=
      fun k k' hk hk' => hdisj k k' (mem_insert_of_mem hk) (mem_insert_of_mem hk')
    iintro Us
    icases (bigSepS_insert hx).1 $$ Us with ⟨U, Us⟩
    imod untilIGuar_acc_assigned hNx $$ U with ⟨H₁, %hQ, ACC⟩
    imod ih hE'x hNT hdisjT $$ Us with ⟨H, ACCs⟩
    imodintro
    isplitl [H₁ H]
    · iapply (bigSepS_insert hx).2
      iframe H₁ H
      ipureintro
      exact hQ
    · iintro Vs
      icases (bigSepS_insert hx).1 $$ Vs with ⟨V, Vs⟩
      imod ACCs $$ Vs with Ws
      imod ACC $$ V with W
      imodintro
      iapply (bigSepS_insert hx).2
      iframe W Ws

/-- The masks of the namespaces `N₀.@k` below `N₀`, opened from `E` to `E \ ↑N₀`. -/
private theorem ndot_masks {N₀ : Namespace} (hN : ↑N₀ ⊆ E) :
    E \ ↑N₀ ⊆ E ∧ (∀ k : OblId, ↑(N₀.@k) ⊆ E \ (E \ ↑N₀)) ∧
      ∀ k k' : OblId, k ≠ k' → (↑(N₀.@k) : CoPset) ## ↑(N₀.@k') :=
  ⟨diff_subset_left, fun k p hp => mem_diff.2 ⟨hN p (nclose_subseteq N₀ k p hp),
    fun h => (mem_diff.1 h).2 (nclose_subseteq N₀ k p hp)⟩,
    fun _ _ hkk' => ndot_ne_disjoint N₀ hkk'⟩

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
/-- The opening of a set of untils whose namespaces `N₀.@k` lie below `N₀`. -/
theorem untilIGuar_acc_assigned_set_ndot {s r : GF.I} [∀ k, HasRank (P k) r]
    {G₁ G₂ : OblId → TrProp (EventCfg Expr State Event)} {N₀ : Namespace} (hN : ↑N₀ ⊆ E) :
    ([∗set] k ∈ S, untilIGuar s (N₀.@k) k 1 (P k) (Q k) (G₁ k) (G₂ k)) ⊢ |={E, E \ ↑N₀}=>
      ([∗set] k ∈ S, (Obl.assigned k 1 ∗ P k) ∗ ⌜⊢ Q k ⊨ₜ[s] G₂ k⌝) ∗
      (([∗set] k ∈ S, Obl.variant k (P k) (untilDischarged s k (G₂ k)))
        ={E \ ↑N₀, E}=∗
        [∗set] k ∈ S, (Obl.assigned k (Qp.half 1) -∗
          untilIGuar s (N₀.@k) k 1 (P k) (Q k) (G₁ k) (G₂ k))) :=
  have ⟨hE', hNk, hdisj⟩ := ndot_masks hN
  untilIGuar_acc_assigned_set hE' (fun k _ => hNk k) fun k k' _ _ => hdisj k k'

/-- The records of the right formulas of a set of discharged obligations, from one resource `X`,
given back, that implies each of them by its own wand (`OblIds.bigSepS_wand_intro` builds the
wands from a lemma). -/
theorem untilIGuar_record_discharged_set {s : GF.I}
    {G₂ : OblId → TrProp (EventCfg Expr State Event)} (E : CoPset) {X : IProp GF} :
    ([∗set] k ∈ S, (Q k ⊨ₜ[s] G₂ k) ∗ Obl.discharged k ∗ (X -∗ Q k)) ⊢ X -∗
      |={E}=>m X ∗ [∗set] k ∈ S, Obl.variant k (P k) (untilDischarged s k (G₂ k)) := by
  induction S using FiniteSet.set_ind with
  | hemp =>
    iintro - HX
    imodintro
    iframe HX
    iapply bigSepS_empty.2
    iempintro
  | hadd x T hx ih =>
    iintro Hs HX
    icases (bigSepS_insert hx).1 $$ Hs with ⟨⟨#HG₂, #D, HXQ⟩, Hs⟩
    ihave #HG : (iprop(X ∗ (X -∗ Q x)) ⊨ₜ[s] G₂ x) $$ []
    · iapply guarAt_mono (P := Q x) $$ [] HG₂
      iintro !> ⟨HX, HXQ⟩
      iapply HXQ $$ HX
    imod untilIGuar_record_discharged E $$ HG D [HX HXQ] with ⟨⟨HX, -⟩, #R⟩
    · iframe HX HXQ
    imod ih $$ Hs HX with ⟨HX, Vs⟩
    imodintro
    iframe HX
    iapply (bigSepS_insert hx).2
    iframe Vs
    iapply (Obl.variant_unfold x (P x) _).2
    iright
    iframe D R

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
theorem untilI_acc_assigned_set {r r' m : GF.I} [∀ k, HasRank (P k) r] [∀ k, HasRank (Q k) r']
    [e : RankEq (Rank.max r r') m] (hE' : E' ⊆ E)
    (hN : ∀ k, k ∈ S → ↑(N k) ⊆ E \ E')
    (hdisj : ∀ k k', k ∈ S → k' ∈ S → k ≠ k' → (↑(N k) : CoPset) ## ↑(N k')) :
    ([∗set] k ∈ S, untilI (Expr := Expr) (State := State) (N k) k 1 (P k) (Q k)) ⊢ |={E, E'}=>
      ([∗set] k ∈ S, Obl.assigned k 1 ∗ P k) ∗
      (([∗set] k ∈ S, Obl.variant k (P k) (untilDischarged m k
          (TrProp.canon (Expr := Expr) (State := State) (Q k)))) ={E', E}=∗
        [∗set] k ∈ S, (Obl.assigned k (Qp.half 1) -∗
          untilI (Expr := Expr) (State := State) (N k) k 1 (P k) (Q k))) := by
  obtain ⟨rfl⟩ := e
  simp only [untilI_eq]
  iintro Us
  imod untilIGuar_acc_assigned_set hE' hN hdisj $$ Us with ⟨H, ACC⟩
  imodintro
  iframe ACC
  iapply bigSepS_mono_of_forall (fun _ => sep_elim_left) $$ H

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
theorem untilI_acc_assigned_set_ndot {r r' m : GF.I} [∀ k, HasRank (P k) r]
    [∀ k, HasRank (Q k) r'] [RankEq (Rank.max r r') m] {N₀ : Namespace}
    (hN : ↑N₀ ⊆ E) :
    ([∗set] k ∈ S, untilI (Expr := Expr) (State := State) (N₀.@k) k 1 (P k) (Q k)) ⊢
      |={E, E \ ↑N₀}=> ([∗set] k ∈ S, Obl.assigned k 1 ∗ P k) ∗
      (([∗set] k ∈ S, Obl.variant k (P k) (untilDischarged m k
          (TrProp.canon (Expr := Expr) (State := State) (Q k)))) ={E \ ↑N₀, E}=∗
        [∗set] k ∈ S, (Obl.assigned k (Qp.half 1) -∗
          untilI (Expr := Expr) (State := State) (N₀.@k) k 1 (P k) (Q k))) :=
  have ⟨hE', hNk, hdisj⟩ := ndot_masks hN
  untilI_acc_assigned_set hE' (fun k _ => hNk k) fun k k' _ _ => hdisj k k'

theorem untilI_record_discharged_set {r' s : GF.I} [∀ k, HasRank (Q k) r'] (E : CoPset)
    {X : IProp GF} (hs : r' ≤ s) :
    ([∗set] k ∈ S, Obl.discharged k ∗ (X -∗ Q k)) ⊢ X -∗ |={E}=>m X ∗ [∗set] k ∈ S,
      Obl.variant k (P k)
        (untilDischarged s k (TrProp.canon (Expr := Expr) (State := State) (Q k))) :=
  (bigSepS_mono_of_forall fun k =>
    emp_sep.2.trans (sep_mono_left (guarAt_canon_of_le (Q k) hs))).trans
    (untilIGuar_record_discharged_set E)

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
theorem finallyI_acc_assigned_set {r' : GF.I} [∀ k, HasRank (Q k) r']
    (hE' : E' ⊆ E) (hN : ∀ k, k ∈ S → ↑(N k) ⊆ E \ E')
    (hdisj : ∀ k k', k ∈ S → k' ∈ S → k ≠ k' → (↑(N k) : CoPset) ## ↑(N k')) :
    ([∗set] k ∈ S, finallyI (Expr := Expr) (State := State) (N k) k 1 (Q k)) ⊢ |={E, E'}=>
      ([∗set] k ∈ S, Obl.assigned k 1) ∗
      (([∗set] k ∈ S, Obl.variant k iprop(True)
          (untilDischarged r' k (TrProp.canon (Expr := Expr) (State := State) (Q k))))
        ={E', E}=∗
        [∗set] k ∈ S, (Obl.assigned k (Qp.half 1) -∗
          finallyI (Expr := Expr) (State := State) (N k) k 1 (Q k))) := by
  unfold finallyI
  iintro Us
  imod untilI_acc_assigned_set (P := fun _ => iprop(True)) hE' hN hdisj $$ Us with ⟨H, ACC⟩
  ihave H := bigSepS_mono_of_forall (fun _ => sep_elim_left) $$ H
  imodintro
  iframe ACC H

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
theorem finallyI_acc_assigned_set_ndot {r' : GF.I} [∀ k, HasRank (Q k) r']
    {N₀ : Namespace} (hN : ↑N₀ ⊆ E) :
    ([∗set] k ∈ S, finallyI (Expr := Expr) (State := State) (N₀.@k) k 1 (Q k)) ⊢
      |={E, E \ ↑N₀}=> ([∗set] k ∈ S, Obl.assigned k 1) ∗
      (([∗set] k ∈ S, Obl.variant k iprop(True)
          (untilDischarged r' k (TrProp.canon (Expr := Expr) (State := State) (Q k))))
        ={E \ ↑N₀, E}=∗
        [∗set] k ∈ S, (Obl.assigned k (Qp.half 1) -∗
          finallyI (Expr := Expr) (State := State) (N₀.@k) k 1 (Q k))) :=
  have ⟨hE', hNk, hdisj⟩ := ndot_masks hN
  finallyI_acc_assigned_set hE' (fun k _ => hNk k) fun k k' _ _ => hdisj k k'

theorem finallyI_record_discharged_set {r' s : GF.I} [∀ k, HasRank (Q k) r'] (E : CoPset)
    {X : IProp GF} (hs : r' ≤ s) :
    ([∗set] k ∈ S, Obl.discharged k ∗ (X -∗ Q k)) ⊢ X -∗ |={E}=>m X ∗ [∗set] k ∈ S,
      Obl.variant k iprop(True)
        (untilDischarged s k (TrProp.canon (Expr := Expr) (State := State) (Q k))) :=
  untilI_record_discharged_set E hs

/-- The discharge of a forest of untils whose invariants are open, in one model update at any
mask, with one resource `X`, given back, that implies each right formula by its own wand. -/
theorem untilIGuar_discharge_opened_forest {s : GF.I}
    {G₂ : OblId → TrProp (EventCfg Expr State Event)} (E : CoPset)
    (ps : List Parent) (K : Parent → OblIds) (kids : OblId → OblIds)
    (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ p, p ∈ ps ∧ x ∈ K p) ∨ ∃ k, k ∈ S ∧ x ∈ kids k)
    {X : IProp GF} :
    ([∗list] p ∈ ps, Par.kids p (K p)) ⊢
      ([∗set] k ∈ S, (Q k ⊨ₜ[s] G₂ k) ∗ Obl.assigned k 1 ∗ oblKids k (kids k) ∗ (X -∗ Q k)) -∗
        X -∗
        |={E}=>m X ∗ ([∗list] p ∈ ps, Par.kids p (K p \ S)) ∗
          [∗set] k ∈ S, Obl.discharged k ∗ Obl.variant k (P k) (untilDischarged s k (G₂ k)) := by
  iintro Hps HS HX
  icases bigSepS_sep.1 $$ HS with ⟨#HG, HS⟩
  icases (bigSepS_mono_of_forall fun _ => sep_assoc.2).trans bigSepS_sep.1 $$ HS with ⟨HS, HXQ⟩
  imod Obl.discharge_forest E ps K S kids hclosed hcovered $$ Hps [HS] with ⟨Hps, #HD⟩
  · iapply bigSepS_mono_of_forall (fun _ => sep_comm.1) $$ HS
  imod untilIGuar_record_discharged_set (P := P) E $$ [HXQ] HX with ⟨HX, HV⟩
  · iapply bigSepS_sep.2
    isplitr
    · iexact HG
    iapply bigSepS_sep.2
    iframe HD HXQ
  imodintro
  iframe HX Hps
  iapply bigSepS_sep.2
  iframe HD HV

/-- The discharge of a forest of untils whose invariants are open, where the parents `ps` end
without children. -/
theorem untilIGuar_discharge_opened_forest_all {s : GF.I}
    {G₂ : OblId → TrProp (EventCfg Expr State Event)} (E : CoPset)
    (ps : List Parent) (K : Parent → OblIds) (kids : OblId → OblIds) (hK : ∀ p, p ∈ ps → K p ⊆ S)
    (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ p, p ∈ ps ∧ x ∈ K p) ∨ ∃ k, k ∈ S ∧ x ∈ kids k)
    {X : IProp GF} :
    ([∗list] p ∈ ps, Par.kids p (K p)) ⊢
      ([∗set] k ∈ S, (Q k ⊨ₜ[s] G₂ k) ∗ Obl.assigned k 1 ∗ oblKids k (kids k) ∗ (X -∗ Q k)) -∗
        X -∗
        |={E}=>m X ∗ ([∗list] p ∈ ps, Par.kids p ∅) ∗
          [∗set] k ∈ S, Obl.discharged k ∗ Obl.variant k (P k) (untilDischarged s k (G₂ k)) := by
  iintro Hps HS HX
  imod untilIGuar_discharge_opened_forest (P := P) E ps K kids hclosed hcovered
    $$ Hps HS HX with ⟨HX, Hps, HV⟩
  imodintro
  iframe HX HV
  iapply BigSepL.bigSepL_mono ?_ $$ Hps
  intro _ p hp
  have hp' := hK p (List.mem_of_getElem? hp)
  rw [eq_empty_iff.2 fun y hy => (mem_diff.1 hy).2 (hp' y (mem_diff.1 hy).1)]

/-- The discharge of a forest of untils whose invariants are open, below the threads `js`, which
end without children. -/
theorem untilIGuar_discharge_opened_forest_threads {s : GF.I}
    {G₂ : OblId → TrProp (EventCfg Expr State Event)}
    (E : CoPset) (js : List ThreadId) (K : ThreadId → OblIds) (kids : OblId → OblIds)
    (hK : ∀ j, j ∈ js → K j ⊆ S) (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ j, j ∈ js ∧ x ∈ K j) ∨ ∃ k, k ∈ S ∧ x ∈ kids k)
    {X : IProp GF} :
    ([∗list] j ∈ js, thKids j (K j)) ⊢
      ([∗set] k ∈ S, (Q k ⊨ₜ[s] G₂ k) ∗ Obl.assigned k 1 ∗ oblKids k (kids k) ∗ (X -∗ Q k)) -∗
        X -∗
        |={E}=>m X ∗ ([∗list] j ∈ js, thKids j ∅) ∗
          [∗set] k ∈ S, Obl.discharged k ∗ Obl.variant k (P k) (untilDischarged s k (G₂ k)) := by
  let K' : Parent → OblIds := fun p => match p with
    | .thread j => K j
    | .obl _ => ∅
  have h := untilIGuar_discharge_opened_forest_all (P := P) (Q := Q) (s := s) (G₂ := G₂) (X := X) E
    (js.map .thread) K' kids
    (fun p hp => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
      exact hK j hj)
    hclosed
    (fun x hx => (hcovered x hx).imp_left fun ⟨j, hj, hxj⟩ =>
      ⟨.thread j, List.mem_map_of_mem hj, hxj⟩)
  rw [BigSepL.bigSepL_map, BigSepL.bigSepL_map] at h
  exact h

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
/-- The guarantees of the canonical readings, for the set `S`. -/
private theorem bigSepS_guar_canon {r' s : GF.I} [∀ k, HasRank (Q k) r'] (hs : r' ≤ s)
    (Φ : OblId → IProp GF) :
    ([∗set] k ∈ S, Φ k) ⊢
      [∗set] k ∈ S, (Q k ⊨ₜ[s] TrProp.canon (Expr := Expr) (State := State) (Q k)) ∗ Φ k :=
  bigSepS_mono_of_forall fun k =>
    emp_sep.2.trans (sep_mono_left (guarAt_canon_of_le (Q k) hs))

theorem untilI_discharge_opened_forest {r' s : GF.I} [∀ k, HasRank (Q k) r'] (E : CoPset)
    (ps : List Parent) (K : Parent → OblIds) (kids : OblId → OblIds)
    (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ p, p ∈ ps ∧ x ∈ K p) ∨ ∃ k, k ∈ S ∧ x ∈ kids k)
    {X : IProp GF} (hs : r' ≤ s) :
    ([∗list] p ∈ ps, Par.kids p (K p)) ⊢
      ([∗set] k ∈ S, Obl.assigned k 1 ∗ oblKids k (kids k) ∗ (X -∗ Q k)) -∗ X -∗
        |={E}=>m X ∗ ([∗list] p ∈ ps, Par.kids p (K p \ S)) ∗
          [∗set] k ∈ S, Obl.discharged k ∗ Obl.variant k (P k)
            (untilDischarged s k (TrProp.canon (Expr := Expr) (State := State) (Q k))) := by
  iintro Hps HS
  iapply untilIGuar_discharge_opened_forest (P := P) E ps K kids hclosed hcovered $$ Hps
  iapply bigSepS_guar_canon hs $$ HS

theorem untilI_discharge_opened_forest_all {r' s : GF.I} [∀ k, HasRank (Q k) r'] (E : CoPset)
    (ps : List Parent) (K : Parent → OblIds) (kids : OblId → OblIds) (hK : ∀ p, p ∈ ps → K p ⊆ S)
    (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ p, p ∈ ps ∧ x ∈ K p) ∨ ∃ k, k ∈ S ∧ x ∈ kids k)
    {X : IProp GF} (hs : r' ≤ s) :
    ([∗list] p ∈ ps, Par.kids p (K p)) ⊢
      ([∗set] k ∈ S, Obl.assigned k 1 ∗ oblKids k (kids k) ∗ (X -∗ Q k)) -∗ X -∗
        |={E}=>m X ∗ ([∗list] p ∈ ps, Par.kids p ∅) ∗
          [∗set] k ∈ S, Obl.discharged k ∗ Obl.variant k (P k)
            (untilDischarged s k (TrProp.canon (Expr := Expr) (State := State) (Q k))) := by
  iintro Hps HS
  iapply untilIGuar_discharge_opened_forest_all (P := P) E ps K kids hK hclosed hcovered $$ Hps
  iapply bigSepS_guar_canon hs $$ HS

theorem untilI_discharge_opened_forest_threads {r' s : GF.I} [∀ k, HasRank (Q k) r']
    (E : CoPset) (js : List ThreadId) (K : ThreadId → OblIds) (kids : OblId → OblIds)
    (hK : ∀ j, j ∈ js → K j ⊆ S) (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ j, j ∈ js ∧ x ∈ K j) ∨ ∃ k, k ∈ S ∧ x ∈ kids k)
    {X : IProp GF} (hs : r' ≤ s) :
    ([∗list] j ∈ js, thKids j (K j)) ⊢
      ([∗set] k ∈ S, Obl.assigned k 1 ∗ oblKids k (kids k) ∗ (X -∗ Q k)) -∗ X -∗
        |={E}=>m X ∗ ([∗list] j ∈ js, thKids j ∅) ∗
          [∗set] k ∈ S, Obl.discharged k ∗ Obl.variant k (P k)
            (untilDischarged s k (TrProp.canon (Expr := Expr) (State := State) (Q k))) := by
  iintro Hjs HS
  iapply untilIGuar_discharge_opened_forest_threads (P := P) E js K kids hK hclosed hcovered
    $$ Hjs
  iapply bigSepS_guar_canon hs $$ HS

theorem finallyI_discharge_opened_forest {r' s : GF.I} [∀ k, HasRank (Q k) r'] (E : CoPset)
    (ps : List Parent) (K : Parent → OblIds) (kids : OblId → OblIds)
    (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ p, p ∈ ps ∧ x ∈ K p) ∨ ∃ k, k ∈ S ∧ x ∈ kids k)
    {X : IProp GF} (hs : r' ≤ s) :
    ([∗list] p ∈ ps, Par.kids p (K p)) ⊢
      ([∗set] k ∈ S, Obl.assigned k 1 ∗ oblKids k (kids k) ∗ (X -∗ Q k)) -∗ X -∗
        |={E}=>m X ∗ ([∗list] p ∈ ps, Par.kids p (K p \ S)) ∗
          [∗set] k ∈ S, Obl.discharged k ∗ Obl.variant k iprop(True)
            (untilDischarged s k (TrProp.canon (Expr := Expr) (State := State) (Q k))) :=
  untilI_discharge_opened_forest E ps K kids hclosed hcovered hs

theorem finallyI_discharge_opened_forest_all {r' s : GF.I} [∀ k, HasRank (Q k) r']
    (E : CoPset) (ps : List Parent) (K : Parent → OblIds)
    (kids : OblId → OblIds) (hK : ∀ p, p ∈ ps → K p ⊆ S) (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ p, p ∈ ps ∧ x ∈ K p) ∨ ∃ k, k ∈ S ∧ x ∈ kids k)
    {X : IProp GF} (hs : r' ≤ s) :
    ([∗list] p ∈ ps, Par.kids p (K p)) ⊢
      ([∗set] k ∈ S, Obl.assigned k 1 ∗ oblKids k (kids k) ∗ (X -∗ Q k)) -∗ X -∗
        |={E}=>m X ∗ ([∗list] p ∈ ps, Par.kids p ∅) ∗
          [∗set] k ∈ S, Obl.discharged k ∗ Obl.variant k iprop(True)
            (untilDischarged s k (TrProp.canon (Expr := Expr) (State := State) (Q k))) :=
  untilI_discharge_opened_forest_all E ps K kids hK hclosed hcovered hs

theorem finallyI_discharge_opened_forest_threads {r' s : GF.I} [∀ k, HasRank (Q k) r']
    (E : CoPset) (js : List ThreadId)
    (K : ThreadId → OblIds) (kids : OblId → OblIds) (hK : ∀ j, j ∈ js → K j ⊆ S)
    (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ j, j ∈ js ∧ x ∈ K j) ∨ ∃ k, k ∈ S ∧ x ∈ kids k)
    {X : IProp GF} (hs : r' ≤ s) :
    ([∗list] j ∈ js, thKids j (K j)) ⊢
      ([∗set] k ∈ S, Obl.assigned k 1 ∗ oblKids k (kids k) ∗ (X -∗ Q k)) -∗ X -∗
        |={E}=>m X ∗ ([∗list] j ∈ js, thKids j ∅) ∗
          [∗set] k ∈ S, Obl.discharged k ∗ Obl.variant k iprop(True)
            (untilDischarged s k (TrProp.canon (Expr := Expr) (State := State) (Q k))) :=
  untilI_discharge_opened_forest_threads E js K kids hK hclosed hcovered hs

end Sets

/-! ### Access -/

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
theorem untilIGuar_discharged_false {s r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} :
    untilIGuar s N k q P Q G₁ G₂ ⊢ Obl.discharged k -∗ False := by
  rw [untilIGuar_unfold]
  iintro ⟨Oa, -⟩ D
  iapply Obl.assigned_discharged_false k _ $$ Oa D

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
theorem untilI_discharged_false {r r' : GF.I} [HasRank P r] [HasRank Q r'] :
    untilI (Expr := Expr) (State := State) N k q P Q ⊢ Obl.discharged k -∗ False := by
  rw [untilI_eq]; exact untilIGuar_discharged_false

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
theorem untilIGuar_acc {s r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} (hN : ↑N ⊆ E) :
    untilIGuar s N k q P Q G₁ G₂ ⊢
      |={E, E \ ↑N}=> (P ∗ (P ={E \ ↑N, E}=∗ untilIGuar s N k q P Q G₁ G₂)) := by
  rw [untilIGuar_unfold]
  iintro ⟨Oa, %hQ, #U⟩
  ihave #OI := untilIGuarPers_inv s N k P G₁ G₂ $$ U
  imod Obl.inv_acc_assigned E N k P (untilDischarged s k G₂) hN $$ OI with H
  icases H $$ %q.half Oa with ⟨H, ACC⟩
  imodintro
  icases H with ⟨Oa, Oa₂, HP⟩
  iframe HP
  iintro HP
  imod ACC $$ [Oa₂ HP] with -
  · iapply (Obl.variant_unfold k _ _).2
    ileft
    iframe Oa₂ HP
  imodintro
  iframe Oa U
  ipureintro
  exact hQ

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
theorem untilI_acc {r r' m : GF.I} [HasRank P r] [HasRank Q r']
    [RankEq (Rank.max r r') m] (hN : ↑N ⊆ E) :
    untilI (Expr := Expr) (State := State) N k q P Q ⊢
      |={E, E \ ↑N}=> (P ∗
        (P ={E \ ↑N, E}=∗ untilI (Expr := Expr) (State := State) N k q P Q)) := by
  rw [untilI_eq]; exact untilIGuar_acc hN

/-- Discharge with the right formula at hand, in one model update; the left formula, which the
until held, is given back with the right one. -/
theorem untilIGuar_discharge_mupd {s r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} (p : Parent) (K : OblIds) (hN : ↑N ⊆ E)
    (hk : k ∈ K) :
    Par.kids p K ⊢ oblKids k ∅ -∗ untilIGuar s N k 1 P Q G₁ G₂ -∗ Q -∗
      |={E}=>m P ∗ Q ∗ Par.kids p (K.erase k) ∗ Obl.discharged k := by
  iintro Kp Kk HU HQ
  imod untilIGuar_discharge hN $$ HU with ⟨HP, HU⟩
  imod HU $$ %p %K %hk Kp Kk HQ %(E \ ↑N) with HU
  imod HU with ⟨HQ, Kp, D⟩
  imodintro
  iframe HP HQ Kp D

theorem finallyI_discharge {r' : GF.I} [HasRank Q r'] (p : Parent)
    (K : OblIds) (hN : ↑N ⊆ E) (hk : k ∈ K) :
    Par.kids p K ⊢ oblKids k ∅ -∗ finallyI (Expr := Expr) (State := State) N k 1 Q -∗ Q -∗
      |={E}=>m Q ∗ Par.kids p (K.erase k) ∗ Obl.discharged k := by
  unfold finallyI
  rw [untilI_eq]
  iintro Kp Kk HU HQ
  imod untilIGuar_discharge_mupd p K hN hk $$ Kp Kk HU HQ with ⟨-, H⟩
  imodintro
  iexact H

/-! ### The share and the persistent part

See `docs/adequacy.md`, §4.4. -/

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
theorem untilIGuar_split {s r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} :
    untilIGuar s N k q P Q G₁ G₂ ⊢ Obl.assigned k q.half ∗ untilIGuarPers s N k P G₁ G₂ := by
  rw [untilIGuar_unfold]
  iintro ⟨Oa, -, U⟩
  iframe Oa U

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
/-- A share and the persistent part give the until, with the validity of the guarantee of the
right formula. -/
theorem untilIGuar_join {s r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} (hQ : ⊢ Q ⊨ₜ[s] G₂) :
    Obl.assigned k q.half ⊢ untilIGuarPers s N k P G₁ G₂ -∗ untilIGuar s N k q P Q G₁ G₂ := by
  rw [untilIGuar_unfold]
  iintro Oa U
  iframe Oa U
  ipureintro
  exact hQ

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF]
  [StateInterp Expr State Event (IProp GF)] [Fairness.Assumptions Idx Expr State] in
/-- Opening the invariant of an until from its persistent part and a share of the assignment,
which is given back: the invariant is pending, with its half of the assignment and the left
formula. -/
theorem untilIGuarPers_acc_assigned {s r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} (hN : ↑N ⊆ E) :
    untilIGuarPers s N k P G₁ G₂ ⊢ Obl.assigned k q -∗ |={E, E \ ↑N}=>
      (Obl.assigned k (Qp.half 1) ∗ P) ∗ Obl.assigned k q ∗
      (Obl.variant k P (untilDischarged s k G₂) ={E \ ↑N, E}=∗ True) := by
  iintro #U Oa
  ihave #OI := untilIGuarPers_inv s N k P G₁ G₂ $$ U
  imod Obl.inv_acc_assigned E N k P (untilDischarged s k G₂) hN $$ OI with H
  icases H $$ %q Oa with ⟨⟨Oa, Oa₂, HP⟩, Hclose⟩
  imodintro
  iframe Oa Oa₂ HP
  iintro V
  iapply Hclose $$ V

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF]
  [StateInterp Expr State Event (IProp GF)] [Fairness.Assumptions Idx Expr State] in
/-- Reading the left formula of an until from its persistent part and a share, which is given
back at once, with the closing. -/
theorem untilIGuarPers_acc {s r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} (hN : ↑N ⊆ E) :
    untilIGuarPers s N k P G₁ G₂ ⊢ Obl.assigned k q -∗
      |={E, E \ ↑N}=> Obl.assigned k q ∗ (P ∗ (P ={E \ ↑N, E}=∗ True)) := by
  iintro #U Oa
  imod untilIGuarPers_acc_assigned hN $$ U Oa with ⟨⟨Oa₂, HP⟩, Oa, Hclose⟩
  imodintro
  iframe Oa HP
  iintro HP
  iapply Hclose
  iapply (Obl.variant_unfold k P _).2
  ileft
  iframe HP Oa₂

/-- The discharge of an until from its persistent part, the user's half and the children, at
once, with a resource `R` that guarantees the right reading at the until's level and is given
back; the left formula is dropped. -/
theorem untilIGuarPers_discharge_drop {s r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} {R : IProp GF} (p : Parent)
    (K : OblIds) (hN : ↑N ⊆ E) (hk : k ∈ K) :
    untilIGuarPers s N k P G₁ G₂ ⊢ Obl.assigned k (Qp.half 1) -∗ Par.kids p K -∗
      oblKids k ∅ -∗ (R ⊨ₜ[s] G₂) -∗ R -∗
      |={E}=>m R ∗ Par.kids p (K.erase k) ∗ Obl.discharged k := by
  iintro #U Oa Kp Kk #HG₂ HR
  imod untilIGuarPers_acc_assigned hN $$ U Oa with ⟨⟨Oa₂, -⟩, Oa, Hclose⟩
  ihave Oa := (Obl.assigned_halves k).2 $$ [Oa Oa₂]
  · iframe Oa Oa₂
  imod Obl.discharge_leaf (E \ ↑N) p K k hk $$ Kp Kk Oa with ⟨Kp, #D⟩
  imod untilIGuar_record_discharged (E \ ↑N) $$ HG₂ D HR with ⟨HR, #Rd⟩
  imod Hclose $$ [] with -
  · iapply (Obl.variant_unfold k P _).2
    iright
    iframe D Rd
  imodintro
  iframe HR Kp D

/-- The discharge of an until from its persistent part and the user's half, in the shape of a
step: the left formula is returned, then the obligation is discharged with a resource `R` that
guarantees the right reading at the until's level, which is given back. -/
theorem untilIGuarPers_discharge {s r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} {R : IProp GF} (hN : ↑N ⊆ E) :
    untilIGuarPers s N k P G₁ G₂ ⊢ Obl.assigned k (Qp.half 1) -∗ (R ⊨ₜ[s] G₂) -∗
      |={E, E \ ↑N}=> (P ∗ ∀ (p : Parent) (K : OblIds), ⌜k ∈ K⌝ → Par.kids p K -∗
        oblKids k ∅ -∗ R -∗ ∀ E' : CoPset, |={E'}=>m |={E \ ↑N, E}=>
          (R ∗ Par.kids p (K.erase k) ∗ Obl.discharged k)) := by
  iintro #U Oa #HG₂
  imod untilIGuarPers_acc_assigned hN $$ U Oa with ⟨⟨Oa₂, HP⟩, Oa, Hclose⟩
  imodintro
  iframe HP
  iintro %p %K %hk Kp Kk HR %E'
  ihave Oa := (Obl.assigned_halves k).2 $$ [Oa Oa₂]
  · iframe Oa Oa₂
  imod untilIGuar_discharge_opened (P := P) E' p K hk $$ HG₂ Oa Kp Kk HR with ⟨HR, Kp, #D, V⟩
  imodintro
  imod Hclose $$ V with -
  imodintro
  iframe HR Kp D

omit [TemporalInterp Expr State Event (IProp GF)] [TemporalRegister Expr State Event GF] in
include Val in
/-- Opening the invariants of a finite set of untils whose namespaces `N₀.@k` lie below `N₀`,
from their persistent parts and the users' halves: the whole assignments, the left formulas
dropped, and one closing for all. -/
theorem untilIGuarPers_acc_assigned_set_ndot {S : OblIds} {N₀ : Namespace}
    {P : OblId → IProp GF} {s r : GF.I} [∀ k, HasRank (P k) r]
    {G₁ G₂ : OblId → TrProp (EventCfg Expr State Event)} (hN : ↑N₀ ⊆ E) :
    ([∗set] k ∈ S, Obl.assigned k (Qp.half 1) ∗
      untilIGuarPers s (N₀.@k) k (P k) (G₁ k) (G₂ k)) ⊢ |={E, E \ ↑N₀}=>
      ([∗set] k ∈ S, Obl.assigned k 1) ∗
      (([∗set] k ∈ S, Obl.variant k (P k) (untilDischarged s k (G₂ k)))
        ={E \ ↑N₀, E}=∗ True) := by
  iintro Us
  ihave Us : [∗set] k ∈ S, untilIGuar s (N₀.@k) k 1 (P k) iprop(False) (G₁ k) (G₂ k) $$ [Us]
  · iapply BigSepS.bigSepS_mono_of_forall ?_ $$ Us
    intro k
    iintro ⟨Oa, U⟩
    iapply untilIGuar_join guarAt_false $$ Oa U
  imod untilIGuar_acc_assigned_set_ndot hN $$ Us with ⟨H, Hclose⟩
  ihave H := BigSepS.bigSepS_mono_of_forall
    (fun _ => sep_elim_left.trans sep_elim_left) $$ H
  imodintro
  iframe H
  iintro V
  imod Hclose $$ V with -
  imodintro
  itrivial

/-- The discharge of a forest of untils below the threads `js`, whose namespaces `N₀.@k` lie
below `N₀`, from their persistent parts, the users' halves and the children, in one model
update: one resource `X`, given back, guarantees every right reading at the untils' level; the
left formulas are dropped and the threads end without children. -/
theorem untilIGuarPers_discharge_forest_threads {S : OblIds} {N₀ : Namespace}
    {P : OblId → IProp GF} {s r : GF.I} [∀ k, HasRank (P k) r]
    {G₁ G₂ : OblId → TrProp (EventCfg Expr State Event)}
    (hN : ↑N₀ ⊆ E) (js : List ThreadId) (K : ThreadId → OblIds) (kids : OblId → OblIds)
    (hK : ∀ j, j ∈ js → K j ⊆ S) (hclosed : ∀ k, k ∈ S → kids k ⊆ S)
    (hcovered : ∀ x, x ∈ S → (∃ j, j ∈ js ∧ x ∈ K j) ∨ ∃ k, k ∈ S ∧ x ∈ kids k)
    {X : IProp GF} :
    ([∗list] j ∈ js, thKids j (K j)) ⊢
      ([∗set] k ∈ S, (X ⊨ₜ[s] G₂ k) ∗ Obl.assigned k (Qp.half 1) ∗ oblKids k (kids k) ∗
        untilIGuarPers s (N₀.@k) k (P k) (G₁ k) (G₂ k)) -∗ X -∗
      |={E}=>m X ∗ ([∗list] j ∈ js, thKids j ∅) ∗ [∗set] k ∈ S, Obl.discharged k := by
  iintro Hjs HS HX
  icases BigSepS.bigSepS_sep.1 $$ HS with ⟨#HG, HS⟩
  icases (BigSepS.bigSepS_mono_of_forall fun _ => sep_assoc.2.trans
    (sep_mono_left sep_comm.1 |>.trans sep_assoc.1)).trans BigSepS.bigSepS_sep.1 $$ HS
    with ⟨HK, HU⟩
  imod untilIGuarPers_acc_assigned_set_ndot hN $$ HU with ⟨HA, Hclose⟩
  imod Obl.discharge_forest_threads (E \ ↑N₀) js K S kids hK hclosed hcovered $$ Hjs [HK HA]
    with ⟨Hjs, #HD⟩
  · iapply BigSepS.bigSepS_sep.2
    iframe HK HA
  imod untilIGuar_record_discharged_set (P := P) (Q := fun _ => X) (E \ ↑N₀) $$ [] HX
    with ⟨HX, HV⟩
  · iapply BigSepS.bigSepS_sep.2
    iframe HG
    iapply BigSepS.bigSepS_sep.2
    iframe HD
    iapply OblIds.bigSepS_wand_intro fun _ _ => .rfl
  imod Hclose $$ HV with -
  imodintro
  iframe HX Hjs HD

end

end Rules

end Lantana

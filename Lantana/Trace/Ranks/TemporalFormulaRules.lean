/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TemporalFormulaRules
public import Lantana.Trace.Ranks.TemporalFormula
public import Lantana.Trace.Ranks.AtWorld

/-! # Rules for the temporal formulas at the rank of the content

The rules of `alwaysIGuar`, `alwaysIAs`, `alwaysI`, `untilI`, `finallyI` and `untilIDone`, as
instances of those of `Lantana.Trace.TemporalFormulaRules`: access (with the instances for
`iinv`), registration, allocation, discharge and fractions; the discharge of sets and forests of
untils with their invariants open, with the canonical readings (`untilI_discharge_opened_forest`).
-/
@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Iris.Std LawfulPartialMap
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

section Rules
variable {E : CoPset} {N : Namespace} {k : OblId} {q : Qp} {P Q : IProp GF}

/-! ## Always -/

section
variable [TemporalInterp Expr State Event GF]

omit [TemporalInterp Expr State Event GF]
  [StateInterp Expr State Event GF] in
theorem alwaysIGuar_acc {s : GF.I} [HasRank P s]
    {G : TrProp (EventCfg Expr State Event)} (hN : ↑N ⊆ E) :
    alwaysIGuar N P G ⊢ |={E, E \ ↑N}=> P ∗ (P ={E \ ↑N, E}=∗ True) :=
  alwaysIGuarAt_acc hN

omit [TemporalInterp Expr State Event GF] in
theorem alwaysIAs_acc {s r : GF.I} [HasRank P s] {V : IProp GF}
    [HasRank V r] (hN : ↑N ⊆ E) :
    alwaysIAs (Expr := Expr) (State := State) N P V ⊢
      |={E, E \ ↑N}=> P ∗ (P ={E \ ↑N, E}=∗ True) := by
  rw [alwaysIAs_eq]; exact alwaysIGuar_acc hN

omit [TemporalInterp Expr State Event GF] in
theorem alwaysI_acc {s : GF.I} [HasRank P s] (hN : ↑N ⊆ E) :
    alwaysI (Expr := Expr) (State := State) N P ⊢
      |={E, E \ ↑N}=> P ∗ (P ={E \ ↑N, E}=∗ True) := by
  rw [alwaysI_eq]; exact alwaysIGuar_acc hN

/-! ### Proof-mode integration: `iinv` opens the always formulas like invariants -/

instance intoInv_alwaysIGuar (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : IntoInv (alwaysIGuar N P G) N :=
  intoInv_alwaysIGuarAt s N P G

set_option synthInstance.checkSynthOrder false in
instance intoAcc_alwaysIGuar (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) (E : CoPset) :
    IntoAcc (X := Unit) (alwaysIGuar N P G) (↑N ⊆ E) iprop(True)
      (FUpd.fupd E (E \ ↑N)) (FUpd.fupd (E \ ↑N) E) (fun _ => P) (fun _ => P)
      (fun _ => none) :=
  intoAcc_alwaysIGuarAt s N P G E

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
variable [TemporalInterp Expr State Event GF] [TemporalRegister Expr State Event GF]

/-- Registering an existing invariant, with the guarantee of its content. -/
theorem alwaysIGuar_register {s : GF.I} [HasRank P s]
    {G : TrProp (EventCfg Expr State Event)} (hN : ↑N ⊆ E) :
    inv N P ⊢ (P ⊨ₜ G) -∗ |={E}=>m alwaysIGuar N P G :=
  alwaysIGuarAt_register hN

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
    (P ⊨ₜ G) ⊢ P -∗ |={E}=>m alwaysIGuar N P G :=
  alwaysIGuarAt_alloc

theorem alwaysI_alloc {s : GF.I} [HasRank P s] :
    P ⊢ |={E}=>m alwaysI (Expr := Expr) (State := State) N P := by
  rw [alwaysI_eq]
  iintro HP
  iapply alwaysIGuar_alloc $$ [] HP
  iapply guar_canon

end Register

/-! ## Until -/

section
variable [TemporalInterp Expr State Event GF]

/-! ### Fractions -/

omit [TemporalInterp Expr State Event GF] in
theorem untilI_frac_split {r r' : GF.I} [HasRank P r] [HasRank Q r'] {q₁ q₂ : Qp}
    (h : q = q₁ + q₂) :
    untilI (Expr := Expr) (State := State) N k q P Q ⊢
      untilI (Expr := Expr) (State := State) N k q₁ P Q ∗
        untilI (Expr := Expr) (State := State) N k q₂ P Q := by
  simp only [untilI_eq]; exact untilIGuar_frac_split h

omit [TemporalInterp Expr State Event GF] in
theorem untilI_frac_add {r r' r₁ r₁' : GF.I} [HasRank P r] [HasRank Q r'] {q₁ q₂ : Qp}
    {P' Q' : IProp GF} [HasRank P' r₁] [HasRank Q' r₁'] (h : q = q₁ + q₂) :
    untilI (Expr := Expr) (State := State) N k q₁ P Q ⊢
      untilI (Expr := Expr) (State := State) N k q₂ P' Q' -∗
        untilI (Expr := Expr) (State := State) N k q P Q := by
  simp only [untilI_eq]; exact untilIGuar_frac_add h

omit [TemporalInterp Expr State Event GF] in
theorem finallyI_frac_add {r' r₁' : GF.I} [HasRank Q r'] {q₁ q₂ : Qp} {Q' : IProp GF}
    [HasRank Q' r₁'] (h : q = q₁ + q₂) :
    finallyI (Expr := Expr) (State := State) N k q₁ Q ⊢
      finallyI (Expr := Expr) (State := State) N k q₂ Q' -∗
        finallyI (Expr := Expr) (State := State) N k q Q :=
  untilI_frac_add h

end

/-! ### Allocation -/

section Register
variable [TemporalInterp Expr State Event GF] [TemporalRegister Expr State Event GF]

theorem untilI_init {r r' m : GF.I} [HasRank P r] [HasRank Q r']
    [RankEq (max r r') m] :
    Obl.assigned k 1 ⊢ P -∗ |={E}=>m untilI (Expr := Expr) (State := State) N k 1 P Q := by
  rw [untilI_eq]
  iintro Oa HP
  iapply untilIGuar_init (guarAt_canon_of_le Q (Rank.le_max_right r r')) $$ Oa [] HP
  iapply guarAt_canon_of_le P (Rank.le_max_left r r')

/-- Allocation: a new obligation below `p`, added to the bill of `p`, with its fuel and
witness, and the right to turn it into an until with any formulas. -/
theorem untilI_alloc (p : Parent) (K B : OblIds) (ℓ : Layer) (μ : Measure) :
    Par.le (PROP := IProp GF) p ℓ ⊢ Par.kids p K -∗ Par.bill p B -∗
      |={E}=>m ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.fuel k ℓ μ ∗ Wit.layer k ℓ ∗
        ∀ (E' : CoPset) (N : Namespace) (P Q : IProp GF) (r r' m : GF.I) (_ : HasRank P r)
          (_ : HasRank Q r') (_ : RankEq (max r r') m),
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
variable [TemporalInterp Expr State Event GF] [TemporalRegister Expr State Event GF]

omit [TemporalRegister Expr State Event GF] in
theorem untilIDone_init {r' : GF.I} [HasRank Q r'] (p : Parent) (K : OblIds) (hk : k ∈ K) :
    Obl.assigned k 1 ⊢ Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
      |={E}=>m untilIDone (Expr := Expr) (State := State) k Q ∗ Par.kids p (K.erase k) := by
  rw [untilIDone_eq]
  exact untilIDoneGuar_init p K hk (guar_canon Q)

omit [TemporalInterp Expr State Event GF]
  [TemporalRegister Expr State Event GF] in
theorem untilIDone_elim {r' : GF.I} [HasRank Q r'] :
    untilIDone (Expr := Expr) (State := State) k Q ⊢ Q ∗ Obl.discharged k := by
  rw [untilIDone_eq]; exact untilIDoneGuar_elim

/-! ### Discharge -/

omit [TemporalInterp Expr State Event GF]
  [TemporalRegister Expr State Event GF] in
theorem untilI_acc_assigned {r r' m : GF.I} [HasRank P r] [HasRank Q r']
    [e : RankEq (max r r') m] (hN : ↑N ⊆ E) :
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

omit [TemporalInterp Expr State Event GF]
  [TemporalRegister Expr State Event GF] in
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

theorem untilI_discharge_done {r r' m : GF.I} [HasRank P r] [HasRank Q r']
    [RankEq (max r r') m] (hN : ↑N ⊆ E) :
    untilI (Expr := Expr) (State := State) N k 1 P Q ⊢ |={E, E \ ↑N}=> (P ∗
      ∀ (p : Parent) (K : OblIds), ⌜k ∈ K⌝ → Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
        ∀ E' : CoPset, |={E'}=>m |={E \ ↑N, E}=>
          (untilIDone (Expr := Expr) (State := State) k Q ∗ Par.kids p (K.erase k))) := by
  have hD : untilIDoneGuar (Expr := Expr) (State := State) (max r r') k Q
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

/-- Discharge: open the until, then discharge the leaf obligation `k` with `Q`. -/
theorem untilI_discharge {r r' m : GF.I} [HasRank P r] [HasRank Q r']
    [RankEq (max r r') m] (hN : ↑N ⊆ E) :
    untilI (Expr := Expr) (State := State) N k 1 P Q ⊢ |={E, E \ ↑N}=> (P ∗
      ∀ (p : Parent) (K : OblIds), ⌜k ∈ K⌝ → Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
        ∀ E' : CoPset, |={E'}=>m |={E \ ↑N, E}=>
          (Q ∗ Par.kids p (K.erase k) ∗ Obl.discharged k)) := by
  rw [untilI_eq]; exact untilIGuar_discharge hN

/-- Discharge of a finally: open it, then discharge the leaf obligation `k` with `Q`. -/
theorem finallyI_discharge_obl {r' : GF.I} [HasRank Q r'] (hN : ↑N ⊆ E) :
    finallyI (Expr := Expr) (State := State) N k 1 Q ⊢ |={E, E \ ↑N}=>
      ∀ (p : Parent) (K : OblIds), ⌜k ∈ K⌝ → Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
        ∀ E' : CoPset, |={E'}=>m |={E \ ↑N, E}=>
          (Q ∗ Par.kids p (K.erase k) ∗ Obl.discharged k) := by
  unfold finallyI
  iintro U
  imod untilI_discharge hN $$ U with ⟨-, H⟩
  imodintro
  iexact H

/-! ### Sets of untils

A set of untils opened at once, and a forest of them discharged in one model update. The
contents of the set share their ranks. -/

section Sets
open BigSepS LawfulSet
variable {S : OblIds} {E' : CoPset} {N : OblId → Namespace} {P Q : OblId → IProp GF}

omit [TemporalInterp Expr State Event GF]
  [TemporalRegister Expr State Event GF] in
theorem untilI_acc_assigned_set {r r' m : GF.I} [∀ k, HasRank (P k) r] [∀ k, HasRank (Q k) r']
    [e : RankEq (max r r') m] (hE' : E' ⊆ E)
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

omit [TemporalInterp Expr State Event GF]
  [TemporalRegister Expr State Event GF] in
theorem untilI_acc_assigned_set_ndot {r r' m : GF.I} [∀ k, HasRank (P k) r]
    [∀ k, HasRank (Q k) r'] [RankEq (max r r') m] {N₀ : Namespace}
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

omit [TemporalInterp Expr State Event GF]
  [TemporalRegister Expr State Event GF] in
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

omit [TemporalInterp Expr State Event GF]
  [TemporalRegister Expr State Event GF] in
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

omit [TemporalInterp Expr State Event GF]
  [TemporalRegister Expr State Event GF] in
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

omit [TemporalInterp Expr State Event GF]
  [TemporalRegister Expr State Event GF] in
theorem untilI_discharged_false {r r' : GF.I} [HasRank P r] [HasRank Q r'] :
    untilI (Expr := Expr) (State := State) N k q P Q ⊢ Obl.discharged k -∗ False := by
  rw [untilI_eq]; exact untilIGuar_discharged_false

omit [TemporalInterp Expr State Event GF]
  [TemporalRegister Expr State Event GF] in
theorem finallyI_discharged_false {r' : GF.I} [HasRank Q r'] :
    finallyI (Expr := Expr) (State := State) N k q Q ⊢ Obl.discharged k -∗ False :=
  untilI_discharged_false

omit [TemporalInterp Expr State Event GF]
  [TemporalRegister Expr State Event GF] in
theorem untilI_acc {r r' m : GF.I} [HasRank P r] [HasRank Q r']
    [RankEq (max r r') m] (hN : ↑N ⊆ E) :
    untilI (Expr := Expr) (State := State) N k q P Q ⊢
      |={E, E \ ↑N}=> (P ∗
        (P ={E \ ↑N, E}=∗ untilI (Expr := Expr) (State := State) N k q P Q)) := by
  rw [untilI_eq]; exact untilIGuar_acc hN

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

end

end Rules

end Lantana

/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.GuaranteeRules

/-! # Temporal formulas: `alwaysI`, `untilI`, `finallyI`, `untilIDone`

The registry state and its whole base as the interpretation of the temporal layer
(`regStateFull`, `regTemporalInterp`), whose entries hold the trace properties and the rank of
their contents (`regEntryInterp`); the layers that register the entries of the ranks of their
domain (`TemporalRegister`: the full layer, and the registry over a cut); the
temporal formulas as `IProp`s, with explicit trace properties (`alwaysIGuar`, `untilIGuar`,
`untilIDoneGuar`) and with the canonical ones, and their ranks, all of which take only the
interpretation (`InvGS`); `mupd_read`, a model update that reads the model. See
`docs/trace-without-step-indexing.md`, §4 and §6.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]

/-! ## The registry and the registered structures -/

/-- What the obligation invariant of an until of rank `s` holds once discharged: the record of
its right property at the discharge. -/
def untilDischarged (s : GF.I) (k : OblId) (G₂ : TrProp (EventCfg Expr State Event)) :
    IProp GF :=
  iprop(∃ (n' i' : Nat) (Ω' : Obligations), eventObl i' (n', Ω') k .discharged ∗
    recordAt s G₂ n')

instance untilDischarged_persistent (s : GF.I) (k : OblId)
    (G₂ : TrProp (EventCfg Expr State Event)) : Persistent (untilDischarged s k G₂) := by
  unfold untilDischarged; infer_instance

instance untilDischarged_hasRank (s : GF.I) (k : OblId)
    (G₂ : TrProp (EventCfg Expr State Event)) : HasRank (untilDischarged s k G₂) s := by
  unfold untilDischarged; infer_instance

/-- The interpretation of a registry entry of rank `s`: an invariant (for `always`) or an
obligation invariant (for `until`) of a content that fits at `s`, and the guarantee of the
content. -/
def regEntryInterp : RegEntry GF.I (EventCfg Expr State Event) → IProp GF
  | .mark => iprop(True)
  | .always s N G => iprop(∃ P : {P : IProp GF // Fits s P}, inv N P.1 ∗ (P.1 ⊨ₜ G))
  | .until s N k G₁ G₂ => iprop(∃ P : {P : IProp GF // Fits s P},
      Obl.inv N k P.1 (untilDischarged s k G₂) ∗ (P.1 ⊨ₜ G₁))

/-- The registry state, whose entries are interpreted by `regEntryInterp`. -/
def regState : IProp GF := regStateWith (regEntryInterp (Expr := Expr) (State := State))

/-- The registry state and the whole of its base. -/
def regStateFull : IProp GF :=
  iprop(regState (Expr := Expr) (State := State) ∗
    ∃ m, regBase (Expr := Expr) (State := State) (Event := Event) 1 m)

/-- The temporal layer is interpreted by the registry state and the whole of its base. -/
instance regTemporalInterp : TemporalInterp Expr State Event GF := ⟨regStateFull⟩

theorem temporalInterp_reg :
    temporalInterp Expr State Event (GF := GF) = regStateFull (Expr := Expr) (State := State) :=
  rfl

instance regEntryInterp_persistent (e : RegEntry GF.I (EventCfg Expr State Event)) :
    Persistent (regEntryInterp (Expr := Expr) (State := State) (Event := Event) (GF := GF) e) := by
  rcases e with _ | ⟨s, N, G⟩ | ⟨s, N, k, G₁, G₂⟩ <;> unfold regEntryInterp <;> infer_instance

instance regEntries_persistent (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) :
    Persistent (regEntries
      (regEntryInterp (Expr := Expr) (State := State) (Event := Event) (GF := GF)) l) := by
  unfold regEntries; infer_instance

/-- The temporal layer registers the entries of every rank in the domain. Instances: the full
layer at every domain (`regTemporalInterp_register`) and the layer of a cut at the cut
(`regTemporalInterpCut_register`). -/
class TemporalRegister (Expr State Event : outParam Type) (GF : WorldSig) {Val Idx : Type}
    [Language Expr State Event Val] [Crash Expr State Event Val] [InvGS GF] [ModelGS Idx GF]
    [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
    [Fairness.Assumptions Idx Expr State] [InvDomain GF] [TemporalInterp Expr State Event GF] :
    Prop where
  /-- Registering the entry `e` at the current position `n`, given its interpretation. -/
  register : ∀ (e : RegEntry GF.I (EventCfg Expr State Event)), InDomain GF e.rank →
    ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr),
      temporalInterp Expr State Event ⊢
        (∀ st : HistEntry Expr State Event, histEvent n st -∗
          regEntryInterp (Expr := Expr) (State := State) e) -∗
        historyInterp h n σ tp ==∗
        historyInterp h n σ tp ∗ temporalInterp Expr State Event ∗ ∃ j, regIdx j n e

/-- `TemporalRegister.register` with the layer and the domain found by instance search. -/
theorem temporalInterp_register [InvDomain GF] [TemporalInterp Expr State Event GF]
    [TemporalRegister Expr State Event GF] (e : RegEntry GF.I (EventCfg Expr State Event))
    (he : InDomain GF e.rank) (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) :
    temporalInterp Expr State Event ⊢
      (∀ st : HistEntry Expr State Event, histEvent n st -∗
        regEntryInterp (Expr := Expr) (State := State) e) -∗
      historyInterp h n σ tp ==∗
      historyInterp h n σ tp ∗ temporalInterp Expr State Event ∗ ∃ j, regIdx j n e :=
  TemporalRegister.register e he h n σ tp

instance regTemporalInterp_register [InvDomain GF] : TemporalRegister Expr State Event GF where
  register e _ h n σ tp := by
    rw [temporalInterp_reg]
    unfold regStateFull regState
    iintro ⟨TI, HB⟩ He HI
    imod reg_register _ e h n σ tp $$ TI He HI with ⟨HI, TI, Hj⟩
    imodintro
    iframe HI TI HB Hj

/-! ### `alwaysI` -/

/-- The invariant `P` of rank `s`, registered with the trace property `G` of its content and
`P ⊨ₜ G`, and the record of `G` at the registration. -/
@[irreducible]
def alwaysIGuar (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : IProp GF :=
  iprop(∃ (j r : Nat) (st : HistEntry Expr State Event),
    regIdx j r (.always s N G) ∗ histEvent r st ∗ inv N P ∗ (P ⊨ₜ G) ∗ recordAt s G r)

theorem alwaysIGuar_unfold (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) :
    alwaysIGuar N P G = iprop(∃ (j r : Nat) (st : HistEntry Expr State Event),
      regIdx j r (.always s N G) ∗ histEvent r st ∗ inv N P ∗ (P ⊨ₜ G) ∗ recordAt s G r) := by
  unfold alwaysIGuar; rfl

/-- The invariant `P` read as the canonical property of `V`. -/
@[irreducible]
def alwaysIAs (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] (V : IProp GF) {r : GF.I}
    [HasRank V r] : IProp GF :=
  alwaysIGuar (Expr := Expr) (State := State) N P (TrProp.canon V)

/-- `alwaysI N P`: a registered invariant holding `P`, read as `TrProp.canon P`. -/
@[irreducible]
def alwaysI (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] : IProp GF :=
  alwaysIAs (Expr := Expr) (State := State) N P P

theorem alwaysIAs_eq (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] (V : IProp GF)
    {r : GF.I} [HasRank V r] :
    alwaysIAs N P V = alwaysIGuar (Expr := Expr) (State := State) N P (TrProp.canon V) := by
  unfold alwaysIAs; rfl

theorem alwaysI_eq (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] :
    alwaysI N P = alwaysIGuar (Expr := Expr) (State := State) N P (TrProp.canon P) := by
  unfold alwaysI; rw [alwaysIAs_eq]

/-! ### `untilI` -/

/-- `P`, of rank `r`, as a content of rank `Rank.max r r'`. -/
def untilContent (P : IProp GF) {r : GF.I} [HasRank P r] (r' : GF.I) :
    {P : IProp GF // Fits (Rank.max r r') P} :=
  ⟨P, HasRank.fits_of_le (Rank.le_max_left r r')⟩

omit [InvGS GF] in
theorem untilContent_intro {P : IProp GF} {r : GF.I} [HasRank P r] {r' : GF.I} :
    P ⊢ (untilContent P r').1 := .rfl

omit [InvGS GF] in
theorem untilContent_elim {P : IProp GF} {r : GF.I} [HasRank P r] {r' : GF.I} :
    (untilContent P r').1 ⊢ P := .rfl

/-- The guarantee of a content of rank `s` equal to `P`, from the guarantee of `P`. -/
theorem guar_val {P : IProp GF} {r s : GF.I} [HasRank P r] (P' : {P' : IProp GF // Fits s P'})
    (he : P'.1 = P) (hrs : r ≤ s) {G : TrProp (EventCfg Expr State Event)} :
    (P ⊨ₜ G) ⊢ P'.1 ⊨ₜ G := by
  have hPP : P'.1 ⊢ P := he ▸ .rfl
  iintro #H
  iapply guar_mono (P := P) (Q := P'.1) hrs $$ [] H
  iintro !> HP
  iapply hPP $$ HP

/-- The persistent part of `P` until `Q` read as `G₁` until `G₂`: the registered entry of rank
`Rank.max r r'` and its obligation invariant, the guarantees of the formulas, and the state of
`k` and the record of `G₁` at the registration. -/
def untilIGuarPers (N : Namespace) (k : OblId) (P Q : IProp GF) {r r' : GF.I} [HasRank P r]
    [HasRank Q r'] (G₁ G₂ : TrProp (EventCfg Expr State Event)) : IProp GF :=
  iprop(∃ (j p : Nat) (st : HistEntry Expr State Event) (v : Nat) (Ω : Obligations) (fu : Fuel)
      (o : ThreadId),
    regIdx j p (.until (Rank.max r r') N k G₁ G₂) ∗ histEvent p st ∗
    Obl.inv N k (untilContent P r').1 (untilDischarged (Rank.max r r') k G₂) ∗
    (P ⊨ₜ G₁) ∗ (Q ⊨ₜ G₂) ∗ eventObl v (p, Ω) k (.assigned fu o) ∗ recordAt r G₁ p)

/-- `P` until `Q` on `k`, read as `G₁` until `G₂`: the fraction `q` of the user's half of `k`
and the persistent part. -/
@[irreducible]
def untilIGuar (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF) {r r' : GF.I} [HasRank P r]
    [HasRank Q r'] (G₁ G₂ : TrProp (EventCfg Expr State Event)) : IProp GF :=
  iprop(Obl.assigned k q.half ∗ untilIGuarPers N k P Q G₁ G₂)

theorem untilIGuar_unfold (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF) {r r' : GF.I}
    [HasRank P r] [HasRank Q r'] (G₁ G₂ : TrProp (EventCfg Expr State Event)) :
    untilIGuar N k q P Q G₁ G₂ = iprop(Obl.assigned k q.half ∗ untilIGuarPers N k P Q G₁ G₂) := by
  unfold untilIGuar; rfl

/-- `untilI N k q P Q`: `P` until `Q` on the obligation `k` (fraction `q`), read with the
canonical properties of its formulas. -/
@[irreducible]
def untilI (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF) {r r' : GF.I} [HasRank P r]
    [HasRank Q r'] : IProp GF :=
  untilIGuar (Expr := Expr) (State := State) N k q P Q (TrProp.canon P) (TrProp.canon Q)

theorem untilI_eq (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF) {r r' : GF.I}
    [HasRank P r] [HasRank Q r'] :
    untilI N k q P Q =
      untilIGuar (Expr := Expr) (State := State) N k q P Q (TrProp.canon P) (TrProp.canon Q) := by
  unfold untilI; rfl

theorem untilI_unfold (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF) {r r' : GF.I}
    [HasRank P r] [HasRank Q r'] :
    untilI N k q P Q = iprop(Obl.assigned k q.half ∗ untilIGuarPers (Expr := Expr)
      (State := State) N k P Q (TrProp.canon P) (TrProp.canon Q)) := by
  rw [untilI_eq, untilIGuar_unfold]

/-- `finallyI N k q Q`: eventually `Q`, on the obligation `k`. -/
def finallyI (N : Namespace) (k : OblId) (q : Qp) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] :
    IProp GF :=
  untilI (Expr := Expr) (State := State) N k q iprop(True) Q

/-! ### `untilIDone` -/

/-- A fulfilled until, read with `G₂` on the right; nothing is registered. -/
@[irreducible]
def untilIDoneGuar (k : OblId) (Q : IProp GF) {r' : GF.I} [HasRank Q r']
    (G₂ : TrProp (EventCfg Expr State Event)) : IProp GF :=
  iprop(Q ∗ Obl.discharged k ∗ (Q ⊨ₜ G₂))

theorem untilIDoneGuar_unfold (k : OblId) (Q : IProp GF) {r' : GF.I} [HasRank Q r']
    (G₂ : TrProp (EventCfg Expr State Event)) :
    untilIDoneGuar k Q G₂ = iprop(Q ∗ Obl.discharged k ∗ (Q ⊨ₜ G₂)) := by
  unfold untilIDoneGuar; rfl

/-- A fulfilled until: `Q` holds and `k` is discharged. -/
@[irreducible]
def untilIDone (k : OblId) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] : IProp GF :=
  untilIDoneGuar (Expr := Expr) (State := State) k Q (TrProp.canon Q)

theorem untilIDone_eq (k : OblId) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] :
    untilIDone k Q = untilIDoneGuar (Expr := Expr) (State := State) k Q (TrProp.canon Q) := by
  unfold untilIDone; rfl

/-! ## Reading the model under a model update -/

section Read
variable [InvDomain GF] {E : CoPset} {P : IProp GF}

section
variable [TemporalInterp Expr State Event GF]

omit [Fairness.Assumptions Idx Expr State] in
/-- A model update with fancy updates before and after reading the model, at any view, which it
returns unchanged. -/
theorem mupd_read_fupd :
    (∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr),
      historyInterp h n σ tp -∗ temporalInterp Expr State Event -∗
        |={E,∅}=> ∀ (g : List MEvent) (i : Nat) (Ω : Obligations)
        (W : Witnesses) (FW : FairWitMap (Idx × FairWitness)) (tc : Nat)
        (crashed : ThreadId → Prop), modelInterp g i Ω W FW n tc crashed -∗
          modelInterp g i Ω W FW n tc crashed ∗ |={∅,E}=> historyInterp h n σ tp ∗ temporalInterp Expr State Event ∗ P) ⊢
      |={E}=>m P := by
  unfold mupd mupdFancy historyTInterp
  iintro H %h %n %σ %tp ⟨HI, TI⟩
  imod H $$ %h %n %σ %tp HI TI with H
  imodintro
  iapply mupdBase_read
  iintro %g %i %Ω %W %FW %tc %crashed MI
  icases H $$ %g %i %Ω %W %FW %tc %crashed MI with ⟨MI, H⟩
  iframe MI
  imod H with ⟨HI, TI, HP⟩
  imodintro
  iframe HP
  iframe HI
  iexact TI

omit [Fairness.Assumptions Idx Expr State] in
/-- A model update that reads the history and the model, at any view, and updates the
temporal layer. -/
theorem mupd_read :
    (∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (g : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      historyInterp h n σ tp -∗ temporalInterp Expr State Event -∗ modelInterp g i Ω W FW n tc crashed -∗
        modelInterp g i Ω W FW n tc crashed ∗ |={E}=> historyInterp h n σ tp ∗ temporalInterp Expr State Event ∗ P) ⊢
      |={E}=>m P := by
  iintro H
  iapply mupd_read_fupd
  iintro %h %n %σ %tp HI TI
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose %g %i %Ω %W %FW %tc %crashed MI
  icases H $$ %h %n %σ %tp %g %i %Ω %W %FW %tc %crashed HI TI MI with ⟨MI, H⟩
  iframe MI
  imod Hclose with -
  iexact H

end

/-- `mupd_read_fupd` at the registry state. -/
theorem mupd_read_reg_fupd :
    (∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr),
      historyInterp h n σ tp -∗ regState -∗
        |={E,∅}=> ∀ (g : List MEvent) (i : Nat) (Ω : Obligations)
        (W : Witnesses) (FW : FairWitMap (Idx × FairWitness)) (tc : Nat)
        (crashed : ThreadId → Prop), modelInterp g i Ω W FW n tc crashed -∗
          modelInterp g i Ω W FW n tc crashed ∗ |={∅,E}=> historyInterp h n σ tp ∗ regState ∗ P) ⊢
      |={E}=>m P := by
  have h := mupd_read_fupd (Expr := Expr) (State := State) (Event := Event) (GF := GF) (E := E)
    (P := P)
  rw [temporalInterp_reg] at h
  refine Entails.trans ?_ h
  unfold regStateFull
  iintro H %h %n %σ %tp HI ⟨TI, HB⟩
  imod H $$ %h %n %σ %tp HI TI with H
  imodintro
  iintro %g %i %Ω %W %FW %tc %crashed MI
  icases H $$ %g %i %Ω %W %FW %tc %crashed MI with ⟨MI, H⟩
  iframe MI
  imod H with ⟨HI, TI, HP⟩
  imodintro
  iframe HI TI HB HP

/-- `mupd_read` at the registry state. -/
theorem mupd_read_reg :
    (∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (g : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      historyInterp h n σ tp -∗ regState -∗ modelInterp g i Ω W FW n tc crashed -∗
        modelInterp g i Ω W FW n tc crashed ∗ |={E}=> historyInterp h n σ tp ∗ regState ∗ P) ⊢
      |={E}=>m P := by
  have h := mupd_read (Expr := Expr) (State := State) (Event := Event) (GF := GF) (E := E)
    (P := P)
  rw [temporalInterp_reg] at h
  refine Entails.trans ?_ h
  unfold regStateFull
  iintro H %h %n %σ %tp %g %i %Ω %W %FW %tc %crashed HI ⟨TI, HB⟩ MI
  icases H $$ %h %n %σ %tp %g %i %Ω %W %FW %tc %crashed HI TI MI with ⟨MI, H⟩
  iframe MI
  imod H with ⟨HI, TI, HP⟩
  imodintro
  iframe HI TI HB HP

end Read

/-! ## Structure of `alwaysI` -/

section AlwaysStruct

instance alwaysIGuar_persistent (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : Persistent (alwaysIGuar N P G) := by
  rw [alwaysIGuar_unfold]; infer_instance

instance alwaysIAs_persistent (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (V : IProp GF) {r : GF.I} [HasRank V r] :
    Persistent (alwaysIAs (Expr := Expr) (State := State) N P V) := by
  rw [alwaysIAs_eq]; infer_instance

instance alwaysI_persistent (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] :
    Persistent (alwaysI (Expr := Expr) (State := State) N P) := by
  rw [alwaysI_eq]; infer_instance

/-- The formula has the rank of the handle of its invariant. -/
instance alwaysIGuar_hasRank [StateInterpRank Expr State Event GF] (N : Namespace)
    (P : IProp GF) {s t : GF.I} [HasRank P s] [e : RankEq (Rank.succ s) t]
    (G : TrProp (EventCfg Expr State Event)) : HasRank (alwaysIGuar N P G) t := by
  obtain ⟨rfl⟩ := e
  rw [alwaysIGuar_unfold]; infer_instance

instance alwaysIAs_hasRank [StateInterpRank Expr State Event GF] (N : Namespace) (P : IProp GF)
    {s t : GF.I} [HasRank P s] [RankEq (Rank.succ s) t] (V : IProp GF) {r : GF.I}
    [HasRank V r] : HasRank (alwaysIAs (Expr := Expr) (State := State) N P V) t := by
  rw [alwaysIAs_eq]; infer_instance

instance alwaysI_hasRank [StateInterpRank Expr State Event GF] (N : Namespace) (P : IProp GF)
    {s t : GF.I} [HasRank P s] [RankEq (Rank.succ s) t] :
    HasRank (alwaysI (Expr := Expr) (State := State) N P) t := by
  rw [alwaysI_eq]; infer_instance

theorem alwaysIGuar_inv (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : alwaysIGuar N P G ⊢ inv N P := by
  rw [alwaysIGuar_unfold]
  iintro ⟨%j, %r, %st, -, -, HI, -, -⟩
  iexact HI

theorem alwaysIGuar_guar (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : alwaysIGuar N P G ⊢ P ⊨ₜ G := by
  rw [alwaysIGuar_unfold]
  iintro ⟨%j, %r, %st, -, -, -, HG, -⟩
  iexact HG

theorem alwaysIAs_inv (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] (V : IProp GF)
    {r : GF.I} [HasRank V r] : alwaysIAs (Expr := Expr) (State := State) N P V ⊢ inv N P := by
  rw [alwaysIAs_eq]; exact alwaysIGuar_inv N P _

theorem alwaysI_inv (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] :
    alwaysI (Expr := Expr) (State := State) N P ⊢ inv N P := by
  rw [alwaysI_eq]; exact alwaysIGuar_inv N P _

end AlwaysStruct

/-! ## Structure of `untilI` -/

section UntilStruct

instance untilIGuarPers_persistent (N : Namespace) (k : OblId) (P Q : IProp GF) {r r' : GF.I}
    [HasRank P r] [HasRank Q r'] (G₁ G₂ : TrProp (EventCfg Expr State Event)) :
    Persistent (untilIGuarPers N k P Q G₁ G₂) := by
  unfold untilIGuarPers
  infer_instance

instance untilIDoneGuar_persistent (k : OblId) (Q : IProp GF) {r' : GF.I} [HasRank Q r']
    (G₂ : TrProp (EventCfg Expr State Event)) [Persistent Q] :
    Persistent (untilIDoneGuar k Q G₂) := by
  rw [untilIDoneGuar_unfold]; infer_instance

instance untilIDone_persistent (k : OblId) (Q : IProp GF) {r' : GF.I} [HasRank Q r']
    [Persistent Q] : Persistent (untilIDone (Expr := Expr) (State := State) k Q) := by
  rw [untilIDone_eq]; infer_instance

/-- The persistent part has the rank of the handle of its obligation invariant. -/
instance untilIGuarPers_hasRank [StateInterpRank Expr State Event GF] (N : Namespace)
    (k : OblId) (P Q : IProp GF) {r r' m t : GF.I} [HasRank P r] [HasRank Q r']
    [e₁ : RankEq (Rank.max r r') m] [e : RankEq (Rank.succ m) t]
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) : HasRank (untilIGuarPers N k P Q G₁ G₂) t := by
  obtain ⟨rfl⟩ := e₁
  obtain ⟨rfl⟩ := e
  refine ⟨?_⟩
  have hs : Rank.max r r' ≤ Rank.succ (Rank.max r r') := Rank.le_succ _
  have hr : r ≤ Rank.succ (Rank.max r r') := Rank.le_trans (Rank.le_max_left r r') hs
  have hr' : r' ≤ Rank.succ (Rank.max r r') := Rank.le_trans (Rank.le_max_right r r') hs
  have h0 : (Rank.zero : GF.I) ≤ Rank.succ (Rank.max r r') := Rank.zero_le _
  unfold untilIGuarPers
  refine Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ =>
    Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ => ?_
  exact (HasRank.fits_of_le h0).sep ((HasRank.fits_of_le h0).sep
    ((HasRank.fits_of_le Rank.le_rfl).sep ((HasRank.fits_of_le hr).sep
      ((HasRank.fits_of_le hr').sep ((HasRank.fits_of_le h0).sep (HasRank.fits_of_le hr))))))

/-- The formula has the rank of the handle of its obligation invariant. -/
instance untilIGuar_hasRank [StateInterpRank Expr State Event GF] (N : Namespace) (k : OblId)
    (q : Qp) (P Q : IProp GF) {r r' m t : GF.I} [HasRank P r] [HasRank Q r']
    [RankEq (Rank.max r r') m] [RankEq (Rank.succ m) t]
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) : HasRank (untilIGuar N k q P Q G₁ G₂) t := by
  rw [untilIGuar_unfold]; infer_instance

instance untilI_hasRank [StateInterpRank Expr State Event GF] (N : Namespace) (k : OblId)
    (q : Qp) (P Q : IProp GF) {r r' m t : GF.I} [HasRank P r] [HasRank Q r']
    [RankEq (Rank.max r r') m] [RankEq (Rank.succ m) t] :
    HasRank (untilI (Expr := Expr) (State := State) N k q P Q) t := by
  rw [untilI_eq]; infer_instance

instance finallyI_hasRank [StateInterpRank Expr State Event GF] (N : Namespace) (k : OblId)
    (q : Qp) (Q : IProp GF) {r' t : GF.I} [HasRank Q r'] [RankEq (Rank.succ r') t] :
    HasRank (finallyI (Expr := Expr) (State := State) N k q Q) t := by
  unfold finallyI; infer_instance

instance untilIDoneGuar_hasRank [StateInterpRank Expr State Event GF] (k : OblId) (Q : IProp GF)
    {r' : GF.I} [HasRank Q r'] (G₂ : TrProp (EventCfg Expr State Event)) :
    HasRank (untilIDoneGuar k Q G₂) r' := by
  rw [untilIDoneGuar_unfold]; infer_instance

instance untilIDone_hasRank [StateInterpRank Expr State Event GF] (k : OblId) (Q : IProp GF)
    {r' : GF.I} [HasRank Q r'] : HasRank (untilIDone (Expr := Expr) (State := State) k Q) r' := by
  rw [untilIDone_eq]; infer_instance

theorem untilIGuarPers_inv (N : Namespace) (k : OblId) (P Q : IProp GF) {r r' : GF.I}
    [HasRank P r] [HasRank Q r'] (G₁ G₂ : TrProp (EventCfg Expr State Event)) :
    untilIGuarPers N k P Q G₁ G₂ ⊢
      Obl.inv N k (untilContent P r').1 (untilDischarged (Rank.max r r') k G₂) := by
  unfold untilIGuarPers
  iintro ⟨%j, %p, %st, %v, %Ω, %fu, %o, -, -, HI, -⟩
  iexact HI

theorem untilIGuarPers_guar (N : Namespace) (k : OblId) (P Q : IProp GF) {r r' : GF.I}
    [HasRank P r] [HasRank Q r'] (G₁ G₂ : TrProp (EventCfg Expr State Event)) :
    untilIGuarPers N k P Q G₁ G₂ ⊢ (P ⊨ₜ G₁) ∗ (Q ⊨ₜ G₂) := by
  unfold untilIGuarPers
  iintro ⟨%j, %p, %st, %v, %Ω, %fu, %o, -, -, -, HG₁, HG₂, -⟩
  iframe HG₁ HG₂

theorem untilIGuar_guar (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF) {r r' : GF.I}
    [HasRank P r] [HasRank Q r'] (G₁ G₂ : TrProp (EventCfg Expr State Event)) :
    untilIGuar N k q P Q G₁ G₂ ⊢ (P ⊨ₜ G₁) ∗ (Q ⊨ₜ G₂) := by
  rw [untilIGuar_unfold]
  iintro ⟨-, U⟩
  iapply untilIGuarPers_guar $$ U

/-! ### Fractions -/

instance untilIGuar_fractional (N : Namespace) (k : OblId) (P Q : IProp GF) {r r' : GF.I}
    [HasRank P r] [HasRank Q r'] (G₁ G₂ : TrProp (EventCfg Expr State Event)) :
    Fractional (fun q => untilIGuar N k q P Q G₁ G₂) where
  fractional p q := by
    simp only [untilIGuar_unfold]
    rw [Model.Qp.half_add, ((Obl.assigned_fractional k).fractional p.half q.half).to_eq]
    constructor
    · iintro ⟨⟨A₁, A₂⟩, #U⟩
      isplitl [A₁]
      · iframe A₁
        iexact U
      · iframe A₂
        iexact U
    · iintro ⟨⟨A₁, #U⟩, ⟨A₂, -⟩⟩
      iframe A₁ A₂
      iexact U

instance untilIGuar_asFractional (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF)
    {r r' : GF.I} [HasRank P r] [HasRank Q r'] (G₁ G₂ : TrProp (EventCfg Expr State Event))
    {ioΦ ioq} :
    AsFractional (untilIGuar N k q P Q G₁ G₂) ioΦ (fun q => untilIGuar N k q P Q G₁ G₂) ioq q
    where
  as_fractional := .rfl
  as_fractional_fractional := untilIGuar_fractional N k P Q G₁ G₂

instance untilI_fractional (N : Namespace) (k : OblId) (P Q : IProp GF) {r r' : GF.I}
    [HasRank P r] [HasRank Q r'] :
    Fractional (fun q => untilI (Expr := Expr) (State := State) N k q P Q) where
  fractional p q := by
    simp only [untilI_eq]
    exact (untilIGuar_fractional N k P Q _ _).fractional p q

instance untilI_asFractional (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF) {r r' : GF.I}
    [HasRank P r] [HasRank Q r'] {ioΦ ioq} :
    AsFractional (untilI (Expr := Expr) (State := State) N k q P Q) ioΦ
      (fun q => untilI (Expr := Expr) (State := State) N k q P Q) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := untilI_fractional N k P Q

end UntilStruct

end Lantana

/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.GuaranteeRules

/-! # Temporal formulas: `alwaysI`, `untilI`, `finallyI`, `untilIDone`

The registry state and its whole base as the interpretation of the temporal layer
(`regStateFull`, `regTemporalInterp`), whose entries hold the invariants, the guarantees and the
records at their levels (`regEntryInterp`); registering an entry (`TemporalRegister`); the
temporal formulas as `IProp`s, first-order handles of registry entries, with explicit trace
properties (`alwaysIGuar`, `untilIGuar`, `untilIDoneGuar`) and with the canonical ones, and their
ranks; `mupd_read`, a model update that reads the model.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS Idx GF.G]
  [TemporalGS Expr State Event GF.I GF.G]
  [StateInterp Expr State Event (IProp GF)] [Fairness.Assumptions Idx Expr State]

/-! ## The registry and the registered structures -/

/-- What the obligation invariant of an until at level `s` holds once discharged: the
registration of the record of its right property at the discharge. -/
def untilDischarged (s : GF.I) (k : OblId) (G₂ : TrProp (EventCfg Expr State Event)) :
    IProp GF :=
  iprop(∃ (n' i' j : Nat) (Ω' : Obligations), eventObl i' (n', Ω') k .discharged ∗
    regIdx j n' (.record s G₂))

instance untilDischarged_persistent (s : GF.I) (k : OblId)
    (G₂ : TrProp (EventCfg Expr State Event)) : Persistent (untilDischarged s k G₂) := by
  unfold untilDischarged; infer_instance

instance untilDischarged_hasRank (s : GF.I) (k : OblId)
    (G₂ : TrProp (EventCfg Expr State Event)) :
    HasRank (untilDischarged s k G₂) Rank.zero := by
  unfold untilDischarged; infer_instance

/-- The interpretation of a registry entry at level `s` registered at `p`: an invariant (for
`always`) or an obligation invariant (for `until`) of a content, and the guarantee of the
content at `s`; the record itself (for `record`). -/
def regEntryInterp : Nat → RegEntry GF.I (EventCfg Expr State Event) → IProp GF
  | _, .mark => iprop(True)
  | _, .always s N G => iprop(∃ (r : GF.I) (P : IPropAt GF r), inv N P.1 ∗ (P.1 ⊨ₜ[s] G))
  | _, .until s N k G₁ G₂ => iprop(∃ (r : GF.I) (P : IPropAt GF r),
      Obl.inv N k P.1 (untilDischarged s k G₂) ∗ (P.1 ⊨ₜ[s] G₁))
  | p, .record s G => record s G p

/-- The registry state, whose entries are interpreted by `regEntryInterp`. -/
def regState : IProp GF := regStateWith (regEntryInterp (Expr := Expr) (State := State))

/-- The registry state and the whole of its base. -/
def regStateFull : IProp GF :=
  iprop(regState (Expr := Expr) (State := State) ∗
    ∃ m, regBase (Expr := Expr) (State := State) (Event := Event) 1 m)

/-- The temporal layer is interpreted by the registry state and the whole of its base. -/
instance regTemporalInterp : TemporalInterp Expr State Event (IProp GF) := ⟨regStateFull⟩

theorem temporalInterp_reg :
    temporalInterp Expr State Event (PROP := IProp GF) = regStateFull (Expr := Expr)
      (State := State) :=
  rfl

instance regEntryInterp_persistent (p : Nat) (e : RegEntry GF.I (EventCfg Expr State Event)) :
    Persistent
      (regEntryInterp (Expr := Expr) (State := State) (Event := Event) (GF := GF) p e) := by
  rcases e with _ | ⟨s, N, G⟩ | ⟨s, N, k, G₁, G₂⟩ | ⟨s, G⟩ <;> unfold regEntryInterp <;>
    infer_instance

instance regEntries_persistent (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) :
    Persistent (regEntries
      (regEntryInterp (Expr := Expr) (State := State) (Event := Event) (GF := GF)) l) := by
  unfold regEntries; infer_instance

/-- The temporal layer registers every entry; the registry state does
(`regTemporalInterp_register`). -/
class TemporalRegister (Expr State Event : outParam Type) (GF : WorldSig) {Val Idx : Type}
    [Language Expr State Event Val] [Crash Expr State Event Val] [InvGS GF] [ModelGS Idx GF.G]
    [TemporalGS Expr State Event GF.I GF.G] [StateInterp Expr State Event (IProp GF)]
    [Fairness.Assumptions Idx Expr State] [TemporalInterp Expr State Event (IProp GF)] :
    Prop where
  /-- Registering the entry `e` at the current position `n`, given its interpretation. -/
  register : ∀ (e : RegEntry GF.I (EventCfg Expr State Event))
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr),
      temporalInterp Expr State Event ⊢
        (∀ st : HistEntry Expr State Event, histEvent n st -∗
          regEntryInterp (Expr := Expr) (State := State) n e) -∗
        historyInterp h n σ tp ==∗
        historyInterp h n σ tp ∗ temporalInterp Expr State Event ∗ ∃ j, regIdx j n e

/-- `TemporalRegister.register` with the layer found by instance search. -/
theorem temporalInterp_register [TemporalInterp Expr State Event (IProp GF)]
    [TemporalRegister Expr State Event GF] (e : RegEntry GF.I (EventCfg Expr State Event))
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr) :
    temporalInterp Expr State Event ⊢
      (∀ st : HistEntry Expr State Event, histEvent n st -∗
        regEntryInterp (Expr := Expr) (State := State) n e) -∗
      historyInterp h n σ tp ==∗
      historyInterp h n σ tp ∗ temporalInterp Expr State Event ∗ ∃ j, regIdx j n e :=
  TemporalRegister.register e h n σ tp

instance regTemporalInterp_register : TemporalRegister Expr State Event GF where
  register e h n σ tp := by
    rw [temporalInterp_reg]
    unfold regStateFull regState
    iintro ⟨TI, HB⟩ He HI
    imod reg_register _ e h n σ tp $$ TI He HI with ⟨HI, TI, Hj⟩
    imodintro
    iframe HI TI HB Hj

/-! ### `alwaysI` -/

/-- The invariant `P` of rank `s`, registered at a position `p` with the trace property `G` of
its content at the level `s`, beside the registration of the record of `G` at `p`. -/
@[irreducible]
def alwaysIGuar (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : IProp GF :=
  iprop(∃ (j j' p : Nat) (st : HistEntry Expr State Event),
    regIdx j p (.always s N G) ∗ regIdx j' p (.record s G) ∗ histEvent p st ∗ inv N P)

omit [StateInterp Expr State Event (IProp GF)] in
theorem alwaysIGuar_unfold (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) :
    alwaysIGuar N P G = iprop(∃ (j j' p : Nat) (st : HistEntry Expr State Event),
      regIdx j p (.always s N G) ∗ regIdx j' p (.record s G) ∗ histEvent p st ∗ inv N P) := by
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

/-- The persistent part of `P` until a right formula read as `G₁` until `G₂` at the level `s`:
the registered entry and its obligation invariant, the state of `k` and the registration of the
record of `G₁`, all at the registration position. -/
def untilIGuarPers (s : GF.I) (N : Namespace) (k : OblId) (P : IProp GF) {r : GF.I}
    [HasRank P r] (G₁ G₂ : TrProp (EventCfg Expr State Event)) : IProp GF :=
  iprop(∃ (j j' p : Nat) (st : HistEntry Expr State Event) (v : Nat) (Ω : Obligations)
      (fu : Fuel) (o : ThreadId),
    regIdx j p (.until s N k G₁ G₂) ∗ regIdx j' p (.record s G₁) ∗ histEvent p st ∗
    Obl.inv N k P (untilDischarged s k G₂) ∗ eventObl v (p, Ω) k (.assigned fu o))

/-- `P` until `Q` on `k`, read as `G₁` until `G₂` at the level `s`: the fraction `q` of the
user's half of `k`, the validity of the guarantee of `Q`, and the persistent part. -/
@[irreducible]
def untilIGuar (s : GF.I) (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF) {r : GF.I}
    [HasRank P r] (G₁ G₂ : TrProp (EventCfg Expr State Event)) : IProp GF :=
  iprop(Obl.assigned k q.half ∗ ⌜⊢ Q ⊨ₜ[s] G₂⌝ ∗ untilIGuarPers s N k P G₁ G₂)

theorem untilIGuar_unfold (s : GF.I) (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF)
    {r : GF.I} [HasRank P r] (G₁ G₂ : TrProp (EventCfg Expr State Event)) :
    untilIGuar s N k q P Q G₁ G₂ =
      iprop(Obl.assigned k q.half ∗ ⌜⊢ Q ⊨ₜ[s] G₂⌝ ∗ untilIGuarPers s N k P G₁ G₂) := by
  unfold untilIGuar; rfl

/-- `untilI N k q P Q`: `P` until `Q` on the obligation `k` (fraction `q`), read with the
canonical properties of its formulas, at the greater of their ranks. -/
@[irreducible]
def untilI (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF) {r r' : GF.I} [HasRank P r]
    [HasRank Q r'] : IProp GF :=
  untilIGuar (Expr := Expr) (State := State) (Rank.max r r') N k q P Q (TrProp.canon P)
    (TrProp.canon Q)

theorem untilI_eq (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF) {r r' : GF.I}
    [HasRank P r] [HasRank Q r'] :
    untilI N k q P Q = untilIGuar (Expr := Expr) (State := State) (Rank.max r r') N k q P Q
      (TrProp.canon P) (TrProp.canon Q) := by
  unfold untilI; rfl

/-- `finallyI N k q Q`: eventually `Q`, on the obligation `k`. -/
def finallyI (N : Namespace) (k : OblId) (q : Qp) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] :
    IProp GF :=
  untilI (Expr := Expr) (State := State) N k q iprop(True) Q

/-! ### `untilIDone` -/

/-- A fulfilled until, read with `G₂` on the right at the level `s`; nothing is registered. -/
@[irreducible]
def untilIDoneGuar (s : GF.I) (k : OblId) (Q : IProp GF)
    (G₂ : TrProp (EventCfg Expr State Event)) : IProp GF :=
  iprop(Q ∗ Obl.discharged k ∗ ⌜⊢ Q ⊨ₜ[s] G₂⌝)

theorem untilIDoneGuar_unfold (s : GF.I) (k : OblId) (Q : IProp GF)
    (G₂ : TrProp (EventCfg Expr State Event)) :
    untilIDoneGuar s k Q G₂ = iprop(Q ∗ Obl.discharged k ∗ ⌜⊢ Q ⊨ₜ[s] G₂⌝) := by
  unfold untilIDoneGuar; rfl

/-- A fulfilled until: `Q` holds and `k` is discharged. -/
@[irreducible]
def untilIDone (k : OblId) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] : IProp GF :=
  untilIDoneGuar (Expr := Expr) (State := State) r' k Q (TrProp.canon Q)

theorem untilIDone_eq (k : OblId) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] :
    untilIDone k Q = untilIDoneGuar (Expr := Expr) (State := State) r' k Q (TrProp.canon Q) := by
  unfold untilIDone; rfl

/-! ## Reading the model under a model update -/

section Read
variable {E : CoPset} {P : IProp GF}

section
variable [TemporalInterp Expr State Event (IProp GF)]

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
instance alwaysIGuar_hasRank (N : Namespace) (P : IProp GF) {s t : GF.I} [HasRank P s]
    [e : RankEq (Rank.succ s) t] (G : TrProp (EventCfg Expr State Event)) :
    HasRank (alwaysIGuar N P G) t := by
  obtain ⟨rfl⟩ := e
  rw [alwaysIGuar_unfold]; infer_instance

instance alwaysIAs_hasRank (N : Namespace) (P : IProp GF) {s t : GF.I} [HasRank P s]
    [RankEq (Rank.succ s) t] (V : IProp GF) {r : GF.I} [HasRank V r] :
    HasRank (alwaysIAs (Expr := Expr) (State := State) N P V) t := by
  rw [alwaysIAs_eq]; infer_instance

instance alwaysI_hasRank (N : Namespace) (P : IProp GF) {s t : GF.I} [HasRank P s]
    [RankEq (Rank.succ s) t] :
    HasRank (alwaysI (Expr := Expr) (State := State) N P) t := by
  rw [alwaysI_eq]; infer_instance

omit [StateInterp Expr State Event (IProp GF)] in
theorem alwaysIGuar_inv (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : alwaysIGuar N P G ⊢ inv N P := by
  rw [alwaysIGuar_unfold]
  iintro ⟨%j, %j', %p, %st, -, -, -, HI⟩
  iexact HI

theorem alwaysIAs_inv (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] (V : IProp GF)
    {r : GF.I} [HasRank V r] : alwaysIAs (Expr := Expr) (State := State) N P V ⊢ inv N P := by
  rw [alwaysIAs_eq]; exact alwaysIGuar_inv N P _

theorem alwaysI_inv (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] :
    alwaysI (Expr := Expr) (State := State) N P ⊢ inv N P := by
  rw [alwaysI_eq]; exact alwaysIGuar_inv N P _

end AlwaysStruct

/-! ## Structure of `untilI` -/

section UntilStruct

instance untilIGuarPers_persistent (s : GF.I) (N : Namespace) (k : OblId) (P : IProp GF)
    {r : GF.I} [HasRank P r] (G₁ G₂ : TrProp (EventCfg Expr State Event)) :
    Persistent (untilIGuarPers s N k P G₁ G₂) := by
  unfold untilIGuarPers
  infer_instance

instance untilIDoneGuar_persistent (s : GF.I) (k : OblId) (Q : IProp GF)
    (G₂ : TrProp (EventCfg Expr State Event)) [Persistent Q] :
    Persistent (untilIDoneGuar s k Q G₂) := by
  rw [untilIDoneGuar_unfold]; infer_instance

instance untilIDone_persistent (k : OblId) (Q : IProp GF) {r' : GF.I} [HasRank Q r']
    [Persistent Q] : Persistent (untilIDone (Expr := Expr) (State := State) k Q) := by
  rw [untilIDone_eq]; infer_instance

/-- The persistent part has the rank of the handle of its obligation invariant. -/
instance untilIGuarPers_hasRank (s : GF.I) (N : Namespace) (k : OblId) (P : IProp GF)
    {r t : GF.I} [HasRank P r] [e : RankEq (Rank.succ r) t]
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) : HasRank (untilIGuarPers s N k P G₁ G₂) t := by
  obtain ⟨rfl⟩ := e
  unfold untilIGuarPers; infer_instance

/-- The formula has the rank of the handle of its obligation invariant. -/
instance untilIGuar_hasRank (s : GF.I) (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF)
    {r t : GF.I} [HasRank P r] [RankEq (Rank.succ r) t]
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) :
    HasRank (untilIGuar s N k q P Q G₁ G₂) t := by
  rw [untilIGuar_unfold]; infer_instance

/-- The formula at the rank of a handle of a content of the greater of the ranks of its
formulas. -/
instance untilI_hasRank (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF)
    {r r' m t : GF.I} [HasRank P r] [HasRank Q r'] [e₁ : RankEq (Rank.max r r') m]
    [e : RankEq (Rank.succ m) t] :
    HasRank (untilI (Expr := Expr) (State := State) N k q P Q) t := by
  obtain ⟨rfl⟩ := e₁
  obtain ⟨rfl⟩ := e
  rw [untilI_eq]
  exact ⟨HasRank.fits_of_le (P := untilIGuar (Expr := Expr) (State := State) (Rank.max r r') N k
    q P Q (TrProp.canon P) (TrProp.canon Q))
    (Rank.succ_le_of_lt (Rank.lt_of_le_of_lt (Rank.le_max_left r r') (Rank.lt_succ _)))⟩

instance finallyI_hasRank (N : Namespace) (k : OblId) (q : Qp) (Q : IProp GF) {r' t : GF.I}
    [HasRank Q r'] [RankEq (Rank.succ r') t] :
    HasRank (finallyI (Expr := Expr) (State := State) N k q Q) t := by
  unfold finallyI; infer_instance

instance untilIDoneGuar_hasRank (s : GF.I) (k : OblId) (Q : IProp GF) {r' : GF.I}
    [HasRank Q r'] (G₂ : TrProp (EventCfg Expr State Event)) :
    HasRank (untilIDoneGuar s k Q G₂) r' := by
  rw [untilIDoneGuar_unfold]; infer_instance

instance untilIDone_hasRank (k : OblId) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] :
    HasRank (untilIDone (Expr := Expr) (State := State) k Q) r' := by
  rw [untilIDone_eq]; infer_instance

omit [StateInterp Expr State Event (IProp GF)] [Fairness.Assumptions Idx Expr State] in
theorem untilIGuarPers_inv (s : GF.I) (N : Namespace) (k : OblId) (P : IProp GF) {r : GF.I}
    [HasRank P r] (G₁ G₂ : TrProp (EventCfg Expr State Event)) :
    untilIGuarPers s N k P G₁ G₂ ⊢ Obl.inv N k P (untilDischarged s k G₂) := by
  unfold untilIGuarPers
  iintro ⟨%j, %j', %p, %st, %v, %Ω, %fu, %o, -, -, -, HI, -⟩
  iexact HI

/-! ### Fractions -/

instance untilIGuar_fractional (s : GF.I) (N : Namespace) (k : OblId) (P Q : IProp GF)
    {r : GF.I} [HasRank P r] (G₁ G₂ : TrProp (EventCfg Expr State Event)) :
    Fractional (fun q => untilIGuar s N k q P Q G₁ G₂) where
  fractional p q := by
    simp only [untilIGuar_unfold]
    rw [Model.Qp.half_add, ((Obl.assigned_fractional k).fractional p.half q.half).to_eq]
    constructor
    · iintro ⟨⟨A₁, A₂⟩, %hQ, #U⟩
      isplitl [A₁]
      · iframe A₁ U
        ipureintro
        exact hQ
      · iframe A₂ U
        ipureintro
        exact hQ
    · iintro ⟨⟨A₁, %hQ, #U⟩, ⟨A₂, -⟩⟩
      iframe A₁ A₂ U
      ipureintro
      exact hQ

instance untilIGuar_asFractional (s : GF.I) (N : Namespace) (k : OblId) (q : Qp)
    (P Q : IProp GF) {r : GF.I} [HasRank P r] (G₁ G₂ : TrProp (EventCfg Expr State Event))
    {ioΦ ioq} :
    AsFractional (untilIGuar s N k q P Q G₁ G₂) ioΦ (fun q => untilIGuar s N k q P Q G₁ G₂) ioq
      q where
  as_fractional := .rfl
  as_fractional_fractional := untilIGuar_fractional s N k P Q G₁ G₂

instance untilI_fractional (N : Namespace) (k : OblId) (P Q : IProp GF) {r r' : GF.I}
    [HasRank P r] [HasRank Q r'] :
    Fractional (fun q => untilI (Expr := Expr) (State := State) N k q P Q) where
  fractional p q := by
    simp only [untilI_eq]
    exact (untilIGuar_fractional _ N k P Q _ _).fractional p q

instance untilI_asFractional (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF) {r r' : GF.I}
    [HasRank P r] [HasRank Q r'] {ioΦ ioq} :
    AsFractional (untilI (Expr := Expr) (State := State) N k q P Q) ioΦ
      (fun q => untilI (Expr := Expr) (State := State) N k q P Q) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := untilI_fractional N k P Q

end UntilStruct

end Lantana

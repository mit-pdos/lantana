/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.GuaranteeRules

/-! # Temporal formulas: the registry, `alwaysIGuarAt`, `untilIGuar`, `untilIDoneGuar`

The registry state and its whole base as the interpretation of the temporal layer
(`regStateFull`, `regTemporalInterp`; at every decoder, `regTemporalInterpDec`), whose entries
hold the invariants, the guarantees and the records at their levels (`regEntryInterp`): the
content of a registered formula is a label read by the decoder. Registering an entry
(`TemporalRegister_gen`); the temporal formulas as propositions, first-order handles of registry
entries, at an explicit level and with explicit trace properties (`alwaysIGuarAt`, `untilIGuar`,
`untilIDoneGuar`); `mupd_read`, a model update that reads the model. The forms at the rank of
the content are in `Lantana.Trace.Ranks.TemporalFormula`.
-/
@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig}
  {Nm K : Type _} [LogicG PROP GS Nm K] [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [DecGS PROP K] [ModelGS_gen Idx GS]
  [TemporalGS_gen Expr State Event Lv GS]
  [StateInterp_gen Expr State Event PROP] [Fairness.Assumptions Idx Expr State]

/-! ## The registry and the registered structures -/

/-- What the obligation invariant of an until at level `s` holds once discharged: the
registration of the record of its right property at the discharge. -/
def untilDischarged (s : Lv) (k : OblId) (G₂ : TrProp (EventCfg Expr State Event)) :
    PROP :=
  iprop(∃ (n' i' j : Nat) (Ω' : Obligations), eventObl i' (n', Ω') k .discharged ∗
    regIdx j n' (.record s G₂))

instance untilDischarged_persistent (s : Lv) (k : OblId)
    (G₂ : TrProp (EventCfg Expr State Event)) :
    Persistent (untilDischarged (PROP := PROP) s k G₂) := by
  unfold untilDischarged; infer_instance

/-- The interpretation of a registry entry at level `s` registered at `p`: the invariant of a
label (for `always`) or the obligation invariant of a content under a label (for `until`), and the
guarantee at `s` of the content; the record itself (for `record`). -/
def regEntryInterp : Nat → RegEntry Lv (EventCfg Expr State Event) → PROP
  | _, .mark => iprop(True)
  | _, .always s N G => iprop(∃ c : K, invL N c ∗ (DecGS.dec c ⊨ₜ[s] G))
  | _, .until s N k G₁ G₂ => iprop(∃ (P : PROP) (c : K)
      (_ : Stored (Obl.content k P (untilDischarged s k G₂)) c),
      Obl.inv N k P (untilDischarged s k G₂) ∗ (P ⊨ₜ[s] G₁))
  | p, .record s G => record s G p

/-- The interpretation of an `always` entry, from the invariant of a content and its guarantee. -/
theorem regEntryInterp_always_intro (p : Nat) (s : Lv) (N : Namespace) (P : PROP) {c : K}
    [Stored P c] (G : TrProp (EventCfg Expr State Event)) :
    inv N P ∗ (P ⊨ₜ[s] G) ⊢ regEntryInterp (Expr := Expr) (State := State) p (.always s N G) := by
  unfold regEntryInterp
  iintro ⟨HI, HG⟩
  iexists c
  rw [Stored.dec_eq (P := P)]
  unfold Mask.inv
  iframe HI HG

/-- The interpretation of an `until` entry, from the obligation invariant of a content and the
guarantee of the content. -/
theorem regEntryInterp_until_intro (p : Nat) (s : Lv) (N : Namespace) (k : OblId) (P : PROP)
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) {c : K}
    [Stored (Obl.content k P (untilDischarged s k G₂)) c] :
    Obl.inv N k P (untilDischarged s k G₂) ∗ (P ⊨ₜ[s] G₁) ⊢
      regEntryInterp (Expr := Expr) (State := State) p (.until s N k G₁ G₂) := by
  unfold regEntryInterp
  iintro ⟨HI, HG⟩
  iexists P, c, inferInstance
  iframe HI HG

/-- The registry state, whose entries are interpreted by `regEntryInterp`. -/
def regState : PROP := regStateWith (regEntryInterp (Expr := Expr) (State := State))

/-- The registry state and the whole of its base. -/
def regStateFull : PROP :=
  iprop(regState (Expr := Expr) (State := State) ∗
    ∃ m, regBase (Expr := Expr) (State := State) (Event := Event) 1 m)

/-- The temporal layer is interpreted by the registry state and the whole of its base. -/
instance regTemporalInterp : TemporalInterp_gen Expr State Event PROP := ⟨regStateFull⟩

omit [DecGS PROP K] in
/-- The registry state and its base interpret the temporal layer at every decoder. -/
instance regTemporalInterpDec : TemporalInterpDec Expr State Event PROP K :=
  ⟨fun _ => regTemporalInterp⟩

theorem temporalInterp_reg :
    temporalInterp Expr State Event (PROP := PROP) = regStateFull (Expr := Expr)
      (State := State) :=
  rfl

instance regEntryInterp_persistent (p : Nat) (e : RegEntry Lv (EventCfg Expr State Event)) :
    Persistent
      (regEntryInterp (Expr := Expr) (State := State) (Event := Event) (PROP := PROP) p e) := by
  rcases e with _ | ⟨s, N, G⟩ | ⟨s, N, k, G₁, G₂⟩ | ⟨s, G⟩ <;> unfold regEntryInterp <;>
    infer_instance

instance regEntries_persistent (l : List (Nat × RegEntry Lv (EventCfg Expr State Event))) :
    Persistent (regEntries
      (regEntryInterp (Expr := Expr) (State := State) (Event := Event) (PROP := PROP)) l) := by
  unfold regEntries; infer_instance

/-- The temporal layer registers every entry; the registry state does
(`regTemporalInterp_register`). -/
class TemporalRegister_gen (Expr State Event : outParam Type) (PROP : Type _) {Lv : Type _}
    [Level Lv] {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K] {Val Idx : Type}
    [Language Expr State Event Val] [Crash Expr State Event Val] [DecGS PROP K] [ModelGS_gen Idx GS]
    [TemporalGS_gen Expr State Event Lv GS] [StateInterp_gen Expr State Event PROP]
    [Fairness.Assumptions Idx Expr State] [TemporalInterp_gen Expr State Event PROP] :
    Prop where
  /-- Registering the entry `e` at the current position `n`, given its interpretation. -/
  register : ∀ (e : RegEntry Lv (EventCfg Expr State Event))
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr),
      temporalInterp Expr State Event ⊢
        (∀ st : HistEntry Expr State Event, histEvent (G := GS) n st -∗
          regEntryInterp (Expr := Expr) (State := State) (PROP := PROP) n e) -∗
        historyInterp h n σ tp ==∗
        historyInterp h n σ tp ∗ temporalInterp Expr State Event ∗ ∃ j, regIdx (G := GS) j n e

/-- `TemporalRegister_gen.register` with the layer found by instance search. -/
theorem temporalInterp_register [TemporalInterp_gen Expr State Event PROP]
    [TemporalRegister_gen Expr State Event PROP] (e : RegEntry Lv (EventCfg Expr State Event))
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr) :
    temporalInterp Expr State Event (PROP := PROP) ⊢
      (∀ st : HistEntry Expr State Event, histEvent n st -∗
        regEntryInterp (Expr := Expr) (State := State) n e) -∗
      historyInterp h n σ tp ==∗
      historyInterp h n σ tp ∗ temporalInterp Expr State Event ∗ ∃ j, regIdx j n e :=
  TemporalRegister_gen.register e h n σ tp

instance regTemporalInterp_register : TemporalRegister_gen Expr State Event PROP where
  register e h n σ tp := by
    rw [temporalInterp_reg]
    unfold regStateFull regState
    iintro ⟨TI, HB⟩ He HI
    imod reg_register _ e h n σ tp $$ TI He HI with ⟨HI, TI, Hj⟩
    imodintro
    iframe HI TI HB Hj

/-! ### `alwaysIGuarAt` -/

/-- The invariant of a content `P` stored under a label, registered at a position `p` at the
level `s` with the trace property `G` of `P`, beside the registration of the record of `G` at
`p`. -/
@[irreducible]
def alwaysIGuarAt (s : Lv) (N : Namespace) (P : PROP) {c : K} [Stored P c]
    (G : TrProp (EventCfg Expr State Event)) : PROP :=
  iprop(∃ (j j' p : Nat) (st : HistEntry Expr State Event),
    regIdx j p (.always s N G) ∗ regIdx j' p (.record s G) ∗ histEvent p st ∗ inv N P)

omit [Level Lv] [StateInterp_gen Expr State Event PROP] in
theorem alwaysIGuarAt_unfold (s : Lv) (N : Namespace) (P : PROP) {c : K} [Stored P c]
    (G : TrProp (EventCfg Expr State Event)) :
    alwaysIGuarAt s N P G = iprop(∃ (j j' p : Nat) (st : HistEntry Expr State Event),
      regIdx j p (.always s N G) ∗ regIdx j' p (.record s G) ∗ histEvent p st ∗ inv N P) := by
  unfold alwaysIGuarAt; rfl

/-! ### `untilIGuar` -/

/-- The persistent part of `P` until a right formula read as `G₁` until `G₂` at the level `s`:
the registered entry and its obligation invariant, the state of `k` and the registration of the
record of `G₁`, all at the registration position. -/
def untilIGuarPers (s : Lv) (N : Namespace) (k : OblId) (P : PROP)
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) {c : K}
    [Stored (Obl.content k P (untilDischarged s k G₂)) c] : PROP :=
  iprop(∃ (j j' p : Nat) (st : HistEntry Expr State Event) (v : Nat) (Ω : Obligations)
      (fu : Fuel) (o : ThreadId),
    regIdx j p (.until s N k G₁ G₂) ∗ regIdx j' p (.record s G₁) ∗ histEvent p st ∗
    Obl.inv N k P (untilDischarged s k G₂) ∗ eventObl v (p, Ω) k (.assigned fu o))

/-- `P` until `Q` on `k`, read as `G₁` until `G₂` at the level `s`: the fraction `q` of the
user's half of `k`, the validity of the guarantee of `Q`, and the persistent part. -/
@[irreducible]
def untilIGuar (s : Lv) (N : Namespace) (k : OblId) (q : Qp) (P Q : PROP)
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) {c : K}
    [Stored (Obl.content k P (untilDischarged s k G₂)) c] : PROP :=
  iprop(Obl.assigned k q.half ∗ ⌜⊢ Q ⊨ₜ[s] G₂⌝ ∗ untilIGuarPers s N k P G₁ G₂)

theorem untilIGuar_unfold (s : Lv) (N : Namespace) (k : OblId) (q : Qp) (P Q : PROP)
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) {c : K}
    [Stored (Obl.content k P (untilDischarged s k G₂)) c] :
    untilIGuar s N k q P Q G₁ G₂ =
      iprop(Obl.assigned k q.half ∗ ⌜⊢ Q ⊨ₜ[s] G₂⌝ ∗ untilIGuarPers s N k P G₁ G₂) := by
  unfold untilIGuar; rfl

/-! ### `untilIDoneGuar` -/

/-- A fulfilled until, read with `G₂` on the right at the level `s`; nothing is registered. -/
@[irreducible]
def untilIDoneGuar (s : Lv) (k : OblId) (Q : PROP)
    (G₂ : TrProp (EventCfg Expr State Event)) : PROP :=
  iprop(Q ∗ Obl.discharged k ∗ ⌜⊢ Q ⊨ₜ[s] G₂⌝)

theorem untilIDoneGuar_unfold (s : Lv) (k : OblId) (Q : PROP)
    (G₂ : TrProp (EventCfg Expr State Event)) :
    untilIDoneGuar s k Q G₂ = iprop(Q ∗ Obl.discharged k ∗ ⌜⊢ Q ⊨ₜ[s] G₂⌝) := by
  unfold untilIDoneGuar; rfl

/-! ## Reading the model under a model update -/

section Read
variable {E : CoPset} {P : PROP}

section
variable [TemporalInterp_gen Expr State Event PROP]

omit [Level Lv] [Fairness.Assumptions Idx Expr State] in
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

omit [Level Lv] [Fairness.Assumptions Idx Expr State] in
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
  have h := mupd_read_fupd (Expr := Expr) (State := State) (Event := Event) (PROP := PROP) (E := E)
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
  have h := mupd_read (Expr := Expr) (State := State) (Event := Event) (PROP := PROP) (E := E)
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

/-! ## Structure of `alwaysIGuarAt` -/

section AlwaysStruct

instance alwaysIGuarAt_persistent (s : Lv) (N : Namespace) (P : PROP) {c : K} [Stored P c]
    (G : TrProp (EventCfg Expr State Event)) : Persistent (alwaysIGuarAt s N P G) := by
  rw [alwaysIGuarAt_unfold]; infer_instance

omit [Level Lv] [StateInterp_gen Expr State Event PROP] in
theorem alwaysIGuarAt_inv (s : Lv) (N : Namespace) (P : PROP) {c : K} [Stored P c]
    (G : TrProp (EventCfg Expr State Event)) : alwaysIGuarAt s N P G ⊢ inv N P := by
  rw [alwaysIGuarAt_unfold]
  iintro ⟨%j, %j', %p, %st, -, -, -, HI⟩
  iexact HI

end AlwaysStruct

/-! ## Structure of `untilIGuar` -/

section UntilStruct

instance untilIGuarPers_persistent (s : Lv) (N : Namespace) (k : OblId) (P : PROP)
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) {c : K}
    [Stored (Obl.content k P (untilDischarged s k G₂)) c] :
    Persistent (untilIGuarPers s N k P G₁ G₂) := by
  unfold untilIGuarPers
  infer_instance

instance untilIDoneGuar_persistent (s : Lv) (k : OblId) (Q : PROP)
    (G₂ : TrProp (EventCfg Expr State Event)) [Persistent Q] :
    Persistent (untilIDoneGuar s k Q G₂) := by
  rw [untilIDoneGuar_unfold]; infer_instance

omit [Level Lv] [StateInterp_gen Expr State Event PROP] [Fairness.Assumptions Idx Expr State] in
theorem untilIGuarPers_inv (s : Lv) (N : Namespace) (k : OblId) (P : PROP)
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) {c : K}
    [Stored (Obl.content k P (untilDischarged s k G₂)) c] :
    untilIGuarPers s N k P G₁ G₂ ⊢ Obl.inv N k P (untilDischarged s k G₂) := by
  unfold untilIGuarPers
  iintro ⟨%j, %j', %p, %st, %v, %Ω, %fu, %o, -, -, -, HI, -⟩
  iexact HI

/-! ### Fractions -/

instance untilIGuar_fractional (s : Lv) (N : Namespace) (k : OblId) (P Q : PROP)
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) {c : K}
    [Stored (Obl.content k P (untilDischarged s k G₂)) c] :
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

instance untilIGuar_asFractional (s : Lv) (N : Namespace) (k : OblId) (q : Qp)
    (P Q : PROP) (G₁ G₂ : TrProp (EventCfg Expr State Event)) {c : K}
    [Stored (Obl.content k P (untilDischarged s k G₂)) c] {ioΦ ioq} :
    AsFractional (untilIGuar s N k q P Q G₁ G₂) ioΦ (fun q => untilIGuar s N k q P Q G₁ G₂) ioq
      q where
  as_fractional := .rfl
  as_fractional_fractional := untilIGuar_fractional s N k P Q G₁ G₂

end UntilStruct

end Lantana

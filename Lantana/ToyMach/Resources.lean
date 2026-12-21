/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Crash
public import Lantana.ToyMach.Fairness
public import Lantana.ToyMach.Spec
public import Lantana.Lib.GhostVar
public import Lantana.Lib.GhostMapAt
public import Lantana.Lib.MonoListAt
public import Lantana.Lib.MonoNatAt

/-! # ToyMach: the ghost state

The events so far, which parse as eras, and the pure facts of the state; the toy's ghost state, a
component of the base; and the mirrors of the state, of which the state interpretation holds one
half.

The toy's ghost state is one algebra, `ToyR`, which a base holds when `ToyIn B`, as the cells of
the model and of the trace layer. The mirrors fixed once per development are its cells with no
ghost name: the generation and the power bit (`powerVar`), the generation as a monotone number
(`genAuth`, `eraOver`), the events so far (`eventsVar`), the names of the eras (`erasAuth`,
`eraName`), and the records of the bills and of the halted harts (`Lantana.ToyMach.Ledger`). The
mirrors of an era are created at its power-on, under the names `EraNames` that the era's entry in
`erasAuth` records: its stores (`storesHalf`, `storesSnap`), its reservation (`resvVar`), its
queue (`queueVar`) and the bytes it has emitted (`outShare`, `outVar`, `outSnap`), in the named
libraries of `Lantana/Lib/`, whose maps of names are the last cells of `ToyR`. Every mirror lives
in the base and has the rank zero. The ghost variables at a component, which the library lacks,
are stated first (`ghostVarAt`). The ledger and the state interpretation are in
`Lantana.ToyMach.Ledger`. See `docs/toymach.md`, §3.1.

## Main statements
`ghostVarAt`, `Eras`, `StateOk`, `EraNames`, `Promise`, `ToyR`, `ToyIn`, `stateMirrors`,
`stateMirrors_live`, `stateMirrors_cut`, `stateMirrors_powerOn`, `storesHalf_update`,
`outShare_update`, `eraMirror_alloc` -/

@[expose] public noncomputable section

/-! ## Ghost variables at a component -/

namespace Lantana
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex

section GhostVarAt

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {A : Type}

/-- The fraction `dq` of the ghost variable at the component `c`, which holds `a`: the ghost
variables of `Lantana/Lib/GhostVar.lean` with no name. The algebra of a variable has no unit, so
the component is its option. A development fixes such a variable once, in its base; its initial
element, the whole of it (`ghostVarAt_init_valid`), replaces allocation. -/
def ghostVarAt (c : Component (Option (GhostVarR A)) B) (dq : DFrac) (a : A) : iProp B GF :=
  ownOf (Component.base.comp c) (some (DFracAgree.mk dq ⟨a⟩) : Option (GhostVarR A))

variable {c : Component (Option (GhostVarR A)) B} {dq dq₁ dq₂ : DFrac} {q₁ q₂ : Qp} {a a₁ a₂ : A}

/-- A variable at a component lives in the base. -/
instance HasRank.ghostVarAt (c : Component (Option (GhostVarR A)) B) (dq : DFrac) (a : A) :
    HasRank (ghostVarAt c dq a : iProp B GF) Rank.zero :=
  HasRank.ownM_base _

/-- `ghostVar_op` at a component. -/
theorem ghostVarAt_op :
    ghostVarAt c (dq₁ • dq₂) a ⊣⊢ (ghostVarAt c dq₁ a ∗ ghostVarAt c dq₂ a : iProp B GF) := by
  unfold ghostVarAt
  rw [DFracAgree.mk_op, Option.some_op]
  exact ownOf_op

/-- `ghostVar_fractional` at a component. -/
instance ghostVarAt_fractional (c : Component (Option (GhostVarR A)) B) (a : A) :
    Fractional (fun q : Qp => (ghostVarAt c (.own q) a : iProp B GF)) where
  fractional p q := ghostVarAt_op (dq₁ := .own p) (dq₂ := .own q)

/-- `asFractional_ghostVar` at a component. -/
instance asFractional_ghostVarAt {ioΦ ioq : InOut} (c : Component (Option (GhostVarR A)) B) (a : A)
    (q : Qp) :
    AsFractional (ghostVarAt c (.own q) a : iProp B GF) ioΦ (fun q => ghostVarAt c (.own q) a)
      ioq q where
  as_fractional := .rfl
  as_fractional_fractional := ghostVarAt_fractional c a

/-- The whole of a variable is two halves. -/
theorem ghostVarAt_halves :
    ghostVarAt c (.own 1) a ⊢
      (ghostVarAt c (.own (1 : Qp).half) a ∗ ghostVarAt c (.own (1 : Qp).half) a :
        iProp B GF) := by
  have e := (ghostVarAt_fractional (GF := GF) c a).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at e
  exact e.1

/-- `ghostVar_valid_2` at a component. -/
theorem ghostVarAt_valid_2 :
    ghostVarAt c dq₁ a₁ ∗ ghostVarAt c dq₂ a₂ ⊢ (⌜✓ (dq₁ • dq₂) ∧ a₁ = a₂⌝ : iProp B GF) :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun h =>
    let ⟨hq, ha⟩ := DFracAgree.op_valid.mp (Option.some_valid.mp h)
    ⟨hq, congrArg DiscreteO.car ha⟩

/-- `ghostVar_agree` at a component. -/
theorem ghostVarAt_agree :
    ghostVarAt c dq₁ a₁ ∗ ghostVarAt c dq₂ a₂ ⊢ (⌜a₁ = a₂⌝ : iProp B GF) :=
  ghostVarAt_valid_2.trans <| pure_mono And.right

/-- `ghostVar_update_2` at a component. -/
theorem ghostVarAt_update_2 (b : A) (h : q₁ + q₂ = 1) :
    ghostVarAt c (.own q₁) a₁ ∗ ghostVarAt c (.own q₂) a₂ ⊢
      (|==> (ghostVarAt c (.own q₁) b ∗ ghostVarAt c (.own q₂) b) : iProp B GF) :=
  ownOf_op.2.trans <|
    (ownOf_update <| Update.option _ _ <|
      DFracAgree.Frac.update₂ (a' := (⟨b⟩ : DiscreteO A)) h).trans <|
    bupd_mono (ownOf_op (a := some _) (a' := some _)).1

/-- `ghostVar_update_halves` at a component. -/
theorem ghostVarAt_update_halves (b : A) :
    ghostVarAt c (.own (1 : Qp).half) a₁ ∗ ghostVarAt c (.own (1 : Qp).half) a₂ ⊢
      (|==> (ghostVarAt c (.own (1 : Qp).half) b ∗ ghostVarAt c (.own (1 : Qp).half) b) :
        iProp B GF) :=
  ghostVarAt_update_2 b (Qp.half_add_half 1)

/-- Two halves of a variable agree, and update together. -/
theorem ghostVarAt_update_halves_agree (b : A) :
    ghostVarAt c (.own (1 : Qp).half) a₁ ∗ ghostVarAt c (.own (1 : Qp).half) a₂ ⊢
      (|==> (⌜a₁ = a₂⌝ ∗ ghostVarAt c (.own (1 : Qp).half) b ∗
        ghostVarAt c (.own (1 : Qp).half) b) : iProp B GF) := by
  iintro ⟨H₁, H₂⟩
  ihave %h := ghostVarAt_agree $$ [$H₁ $H₂]
  imod ghostVarAt_update_halves b $$ [$H₁ $H₂] with ⟨H₁, H₂⟩
  imodintro
  iframe H₁ H₂
  ipureintro
  exact h

/-- The whole of a variable, an initial element of a variable at a component. -/
theorem ghostVarAt_init_valid (a : A) :
    ✓ (some (DFracAgree.mk (.own 1) ⟨a⟩) : Option (GhostVarR A)) :=
  Option.some_valid.mpr (DFracAgree.mk_valid.mpr DFrac.valid_own_one)

end GhostVarAt

end Lantana

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode ORA NoStepIndex
open Iris.ProgramLogic (toVal Language PrimStep)
open Iris.ProgramLogic.PrimStep (primStep)

universe v v₁ v₂

/-! ## The events so far -/

/-- The events so far parse as eras: `g` closed eras, each `powerOn`, bytes, `powerOff`, then an
open era `powerOn`, bytes exactly when the power is on (`p`). -/
inductive Eras : List Event → Nat → Bool → Prop where
  | nil : Eras [] 0 false
  | powerOn {es : List Event} {g : Nat} : Eras es g false → Eras (es ++ [.powerOn]) g true
  | byteOut {es : List Event} {g : Nat} (b : Nat) :
      Eras es g true → Eras (es ++ [.byteOut b]) g true
  | powerOff {es : List Event} {g : Nat} :
      Eras es g true → Eras (es ++ [.powerOff]) (g + 1) false

/-- The pure facts of the state interpretation: the shape of the pool, every view an index of the
stores, and the events so far parse as eras of the generation and the power bit. -/
structure StateOk (σ : State) (es : List Event) (tp : ThreadPool Expr) : Prop where
  shape : Shape tp σ
  viewOk : σ.m.ViewOk
  eras : Eras es σ.gen σ.pow

variable {tp : ThreadPool Expr} {σ σ₂ : State} {es es' : List Event} {i : ThreadId} {e e₂ : Expr}
  {efs : List Expr} {g g' : Nat} {p : Bool} {o : Option (List Nat)}

/-- A step of the machine keeps the events parsing as eras, at the new generation and power bit. -/
theorem Eras.step (hs : primStep (e, σ) es' (e₂, σ₂, efs)) (he : Eras es σ.gen σ.pow) :
    Eras (es ++ es') σ₂.gen σ₂.pow := by
  cases e with
  | power =>
    obtain ⟨-, ⟨hp, rfl, -, rfl⟩ | ⟨hp, rfl, -, rfl⟩⟩ := hs
    · rw [hp] at he
      exact .powerOff he
    · rw [hp] at he
      exact .powerOn he
  | hart =>
    obtain ⟨rfl, -, -, hg, hp⟩ := primStep_hart_inv hs
    rw [List.append_nil, hg, hp]
    exact he
  | dev =>
    obtain ⟨-, -, hg, hp, hes⟩ := primStep_dev_inv hs
    rw [hg, hp]
    rcases hes with rfl | ⟨b, -, hl, -, -, rfl⟩
    · rw [List.append_nil]
      exact he
    · rw [hl.1] at he ⊢
      exact .byteOut b he

/-- An era below the count of eras that is not live is over: it is below the generation. -/
theorem lt_gen_of_not_live {g : Nat} (hlt : g < σ.eras) (hl : ¬ σ.Live g) : g < σ.gen := by
  unfold State.eras at hlt
  unfold State.Live at hl
  cases hp : σ.pow
  · simpa [hp] using hlt
  · simp only [hp, ite_true, true_and] at hlt hl
    omega

/-- A step of a thread keeps the pure facts of the state interpretation. -/
theorem StateOk.step (hS : StateOk σ es tp) (hi : tp[i]? = some e)
    (hs : primStep (e, σ) es' (e₂, σ₂, efs)) : StateOk σ₂ (es ++ es') (tp.set i e₂ ++ efs) :=
  ⟨hS.shape.step hi hs, viewOk_of_primStep hs hS.viewOk, Eras.step hs hS.eras⟩

/-- Well formed events parse as eras, with the power on exactly when an era is open. -/
theorem eras_of_eraBytes {es : List Event} {g : Nat} {o : Option (List Nat)}
    (h : EraBytes es g o) : Eras es g o.isSome := by
  induction h with
  | nil => exact .nil
  | powerOn _ ih => exact .powerOn ih
  | byteOut b _ _ ih => exact .byteOut b ih
  | powerOff _ ih => exact .powerOff ih

/-- The last event of events that parse as eras, and what the events before it parse as. -/
theorem Eras.cases_eq (h : Eras es g p) :
    (es = [] ∧ g = 0 ∧ p = false) ∨
      (∃ es₀, es = es₀ ++ [.powerOn] ∧ Eras es₀ g false ∧ p = true) ∨
      (∃ es₀ b, es = es₀ ++ [.byteOut b] ∧ Eras es₀ g true ∧ p = true) ∨
      (∃ es₀ g₀, es = es₀ ++ [.powerOff] ∧ Eras es₀ g₀ true ∧ g = g₀ + 1 ∧ p = false) := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl, rfl⟩
  | powerOn h => exact .inr (.inl ⟨_, rfl, h, rfl⟩)
  | byteOut b h => exact .inr (.inr (.inl ⟨_, b, rfl, h, rfl⟩))
  | powerOff h => exact .inr (.inr (.inr ⟨_, _, rfl, h, rfl, rfl⟩))

/-- Events that are well formed parse as eras in one way: the generation is the number of closed
eras, and the power is on exactly when an era is open. -/
theorem EraBytes.eras_eq (h : EraBytes es g o) (h' : Eras es g' p) : g' = g ∧ p = o.isSome := by
  induction h generalizing g' p with
  | nil =>
    rcases h'.cases_eq with ⟨-, rfl, rfl⟩ | ⟨_, he, -⟩ | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩
    · exact ⟨rfl, rfl⟩
    all_goals simp at he
  | powerOn _ ih =>
    rcases h'.cases_eq with ⟨he, -⟩ | ⟨_, he, h₀, rfl⟩ | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩
    · simp at he
    · obtain ⟨rfl, -⟩ := List.append_singleton_inj.mp he
      exact ⟨(ih h₀).1, rfl⟩
    all_goals cases (List.append_singleton_inj.mp he).2
  | byteOut b _ _ ih =>
    rcases h'.cases_eq with ⟨he, -⟩ | ⟨_, he, -⟩ | ⟨_, _, he, h₀, rfl⟩ | ⟨_, _, he, -⟩
    · simp at he
    · cases (List.append_singleton_inj.mp he).2
    · obtain ⟨rfl, -⟩ := List.append_singleton_inj.mp he
      exact ⟨(ih h₀).1, rfl⟩
    · cases (List.append_singleton_inj.mp he).2
  | powerOff _ ih =>
    rcases h'.cases_eq with ⟨he, -⟩ | ⟨_, he, -⟩ | ⟨_, _, he, -⟩ | ⟨_, _, he, h₀, rfl, rfl⟩
    · simp at he
    · cases (List.append_singleton_inj.mp he).2
    · cases (List.append_singleton_inj.mp he).2
    · obtain ⟨rfl, -⟩ := List.append_singleton_inj.mp he
      exact ⟨by rw [(ih h₀).1], rfl⟩

/-- Well formed events that parse as eras with the power on: the generation is theirs, and the open
era's bytes are those emitted since the last power event. -/
theorem EraBytes.of_eras_true (h : EraBytes es g' o) (h' : Eras es g true) :
    g' = g ∧ o = some (openBytes es) := by
  obtain ⟨rfl, ho⟩ := h.eras_eq h'
  cases o with
  | none => cases ho
  | some bs => exact ⟨rfl, by rw [h.openBytes_eq]⟩

/-- Well formed events that parse as eras with the power off: the generation is theirs, and no era
is open. -/
theorem EraBytes.of_eras_false (h : EraBytes es g' o) (h' : Eras es g false) :
    g' = g ∧ o = none := by
  obtain ⟨rfl, ho⟩ := h.eras_eq h'
  cases o with
  | none => exact ⟨rfl, rfl⟩
  | some bs => cases ho

/-! ## The ghost state -/

/-- The ghost names of an era: its stores, its reservation, its queue and the bytes it has
emitted. -/
structure EraNames where
  stores : GName
  resv : GName
  queue : GName
  out : GName

/-- The kinds of promise of an era, the tags of its crash registry. -/
inductive Promise where
  /-- The primary's: the flag is stored. -/
  | flagStored
  /-- The secondary's: the secondary halts. -/
  | secHalts
  /-- The device's: the era has emitted more than `m` bytes, `m` the bytes it had emitted when
  the promise was made, or its queue is empty. -/
  | devPops (m : Nat)

/-- The toy's ghost state: the generation and the power bit, the generation as a monotone number,
the events so far, the names of the eras, the records of the threads' bills and of the halted
harts; and the maps of names of the mirrors of the eras, the append-only lists of their stores
and of their bytes, their reservations and their queues. -/
def ToyR : Type :=
  Option (GhostVarR (Nat × Bool)) × MonoNat × Option (GhostVarR (List Event)) ×
    MonoList (DiscreteO EraNames) ×
    GhostMapR ThreadId OblIds ThreadMap × MonoList (DiscreteO (ThreadId × Nat × HartId)) ×
    GenMap (MonoList (DiscreteO Nat)) × GenMap (GhostVarR (Option HartId)) ×
    GenMap (GhostVarR (List Nat))

/-- Found in one step. -/
instance ToyR.instUCMRA : UCMRA ToyR := by unfold ToyR; infer_instance

/-! The factors of `ToyR` are distinct algebras, so instance search finds each. -/

/-- The generation and the power bit. -/
@[instance_reducible] def ToyR.power : Component (Option (GhostVarR (Nat × Bool))) ToyR := by
  unfold ToyR; infer_instance

/-- The generation, a monotone number. -/
@[instance_reducible] def ToyR.gen : Component MonoNat ToyR := by
  unfold ToyR; infer_instance

/-- The events so far. -/
@[instance_reducible] def ToyR.events : Component (Option (GhostVarR (List Event))) ToyR := by
  unfold ToyR; infer_instance

/-- The names of the eras so far. -/
@[instance_reducible] def ToyR.eras : Component (MonoList (DiscreteO EraNames)) ToyR := by
  unfold ToyR; infer_instance

/-- The records of the threads' bills. -/
@[instance_reducible] def ToyR.bills : Component (GhostMapR ThreadId OblIds ThreadMap) ToyR := by
  unfold ToyR; infer_instance

/-- The records of the halted harts. -/
@[instance_reducible] def ToyR.halted :
    Component (MonoList (DiscreteO (ThreadId × Nat × HartId))) ToyR := by
  unfold ToyR; infer_instance

/-- The named append-only lists of the eras: their stores and their bytes. -/
@[instance_reducible] def ToyR.eraLists : Component (GenMap (MonoList (DiscreteO Nat))) ToyR := by
  unfold ToyR; infer_instance

/-- The named reservations of the eras. -/
@[instance_reducible] def ToyR.eraResv : Component (GenMap (GhostVarR (Option HartId))) ToyR := by
  unfold ToyR; infer_instance

/-- The named queues of the eras. -/
@[instance_reducible] def ToyR.eraQueue : Component (GenMap (GhostVarR (List Nat))) ToyR := by
  unfold ToyR; infer_instance

/-- The base `B` holds the toy's ghost state. The base is of any universe, so that the factors of
a product base are of theirs. -/
class ToyIn (B : Type v) [UCMRA B] extends Component ToyR B

namespace ToyIn

/-- The toy's ghost state is a base. -/
instance refl : ToyIn ToyR where
  toComponent := Component.refl

/-- The toy's ghost state in the first factor of a product of bases. -/
instance left {B₁ : Type v₁} {B₂ : Type v₂} [UCMRA B₁] [UCMRA B₂] [ToyIn B₁] :
    ToyIn (B₁ × B₂) where
  toComponent := Component.left

/-- The toy's ghost state in the second factor of a product of bases. -/
instance right {B₁ : Type v₁} {B₂ : Type v₂} [UCMRA B₁] [UCMRA B₂] [ToyIn B₂] :
    ToyIn (B₁ × B₂) where
  toComponent := Component.right

variable {B : Type v} [UCMRA B] [ToyIn B]

/-- The generation and the power bit in the base. -/
@[instance_reducible] def power : Component (Option (GhostVarR (Nat × Bool))) B :=
  toComponent.comp ToyR.power

/-- The generation in the base. -/
@[instance_reducible] def gen : Component MonoNat B :=
  toComponent.comp ToyR.gen

/-- The events so far in the base. -/
@[instance_reducible] def events : Component (Option (GhostVarR (List Event))) B :=
  toComponent.comp ToyR.events

/-- The names of the eras so far in the base. -/
@[instance_reducible] def eras : Component (MonoList (DiscreteO EraNames)) B :=
  toComponent.comp ToyR.eras

/-- The records of the threads' bills in the base. -/
@[instance_reducible] def bills : Component (GhostMapR ThreadId OblIds ThreadMap) B :=
  toComponent.comp ToyR.bills

/-- The records of the halted harts in the base. -/
@[instance_reducible] def halted : Component (MonoList (DiscreteO (ThreadId × Nat × HartId))) B :=
  toComponent.comp ToyR.halted

/-- The named append-only lists of the eras in the base, found by the named library. -/
instance eraLists : Component (GenMap (MonoList (DiscreteO Nat))) B :=
  toComponent.comp ToyR.eraLists

/-- The named reservations of the eras in the base, found by the named library. -/
instance eraResv : Component (GenMap (GhostVarR (Option HartId))) B :=
  toComponent.comp ToyR.eraResv

/-- The named queues of the eras in the base, found by the named library. -/
instance eraQueue : Component (GenMap (GhostVarR (List Nat))) B :=
  toComponent.comp ToyR.eraQueue

end ToyIn

/-! ## The mirrors -/

section Mirrors

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [ToyIn B]

/-- Half of the generation and the power bit. -/
def powerVar (g : Nat) (p : Bool) : iProp B GF :=
  ghostVarAt ToyIn.power (.own (1 : Qp).half) (g, p)

/-- The generation, authoritative for its lower bounds. -/
def genAuth (g : Nat) : iProp B GF := monoNatAuthAt ToyIn.gen (.own 1) g

/-- Era `g` is over: the generation is past `g`. -/
def eraOver (g : Nat) : iProp B GF := monoNatLbAt ToyIn.gen (g + 1)

/-- Half of the events so far. -/
def eventsVar (es : List Event) : iProp B GF :=
  ghostVarAt ToyIn.events (.own (1 : Qp).half) es

/-- The names of the eras so far, authoritative. -/
def erasAuth (l : List EraNames) : iProp B GF := monoListAuthAt ToyIn.eras (.own 1) l

/-- The names of era `g` are `γs` (persistent). -/
def eraName (g : Nat) (γs : EraNames) : iProp B GF := monoListIdxAt ToyIn.eras g γs

/-- Half of the authority over the stores of an era. -/
def storesHalf (γs : EraNames) (l : List Nat) : iProp B GF :=
  γs.stores ↪●ML{.own (1 : Qp).half} l

/-- A snapshot of the stores of an era: they begin with `l` (persistent). -/
def storesSnap (γs : EraNames) (l : List Nat) : iProp B GF := γs.stores ↪◯ML l

/-- Half of the reservation of an era. -/
def resvVar (γs : EraNames) (r : Option HartId) : iProp B GF := γs.resv ↪VAR{.own (1 : Qp).half} r

/-- Half of the queue of an era. -/
def queueVar (γs : EraNames) (q : List Nat) : iProp B GF := γs.queue ↪VAR{.own (1 : Qp).half} q

/-- A share `q` of the authority over the bytes emitted in an era. -/
def outShare (γs : EraNames) (q : Qp) (bs : List Nat) : iProp B GF := γs.out ↪●ML{.own q} bs

/-- Half of the authority over the bytes emitted in an era. -/
def outVar (γs : EraNames) (bs : List Nat) : iProp B GF := outShare γs (1 : Qp).half bs

/-- A quarter of the authority over the bytes emitted in an era. -/
abbrev outQuarter (γs : EraNames) (bs : List Nat) : iProp B GF :=
  outShare γs (1 : Qp).half.half bs

/-- A snapshot of the bytes emitted in an era: they begin with `bs` (persistent). -/
def outSnap (γs : EraNames) (bs : List Nat) : iProp B GF := γs.out ↪◯ML bs

/-- The mirrors of an era at the machine `μ`: half of each of its stores, reservation and
queue. -/
def eraMirror (γs : EraNames) (μ : MState) : iProp B GF :=
  iprop(storesHalf γs μ.stores ∗ resvVar γs μ.resv ∗ queueVar γs μ.queue)

/-- The proof mode takes the mirrors of an era apart. -/
instance intoSep_eraMirror {γs : EraNames} {μ : MState} :
    IntoSep (eraMirror (B := B) (GF := GF) γs μ) (storesHalf γs μ.stores)
      iprop(resvVar γs μ.resv ∗ queueVar γs μ.queue) := ⟨.rfl⟩

/-- The halves of the stores, the reservation and the queue of an era are its mirrors at any
machine that has them, whatever its views. -/
theorem eraMirror_join {γs : EraNames} {l : List Nat} {v : HartId → Nat} {r : Option HartId}
    {q : List Nat} :
    storesHalf γs l ⊢@{iProp B GF} resvVar γs r -∗ queueVar γs q -∗ eraMirror γs ⟨l, v, r, q⟩ := by
  iintro Hs Hr Hq
  unfold eraMirror
  iframe Hs Hr Hq

/-- The mirrors of an era at the reset machine. -/
theorem eraMirror_reset (γs : EraNames) :
    eraMirror (B := B) (GF := GF) γs MState.reset =
      iprop(storesHalf γs [0] ∗ resvVar γs none ∗ queueVar γs []) :=
  rfl

/-- The mirrors of the current era, while the power is on: those of the machine, and half of
the bytes the era has emitted, which are those emitted since the last power event. -/
def curMirror (l : List EraNames) (σ : State) (es : List Event) : iProp B GF :=
  match σ.pow, l[σ.gen]? with
  | true, some γs => iprop(eraMirror γs σ.m ∗ outVar γs (openBytes es))
  | _, _ => iprop(emp)

/-- The mirrors of the state interpretation: half of the generation and the power bit, the
generation, half of the events so far, the names of the eras so far, and the mirrors of the
current era. -/
def stateMirrors (σ : State) (es : List Event) : iProp B GF :=
  iprop(powerVar σ.gen σ.pow ∗ genAuth σ.gen ∗ eventsVar es ∗
    ∃ l : List EraNames, erasAuth l ∗ ⌜l.length = σ.eras⌝ ∗ curMirror l σ es)

/-! ### Ranks and persistence -/

/-- The mirror lives in the base. -/
instance powerVar_hasRank (g : Nat) (p : Bool) :
    HasRank (powerVar g p : iProp B GF) Rank.zero := by
  unfold powerVar; infer_instance

/-- The mirror lives in the base. -/
instance genAuth_hasRank (g : Nat) : HasRank (genAuth g : iProp B GF) Rank.zero := by
  unfold genAuth; infer_instance

/-- The mirror lives in the base. -/
instance eraOver_hasRank (g : Nat) : HasRank (eraOver g : iProp B GF) Rank.zero := by
  unfold eraOver; infer_instance

/-- The mirror lives in the base. -/
instance eventsVar_hasRank (es : List Event) : HasRank (eventsVar es : iProp B GF) Rank.zero := by
  unfold eventsVar; infer_instance

/-- The mirror lives in the base. -/
instance erasAuth_hasRank (l : List EraNames) : HasRank (erasAuth l : iProp B GF) Rank.zero := by
  unfold erasAuth; infer_instance

/-- The mirror lives in the base. -/
instance eraName_hasRank (g : Nat) (γs : EraNames) :
    HasRank (eraName g γs : iProp B GF) Rank.zero := by
  unfold eraName; infer_instance

/-- The mirror lives in the base. -/
instance storesHalf_hasRank (γs : EraNames) (l : List Nat) :
    HasRank (storesHalf γs l : iProp B GF) Rank.zero := by
  unfold storesHalf; infer_instance

/-- The mirror lives in the base. -/
instance storesSnap_hasRank (γs : EraNames) (l : List Nat) :
    HasRank (storesSnap γs l : iProp B GF) Rank.zero := by
  unfold storesSnap; infer_instance

/-- The mirror lives in the base. -/
instance resvVar_hasRank (γs : EraNames) (r : Option HartId) :
    HasRank (resvVar γs r : iProp B GF) Rank.zero := by
  unfold resvVar; infer_instance

/-- The mirror lives in the base. -/
instance queueVar_hasRank (γs : EraNames) (q : List Nat) :
    HasRank (queueVar γs q : iProp B GF) Rank.zero := by
  unfold queueVar; infer_instance

/-- The mirror lives in the base. -/
instance outShare_hasRank (γs : EraNames) (q : Qp) (bs : List Nat) :
    HasRank (outShare γs q bs : iProp B GF) Rank.zero := by
  unfold outShare; infer_instance

/-- The mirror lives in the base. -/
instance outVar_hasRank (γs : EraNames) (bs : List Nat) :
    HasRank (outVar γs bs : iProp B GF) Rank.zero := by
  unfold outVar; infer_instance

/-- The mirror lives in the base. -/
instance outSnap_hasRank (γs : EraNames) (bs : List Nat) :
    HasRank (outSnap γs bs : iProp B GF) Rank.zero := by
  unfold outSnap; infer_instance

/-- The mirrors of an era live in the base. -/
instance eraMirror_hasRank (γs : EraNames) (μ : MState) :
    HasRank (eraMirror γs μ : iProp B GF) Rank.zero := by
  unfold eraMirror; infer_instance

/-- The mirrors of the current era live in the base. -/
instance curMirror_hasRank (l : List EraNames) (σ : State) (es : List Event) :
    HasRank (curMirror l σ es : iProp B GF) Rank.zero := by
  unfold curMirror; split <;> infer_instance

/-- The mirrors of the state live in the base. -/
instance stateMirrors_hasRank (σ : State) (es : List Event) :
    HasRank (stateMirrors σ es : iProp B GF) Rank.zero := by
  unfold stateMirrors; infer_instance

/-- An era that is over stays over. -/
instance eraOver_persistent (g : Nat) : Persistent (eraOver g : iProp B GF) := by
  unfold eraOver; infer_instance

/-- The names of an era stay its names. -/
instance eraName_persistent (g : Nat) (γs : EraNames) :
    Persistent (eraName g γs : iProp B GF) := by
  unfold eraName; infer_instance

/-- A snapshot of the stores stays a snapshot. -/
instance storesSnap_persistent (γs : EraNames) (l : List Nat) :
    Persistent (storesSnap γs l : iProp B GF) := by
  unfold storesSnap; infer_instance

/-- A snapshot of the bytes stays a snapshot. -/
instance outSnap_persistent (γs : EraNames) (bs : List Nat) :
    Persistent (outSnap γs bs : iProp B GF) := by
  unfold outSnap; infer_instance

/-! ### Halves -/

/-- Two halves of the generation and the power bit agree. -/
theorem powerVar_agree (g₁ g₂ : Nat) (p₁ p₂ : Bool) :
    powerVar g₁ p₁ ⊢@{iProp B GF} powerVar g₂ p₂ -∗ ⌜g₁ = g₂ ∧ p₁ = p₂⌝ := by
  unfold powerVar
  iintro H₁ H₂
  ihave %h := ghostVarAt_agree $$ [$H₁ $H₂]
  ipureintro
  exact Prod.mk.inj h

/-- Two halves of the generation and the power bit update together. -/
theorem powerVar_update (g₁ g₂ g : Nat) (p₁ p₂ p : Bool) :
    powerVar g₁ p₁ ⊢@{iProp B GF} powerVar g₂ p₂ ==∗ powerVar g p ∗ powerVar g p := by
  unfold powerVar
  iintro H₁ H₂
  iapply ghostVarAt_update_halves (g, p) $$ [$H₁ $H₂]

/-- Two halves of the events agree. -/
theorem eventsVar_agree (es₁ es₂ : List Event) :
    eventsVar es₁ ⊢@{iProp B GF} eventsVar es₂ -∗ ⌜es₁ = es₂⌝ := by
  unfold eventsVar
  iintro H₁ H₂
  iapply ghostVarAt_agree $$ [$H₁ $H₂]

/-- Two halves of an era's reservation agree. -/
theorem resvVar_agree (γs : EraNames) (r₁ r₂ : Option HartId) :
    resvVar γs r₁ ⊢@{iProp B GF} resvVar γs r₂ -∗ ⌜r₁ = r₂⌝ := by
  unfold resvVar
  iintro H₁ H₂
  iapply ghostVar_agree $$ [$H₁ $H₂]

/-- Two halves of the events agree, and update together. -/
theorem eventsVar_update (es₁ es₂ es : List Event) :
    eventsVar es₁ ⊢@{iProp B GF} eventsVar es₂ ==∗
      ⌜es₁ = es₂⌝ ∗ eventsVar es ∗ eventsVar es := by
  unfold eventsVar
  iintro H₁ H₂
  iapply ghostVarAt_update_halves_agree $$ [$H₁ $H₂]

/-- Two halves of an era's reservation agree, and update together. -/
theorem resvVar_update (γs : EraNames) (r₁ r₂ r : Option HartId) :
    resvVar γs r₁ ⊢@{iProp B GF} resvVar γs r₂ ==∗
      ⌜r₁ = r₂⌝ ∗ resvVar γs r ∗ resvVar γs r := by
  unfold resvVar
  iintro H₁ H₂
  iapply ghostVar_update_halves_agree $$ [$H₁ $H₂]

/-- Two halves of an era's queue agree, and update together. -/
theorem queueVar_update (γs : EraNames) (q₁ q₂ q : List Nat) :
    queueVar γs q₁ ⊢@{iProp B GF} queueVar γs q₂ ==∗
      ⌜q₁ = q₂⌝ ∗ queueVar γs q ∗ queueVar γs q := by
  unfold queueVar
  iintro H₁ H₂
  iapply ghostVar_update_halves_agree $$ [$H₁ $H₂]

private theorem storesHalf_halves (γs : EraNames) (l : List Nat) :
    (γs.stores ↪●ML l) ⊣⊢@{iProp B GF} storesHalf γs l ∗ storesHalf γs l := by
  unfold storesHalf
  have h := (monoListAuth_fractional (B := B) (GF := GF) γs.stores l).fractional
    (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

/-- Two halves of an era's stores agree. -/
theorem storesHalf_agree (γs : EraNames) (l₁ l₂ : List Nat) :
    storesHalf γs l₁ ⊢@{iProp B GF} storesHalf γs l₂ -∗ ⌜l₁ = l₂⌝ := by
  unfold storesHalf
  iintro H₁ H₂
  ihave %h := monoList_auth_agree $$ [$H₁ $H₂]
  ipureintro
  exact h.2

/-- Two halves of an era's stores agree, and take an append together. -/
theorem storesHalf_update (γs : EraNames) (l₁ l₂ l : List Nat) :
    storesHalf γs l₁ ⊢@{iProp B GF} storesHalf γs l₂ ==∗
      ⌜l₁ = l₂⌝ ∗ storesHalf γs (l₁ ++ l) ∗ storesHalf γs (l₁ ++ l) := by
  iintro H₁ H₂
  ihave %h := storesHalf_agree _ _ _ $$ H₁ H₂
  subst h
  ihave H := (storesHalf_halves γs l₁).2 $$ [H₁ H₂]
  · iframe H₁ H₂
  imod monoList_auth_update_app l $$ H with ⟨H, -⟩
  imodintro
  isplitr
  · ipureintro
    rfl
  iapply (storesHalf_halves γs (l₁ ++ l)).1 $$ H

/-- A half of an era's stores gives a snapshot of them. -/
theorem storesHalf_snap (γs : EraNames) (l : List Nat) :
    storesHalf γs l ⊢@{iProp B GF} storesSnap γs l := by
  unfold storesHalf storesSnap
  exact monoList_lb_get

/-- A snapshot of an era's stores is a prefix of a half of them. -/
theorem storesHalf_snap_prefix (γs : EraNames) (l l' : List Nat) :
    storesHalf γs l ⊢@{iProp B GF} storesSnap γs l' -∗ ⌜l' <+: l⌝ := by
  unfold storesHalf storesSnap
  iintro H #Hs
  ihave %h := monoList_auth_lb_valid $$ [$H $Hs]
  ipureintro
  exact h.2

/-! ### The bytes emitted in an era -/

/-- A half of the bytes of an era is the share `½`. -/
theorem outVar_eq_outShare (γs : EraNames) (bs : List Nat) :
    outVar (B := B) (GF := GF) γs bs = outShare γs (1 : Qp).half bs :=
  rfl

/-- Shares of the bytes of an era add. -/
theorem outShare_add (γs : EraNames) (q₁ q₂ : Qp) (bs : List Nat) :
    outShare γs (q₁ + q₂) bs ⊣⊢@{iProp B GF} outShare γs q₁ bs ∗ outShare γs q₂ bs := by
  unfold outShare
  exact (monoListAuth_fractional (B := B) (GF := GF) γs.out bs).fractional q₁ q₂

/-- Two shares of the bytes of an era agree. -/
theorem outShare_agree (γs : EraNames) (q₁ q₂ : Qp) (bs₁ bs₂ : List Nat) :
    outShare γs q₁ bs₁ ⊢@{iProp B GF} outShare γs q₂ bs₂ -∗ ⌜bs₁ = bs₂⌝ := by
  unfold outShare
  iintro H₁ H₂
  ihave %h := monoList_auth_agree $$ [$H₁ $H₂]
  ipureintro
  exact h.2

/-- Two shares of the bytes of an era that add up to the whole agree, and take an append
together. -/
theorem outShare_update (γs : EraNames) {q₁ q₂ : Qp} (hq : q₁ + q₂ = 1) (bs₁ bs₂ l : List Nat) :
    outShare γs q₁ bs₁ ⊢@{iProp B GF} outShare γs q₂ bs₂ ==∗
      ⌜bs₁ = bs₂⌝ ∗ outShare γs q₁ (bs₁ ++ l) ∗ outShare γs q₂ (bs₁ ++ l) := by
  have hw : ∀ bs, (γs.out ↪●ML bs) ⊣⊢@{iProp B GF}
      outShare γs q₁ bs ∗ outShare γs q₂ bs := fun bs => by
    rw [← hq]
    exact outShare_add γs q₁ q₂ bs
  iintro H₁ H₂
  ihave %h := outShare_agree _ _ _ _ _ $$ H₁ H₂
  subst h
  ihave H := (hw bs₁).2 $$ [H₁ H₂]
  · iframe H₁ H₂
  imod monoList_auth_update_app l $$ H with ⟨H, -⟩
  imodintro
  isplitr
  · ipureintro
    rfl
  iapply (hw (bs₁ ++ l)).1 $$ H

private theorem outVar_halves (γs : EraNames) (bs : List Nat) :
    (γs.out ↪●ML bs) ⊣⊢@{iProp B GF} outVar γs bs ∗ outVar γs bs := by
  have h := outShare_add (B := B) (GF := GF) γs (1 : Qp).half (1 : Qp).half bs
  rw [Qp.half_add_half] at h
  exact h

/-- A half of the bytes of an era is two quarters. -/
theorem outVar_quarters (γs : EraNames) (bs : List Nat) :
    outVar γs bs ⊣⊢@{iProp B GF} outQuarter γs bs ∗ outQuarter γs bs := by
  have h := outShare_add (B := B) (GF := GF) γs (1 : Qp).half.half (1 : Qp).half.half bs
  rw [Qp.half_add_half] at h
  exact h

/-- Two halves of the bytes of an era agree, and take an append together. -/
theorem outVar_update (γs : EraNames) (bs₁ bs₂ l : List Nat) :
    outVar γs bs₁ ⊢@{iProp B GF} outVar γs bs₂ ==∗
      ⌜bs₁ = bs₂⌝ ∗ outVar γs (bs₁ ++ l) ∗ outVar γs (bs₁ ++ l) :=
  outShare_update γs (Qp.half_add_half 1) bs₁ bs₂ l

/-- A share of the bytes of an era gives a snapshot of them. -/
theorem outShare_snap (γs : EraNames) (q : Qp) (bs : List Nat) :
    outShare γs q bs ⊢@{iProp B GF} outSnap γs bs := by
  unfold outShare outSnap
  exact monoList_lb_get

/-- A snapshot of the bytes of an era is a prefix of a share of them. -/
theorem outShare_snap_prefix (γs : EraNames) (q : Qp) (bs bs' : List Nat) :
    outShare γs q bs ⊢@{iProp B GF} outSnap γs bs' -∗ ⌜bs' <+: bs⌝ := by
  unfold outShare outSnap
  iintro H #Hs
  ihave %h := monoList_auth_lb_valid $$ [$H $Hs]
  ipureintro
  exact h.2

/-- `outShare_snap` at a half. -/
theorem outVar_snap (γs : EraNames) (bs : List Nat) :
    outVar γs bs ⊢@{iProp B GF} outSnap γs bs :=
  outShare_snap γs _ bs

/-- `outShare_snap_prefix` at a half. -/
theorem outVar_snap_prefix (γs : EraNames) (bs bs' : List Nat) :
    outVar γs bs ⊢@{iProp B GF} outSnap γs bs' -∗ ⌜bs' <+: bs⌝ :=
  outShare_snap_prefix γs _ bs bs'

/-! ### The mirrors of an era and of the state -/

/-- New names for an era, with its mirrors at the reset machine and no bytes, in halves. -/
theorem eraMirror_alloc :
    ⊢@{iProp B GF} |==> ∃ γs, (eraMirror γs MState.reset ∗ outVar γs []) ∗
      (eraMirror γs MState.reset ∗ outVar γs []) := by
  imod monoList_alloc (B := B) (GF := GF) [0] with ⟨%γ₁, H₁, -⟩
  imod ghostVar_alloc_halves (B := B) (GF := GF) (none : Option HartId) with ⟨%γ₂, Hr₁, Hr₂⟩
  imod ghostVar_alloc_halves (B := B) (GF := GF) ([] : List Nat) with ⟨%γ₃, Hq₁, Hq₂⟩
  imod monoList_alloc (B := B) (GF := GF) ([] : List Nat) with ⟨%γ₄, Ho, -⟩
  imodintro
  iexists ⟨γ₁, γ₂, γ₃, γ₄⟩
  icases (storesHalf_halves ⟨γ₁, γ₂, γ₃, γ₄⟩ [0]).1 $$ H₁ with ⟨Hs₁, Hs₂⟩
  icases (outVar_halves ⟨γ₁, γ₂, γ₃, γ₄⟩ []).1 $$ Ho with ⟨Ho₁, Ho₂⟩
  simp only [eraMirror, MState.reset, resvVar, queueVar]
  iframe Hs₁ Hs₂ Hr₁ Hr₂ Hq₁ Hq₂ Ho₁ Ho₂

/-- The mirrors of the current era while the power is on, at its names. -/
theorem curMirror_of_live {l : List EraNames} {γs : EraNames} (hp : σ.pow = true)
    (hl : l[σ.gen]? = some γs) :
    curMirror (B := B) (GF := GF) l σ es =
      iprop(eraMirror γs σ.m ∗ outVar γs (openBytes es)) := by
  simp only [curMirror, hp, hl]

/-- While the power is off there are no mirrors of a current era. -/
theorem curMirror_of_pow_eq_false {l : List EraNames} (hp : σ.pow = false) :
    curMirror (B := B) (GF := GF) l σ es = iprop(emp) := by
  simp only [curMirror, hp]

/-- Opens the mirrors of the state at a live era, and closes them at any machine and events. -/
theorem stateMirrors_live {g : Nat} {γs : EraNames} (hl : σ.Live g) :
    eraName g γs ⊢@{iProp B GF} stateMirrors σ es -∗
      eraMirror γs σ.m ∗ eventsVar es ∗ outVar γs (openBytes es) ∗
        ∀ μ' es', eraMirror γs μ' -∗ eventsVar es' -∗ outVar γs (openBytes es') -∗
          stateMirrors { σ with m := μ' } es' := by
  unfold stateMirrors erasAuth eraName
  iintro Hn ⟨Hp, Hg, He, %l, Hl, %hlen, Hc⟩
  ihave %hγ := monoListAt_auth_idx_lookup $$ [$Hl $Hn]
  obtain ⟨hp, rfl⟩ := hl
  rw [curMirror_of_live hp hγ]
  icases Hc with ⟨Hc, Ho⟩
  iframe Hc He Ho
  iintro %μ' %es' Hc He Ho
  iframe Hp Hg He
  iexists l
  iframe Hl
  rw [curMirror_of_live (σ := { σ with m := μ' }) hp hγ]
  iframe Hc Ho
  ipureintro
  exact hlen

/-- An era with names is below the count of eras of the state. -/
theorem stateMirrors_eraName {g : Nat} {γs : EraNames} :
    eraName g γs ⊢@{iProp B GF} stateMirrors σ es -∗ ⌜g < σ.eras⌝ := by
  unfold stateMirrors erasAuth eraName
  iintro Hn ⟨-, -, -, %l, Hl, %hlen, -⟩
  ihave %hγ := monoListAt_auth_idx_lookup $$ [$Hl $Hn]
  ipureintro
  rw [← hlen]
  exact (List.getElem?_eq_some_iff.1 hγ).1

/-- An era has one set of names. -/
theorem eraName_agree (g : Nat) (γs γs' : EraNames) :
    eraName g γs ⊢@{iProp B GF} eraName g γs' -∗ ⌜γs = γs'⌝ := by
  unfold eraName
  iintro H₁ H₂
  iapply monoListAt_idx_agree $$ [$H₁ $H₂]

/-- An era that is over is below the generation of the state. -/
theorem stateMirrors_eraOver {g : Nat} :
    stateMirrors σ es ⊢@{iProp B GF} eraOver g -∗ ⌜g < σ.gen⌝ ∗ stateMirrors σ es := by
  unfold stateMirrors eraOver genAuth
  iintro ⟨Hp, Hg, He, Hl⟩ #Ho
  ihave %h := monoNatAt_auth_lb_valid $$ [$Hg $Ho]
  iframe Hp Hg He Hl
  ipureintro
  exact h.2

/-- An era that is over is below the generation. -/
theorem genAuth_eraOver {n g : Nat} : genAuth n ⊢@{iProp B GF} eraOver g -∗ ⌜g < n⌝ := by
  unfold genAuth eraOver
  iintro Hg #Ho
  ihave %h := monoNatAt_auth_lb_valid $$ [$Hg $Ho]
  ipureintro
  exact h.2

/-- The generation moves on, and the era it leaves is over. -/
theorem genAuth_update (g : Nat) : genAuth g ⊢@{iProp B GF} |==> (genAuth (g + 1) ∗ eraOver g) :=
  monoNatAt_update (Nat.le_succ g)

/-- The cut on the mirrors of the state: the power goes off and the era's mirrors are dropped. -/
theorem stateMirrors_cut {g : Nat} :
    powerVar g true ⊢@{iProp B GF} stateMirrors σ es -∗
      ⌜σ.gen = g ∧ σ.pow = true⌝ ∗ eventsVar es ∗ genAuth g ∗
        ∀ es', eventsVar es' -∗ genAuth (g + 1) ==∗ powerVar (g + 1) false ∗
          stateMirrors { σ with gen := σ.gen + 1, pow := false } es' := by
  unfold stateMirrors
  iintro Hp ⟨Hp', Hg, He, %l, Hl, %hlen, -⟩
  ihave %⟨hg, hp⟩ := powerVar_agree _ _ _ _ $$ Hp Hp'
  subst hg
  iframe He Hg
  isplitr
  · ipureintro
    exact ⟨rfl, hp.symm⟩
  iintro %es' He Hg
  imod powerVar_update _ _ (σ.gen + 1) _ _ false $$ Hp Hp' with ⟨Hp, Hp'⟩
  imodintro
  iframe Hp Hp' Hg He
  iexists l
  iframe Hl
  rw [curMirror_of_pow_eq_false (σ := { σ with gen := σ.gen + 1, pow := false }) rfl]
  isplitr
  · ipureintro
    simpa [State.eras, ← hp] using hlen
  · iempintro

/-- The power-on on the mirrors of the state: the era gets new names, with half of its mirrors for
the caller. -/
theorem stateMirrors_powerOn {g : Nat} :
    powerVar g false ⊢@{iProp B GF} stateMirrors σ es -∗
      ⌜σ.gen = g ∧ σ.pow = false⌝ ∗ eventsVar es ∗
        (eventsVar (es ++ [.powerOn]) ==∗ ∃ γs, eraName g γs ∗ eraMirror γs MState.reset ∗
          outVar γs [] ∗ powerVar g true ∗
            stateMirrors { σ with m := MState.reset, pow := true } (es ++ [.powerOn])) := by
  unfold stateMirrors
  iintro Hp ⟨Hp', Hg, He, %l, Hl, %hlen, -⟩
  ihave %⟨hg, hp⟩ := powerVar_agree _ _ _ _ $$ Hp Hp'
  subst hg
  iframe He
  isplitr
  · ipureintro
    exact ⟨rfl, hp.symm⟩
  iintro He
  have hlen' : l.length = σ.gen := by simpa [State.eras, ← hp] using hlen
  imod powerVar_update _ _ σ.gen _ _ true $$ Hp Hp' with ⟨Hp, Hp'⟩
  imod eraMirror_alloc with ⟨%γs, ⟨Hμ, Ho⟩, Hμ', Ho'⟩
  unfold erasAuth
  imod monoListAt_auth_update_app [γs] $$ Hl with ⟨Hl, Hlb⟩
  have hγ : (l ++ [γs])[σ.gen]? = some γs := by
    rw [List.getElem?_append_right (by omega), hlen', Nat.sub_self]
    rfl
  ihave #Hn := monoListAt_idx_get σ.gen hγ $$ Hlb
  imodintro
  iexists γs
  unfold eraName
  iframe Hn Hμ Ho Hp Hp' Hg He
  iexists l ++ [γs]
  iframe Hl
  rw [curMirror_of_live (σ := { σ with m := MState.reset, pow := true }) rfl hγ,
    openBytes_append_powerOn]
  iframe Hμ' Ho'
  ipureintro
  simp [State.eras, hlen']

/-- Every era below the generation of the state is over. -/
theorem stateMirrors_eraOver_of_lt {g : Nat} (hg : g < σ.gen) :
    stateMirrors σ es ⊢@{iProp B GF} stateMirrors σ es ∗ eraOver g := by
  unfold stateMirrors eraOver genAuth
  iintro ⟨Hp, Hg, He, Hl⟩
  ihave #Ho := monoNatAt_lb_get $$ Hg
  ihave #Ho' := monoNatAt_lb_le hg $$ Ho
  iframe Hp Hg He Hl Ho'

end Mirrors

end Lantana.ToyMach

end

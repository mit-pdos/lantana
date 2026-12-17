/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Crash
public import Lantana.ToyMach.Fairness
public import Lantana.ToyMach.Spec
public import Lantana.ProgramLogic.OblForestRules
public import Lantana.BaseLogic.Invariants
public import Lantana.Trace.GuaranteeRules
public import Lantana.Trace.CrashRegistry.Basic
public import Lantana.BaseLogic.Ghost.GhostVar
public import Lantana.BaseLogic.Ghost.GhostMap
public import Lantana.BaseLogic.Ghost.MonoList
public import Lantana.BaseLogic.Ghost.MonoNat

/-! # ToyMach: the ghost state

The events so far, which parse as eras, and the pure facts of the state; the cameras of the toy's
ghost state with its global names; and for each era the names of its mirrors of the machine and of
the bytes it has emitted, with the mirrors of the state that the state interpretation holds one
half of.  The ledger and the state interpretation are in `Lantana.ToyMach.Ledger`, the ranks of
the ghost state in `Lantana.ToyMach.Ranks`.
See `docs/toymach.md`, §3.1. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode NoStepIndex
open scoped Lantana.Measure
open Iris.ProgramLogic (toVal Language PrimStep)
open Iris.ProgramLogic.PrimStep (primStep)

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

theorem lt_gen_of_not_live {g : Nat} (hlt : g < σ.eras) (hl : ¬ σ.Live g) : g < σ.gen := by
  unfold State.eras at hlt
  unfold State.Live at hl
  cases hp : σ.pow
  · simpa [hp] using hlt
  · simp only [hp, ite_true, true_and] at hlt hl
    omega

theorem StateOk.step (hS : StateOk σ es tp) (hi : tp[i]? = some e)
    (hs : primStep (e, σ) es' (e₂, σ₂, efs)) : StateOk σ₂ (es ++ es') (tp.set i e₂ ++ efs) :=
  ⟨hS.shape.step hi hs, viewOk_of_primStep hs hS.viewOk, Eras.step hs hS.eras⟩

theorem eras_of_eraBytes {es : List Event} {g : Nat} {o : Option (List Nat)}
    (h : EraBytes es g o) : Eras es g o.isSome := by
  induction h with
  | nil => exact .nil
  | powerOn _ ih => exact .powerOn ih
  | byteOut b _ _ ih => exact .byteOut b ih
  | powerOff _ ih => exact .powerOff ih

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

theorem EraBytes.of_eras_true (h : EraBytes es g' o) (h' : Eras es g true) :
    g' = g ∧ o = some (openBytes es) := by
  obtain ⟨rfl, ho⟩ := h.eras_eq h'
  cases o with
  | none => cases ho
  | some bs => exact ⟨rfl, by rw [h.openBytes_eq]⟩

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

/-- A thread's bill as the toy's ghost state records it. -/
structure BillRecord where
  /-- The obligations of the bill. -/
  ids : OblIds

/-- The kinds of promise of an era, the tags of its crash registry. -/
inductive Promise where
  /-- The primary's: the flag is stored. -/
  | flagStored
  /-- The secondary's: the secondary halts. -/
  | secHalts
  /-- The device's: the era has emitted more than `m` bytes, `m` the bytes it had emitted when
  the promise was made, or its queue is empty. -/
  | devPops (m : Nat)

/-- The cameras of the toy's ghost state. -/
class ToyGpreS_gen (GS : GSig) where
  [powerG : GhostVarG_gen GS (Nat × Bool)]
  [eventsG : GhostVarG_gen GS (List Event)]
  [erasG : MonoListG_gen GS EraNames]
  [storesG : MonoListG_gen GS Nat]
  [resvG : GhostVarG_gen GS (Option HartId)]
  [queueG : GhostVarG_gen GS (List Nat)]
  genG : Ghost.ElemG GS MonoNat
  [billsG : GhostMapG_gen GS ThreadId BillRecord ThreadMap]
  [haltedG : MonoListG_gen GS (ThreadId × Nat × HartId)]
  [registryG : CrashRegistryG_gen GS Promise]

attribute [reducible, instance] ToyGpreS_gen.powerG ToyGpreS_gen.eventsG ToyGpreS_gen.erasG
  ToyGpreS_gen.storesG ToyGpreS_gen.resvG ToyGpreS_gen.queueG ToyGpreS_gen.billsG
  ToyGpreS_gen.haltedG ToyGpreS_gen.registryG

/-- The toy's ghost state with its global names. -/
class ToyGS_gen (GS : GSig) extends toToyGpreS : ToyGpreS_gen GS where
  /-- The name of the generation and the power bit. -/
  powerName : GName
  /-- The name of the lower bound on the generation. -/
  genName : GName
  /-- The name of the events so far. -/
  eventsName : GName
  /-- The name of the map from generations to the names of their eras. -/
  erasName : GName
  /-- The name of the records of the threads' bills. -/
  billsName : GName
  /-- The name of the records of the halted harts. -/
  haltedName : GName

/-- The lower bound on the generation, as the model's monotone counter at its name. -/
@[reducible] instance ToyGS_gen.monoNatG {GS : GSig} [ToyGS_gen GS] : MonoNatG_gen GS :=
  ⟨ToyGpreS_gen.genG, ToyGS_gen.genName GS⟩

section Mirrors

variable {Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]
  [ToyGS_gen GS]

/-- Half of the generation and the power bit. -/
def powerVar (g : Nat) (p : Bool) : PROP :=
  ToyGS_gen.powerName GS ↪VAR{.own (1 : Qp).half} (g, p)

/-- The generation, authoritative for its lower bounds. -/
def genAuth (g : Nat) : PROP := MonoNat.auth_own (ToyGS_gen.genName GS) (.own 1) ⟨g⟩

/-- Era `g` is over: the generation is past `g`. -/
def eraOver (g : Nat) : PROP := MonoNat.lb_own (ToyGS_gen.genName GS) ⟨g + 1⟩

/-- Half of the events so far. -/
def eventsVar (es : List Event) : PROP :=
  ToyGS_gen.eventsName GS ↪VAR{.own (1 : Qp).half} es

/-- The names of the eras so far, authoritative. -/
def erasAuth (l : List EraNames) : PROP := MonoList.auth_own (ToyGS_gen.erasName GS) (.own 1) l

/-- The names of era `g` are `γs` (persistent). -/
def eraName (g : Nat) (γs : EraNames) : PROP := MonoList.idx_own (ToyGS_gen.erasName GS) g γs

/-- Half of the authority over the stores of an era. -/
def storesHalf (γs : EraNames) (l : List Nat) : PROP :=
  MonoList.auth_own γs.stores (.own (1 : Qp).half) l

/-- A snapshot of the stores of an era: they begin with `l` (persistent). -/
def storesSnap (γs : EraNames) (l : List Nat) : PROP := MonoList.lb_own γs.stores l

/-- Half of the reservation of an era. -/
def resvVar (γs : EraNames) (r : Option HartId) : PROP := γs.resv ↪VAR{.own (1 : Qp).half} r

/-- Half of the queue of an era. -/
def queueVar (γs : EraNames) (q : List Nat) : PROP := γs.queue ↪VAR{.own (1 : Qp).half} q

/-- A share `q` of the authority over the bytes emitted in an era. -/
def outShare (γs : EraNames) (q : Qp) (bs : List Nat) : PROP :=
  MonoList.auth_own γs.out (.own q) bs

/-- Half of the authority over the bytes emitted in an era. -/
def outVar (γs : EraNames) (bs : List Nat) : PROP := outShare γs (1 : Qp).half bs

/-- A quarter of the authority over the bytes emitted in an era. -/
abbrev outQuarter (γs : EraNames) (bs : List Nat) : PROP := outShare γs (1 : Qp).half.half bs

/-- A snapshot of the bytes emitted in an era: they begin with `bs` (persistent). -/
def outSnap (γs : EraNames) (bs : List Nat) : PROP := MonoList.lb_own γs.out bs

/-- The mirrors of an era at the machine `μ`: half of each of its stores, reservation and
queue. -/
def eraMirror (γs : EraNames) (μ : MState) : PROP :=
  iprop(storesHalf γs μ.stores ∗ resvVar γs μ.resv ∗ queueVar γs μ.queue)

instance intoSep_eraMirror {γs : EraNames} {μ : MState} :
    IntoSep (eraMirror (PROP := PROP) γs μ) (storesHalf γs μ.stores)
      iprop(resvVar γs μ.resv ∗ queueVar γs μ.queue) := ⟨.rfl⟩

/-- The halves of the stores, the reservation and the queue of an era are its mirrors at any
machine that has them, whatever its views. -/
theorem eraMirror_join {γs : EraNames} {l : List Nat} {v : HartId → Nat} {r : Option HartId}
    {q : List Nat} :
    storesHalf γs l ⊢@{PROP} resvVar γs r -∗ queueVar γs q -∗ eraMirror γs ⟨l, v, r, q⟩ := by
  iintro Hs Hr Hq
  unfold eraMirror
  iframe Hs Hr Hq

theorem eraMirror_reset (γs : EraNames) :
    eraMirror (PROP := PROP) γs MState.reset =
      iprop(storesHalf γs [0] ∗ resvVar γs none ∗ queueVar γs []) :=
  rfl

/-- The mirrors of the current era, while the power is on: those of the machine, and half of
the bytes the era has emitted, which are those emitted since the last power event. -/
def curMirror (l : List EraNames) (σ : State) (es : List Event) : PROP :=
  match σ.pow, l[σ.gen]? with
  | true, some γs => iprop(eraMirror γs σ.m ∗ outVar γs (openBytes es))
  | _, _ => iprop(emp)

/-- The mirrors of the state interpretation: half of the generation and the power bit, the
generation, half of the events so far, the names of the eras so far, and the mirrors of the
current era. -/
def stateMirrors (σ : State) (es : List Event) : PROP :=
  iprop(powerVar σ.gen σ.pow ∗ genAuth σ.gen ∗ eventsVar es ∗
    ∃ l : List EraNames, erasAuth l ∗ ⌜l.length = σ.eras⌝ ∗ curMirror l σ es)

instance eraOver_persistent (g : Nat) : Persistent (eraOver (PROP := PROP) g) := by
  unfold eraOver
  infer_instance

instance eraName_persistent (g : Nat) (γs : EraNames) :
    Persistent (eraName (PROP := PROP) g γs) := by
  unfold eraName
  infer_instance

instance storesSnap_persistent (γs : EraNames) (l : List Nat) :
    Persistent (storesSnap (PROP := PROP) γs l) := by
  unfold storesSnap
  infer_instance

instance outSnap_persistent (γs : EraNames) (bs : List Nat) :
    Persistent (outSnap (PROP := PROP) γs bs) := by
  unfold outSnap
  infer_instance

/-! ### Halves -/

theorem powerVar_agree (g₁ g₂ : Nat) (p₁ p₂ : Bool) :
    powerVar (PROP := PROP) g₁ p₁ ⊢ powerVar g₂ p₂ -∗ ⌜g₁ = g₂ ∧ p₁ = p₂⌝ := by
  unfold powerVar
  iintro H₁ H₂
  ihave %h := ghost_var_agree _ _ _ _ _ $$ H₁ H₂
  ipureintro
  exact Prod.mk.inj h

theorem powerVar_update (g₁ g₂ g : Nat) (p₁ p₂ p : Bool) :
    powerVar (PROP := PROP) g₁ p₁ ⊢ powerVar g₂ p₂ ==∗ powerVar g p ∗ powerVar g p := by
  unfold powerVar
  iintro H₁ H₂
  iapply ghost_var_update_halves (g, p) $$ H₁ H₂

theorem eventsVar_agree (es₁ es₂ : List Event) :
    eventsVar (PROP := PROP) es₁ ⊢ eventsVar es₂ -∗ ⌜es₁ = es₂⌝ := by
  unfold eventsVar
  iintro H₁ H₂
  iapply ghost_var_agree _ _ _ _ _ $$ H₁ H₂

theorem resvVar_agree (γs : EraNames) (r₁ r₂ : Option HartId) :
    resvVar (PROP := PROP) γs r₁ ⊢ resvVar γs r₂ -∗ ⌜r₁ = r₂⌝ := by
  unfold resvVar
  iintro H₁ H₂
  iapply ghost_var_agree _ _ _ _ _ $$ H₁ H₂

theorem eventsVar_update (es₁ es₂ es : List Event) :
    eventsVar (PROP := PROP) es₁ ⊢ eventsVar es₂ ==∗ ⌜es₁ = es₂⌝ ∗ eventsVar es ∗ eventsVar es := by
  unfold eventsVar
  iintro H₁ H₂
  iapply ghost_var_update_halves_agree $$ H₁ H₂

theorem resvVar_update (γs : EraNames) (r₁ r₂ r : Option HartId) :
    resvVar (PROP := PROP) γs r₁ ⊢ resvVar γs r₂ ==∗ ⌜r₁ = r₂⌝ ∗ resvVar γs r ∗ resvVar γs r := by
  unfold resvVar
  iintro H₁ H₂
  iapply ghost_var_update_halves_agree $$ H₁ H₂

theorem queueVar_update (γs : EraNames) (q₁ q₂ q : List Nat) :
    queueVar (PROP := PROP) γs q₁ ⊢
      queueVar γs q₂ ==∗ ⌜q₁ = q₂⌝ ∗ queueVar γs q ∗ queueVar γs q := by
  unfold queueVar
  iintro H₁ H₂
  iapply ghost_var_update_halves_agree $$ H₁ H₂

private theorem storesHalf_halves (γs : EraNames) (l : List Nat) :
    MonoList.auth_own γs.stores (.own 1) l ⊣⊢@{PROP} storesHalf γs l ∗ storesHalf γs l := by
  unfold storesHalf
  have h := Fractional.fractional (PROP := PROP)
    (Φ := fun q : Qp => MonoList.auth_own γs.stores (.own q) l) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

theorem storesHalf_agree (γs : EraNames) (l₁ l₂ : List Nat) :
    storesHalf (PROP := PROP) γs l₁ ⊢ storesHalf γs l₂ -∗ ⌜l₁ = l₂⌝ := by
  unfold storesHalf
  iintro H₁ H₂
  ihave %h := MonoList.auth_own_agree _ _ _ _ _ $$ H₁ H₂
  ipureintro
  exact h.2

theorem storesHalf_update (γs : EraNames) (l₁ l₂ l : List Nat) :
    storesHalf (PROP := PROP) γs l₁ ⊢ storesHalf γs l₂ ==∗
      ⌜l₁ = l₂⌝ ∗ storesHalf γs (l₁ ++ l) ∗ storesHalf γs (l₁ ++ l) := by
  iintro H₁ H₂
  ihave %h := storesHalf_agree _ _ _ $$ H₁ H₂
  subst h
  ihave H := (storesHalf_halves γs l₁).2 $$ [H₁ H₂]
  · iframe H₁ H₂
  imod MonoList.auth_own_update_app _ l $$ H with ⟨H, -⟩
  imodintro
  isplitr
  · ipureintro
    rfl
  iapply (storesHalf_halves γs (l₁ ++ l)).1 $$ H

theorem storesHalf_snap (γs : EraNames) (l : List Nat) :
    storesHalf (PROP := PROP) γs l ⊢ storesSnap γs l := by
  unfold storesHalf storesSnap
  iintro H
  iapply MonoList.lb_own_get $$ H

theorem storesHalf_snap_prefix (γs : EraNames) (l l' : List Nat) :
    storesHalf (PROP := PROP) γs l ⊢ storesSnap γs l' -∗ ⌜l' <+: l⌝ := by
  unfold storesHalf storesSnap
  iintro H #Hs
  ihave %h := MonoList.auth_lb_own_valid _ _ _ _ $$ H Hs
  ipureintro
  exact h.2


/-! ### The bytes emitted in an era -/

theorem outVar_eq_outShare (γs : EraNames) (bs : List Nat) :
    outVar (PROP := PROP) γs bs = outShare γs (1 : Qp).half bs :=
  rfl

theorem outShare_add (γs : EraNames) (q₁ q₂ : Qp) (bs : List Nat) :
    outShare (PROP := PROP) γs (q₁ + q₂) bs ⊣⊢ outShare γs q₁ bs ∗ outShare γs q₂ bs := by
  unfold outShare
  exact Fractional.fractional (PROP := PROP)
    (Φ := fun q : Qp => MonoList.auth_own γs.out (.own q) bs) q₁ q₂

theorem outShare_agree (γs : EraNames) (q₁ q₂ : Qp) (bs₁ bs₂ : List Nat) :
    outShare (PROP := PROP) γs q₁ bs₁ ⊢ outShare γs q₂ bs₂ -∗ ⌜bs₁ = bs₂⌝ := by
  unfold outShare
  iintro H₁ H₂
  ihave %h := MonoList.auth_own_agree _ _ _ _ _ $$ H₁ H₂
  ipureintro
  exact h.2

theorem outShare_update (γs : EraNames) {q₁ q₂ : Qp} (hq : q₁ + q₂ = 1) (bs₁ bs₂ l : List Nat) :
    outShare (PROP := PROP) γs q₁ bs₁ ⊢ outShare γs q₂ bs₂ ==∗
      ⌜bs₁ = bs₂⌝ ∗ outShare γs q₁ (bs₁ ++ l) ∗ outShare γs q₂ (bs₁ ++ l) := by
  have hw : ∀ bs, MonoList.auth_own γs.out (.own 1) bs ⊣⊢@{PROP}
      outShare γs q₁ bs ∗ outShare γs q₂ bs := fun bs => by
    rw [← hq]
    exact outShare_add γs q₁ q₂ bs
  iintro H₁ H₂
  ihave %h := outShare_agree _ _ _ _ _ $$ H₁ H₂
  subst h
  ihave H := (hw bs₁).2 $$ [H₁ H₂]
  · iframe H₁ H₂
  imod MonoList.auth_own_update_app _ l $$ H with ⟨H, -⟩
  imodintro
  isplitr
  · ipureintro
    rfl
  iapply (hw (bs₁ ++ l)).1 $$ H

private theorem outVar_halves (γs : EraNames) (bs : List Nat) :
    MonoList.auth_own γs.out (.own 1) bs ⊣⊢@{PROP} outVar γs bs ∗ outVar γs bs := by
  have h := outShare_add (PROP := PROP) γs (1 : Qp).half (1 : Qp).half bs
  rw [Qp.half_add_half] at h
  exact h

theorem outVar_quarters (γs : EraNames) (bs : List Nat) :
    outVar (PROP := PROP) γs bs ⊣⊢ outQuarter γs bs ∗ outQuarter γs bs := by
  have h := outShare_add (PROP := PROP) γs (1 : Qp).half.half (1 : Qp).half.half bs
  rw [Qp.half_add_half] at h
  exact h

theorem outVar_update (γs : EraNames) (bs₁ bs₂ l : List Nat) :
    outVar (PROP := PROP) γs bs₁ ⊢ outVar γs bs₂ ==∗
      ⌜bs₁ = bs₂⌝ ∗ outVar γs (bs₁ ++ l) ∗ outVar γs (bs₁ ++ l) :=
  outShare_update γs (Qp.half_add_half 1) bs₁ bs₂ l

theorem outShare_snap (γs : EraNames) (q : Qp) (bs : List Nat) :
    outShare (PROP := PROP) γs q bs ⊢ outSnap γs bs := by
  unfold outShare outSnap
  iintro H
  iapply MonoList.lb_own_get $$ H

theorem outShare_snap_prefix (γs : EraNames) (q : Qp) (bs bs' : List Nat) :
    outShare (PROP := PROP) γs q bs ⊢ outSnap γs bs' -∗ ⌜bs' <+: bs⌝ := by
  unfold outShare outSnap
  iintro H #Hs
  ihave %h := MonoList.auth_lb_own_valid _ _ _ _ $$ H Hs
  ipureintro
  exact h.2

theorem outVar_snap (γs : EraNames) (bs : List Nat) : outVar (PROP := PROP) γs bs ⊢ outSnap γs bs :=
  outShare_snap γs _ bs

theorem outVar_snap_prefix (γs : EraNames) (bs bs' : List Nat) :
    outVar (PROP := PROP) γs bs ⊢ outSnap γs bs' -∗ ⌜bs' <+: bs⌝ :=
  outShare_snap_prefix γs _ bs bs'

theorem eraMirror_alloc :
    ⊢@{PROP} |==> ∃ γs, (eraMirror γs MState.reset ∗ outVar γs []) ∗
      (eraMirror γs MState.reset ∗ outVar γs []) := by
  imod MonoList.own_alloc (G := GS) [0] with ⟨%γ₁, H₁, -⟩
  imod ghost_var_alloc_halves (PROP := PROP) (none : Option HartId) with ⟨%γ₂, Hr₁, Hr₂⟩
  imod ghost_var_alloc_halves (PROP := PROP) ([] : List Nat) with ⟨%γ₃, Hq₁, Hq₂⟩
  imod MonoList.own_alloc (G := GS) ([] : List Nat) with ⟨%γ₄, Ho, -⟩
  imodintro
  iexists ⟨γ₁, γ₂, γ₃, γ₄⟩
  icases (storesHalf_halves ⟨γ₁, γ₂, γ₃, γ₄⟩ [0]).1 $$ H₁ with ⟨Hs₁, Hs₂⟩
  icases (outVar_halves ⟨γ₁, γ₂, γ₃, γ₄⟩ []).1 $$ Ho with ⟨Ho₁, Ho₂⟩
  simp only [eraMirror, MState.reset, resvVar, queueVar]
  iframe Hs₁ Hs₂ Hr₁ Hr₂ Hq₁ Hq₂ Ho₁ Ho₂

theorem curMirror_of_live {l : List EraNames} {γs : EraNames} (hp : σ.pow = true)
    (hl : l[σ.gen]? = some γs) :
    curMirror (PROP := PROP) l σ es = iprop(eraMirror γs σ.m ∗ outVar γs (openBytes es)) := by
  simp only [curMirror, hp, hl]

theorem curMirror_of_pow_eq_false {l : List EraNames} (hp : σ.pow = false) :
    curMirror (PROP := PROP) l σ es = iprop(emp) := by
  simp only [curMirror, hp]

/-- Opens the mirrors of the state at a live era, and closes them at any machine and events. -/
theorem stateMirrors_live {g : Nat} {γs : EraNames} (hl : σ.Live g) :
    eraName g γs ⊢ stateMirrors (PROP := PROP) σ es -∗
      eraMirror γs σ.m ∗ eventsVar es ∗ outVar γs (openBytes es) ∗
        ∀ μ' es', eraMirror γs μ' -∗ eventsVar es' -∗ outVar γs (openBytes es') -∗
          stateMirrors { σ with m := μ' } es' := by
  unfold stateMirrors
  iintro #Hn ⟨Hp, Hg, He, %l, Hl, %hlen, Hc⟩
  ihave %hγ := MonoList.auth_idx_lookup _ _ _ _ _ $$ [Hl] [Hn]
  · unfold erasAuth
    iexact Hl
  · unfold eraName
    iexact Hn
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

theorem stateMirrors_eraName {g : Nat} {γs : EraNames} :
    eraName g γs ⊢ stateMirrors (PROP := PROP) σ es -∗ ⌜g < σ.eras⌝ := by
  unfold stateMirrors erasAuth eraName
  iintro #Hn ⟨-, -, -, %l, Hl, %hlen, -⟩
  ihave %hγ := MonoList.auth_idx_lookup _ _ _ _ _ $$ Hl Hn
  ipureintro
  rw [← hlen]
  exact (List.getElem?_eq_some_iff.1 hγ).1

theorem eraName_agree (g : Nat) (γs γs' : EraNames) :
    eraName (PROP := PROP) g γs ⊢ eraName g γs' -∗ ⌜γs = γs'⌝ := by
  unfold eraName
  iintro #H₁ #H₂
  iapply MonoList.idx_agree _ _ _ _ $$ H₁ H₂

theorem stateMirrors_eraOver {g : Nat} :
    stateMirrors (PROP := PROP) σ es ⊢ eraOver g -∗ ⌜g < σ.gen⌝ ∗ stateMirrors σ es := by
  unfold stateMirrors eraOver genAuth
  iintro ⟨Hp, Hg, He, Hl⟩ #Ho
  ihave %h := MonoNat.auth_lb_own_valid _ _ _ _ $$ Hg Ho
  iframe Hp Hg He Hl
  ipureintro
  exact h.2

theorem genAuth_eraOver {n g : Nat} : genAuth (PROP := PROP) n ⊢ eraOver g -∗ ⌜g < n⌝ := by
  unfold genAuth eraOver
  iintro Hg #Ho
  ihave %h := MonoNat.auth_lb_own_valid _ _ _ _ $$ Hg Ho
  ipureintro
  exact h.2

theorem genAuth_update (g : Nat) :
    genAuth (PROP := PROP) g ⊢ |==> (genAuth (g + 1) ∗ eraOver g) := by
  unfold genAuth eraOver
  iintro Hg
  iapply MonoNat.own_update _ _ ⟨g + 1⟩ (Nat.le_succ g) $$ Hg

/-- The cut on the mirrors of the state: the power goes off and the era's mirrors are dropped. -/
theorem stateMirrors_cut {g : Nat} :
    powerVar g true ⊢ stateMirrors (PROP := PROP) σ es -∗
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
    powerVar g false ⊢ stateMirrors (PROP := PROP) σ es -∗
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
  imod MonoList.auth_own_update_app _ [γs] $$ Hl with ⟨Hl, Hlb⟩
  have hγ : (l ++ [γs])[σ.gen]? = some γs := by
    rw [List.getElem?_append_right (by omega), hlen', Nat.sub_self]
    rfl
  ihave #Hn := MonoList.idx_own_get _ σ.gen γs hγ $$ Hlb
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

theorem stateMirrors_eraOver_of_lt {g : Nat} (hg : g < σ.gen) :
    stateMirrors (PROP := PROP) σ es ⊢ stateMirrors σ es ∗ eraOver g := by
  unfold stateMirrors eraOver genAuth
  iintro ⟨Hp, Hg, He, Hl⟩
  ihave #Ho := MonoNat.lb_own_get _ _ _ $$ Hg
  ihave #Ho' := MonoNat.lb_own_le _ _ ⟨g + 1⟩ hg $$ Ho
  iframe Hp Hg He Hl Ho'

end Mirrors

end Lantana.ToyMach

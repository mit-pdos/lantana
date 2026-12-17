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
public import Lantana.BaseLogic.Ghost.Lib.GhostVar
public import Lantana.BaseLogic.Ghost.Lib.GhostMap
public import Lantana.BaseLogic.Ghost.Lib.MonoList
public import Lantana.BaseLogic.Ghost.Lib.MonoNat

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
  {efs : List Expr}

/-- Every step keeps the eras of the events so far. -/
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

/-- A generation powered on that is not live is over. -/
theorem lt_gen_of_not_live {g : Nat} (hlt : g < σ.eras) (hl : ¬ σ.Live g) : g < σ.gen := by
  unfold State.eras at hlt
  unfold State.Live at hl
  cases hp : σ.pow
  · simpa [hp] using hlt
  · simp only [hp, ite_true, true_and] at hlt hl
    omega

/-- Every step keeps the pure facts. -/
theorem StateOk.step (hS : StateOk σ es tp) (hi : tp[i]? = some e)
    (hs : primStep (e, σ) es' (e₂, σ₂, efs)) : StateOk σ₂ (es ++ es') (tp.set i e₂ ++ efs) :=
  ⟨hS.shape.step hi hs, viewOk_of_primStep hs hS.viewOk, Eras.step hs hS.eras⟩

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

/-- The mirrors of an era at a reset machine. -/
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

omit [ToyGS_gen GS] in
/-- Two halves of a ghost variable agree, and update together. -/
private theorem ghostVar_halves_update {A : Type} [GhostVarG_gen GS A] (γ : GName) (a₁ a₂ b : A) :
    (γ ↪VAR{.own (1 : Qp).half} a₁) ⊢@{PROP} (γ ↪VAR{.own (1 : Qp).half} a₂) ==∗
      ⌜a₁ = a₂⌝ ∗ (γ ↪VAR{.own (1 : Qp).half} b) ∗ (γ ↪VAR{.own (1 : Qp).half} b) := by
  iintro H₁ H₂
  ihave %h := ghost_var_agree _ _ _ _ _ $$ H₁ H₂
  imod ghost_var_update_halves b _ _ _ $$ H₁ H₂ with ⟨H₁, H₂⟩
  imodintro
  iframe H₁ H₂
  ipureintro
  exact h

omit [ToyGS_gen GS] in
/-- A new ghost variable, in halves. -/
theorem ghostVar_halves_alloc {A : Type} [GhostVarG_gen GS A] (a : A) :
    ⊢@{PROP} |==> ∃ γ, (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} a) := by
  imod ghost_var_alloc (G := GS) a with ⟨%γ, H⟩
  imodintro
  iexists γ
  have h := ghost_var_split (PROP := PROP) (G := GS) γ a (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  iapply h $$ H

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
  imod ghostVar_halves_update _ _ _ (g, p) $$ H₁ H₂ with ⟨-, H₁, H₂⟩
  iframe H₁ H₂

theorem eventsVar_update (es₁ es₂ es : List Event) :
    eventsVar (PROP := PROP) es₁ ⊢ eventsVar es₂ ==∗ ⌜es₁ = es₂⌝ ∗ eventsVar es ∗ eventsVar es := by
  unfold eventsVar
  iintro H₁ H₂
  iapply ghostVar_halves_update $$ H₁ H₂

theorem resvVar_update (γs : EraNames) (r₁ r₂ r : Option HartId) :
    resvVar (PROP := PROP) γs r₁ ⊢ resvVar γs r₂ ==∗ ⌜r₁ = r₂⌝ ∗ resvVar γs r ∗ resvVar γs r := by
  unfold resvVar
  iintro H₁ H₂
  iapply ghostVar_halves_update $$ H₁ H₂

theorem queueVar_update (γs : EraNames) (q₁ q₂ q : List Nat) :
    queueVar (PROP := PROP) γs q₁ ⊢
      queueVar γs q₂ ==∗ ⌜q₁ = q₂⌝ ∗ queueVar γs q ∗ queueVar γs q := by
  unfold queueVar
  iintro H₁ H₂
  iapply ghostVar_halves_update $$ H₁ H₂

/-- The whole authority over the stores of an era is two halves. -/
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

/-- Two halves of the stores agree, and an append updates them together. -/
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

/-- A snapshot of the stores, from half of their authority. -/
theorem storesHalf_snap (γs : EraNames) (l : List Nat) :
    storesHalf (PROP := PROP) γs l ⊢ storesSnap γs l := by
  unfold storesHalf storesSnap
  iintro H
  iapply MonoList.lb_own_get $$ H

/-- A snapshot of the stores is a prefix of the stores. -/
theorem storesHalf_snap_prefix (γs : EraNames) (l l' : List Nat) :
    storesHalf (PROP := PROP) γs l ⊢ storesSnap γs l' -∗ ⌜l' <+: l⌝ := by
  unfold storesHalf storesSnap
  iintro H #Hs
  ihave %h := MonoList.auth_lb_own_valid _ _ _ _ $$ H Hs
  ipureintro
  exact h.2


/-! ### The bytes emitted in an era -/

/-- Half of the authority over the bytes emitted in an era is the share `1/2`. -/
theorem outVar_eq_outShare (γs : EraNames) (bs : List Nat) :
    outVar (PROP := PROP) γs bs = outShare γs (1 : Qp).half bs :=
  rfl

/-- Shares of the bytes emitted in an era split and join. -/
theorem outShare_add (γs : EraNames) (q₁ q₂ : Qp) (bs : List Nat) :
    outShare (PROP := PROP) γs (q₁ + q₂) bs ⊣⊢ outShare γs q₁ bs ∗ outShare γs q₂ bs := by
  unfold outShare
  exact Fractional.fractional (PROP := PROP)
    (Φ := fun q : Qp => MonoList.auth_own γs.out (.own q) bs) q₁ q₂

/-- Two shares of the bytes emitted in an era agree. -/
theorem outShare_agree (γs : EraNames) (q₁ q₂ : Qp) (bs₁ bs₂ : List Nat) :
    outShare (PROP := PROP) γs q₁ bs₁ ⊢ outShare γs q₂ bs₂ -∗ ⌜bs₁ = bs₂⌝ := by
  unfold outShare
  iintro H₁ H₂
  ihave %h := MonoList.auth_own_agree _ _ _ _ _ $$ H₁ H₂
  ipureintro
  exact h.2

/-- Two shares of the bytes emitted in an era that add up to the whole agree, and an append
updates them together. -/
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

/-- The whole authority over the bytes emitted in an era is two halves. -/
private theorem outVar_halves (γs : EraNames) (bs : List Nat) :
    MonoList.auth_own γs.out (.own 1) bs ⊣⊢@{PROP} outVar γs bs ∗ outVar γs bs := by
  have h := outShare_add (PROP := PROP) γs (1 : Qp).half (1 : Qp).half bs
  rw [Qp.half_add_half] at h
  exact h

/-- Two halves of the bytes emitted in an era agree, and an append updates them together. -/
theorem outVar_update (γs : EraNames) (bs₁ bs₂ l : List Nat) :
    outVar (PROP := PROP) γs bs₁ ⊢ outVar γs bs₂ ==∗
      ⌜bs₁ = bs₂⌝ ∗ outVar γs (bs₁ ++ l) ∗ outVar γs (bs₁ ++ l) :=
  outShare_update γs (Qp.half_add_half 1) bs₁ bs₂ l

/-- A snapshot of the bytes emitted in an era, from a share of their authority. -/
theorem outShare_snap (γs : EraNames) (q : Qp) (bs : List Nat) :
    outShare (PROP := PROP) γs q bs ⊢ outSnap γs bs := by
  unfold outShare outSnap
  iintro H
  iapply MonoList.lb_own_get $$ H

/-- A snapshot of the bytes emitted in an era is a prefix of a share of their authority. -/
theorem outShare_snap_prefix (γs : EraNames) (q : Qp) (bs bs' : List Nat) :
    outShare (PROP := PROP) γs q bs ⊢ outSnap γs bs' -∗ ⌜bs' <+: bs⌝ := by
  unfold outShare outSnap
  iintro H #Hs
  ihave %h := MonoList.auth_lb_own_valid _ _ _ _ $$ H Hs
  ipureintro
  exact h.2

/-- A snapshot of the bytes emitted in an era, from half of their authority. -/
theorem outVar_snap (γs : EraNames) (bs : List Nat) : outVar (PROP := PROP) γs bs ⊢ outSnap γs bs :=
  outShare_snap γs _ bs

/-- A snapshot of the bytes emitted in an era is a prefix of the half of their authority. -/
theorem outVar_snap_prefix (γs : EraNames) (bs bs' : List Nat) :
    outVar (PROP := PROP) γs bs ⊢ outSnap γs bs' -∗ ⌜bs' <+: bs⌝ :=
  outShare_snap_prefix γs _ bs bs'

/-- New names for an era, with its mirrors at a reset machine and no byte emitted, in halves. -/
theorem eraMirror_alloc :
    ⊢@{PROP} |==> ∃ γs, (eraMirror γs MState.reset ∗ outVar γs []) ∗
      (eraMirror γs MState.reset ∗ outVar γs []) := by
  imod MonoList.own_alloc (G := GS) [0] with ⟨%γ₁, H₁, -⟩
  imod ghostVar_halves_alloc (PROP := PROP) (none : Option HartId) with ⟨%γ₂, Hr₁, Hr₂⟩
  imod ghostVar_halves_alloc (PROP := PROP) ([] : List Nat) with ⟨%γ₃, Hq₁, Hq₂⟩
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

/-- While era `g` is live, its mirrors, half of the events so far and half of the bytes it has
emitted come out of the mirrors of the state, and go back at any machine and events. -/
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

/-- An era with names has been powered on. -/
theorem stateMirrors_eraName {g : Nat} {γs : EraNames} :
    eraName g γs ⊢ stateMirrors (PROP := PROP) σ es -∗ ⌜g < σ.eras⌝ := by
  unfold stateMirrors erasAuth eraName
  iintro #Hn ⟨-, -, -, %l, Hl, %hlen, -⟩
  ihave %hγ := MonoList.auth_idx_lookup _ _ _ _ _ $$ Hl Hn
  ipureintro
  rw [← hlen]
  exact (List.getElem?_eq_some_iff.1 hγ).1

/-- Two records of the names of an era agree. -/
theorem eraName_agree (g : Nat) (γs γs' : EraNames) :
    eraName (PROP := PROP) g γs ⊢ eraName g γs' -∗ ⌜γs = γs'⌝ := by
  unfold eraName
  iintro #H₁ #H₂
  iapply MonoList.idx_agree _ _ _ _ $$ H₁ H₂

/-- `eraOver g` shows that the generation is past `g`. -/
theorem stateMirrors_eraOver {g : Nat} :
    stateMirrors (PROP := PROP) σ es ⊢ eraOver g -∗ ⌜g < σ.gen⌝ ∗ stateMirrors σ es := by
  unfold stateMirrors eraOver genAuth
  iintro ⟨Hp, Hg, He, Hl⟩ #Ho
  ihave %h := MonoNat.auth_lb_own_valid _ _ _ _ $$ Hg Ho
  iframe Hp Hg He Hl
  ipureintro
  exact h.2

/-- The generation bounds the eras that are over. -/
theorem genAuth_eraOver {n g : Nat} : genAuth (PROP := PROP) n ⊢ eraOver g -∗ ⌜g < n⌝ := by
  unfold genAuth eraOver
  iintro Hg #Ho
  ihave %h := MonoNat.auth_lb_own_valid _ _ _ _ $$ Hg Ho
  ipureintro
  exact h.2

/-- The generation advances, which ends the era. -/
theorem genAuth_update (g : Nat) :
    genAuth (PROP := PROP) g ⊢ |==> (genAuth (g + 1) ∗ eraOver g) := by
  unfold genAuth eraOver
  iintro Hg
  iapply MonoNat.own_update _ _ ⟨g + 1⟩ (Nat.le_succ g) $$ Hg

/-- At the cut, the power thread's half of the power mirror agrees with the state; with the events
of the cut and the generation advanced, the power goes off and the mirrors of the era are
dropped. -/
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

/-- At the power-on, the power thread's half of the power mirror agrees with the state; with the
events of the power-on, the power comes on, and era `g` gets new names, with its mirrors at a
reset machine and no byte emitted, half of them for the caller. -/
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

/-- Every era before the generation is over. -/
theorem stateMirrors_eraOver_of_lt {g : Nat} (hg : g < σ.gen) :
    stateMirrors (PROP := PROP) σ es ⊢ stateMirrors σ es ∗ eraOver g := by
  unfold stateMirrors eraOver genAuth
  iintro ⟨Hp, Hg, He, Hl⟩
  ihave #Ho := MonoNat.lb_own_get _ _ _ $$ Hg
  ihave #Ho' := MonoNat.lb_own_le _ _ ⟨g + 1⟩ hg $$ Ho
  iframe Hp Hg He Hl Ho'

end Mirrors

end Lantana.ToyMach

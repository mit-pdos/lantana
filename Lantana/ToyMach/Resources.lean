/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Crash
public import Lantana.ToyMach.Fairness
public import Lantana.ProgramLogic.OblForestRules
public import Lantana.BaseLogic.Invariants
public import Iris.Instances.Lib.GhostVar
public import Iris.BI.Lib.MonoList
public import Iris.BI.Lib.MonoNat

/-! # ToyMach: the ghost state and the state interpretation

The events so far parse as eras (`Eras`); the bytes emitted since the last power event are
`openBytes`.  The pure facts of the state interpretation (`StateOk`: the shape of the pool, every
view an index of the stores, the eras) hold after every step (`StateOk.step`).

The ghost state (`ToyGpreS`, `ToyGS`): the generation and the power bit (`powerVar`, in halves), a
monotone lower bound on the generation (`genAuth`, and `eraOver g`, persistent: era `g` is over),
the events so far (`eventsVar`, in halves), and a persistent map from generations to the ghost
names of their eras (`erasAuth`, `eraName`).  Each era has names of its own (`EraNames`): its
stores (`storesHalf`, monotone, with snapshots `storesSnap`), its reservation (`resvVar`) and its
queue (`queueVar`), each in halves (`eraMirror`), and the bytes it has emitted (`outVar`, in
halves).  The nodes of an era's threads sit in one
invariant per era (`eraInv`), with the fact that the era is over once it is; `isEra g γs` is the
certificate of era `g`, its names and its invariant.

The state interpretation (`instStateInterp`): the pure facts, the mirrors (`stateMirrors`; those
of the current era, with the bytes emitted since the last power event, only while the power is
on, `curMirror`), and the ledger (`ledger`): for each
position of the pool, an empty bill (`ledgerEntry`), and the counts of the assumptions of the
threads not yet forked, from which a fork takes the counts of the new threads
(`ledger_append`).  The counts of a forked thread are held by its weakest precondition.

Lemmas about `Fair.countsOn` that the library lacks: `Fair.countsOn_false`,
`Fair.countsOn_outcome_drop`, `Fair.wit_alloc_of_countsOn`.
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode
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

/-- One event's effect on the bytes emitted since the last power event: a byte is appended, a
power event starts afresh. -/
def openBytesStep (bs : List Nat) : Event → List Nat
  | .byteOut b => bs ++ [b]
  | .powerOn => []
  | .powerOff => []

/-- The bytes emitted since the last power event: in the open era, the bytes it has emitted. -/
def openBytes (es : List Event) : List Nat := es.foldl openBytesStep []

@[simp] theorem openBytes_nil : openBytes [] = [] := rfl

@[simp] theorem openBytes_append_byteOut (es : List Event) (b : Nat) :
    openBytes (es ++ [.byteOut b]) = openBytes es ++ [b] := by
  simp [openBytes, List.foldl_append, openBytesStep]

@[simp] theorem openBytes_append_powerOn (es : List Event) :
    openBytes (es ++ [.powerOn]) = [] := by
  simp [openBytes, List.foldl_append, openBytesStep]

@[simp] theorem openBytes_append_powerOff (es : List Event) :
    openBytes (es ++ [.powerOff]) = [] := by
  simp [openBytes, List.foldl_append, openBytesStep]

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

/-- The cameras of the toy's ghost state. -/
class ToyGpreS (GF : BundledGFunctors) where
  [powerG : GhostVarG GF (Nat × Bool)]
  [eventsG : GhostVarG GF (List Event)]
  [erasG : MonoListG GF EraNames]
  [storesG : MonoListG GF Nat]
  [resvG : GhostVarG GF (Option HartId)]
  [queueG : GhostVarG GF (List Nat)]
  genG : ElemG GF MonoNatRF

attribute [reducible, instance] ToyGpreS.powerG ToyGpreS.eventsG ToyGpreS.erasG ToyGpreS.storesG
  ToyGpreS.resvG ToyGpreS.queueG

/-- The toy's ghost state with its global names. -/
class ToyGS (GF : BundledGFunctors) extends ToyGpreS GF where
  /-- The name of the generation and the power bit. -/
  powerName : GName
  /-- The name of the lower bound on the generation. -/
  genName : GName
  /-- The name of the events so far. -/
  eventsName : GName
  /-- The name of the map from generations to the names of their eras. -/
  erasName : GName

/-- The lower bound on the generation, as Iris-Lean's monotone counter at its name. -/
@[reducible] instance ToyGS.monoNatG {GF : BundledGFunctors} [ToyGS GF] : MonoNatG GF :=
  ⟨ToyGpreS.genG, ToyGS.genName GF⟩

section Mirrors

variable {GF : BundledGFunctors} [ToyGS GF]

/-- Half of the generation and the power bit. -/
def powerVar (g : Nat) (p : Bool) : IProp GF :=
  ToyGS.powerName GF ↪VAR{.own (1 : Qp).half} (g, p)

/-- The generation, authoritative for its lower bounds. -/
def genAuth (g : Nat) : IProp GF := MonoNat.auth_own (ToyGS.genName GF) (.own 1) ⟨g⟩

/-- Era `g` is over: the generation is past `g`. -/
def eraOver (g : Nat) : IProp GF := MonoNat.lb_own (ToyGS.genName GF) ⟨g + 1⟩

/-- Half of the events so far. -/
def eventsVar (es : List Event) : IProp GF :=
  ToyGS.eventsName GF ↪VAR{.own (1 : Qp).half} es

/-- The names of the eras so far, authoritative. -/
def erasAuth (l : List EraNames) : IProp GF := MonoList.auth_own (ToyGS.erasName GF) (.own 1) l

/-- The names of era `g` are `γs` (persistent). -/
def eraName (g : Nat) (γs : EraNames) : IProp GF := MonoList.idx_own (ToyGS.erasName GF) g γs

/-- Half of the authority over the stores of an era. -/
def storesHalf (γs : EraNames) (l : List Nat) : IProp GF :=
  MonoList.auth_own γs.stores (.own (1 : Qp).half) l

/-- A snapshot of the stores of an era: they begin with `l` (persistent). -/
def storesSnap (γs : EraNames) (l : List Nat) : IProp GF := MonoList.lb_own γs.stores l

/-- Half of the reservation of an era. -/
def resvVar (γs : EraNames) (r : Option HartId) : IProp GF := γs.resv ↪VAR{.own (1 : Qp).half} r

/-- Half of the queue of an era. -/
def queueVar (γs : EraNames) (q : List Nat) : IProp GF := γs.queue ↪VAR{.own (1 : Qp).half} q

/-- Half of the bytes emitted in an era. -/
def outVar (γs : EraNames) (bs : List Nat) : IProp GF := γs.out ↪VAR{.own (1 : Qp).half} bs

/-- The mirrors of an era at the machine `μ`: half of each of its stores, reservation and
queue. -/
def eraMirror (γs : EraNames) (μ : MState) : IProp GF :=
  iprop(storesHalf γs μ.stores ∗ resvVar γs μ.resv ∗ queueVar γs μ.queue)

/-- The mirrors of the current era, while the power is on: those of the machine, and half of
the bytes the era has emitted, which are those emitted since the last power event. -/
def curMirror (l : List EraNames) (σ : State) (es : List Event) : IProp GF :=
  match σ.pow, l[σ.gen]? with
  | true, some γs => iprop(eraMirror γs σ.m ∗ outVar γs (openBytes es))
  | _, _ => iprop(emp)

/-- The mirrors of the state interpretation: half of the generation and the power bit, the
generation, half of the events so far, the names of the eras so far, and the mirrors of the
current era. -/
def stateMirrors (σ : State) (es : List Event) : IProp GF :=
  iprop(powerVar σ.gen σ.pow ∗ genAuth σ.gen ∗ eventsVar es ∗
    ∃ l : List EraNames, erasAuth l ∗ ⌜l.length = σ.eras⌝ ∗ curMirror l σ es)

instance eraOver_persistent (g : Nat) : Persistent (eraOver (GF := GF) g) := by
  unfold eraOver
  infer_instance

instance eraName_persistent (g : Nat) (γs : EraNames) : Persistent (eraName (GF := GF) g γs) := by
  unfold eraName
  infer_instance

instance storesSnap_persistent (γs : EraNames) (l : List Nat) :
    Persistent (storesSnap (GF := GF) γs l) := by
  unfold storesSnap
  infer_instance

instance eraOver_timeless (g : Nat) : Timeless (eraOver (GF := GF) g) := by
  unfold eraOver
  infer_instance

/-! ### Halves -/

omit [ToyGS GF] in
/-- Two halves of a ghost variable agree, and update together. -/
private theorem ghostVar_halves_update {A : Type} [GhostVarG GF A] (γ : GName) (a₁ a₂ b : A) :
    (γ ↪VAR{.own (1 : Qp).half} a₁) ⊢@{IProp GF} (γ ↪VAR{.own (1 : Qp).half} a₂) ==∗
      ⌜a₁ = a₂⌝ ∗ (γ ↪VAR{.own (1 : Qp).half} b) ∗ (γ ↪VAR{.own (1 : Qp).half} b) := by
  iintro H₁ H₂
  ihave %h := ghost_var_agree _ _ _ _ _ $$ H₁ H₂
  imod ghost_var_update_halves b _ _ _ $$ H₁ H₂ with ⟨H₁, H₂⟩
  imodintro
  iframe H₁ H₂
  ipureintro
  exact h

omit [ToyGS GF] in
/-- A new ghost variable, in halves. -/
private theorem ghostVar_halves_alloc {A : Type} [GhostVarG GF A] (a : A) :
    ⊢@{IProp GF} |==> ∃ γ, (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} a) := by
  imod ghost_var_alloc a with ⟨%γ, H⟩
  imodintro
  iexists γ
  have h := ghost_var_split (GF := GF) γ a (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  iapply h $$ H

theorem powerVar_agree (g₁ g₂ : Nat) (p₁ p₂ : Bool) :
    powerVar (GF := GF) g₁ p₁ ⊢ powerVar g₂ p₂ -∗ ⌜g₁ = g₂ ∧ p₁ = p₂⌝ := by
  unfold powerVar
  iintro H₁ H₂
  ihave %h := ghost_var_agree _ _ _ _ _ $$ H₁ H₂
  ipureintro
  exact Prod.mk.inj h

theorem powerVar_update (g₁ g₂ g : Nat) (p₁ p₂ p : Bool) :
    powerVar (GF := GF) g₁ p₁ ⊢ powerVar g₂ p₂ ==∗ powerVar g p ∗ powerVar g p := by
  unfold powerVar
  iintro H₁ H₂
  imod ghostVar_halves_update _ _ _ (g, p) $$ H₁ H₂ with ⟨-, H₁, H₂⟩
  iframe H₁ H₂

theorem eventsVar_update (es₁ es₂ es : List Event) :
    eventsVar (GF := GF) es₁ ⊢ eventsVar es₂ ==∗ ⌜es₁ = es₂⌝ ∗ eventsVar es ∗ eventsVar es := by
  unfold eventsVar
  iintro H₁ H₂
  iapply ghostVar_halves_update $$ H₁ H₂

theorem resvVar_update (γs : EraNames) (r₁ r₂ r : Option HartId) :
    resvVar (GF := GF) γs r₁ ⊢ resvVar γs r₂ ==∗ ⌜r₁ = r₂⌝ ∗ resvVar γs r ∗ resvVar γs r := by
  unfold resvVar
  iintro H₁ H₂
  iapply ghostVar_halves_update $$ H₁ H₂

theorem queueVar_update (γs : EraNames) (q₁ q₂ q : List Nat) :
    queueVar (GF := GF) γs q₁ ⊢ queueVar γs q₂ ==∗ ⌜q₁ = q₂⌝ ∗ queueVar γs q ∗ queueVar γs q := by
  unfold queueVar
  iintro H₁ H₂
  iapply ghostVar_halves_update $$ H₁ H₂

theorem outVar_update (γs : EraNames) (bs₁ bs₂ bs : List Nat) :
    outVar (GF := GF) γs bs₁ ⊢ outVar γs bs₂ ==∗ ⌜bs₁ = bs₂⌝ ∗ outVar γs bs ∗ outVar γs bs := by
  unfold outVar
  iintro H₁ H₂
  iapply ghostVar_halves_update $$ H₁ H₂

/-- The whole authority over the stores of an era is two halves. -/
private theorem storesHalf_halves (γs : EraNames) (l : List Nat) :
    MonoList.auth_own γs.stores (.own 1) l ⊣⊢@{IProp GF} storesHalf γs l ∗ storesHalf γs l := by
  unfold storesHalf
  have h := Fractional.fractional (PROP := IProp GF)
    (Φ := fun q : Qp => MonoList.auth_own γs.stores (.own q) l) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

theorem storesHalf_agree (γs : EraNames) (l₁ l₂ : List Nat) :
    storesHalf (GF := GF) γs l₁ ⊢ storesHalf γs l₂ -∗ ⌜l₁ = l₂⌝ := by
  unfold storesHalf
  iintro H₁ H₂
  ihave %h := MonoList.auth_own_agree _ _ _ _ _ $$ H₁ H₂
  ipureintro
  exact h.2

/-- Two halves of the stores agree, and an append updates them together. -/
theorem storesHalf_update (γs : EraNames) (l₁ l₂ l : List Nat) :
    storesHalf (GF := GF) γs l₁ ⊢ storesHalf γs l₂ ==∗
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
    storesHalf (GF := GF) γs l ⊢ storesSnap γs l := by
  unfold storesHalf storesSnap
  iintro H
  iapply MonoList.lb_own_get $$ H

/-- A snapshot of the stores is a prefix of the stores. -/
theorem storesHalf_snap_prefix (γs : EraNames) (l l' : List Nat) :
    storesHalf (GF := GF) γs l ⊢ storesSnap γs l' -∗ ⌜l' <+: l⌝ := by
  unfold storesHalf storesSnap
  iintro H #Hs
  ihave %h := MonoList.auth_lb_own_valid _ _ _ _ $$ H Hs
  ipureintro
  exact h.2

instance storesHalf_timeless (γs : EraNames) (l : List Nat) :
    Timeless (storesHalf (GF := GF) γs l) := by
  unfold storesHalf
  infer_instance

/-- New names for an era, with its mirrors at a reset machine and no byte emitted, in halves. -/
theorem eraMirror_alloc :
    ⊢@{IProp GF} |==> ∃ γs, (eraMirror γs MState.reset ∗ outVar γs []) ∗
      (eraMirror γs MState.reset ∗ outVar γs []) := by
  imod MonoList.own_alloc (GF := GF) [0] with ⟨%γ₁, H₁, -⟩
  imod ghostVar_halves_alloc (GF := GF) (none : Option HartId) with ⟨%γ₂, Hr₁, Hr₂⟩
  imod ghostVar_halves_alloc (GF := GF) ([] : List Nat) with ⟨%γ₃, Hq₁, Hq₂⟩
  imod ghostVar_halves_alloc (GF := GF) ([] : List Nat) with ⟨%γ₄, Ho₁, Ho₂⟩
  imodintro
  iexists ⟨γ₁, γ₂, γ₃, γ₄⟩
  icases (storesHalf_halves ⟨γ₁, γ₂, γ₃, γ₄⟩ [0]).1 $$ H₁ with ⟨Hs₁, Hs₂⟩
  simp only [eraMirror, MState.reset, resvVar, queueVar, outVar]
  iframe Hs₁ Hs₂ Hr₁ Hr₂ Hq₁ Hq₂ Ho₁ Ho₂

theorem curMirror_of_live {l : List EraNames} {γs : EraNames} (hp : σ.pow = true)
    (hl : l[σ.gen]? = some γs) :
    curMirror (GF := GF) l σ es = iprop(eraMirror γs σ.m ∗ outVar γs (openBytes es)) := by
  simp only [curMirror, hp, hl]

theorem curMirror_of_pow_eq_false {l : List EraNames} (hp : σ.pow = false) :
    curMirror (GF := GF) l σ es = iprop(emp) := by
  simp only [curMirror, hp]

/-- While era `g` is live, its mirrors, half of the events so far and half of the bytes it has
emitted come out of the mirrors of the state, and go back at any machine and events. -/
theorem stateMirrors_live {g : Nat} {γs : EraNames} (hl : σ.Live g) :
    eraName g γs ⊢ stateMirrors (GF := GF) σ es -∗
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

/-- Era `g` is over exactly when the generation is past it. -/
theorem stateMirrors_eraOver {g : Nat} :
    stateMirrors (GF := GF) σ es ⊢ eraOver g -∗ ⌜g < σ.gen⌝ ∗ stateMirrors σ es := by
  unfold stateMirrors eraOver genAuth
  iintro ⟨Hp, Hg, He, Hl⟩ #Ho
  ihave %h := MonoNat.auth_lb_own_valid _ _ _ _ $$ Hg Ho
  iframe Hp Hg He Hl
  ipureintro
  exact h.2

/-- The generation bounds the eras that are over. -/
theorem genAuth_eraOver {n g : Nat} : genAuth (GF := GF) n ⊢ eraOver g -∗ ⌜g < n⌝ := by
  unfold genAuth eraOver
  iintro Hg #Ho
  ihave %h := MonoNat.auth_lb_own_valid _ _ _ _ $$ Hg Ho
  ipureintro
  exact h.2

/-- The generation advances, which ends the era. -/
theorem genAuth_update (g : Nat) :
    genAuth (GF := GF) g ⊢ |==> (genAuth (g + 1) ∗ eraOver g) := by
  unfold genAuth eraOver
  iintro Hg
  iapply MonoNat.own_update _ _ ⟨g + 1⟩ (Nat.le_succ g) $$ Hg

/-- At the cut, the power thread's half of the power mirror agrees with the state; with the events
of the cut and the generation advanced, the power goes off and the mirrors of the era are
dropped. -/
theorem stateMirrors_cut {g : Nat} :
    powerVar g true ⊢ stateMirrors (GF := GF) σ es -∗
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
    powerVar g false ⊢ stateMirrors (GF := GF) σ es -∗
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
    stateMirrors (GF := GF) σ es ⊢ stateMirrors σ es ∗ eraOver g := by
  unfold stateMirrors eraOver genAuth
  iintro ⟨Hp, Hg, He, Hl⟩
  ihave #Ho := MonoNat.lb_own_get _ _ _ $$ Hg
  ihave #Ho' := MonoNat.lb_own_le _ _ ⟨g + 1⟩ hg $$ Ho
  iframe Hp Hg He Hl Ho'

end Mirrors

/-! ## The era's invariant, the ledger and the state interpretation -/

/-- The namespace of the toy. -/
def toyN : Namespace := nroot.@"toymach"

/-- The namespace of the eras' invariants: era `g`'s is `eraN.@g`. -/
def eraN : Namespace := toyN.@"era"

section Ledger

variable {GF : BundledGFunctors} [ModelGS Idx GF]

/-- The entry of thread `j` in the ledger: its bill, empty. -/
def ledgerEntry (j : ThreadId) : IProp GF := thCarriers j ∅

/-- The ledger of a pool: the entry of every thread, and the counts of the threads not yet
forked. -/
def ledger (tp : ThreadPool Expr) : IProp GF :=
  iprop(([∗list] j ↦ _e ∈ tp, ledgerEntry j) ∗
    Fair.countsOn (fun f : Idx => tp.length ≤ f.owner) fun _ => 0)

/-! ### The ledger -/

/-- The entry of a thread of the pool comes out of the ledger, and goes back after a step of the
thread that forks nothing. -/
theorem ledger_acc {tp : ThreadPool Expr} {i : ThreadId} {e : Expr} (hi : tp[i]? = some e) :
    ledger (GF := GF) tp ⊢ ledgerEntry i ∗ ∀ e', ledgerEntry i -∗ ledger (tp.set i e') := by
  unfold ledger
  iintro ⟨Hl, Hc⟩
  icases (BigSepL.bigSepL_lookup_acc hi).mp $$ Hl with ⟨He, Hl⟩
  iframe He
  iintro %e' He
  rw [List.length_set]
  iframe Hc
  iapply Hl $$ He

/-- A forked thread's empty bill makes its entry, and its counts, at zero, come out of the
counts of the threads not yet forked. -/
theorem ledger_snoc (tp : ThreadPool Expr) (e : Expr) :
    ledger (GF := GF) tp ∗ thCarriers tp.length ∅ ⊢
      ledger (tp ++ [e]) ∗ Fair.countsOn (fun f : Idx => f.owner = tp.length) fun _ => 0 := by
  unfold ledger
  iintro ⟨⟨Hl, Hc⟩, HG⟩
  icases (Fair.countsOn_le_owner Idx.owner tp.length fun _ => 0).1 $$ Hc with ⟨Hc₀, Hc⟩
  rw [List.length_append, List.length_singleton]
  iframe Hc Hc₀
  iapply BigSepL.bigSepL_snoc.mpr
  iframe Hl
  unfold ledgerEntry
  iexact HG

/-- The forked threads' empty bills make their entries, and their counts, at zero, come out of
the counts of the threads not yet forked. -/
theorem ledger_append (tp efs : ThreadPool Expr) :
    ledger (GF := GF) tp ∗ ([∗list] j ∈ List.range efs.length, thCarriers (tp.length + j) ∅) ⊢
      ledger (tp ++ efs) ∗ [∗list] j ∈ List.range efs.length,
        Fair.countsOn (fun f : Idx => f.owner = tp.length + j) fun _ => 0 := by
  induction efs generalizing tp with
  | nil =>
    rw [List.append_nil, List.length_nil, List.range_zero]
    iintro ⟨Hl, -⟩
    iframe Hl
    iapply BigSepL.bigSepL_nil.mpr
    iempintro
  | cons e efs ih =>
    rw [List.length_cons, List.range_succ_eq_map,
      show tp ++ e :: efs = (tp ++ [e]) ++ efs by simp]
    iintro ⟨Hl, Hs⟩
    icases BigSepL.bigSepL_cons.mp $$ Hs with ⟨HG, Hs⟩
    icases ledger_snoc tp e $$ [Hl HG] with ⟨Hl, Hc₀⟩
    · iframe Hl
      rw [Nat.add_zero]
      iexact HG
    icases ih $$ [Hl Hs] with ⟨Hl, Hcs⟩
    · iframe Hl
      rw [List.length_append, List.length_singleton]
      iapply BigSepL.bigSepL_mono_of_forall _ $$ [Hs]
      · intro _ j
        rw [Nat.add_assoc, Nat.add_comm 1 j]
      · iapply (BiEntails.of_eq (BigSepL.bigSepL_map Nat.succ)).mp $$ Hs
    iframe Hl
    iapply BigSepL.bigSepL_cons.mpr
    rw [Nat.add_zero]
    iframe Hc₀
    iapply (BiEntails.of_eq (BigSepL.bigSepL_map Nat.succ)).mpr
    rw [List.length_append, List.length_singleton]
    iapply BigSepL.bigSepL_mono_of_forall _ $$ Hcs
    intro _ j
    rw [Nat.add_assoc, Nat.add_comm 1 j]

end Ledger

/-! ## Counts of a part of the declared assumptions

The lemmas of this section are about `Fair.countsOn` and belong to the library
(`Lantana/ProgramLogic/OblForestRules.lean`); they are here until they move there. -/

section Counts

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]

/-- The counts of the empty part. -/
theorem _root_.Lantana.Fair.countsOn_false (c : Idx → Nat) :
    ⊢@{IProp GF} |==> Fair.countsOn (fun _ => False) c := by
  unfold Fair.countsOn
  exact Fair.counts_none.trans
    (BIUpdate.mono (Fair.counts_congr fun _ => (ite_eq_right not_false).symm))

/-- With the counts of a part held, a refused attempt of an assumption of the part gives the
fairness witness allocated at its count a credit. -/
theorem _root_.Lantana.Fair.countsOn_outcome_drop {S : Idx → Prop} {c : Idx → Nat} {f : Idx}
    {e : Nat} (hf : S f) (he : c f = e) (k : FairWitId) :
    Fair.countsOn (GF := GF) S c ∗ Fair.outcome k f e .drop ⊢
      Fair.countsOn S c ∗ Fair.cred k 1 := by
  classical
  unfold Fair.countsOn
  exact Fair.counts_outcome_drop (by rw [ite_eq_left hf, he]) k

/-- A fairness witness of an assumption of a part, allocated by the holder of the counts of the
part: at its count. -/
theorem _root_.Lantana.Fair.wit_alloc_of_countsOn {Ex St Ev : Type} [TemporalGS Ex St Ev GF]
    [StateInterp Ex St Ev GF] [TemporalInterp Ex St Ev GF] (E : CoPset) {S : Idx → Prop}
    {c : Idx → Nat} {f : Idx} (hf : S f) :
    Fair.countsOn (GF := GF) S c ⊢ |={E}=>m ∃ k, Fair.countsOn S c ∗ Fair.wit k f (c f) := by
  classical
  unfold Fair.countsOn
  exact Fair.wit_alloc_of_counts E (ite_eq_left hf)

end Counts

section Interp

variable {GF : BundledGFunctors} [ModelGS Idx GF] [ToyGS GF]

/-- The nodes, open and empty, of the three threads of era `g`. -/
def eraNodes (g : Nat) : IProp GF :=
  iprop([∗list] j ∈ List.range' (3 * g + 1) 3, thActive j ∗ thKids j ∅)

/-- The invariant of era `g`: the nodes of its threads, or the fact that it is over. -/
def eraInv (g : Nat) : IProp GF := inv (eraN.@g) iprop(eraNodes g ∨ eraOver g)

/-- The certificate of era `g`: its names are `γs`, and its invariant. -/
def isEra (g : Nat) (γs : EraNames) : IProp GF := iprop(eraName g γs ∗ eraInv g)

instance eraNodes_timeless (g : Nat) : Timeless (eraNodes (GF := GF) g) := by
  unfold eraNodes
  infer_instance

instance isEra_persistent (g : Nat) (γs : EraNames) : Persistent (isEra (GF := GF) g γs) := by
  unfold isEra eraInv
  infer_instance

/-- The state interpretation: the pure facts, the mirrors and the ledger. -/
instance instStateInterp : StateInterp Expr State Event GF :=
  ⟨fun σ es tp => iprop(⌜StateOk σ es tp⌝ ∗ stateMirrors σ es ∗ ledger tp)⟩

/-- The program logic of the toy: forked threads have the postcondition `True`. -/
instance instLantanaGS [TemporalGS Expr State Event GF] : LantanaGS Expr State Event Val GF where
  toTemporalGS := inferInstance
  toStateInterp := instStateInterp
  forkPost _ _ := iprop(True)

theorem stateInterp_eq [TemporalGS Expr State Event GF] (σ : State) (es : List Event)
    (tp : ThreadPool Expr) :
    stateInterp (GF := GF) σ es tp = iprop(⌜StateOk σ es tp⌝ ∗ stateMirrors σ es ∗ ledger tp) :=
  rfl

end Interp

end Lantana.ToyMach

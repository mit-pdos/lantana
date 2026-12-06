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
public import Iris.Instances.Lib.GhostVar
public import Iris.Instances.Lib.GhostMap
public import Iris.BI.Lib.MonoList
public import Iris.BI.Lib.MonoNat

/-! # ToyMach: the ghost state and the state interpretation

The events so far parse as eras (`Eras`); the bytes emitted since the last power event are
`openBytes` (`Lantana.ToyMach.Spec`).  The pure facts of the state interpretation (`StateOk`:
the shape of the pool, every view an index of the stores, the eras) hold after every step
(`StateOk.step`).

The ghost state (`ToyGpreS`, `ToyGS`): the generation and the power bit (`powerVar`, in halves), a
monotone lower bound on the generation (`genAuth`, and `eraOver g`, persistent: era `g` is over),
the events so far (`eventsVar`, in halves), and a persistent map from generations to the ghost
names of their eras (`erasAuth`, `eraName`).  Each era has names of its own (`EraNames`): its
stores (`storesHalf`, monotone, with snapshots `storesSnap`), its reservation (`resvVar`) and its
queue (`queueVar`), each in halves (`eraMirror`), and the bytes it has emitted (`outVar`, half
of a monotone list, with snapshots `outSnap` and shares of any fraction `outShare`; every update
is an append).  `isEra g γs` is the certificate of era `g`, its names.  The ghost state also has
the cameras of the eras' crash registries, whose tags are the kinds of promise of an era
(`Promise`).

A thread's bill is recorded in a ghost map from thread ids to bills (`billsAuth`), each entry in
halves (`billIs j B`): one in the ledger, one in the thread's weakest precondition, so that the
thread knows what it owes.  The ledger holds both halves of the power thread's record, so that a
half at hand is not the power thread's (`ledger_lookup`).

The halted harts are recorded in a monotone list of triples of a thread id, a generation and a
hart id (`haltedAuth`); `hartHalted j g h`, persistent, says that the triple is in the list.  The
state interpretation's mirror of the halted harts (`haltedMirror`) holds the list, every triple
of which holds in the pool (`HaltedIn`).  A halted hart steps to itself and a dead hart does not
move, so every step keeps the records (`HaltedIn.step`); a hart at `halt` adds its own
(`haltedMirror_record`).  A record is read back against the state interpretation
(`hartHalted_lookup`) and guarantees the state atom of the pool (`guar_hartHalted`).

The state interpretation (`instStateInterp`): the pure facts, the mirrors (`stateMirrors`; those
of the current era, with the bytes emitted since the last power event, only while the power is
on, `curMirror`), the ledger (`ledger`) and the mirror of the halted harts.  The ledger: the
records of the bills; for each position of the pool, half of the record of its bill `B` and its
entry at `B` (`ledgerEntry`); and the counts of the assumptions of the threads not yet forked,
from which a fork takes the counts of the new threads, which also get new records at the empty
bill (`ledger_append`).  The entry of a thread `j`: the bill `thCarriers j B`; for a hart at the
program `m`, fuel of each obligation of `B` at the rank of `m` scaled by `hartUnit`,
`Obl.fuels B (hartUnit * ⟪Prog.wellFounded_below, m⟫)`, and the fairness part (`hartFair`: the
count of `progress j`, a reserve, and a witness of `progress j` or the fuel of the next package);
for the device at `d`, fuel at the rank of `d`, `Obl.fuels B ⟪DevProg.wellFounded_below, d⟫`; and
for the power thread the empty bill and the other half of its record.  A hart's step to a program
below pays its bill from the entry (`hartRank_step`), a blocked store from the reserve, which the
witness's credit refills (`hartPackage_refill`), and `hartLarge` of each obligation pays any other
step; a step of the device to a program below pays its bill from the entry, and `ℵ` of each
obligation pays any other step (`ledgerEntry_dev_step`).  An obligation joins the bill of an entry
with `hartLarge` of it, which refills the entry at the rank of the thread's program and, for a
hart, the fairness part (`ledgerEntry_insert`), and leaves it (`ledgerEntry_erase`).  The counts
of a forked thread are held by its weakest precondition, but the count of a hart's `progress j`,
which its entry holds (`ledgerEntry_fork`).

-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode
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
class ToyGpreS (GF : BundledGFunctors) where
  [powerG : GhostVarG GF (Nat × Bool)]
  [eventsG : GhostVarG GF (List Event)]
  [erasG : MonoListG GF EraNames]
  [storesG : MonoListG GF Nat]
  [resvG : GhostVarG GF (Option HartId)]
  [queueG : GhostVarG GF (List Nat)]
  genG : ElemG GF MonoNatRF
  [billsG : GhostMapG GF ThreadId BillRecord ThreadMap]
  [haltedG : MonoListG GF (ThreadId × Nat × HartId)]
  [registryG : CrashRegistryG GF Promise]

attribute [reducible, instance] ToyGpreS.powerG ToyGpreS.eventsG ToyGpreS.erasG ToyGpreS.storesG
  ToyGpreS.resvG ToyGpreS.queueG ToyGpreS.billsG ToyGpreS.haltedG ToyGpreS.registryG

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
  /-- The name of the records of the threads' bills. -/
  billsName : GName
  /-- The name of the records of the halted harts. -/
  haltedName : GName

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

/-- A share `q` of the authority over the bytes emitted in an era. -/
def outShare (γs : EraNames) (q : Qp) (bs : List Nat) : IProp GF :=
  MonoList.auth_own γs.out (.own q) bs

/-- Half of the authority over the bytes emitted in an era. -/
def outVar (γs : EraNames) (bs : List Nat) : IProp GF := outShare γs (1 : Qp).half bs

/-- A snapshot of the bytes emitted in an era: they begin with `bs` (persistent). -/
def outSnap (γs : EraNames) (bs : List Nat) : IProp GF := MonoList.lb_own γs.out bs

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

instance outSnap_persistent (γs : EraNames) (bs : List Nat) :
    Persistent (outSnap (GF := GF) γs bs) := by
  unfold outSnap
  infer_instance

instance outSnap_timeless (γs : EraNames) (bs : List Nat) :
    Timeless (outSnap (GF := GF) γs bs) := by
  unfold outSnap
  infer_instance

instance outShare_timeless (γs : EraNames) (q : Qp) (bs : List Nat) :
    Timeless (outShare (GF := GF) γs q bs) := by
  unfold outShare
  infer_instance

instance outVar_timeless (γs : EraNames) (bs : List Nat) :
    Timeless (outVar (GF := GF) γs bs) := by
  unfold outVar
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

/-! ### The bytes emitted in an era -/

/-- Half of the authority over the bytes emitted in an era is the share `1/2`. -/
theorem outVar_eq_outShare (γs : EraNames) (bs : List Nat) :
    outVar (GF := GF) γs bs = outShare γs (1 : Qp).half bs :=
  rfl

/-- Shares of the bytes emitted in an era split and join. -/
theorem outShare_add (γs : EraNames) (q₁ q₂ : Qp) (bs : List Nat) :
    outShare (GF := GF) γs (q₁ + q₂) bs ⊣⊢ outShare γs q₁ bs ∗ outShare γs q₂ bs := by
  unfold outShare
  exact Fractional.fractional (PROP := IProp GF)
    (Φ := fun q : Qp => MonoList.auth_own γs.out (.own q) bs) q₁ q₂

/-- Two shares of the bytes emitted in an era agree. -/
theorem outShare_agree (γs : EraNames) (q₁ q₂ : Qp) (bs₁ bs₂ : List Nat) :
    outShare (GF := GF) γs q₁ bs₁ ⊢ outShare γs q₂ bs₂ -∗ ⌜bs₁ = bs₂⌝ := by
  unfold outShare
  iintro H₁ H₂
  ihave %h := MonoList.auth_own_agree _ _ _ _ _ $$ H₁ H₂
  ipureintro
  exact h.2

/-- Two shares of the bytes emitted in an era that add up to the whole agree, and an append
updates them together. -/
theorem outShare_update (γs : EraNames) {q₁ q₂ : Qp} (hq : q₁ + q₂ = 1) (bs₁ bs₂ l : List Nat) :
    outShare (GF := GF) γs q₁ bs₁ ⊢ outShare γs q₂ bs₂ ==∗
      ⌜bs₁ = bs₂⌝ ∗ outShare γs q₁ (bs₁ ++ l) ∗ outShare γs q₂ (bs₁ ++ l) := by
  have hw : ∀ bs, MonoList.auth_own γs.out (.own 1) bs ⊣⊢@{IProp GF}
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
    MonoList.auth_own γs.out (.own 1) bs ⊣⊢@{IProp GF} outVar γs bs ∗ outVar γs bs := by
  have h := outShare_add (GF := GF) γs (1 : Qp).half (1 : Qp).half bs
  rw [Qp.half_add_half] at h
  exact h

/-- Two halves of the bytes emitted in an era agree, and an append updates them together. -/
theorem outVar_update (γs : EraNames) (bs₁ bs₂ l : List Nat) :
    outVar (GF := GF) γs bs₁ ⊢ outVar γs bs₂ ==∗
      ⌜bs₁ = bs₂⌝ ∗ outVar γs (bs₁ ++ l) ∗ outVar γs (bs₁ ++ l) :=
  outShare_update γs (Qp.half_add_half 1) bs₁ bs₂ l

/-- A snapshot of the bytes emitted in an era, from a share of their authority. -/
theorem outShare_snap (γs : EraNames) (q : Qp) (bs : List Nat) :
    outShare (GF := GF) γs q bs ⊢ outSnap γs bs := by
  unfold outShare outSnap
  iintro H
  iapply MonoList.lb_own_get $$ H

/-- A snapshot of the bytes emitted in an era is a prefix of a share of their authority. -/
theorem outShare_snap_prefix (γs : EraNames) (q : Qp) (bs bs' : List Nat) :
    outShare (GF := GF) γs q bs ⊢ outSnap γs bs' -∗ ⌜bs' <+: bs⌝ := by
  unfold outShare outSnap
  iintro H #Hs
  ihave %h := MonoList.auth_lb_own_valid _ _ _ _ $$ H Hs
  ipureintro
  exact h.2

/-- A snapshot of the bytes emitted in an era, from half of their authority. -/
theorem outVar_snap (γs : EraNames) (bs : List Nat) : outVar (GF := GF) γs bs ⊢ outSnap γs bs :=
  outShare_snap γs _ bs

/-- A snapshot of the bytes emitted in an era is a prefix of the half of their authority. -/
theorem outVar_snap_prefix (γs : EraNames) (bs bs' : List Nat) :
    outVar (GF := GF) γs bs ⊢ outSnap γs bs' -∗ ⌜bs' <+: bs⌝ :=
  outShare_snap_prefix γs _ bs bs'

/-- New names for an era, with its mirrors at a reset machine and no byte emitted, in halves. -/
theorem eraMirror_alloc :
    ⊢@{IProp GF} |==> ∃ γs, (eraMirror γs MState.reset ∗ outVar γs []) ∗
      (eraMirror γs MState.reset ∗ outVar γs []) := by
  imod MonoList.own_alloc (GF := GF) [0] with ⟨%γ₁, H₁, -⟩
  imod ghostVar_halves_alloc (GF := GF) (none : Option HartId) with ⟨%γ₂, Hr₁, Hr₂⟩
  imod ghostVar_halves_alloc (GF := GF) ([] : List Nat) with ⟨%γ₃, Hq₁, Hq₂⟩
  imod MonoList.own_alloc (GF := GF) ([] : List Nat) with ⟨%γ₄, Ho, -⟩
  imodintro
  iexists ⟨γ₁, γ₂, γ₃, γ₄⟩
  icases (storesHalf_halves ⟨γ₁, γ₂, γ₃, γ₄⟩ [0]).1 $$ H₁ with ⟨Hs₁, Hs₂⟩
  icases (outVar_halves ⟨γ₁, γ₂, γ₃, γ₄⟩ []).1 $$ Ho with ⟨Ho₁, Ho₂⟩
  simp only [eraMirror, MState.reset, resvVar, queueVar]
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

/-- An era with names has been powered on. -/
theorem stateMirrors_eraName {g : Nat} {γs : EraNames} :
    eraName g γs ⊢ stateMirrors (GF := GF) σ es -∗ ⌜g < σ.eras⌝ := by
  unfold stateMirrors erasAuth eraName
  iintro #Hn ⟨-, -, -, %l, Hl, %hlen, -⟩
  ihave %hγ := MonoList.auth_idx_lookup _ _ _ _ _ $$ Hl Hn
  ipureintro
  rw [← hlen]
  exact (List.getElem?_eq_some_iff.1 hγ).1

/-- Two records of the names of an era agree. -/
theorem eraName_agree (g : Nat) (γs γs' : EraNames) :
    eraName (GF := GF) g γs ⊢ eraName g γs' -∗ ⌜γs = γs'⌝ := by
  unfold eraName
  iintro #H₁ #H₂
  iapply MonoList.idx_agree _ _ _ _ $$ H₁ H₂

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

/-! ## The records of the bills -/

section Bills

variable {GF : BundledGFunctors} [ToyGS GF]

/-- Half of the record of thread `j`'s bill: its obligations are `B`.  The ledger holds one half
and the thread's weakest precondition the other. -/
def billIs (j : ThreadId) (B : OblIds) : IProp GF :=
  ghost_map_elem (ToyGS.billsName GF) (.own (1 : Qp).half) j (⟨B⟩ : BillRecord)

/-- The records of the threads' bills, authoritative. -/
def billsAuth (M : ThreadMap BillRecord) : IProp GF :=
  ghost_map_auth (ToyGS.billsName GF) (.own 1) M

/-- The whole record of a thread's bill is two halves. -/
private theorem billIs_halves (j : ThreadId) (B : OblIds) :
    ghost_map_elem (ToyGS.billsName GF) (.own 1) j (⟨B⟩ : BillRecord) ⊣⊢@{IProp GF}
      billIs j B ∗ billIs j B := by
  unfold billIs
  have h := Fractional.fractional (PROP := IProp GF)
    (Φ := fun q : Qp => ghost_map_elem (ToyGS.billsName GF) (.own q) j (⟨B⟩ : BillRecord))
    (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

theorem billIs_agree (j : ThreadId) (B₁ B₂ : OblIds) :
    billIs (GF := GF) j B₁ ⊢ billIs j B₂ -∗ ⌜B₁ = B₂⌝ := by
  unfold billIs
  iintro H₁ H₂
  ihave %h := ghost_map_elem_agree (ToyGS.billsName GF) j _ _ (⟨B₁⟩ : BillRecord) ⟨B₂⟩ $$
    [H₁ H₂]
  · iframe H₁ H₂
  ipureintro
  exact congrArg BillRecord.ids h

/-- The two halves of a thread's record, with the authority, update together. -/
theorem billIs_update (M : ThreadMap BillRecord) (j : ThreadId) (B₁ B₂ B : OblIds) :
    billsAuth (GF := GF) M ⊢ billIs j B₁ -∗ billIs j B₂ ==∗
      billsAuth (Iris.Std.PartialMap.insert M j ⟨B⟩) ∗ billIs j B ∗ billIs j B := by
  iintro Ha H₁ H₂
  ihave %h := billIs_agree _ _ _ $$ H₁ H₂
  subst h
  ihave H := (billIs_halves j B₁).2 $$ [H₁ H₂]
  · iframe H₁ H₂
  unfold billsAuth
  imod ghost_map_update (⟨B⟩ : BillRecord) $$ Ha H with ⟨Ha, H⟩
  imodintro
  iframe Ha
  iapply (billIs_halves j B).1 $$ H

/-- A new record, in halves, for a thread that has none. -/
theorem billIs_alloc (M : ThreadMap BillRecord) (j : ThreadId) (B : OblIds)
    (h : Iris.Std.PartialMap.get? M j = none) :
    billsAuth (GF := GF) M ⊢ |==>
      (billsAuth (Iris.Std.PartialMap.insert M j ⟨B⟩) ∗ billIs j B ∗ billIs j B) := by
  iintro Ha
  unfold billsAuth
  imod ghost_map_insert j (⟨B⟩ : BillRecord) h $$ Ha with ⟨Ha, H⟩
  imodintro
  iframe Ha
  iapply (billIs_halves j B).1 $$ H

/-- No thread holds a half of a record beside its whole. -/
private theorem billIs_three (j : ThreadId) (B₁ B₂ : OblIds) :
    billIs (GF := GF) j B₁ ⊢ billIs j B₁ -∗ billIs j B₂ -∗ False := by
  iintro H₁ H₂ H₃
  ihave H := (billIs_halves j B₁).2 $$ [H₁ H₂]
  · iframe H₁ H₂
  unfold billIs
  ihave %h := ghost_map_elem_ne (ToyGS.billsName GF) j j _ _ _ $$ H H₃
  exact absurd rfl h

end Bills

/-! ## The records of the halted harts -/

section Halted

variable {GF : BundledGFunctors} [ToyGS GF]

/-- The records of the halted harts, authoritative: triples of a thread id, a generation and a
hart id. -/
def haltedAuth (l : List (ThreadId × Nat × HartId)) : IProp GF :=
  MonoList.auth_own (ToyGS.haltedName GF) (.own 1) l

/-- Thread `j` runs hart `h` of generation `g` and has halted (persistent). -/
def hartHalted (j : ThreadId) (g : Nat) (h : HartId) : IProp GF :=
  iprop(∃ n, MonoList.idx_own (ToyGS.haltedName GF) n (j, g, h))

instance hartHalted_persistent (j : ThreadId) (g : Nat) (h : HartId) :
    Persistent (hartHalted (GF := GF) j g h) := by
  unfold hartHalted
  infer_instance

instance hartHalted_timeless (j : ThreadId) (g : Nat) (h : HartId) :
    Timeless (hartHalted (GF := GF) j g h) := by
  unfold hartHalted
  infer_instance

/-- Every record `(j, g, h)` holds in the pool: position `j` runs hart `h` of generation `g` at
`halt`. -/
def HaltedIn (tp : ThreadPool Expr) (l : List (ThreadId × Nat × HartId)) : Prop :=
  ∀ j g h, (j, g, h) ∈ l → tp[j]? = some (Expr.hart g h .halt)

/-- Every step keeps the records: a step of another thread leaves them, a halted hart steps to
itself, and a fork appends to the pool. -/
theorem HaltedIn.step {tp : ThreadPool Expr} {l : List (ThreadId × Nat × HartId)} {i : ThreadId}
    {σ σ₂ : State} {es' : List Event} {e e₂ : Expr} {efs : List Expr} (hH : HaltedIn tp l)
    (hi : tp[i]? = some e) (hs : primStep (e, σ) es' (e₂, σ₂, efs)) :
    HaltedIn (tp.set i e₂ ++ efs) l := by
  intro j g h hx
  have hj := hH j g h hx
  by_cases hji : j = i
  · subst hji
    rw [hi] at hj
    cases hj
    rw [primStep_hart_halt hs]
    exact List.getElem?_set_append hi
  · have hlt : j < tp.length := List.lt_length_of_getElem? hj
    rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_set_ne (Ne.symm hji)]
    exact hj

/-- The mirror of the halted harts in the pool: the records, each of which holds in the pool. -/
def haltedMirror (tp : ThreadPool Expr) : IProp GF :=
  iprop(∃ l, haltedAuth l ∗ ⌜HaltedIn tp l⌝)

/-- Every step keeps the mirror of the halted harts. -/
theorem haltedMirror_step {tp : ThreadPool Expr} {i : ThreadId} {σ σ₂ : State}
    {es' : List Event} {e e₂ : Expr} {efs : List Expr} (hi : tp[i]? = some e)
    (hs : primStep (e, σ) es' (e₂, σ₂, efs)) :
    haltedMirror (GF := GF) tp ⊢ haltedMirror (tp.set i e₂ ++ efs) := by
  unfold haltedMirror
  iintro ⟨%l, Hl, %hl⟩
  iexists l
  iframe Hl
  ipureintro
  exact hl.step hi hs

/-- A hart at `halt` at position `i` of the pool records that it has halted. -/
theorem haltedMirror_record {tp : ThreadPool Expr} {i : ThreadId} {g : Nat} {h : HartId}
    (hi : tp[i]? = some (Expr.hart g h .halt)) :
    haltedMirror (GF := GF) tp ⊢ |==> (haltedMirror tp ∗ hartHalted i g h) := by
  unfold haltedMirror haltedAuth hartHalted
  iintro ⟨%l, Hl, %hl⟩
  imod MonoList.auth_own_update_app _ [(i, g, h)] $$ Hl with ⟨Hl, Hlb⟩
  ihave #Hn := MonoList.idx_own_get _ l.length (i, g, h) (by simp) $$ Hlb
  imodintro
  isplitl [Hl]
  · iexists l ++ [(i, g, h)]
    iframe Hl
    ipureintro
    intro j g' h' hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hl j g' h' hx
    · obtain ⟨rfl, rfl, rfl⟩ : j = i ∧ g' = g ∧ h' = h := by simpa using hx
      exact hi
  · iexists l.length
    iexact Hn

/-- A record of a halted hart holds in the pool. -/
theorem haltedMirror_lookup {tp : ThreadPool Expr} {j : ThreadId} {g : Nat} {h : HartId} :
    haltedMirror (GF := GF) tp ⊢ hartHalted j g h -∗ ⌜tp[j]? = some (Expr.hart g h .halt)⌝ := by
  unfold haltedMirror haltedAuth hartHalted
  iintro ⟨%l, Hl, %hl⟩ ⟨%n, Hn⟩
  ihave %hn := MonoList.auth_idx_lookup _ _ _ _ _ $$ Hl Hn
  ipureintro
  exact hl j g h (List.mem_of_getElem? hn)

end Halted

/-! ## The ledger and the state interpretation -/

/-- The namespace of the toy. -/
def toyN : Namespace := nroot.@"toy"

/-! ### The fairness part of a hart's entry

A blocked store keeps the hart's program, so the rank of the program pays nothing for it.  It is
an attempt of the hart's progress assumption `progress j` that the machine refuses, so a fairness
witness of `progress j` at its count gets a credit for it.  A hart's entry holds the count of
`progress j`; a reserve of one unit of each obligation of the bill, which pays a blocked store
before its credit arrives; and either a witness of `progress j` at the count with a package that
refills the reserve at each credit (`hartWit`, `hartPackage_refill`), or the fuel of the next
package.  A grant of `progress j` raises the count and leaves the witness behind.  So a step that
lands below leaves the fuel of the next package, which the rank, scaled by `hartUnit`, frees
(`hartRank_below`), and the base lemma allocates the next witness in front of each step
(`hartFair_refresh`). -/

section HartFair

variable {GF : BundledGFunctors} [ModelGS Idx GF]

/-- The assumptions whose counts a thread's weakest precondition holds: those the thread owns,
but its own progress assumption `progress i`, whose count a hart's entry in the ledger holds. -/
abbrev ThOwns (i : ThreadId) : Idx → Prop := fun f => f.owner = i ∧ f ≠ .progress i

/-- What a hart's step that lands below frees, of each obligation of the bill: one unit that pays
the step, and the fuel of the next package (one unit per credit). -/
abbrev hartUnit : Measure := 1 + 1 * ▽

/-- What a hart's step that the ledger does not pay costs, of each obligation of the bill: the
rank of any program, scaled by `hartUnit`, and a `hartUnit`. -/
abbrev hartLarge : Measure := hartUnit * ℵ + hartUnit

open Iris.Std in
/-- The package `P` releases one unit of each obligation of `B` per credit, at some layer. -/
def Covers (P : OblMap (Layer × Measure)) (B : OblIds) : Prop :=
  ∀ k ∈ B, ∃ ℓ, PartialMap.get? P k = some (ℓ, 1)

/-- A fairness witness of `progress j` at the count `e`, with a package that releases one unit of
each obligation of `B` per credit. -/
def hartWit (j : ThreadId) (e : Nat) (B : OblIds) : IProp GF :=
  iprop(∃ (kw : FairWitId) (α : Fuel) (P : OblMap (Layer × Measure)),
    Fair.wit kw (.progress j) e ∗ Fair.fuels kw α P ∗ ⌜Covers P B⌝)

/-- The fairness part of hart `j`'s entry at the bill `B`: the count `e` of `progress j`, a reserve
of one unit of each obligation of `B`, and a witness of `progress j` at `e` with its package, or
the fuel of the next package. -/
def hartFair (j : ThreadId) (B : OblIds) : IProp GF :=
  iprop(∃ e : Nat, Fair.count (.progress j) e ∗ Obl.fuels B 1 ∗
    (hartWit j e B ∨ Obl.fuels B (1 * ▽)))

/-- The fairness part with a witness at the count, as it is in front of a step. -/
def hartFresh (j : ThreadId) (B : OblIds) : IProp GF :=
  iprop(∃ e : Nat, Fair.count (.progress j) e ∗ Obl.fuels B 1 ∗ hartWit j e B)

/-- The fairness part with a witness at the count is the fairness part. -/
theorem hartFresh_fair (j : ThreadId) (B : OblIds) : hartFresh (GF := GF) j B ⊢ hartFair j B := by
  unfold hartFresh hartFair
  iintro ⟨%e, Hc, Hr, Hw⟩
  iexists e
  iframe Hc Hr
  ileft
  iexact Hw

open Iris.Std in
/-- A package with `k` added covers a set whose members are `k` or members of `B`. -/
theorem covers_insert {P : OblMap (Layer × Measure)} {B S : OblIds} (h : Covers P B) (k : OblId)
    (ℓ : Layer) (hS : ∀ k', k' ∈ S → k' = k ∨ k' ∈ B) : Covers (P.insert k (ℓ, 1)) S := by
  intro k' hk'
  rw [OblMap.insert_eq, LawfulPartialMap.get?_insert]
  by_cases hkk : k = k'
  · exact ⟨ℓ, by simp only [hkk, ↓reduceIte]⟩
  · simp only [hkk, ↓reduceIte]
    rcases hS k' hk' with h' | h'
    · exact absurd h'.symm hkk
    · exact h k' h'

/-- The members of `B.insert k`. -/
theorem mem_oblIds_insert {B : OblIds} {k k' : OblId} (h : k' ∈ B.insert k) : k' = k ∨ k' ∈ B := by
  rcases Std.ExtTreeSet.mem_insert.1 h with h' | h'
  · exact Or.inl ((Std.LawfulEqCmp.compare_eq_iff_eq).1 h').symm
  · exact Or.inr h'

/-- A package that covers `B` covers each subset of `B`. -/
theorem covers_subset {P : OblMap (Layer × Measure)} {B B' : OblIds} (h : Covers P B)
    (hB : ∀ k, k ∈ B' → k ∈ B) : Covers P B' :=
  fun k hk => h k (hB k hk)

/-- The fuel of the next package fills a witness's package. -/
theorem hartPackage_fill (kw : FairWitId) (α : Fuel) (B : OblIds) :
    ∀ P : OblMap (Layer × Measure), Fair.fuels (GF := GF) kw α P ⊢ Obl.fuels B (1 * ▽) ==∗
      ∃ P', Fair.fuels kw α P' ∗ ⌜Covers P' B⌝ := by
  induction B using Iris.Std.FiniteSet.set_ind with
  | hemp =>
    intro P
    iintro HF -
    imodintro
    iexists P
    iframe HF
    ipureintro
    intro k hk
    exact absurd hk Iris.Std.LawfulSet.mem_empty
  | hadd k B hk ih =>
    unfold Obl.fuels at ih ⊢
    intro P
    iintro HF Hf
    icases (BigSepS.bigSepS_insert hk).1 $$ Hf with ⟨⟨%ℓ, Hk⟩, Hf⟩
    imod ih P $$ HF Hf with ⟨%P', HF, %hP'⟩
    imod Fair.fuels_add kw α P' k ℓ 1 $$ HF Hk with HF
    imodintro
    iexists _
    iframe HF
    ipureintro
    exact covers_insert hP' k ℓ fun k' hk' => Iris.Std.LawfulSet.mem_insert.1 hk'

open Iris.Std in
/-- A package that covers `B` releases a unit of each obligation of `B`. -/
theorem hartPackage_release (B : OblIds) :
    ∀ P : OblMap (Layer × Measure), Covers P B →
      ([∗map] g ↦ lm ∈ P, Obl.fuel (GF := GF) g lm.1 lm.2) ⊢ Obl.fuels B 1 := by
  induction B using FiniteSet.set_ind with
  | hemp =>
    intro P _
    iintro -
    iapply Obl.fuels_empty
  | hadd k B hk ih =>
    unfold Obl.fuels at ih ⊢
    intro P hP
    obtain ⟨ℓ, hl⟩ := hP k (LawfulSet.mem_insert.2 (Or.inl rfl))
    have hP' : Covers (PartialMap.delete P k) B := fun k' hk' => by
      obtain ⟨ℓ', h'⟩ := hP k' (LawfulSet.mem_insert.2 (Or.inr hk'))
      refine ⟨ℓ', ?_⟩
      have hne : k ≠ k' := fun h => hk (h ▸ hk')
      rw [LawfulPartialMap.get?_delete]
      simp only [hne, ↓reduceIte]
      exact h'
    iintro HP
    icases (BigSepM.bigSepM_delete hl).1 $$ HP with ⟨Hk, HP⟩
    ihave HB := ih _ hP' $$ HP
    iapply (BigSepS.bigSepS_insert hk).2
    iframe HB
    iexists ℓ
    iexact Hk

/-- **A blocked store's payment comes back**: a credit of the witness releases its package, which
refills the reserve; the witness's bound goes down. -/
theorem hartPackage_refill (kw : FairWitId) (α : Fuel) (P : OblMap (Layer × Measure))
    (B : OblIds) (hP : Covers P B) :
    Fair.fuels (GF := GF) kw α P ⊢ Fair.cred kw 1 ==∗ ∃ α₀ : Fuel, Fair.fuels kw α₀ P ∗
      Obl.fuels B 1 := by
  iintro HF Hc
  imod Fair.fuels_decr kw α P $$ HF Hc with ⟨%α₀, -, HF, HP⟩
  imodintro
  iexists α₀
  iframe HF
  iapply hartPackage_release B P hP $$ HP

/-- **The refresh**, a base model update in front of a hart's step: the fairness part gets a
witness of `progress j` at its count, whose package the fuel of the next package fills. -/
theorem hartFair_refresh (n : Nat) (j : ThreadId) (B : OblIds) :
    hartFair (GF := GF) j B ⊢ |=[n]=>m |==> hartFresh j B := by
  unfold hartFair hartFresh
  iintro ⟨%e, Hc, Hr, (Hw | Hf)⟩
  · iapply mupdBase_intro
    imodintro
    iexists e
    iframe Hc Hr Hw
  · ihave #Hg := Fair.count_granted (.progress j) e $$ Hc
    imod Fair.wit_alloc_mupdBase n (.progress j) e $$ Hg with ⟨%kw, %e', %he, #Hw⟩
    icases Fair.wit_count_le kw (.progress j) e' e $$ [$Hw $Hc] with %hle
    obtain rfl : e = e' := Nat.le_antisymm he hle
    iapply mupdBase_intro
    icases Fair.fuels_init kw (.progress j) e $$ Hw with ⟨%α, HF⟩
    imod hartPackage_fill kw α B ∅ $$ HF Hf with ⟨%P, HF, %hP⟩
    imodintro
    iexists e
    iframe Hc Hr
    unfold hartWit
    iexists kw, α, P
    iframe Hw HF
    ipureintro
    exact hP

/-- A hart's step down its program frees, of each obligation of its bill, a unit that pays the
step and the fuel of the next package. -/
theorem hartRank_below (B : OblIds) {m m' : Prog} (hb : Prog.Below m' m) :
    Obl.fuels (GF := GF) B (hartUnit * ⟪Prog.wellFounded_below, m⟫) ⊢
      |==> (Obl.fuels B (hartUnit * ⟪Prog.wellFounded_below, m'⟫) ∗ Obl.fuels B 1 ∗
        Obl.fuels B (1 * ▽)) := by
  unfold Obl.fuels
  refine (BigSepS.bigSepS_mono_of_forall fun k => ?_).trans
    ((BigSepS.bigSepS_bupd _ _).trans
      (BIUpdate.mono (BigSepS.bigSepS_sep.1.trans (sep_mono_right BigSepS.bigSepS_sep.1))))
  iintro ⟨%ℓ, H⟩
  imod Obl.fuel_mul k ℓ hartUnit (Measure.rep_embed_lt ℓ Prog.wellFounded_below hb) $$ H
    with ⟨H, H₁⟩
  icases (Obl.fuel_add k ℓ 1 (1 * ▽)).1 $$ H₁ with ⟨H₁, H₂⟩
  imodintro
  isplitl [H]
  · iexists ℓ
    iexact H
  isplitl [H₁]
  · iexists ℓ
    iexact H₁
  · iexists ℓ
    iexact H₂

/-- `ℵ` is below `hartUnit * ℵ`. -/
theorem rep_large_le_rep_hartUnit_mul_large (ℓ : Layer) :
    Measure.rep ℓ ℵ ≤ Measure.rep ℓ (hartUnit * ℵ) := by
  rw [Measure.rep_mul, Measure.rep_add, Measure.rep_ofNat]
  have h := Ordinals.Ordinal.jmul_le_jmul (Ordinals.Ordinal.le_self_nadd (1 : Fuel)
    (Measure.rep ℓ (1 * ▽))) (Ordinals.Ordinal.le_refl (Measure.rep ℓ ℵ))
  rwa [Ordinals.Ordinal.one_jmul] at h

/-- A hart's step to any program is paid by `hartLarge` of each obligation of its bill: the rank
of the new program, a unit that pays the step, and the fuel of the next package. -/
theorem hartRank_large (B : OblIds) (m' : Prog) :
    Obl.fuels (GF := GF) B hartLarge ⊢
      |==> (Obl.fuels B (hartUnit * ⟪Prog.wellFounded_below, m'⟫) ∗ Obl.fuels B 1 ∗
        Obl.fuels B (1 * ▽)) := by
  unfold Obl.fuels
  refine (BigSepS.bigSepS_mono_of_forall fun k => ?_).trans
    ((BigSepS.bigSepS_bupd _ _).trans
      (BIUpdate.mono (BigSepS.bigSepS_sep.1.trans (sep_mono_right BigSepS.bigSepS_sep.1))))
  iintro ⟨%ℓ, H⟩
  icases (Obl.fuel_add k ℓ (hartUnit * ℵ) hartUnit).1 $$ H with ⟨H, H₁⟩
  imod Obl.fuel_mono k ℓ (μ₁ := hartUnit * ⟪Prog.wellFounded_below, m'⟫) (by
    rw [Measure.rep_mul, Measure.rep_mul]
    exact Ordinals.Ordinal.jmul_le_jmul Ordinals.Ordinal.le_rfl
      (Ordinals.Ordinal.le_of_lt (Measure.rep_large_lt ℓ Prog.wellFounded_below m'))) $$ H with H
  icases (Obl.fuel_add k ℓ 1 (1 * ▽)).1 $$ H₁ with ⟨H₁, H₂⟩
  imodintro
  isplitl [H]
  · iexists ℓ
    iexact H
  isplitl [H₁]
  · iexists ℓ
    iexact H₁
  · iexists ℓ
    iexact H₂

/-- A hart's step from `m` to `m'` at its rank: below `m`, the rank pays it; otherwise
`hartLarge` of each obligation of the bill does.  Either way the step frees a unit of each
obligation, which pays it, and the fuel of the next package. -/
theorem hartRank_step {B : OblIds} {m m' : Prog} :
    Obl.fuels (GF := GF) B (hartUnit * ⟪Prog.wellFounded_below, m⟫) ⊢
      (⌜Prog.Below m' m⌝ ∨ Obl.fuels B hartLarge) ==∗
      Obl.fuels B (hartUnit * ⟪Prog.wellFounded_below, m'⟫) ∗ Obl.fuels B 1 ∗
        Obl.fuels B (1 * ▽) := by
  iintro HF Hp
  icases Hp with (%hb | Hl)
  · iapply hartRank_below B hb $$ HF
  · iapply hartRank_large B m' $$ Hl

/-- A new obligation's `hartUnit` joins the fairness part: a unit to the reserve, and the fuel of
one unit per credit to the package, or to the fuel of the next one. -/
theorem hartFair_insert (j : ThreadId) (B : OblIds) (k : OblId) (ℓ : Layer) :
    hartFair (GF := GF) j B ⊢ Obl.fuel k ℓ hartUnit ==∗ hartFair j (B.insert k) := by
  unfold hartFair hartWit
  iintro ⟨%e, Hc, Hr, Hw⟩ Hk
  icases (Obl.fuel_add k ℓ 1 (1 * ▽)).1 $$ Hk with ⟨H₁, H₂⟩
  ihave Hr := Obl.fuels_insert B k ℓ 1 $$ H₁ Hr
  icases Hw with (⟨%kw, %α, %P, #Hw, HF, %hP⟩ | Hf)
  · imod Fair.fuels_add kw α P k ℓ 1 $$ HF H₂ with HF
    imodintro
    iexists e
    iframe Hc Hr
    ileft
    iexists kw, α, _
    iframe Hw HF
    ipureintro
    exact covers_insert hP k ℓ fun k' hk' => mem_oblIds_insert hk'
  · imodintro
    iexists e
    iframe Hc Hr
    iright
    iapply Obl.fuels_insert B k ℓ _ $$ H₂ Hf

/-- An obligation leaves the fairness part. -/
theorem hartFair_erase (j : ThreadId) (B : OblIds) (k : OblId) :
    hartFair (GF := GF) j B ⊢ hartFair j (B.erase k) := by
  unfold hartFair hartWit
  iintro ⟨%e, Hc, Hr, Hw⟩
  iexists e
  iframe Hc
  isplitl [Hr]
  · iapply Obl.fuels_erase $$ Hr
  icases Hw with (⟨%kw, %α, %P, #Hw, HF, %hP⟩ | Hf)
  · ileft
    iexists kw, α, P
    iframe Hw HF
    ipureintro
    exact covers_subset hP fun k' hk' => (Std.ExtTreeSet.mem_erase.mp hk').2
  · iright
    iapply Obl.fuels_erase $$ Hf

/-- The fairness part at the empty bill, from the count. -/
theorem hartFair_empty (j : ThreadId) (e : Nat) :
    Fair.count (GF := GF) (.progress j) e ⊢ hartFair j ∅ := by
  unfold hartFair
  iintro Hc
  iexists e
  iframe Hc
  isplitr
  · iapply Obl.fuels_empty
  iright
  iapply Obl.fuels_empty

/-- A hart's step hands in the counts of every assumption it owns: those of its weakest
precondition, and the count of `progress i` from its entry. -/
theorem countsOn_merge_hart (i : ThreadId) (c : Idx → Nat) (e : Nat) :
    Fair.count (GF := GF) (.progress i) e ∗ Fair.countsOn (ThOwns i) c ⊢
      Fair.countsOn (fun f : Idx => f.owner = i)
        (fun f => if f = .progress i then e else c f) :=
  Fair.countsOn_insert (S := fun f : Idx => f.owner = i) rfl (by simp)
    (fun g hg => by simp [hg])

/-- After the step, the counts come back apart, with the grants `d` of the step added. -/
theorem countsOn_split_hart (i : ThreadId) (c d : Idx → Nat) (e : Nat) :
    Fair.countsOn (GF := GF) (fun f : Idx => f.owner = i)
        (fun f => (if f = .progress i then e else c f) + d f) ⊢
      Fair.count (.progress i) (e + d (.progress i)) ∗
        Fair.countsOn (ThOwns i) (fun f => c f + d f) := by
  refine (Fair.countsOn_take (S := fun f : Idx => f.owner = i) (f := .progress i) rfl).1.trans
    (sep_mono (BiEntails.of_eq (by simp)).1 (Fair.countsOn_congr (fun _ => Iff.rfl) ?_).1)
  intro g hg
  simp [hg.2]

/-- A step that grants `progress i` nothing leaves its count. -/
theorem count_grants_zero {i : ThreadId} {e : Nat} {d : Idx → Nat} (h : d (.progress i) = 0) :
    Fair.count (GF := GF) (.progress i) (e + d (.progress i)) ⊢ Fair.count (.progress i) e := by
  rw [h, Nat.add_zero]

/-- The count out of the fairness part. -/
theorem hartFair_count (j : ThreadId) (B : OblIds) :
    hartFair (GF := GF) j B ⊢ ∃ e, Fair.count (.progress j) e := by
  unfold hartFair
  iintro ⟨%e, Hc, -, -⟩
  iexists e
  iexact Hc

end HartFair

section LedgerEntry

variable {GF : BundledGFunctors} [ModelGS Idx GF] [ToyGS GF]

/-- The entry of thread `j`, running `e`, in the ledger, at the bill `B`.  A hart at the program
`m` holds the bill, fuel of each obligation of the bill at the rank of `m` scaled by `hartUnit`,
and the fairness part `hartFair`; the device at `d` holds the bill and fuel at the rank of `d`.
The power thread's bill is empty, and its entry holds the other half of its record, so that no
thread holds one. -/
def ledgerEntry (j : ThreadId) (e : Expr) (B : OblIds) : IProp GF :=
  match e with
  | .power => iprop(thCarriers j ∅ ∗ billIs j B)
  | .hart _ _ m => iprop(thCarriers j B ∗ Obl.fuels B (hartUnit * ⟪Prog.wellFounded_below, m⟫) ∗
      hartFair j B)
  | .dev _ d => iprop(thCarriers j B ∗ Obl.fuels B ⟪DevProg.wellFounded_below, d⟫)

theorem ledgerEntry_power (j : ThreadId) (B : OblIds) :
    ledgerEntry (GF := GF) j .power B = iprop(thCarriers j ∅ ∗ billIs j B) := rfl

theorem ledgerEntry_hart (j : ThreadId) (g : Nat) (h : HartId) (m : Prog) (B : OblIds) :
    ledgerEntry (GF := GF) j (.hart g h m) B =
      iprop(thCarriers j B ∗ Obl.fuels B (hartUnit * ⟪Prog.wellFounded_below, m⟫) ∗
        hartFair j B) := rfl

theorem ledgerEntry_dev (j : ThreadId) (g : Nat) (d : DevProg) (B : OblIds) :
    ledgerEntry (GF := GF) j (.dev g d) B =
      iprop(thCarriers j B ∗ Obl.fuels B ⟪DevProg.wellFounded_below, d⟫) := rfl

/-- An entry other than the power thread's at the empty bill is the empty bill and, for a hart,
the count of `progress j`. -/
theorem ledgerEntry_empty (j : ThreadId) (e : Expr) (he : e ≠ .power) (n : Nat) :
    thCarriers j ∅ ∗ Fair.count (.progress j) n ⊢@{IProp GF} ledgerEntry j e ∅ := by
  cases e with
  | power => exact absurd rfl he
  | hart g h m =>
    rw [ledgerEntry_hart]
    iintro ⟨H, Hc⟩
    iframe H
    isplitr
    · iapply Obl.fuels_empty
    iapply hartFair_empty $$ Hc
  | dev g d =>
    rw [ledgerEntry_dev]
    iintro ⟨H, -⟩
    iframe H
    iapply Obl.fuels_empty

/-- The device's entry at the empty bill is the empty bill. -/
theorem ledgerEntry_dev_empty (j : ThreadId) (g : Nat) (d : DevProg) :
    thCarriers j ∅ ⊢@{IProp GF} ledgerEntry j (.dev g d) ∅ := by
  rw [ledgerEntry_dev]
  iintro H
  iframe H
  iapply Obl.fuels_empty

/-- The count of `progress j` out of a hart's entry, for an entry at the empty bill after its era
is over. -/
theorem ledgerEntry_hart_count (j : ThreadId) (g : Nat) (h : HartId) (m : Prog) (B : OblIds) :
    ledgerEntry (GF := GF) j (.hart g h m) B ⊢
      thCarriers j B ∗ ∃ n, Fair.count (.progress j) n := by
  rw [ledgerEntry_hart]
  iintro ⟨HB, -, Hf⟩
  iframe HB
  iapply hartFair_count $$ Hf

/-- The bill of a thread other than the power thread comes out of its entry.  It goes back with a
new obligation `k` and `hartLarge` of `k`, which gives the fuel of `k` at the rank of the thread's
program and, for a hart, its fairness part's share. -/
theorem ledgerEntry_insert {j : ThreadId} {e : Expr} {B : OblIds} (he : e ≠ .power) :
    ledgerEntry (GF := GF) j e B ⊢ thCarriers j B ∗
      ∀ k ℓ, thCarriers j (B.insert k) -∗ Obl.fuel k ℓ hartLarge ==∗
        ledgerEntry j e (B.insert k) := by
  cases e with
  | power => exact absurd rfl he
  | hart g h m =>
    simp only [ledgerEntry_hart]
    iintro ⟨HB, HF, Hf⟩
    iframe HB
    iintro %k %ℓ HB Hk
    icases (Obl.fuel_add k ℓ (hartUnit * ℵ) hartUnit).1 $$ Hk with ⟨Hk, Hu⟩
    imod Obl.fuel_mono k ℓ (μ₁ := hartUnit * ⟪Prog.wellFounded_below, m⟫) (by
      rw [Measure.rep_mul, Measure.rep_mul]
      exact Ordinals.Ordinal.jmul_le_jmul Ordinals.Ordinal.le_rfl
        (Ordinals.Ordinal.le_of_lt (Measure.rep_large_lt ℓ Prog.wellFounded_below m))) $$ Hk
      with Hk
    imod hartFair_insert j B k ℓ $$ Hf Hu with Hf
    imodintro
    iframe HB Hf
    iapply Obl.fuels_insert B k ℓ $$ Hk HF
  | dev g d =>
    simp only [ledgerEntry_dev]
    iintro ⟨HB, HF⟩
    iframe HB
    iintro %k %ℓ HB Hk
    icases (Obl.fuel_add k ℓ (hartUnit * ℵ) hartUnit).1 $$ Hk with ⟨Hk, -⟩
    imod Obl.fuel_mono k ℓ (μ₁ := ℵ) (rep_large_le_rep_hartUnit_mul_large ℓ) $$ Hk with Hk
    imod Obl.fuel_large k ℓ DevProg.wellFounded_below d $$ Hk with ⟨Hk, -⟩
    imodintro
    iframe HB
    iapply Obl.fuels_insert B k ℓ $$ Hk HF

/-- The bill of a thread other than the power thread comes out of its entry, and goes back without
the obligation `k`. -/
theorem ledgerEntry_erase {j : ThreadId} {e : Expr} {B : OblIds} (he : e ≠ .power) (k : OblId) :
    ledgerEntry (GF := GF) j e B ⊢ thCarriers j B ∗
      (thCarriers j (B.erase k) -∗ ledgerEntry j e (B.erase k)) := by
  cases e with
  | power => exact absurd rfl he
  | hart g h m =>
    simp only [ledgerEntry_hart]
    iintro ⟨HB, HF, Hf⟩
    iframe HB
    iintro HB
    iframe HB
    isplitl [HF]
    · iapply Obl.fuels_erase $$ HF
    · iapply hartFair_erase $$ Hf
  | dev g d =>
    simp only [ledgerEntry_dev]
    iintro ⟨HB, HF⟩
    iframe HB
    iintro HB
    iframe HB
    iapply Obl.fuels_erase $$ HF

/-- A device's step from `d` to `d'` is paid by the entry when `d'` is below `d`, and otherwise
by a large unit of each obligation of the bill. -/
theorem ledgerEntry_dev_step {j : ThreadId} {g : Nat} {d d' : DevProg} {B : OblIds} :
    ledgerEntry (GF := GF) j (.dev g d) B ⊢ (⌜DevProg.Below d' d⌝ ∨ Obl.fuels B ℵ) ==∗
      thCarriers j B ∗ Obl.fuels B 1 ∗ (thCarriers j B -∗ ledgerEntry j (.dev g d') B) := by
  rw [ledgerEntry_dev, ledgerEntry_dev]
  iintro ⟨HB, HF⟩ Hp
  icases Hp with (%hb | Hl)
  · imod Obl.fuels_embed B DevProg.wellFounded_below hb $$ HF with ⟨HF, H₁⟩
    imodintro
    iframe HB H₁
    iintro HB
    iframe HB HF
  · imod Obl.fuels_large B DevProg.wellFounded_below d' $$ Hl with ⟨HF', H₁⟩
    imodintro
    iframe HB H₁
    iintro HB
    iframe HB HF'

end LedgerEntry

section Ledger

variable {GF : BundledGFunctors} [ModelGS Idx GF] [ToyGS GF]

/-- The assumptions whose counts the weakest precondition of thread `j`, running `e`, holds:
`ThOwns j` for a hart, whose entry holds the count of `progress j`, and all those `j` owns
otherwise. -/
def WpOwns (j : ThreadId) : Expr → Idx → Prop
  | .hart _ _ _ => ThOwns j
  | _ => fun f => f.owner = j

open Iris.Std in
/-- The ledger of a pool: the records of the bills, none yet for the threads not yet forked; for
every thread, half of the record of its bill and its entry at that bill; and the counts of the
threads not yet forked. -/
def ledger (tp : ThreadPool Expr) : IProp GF :=
  iprop((∃ M : ThreadMap BillRecord, billsAuth M ∗
      ⌜∀ j, tp.length ≤ j → PartialMap.get? M j = none⌝) ∗
    ([∗list] j ↦ e ∈ tp, ∃ B, billIs j B ∗ ledgerEntry j e B) ∗
    Fair.countsOn (fun f : Idx => tp.length ≤ f.owner) fun _ => 0)

/-! ### The ledger -/

open Iris.Std in
/-- A thread whose half of the record of its bill is at hand runs in the pool, and is not the power
thread. -/
theorem ledger_lookup {tp : ThreadPool Expr} {j : ThreadId} {B : OblIds} :
    ledger (GF := GF) tp ⊢ billIs j B -∗ ⌜∃ e, tp[j]? = some e ∧ e ≠ .power⌝ := by
  unfold ledger billsAuth
  iintro ⟨⟨%M, Ha, %hM⟩, Hl, -⟩ Hb
  ihave %hj := ghost_map_lookup $$ Ha [Hb]
  · unfold billIs
    iexact Hb
  have hlt : j < tp.length := by
    refine Nat.lt_of_not_le fun hle => ?_
    rw [hM j hle] at hj
    simp at hj
  obtain ⟨e, he⟩ : ∃ e, tp[j]? = some e := ⟨_, List.getElem?_eq_getElem hlt⟩
  icases (BigSepL.bigSepL_lookup_acc he).mp $$ Hl with ⟨⟨%B₀, Hb₀, He⟩, -⟩
  cases e with
  | power =>
    rw [ledgerEntry_power]
    icases He with ⟨-, Hb₁⟩
    iexfalso
    iapply billIs_three j B₀ B $$ Hb₀ Hb₁ Hb
  | hart g h m =>
    ipureintro
    exact ⟨_, he, nofun⟩
  | dev g d =>
    ipureintro
    exact ⟨_, he, nofun⟩

open Iris.Std in
/-- With the thread's half of the record of its bill `B`, the entry of a thread of the pool at `B`
comes out of the ledger; it goes back after a step of the thread that forks nothing, at any bill,
and the thread gets the half of the record at that bill. -/
theorem ledger_acc {tp : ThreadPool Expr} {i : ThreadId} {e : Expr} {B : OblIds}
    (hi : tp[i]? = some e) :
    ledger (GF := GF) tp ⊢ billIs i B -∗ ledgerEntry i e B ∗
      ∀ e' B', ledgerEntry i e' B' ==∗ ledger (tp.set i e') ∗ billIs i B' := by
  have hlt : i < tp.length := (List.getElem?_eq_some_iff.1 hi).1
  unfold ledger
  iintro ⟨⟨%M, Ha, %hM⟩, Hl, Hc⟩ Hb
  icases (BigSepL.bigSepL_lookup_acc hi).mp $$ Hl with ⟨⟨%B₀, Hb₀, He⟩, Hl⟩
  ihave %h := billIs_agree _ _ _ $$ Hb Hb₀
  subst h
  iframe He
  iintro %e' %B' He
  imod billIs_update _ _ _ _ B' $$ Ha Hb Hb₀ with ⟨Ha, Hb, Hb₀⟩
  imodintro
  iframe Hb
  rw [List.length_set]
  iframe Hc
  isplitl [Ha]
  · iexists _
    iframe Ha
    ipureintro
    intro j hj
    rw [get?_insert_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hj))]
    exact hM j hj
  · iapply Hl
    iexists B'
    iframe Hb₀ He

/-- The power thread's empty bill comes out of the ledger, and goes back after its step. -/
theorem ledger_acc_power {tp : ThreadPool Expr} {i : ThreadId} (hi : tp[i]? = some .power) :
    ledger (GF := GF) tp ⊢ thCarriers i ∅ ∗ (thCarriers i ∅ -∗ ledger (tp.set i .power)) := by
  unfold ledger
  iintro ⟨HM, Hl, Hc⟩
  icases (BigSepL.bigSepL_lookup_acc hi).mp $$ Hl with ⟨⟨%B₀, Hb₀, He⟩, Hl⟩
  rw [ledgerEntry_power]
  icases He with ⟨He, Hb₁⟩
  iframe He
  iintro He
  rw [List.length_set]
  iframe HM Hc
  iapply Hl
  iexists B₀
  rw [ledgerEntry_power]
  iframe Hb₀ He Hb₁

/-- A forked thread's entry at the empty bill, from its empty bill and its counts at zero: a
hart's entry takes the count of `progress j`, and the thread keeps the counts of `WpOwns j e`. -/
theorem ledgerEntry_fork (j : ThreadId) (e : Expr) (he : e ≠ .power) :
    thCarriers j ∅ ∗ Fair.countsOn (fun f : Idx => f.owner = j) (fun _ => 0) ⊢@{IProp GF}
      ledgerEntry j e ∅ ∗ Fair.countsOn (WpOwns j e) (fun _ => 0) := by
  cases e with
  | power => exact absurd rfl he
  | hart g h m =>
    change _ ⊢ _ ∗ Fair.countsOn (ThOwns j) (fun _ => 0)
    iintro ⟨HG, Hc⟩
    icases (Fair.countsOn_take (S := fun f : Idx => f.owner = j) (f := .progress j) rfl).1 $$ Hc
      with ⟨Hp, Hc⟩
    iframe Hc
    iapply ledgerEntry_empty j (.hart g h m) nofun 0
    iframe HG Hp
  | dev g d =>
    change _ ⊢ _ ∗ Fair.countsOn (fun f : Idx => f.owner = j) (fun _ => 0)
    iintro ⟨HG, Hc⟩
    iframe Hc
    iapply ledgerEntry_dev_empty $$ HG

open Iris.Std in
/-- A forked thread's empty bill makes its entry, with a new record of its bill at the empty bill.
Its counts, at zero, come out of the counts of the threads not yet forked: a hart's entry takes
the count of its `progress`, and the thread, not the power thread, gets the counts of
`WpOwns tp.length e` and the other half of the record. -/
theorem ledger_snoc (tp : ThreadPool Expr) (e : Expr) (he : e ≠ .power) :
    ledger (GF := GF) tp ∗ thCarriers tp.length ∅ ⊢ |==>
      (ledger (tp ++ [e]) ∗ Fair.countsOn (WpOwns tp.length e) (fun _ => 0) ∗
        billIs tp.length ∅) := by
  unfold ledger
  iintro ⟨⟨⟨%M, Ha, %hM⟩, Hl, Hc⟩, HG⟩
  imod billIs_alloc M tp.length ∅ (hM _ (Nat.le_refl _)) $$ Ha with ⟨Ha, Hb, Hb'⟩
  icases (Fair.countsOn_le_owner Idx.owner tp.length fun _ => 0).1 $$ Hc with ⟨Hc₀, Hc⟩
  icases ledgerEntry_fork tp.length e he $$ [HG Hc₀] with ⟨He, Hc₀⟩
  · iframe HG Hc₀
  imodintro
  rw [List.length_append, List.length_singleton]
  iframe Hc Hc₀ Hb'
  isplitl [Ha]
  · iexists _
    iframe Ha
    ipureintro
    intro j hj
    rw [get?_insert_ne (show tp.length ≠ j by omega)]
    exact hM j (by omega)
  iapply BigSepL.bigSepL_snoc.mpr
  iframe Hl
  iexists ∅
  iframe Hb He

/-- The forked threads' empty bills make their entries, with new records of their bills at the
empty bill.  Their counts, at zero, come out of the counts of the threads not yet forked; each
forked thread, none of them the power thread, gets the counts of `WpOwns` (a hart's entry holds
the count of its `progress`) and the other half of its record. -/
theorem ledger_append (tp efs : ThreadPool Expr) (he : ∀ e ∈ efs, e ≠ .power) :
    ledger (GF := GF) tp ∗ ([∗list] j ∈ List.range efs.length, thCarriers (tp.length + j) ∅) ⊢
      |==> (ledger (tp ++ efs) ∗ [∗list] j ↦ e ∈ efs,
        Fair.countsOn (WpOwns (tp.length + j) e) (fun _ => 0) ∗ billIs (tp.length + j) ∅) := by
  induction efs generalizing tp with
  | nil =>
    rw [List.append_nil, List.length_nil, List.range_zero]
    iintro ⟨Hl, -⟩
    imodintro
    iframe Hl
    iapply BigSepL.bigSepL_nil.mpr
    iempintro
  | cons e efs ih =>
    rw [List.length_cons, List.range_succ_eq_map,
      show tp ++ e :: efs = (tp ++ [e]) ++ efs by simp]
    iintro ⟨Hl, Hs⟩
    icases BigSepL.bigSepL_cons.mp $$ Hs with ⟨HG, Hs⟩
    imod ledger_snoc tp e (he e List.mem_cons_self) $$ [Hl HG] with ⟨Hl, Hc₀, Hb₀⟩
    · iframe Hl
      rw [Nat.add_zero]
      iexact HG
    imod ih _ (fun e' he' => he e' (List.mem_cons_of_mem e he')) $$ [Hl Hs] with ⟨Hl, Hcs⟩
    · iframe Hl
      rw [List.length_append, List.length_singleton]
      iapply BigSepL.bigSepL_mono_of_forall _ $$ [Hs]
      · intro _ j
        rw [Nat.add_assoc, Nat.add_comm 1 j]
      · iapply (BiEntails.of_eq (BigSepL.bigSepL_map Nat.succ)).mp $$ Hs
    imodintro
    iframe Hl
    iapply BigSepL.bigSepL_cons.mpr
    rw [Nat.add_zero]
    iframe Hc₀ Hb₀
    rw [List.length_append, List.length_singleton]
    iapply BigSepL.bigSepL_mono_of_forall _ $$ Hcs
    intro j _
    rw [Nat.add_assoc, Nat.add_comm 1 j]

end Ledger

section Interp

variable {GF : BundledGFunctors} [ModelGS Idx GF] [ToyGS GF]

/-- The certificate of era `g`: its names are `γs`. -/
def isEra (g : Nat) (γs : EraNames) : IProp GF := eraName g γs

instance isEra_persistent (g : Nat) (γs : EraNames) : Persistent (isEra (GF := GF) g γs) := by
  unfold isEra
  infer_instance

/-- The state interpretation: the pure facts, the mirrors, the ledger and the mirror of the halted
harts. -/
instance instStateInterp : StateInterp Expr State Event GF :=
  ⟨fun σ es tp => iprop(⌜StateOk σ es tp⌝ ∗ stateMirrors σ es ∗ ledger tp ∗ haltedMirror tp)⟩

/-- The program logic of the toy: forked threads have the postcondition `True`. -/
instance instLantanaGS [TemporalGS Expr State Event GF] : LantanaGS Expr State Event Val GF where
  toTemporalGS := inferInstance
  toStateInterp := instStateInterp
  forkPost _ _ := iprop(True)

theorem stateInterp_eq [TemporalGS Expr State Event GF] (σ : State) (es : List Event)
    (tp : ThreadPool Expr) :
    stateInterp (GF := GF) σ es tp =
      iprop(⌜StateOk σ es tp⌝ ∗ stateMirrors σ es ∗ ledger tp ∗ haltedMirror tp) :=
  rfl

/-- A record of a halted hart holds in the pool of the state interpretation. -/
theorem hartHalted_lookup [TemporalGS Expr State Event GF] {σ : State} {es : List Event}
    {tp : ThreadPool Expr} {j : ThreadId} {g : Nat} {h : HartId} :
    stateInterp (GF := GF) σ es tp ⊢ hartHalted j g h -∗
      ⌜tp[j]? = some (Expr.hart g h .halt)⌝ := by
  rw [stateInterp_eq]
  iintro ⟨-, -, -, Hh⟩ #Hj
  iapply haltedMirror_lookup $$ Hh Hj

open scoped Lantana.TrSpec in
/-- A record of a halted hart guarantees that the pool runs it at `halt`. -/
theorem guar_hartHalted [TemporalGS Expr State Event GF] {j : ThreadId} {g : Nat} {h : HartId} :
    ⊢@{IProp GF} hartHalted j g h ⊨ₜ
      TrSpec.state fun _ tp => tp[j]? = some (Expr.hart g h .halt) :=
  guar_state _ _ fun _ _ _ => by
    iintro ⟨Hs, #Hj⟩
    iapply hartHalted_lookup $$ Hs Hj

end Interp

end Lantana.ToyMach

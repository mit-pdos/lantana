/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Resources
public import Lantana.ProgramLogic.OwnedActions

/-! # ToyMach: the weakest preconditions and the base lemmas

The weakest preconditions of a hart and of the device at a thread id, holding half of the record
of its bill and the counts of the assumptions that thread owns, for a hart all but its own
progress assumption, whose count its entry holds (`ThOwns`), and given the era's certificate
(`wpHartAt`, `wpDevAt`); the forms at every thread id and every counts, at the empty bill
(`wpHart`, `wpDev`); and the weakest precondition of the power thread (`wpPower`).  A step of a
thread that forks nothing and keeps the statuses, over the toy's state interpretation
(`lwp_step_gen_mupd`, with a base model update in front of the step, and `lwp_step_gen`): the
thread's entry comes out of the ledger at its bill, its counts are handed in and come back with
the grants of the step added, the step is paid and proved against the mirrors, and the entry goes
back.  The base lemmas of the harts and the device: a dead hart
(`wpHartAt_of_eraOver`, `wpHart_of_eraOver`), a live hart (`wpHartAt_lift_gen` at exact counts
and a bill, and its corollaries `wpHart_lift_gen` and `wpHart_lift`), a dead device
(`wpDevAt_of_eraOver`, `wpDev_of_eraOver`), and a live device (`wpDevAt_lift_gen`,
`wpDev_lift_gen`, `wpDev_lift`).  The power thread's are on the eras' crash registries
(`Lantana.ToyMach.EraRegistry`, `Lantana.ToyMach.EraCut`); they share two facts from here: the
power thread owns no assumption that is enabled (`power_not_enabled`), and the pieces of the
threads that a step forks (`forks_split`).

Who pays a step of a live thread.  In front of a hart's step the base lemma refreshes the
fairness part of its entry (`hartFair_refresh`): a witness of `progress i` at its count, whose
package refills the reserve at each credit.  A hart's instruction that lands below
(`Prog.Below m' m`) is paid by its entry, which holds fuel at the rank of the program; a blocked
store, which keeps the program, is paid by the entry's reserve, which the witness's credit
refills, since the blocked store is an attempt of `progress i` that the machine refuses; any other
step of a hart, a jump or a halt, is paid by `hartLarge` of each obligation of the bill, which the
caller gives, and which also refills the entry at the next program.  The device pays the same
way: its step to the pop arm, which is below the loop head (`DevProg.Below d' d`), is paid by its
entry, and any other step by a large unit of each obligation of the bill, `Obl.fuels B ℵ`.  A
dead thread pays nothing: its bill goes back empty.

The ledger's operations are model updates, which have custody of the state interpretation, for
whoever holds a thread's half of the record of its bill, at the caller's mask: an obligation made
under the thread joins its bill (`bill_obl_new`), and a discharged obligation leaves it
(`bill_erase_discharged`).  A thread changes its bill in front of its weakest precondition
(`wpHartAt_bill`, `wpDevAt_bill`).  A hart at `halt` records that it has halted
(`wpHartAt_halted`).
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode
open scoped Lantana.Measure
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (primStep)

theorem fill_eq (K : Unit) (e : Expr) : EvContext.fill K e = e := rfl

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

/-! ## The weakest preconditions -/

/-- Hart `h` of era `g` at thread `i`, holding the counts `c` of the assumptions `i` owns but its
progress assumption `progress i`, whose count its entry in the ledger holds (`ThOwns i`), and half
of the record of its bill `B`. -/
def wpHartAt (γs : EraNames) (g : Nat) (h : HartId) (i : ThreadId) (c : Idx → Nat) (B : OblIds)
    (m : Prog) : IProp GF :=
  iprop(isEra g γs -∗ Fair.countsOn (ThOwns i) c -∗ billIs i B -∗
    lWP (Expr.hart g h m) @ i; ⊤ {{ fun v : Empty => nomatch v }})

/-- The weakest precondition of hart `h` of era `g`, with the rest `m` of its program, at every
thread id and every counts, at the empty bill. -/
def wpHart (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) : IProp GF :=
  iprop(∀ i c, wpHartAt γs g h i c ∅ m)

/-- The device of era `g` at `d` and at thread `i`, holding the counts `c` of the assumptions `i`
owns and half of the record of its bill `B`. -/
def wpDevAt (γs : EraNames) (g : Nat) (i : ThreadId) (c : Idx → Nat) (B : OblIds) (d : DevProg) :
    IProp GF :=
  iprop(isEra g γs -∗ Fair.countsOn (fun f : Idx => f.owner = i) c -∗ billIs i B -∗
    lWP (Expr.dev g d) @ i; ⊤ {{ fun v : Empty => nomatch v }})

/-- The weakest precondition of the device of era `g` at `d`, at every thread id and every
counts, at the empty bill. -/
def wpDev (γs : EraNames) (g : Nat) (d : DevProg) : IProp GF :=
  iprop(∀ i c, wpDevAt γs g i c ∅ d)

/-- The weakest precondition of the power thread. -/
def wpPower (i : ThreadId) : IProp GF :=
  iprop(lWP Expr.power @ i; ⊤ {{ fun v : Empty => nomatch v }})

/-- A hart's weakest precondition at every thread id and every counts holds at any of them. -/
theorem wpHartAt_of_wpHart {γs : EraNames} {g : Nat} {h : HartId} {m : Prog} (i : ThreadId)
    (c : Idx → Nat) : wpHart γs g h m ⊢@{IProp GF} wpHartAt γs g h i c ∅ m := by
  iintro Hw
  iunfold wpHart at Hw
  iapply Hw

/-- The device's weakest precondition at every thread id and every counts holds at any of
them. -/
theorem wpDevAt_of_wpDev {γs : EraNames} {g : Nat} {d : DevProg} (i : ThreadId) (c : Idx → Nat) :
    wpDev γs g d ⊢@{IProp GF} wpDevAt γs g i c ∅ d := by
  iintro Hw
  iunfold wpDev at Hw
  iapply Hw

/-- A hart's weakest precondition at thread `j`, with the era's certificate, its counts and half
of the record of its bill, runs with any postcondition. -/
theorem wpHartAt_lwp {γs : EraNames} {g : Nat} {h : HartId} {m : Prog} {j : ThreadId}
    {c : Idx → Nat} {B : OblIds} (Φ : Val → IProp GF) :
    isEra g γs ⊢@{IProp GF} Fair.countsOn (ThOwns j) c -∗ billIs j B -∗
      wpHartAt γs g h j c B m -∗ lWP (Expr.hart g h m) @ j; ⊤ {{ Φ }} := by
  iintro #Hera Hc Hb Hw
  iunfold wpHartAt at Hw
  iapply lwp_mono (Φ := fun v : Empty => nomatch v) (fun v => nomatch v)
  iapply Hw $$ Hera Hc Hb

/-- A hart's weakest precondition depends on its counts only at the assumptions of `ThOwns i`. -/
theorem wpHartAt_congr {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {c c' : Idx → Nat}
    {B : OblIds} {m : Prog} (hc : ∀ f, ThOwns i f → c f = c' f) :
    wpHartAt γs g h i c B m ⊢@{IProp GF} wpHartAt γs g h i c' B m := by
  iintro Hw
  iunfold wpHartAt
  iintro #Hera Hc Hb
  iunfold wpHartAt at Hw
  iapply Hw $$ Hera [Hc] Hb
  iapply (Fair.countsOn_congr (fun _ => Iff.rfl) (fun f hf => (hc f hf).symm)).1 $$ Hc

/-- The device's weakest precondition at thread `j`, with the era's certificate, its counts and
half of the record of its bill, runs with any postcondition. -/
theorem wpDevAt_lwp {γs : EraNames} {g : Nat} {d : DevProg} {j : ThreadId} {c : Idx → Nat}
    {B : OblIds} (Φ : Val → IProp GF) :
    isEra g γs ⊢@{IProp GF} Fair.countsOn (fun f : Idx => f.owner = j) c -∗ billIs j B -∗
      wpDevAt γs g j c B d -∗ lWP (Expr.dev g d) @ j; ⊤ {{ Φ }} := by
  iintro #Hera Hc Hb Hw
  iunfold wpDevAt at Hw
  iapply lwp_mono (Φ := fun v : Empty => nomatch v) (fun v => nomatch v)
  iapply Hw $$ Hera Hc Hb

/-! ## A step that forks nothing and keeps the statuses -/

/-- A step of thread `i` from `e`, which forks nothing and keeps the statuses, over the toy's
state interpretation, with half of the record of its bill `B`: the caller is handed the mirrors,
the thread's entry at `B` and the step's position `n`, at which it may make a base model update;
for the step taken, it presents a bill `G` that it pays or, the thread crashed, gets back empty,
names obligation and fairness witnesses, and hands in the counts `c` of a part `S` of the
assumptions that holds every assumption `i` owns that is enabled; it gets their credits and
outcomes and the counts with the grants of the step added; after a later and with `£ 1`, it gives
back the mirrors after the step, the thread's entry at a bill `B'`, and the weakest precondition
of the next expression, given the half of the record at `B'`. -/
theorem lwp_step_gen_mupd {i : ThreadId} {e : Expr} {B : OblIds} {Φ : Val → IProp GF}
    (hkeep : KeepsCrashed (Ectx := Unit) i e)
    (hfork : ∀ σ es' e₂ σ₂ efs, primStep (e, σ) es' (e₂, σ₂, efs) → efs = []) :
    billIs i B ⊢
      (∀ (tp : ThreadPool Expr) (σ : State) (es : List Event) (n : Nat), ⌜tp[i]? = some e⌝ -∗
        ⌜StateOk σ es tp⌝ -∗ stateMirrors σ es -∗ ledgerEntry i e B ={⊤,∅}=∗ |=[n]=>m
        ∀ es' e₂ σ₂, ⌜primStep (e, σ) es' (e₂, σ₂, [])⌝ ={∅}=∗
          ∃ (G G' R : OblIds) (Rf : FairWitIds) (S : Idx → Prop) (c : Idx → Nat),
          ⌜∀ f : Idx, f.owner = i → (Idx.action f).enabled (tp, σ) → S f⌝ ∗ thCarriers i G ∗
          (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ) i ∧ G' = ∅⌝) ∗
          Wit.layers R ∗ Fair.witnesses Rf ∗ Fair.countsOn S c ∗
          (thCarriers i G' -∗ Wit.creds R -∗
            Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ) (tp.set i e₂, σ₂)) Rf -∗
            Fair.countsOn S (fun f => c f +
              (Fairness.Assumptions.move (Idx := Idx) (tp, σ) (tp.set i e₂, σ₂) f).grants) -∗
            ▷ (£ 1 ={∅,⊤}=∗ stateMirrors σ₂ (es ++ es') ∗
              ∃ B', ledgerEntry i e₂ B' ∗ (billIs i B' -∗ lWP e₂ @ i; ⊤ {{ Φ }})))) -∗
      lWP e @ i; ⊤ {{ Φ }} := by
  iintro Hb H
  iapply lwp_lift_step_or_crashed_later_owned_mupd rfl hkeep
  iintro %K %n %σ %es %tp %_ %hi Hs
  rw [fill_eq] at hi
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl, Hh⟩
  icases ledger_acc hi $$ Hl Hb with ⟨Hent, Hl⟩
  imod H $$ %tp %σ %es %n %hi %hS Hm Hent with H
  imodintro
  imod H
  imodintro
  isplitr
  · ipureintro
    exact reducible_of_viewOk hS.viewOk e
  iintro %es' %e₂ %σ₂ %efs %hstep
  obtain rfl := hfork _ _ _ _ _ hstep
  imod H $$ %es' %e₂ %σ₂ %hstep with ⟨%G, %G', %R, %Rf, %S, %c, %hSen, HG, HF, HR, HRf, Hc, H⟩
  imodintro
  iexists G, G'
  iframe HG HF
  iexists R, Rf, S, c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hSen
  iintro HG HW Hc HO -
  simp only [fill_eq, List.append_nil]
  ispecialize H $$ HG HW HO Hc
  inext
  iintro Hcr
  imod H $$ Hcr with ⟨Hm, %B', Hent, Hwp⟩
  imod Hl $$ %e₂ %B' Hent with ⟨Hl, Hb⟩
  imodintro
  rw [stateInterp_eq]
  have hH : haltedMirror (GF := GF) tp ⊢ haltedMirror (tp.set i e₂) := by
    simpa using haltedMirror_step (GF := GF) hi hstep
  isplitl [Hm Hl Hh]
  · iframe Hm Hl
    isplitr
    · ipureintro
      simpa using hS.step hi hstep
    · iapply hH $$ Hh
  isplitl [Hwp Hb]
  · iapply Hwp $$ Hb
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro

/-- A step of thread `i` from `e`, which forks nothing and keeps the statuses, over the toy's
state interpretation, with the counts `c` of the assumptions `i` owns and half of the record of
its bill `B`: the caller is handed the mirrors and the thread's entry at `B`; for the step taken,
it presents a bill `G` that it pays or, the thread crashed, gets back empty, and names obligation
and fairness witnesses; it gets their credits and outcomes and the counts with the grants of the
step added; after a later and with `£ 1`, it gives back the mirrors after the step, the thread's
entry at a bill `B'`, and the weakest precondition of the next expression, given the half of the
record at `B'`. -/
theorem lwp_step_gen {i : ThreadId} {e : Expr} {c : Idx → Nat} {B : OblIds} {Φ : Val → IProp GF}
    (hkeep : KeepsCrashed (Ectx := Unit) i e)
    (hfork : ∀ σ es' e₂ σ₂ efs, primStep (e, σ) es' (e₂, σ₂, efs) → efs = []) :
    Fair.countsOn (fun f : Idx => f.owner = i) c ⊢ billIs i B -∗
      (∀ (tp : ThreadPool Expr) (σ : State) (es : List Event), ⌜tp[i]? = some e⌝ -∗
        ⌜StateOk σ es tp⌝ -∗ stateMirrors σ es -∗ ledgerEntry i e B ={⊤,∅}=∗
        ∀ es' e₂ σ₂, ⌜primStep (e, σ) es' (e₂, σ₂, [])⌝ ={∅}=∗
          ∃ (G G' R : OblIds) (Rf : FairWitIds), thCarriers i G ∗
          (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ) i ∧ G' = ∅⌝) ∗
          Wit.layers R ∗ Fair.witnesses Rf ∗
          (thCarriers i G' -∗ Wit.creds R -∗
            Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ) (tp.set i e₂, σ₂)) Rf -∗
            Fair.countsOn (fun f : Idx => f.owner = i) (fun f => c f +
              (Fairness.Assumptions.move (Idx := Idx) (tp, σ) (tp.set i e₂, σ₂) f).grants) -∗
            ▷ (£ 1 ={∅,⊤}=∗ stateMirrors σ₂ (es ++ es') ∗
              ∃ B', ledgerEntry i e₂ B' ∗ (billIs i B' -∗ lWP e₂ @ i; ⊤ {{ Φ }})))) -∗
      lWP e @ i; ⊤ {{ Φ }} := by
  iintro Hc Hb H
  iapply lwp_step_gen_mupd hkeep hfork $$ Hb
  iintro %tp %σ %es %n %hi %hS Hm Hent
  imod H $$ %tp %σ %es %hi %hS Hm Hent with H
  imodintro
  imodintro
  iintro %es' %e₂ %σ₂ %hstep
  imod H $$ %es' %e₂ %σ₂ %hstep with ⟨%G, %G', %R, %Rf, HG, HF, HR, HRf, H⟩
  imodintro
  iexists G, G', R, Rf, (fun f : Idx => f.owner = i), c
  isplitr
  · ipureintro
    exact fun _ h _ => h
  iframe HG HF HR HRf Hc H

/-! ## A hart -/

/-- A hart's step forks nothing. -/
theorem hart_noFork {g : Nat} {h : HartId} {m : Prog} :
    ∀ σ es' e₂ σ₂ efs, primStep (Expr.hart g h m, σ) es' (e₂, σ₂, efs) → efs = [] :=
  fun _ _ _ _ _ hs => (primStep_hart_inv hs).2.1

/-- A hart that is not live owns no assumption that is enabled. -/
theorem hart_not_enabled {tp : ThreadPool Expr} {σ : State} {i : ThreadId} {g : Nat} {h : HartId}
    {m : Prog} (hi : tp[i]? = some (Expr.hart g h m)) (hl : ¬ σ.Live g) (f : Idx)
    (hf : f.owner = i) : ¬ (Idx.action f).enabled (tp, σ) :=
  fun hen => not_attempts_of_crashed (crashed_hart_iff.2 hl) f ((attempts_iff hi).2 ⟨hf, hen⟩)

/-- **A dead hart**, at exact counts and any bill: once its era is over, a hart loops for ever at
no cost, and its bill goes back empty. -/
theorem wpHartAt_of_eraOver (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) :
    eraOver g ⊢@{IProp GF} ∀ i c B, wpHartAt γs g h i c B m := by
  iintro #Ho
  unfold wpHartAt
  iloeb as IH
  iintro %i %c %B #Hera Hc Hb
  iapply lwp_step_gen_mupd (keepsCrashed_hart i g h m) hart_noFork $$ Hb
  iintro %tp %σ %es %n %hi %hS Hm Hent
  icases stateMirrors_eraOver $$ Hm Ho with ⟨%hlt, Hm⟩
  have hl : ¬ σ.Live g := fun hl => Nat.lt_irrefl g (hl.2 ▸ hlt)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  imodintro
  iintro %es' %e₂ %σ₂ %hstep
  obtain ⟨rfl, -, rfl, rfl⟩ := (primStep_hart_iff_of_not_live hl).1 hstep
  imodintro
  icases ledgerEntry_hart_count i g h m B $$ Hent with ⟨HB, %e, Hcnt⟩
  iexists B, ∅, ∅, ∅, ThOwns i, c
  iframe HB Hc
  isplitr
  · ipureintro
    exact fun f hf hen => (hart_not_enabled hi hl f hf hen).elim
  isplitr
  · iright
    ipureintro
    exact ⟨⟨_, hi, crashed_hart_iff.2 hl⟩, rfl⟩
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HG - - Hc
  inext
  iintro -
  imod Hclose
  imodintro
  rw [List.append_nil]
  iframe Hm
  iexists ∅
  isplitl [HG Hcnt]
  · iapply ledgerEntry_empty i (.hart g h m) nofun e
    iframe HG Hcnt
  iintro Hb
  iapply IH $$ %i %_ %∅ Hera Hc Hb

/-- **A dead hart**: once its era is over, a hart loops for ever at no cost. -/
theorem wpHart_of_eraOver (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) :
    eraOver g ⊢@{IProp GF} wpHart γs g h m := by
  iintro #Ho
  iunfold wpHart
  iintro %i %c
  iapply wpHartAt_of_eraOver γs g h m $$ Ho

/-- **A live hart**, at exact counts and the bill `B`: the caller is handed the era's mirrors at
the machine `σ.m` of a configuration where hart `h` of era `g` is live at position `i`.  For each
step `HartStep h m σ.m m' μ'` it says who pays: a step that lands below (`Prog.Below m' m`) and a
step of a store are the ledger's, and the caller pays any other with a large unit of each
obligation of `B`.  It names obligation and fairness witnesses, and no fairness witness at a step
that stays in place, where a blocked store's attempt of `progress i` gives its credit to the
ledger's own witness.  It gets their credits, the outcomes of the step's move `mv` and the counts
`c` with the grants of `mv` added, those of `ThOwns i`; after a later and with `£ 1`, it gives
back the mirrors at `μ'`, those counts and the weakest precondition of `m'` at them and at `B`.
In front of the step the base lemma refreshes the fairness part of the hart's entry
(`hartFair_refresh`); a hart whose era is over steps for free (`wpHartAt_of_eraOver`). -/
theorem wpHartAt_lift_gen (γs : EraNames) (g : Nat) (h : HartId) (i : ThreadId) (c : Idx → Nat)
    (B : OblIds) (m : Prog) :
    (∀ (tp : ThreadPool Expr) (σ : State), ⌜tp[i]? = some (Expr.hart g h m)⌝ -∗ ⌜σ.Live g⌝ -∗
      eraMirror γs σ.m ={⊤,∅}=∗
      ∀ m' μ', ⌜HartStep h m σ.m m' μ'⌝ ={∅}=∗
        (⌜Prog.Below m' m ∨ ∃ v k, m = .store v k⌝ ∨ Obl.fuels B hartLarge) ∗
        ∃ (R : OblIds) (Rf : FairWitIds), ⌜m' = m → Rf = ∅⌝ ∗ Wit.layers R ∗
          Fair.witnesses Rf ∗
        ∀ mv, ⌜mv = Fairness.Assumptions.move (Idx := Idx) (tp, σ)
            (tp.set i (Expr.hart g h m'), { σ with m := μ' })⌝ -∗
          Wit.creds R -∗ Fair.outcomes mv Rf -∗
          Fair.countsOn (ThOwns i) (fun f => c f + (mv f).grants) -∗
          ▷ (£ 1 ={∅,⊤}=∗ eraMirror γs μ' ∗
            Fair.countsOn (ThOwns i) (fun f => c f + (mv f).grants) ∗
            wpHartAt γs g h i (fun f => c f + (mv f).grants) B m'))
    ⊢@{IProp GF} wpHartAt γs g h i c B m := by
  iintro H
  iunfold wpHartAt
  iintro #Hera Hc Hb
  iapply lwp_step_gen_mupd (keepsCrashed_hart i g h m) hart_noFork $$ Hb
  iintro %tp %σ %es %n %hi %hS Hm Hent
  rw [ledgerEntry_hart]
  icases Hent with ⟨HB, HF, Hfair⟩
  by_cases hl : σ.Live g
  · ihave #Hn : eraName g γs $$ [Hera]
    · iunfold isEra at Hera
      iexact Hera
    icases stateMirrors_live hl $$ Hn Hm with ⟨Hμ, He, Ho, Hm⟩
    imod H $$ %tp %σ %hi %hl Hμ with H
    imodintro
    imod hartFair_refresh n i B $$ Hfair with Hfair
    imodintro
    iintro %es' %e₂ %σ₂ %hstep
    have hstep' := hstep
    obtain ⟨rfl, -, m', μ', hs, rfl, rfl⟩ := (primStep_hart_iff_of_live hl).1 hstep
    imod H $$ %m' %μ' %hs with ⟨Hpay, %R, %Rf, %hRf, HR, HRf, H⟩
    imod Hfair
    unfold hartFresh hartWit
    icases Hfair with ⟨%e, Hcnt, Hres, %kw, %α, %P, #Hw, HP, %hP⟩
    ihave Hc := countsOn_merge_hart i c e $$ [Hcnt Hc]
    · iframe Hcnt Hc
    by_cases hblk : ∃ v k, m = .store v k ∧ σ.m.Blocked h
    · obtain ⟨v, k, rfl, hb⟩ := hblk
      obtain ⟨rfl, rfl⟩ : m' = .store v k ∧ μ' = σ.m := by
        rcases HartStep.store_iff.1 hs with ⟨hb', -⟩ | ⟨-, h₁, h₂⟩
        · exact absurd hb hb'
        · exact ⟨h₁, h₂⟩
      obtain rfl := hRf rfl
      have hm := storeMoves_move hi hl hstep'
      rw [List.append_nil] at hm
      imodintro
      iexists B, B, R, {kw}, (fun f : Idx => f.owner = i), _
      isplitr
      · ipureintro
        exact fun _ h _ => h
      iframe HB HR Hc
      isplitl [Hres]
      · ileft
        iframe Hres
        ipureintro
        rfl
      isplitr
      · iapply Fair.witnesses_singleton $$ Hw
      iintro HB HW HO Hc
      generalize hmv : Fairness.Assumptions.move (Idx := Idx) (tp, σ)
        (tp.set i (Expr.hart g h (.store v k)), { σ with m := σ.m }) = mv at hm ⊢
      have hzero (f : Idx) : (mv f).grants = 0 := by
        simpa using congrFun (hm.counts_eq_of hb (fun _ => 0)) f
      icases countsOn_split_hart i c _ e $$ Hc with ⟨Hcnt, Hc⟩
      ihave Hcnt := count_grants_zero (d := fun f => (mv f).grants) (hzero _) $$ Hcnt
      have hO := Fair.outcomes_singleton (GF := GF) mv kw (.progress i) e
      rw [hm.progress_eq_drop hb] at hO
      ihave HO := hO $$ Hw HO
      icases Fair.count_outcome_drop (.progress i) e kw $$ [Hcnt HO] with ⟨Hcnt, Hcr⟩
      · iframe Hcnt HO
      ispecialize H $$ %mv %rfl HW [] Hc
      · iunfold Fair.outcomes
        iapply BigSepS.bigSepS_empty.mpr
        iempintro
      inext
      iintro Hcred
      imod H $$ Hcred with ⟨Hμ, Hc, Hwp⟩
      imod hartPackage_refill kw α P B hP $$ HP Hcr with ⟨%α₀, HP, Hres⟩
      imodintro
      rw [List.append_nil]
      isplitl [Hm Hμ He Ho]
      · iapply Hm $$ Hμ He Ho
      iexists B
      isplitl [HB HF Hcnt Hres HP]
      · rw [ledgerEntry_hart]
        iframe HB HF
        unfold hartFair hartWit
        iexists e
        iframe Hcnt Hres
        ileft
        iexists kw, α₀, P
        iframe Hw HP
        ipureintro
        exact hP
      iintro Hb
      iunfold wpHartAt at Hwp
      iapply Hwp $$ Hera Hc Hb
    · ihave Hpay : ⌜Prog.Below m' m⌝ ∨ Obl.fuels B hartLarge $$ [Hpay]
      · icases Hpay with (%hp | Hl)
        · ileft
          ipureintro
          rcases hp with hb | ⟨v, k, rfl⟩
          · exact hb
          · rcases HartStep.store_iff.1 hs with ⟨-, rfl, -⟩ | ⟨hb, -, -⟩
            · exact .store _ _
            · exact absurd ⟨v, k, rfl, hb⟩ hblk
        · iright
          iexact Hl
      imod hartRank_step (m' := m') $$ HF Hpay with ⟨HF, H₁, Hst⟩
      imodintro
      iexists B, B, R, Rf, (fun f : Idx => f.owner = i), _
      isplitr
      · ipureintro
        exact fun _ h _ => h
      iframe HB HR HRf Hc
      isplitl [H₁]
      · ileft
        iframe H₁
        ipureintro
        rfl
      iintro HB HW HO Hc
      icases countsOn_split_hart i c _ e $$ Hc with ⟨Hcnt, Hc⟩
      ispecialize H $$ %_ %rfl HW HO Hc
      inext
      iintro Hcred
      imod H $$ Hcred with ⟨Hμ, Hc, Hwp⟩
      imodintro
      rw [List.append_nil]
      isplitl [Hm Hμ He Ho]
      · iapply Hm $$ Hμ He Ho
      iexists B
      isplitl [HB HF Hcnt Hres Hst]
      · rw [ledgerEntry_hart]
        iframe HB HF
        unfold hartFair
        iexists _
        iframe Hcnt Hres
        iright
        iexact Hst
      iintro Hb
      iunfold wpHartAt at Hwp
      iapply Hwp $$ Hera Hc Hb
  · have hlt := lt_gen_of_not_live (hS.shape.gen_lt_eras_of_hart hi) hl
    icases stateMirrors_eraOver_of_lt hlt $$ Hm with ⟨Hm, #Ho⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    imodintro
    iintro %es' %e₂ %σ₂ %hstep
    obtain ⟨rfl, -, rfl, rfl⟩ := (primStep_hart_iff_of_not_live hl).1 hstep
    imodintro
    icases hartFair_count i B $$ Hfair with ⟨%e, Hcnt⟩
    iexists B, ∅, ∅, ∅, ThOwns i, c
    iframe HB Hc
    isplitr
    · ipureintro
      exact fun f hf hen => (hart_not_enabled hi hl f hf hen).elim
    isplitr
    · iright
      ipureintro
      exact ⟨⟨_, hi, crashed_hart_iff.2 hl⟩, rfl⟩
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_empty
    iintro HG - - Hc
    inext
    iintro -
    imod Hclose
    imodintro
    rw [List.append_nil]
    iframe Hm
    iexists ∅
    isplitl [HG Hcnt]
    · iapply ledgerEntry_empty i (.hart g h m) nofun e
      iframe HG Hcnt
    iintro Hb
    ihave Hw := wpHartAt_of_eraOver γs g h m $$ Ho
    ispecialize Hw $$ %i %_ %∅
    iunfold wpHartAt at Hw
    iapply Hw $$ Hera Hc Hb

/-- **A live hart**, the general form: `wpHartAt_lift_gen` at every thread id and every counts, at
the empty bill, without the counts and the payment. -/
theorem wpHart_lift_gen (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) :
    (∀ (i : ThreadId) (tp : ThreadPool Expr) (σ : State), ⌜tp[i]? = some (Expr.hart g h m)⌝ -∗
      ⌜σ.Live g⌝ -∗ eraMirror γs σ.m ={⊤,∅}=∗
      ∀ m' μ', ⌜HartStep h m σ.m m' μ'⌝ ={∅}=∗
        ∃ (R : OblIds) (Rf : FairWitIds), ⌜m' = m → Rf = ∅⌝ ∗ Wit.layers R ∗
          Fair.witnesses Rf ∗
        (Wit.creds R -∗
          Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ)
            (tp.set i (Expr.hart g h m'), { σ with m := μ' })) Rf -∗
          ▷ (£ 1 ={∅,⊤}=∗ eraMirror γs μ' ∗ wpHart γs g h m')))
    ⊢@{IProp GF} wpHart γs g h m := by
  iintro H
  iunfold wpHart
  iintro %i %c
  iapply wpHartAt_lift_gen
  iintro %tp %σ %hi %hl Hμ
  imod H $$ %i %tp %σ %hi %hl Hμ with H
  imodintro
  iintro %m' %μ' %hs
  imod H $$ %m' %μ' %hs with ⟨%R, %Rf, %hRf, HR, HRf, H⟩
  imodintro
  isplitr
  · iright
    iapply Obl.fuels_empty
  iexists R, Rf
  iframe HR HRf
  isplitr
  · ipureintro
    exact hRf
  iintro %mv %hmv HW HO Hc
  subst hmv
  ispecialize H $$ HW HO
  inext
  iintro Hcr
  imod H $$ Hcr with ⟨Hμ, Hwp⟩
  imodintro
  iframe Hμ Hc
  iapply wpHartAt_of_wpHart $$ Hwp

/-- **A live hart**, in the shape of Iris-Lean's `wp_lift_step`: the caller is handed the era's
mirrors at the machine `μ`; after a later, for every step `HartStep h m μ m' μ'`, it gets `£ 1`
and gives back the mirrors at `μ'` and `wpHart γs g h m'`. -/
theorem wpHart_lift (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) :
    (∀ μ, eraMirror γs μ ={⊤,∅}=∗
      ▷ ∀ m' μ', ⌜HartStep h m μ m' μ'⌝ -∗ £ 1 ={∅,⊤}=∗ eraMirror γs μ' ∗ wpHart γs g h m')
    ⊢@{IProp GF} wpHart γs g h m := by
  iintro H
  iapply wpHart_lift_gen
  iintro %i %tp %σ %hi %hl Hμ
  imod H $$ %σ.m Hμ with H
  imodintro
  iintro %m' %μ' %hs
  imodintro
  iexists ∅, ∅
  isplitr
  · ipureintro
    exact fun _ => rfl
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro - -
  inext
  iintro Hcr
  iapply H $$ %m' %μ' %hs Hcr

/-! ## The device -/

/-- The device's step forks nothing. -/
theorem dev_noFork {g : Nat} {d : DevProg} :
    ∀ σ es' e₂ σ₂ efs, primStep (Expr.dev g d, σ) es' (e₂, σ₂, efs) → efs = [] :=
  fun _ _ _ _ _ hs => (primStep_dev_inv hs).1

/-- **A dead device**, at exact counts and any bill: once its era is over, the device loops for
ever at no cost, and its bill goes back empty. -/
theorem wpDevAt_of_eraOver (γs : EraNames) (g : Nat) (d : DevProg) :
    eraOver g ⊢@{IProp GF} ∀ i c B, wpDevAt γs g i c B d := by
  iintro #Ho
  unfold wpDevAt
  iloeb as IH
  iintro %i %c %B #Hera Hc Hb
  iapply lwp_step_gen (keepsCrashed_dev i g d) dev_noFork $$ Hc Hb
  iintro %tp %σ %es %hi %hS Hm Hent
  icases stateMirrors_eraOver $$ Hm Ho with ⟨%hlt, Hm⟩
  have hl : ¬ σ.Live g := fun hl => Nat.lt_irrefl g (hl.2 ▸ hlt)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iintro %es' %e₂ %σ₂ %hstep
  obtain ⟨rfl, -, rfl, rfl⟩ := (primStep_dev_iff_of_not_live hl).1 hstep
  imodintro
  rw [ledgerEntry_dev]
  icases Hent with ⟨HB, -⟩
  iexists B, ∅, ∅, ∅
  iframe HB
  isplitr
  · iright
    ipureintro
    exact ⟨⟨_, hi, crashed_dev_iff.2 hl⟩, rfl⟩
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HG - - Hc
  inext
  iintro -
  imod Hclose
  imodintro
  rw [List.append_nil]
  iframe Hm
  iexists ∅
  isplitl [HG]
  · iapply ledgerEntry_dev_empty i g d $$ HG
  iintro Hb
  iapply IH $$ %i %_ %∅ Hera Hc Hb

/-- **A dead device**: once its era is over, the device loops for ever at no cost. -/
theorem wpDev_of_eraOver (γs : EraNames) (g : Nat) (d : DevProg) :
    eraOver g ⊢@{IProp GF} wpDev γs g d := by
  iintro #Ho
  iunfold wpDev
  iintro %i %c
  iapply wpDevAt_of_eraOver γs g d $$ Ho

/-- **A live device**, at exact counts and the bill `B`: as `wpHartAt_lift_gen`, and the caller is
also handed half of the events so far `es`, which parse as eras with era `g` open, and half of
the bytes the era has emitted, and gives them back with the events of the step appended; it pays
each step (`d'` is below `d`, or a large unit of each obligation of `B`). -/
theorem wpDevAt_lift_gen (γs : EraNames) (g : Nat) (i : ThreadId) (c : Idx → Nat) (B : OblIds)
    (d : DevProg) :
    (∀ (tp : ThreadPool Expr) (σ : State) (es : List Event),
      ⌜tp[i]? = some (Expr.dev g d)⌝ -∗ ⌜σ.Live g⌝ -∗ ⌜Eras es g true⌝ -∗
      eraMirror γs σ.m ∗ eventsVar es ∗ outVar γs (openBytes es) ={⊤,∅}=∗
      ∀ es' d' μ', ⌜DevStep d σ.m es' d' μ'⌝ ={∅}=∗
        (⌜DevProg.Below d' d⌝ ∨ Obl.fuels B ℵ) ∗
        ∃ (R : OblIds) (Rf : FairWitIds), Wit.layers R ∗ Fair.witnesses Rf ∗
        ∀ mv, ⌜mv = Fairness.Assumptions.move (Idx := Idx) (tp, σ)
            (tp.set i (Expr.dev g d'), { σ with m := μ' })⌝ -∗
          Wit.creds R -∗ Fair.outcomes mv Rf -∗
          Fair.countsOn (fun f : Idx => f.owner = i) (fun f => c f + (mv f).grants) -∗
          ▷ (£ 1 ={∅,⊤}=∗ eraMirror γs μ' ∗ eventsVar (es ++ es') ∗
            outVar γs (openBytes (es ++ es')) ∗
            Fair.countsOn (fun f : Idx => f.owner = i) (fun f => c f + (mv f).grants) ∗
            wpDevAt γs g i (fun f => c f + (mv f).grants) B d'))
    ⊢@{IProp GF} wpDevAt γs g i c B d := by
  iintro H
  iunfold wpDevAt
  iintro #Hera Hc Hb
  iapply lwp_step_gen (keepsCrashed_dev i g d) dev_noFork $$ Hc Hb
  iintro %tp %σ %es %hi %hS Hm Hent
  by_cases hl : σ.Live g
  · ihave #Hn : eraName g γs $$ [Hera]
    · iunfold isEra at Hera
      iexact Hera
    icases stateMirrors_live hl $$ Hn Hm with ⟨Hμ, He, Ho, Hm⟩
    have heras : Eras es g true := by
      have h := hS.eras
      rw [hl.1, hl.2] at h
      exact h
    imod H $$ %tp %σ %es %hi %hl %heras [Hμ He Ho] with H
    · iframe Hμ He Ho
    imodintro
    iintro %es' %e₂ %σ₂ %hstep
    obtain ⟨-, d', μ', hs, rfl, rfl⟩ := (primStep_dev_iff_of_live hl).1 hstep
    imod H $$ %es' %d' %μ' %hs with ⟨Hpay, %R, %Rf, HR, HRf, H⟩
    imod ledgerEntry_dev_step $$ Hent Hpay with ⟨HB, HF, Hent⟩
    imodintro
    iexists B, B, R, Rf
    iframe HB HR HRf
    isplitl [HF]
    · ileft
      iframe HF
      ipureintro
      rfl
    iintro HB HW HO Hc
    ispecialize H $$ %_ %rfl HW HO Hc
    inext
    iintro Hcr
    imod H $$ Hcr with ⟨Hμ, He, Ho, Hc, Hwp⟩
    imodintro
    isplitl [Hm Hμ He Ho]
    · iapply Hm $$ Hμ He Ho
    iexists B
    isplitl [Hent HB]
    · iapply Hent $$ HB
    iintro Hb
    iunfold wpDevAt at Hwp
    iapply Hwp $$ Hera Hc Hb
  · have hlt := lt_gen_of_not_live (hS.shape.gen_lt_eras_of_dev hi) hl
    icases stateMirrors_eraOver_of_lt hlt $$ Hm with ⟨Hm, #Ho⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    iintro %es' %e₂ %σ₂ %hstep
    obtain ⟨rfl, -, rfl, rfl⟩ := (primStep_dev_iff_of_not_live hl).1 hstep
    imodintro
    rw [ledgerEntry_dev]
    icases Hent with ⟨HB, -⟩
    iexists B, ∅, ∅, ∅
    iframe HB
    isplitr
    · iright
      ipureintro
      exact ⟨⟨_, hi, crashed_dev_iff.2 hl⟩, rfl⟩
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_empty
    iintro HG - - Hc
    inext
    iintro -
    imod Hclose
    imodintro
    rw [List.append_nil]
    iframe Hm
    iexists ∅
    isplitl [HG]
    · iapply ledgerEntry_dev_empty i g d $$ HG
    iintro Hb
    ihave Hw := wpDevAt_of_eraOver γs g d $$ Ho
    ispecialize Hw $$ %i %_ %∅
    iunfold wpDevAt at Hw
    iapply Hw $$ Hera Hc Hb

/-- **A live device**, the general form: `wpDevAt_lift_gen` at every thread id and every counts,
at the empty bill, without the counts and the payment. -/
theorem wpDev_lift_gen (γs : EraNames) (g : Nat) (d : DevProg) :
    (∀ (i : ThreadId) (tp : ThreadPool Expr) (σ : State) (es : List Event),
      ⌜tp[i]? = some (Expr.dev g d)⌝ -∗ ⌜σ.Live g⌝ -∗ ⌜Eras es g true⌝ -∗
      eraMirror γs σ.m ∗ eventsVar es ∗ outVar γs (openBytes es) ={⊤,∅}=∗
      ∀ es' d' μ', ⌜DevStep d σ.m es' d' μ'⌝ ={∅}=∗
        ∃ (R : OblIds) (Rf : FairWitIds), Wit.layers R ∗ Fair.witnesses Rf ∗
        (Wit.creds R -∗
          Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ)
            (tp.set i (Expr.dev g d'), { σ with m := μ' })) Rf -∗
          ▷ (£ 1 ={∅,⊤}=∗ eraMirror γs μ' ∗ eventsVar (es ++ es') ∗
            outVar γs (openBytes (es ++ es')) ∗ wpDev γs g d')))
    ⊢@{IProp GF} wpDev γs g d := by
  iintro H
  iunfold wpDev
  iintro %i %c
  iapply wpDevAt_lift_gen
  iintro %tp %σ %es %hi %hl %heras Hμ
  imod H $$ %i %tp %σ %es %hi %hl %heras Hμ with H
  imodintro
  iintro %es' %d' %μ' %hs
  imod H $$ %es' %d' %μ' %hs with ⟨%R, %Rf, HR, HRf, H⟩
  imodintro
  isplitr
  · iright
    iapply Obl.fuels_empty
  iexists R, Rf
  iframe HR HRf
  iintro %mv %hmv HW HO Hc
  subst hmv
  ispecialize H $$ HW HO
  inext
  iintro Hcr
  imod H $$ Hcr with ⟨Hμ, He, Ho, Hwp⟩
  imodintro
  iframe Hμ He Ho Hc
  iapply wpDevAt_of_wpDev $$ Hwp

/-- **A live device**, in the shape of Iris-Lean's `wp_lift_step`: the caller is handed the era's
mirrors at the machine `μ`, half of the events so far `es`, which parse as eras with era `g`
open, and half of the bytes the era has emitted; after a later, for every step
`DevStep d μ es' d' μ'`, it gets `£ 1` and gives back the mirrors at `μ'`, the events
`es ++ es'`, the bytes emitted since the last power event in them and `wpDev γs g d'`. -/
theorem wpDev_lift (γs : EraNames) (g : Nat) (d : DevProg) :
    (∀ μ es, ⌜Eras es g true⌝ -∗ eraMirror γs μ ∗ eventsVar es ∗ outVar γs (openBytes es)
      ={⊤,∅}=∗ ▷ ∀ es' d' μ', ⌜DevStep d μ es' d' μ'⌝ -∗ £ 1 ={∅,⊤}=∗
        eraMirror γs μ' ∗ eventsVar (es ++ es') ∗ outVar γs (openBytes (es ++ es')) ∗
          wpDev γs g d')
    ⊢@{IProp GF} wpDev γs g d := by
  iintro H
  iapply wpDev_lift_gen
  iintro %i %tp %σ %es %hi %hl %heras Hμ
  imod H $$ %σ.m %es %heras Hμ with H
  imodintro
  iintro %es' %d' %μ' %hs
  imodintro
  iexists ∅, ∅
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro - -
  inext
  iintro Hcr
  iapply H $$ %es' %d' %μ' %hs Hcr

/-! ## The ledger's operations -/

/-- **An obligation made under thread `j`**, at the layer `ℓ`, from `j`'s half of the record of its
bill and its children `K`, joins `j`'s bill; in the entry of a hart, with fuel at the rank of its
program.  `μ` is the caller's reserve. -/
theorem bill_obl_new {j : ThreadId} {B K : OblIds} {E : CoPset} (ℓ : Layer) (μ : Measure) :
    billIs j B ⊢@{IProp GF} thKids j K -∗ |={E}=>m ∃ k, ⌜k ∉ K⌝ ∗ billIs j (B.insert k) ∗
      thKids j (K.insert k) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ∗ Wit.layer k ℓ ∗ Obl.fuel k ℓ μ := by
  iintro Hb Hk
  iapply mupd_of_stateInterp
  iintro %n %σ %es %tp Hs
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl, Hh⟩
  ihave %⟨e, hj, hne⟩ := ledger_lookup $$ Hl Hb
  icases ledger_acc hj $$ Hl Hb with ⟨Hent, Hl⟩
  icases ledgerEntry_insert hne $$ Hent with ⟨HB, Hent⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hback
  imod Obl.new_mupdBase n (.thread j) K B ℓ (hartLarge + μ) $$ [] Hk HB
    with ⟨%k, %hk, Hk, HB, Hkk, Ha, Hf, Hw⟩
  · iapply Par.le_thread
  icases (Obl.fuel_add k ℓ hartLarge μ).1 $$ Hf with ⟨Hf, Hr⟩
  imodintro
  imod Hback
  imod Hent $$ %k %ℓ HB Hf with Hent
  imod Hl $$ %e %(B.insert k) Hent with ⟨Hl, Hb⟩
  imodintro
  rw [List.set_eq_of_getElem? hj]
  isplitl [Hm Hl Hh]
  · iframe Hm Hl Hh
    ipureintro
    exact hS
  iexists k
  iframe Hb Hk Hkk Ha Hw Hr
  ipureintro
  exact hk

/-- **A discharged obligation leaves the bill** of thread `j`, from `j`'s half of the record of
its bill. -/
theorem bill_erase_discharged {j : ThreadId} {B : OblIds} {k : OblId} {E : CoPset} :
    billIs j B ⊢@{IProp GF} Obl.discharged k -∗ |={E}=>m billIs j (B.erase k) := by
  iintro Hb Hd
  iapply mupd_of_stateInterp
  iintro %n %σ %es %tp Hs
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl, Hh⟩
  ihave %⟨e, hj, hne⟩ := ledger_lookup $$ Hl Hb
  icases ledger_acc hj $$ Hl Hb with ⟨Hent, Hl⟩
  icases ledgerEntry_erase hne k $$ Hent with ⟨HB, Hent⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hback
  imod Th.carriers_erase_discharged_mupdBase n j B k $$ HB Hd with HB
  imodintro
  imod Hback
  imod Hl $$ %e %(B.erase k) [Hent HB] with ⟨Hl, Hb⟩
  · iapply Hent $$ HB
  imodintro
  rw [List.set_eq_of_getElem? hj]
  iframe Hb Hm Hl Hh
  ipureintro
  exact hS

/-- **A hart changes its bill** in front of its weakest precondition, with its half of the record
of the bill, in a model update. -/
theorem wpHartAt_bill {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {c : Idx → Nat}
    {B : OblIds} {m : Prog} :
    (billIs i B -∗ |={⊤}=>m ∃ B', billIs i B' ∗ wpHartAt γs g h i c B' m) ⊢@{IProp GF}
      wpHartAt γs g h i c B m := by
  iintro H
  iunfold wpHartAt
  iintro #Hera Hc Hb
  iapply mupd_lwp
  ispecialize H $$ Hb
  iapply mupd_wand $$ [Hc] H
  iintro ⟨%B', Hb, Hwp⟩
  iunfold wpHartAt at Hwp
  iapply Hwp $$ Hera Hc Hb

/-- **The device changes its bill** in front of its weakest precondition, as `wpHartAt_bill`. -/
theorem wpDevAt_bill {γs : EraNames} {g : Nat} {i : ThreadId} {c : Idx → Nat} {B : OblIds}
    {d : DevProg} :
    (billIs i B -∗ |={⊤}=>m ∃ B', billIs i B' ∗ wpDevAt γs g i c B' d) ⊢@{IProp GF}
      wpDevAt γs g i c B d := by
  iintro H
  iunfold wpDevAt
  iintro #Hera Hc Hb
  iapply mupd_lwp
  ispecialize H $$ Hb
  iapply mupd_wand $$ [Hc] H
  iintro ⟨%B', Hb, Hwp⟩
  iunfold wpDevAt at Hwp
  iapply Hwp $$ Hera Hc Hb

/-! ## A halted hart -/

/-- **A hart at `halt` records that it has halted**, through the custody of the state
interpretation. -/
theorem wpHartAt_halted {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {c : Idx → Nat}
    {B : OblIds} :
    (hartHalted i g h -∗ wpHartAt γs g h i c B .halt) ⊢@{IProp GF} wpHartAt γs g h i c B .halt := by
  iintro H
  iunfold wpHartAt
  iintro #Hera Hc Hb
  iapply lwp_stateInterp_mupd rfl
  iintro %K %n %σ %es %tp %_ %hi Hs
  rw [fill_eq] at hi
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl, Hh⟩
  imod haltedMirror_record hi $$ Hh with ⟨Hh, #Hhalt⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hback
  imodintro
  imod Hback
  imodintro
  isplitl [Hm Hl Hh]
  · iframe Hm Hl Hh
    ipureintro
    exact hS
  ihave Hw := H $$ Hhalt
  iunfold wpHartAt at Hw
  iapply Hw $$ Hera Hc Hb

/-! ## The power thread -/

/-- The power thread owns no assumption that is enabled. -/
theorem power_not_enabled {tp : ThreadPool Expr} {σ : State} {i : ThreadId}
    (hi : tp[i]? = some .power) (f : Idx) (hf : f.owner = i) :
    ¬ (Idx.action f).enabled (tp, σ) :=
  fun hen => not_attempts_of_crashed (e₁ := .power) (σ₁ := σ) trivial f
    ((attempts_iff hi).2 ⟨hf, hen⟩)

omit [TemporalGS Expr State Event GF] [ToyGS GF] [TemporalInterp Expr State Event GF] in
/-- The pieces of the threads that a step forks: their nodes and their empty bills. -/
theorem forks_split (tc n : Nat) :
    ([∗list] j ∈ List.range n, thActive (tc + j) ∗ thKids (tc + j) ∅ ∗ thCarriers (tc + j) ∅)
      ⊢@{IProp GF} ([∗list] j ∈ List.range' tc n, thActive j ∗ thKids j ∅) ∗
        [∗list] j ∈ List.range n, thCarriers (tc + j) ∅ := by
  rw [List.range'_eq_map_range, BigSepL.bigSepL_map]
  refine (BigSepL.bigSepL_mono_of_forall fun {_ _} => sep_assoc.2).trans ?_
  exact BigSepL.bigSepL_sep_eqv.1

end Lantana.ToyMach

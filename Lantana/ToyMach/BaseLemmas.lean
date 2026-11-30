/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Resources
public import Lantana.ProgramLogic.OwnedActions

/-! # ToyMach: the weakest preconditions and the base lemmas

The weakest preconditions of a hart (`wpHart`) and of the device (`wpDev`), uniform in the thread
id and given the era's certificate, and of the power thread (`wpPower`).  A step of a thread
that forks nothing and keeps the statuses, over the toy's state interpretation (`lwp_step_gen`):
the thread's entry comes out of the ledger and goes back, and the step is proved against the
mirrors.  The five base lemmas: a dead hart (`wpHart_of_eraOver`), a live hart
(`wpHart_lift_gen`, `wpHart_lift`), a dead device (`wpDev_of_eraOver`), a live device
(`wpDev_lift_gen`, `wpDev_lift`), and the power thread (`wpPower_cut`, `wpPower_on`).
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (primStep)

theorem fill_eq (K : Unit) (e : Expr) : EvContext.fill K e = e := rfl

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

/-! ## The weakest preconditions -/

/-- The weakest precondition of hart `h` of era `g`, with the rest `m` of its program, given the
era's certificate. -/
def wpHart (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) : IProp GF :=
  iprop(∀ i : ThreadId, isEra g γs -∗
    lWP (Expr.hart g h m) @ i; ⊤ {{ fun v : Empty => nomatch v }})

/-- The weakest precondition of the device of era `g` at `d`, given the era's certificate. -/
def wpDev (γs : EraNames) (g : Nat) (d : DevProg) : IProp GF :=
  iprop(∀ i : ThreadId, isEra g γs -∗
    lWP (Expr.dev g d) @ i; ⊤ {{ fun v : Empty => nomatch v }})

/-- The weakest precondition of the power thread. -/
def wpPower (i : ThreadId) : IProp GF :=
  iprop(lWP Expr.power @ i; ⊤ {{ fun v : Empty => nomatch v }})

/-- A hart's weakest precondition, with the era's certificate, runs at any thread id and with any
postcondition. -/
theorem wpHart_lwp {γs : EraNames} {g : Nat} {h : HartId} {m : Prog} (j : ThreadId)
    (Φ : Val → IProp GF) :
    isEra g γs ⊢@{IProp GF} wpHart γs g h m -∗ lWP (Expr.hart g h m) @ j; ⊤ {{ Φ }} := by
  iintro #Hera Hw
  iunfold wpHart at Hw
  iapply lwp_mono (Φ := fun v : Empty => nomatch v) (fun v => nomatch v)
  iapply Hw $$ %j Hera

/-- The device's weakest precondition, with the era's certificate, runs at any thread id and
with any postcondition. -/
theorem wpDev_lwp {γs : EraNames} {g : Nat} {d : DevProg} (j : ThreadId) (Φ : Val → IProp GF) :
    isEra g γs ⊢@{IProp GF} wpDev γs g d -∗ lWP (Expr.dev g d) @ j; ⊤ {{ Φ }} := by
  iintro #Hera Hw
  iunfold wpDev at Hw
  iapply lwp_mono (Φ := fun v : Empty => nomatch v) (fun v => nomatch v)
  iapply Hw $$ %j Hera

/-! ## A step that forks nothing and keeps the statuses -/

/-- A step of thread `i` from `e`, which forks nothing and keeps the statuses, over the toy's
state interpretation: the caller is handed the mirrors, names obligation and fairness witnesses
for the step taken, and gets their credits and outcomes and the counts of the assumptions it
owns; after a later and with `£ 1`, it gives back the mirrors after the step, its counts and the
weakest precondition of the next expression. -/
theorem lwp_step_gen {i : ThreadId} {e : Expr} {Φ : Val → IProp GF}
    (hkeep : KeepsCrashed (Ectx := Unit) i e)
    (hfork : ∀ σ es' e₂ σ₂ efs, primStep (e, σ) es' (e₂, σ₂, efs) → efs = []) :
    (∀ (tp : ThreadPool Expr) (σ : State) (es : List Event), ⌜tp[i]? = some e⌝ -∗
      ⌜StateOk σ es tp⌝ -∗ stateMirrors σ es ={⊤,∅}=∗
      ∀ es' e₂ σ₂, ⌜primStep (e, σ) es' (e₂, σ₂, [])⌝ ={∅}=∗
        ∃ (R : OblIds) (Rf : FairWitIds), Wit.layers R ∗ Fair.witnesses Rf ∗
        ∀ c, Wit.creds R -∗
          Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ) (tp.set i e₂, σ₂)) Rf -∗
          Fair.countsOn (fun f : Idx => f.owner = i) c -∗
          ▷ (£ 1 ={∅,⊤}=∗ stateMirrors σ₂ (es ++ es') ∗
            (∃ c', Fair.countsOn (fun f : Idx => f.owner = i) c') ∗ lWP e₂ @ i; ⊤ {{ Φ }}))
    ⊢ lWP e @ i; ⊤ {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_or_crashed_later_owned rfl hkeep
  iintro %K %σ %es %tp %_ %hi Hs
  rw [fill_eq] at hi
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl⟩
  icases ledger_acc hi $$ Hl with ⟨He, Hl⟩
  iunfold ledgerEntry at He
  icases He with ⟨HG, %c, Hc⟩
  imod H $$ %tp %σ %es %hi %hS Hm with H
  imodintro
  isplitr
  · ipureintro
    exact reducible_of_viewOk hS.viewOk e
  iintro %es' %e₂ %σ₂ %efs %hstep
  obtain rfl := hfork _ _ _ _ _ hstep
  imod H $$ %es' %e₂ %σ₂ %hstep with ⟨%R, %Rf, HR, HRf, H⟩
  imodintro
  iexists ∅, ∅
  iframe HG
  isplitr
  · ileft
    isplitr
    · iapply Obl.fuels_empty
    · ipureintro
      rfl
  iexists R, Rf, (fun f : Idx => f.owner = i), c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact fun _ h _ => h
  iintro HG HW Hc HO -
  simp only [fill_eq, List.append_nil]
  ispecialize H $$ %_ HW HO Hc
  inext
  iintro Hcr
  imod H $$ Hcr with ⟨Hm, ⟨%c', Hc⟩, Hwp⟩
  imodintro
  rw [stateInterp_eq]
  iframe Hm Hwp
  isplitl [Hl HG Hc]
  · isplitr
    · ipureintro
      simpa using hS.step hi hstep
    · iapply Hl
      iunfold ledgerEntry
      iframe HG
      iexists c'
      iexact Hc
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro

/-! ## A hart -/

/-- A hart's step forks nothing. -/
theorem hart_noFork {g : Nat} {h : HartId} {m : Prog} :
    ∀ σ es' e₂ σ₂ efs, primStep (Expr.hart g h m, σ) es' (e₂, σ₂, efs) → efs = [] :=
  fun _ _ _ _ _ hs => (primStep_hart_inv hs).2.1

/-- **A dead hart**: once its era is over, a hart loops for ever at no cost. -/
theorem wpHart_of_eraOver (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) :
    eraOver g ⊢@{IProp GF} wpHart γs g h m := by
  iintro #Ho
  unfold wpHart
  iloeb as IH
  iintro %i #Hera
  iapply lwp_step_gen (keepsCrashed_hart i g h m) hart_noFork
  iintro %tp %σ %es %hi %hS Hm
  icases stateMirrors_eraOver $$ Hm Ho with ⟨%hlt, Hm⟩
  have hl : ¬ σ.Live g := fun hl => Nat.lt_irrefl g (hl.2 ▸ hlt)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iintro %es' %e₂ %σ₂ %hstep
  obtain ⟨rfl, -, rfl, rfl⟩ := (primStep_hart_iff_of_not_live hl).1 hstep
  imodintro
  iexists ∅, ∅
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro %c - - Hc
  inext
  iintro -
  imod Hclose
  imodintro
  rw [List.append_nil]
  iframe Hm
  isplitl [Hc]
  · iexists c
    iexact Hc
  · iapply IH $$ %i Hera

/-- **A live hart**, the general form: the caller is handed the era's mirrors at the machine
`σ.m` of a configuration where hart `h` of era `g` is live at position `i`; for each step
`HartStep h m σ.m m' μ'`, it names obligation and fairness witnesses, and gets their credits and
outcomes and its counts; after a later and with `£ 1`, it gives back the mirrors at `μ'`, its
counts and `wpHart γs g h m'`.  A hart whose era is over steps for free (`wpHart_of_eraOver`). -/
theorem wpHart_lift_gen (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) :
    (∀ (i : ThreadId) (tp : ThreadPool Expr) (σ : State), ⌜tp[i]? = some (Expr.hart g h m)⌝ -∗
      ⌜σ.Live g⌝ -∗ eraMirror γs σ.m ={⊤,∅}=∗
      ∀ m' μ', ⌜HartStep h m σ.m m' μ'⌝ ={∅}=∗
        ∃ (R : OblIds) (Rf : FairWitIds), Wit.layers R ∗ Fair.witnesses Rf ∗
        ∀ c, Wit.creds R -∗
          Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ)
            (tp.set i (Expr.hart g h m'), { σ with m := μ' })) Rf -∗
          Fair.countsOn (fun f : Idx => f.owner = i) c -∗
          ▷ (£ 1 ={∅,⊤}=∗ eraMirror γs μ' ∗
            (∃ c', Fair.countsOn (fun f : Idx => f.owner = i) c') ∗ wpHart γs g h m'))
    ⊢@{IProp GF} wpHart γs g h m := by
  iintro H
  unfold wpHart
  iintro %i #Hera
  iapply lwp_step_gen (keepsCrashed_hart i g h m) hart_noFork
  iintro %tp %σ %es %hi %hS Hm
  by_cases hl : σ.Live g
  · iunfold isEra at Hera
    icases Hera with ⟨#Hn, #Hinv⟩
    icases stateMirrors_live hl $$ Hn Hm with ⟨Hμ, He, Ho, Hm⟩
    imod H $$ %i %tp %σ %hi %hl Hμ with H
    imodintro
    iintro %es' %e₂ %σ₂ %hstep
    obtain ⟨rfl, -, m', μ', hs, rfl, rfl⟩ := (primStep_hart_iff_of_live hl).1 hstep
    imod H $$ %m' %μ' %hs with ⟨%R, %Rf, HR, HRf, H⟩
    imodintro
    iexists R, Rf
    iframe HR HRf
    iintro %c HW HO Hc
    ispecialize H $$ %c HW HO Hc
    inext
    iintro Hcr
    imod H $$ Hcr with ⟨Hμ, Hc, Hwp⟩
    imodintro
    rw [List.append_nil]
    iframe Hc
    isplitl [Hm Hμ He Ho]
    · iapply Hm $$ Hμ He Ho
    · iapply Hwp $$ %i
      iunfold isEra
      iframe Hn Hinv
  · have hlt := lt_gen_of_not_live (hS.shape.gen_lt_eras_of_hart hi) hl
    icases stateMirrors_eraOver_of_lt hlt $$ Hm with ⟨Hm, #Ho⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    iintro %es' %e₂ %σ₂ %hstep
    obtain ⟨rfl, -, rfl, rfl⟩ := (primStep_hart_iff_of_not_live hl).1 hstep
    imodintro
    iexists ∅, ∅
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_empty
    iintro %c - - Hc
    inext
    iintro -
    imod Hclose
    imodintro
    rw [List.append_nil]
    iframe Hm
    isplitl [Hc]
    · iexists c
      iexact Hc
    · ihave Hw := wpHart_of_eraOver γs g h m $$ Ho
      iunfold wpHart at Hw
      iapply Hw $$ %i Hera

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
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro %c - - Hc
  inext
  iintro Hcr
  imod H $$ %m' %μ' %hs Hcr with ⟨Hμ, Hwp⟩
  imodintro
  iframe Hμ Hwp
  iexists c
  iexact Hc

/-! ## The device -/

/-- The device's step forks nothing. -/
theorem dev_noFork {g : Nat} {d : DevProg} :
    ∀ σ es' e₂ σ₂ efs, primStep (Expr.dev g d, σ) es' (e₂, σ₂, efs) → efs = [] :=
  fun _ _ _ _ _ hs => (primStep_dev_inv hs).1

/-- **A dead device**: once its era is over, the device loops for ever at no cost. -/
theorem wpDev_of_eraOver (γs : EraNames) (g : Nat) (d : DevProg) :
    eraOver g ⊢@{IProp GF} wpDev γs g d := by
  iintro #Ho
  unfold wpDev
  iloeb as IH
  iintro %i #Hera
  iapply lwp_step_gen (keepsCrashed_dev i g d) dev_noFork
  iintro %tp %σ %es %hi %hS Hm
  icases stateMirrors_eraOver $$ Hm Ho with ⟨%hlt, Hm⟩
  have hl : ¬ σ.Live g := fun hl => Nat.lt_irrefl g (hl.2 ▸ hlt)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iintro %es' %e₂ %σ₂ %hstep
  obtain ⟨rfl, -, rfl, rfl⟩ := (primStep_dev_iff_of_not_live hl).1 hstep
  imodintro
  iexists ∅, ∅
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro %c - - Hc
  inext
  iintro -
  imod Hclose
  imodintro
  rw [List.append_nil]
  iframe Hm
  isplitl [Hc]
  · iexists c
    iexact Hc
  · iapply IH $$ %i Hera

/-- **A live device**, the general form: as `wpHart_lift_gen`, and the caller is also handed half
of the events so far `es`, which parse as eras with era `g` open, and half of the bytes the era
has emitted, and gives them back with the events of the step appended. -/
theorem wpDev_lift_gen (γs : EraNames) (g : Nat) (d : DevProg) :
    (∀ (i : ThreadId) (tp : ThreadPool Expr) (σ : State) (es : List Event),
      ⌜tp[i]? = some (Expr.dev g d)⌝ -∗ ⌜σ.Live g⌝ -∗ ⌜Eras es g true⌝ -∗
      eraMirror γs σ.m ∗ eventsVar es ∗ outVar γs (openBytes es) ={⊤,∅}=∗
      ∀ es' d' μ', ⌜DevStep d σ.m es' d' μ'⌝ ={∅}=∗
        ∃ (R : OblIds) (Rf : FairWitIds), Wit.layers R ∗ Fair.witnesses Rf ∗
        ∀ c, Wit.creds R -∗
          Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ)
            (tp.set i (Expr.dev g d'), { σ with m := μ' })) Rf -∗
          Fair.countsOn (fun f : Idx => f.owner = i) c -∗
          ▷ (£ 1 ={∅,⊤}=∗ eraMirror γs μ' ∗ eventsVar (es ++ es') ∗
            outVar γs (openBytes (es ++ es')) ∗
            (∃ c', Fair.countsOn (fun f : Idx => f.owner = i) c') ∗ wpDev γs g d'))
    ⊢@{IProp GF} wpDev γs g d := by
  iintro H
  unfold wpDev
  iintro %i #Hera
  iapply lwp_step_gen (keepsCrashed_dev i g d) dev_noFork
  iintro %tp %σ %es %hi %hS Hm
  by_cases hl : σ.Live g
  · iunfold isEra at Hera
    icases Hera with ⟨#Hn, #Hinv⟩
    icases stateMirrors_live hl $$ Hn Hm with ⟨Hμ, He, Ho, Hm⟩
    have heras : Eras es g true := by
      have h := hS.eras
      rw [hl.1, hl.2] at h
      exact h
    imod H $$ %i %tp %σ %es %hi %hl %heras [Hμ He Ho] with H
    · iframe Hμ He Ho
    imodintro
    iintro %es' %e₂ %σ₂ %hstep
    obtain ⟨-, d', μ', hs, rfl, rfl⟩ := (primStep_dev_iff_of_live hl).1 hstep
    imod H $$ %es' %d' %μ' %hs with ⟨%R, %Rf, HR, HRf, H⟩
    imodintro
    iexists R, Rf
    iframe HR HRf
    iintro %c HW HO Hc
    ispecialize H $$ %c HW HO Hc
    inext
    iintro Hcr
    imod H $$ Hcr with ⟨Hμ, He, Ho, Hc, Hwp⟩
    imodintro
    iframe Hc
    isplitl [Hm Hμ He Ho]
    · iapply Hm $$ Hμ He Ho
    · iapply Hwp $$ %i
      iunfold isEra
      iframe Hn Hinv
  · have hlt := lt_gen_of_not_live (hS.shape.gen_lt_eras_of_dev hi) hl
    icases stateMirrors_eraOver_of_lt hlt $$ Hm with ⟨Hm, #Ho⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    iintro %es' %e₂ %σ₂ %hstep
    obtain ⟨rfl, -, rfl, rfl⟩ := (primStep_dev_iff_of_not_live hl).1 hstep
    imodintro
    iexists ∅, ∅
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_empty
    iintro %c - - Hc
    inext
    iintro -
    imod Hclose
    imodintro
    rw [List.append_nil]
    iframe Hm
    isplitl [Hc]
    · iexists c
      iexact Hc
    · ihave Hw := wpDev_of_eraOver γs g d $$ Ho
      iunfold wpDev at Hw
      iapply Hw $$ %i Hera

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
  iintro %c - - Hc
  inext
  iintro Hcr
  imod H $$ %es' %d' %μ' %hs Hcr with ⟨Hμ, He, Ho, Hwp⟩
  imodintro
  iframe Hμ He Ho Hwp
  iexists c
  iexact Hc

/-! ## The power thread -/

theorem eraN_subset (g : Nat) : (↑(eraN.@g) : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

/-- **The power thread at a cut**: the caller is handed half of the events so far, which parse as
eras with era `g` open; after a later and with `£ 1`, it gives them back with `powerOff`
appended, and gets the power mirror at the next generation, off, and the fact that era `g` is
over.  The nodes of the era's threads come out of the era's invariant, which is closed with that
fact. -/
theorem wpPower_cut (i : ThreadId) (g : Nat) (γs : EraNames) :
    isEra g γs ⊢@{IProp GF} powerVar g true -∗
      (∀ es, ⌜Eras es g true⌝ -∗ eventsVar es ={⊤,∅}=∗
        ▷ (£ 1 ={∅,⊤}=∗ eventsVar (es ++ [.powerOff]) ∗
          (powerVar (g + 1) false -∗ eraOver g -∗ wpPower i))) -∗
      wpPower i := by
  iintro #Hera Hp H
  unfold wpPower
  iapply lwp_lift_step_gen_later_owned rfl
  iintro %K %σ %es %tp %_ %hi Hs
  rw [fill_eq] at hi
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl⟩
  icases stateMirrors_cut $$ Hp Hm with ⟨%⟨rfl, hp⟩, He, Hg, Hm⟩
  icases ledger_acc hi $$ Hl with ⟨Hent, Hl⟩
  iunfold ledgerEntry at Hent
  icases Hent with ⟨HG, %c, Hc⟩
  have heras : Eras es σ.gen true := hp ▸ hS.eras
  imod H $$ %es %heras He with H
  imodintro
  isplitr
  · ipureintro
    exact reducible_power
  iintro %es' %e₂ %σ₂ %efs %hstep
  have hstep' := hstep
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (primStep_power_iff_of_pow_eq_true hp).1 hstep
  imodintro
  iexists ∅, ∅
  iframe HG
  isplitr
  · ileft
    isplitr
    · iapply Obl.fuels_empty
    · ipureintro
      rfl
  iexists ∅, ∅, (fun f : Idx => f.owner = i), c
  iframe Hc
  isplitr
  · ipureintro
    exact fun _ h _ => h
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HG - Hc - -
  inext
  iintro Hcr
  imod H $$ Hcr with ⟨He, H⟩
  iunfold isEra at Hera
  icases Hera with ⟨-, #Hinv⟩
  iunfold eraInv at Hinv
  imod inv_acc_timeless (eraN_subset σ.gen) $$ Hinv with ⟨Hnodes, Hclose⟩
  icases Hnodes with (Hnodes | #Ho)
  · imod genAuth_update $$ Hg with ⟨Hg, #Ho⟩
    imod Hm $$ %_ He Hg with ⟨Hp, Hm⟩
    imod Hclose $$ [] with -
    · iright
      iexact Ho
    imodintro
    simp only [fill_eq, List.append_nil, List.length_nil, Nat.add_zero]
    rw [stateInterp_eq]
    isplitl [Hm Hl HG Hc]
    · isplitr
      · ipureintro
        simpa using hS.step hi hstep'
      iframe Hm
      iapply Hl
      iunfold ledgerEntry
      iframe HG
      iexists _
      iexact Hc
    isplitl [Hnodes]
    · have hφ := Shape.crashed_cut_eq hi hp hstep' hS.shape
      rw [List.append_nil] at hφ
      rw [hφ]
      iunfold eraNodes at Hnodes
      iapply (Th.nodes_list _ List.nodup_range' fun j => ?_).1 $$ Hnodes
      rw [List.mem_range'_1, hS.shape.length_of_pow_eq_true hp]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨by omega, h₁, by omega⟩, fun ⟨_, h₁, h₂⟩ => ⟨h₁, by omega⟩⟩
    · iintro -
      imodintro
      isplitl
      · iapply H $$ Hp Ho
      · iapply BigSepL.bigSepL_nil.mpr
        iempintro
  · ihave %h := genAuth_eraOver $$ Hg Ho
    exact absurd h (Nat.lt_irrefl _)

omit [TemporalGS Expr State Event GF] [ToyGS GF] [TemporalInterp Expr State Event GF] in
/-- The pieces of the threads that a step forks: their nodes and their empty bills. -/
private theorem forks_split (tc n : Nat) :
    ([∗list] j ∈ List.range n, thActive (tc + j) ∗ thKids (tc + j) ∅ ∗ thCarriers (tc + j) ∅)
      ⊢@{IProp GF} ([∗list] j ∈ List.range' tc n, thActive j ∗ thKids j ∅) ∗
        [∗list] j ∈ List.range n, thCarriers (tc + j) ∅ := by
  rw [List.range'_eq_map_range, BigSepL.bigSepL_map]
  refine (BigSepL.bigSepL_mono_of_forall fun {_ _} => sep_assoc.2).trans ?_
  exact BigSepL.bigSepL_sep_eqv.1

/-- **The power thread at a power-on**: the caller is handed half of the events so far, which
parse as `g` closed eras; after a later and with `£ 1`, still at the empty mask, it gives them
back with `powerOn` appended, and, given the certificate of era `g` with new names `γs`, the
other halves of the era's mirrors at the reset machine and of its bytes, none yet, and the power
mirror on, gives the weakest preconditions of the three forked threads and of the power thread
under a model update that restores the mask.  The ledger receives the forked threads' empty bills
and their counts; the era's invariant receives their nodes. -/
theorem wpPower_on (i : ThreadId) (g : Nat) :
    powerVar g false ⊢@{IProp GF}
      (∀ es, ⌜Eras es g false⌝ -∗ eventsVar es ={⊤,∅}=∗
        ▷ (£ 1 ={∅}=∗ eventsVar (es ++ [.powerOn]) ∗
          ∀ γs, isEra g γs -∗ eraMirror γs MState.reset -∗ outVar γs [] -∗ powerVar g true -∗
            |={∅,⊤}=>m (wpHart γs g .primary primaryProg ∗
              wpHart γs g .secondary secondaryProg ∗ wpDev γs g .top ∗ wpPower i))) -∗
      wpPower i := by
  iintro Hp H
  unfold wpPower
  iapply lwp_lift_step_gen_si_late_owned rfl
  iintro %K %σ %es %tp %_ %hi Hs
  rw [fill_eq] at hi
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl⟩
  icases stateMirrors_powerOn $$ Hp Hm with ⟨%⟨rfl, hp⟩, He, Hm⟩
  icases ledger_acc hi $$ Hl with ⟨Hent, Hl⟩
  iunfold ledgerEntry at Hent
  icases Hent with ⟨HG, %c, Hc⟩
  have heras : Eras es σ.gen false := hp ▸ hS.eras
  imod H $$ %es %heras He with H
  imodintro
  isplitr
  · ipureintro
    exact reducible_power
  iintro %es' %e₂ %σ₂ %efs %hstep
  have hstep' := hstep
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (primStep_power_iff_of_pow_eq_false hp).1 hstep
  imodintro
  iexists ∅, ∅
  iframe HG
  isplitr
  · ileft
    isplitr
    · iapply Obl.fuels_empty
    · ipureintro
      rfl
  iexists ∅, ∅, (fun f : Idx => f.owner = i), c
  iframe Hc
  isplitr
  · ipureintro
    exact fun _ h _ => h
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HG - Hc - Hforks
  iapply (alc_credits (Ordinals.Ordinal.ofNat 1)).mpr
  iapply alc_later.mpr
  iapply alc_intro
  inext
  iintro Hcr
  imod H $$ Hcr with ⟨He, H⟩
  imod Hm $$ He with ⟨%γs, #Hn, Hμ, Ho, Hp, Hm⟩
  have hlen := hS.shape.length_of_pow_eq_false hp
  icases forks_split tp.length (powerFork σ.gen).length $$ Hforks with ⟨Hnodes, HGs⟩
  imod inv_alloc (eraN.@σ.gen) ∅ iprop(eraNodes σ.gen ∨ eraOver σ.gen) $$ [Hnodes] with #Hinv
  · inext
    ileft
    iunfold eraNodes
    rw [← hlen, show (3 : Nat) = (powerFork σ.gen).length from rfl]
    iexact Hnodes
  ihave #Hera : isEra σ.gen γs $$ []
  · iunfold isEra
    iunfold eraInv
    iframe Hn Hinv
  ispecialize H $$ %γs Hera Hμ Ho Hp
  imodintro
  simp only [fill_eq]
  rw [stateInterp_eq]
  isplitl [Hm Hl HG Hc HGs]
  · isplitr
    · ipureintro
      exact hS.step hi hstep'
    iframe Hm
    iapply ledger_append
    rw [List.length_set]
    iframe HGs
    iapply Hl
    iunfold ledgerEntry
    iframe HG
    iexists _
    iexact Hc
  · iapply mupd_intro
    iapply Th.nodes_unchanged _ (Shape.crashed_powerOn_eq hi hp hstep' hS.shape)
    iapply mupd_wand $$ [] H
    iintro ⟨Hw₁, Hw₂, Hd, Hw⟩
    iframe Hw
    simp only [powerFork]
    iapply BigSepL.bigSepL_cons.mpr
    isplitl [Hw₁]
    · iapply wpHart_lwp $$ Hera Hw₁
    iapply BigSepL.bigSepL_cons.mpr
    isplitl [Hw₂]
    · iapply wpHart_lwp $$ Hera Hw₂
    iapply BigSepL.bigSepL_cons.mpr
    isplitl [Hd]
    · iapply wpDev_lwp $$ Hera Hd
    iapply BigSepL.bigSepL_nil.mpr
    iempintro

/-- `wpPower_on` with a fancy update in place of the model update that restores the mask. -/
theorem wpPower_on_fupd (i : ThreadId) (g : Nat) :
    powerVar g false ⊢@{IProp GF}
      (∀ es, ⌜Eras es g false⌝ -∗ eventsVar es ={⊤,∅}=∗
        ▷ (£ 1 ={∅}=∗ eventsVar (es ++ [.powerOn]) ∗
          ∀ γs, isEra g γs -∗ eraMirror γs MState.reset -∗ outVar γs [] -∗ powerVar g true
            ={∅,⊤}=∗ wpHart γs g .primary primaryProg ∗
              wpHart γs g .secondary secondaryProg ∗ wpDev γs g .top ∗ wpPower i)) -∗
      wpPower i := by
  iintro Hp H
  iapply wpPower_on $$ Hp
  iintro %es %heras He
  imod H $$ %es %heras He with H
  imodintro
  inext
  iintro Hcr
  imod H $$ Hcr with ⟨He, H⟩
  imodintro
  iframe He
  iintro %γs #Hera Hμ Ho Hp
  iapply fupd_mupd
  iapply H $$ %γs Hera Hμ Ho Hp

end Lantana.ToyMach

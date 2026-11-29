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
def wpPower (i : ThreadId) : IProp GF := iprop(lWP Expr.power @ i; ⊤ {{ fun v : Empty => nomatch v }})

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
    icases stateMirrors_live hl $$ Hn Hm with ⟨Hμ, He, Hm⟩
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
    isplitl [Hm Hμ He]
    · iapply Hm $$ Hμ He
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

end Lantana.ToyMach

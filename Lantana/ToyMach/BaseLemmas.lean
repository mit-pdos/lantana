/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Resources
public import Lantana.ProgramLogic.OwnedActions

/-! # ToyMach: the weakest preconditions and the base lemmas

The weakest preconditions of a hart and of the device at a thread id, holding the counts of the
assumptions that thread owns and half of the record of its bill, and given the era's certificate
(`wpHartAt`, `wpDevAt`); the forms at every thread id and every counts, at the empty bill
(`wpHart`, `wpDev`); and the weakest precondition of the power thread (`wpPower`).  A step of a
thread that forks nothing and keeps the statuses, over the toy's state interpretation
(`lwp_step_gen`): the thread's entry comes out of the ledger at its bill, its counts are handed
in and come back with the grants of the step added, the step is paid and proved against the
mirrors, and the entry goes back.  The five base lemmas: a dead hart (`wpHartAt_of_eraOver`,
`wpHart_of_eraOver`), a live hart (`wpHartAt_lift_gen` at exact counts and a bill, and its
corollaries `wpHart_lift_gen` and `wpHart_lift`), a dead device (`wpDevAt_of_eraOver`,
`wpDev_of_eraOver`), a live device (`wpDevAt_lift_gen`, `wpDev_lift_gen`, `wpDev_lift`), and the
power thread (`wpPower_cut`, and `wpPower_on_at` with its corollaries `wpPower_on` and
`wpPower_on_fupd`).

Who pays a step of a live thread.  A hart's instruction that lands below (`Prog.Below m' m`) is
paid by its entry, which holds fuel at the rank of the program; any other step of a hart, a jump,
a blocked store or a halt, is paid by a large unit of each obligation of the bill, which the caller
gives, `Obl.fuels B ℵ`, and which also refills the entry at the next program.  A step of the device
is paid by one unit of each obligation, `Obl.fuels B 1`.  A dead thread pays nothing: its bill
goes back empty.

The ledger's operations, through the custody of the state interpretation: an obligation made
under the thread joins its bill (`wpHartAt_obl_new`, `wpDevAt_obl_new`), with a second mask so
that an invariant that supplied the thread's children stays open; a discharged obligation leaves
it (`wpHartAt_erase_discharged`, `wpDevAt_erase_discharged`).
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

/-- Hart `h` of era `g` at thread `i`, holding the counts `c` of the assumptions `i` owns and half
of the record of its bill `B`. -/
def wpHartAt (γs : EraNames) (g : Nat) (h : HartId) (i : ThreadId) (c : Idx → Nat) (B : OblIds)
    (m : Prog) : IProp GF :=
  iprop(isEra g γs -∗ Fair.countsOn (fun f : Idx => f.owner = i) c -∗ billIs i B -∗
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
    isEra g γs ⊢@{IProp GF} Fair.countsOn (fun f : Idx => f.owner = j) c -∗ billIs j B -∗
      wpHartAt γs g h j c B m -∗ lWP (Expr.hart g h m) @ j; ⊤ {{ Φ }} := by
  iintro #Hera Hc Hb Hw
  iunfold wpHartAt at Hw
  iapply lwp_mono (Φ := fun v : Empty => nomatch v) (fun v => nomatch v)
  iapply Hw $$ Hera Hc Hb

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
  iapply lwp_lift_step_or_crashed_later_owned rfl hkeep
  iintro %K %σ %es %tp %_ %hi Hs
  rw [fill_eq] at hi
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl⟩
  icases ledger_acc hi $$ Hl Hb with ⟨Hent, Hl⟩
  imod H $$ %tp %σ %es %hi %hS Hm Hent with H
  imodintro
  isplitr
  · ipureintro
    exact reducible_of_viewOk hS.viewOk e
  iintro %es' %e₂ %σ₂ %efs %hstep
  obtain rfl := hfork _ _ _ _ _ hstep
  imod H $$ %es' %e₂ %σ₂ %hstep with ⟨%G, %G', %R, %Rf, HG, HF, HR, HRf, H⟩
  imodintro
  iexists G, G'
  iframe HG HF
  iexists R, Rf, (fun f : Idx => f.owner = i), c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact fun _ h _ => h
  iintro HG HW Hc HO -
  simp only [fill_eq, List.append_nil]
  ispecialize H $$ HG HW HO Hc
  inext
  iintro Hcr
  imod H $$ Hcr with ⟨Hm, %B', Hent, Hwp⟩
  imod Hl $$ %e₂ %B' Hent with ⟨Hl, Hb⟩
  imodintro
  rw [stateInterp_eq]
  isplitl [Hm Hl]
  · iframe Hm Hl
    ipureintro
    simpa using hS.step hi hstep
  isplitl [Hwp Hb]
  · iapply Hwp $$ Hb
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro

/-! ## A hart -/

/-- A hart's step forks nothing. -/
theorem hart_noFork {g : Nat} {h : HartId} {m : Prog} :
    ∀ σ es' e₂ σ₂ efs, primStep (Expr.hart g h m, σ) es' (e₂, σ₂, efs) → efs = [] :=
  fun _ _ _ _ _ hs => (primStep_hart_inv hs).2.1

/-- **A dead hart**, at exact counts and any bill: once its era is over, a hart loops for ever at
no cost, and its bill goes back empty. -/
theorem wpHartAt_of_eraOver (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) :
    eraOver g ⊢@{IProp GF} ∀ i c B, wpHartAt γs g h i c B m := by
  iintro #Ho
  unfold wpHartAt
  iloeb as IH
  iintro %i %c %B #Hera Hc Hb
  iapply lwp_step_gen (keepsCrashed_hart i g h m) hart_noFork $$ Hc Hb
  iintro %tp %σ %es %hi %hS Hm Hent
  icases stateMirrors_eraOver $$ Hm Ho with ⟨%hlt, Hm⟩
  have hl : ¬ σ.Live g := fun hl => Nat.lt_irrefl g (hl.2 ▸ hlt)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iintro %es' %e₂ %σ₂ %hstep
  obtain ⟨rfl, -, rfl, rfl⟩ := (primStep_hart_iff_of_not_live hl).1 hstep
  imodintro
  rw [ledgerEntry_hart]
  icases Hent with ⟨HB, -⟩
  iexists B, ∅, ∅, ∅
  iframe HB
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
  isplitl [HG]
  · iapply ledgerEntry_empty $$ HG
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
the machine `σ.m` of a configuration where hart `h` of era `g` is live at position `i`; for each
step `HartStep h m σ.m m' μ'`, it pays (`m'` is below `m`, or a large unit of each obligation of
`B`), names obligation and fairness witnesses, and gets their credits, the outcomes of the step's
move `mv` and the counts `c` with the grants of `mv` added; after a later and with `£ 1`, it gives
back the mirrors at `μ'`, those counts and the weakest precondition of `m'` at them and at `B`.
A hart whose era is over steps for free (`wpHartAt_of_eraOver`). -/
theorem wpHartAt_lift_gen (γs : EraNames) (g : Nat) (h : HartId) (i : ThreadId) (c : Idx → Nat)
    (B : OblIds) (m : Prog) :
    (∀ (tp : ThreadPool Expr) (σ : State), ⌜tp[i]? = some (Expr.hart g h m)⌝ -∗ ⌜σ.Live g⌝ -∗
      eraMirror γs σ.m ={⊤,∅}=∗
      ∀ m' μ', ⌜HartStep h m σ.m m' μ'⌝ ={∅}=∗
        (⌜Prog.Below m' m⌝ ∨ Obl.fuels B ℵ) ∗
        ∃ (R : OblIds) (Rf : FairWitIds), Wit.layers R ∗ Fair.witnesses Rf ∗
        ∀ mv, ⌜mv = Fairness.Assumptions.move (Idx := Idx) (tp, σ)
            (tp.set i (Expr.hart g h m'), { σ with m := μ' })⌝ -∗
          Wit.creds R -∗ Fair.outcomes mv Rf -∗
          Fair.countsOn (fun f : Idx => f.owner = i) (fun f => c f + (mv f).grants) -∗
          ▷ (£ 1 ={∅,⊤}=∗ eraMirror γs μ' ∗
            Fair.countsOn (fun f : Idx => f.owner = i) (fun f => c f + (mv f).grants) ∗
            wpHartAt γs g h i (fun f => c f + (mv f).grants) B m'))
    ⊢@{IProp GF} wpHartAt γs g h i c B m := by
  iintro H
  iunfold wpHartAt
  iintro #Hera Hc Hb
  iapply lwp_step_gen (keepsCrashed_hart i g h m) hart_noFork $$ Hc Hb
  iintro %tp %σ %es %hi %hS Hm Hent
  by_cases hl : σ.Live g
  · iunfold isEra at Hera
    icases Hera with ⟨#Hn, #Hinv⟩
    icases stateMirrors_live hl $$ Hn Hm with ⟨Hμ, He, Ho, Hm⟩
    imod H $$ %tp %σ %hi %hl Hμ with H
    imodintro
    iintro %es' %e₂ %σ₂ %hstep
    obtain ⟨rfl, -, m', μ', hs, rfl, rfl⟩ := (primStep_hart_iff_of_live hl).1 hstep
    imod H $$ %m' %μ' %hs with ⟨Hpay, %R, %Rf, HR, HRf, H⟩
    imod ledgerEntry_hart_step $$ Hent Hpay with ⟨HB, HF, Hent⟩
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
    imod H $$ Hcr with ⟨Hμ, Hc, Hwp⟩
    imodintro
    rw [List.append_nil]
    isplitl [Hm Hμ He Ho]
    · iapply Hm $$ Hμ He Ho
    iexists B
    isplitl [Hent HB]
    · iapply Hent $$ HB
    iintro Hb
    iunfold wpHartAt at Hwp
    iapply Hwp $$ [] Hc Hb
    iunfold isEra
    iframe Hn Hinv
  · have hlt := lt_gen_of_not_live (hS.shape.gen_lt_eras_of_hart hi) hl
    icases stateMirrors_eraOver_of_lt hlt $$ Hm with ⟨Hm, #Ho⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    iintro %es' %e₂ %σ₂ %hstep
    obtain ⟨rfl, -, rfl, rfl⟩ := (primStep_hart_iff_of_not_live hl).1 hstep
    imodintro
    rw [ledgerEntry_hart]
    icases Hent with ⟨HB, -⟩
    iexists B, ∅, ∅, ∅
    iframe HB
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
    isplitl [HG]
    · iapply ledgerEntry_empty $$ HG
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
        ∃ (R : OblIds) (Rf : FairWitIds), Wit.layers R ∗ Fair.witnesses Rf ∗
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
  imod H $$ %m' %μ' %hs with ⟨%R, %Rf, HR, HRf, H⟩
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
  iexists B, ∅, ∅, ∅
  iframe Hent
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
  · iapply ledgerEntry_empty $$ HG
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
the bytes the era has emitted, and gives them back with the events of the step appended; every
step is paid by one unit of each obligation of `B`. -/
theorem wpDevAt_lift_gen (γs : EraNames) (g : Nat) (i : ThreadId) (c : Idx → Nat) (B : OblIds)
    (d : DevProg) :
    (∀ (tp : ThreadPool Expr) (σ : State) (es : List Event),
      ⌜tp[i]? = some (Expr.dev g d)⌝ -∗ ⌜σ.Live g⌝ -∗ ⌜Eras es g true⌝ -∗
      eraMirror γs σ.m ∗ eventsVar es ∗ outVar γs (openBytes es) ={⊤,∅}=∗
      ∀ es' d' μ', ⌜DevStep d σ.m es' d' μ'⌝ ={∅}=∗
        Obl.fuels B 1 ∗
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
  rw [ledgerEntry_dev]
  by_cases hl : σ.Live g
  · iunfold isEra at Hera
    icases Hera with ⟨#Hn, #Hinv⟩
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
    imod H $$ %es' %d' %μ' %hs with ⟨HF, %R, %Rf, HR, HRf, H⟩
    imodintro
    iexists B, B, R, Rf
    iframe Hent HR HRf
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
    rw [ledgerEntry_dev]
    iframe HB
    iintro Hb
    iunfold wpDevAt at Hwp
    iapply Hwp $$ [] Hc Hb
    iunfold isEra
    iframe Hn Hinv
  · have hlt := lt_gen_of_not_live (hS.shape.gen_lt_eras_of_dev hi) hl
    icases stateMirrors_eraOver_of_lt hlt $$ Hm with ⟨Hm, #Ho⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    iintro %es' %e₂ %σ₂ %hstep
    obtain ⟨rfl, -, rfl, rfl⟩ := (primStep_dev_iff_of_not_live hl).1 hstep
    imodintro
    iexists B, ∅, ∅, ∅
    iframe Hent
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
    · iapply ledgerEntry_empty $$ HG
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
  · iapply Obl.fuels_empty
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

/-- The pool at position `i` is unchanged by setting `i` to its own entry. -/
theorem set_eq_of_getElem? {tp : ThreadPool Expr} {i : ThreadId} {e : Expr}
    (hi : tp[i]? = some e) : tp.set i e = tp := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  exact List.set_getElem_self hlt

/-- **An obligation made under a hart**: the caller supplies the hart's children `K` under an
update that may open invariants down to `E`; the obligation `k`, new, below the hart at the layer
`ℓ`, joins the hart's bill, with fuel at the rank of the program in the hart's entry; the
continuation gets the children with `k`, the empty children of `k`, its assignment, its
witness, the reserve `Obl.fuel k ℓ μ`, and owes the weakest precondition at the bill with `k`,
under a model update that restores the mask. -/
theorem wpHartAt_obl_new {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {c : Idx → Nat}
    {B : OblIds} {m : Prog} {E : CoPset} (ℓ : Layer) (μ : Measure) :
    (|={⊤,E}=> ∃ K, thKids i K ∗
      ∀ k, ⌜k ∉ K⌝ -∗ thKids i (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k ℓ -∗ Obl.fuel k ℓ μ -∗ |={E,⊤}=>m wpHartAt γs g h i c (B.insert k) m)
    ⊢@{IProp GF} wpHartAt γs g h i c B m := by
  iintro H
  iunfold wpHartAt
  iintro #Hera Hc Hb
  iapply lwp_stateInterp_mupd_gen (E' := E) rfl
  iintro %K' %n %σ %es %tp %_ %hi Hs
  rw [fill_eq] at hi
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl⟩
  icases ledger_acc hi $$ Hl Hb with ⟨Hent, Hl⟩
  rw [ledgerEntry_hart]
  icases Hent with ⟨HB, HF⟩
  imod H with ⟨%K, Hk, H⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hback
  imod Obl.new_mupdBase n (.thread i) K B ℓ (⟪Prog.wellFounded_below, m⟫ + μ) $$ [] Hk HB
    with ⟨%k, %hk, Hk, HB, Hkk, Ha, Hf, Hw⟩
  · iapply Par.le_thread
  icases (Obl.fuel_add k ℓ _ μ).1 $$ Hf with ⟨Hf, Hr⟩
  imodintro
  imod Hback
  imod Hl $$ %(Expr.hart g h m) %(B.insert k) [HB HF Hf] with ⟨Hl, Hb⟩
  · rw [ledgerEntry_hart]
    iframe HB
    iapply Obl.fuels_insert B k ℓ $$ Hf HF
  imodintro
  rw [set_eq_of_getElem? hi]
  isplitl [Hm Hl]
  · iframe Hm Hl
    ipureintro
    exact hS
  ispecialize H $$ %k %hk Hk Hkk Ha Hw Hr
  iapply mupd_wand $$ [Hc Hb] H
  iintro Hwp
  iunfold wpHartAt at Hwp
  iapply Hwp $$ Hera Hc Hb

/-- **An obligation made under the device**: as `wpHartAt_obl_new`; the device's entry holds no
fuel. -/
theorem wpDevAt_obl_new {γs : EraNames} {g : Nat} {i : ThreadId} {c : Idx → Nat} {B : OblIds}
    {d : DevProg} {E : CoPset} (ℓ : Layer) (μ : Measure) :
    (|={⊤,E}=> ∃ K, thKids i K ∗
      ∀ k, ⌜k ∉ K⌝ -∗ thKids i (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k ℓ -∗ Obl.fuel k ℓ μ -∗ |={E,⊤}=>m wpDevAt γs g i c (B.insert k) d)
    ⊢@{IProp GF} wpDevAt γs g i c B d := by
  iintro H
  iunfold wpDevAt
  iintro #Hera Hc Hb
  iapply lwp_stateInterp_mupd_gen (E' := E) rfl
  iintro %K' %n %σ %es %tp %_ %hi Hs
  rw [fill_eq] at hi
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl⟩
  icases ledger_acc hi $$ Hl Hb with ⟨HB, Hl⟩
  rw [ledgerEntry_dev]
  imod H with ⟨%K, Hk, H⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hback
  imod Obl.new_mupdBase n (.thread i) K B ℓ μ $$ [] Hk HB
    with ⟨%k, %hk, Hk, HB, Hkk, Ha, Hr, Hw⟩
  · iapply Par.le_thread
  imodintro
  imod Hback
  imod Hl $$ %(Expr.dev g d) %(B.insert k) [HB] with ⟨Hl, Hb⟩
  · rw [ledgerEntry_dev]
    iexact HB
  imodintro
  rw [set_eq_of_getElem? hi]
  isplitl [Hm Hl]
  · iframe Hm Hl
    ipureintro
    exact hS
  ispecialize H $$ %k %hk Hk Hkk Ha Hw Hr
  iapply mupd_wand $$ [Hc Hb] H
  iintro Hwp
  iunfold wpDevAt at Hwp
  iapply Hwp $$ Hera Hc Hb

/-- **A discharged obligation leaves a hart's bill**, and its fuel leaves the hart's entry. -/
theorem wpHartAt_erase_discharged {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId}
    {c : Idx → Nat} {B : OblIds} {m : Prog} {k : OblId} :
    Obl.discharged k ⊢@{IProp GF} wpHartAt γs g h i c (B.erase k) m -∗ wpHartAt γs g h i c B m := by
  iintro #Hd H
  iunfold wpHartAt
  iintro #Hera Hc Hb
  iapply lwp_stateInterp_mupd rfl
  iintro %K' %n %σ %es %tp %_ %hi Hs
  rw [fill_eq] at hi
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl⟩
  icases ledger_acc hi $$ Hl Hb with ⟨Hent, Hl⟩
  rw [ledgerEntry_hart]
  icases Hent with ⟨HB, HF⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hback
  imod Th.carriers_erase_discharged_mupdBase n i B k $$ HB Hd with HB
  imodintro
  imod Hback
  imod Hl $$ %(Expr.hart g h m) %(B.erase k) [HB HF] with ⟨Hl, Hb⟩
  · rw [ledgerEntry_hart]
    iframe HB
    iapply Obl.fuels_erase $$ HF
  imodintro
  rw [set_eq_of_getElem? hi]
  isplitl [Hm Hl]
  · iframe Hm Hl
    ipureintro
    exact hS
  iunfold wpHartAt at H
  iapply H $$ Hera Hc Hb

/-- **A discharged obligation leaves the device's bill.** -/
theorem wpDevAt_erase_discharged {γs : EraNames} {g : Nat} {i : ThreadId} {c : Idx → Nat}
    {B : OblIds} {d : DevProg} {k : OblId} :
    Obl.discharged k ⊢@{IProp GF} wpDevAt γs g i c (B.erase k) d -∗ wpDevAt γs g i c B d := by
  iintro #Hd H
  iunfold wpDevAt
  iintro #Hera Hc Hb
  iapply lwp_stateInterp_mupd rfl
  iintro %K' %n %σ %es %tp %_ %hi Hs
  rw [fill_eq] at hi
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl⟩
  icases ledger_acc hi $$ Hl Hb with ⟨HB, Hl⟩
  rw [ledgerEntry_dev]
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hback
  imod Th.carriers_erase_discharged_mupdBase n i B k $$ HB Hd with HB
  imodintro
  imod Hback
  imod Hl $$ %(Expr.dev g d) %(B.erase k) [HB] with ⟨Hl, Hb⟩
  · rw [ledgerEntry_dev]
    iexact HB
  imodintro
  rw [set_eq_of_getElem? hi]
  isplitl [Hm Hl]
  · iframe Hm Hl
    ipureintro
    exact hS
  iunfold wpDevAt at H
  iapply H $$ Hera Hc Hb

/-! ## The power thread -/

theorem eraN_subset (g : Nat) : (↑(eraN.@g) : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

/-- The power thread owns no assumption that is enabled. -/
theorem power_not_enabled {tp : ThreadPool Expr} {σ : State} {i : ThreadId}
    (hi : tp[i]? = some .power) (f : Idx) (hf : f.owner = i) :
    ¬ (Idx.action f).enabled (tp, σ) :=
  fun hen => not_attempts_of_crashed (e₁ := .power) (σ₁ := σ) trivial f
    ((attempts_iff hi).2 ⟨hf, hen⟩)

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
  icases ledger_acc_power hi $$ Hl with ⟨HG, Hl⟩
  have heras : Eras es σ.gen true := hp ▸ hS.eras
  imod H $$ %es %heras He with H
  imodintro
  isplitr
  · ipureintro
    exact reducible_power
  iintro %es' %e₂ %σ₂ %efs %hstep
  have hstep' := hstep
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (primStep_power_iff_of_pow_eq_true hp).1 hstep
  imod Fair.countsOn_false (GF := GF) (fun _ : Idx => 0) with Hc
  imodintro
  iexists ∅, ∅
  iframe HG
  isplitr
  · ileft
    isplitr
    · iapply Obl.fuels_empty
    · ipureintro
      rfl
  iexists ∅, ∅, (fun _ : Idx => False), (fun _ => 0)
  iframe Hc
  isplitr
  · ipureintro
    exact fun f hf hen => power_not_enabled hi f hf hen
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HG - - - -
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
    isplitl [Hm Hl HG]
    · isplitr
      · ipureintro
        simpa using hS.step hi hstep'
      iframe Hm
      iapply Hl $$ HG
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

/-- **The power thread at a power-on**, with the forked threads at exact counts: the caller is
handed half of the events so far, which parse as `g` closed eras; after a later and with `£ 1`,
still at the empty mask, it gives them back with `powerOn` appended, and, given the certificate
of era `g` with new names `γs`, the other halves of the era's mirrors at the reset machine and of
its bytes, none yet, and the power mirror on, gives the weakest preconditions of the three forked
threads at any thread id, at the counts zero and at the empty bill, and of the power thread,
under a model update that restores the mask.  The ledger receives the forked threads' empty
bills and makes new records of them, half of each for the thread, and their counts come out of
it; the era's invariant receives their nodes. -/
theorem wpPower_on_at (i : ThreadId) (g : Nat) :
    powerVar g false ⊢@{IProp GF}
      (∀ es, ⌜Eras es g false⌝ -∗ eventsVar es ={⊤,∅}=∗
        ▷ (£ 1 ={∅}=∗ eventsVar (es ++ [.powerOn]) ∗
          ∀ γs, isEra g γs -∗ eraMirror γs MState.reset -∗ outVar γs [] -∗ powerVar g true -∗
            |={∅,⊤}=>m ((∀ j, wpHartAt γs g .primary j (fun _ => 0) ∅ primaryProg) ∗
              (∀ j, wpHartAt γs g .secondary j (fun _ => 0) ∅ secondaryProg) ∗
              (∀ j, wpDevAt γs g j (fun _ => 0) ∅ .top) ∗ wpPower i))) -∗
      wpPower i := by
  iintro Hp H
  unfold wpPower
  iapply lwp_lift_step_gen_si_late_owned rfl
  iintro %K %σ %es %tp %_ %hi Hs
  rw [fill_eq] at hi
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl⟩
  icases stateMirrors_powerOn $$ Hp Hm with ⟨%⟨rfl, hp⟩, He, Hm⟩
  icases ledger_acc_power hi $$ Hl with ⟨HG, Hl⟩
  have heras : Eras es σ.gen false := hp ▸ hS.eras
  imod H $$ %es %heras He with H
  imodintro
  isplitr
  · ipureintro
    exact reducible_power
  iintro %es' %e₂ %σ₂ %efs %hstep
  have hstep' := hstep
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (primStep_power_iff_of_pow_eq_false hp).1 hstep
  imod Fair.countsOn_false (GF := GF) (fun _ : Idx => 0) with Hc
  imodintro
  iexists ∅, ∅
  iframe HG
  isplitr
  · ileft
    isplitr
    · iapply Obl.fuels_empty
    · ipureintro
      rfl
  iexists ∅, ∅, (fun _ : Idx => False), (fun _ => 0)
  iframe Hc
  isplitr
  · ipureintro
    exact fun f hf hen => power_not_enabled hi f hf hen
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HG - - - Hforks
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
  have hla := ledger_append (GF := GF) (tp.set i Expr.power) (powerFork σ.gen)
  rw [List.length_set] at hla
  imod hla $$ [Hl HG HGs] with ⟨Hl, Hcs⟩
  · iframe HGs
    iapply Hl $$ HG
  imodintro
  simp only [fill_eq]
  rw [stateInterp_eq]
  isplitl [Hm Hl]
  · isplitr
    · ipureintro
      exact hS.step hi hstep'
    iframe Hm Hl
  · iapply mupd_intro
    iapply Th.nodes_unchanged _ (Shape.crashed_powerOn_eq hi hp hstep' hS.shape)
    iapply mupd_wand $$ [Hcs] H
    iintro ⟨Hw₁, Hw₂, Hd, Hw⟩
    iframe Hw
    rw [show List.range (powerFork σ.gen).length = [0, 1, 2] from rfl]
    icases BigSepL.bigSepL_cons.mp $$ Hcs with ⟨⟨Hc₁, Hb₁⟩, Hcs⟩
    icases BigSepL.bigSepL_cons.mp $$ Hcs with ⟨⟨Hc₂, Hb₂⟩, Hcs⟩
    icases BigSepL.bigSepL_cons.mp $$ Hcs with ⟨⟨Hc₃, Hb₃⟩, -⟩
    simp only [powerFork]
    iapply BigSepL.bigSepL_cons.mpr
    isplitl [Hw₁ Hc₁ Hb₁]
    · iapply wpHartAt_lwp $$ Hera Hc₁ Hb₁
      iapply Hw₁
    iapply BigSepL.bigSepL_cons.mpr
    isplitl [Hw₂ Hc₂ Hb₂]
    · iapply wpHartAt_lwp $$ Hera Hc₂ Hb₂
      iapply Hw₂
    iapply BigSepL.bigSepL_cons.mpr
    isplitl [Hd Hc₃ Hb₃]
    · iapply wpDevAt_lwp $$ Hera Hc₃ Hb₃
      iapply Hd
    iapply BigSepL.bigSepL_nil.mpr
    iempintro

/-- **The power thread at a power-on**: `wpPower_on_at` with the forked threads' weakest
preconditions at every thread id and every counts. -/
theorem wpPower_on (i : ThreadId) (g : Nat) :
    powerVar g false ⊢@{IProp GF}
      (∀ es, ⌜Eras es g false⌝ -∗ eventsVar es ={⊤,∅}=∗
        ▷ (£ 1 ={∅}=∗ eventsVar (es ++ [.powerOn]) ∗
          ∀ γs, isEra g γs -∗ eraMirror γs MState.reset -∗ outVar γs [] -∗ powerVar g true -∗
            |={∅,⊤}=>m (wpHart γs g .primary primaryProg ∗
              wpHart γs g .secondary secondaryProg ∗ wpDev γs g .top ∗ wpPower i))) -∗
      wpPower i := by
  iintro Hp H
  iapply wpPower_on_at $$ Hp
  iintro %es %heras He
  imod H $$ %es %heras He with H
  imodintro
  inext
  iintro Hcr
  imod H $$ Hcr with ⟨He, H⟩
  imodintro
  iframe He
  iintro %γs #Hera Hμ Ho Hp
  ispecialize H $$ %γs Hera Hμ Ho Hp
  iapply mupd_wand $$ [] H
  iintro ⟨Hw₁, Hw₂, Hd, Hw⟩
  iframe Hw
  isplitl [Hw₁]
  · iintro %j
    iapply wpHartAt_of_wpHart $$ Hw₁
  isplitl [Hw₂]
  · iintro %j
    iapply wpHartAt_of_wpHart $$ Hw₂
  · iintro %j
    iapply wpDevAt_of_wpDev $$ Hd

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

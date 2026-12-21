/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Ledger
public import Lantana.ProgramLogic.WeakestPre.OwnedActions
public import Lantana.ProofMode.Cofix

/-! # ToyMach: the weakest preconditions and the base lemmas

The weakest precondition of a thread at a thread id (`wpThreadAt`), over `glwp β d J rh gh` at
every bound, decoder, call specification and hypotheses: with the names of its era, the counts
of the assumptions it owns and half of the record of its bill, it runs for ever. A hart's and
the device's are its instances, `wpThread` holds it at every thread id and counts, and the power
thread has its own. A step over the toy's state interpretation gives the base lemmas of a live
and of a dead hart or device; coinduction is over a family of weakest preconditions.
See `docs/toymach.md`, §3.2 and §6.

## Main statements
`wpThreadAt`, `wpThread`, `wpHartAt`, `wpHart`, `wpDevAt`, `wpDev`, `wpPower`,
`wpThread_coind`, `wpThreadAt_coind`, `glwp_ledger_step_mupd`, `glwp_ledger_step`,
`wpHartAt_of_eraOver`, `wpHartAt_lift_moves`, `wpHart_lift`, `wpDevAt_of_eraOver`,
`wpDevAt_lift_moves`, `wpDev_lift`, `billIs_insert_new`, `billIs_erase_discharged`,
`wpThreadAt_bill`, `wpHartAt_halted` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana.Model (mupdBase)
open Ordinals (Ordinal)
open scoped Lantana.Measure
open Iris.ProgramLogic.PrimStep (primStep)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [Model.ModelIn Idx B]
  [ToyIn B] [TraceIn Expr State Event B] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val} {rh gh : LConf B GF Expr Val → iProp B GF}

/-! ## The weakest preconditions -/

/-- Thread `i` at `e` in era `g`, holding the counts `c` of the assumptions of `own` and half of
the record of its bill `D`: with the names of the era, it runs for ever. -/
def wpThreadAt (β : Bound Ordinal.{2}) (d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (γs : EraNames) (g : Nat) (own : Idx → Prop) (i : ThreadId)
    (c : Idx → Nat) (D : OblIds) (e : Expr) (rh : LConf B GF Expr Val → iProp B GF := noHyp)
    (gh : LConf B GF Expr Val → iProp B GF := noHyp) : iProp B GF :=
  iprop(eraName g γs -∗ Fair.countsOn own c -∗ billIs i D -∗ glwp β d J rh gh i ⊤ e Empty.elim)

/-- `wpThreadAt` at every thread id `i` and every counts of `own i`, at the empty bill. -/
def wpThread (β : Bound Ordinal.{2}) (d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (γs : EraNames) (g : Nat) (own : ThreadId → Idx → Prop)
    (e : Expr) (rh : LConf B GF Expr Val → iProp B GF := noHyp)
    (gh : LConf B GF Expr Val → iProp B GF := noHyp) : iProp B GF :=
  iprop(∀ i c, wpThreadAt β d J γs g (own i) i c ∅ e rh gh)

/-- Hart `h` of era `g` at thread `i`, holding the counts `c` of the assumptions `i` owns but its
progress assumption `progress i`, whose count its entry in the ledger holds (`ThOwns i`), and half
of the record of its bill `D`. -/
abbrev wpHartAt (β : Bound Ordinal.{2}) (d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (γs : EraNames) (g : Nat) (h : HartId) (i : ThreadId)
    (c : Idx → Nat) (D : OblIds) (m : Prog) (rh : LConf B GF Expr Val → iProp B GF := noHyp)
    (gh : LConf B GF Expr Val → iProp B GF := noHyp) : iProp B GF :=
  wpThreadAt β d J γs g (ThOwns i) i c D (.hart g h m) rh gh

/-- The weakest precondition of hart `h` of era `g`, with the rest `m` of its program. -/
abbrev wpHart (β : Bound Ordinal.{2}) (d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (γs : EraNames) (g : Nat) (h : HartId) (m : Prog)
    (rh : LConf B GF Expr Val → iProp B GF := noHyp)
    (gh : LConf B GF Expr Val → iProp B GF := noHyp) : iProp B GF :=
  wpThread β d J γs g ThOwns (.hart g h m) rh gh

/-- The device of era `g` at `m` and at thread `i`, holding the counts `c` of the assumptions `i`
owns and half of the record of its bill `D`. -/
abbrev wpDevAt (β : Bound Ordinal.{2}) (d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (γs : EraNames) (g : Nat) (i : ThreadId) (c : Idx → Nat)
    (D : OblIds) (m : DevProg) (rh : LConf B GF Expr Val → iProp B GF := noHyp)
    (gh : LConf B GF Expr Val → iProp B GF := noHyp) : iProp B GF :=
  wpThreadAt β d J γs g (fun f => f.owner = i) i c D (.dev g m) rh gh

/-- The weakest precondition of the device of era `g` at `m`. -/
abbrev wpDev (β : Bound Ordinal.{2}) (d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (γs : EraNames) (g : Nat) (m : DevProg)
    (rh : LConf B GF Expr Val → iProp B GF := noHyp)
    (gh : LConf B GF Expr Val → iProp B GF := noHyp) : iProp B GF :=
  wpThread β d J γs g (fun i f => f.owner = i) (.dev g m) rh gh

/-- The weakest precondition of the power thread. -/
def wpPower (β : Bound Ordinal.{2}) (d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (i : ThreadId) (rh : LConf B GF Expr Val → iProp B GF := noHyp)
    (gh : LConf B GF Expr Val → iProp B GF := noHyp) : iProp B GF :=
  glwp β d J rh gh i ⊤ Expr.power Empty.elim

section Thread

variable {γs : EraNames} {g : Nat} {own : Idx → Prop} {i : ThreadId} {c : Idx → Nat}
  {D : OblIds} {e : Expr}

/-- The proof mode introduces the names of the era. -/
instance fromWand_wpThreadAt {io : InOut} :
    FromWand (wpThreadAt β d J γs g own i c D e rh gh) io (eraName g γs)
      iprop(Fair.countsOn own c -∗ billIs i D -∗ glwp β d J rh gh i ⊤ e Empty.elim) := ⟨.rfl⟩

/-- The proof mode applies the weakest precondition to the names of the era. -/
instance intoWand_wpThreadAt {p q : Bool} {m : WandMode} {P : iProp B GF}
    [FromAssumption q m.argIO P (eraName g γs)] :
    IntoWand p q (wpThreadAt β d J γs g own i c D e rh gh) m P
      iprop(Fair.countsOn own c -∗ billIs i D -∗ glwp β d J rh gh i ⊤ e Empty.elim) :=
  intoWand_wand p q _ _ _

/-- The proof mode introduces the thread id. -/
instance fromForall_wpThread {own : ThreadId → Idx → Prop} :
    FromForall (wpThread β d J γs g own e rh gh)
      (fun i => iprop(∀ c, wpThreadAt β d J γs g (own i) i c ∅ e rh gh)) := ⟨.rfl⟩

/-- The proof mode specializes the thread id. -/
instance intoForall_wpThread {own : ThreadId → Idx → Prop} :
    IntoForall (wpThread β d J γs g own e rh gh)
      (fun i => iprop(∀ c, wpThreadAt β d J γs g (own i) i c ∅ e rh gh)) := ⟨.rfl⟩

/-- `wpThread` at a thread id and counts. -/
theorem wpThreadAt_of_wpThread {own : ThreadId → Idx → Prop} (i : ThreadId) (c : Idx → Nat) :
    wpThread β d J γs g own e rh gh ⊢ wpThreadAt β d J γs g (own i) i c ∅ e rh gh := by
  iintro Hw
  iapply Hw $$ %i %c

/-- A thread's weakest precondition at any postcondition, from its resources. -/
theorem wpThreadAt_glwp (Φ : Val → iProp B GF) :
    eraName g γs ⊢ Fair.countsOn own c -∗ billIs i D -∗
      wpThreadAt β d J γs g own i c D e rh gh -∗ glwp β d J rh gh i ⊤ e Φ := by
  iintro #Hera Hc Hb Hw
  iapply glwp_mono (Φ := Empty.elim) (fun v => nomatch v)
  iapply Hw $$ Hera Hc Hb

/-- The weakest precondition reads only the counts of the assumptions of `own`. -/
theorem wpThreadAt_congr {c' : Idx → Nat} (hc : ∀ f, own f → c f = c' f) :
    wpThreadAt β d J γs g own i c D e rh gh ⊢ wpThreadAt β d J γs g own i c' D e rh gh := by
  iintro Hw #Hera Hc Hb
  iapply Hw $$ Hera [Hc] Hb
  iapply (Fair.countsOn_congr (fun _ => Iff.rfl) (fun f hf => (hc f hf).symm)).1 $$ Hc

section HypMono
variable {rh' gh' : LConf B GF Expr Val → iProp B GF} (hr : ∀ a, rh a ⊢ rh' a)
  (hg : ∀ a, gh a ⊢ gh' a)
include hr hg

/-- Larger hypotheses of coinduction. -/
theorem wpThreadAt_hyp_mono :
    wpThreadAt β d J γs g own i c D e rh gh ⊢ wpThreadAt β d J γs g own i c D e rh' gh' := by
  iintro Hw #Hera Hc Hb
  iapply glwp_hyp_mono hr hg
  iapply Hw $$ Hera Hc Hb

/-- Larger hypotheses of coinduction. -/
theorem wpThread_hyp_mono {own : ThreadId → Idx → Prop} :
    wpThread β d J γs g own e rh gh ⊢ wpThread β d J γs g own e rh' gh' := by
  iintro Hw %i %c
  iapply wpThreadAt_hyp_mono hr hg $$ [Hw]
  iapply Hw $$ %i %c

end HypMono

end Thread

/-! ## Coinduction -/

/-- Coinduction over a family of threads' weakest preconditions at all thread ids and counts. -/
theorem wpThread_coind {A : Type _} {I : A → iProp B GF} {γs : EraNames} {g : Nat}
    {own : ThreadId → Idx → Prop} {e : A → Expr} :
    □ (∀ gh' : LConf B GF Expr Val → iProp B GF, ⌜∀ a, gh a ⊢ gh' a⌝ -∗
        □ (∀ x, I x -∗ wpThread β d J γs g own (e x) gh' gh') -∗
        ∀ x, I x -∗ wpThread β d J γs g own (e x) rh gh') ⊢
      ∀ x, I x -∗ wpThread β d J γs g own (e x) rh gh := by
  iintro #H %x HI %i %c #Hera Hc Hb
  lwp_cofix as IH generalizing %x %i %c with gh' hg
  ihave Hw := H $$ %gh' %hg [] %x HI
  · iintro !> %z HI %j %c' #Hera' Hc' Hb'
    iapply IH $$ %z %j %c' HI Hc' Hb'
  iapply Hw $$ %i %c Hera Hc Hb

/-- Coinduction over a family of weakest preconditions at one thread, at their counts and bills. -/
theorem wpThreadAt_coind {A : Type _} {I : A → iProp B GF} {γs : EraNames} {g : Nat}
    {own : Idx → Prop} {i : ThreadId} {c : A → Idx → Nat} {D : A → OblIds} {e : A → Expr} :
    □ (∀ gh' : LConf B GF Expr Val → iProp B GF, ⌜∀ a, gh a ⊢ gh' a⌝ -∗
        □ (∀ x, I x -∗ wpThreadAt β d J γs g own i (c x) (D x) (e x) gh' gh') -∗
        ∀ x, I x -∗ wpThreadAt β d J γs g own i (c x) (D x) (e x) rh gh') ⊢
      ∀ x, I x -∗ wpThreadAt β d J γs g own i (c x) (D x) (e x) rh gh := by
  iintro #H %x HI #Hera Hc Hb
  lwp_cofix as IH generalizing %x with gh' hg
  ihave Hw := H $$ %gh' %hg [] %x HI
  · iintro !> %z HI #Hera' Hc' Hb'
    iapply IH $$ %z HI Hc' Hb'
  iapply Hw $$ Hera Hc Hb

/-- `wpThread_coind` for a hart. -/
theorem wpHart_coind {A : Type _} {I : A → iProp B GF} {γs : EraNames} {g : Nat} {h : HartId}
    {m : A → Prog} :
    □ (∀ gh' : LConf B GF Expr Val → iProp B GF, ⌜∀ a, gh a ⊢ gh' a⌝ -∗
        □ (∀ x, I x -∗ wpHart β d J γs g h (m x) gh' gh') -∗
        ∀ x, I x -∗ wpHart β d J γs g h (m x) rh gh') ⊢
      ∀ x, I x -∗ wpHart β d J γs g h (m x) rh gh :=
  wpThread_coind

/-- `wpThread_coind` for the device. -/
theorem wpDev_coind {A : Type _} {I : A → iProp B GF} {γs : EraNames} {g : Nat}
    {m : A → DevProg} :
    □ (∀ gh' : LConf B GF Expr Val → iProp B GF, ⌜∀ a, gh a ⊢ gh' a⌝ -∗
        □ (∀ x, I x -∗ wpDev β d J γs g (m x) gh' gh') -∗
        ∀ x, I x -∗ wpDev β d J γs g (m x) rh gh') ⊢
      ∀ x, I x -∗ wpDev β d J γs g (m x) rh gh :=
  wpThread_coind

/-- `wpThreadAt_coind` for a hart. -/
theorem wpHartAt_coind {A : Type _} {I : A → iProp B GF} {γs : EraNames} {g : Nat} {h : HartId}
    {i : ThreadId} {c : A → Idx → Nat} {D : A → OblIds} {m : A → Prog} :
    □ (∀ gh' : LConf B GF Expr Val → iProp B GF, ⌜∀ a, gh a ⊢ gh' a⌝ -∗
        □ (∀ x, I x -∗ wpHartAt β d J γs g h i (c x) (D x) (m x) gh' gh') -∗
        ∀ x, I x -∗ wpHartAt β d J γs g h i (c x) (D x) (m x) rh gh') ⊢
      ∀ x, I x -∗ wpHartAt β d J γs g h i (c x) (D x) (m x) rh gh :=
  wpThreadAt_coind

/-- `wpThreadAt_coind` for the device. -/
theorem wpDevAt_coind {A : Type _} {I : A → iProp B GF} {γs : EraNames} {g : Nat}
    {i : ThreadId} {c : A → Idx → Nat} {D : A → OblIds} {m : A → DevProg} :
    □ (∀ gh' : LConf B GF Expr Val → iProp B GF, ⌜∀ a, gh a ⊢ gh' a⌝ -∗
        □ (∀ x, I x -∗ wpDevAt β d J γs g i (c x) (D x) (m x) gh' gh') -∗
        ∀ x, I x -∗ wpDevAt β d J γs g i (c x) (D x) (m x) rh gh') ⊢
      ∀ x, I x -∗ wpDevAt β d J γs g i (c x) (D x) (m x) rh gh :=
  wpThreadAt_coind

/-- Coinduction over a family of weakest preconditions of the power thread. -/
theorem wpPower_coind {A : Type _} {I : A → iProp B GF} {i : ThreadId} :
    □ (∀ gh' : LConf B GF Expr Val → iProp B GF, ⌜∀ a, gh a ⊢ gh' a⌝ -∗
        □ (∀ x, I x -∗ wpPower β d J i gh' gh') -∗ ∀ x, I x -∗ wpPower β d J i rh gh') ⊢
      ∀ x, I x -∗ wpPower β d J i rh gh := by
  unfold wpPower
  iintro #H %x HI
  lwp_cofix as IH generalizing %x with gh' hg
  iapply H $$ %gh' %hg [] %x HI
  iintro !> %z HI
  iapply IH $$ %z HI

/-! ## A step that forks nothing and keeps the statuses -/

/-- The base lemma of a step that forks nothing and keeps the statuses: the thread's entry comes
out of the ledger, the counts come back with the grants of the step, and the entry goes back at
any bill. -/
theorem glwp_ledger_step_mupd {i : ThreadId} {e : Expr} {D : OblIds} {Φ : Val → iProp B GF}
    (hkeep : KeepsCrashed i e)
    (hfork : ∀ σ es' e₂ σ₂ efs, primStep (e, σ) es' (e₂, σ₂, efs) → efs = []) :
    billIs i D ⊢
      (∀ (tp : ThreadPool Expr) (σ : State) (es : List Event) (n : Nat), ⌜tp[i]? = some e⌝ -∗
        ⌜StateOk σ es tp⌝ -∗ stateMirrors σ es -∗ ledgerEntry i e D -∗
        fupd β d ⊤ ∅ (mupdBase β d n iprop(
        ∀ es' e₂ σ₂, ⌜primStep (e, σ) es' (e₂, σ₂, [])⌝ -∗ fupd β d ∅ ∅ iprop(
          ∃ (D₁ D₂ R : OblIds) (Rf : FairWitIds) (S : Idx → Prop) (c : Idx → Nat),
          ⌜∀ f : Idx, f.owner = i → (Idx.action f).enabled (tp, σ) → S f⌝ ∗ thCarriers i D₁ ∗
          (Obl.fuels D₁ 1 ∗ ⌜D₂ = D₁⌝ ∨ ⌜Cfg.Crashed (tp, σ) i ∧ D₂ = ∅⌝) ∗
          Wit.layers R ∗ Fair.witnesses Rf ∗ Fair.countsOn S c ∗
          (thCarriers i D₂ -∗ Wit.creds R -∗
            Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ) (tp.set i e₂, σ₂)) Rf -∗
            Fair.countsOn S (fun f => c f +
              (Fairness.Assumptions.move (Idx := Idx) (tp, σ) (tp.set i e₂, σ₂) f).grants) -∗
            fupd β d ∅ ⊤ iprop(stateMirrors σ₂ (es ++ es') ∗
              ∃ D', ledgerEntry i e₂ D' ∗ (billIs i D' -∗ glwp β d J gh gh i ⊤ e₂ Φ))))))) -∗
      glwp β d J rh gh i ⊤ e Φ := by
  iintro Hb H
  iapply glwp_lift_step_or_crashed_fupd_mupd_owned rfl hkeep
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
  imod H $$ %es' %e₂ %σ₂ %hstep with ⟨%D₁, %D₂, %R, %Rf, %S, %c, %hSen, HD, HF, HR, HRf, Hc, H⟩
  imodintro
  iexists D₁, D₂
  iframe HD HF
  iexists R, Rf, S, c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hSen
  iintro HD HW Hc HO -
  simp only [fill_eq, List.append_nil]
  ispecialize H $$ HD HW HO Hc
  imod H with ⟨Hm, %D', Hent, Hwp⟩
  imod Hl $$ %e₂ %D' Hent with ⟨Hl, Hb⟩
  imodintro
  rw [stateInterp_eq]
  have hH : haltedMirror (B := B) (GF := GF) tp ⊢ haltedMirror (tp.set i e₂) := by
    simpa using haltedMirror_step (B := B) (GF := GF) hi hstep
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

/-- `glwp_ledger_step_mupd` without the update in front of the step. -/
theorem glwp_ledger_step {i : ThreadId} {e : Expr} {c : Idx → Nat} {D : OblIds}
    {Φ : Val → iProp B GF} (hkeep : KeepsCrashed i e)
    (hfork : ∀ σ es' e₂ σ₂ efs, primStep (e, σ) es' (e₂, σ₂, efs) → efs = []) :
    Fair.countsOn (fun f : Idx => f.owner = i) c ⊢ billIs i D -∗
      (∀ (tp : ThreadPool Expr) (σ : State) (es : List Event), ⌜tp[i]? = some e⌝ -∗
        ⌜StateOk σ es tp⌝ -∗ stateMirrors σ es -∗ ledgerEntry i e D -∗ fupd β d ⊤ ∅ iprop(
        ∀ es' e₂ σ₂, ⌜primStep (e, σ) es' (e₂, σ₂, [])⌝ -∗ fupd β d ∅ ∅ iprop(
          ∃ (D₁ D₂ R : OblIds) (Rf : FairWitIds), thCarriers i D₁ ∗
          (Obl.fuels D₁ 1 ∗ ⌜D₂ = D₁⌝ ∨ ⌜Cfg.Crashed (tp, σ) i ∧ D₂ = ∅⌝) ∗
          Wit.layers R ∗ Fair.witnesses Rf ∗
          (thCarriers i D₂ -∗ Wit.creds R -∗
            Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ) (tp.set i e₂, σ₂)) Rf -∗
            Fair.countsOn (fun f : Idx => f.owner = i) (fun f => c f +
              (Fairness.Assumptions.move (Idx := Idx) (tp, σ) (tp.set i e₂, σ₂) f).grants) -∗
            fupd β d ∅ ⊤ iprop(stateMirrors σ₂ (es ++ es') ∗
              ∃ D', ledgerEntry i e₂ D' ∗ (billIs i D' -∗ glwp β d J gh gh i ⊤ e₂ Φ)))))) -∗
      glwp β d J rh gh i ⊤ e Φ := by
  iintro Hc Hb H
  iapply glwp_ledger_step_mupd hkeep hfork $$ Hb
  iintro %tp %σ %es %n %hi %hS Hm Hent
  imod H $$ %tp %σ %es %hi %hS Hm Hent with H
  imodintro
  imodintro
  iintro %es' %e₂ %σ₂ %hstep
  imod H $$ %es' %e₂ %σ₂ %hstep with ⟨%D₁, %D₂, %R, %Rf, HD, HF, HR, HRf, H⟩
  imodintro
  iexists D₁, D₂, R, Rf, (fun f : Idx => f.owner = i), c
  isplitr
  · ipureintro
    exact fun _ h _ => h
  iframe HD HF HR HRf Hc H

/-! ## A hart -/

/-- A hart forks nothing. -/
theorem primStep_hart_efs_eq_nil {g : Nat} {h : HartId} {m : Prog} :
    ∀ σ es' e₂ σ₂ efs, primStep (Expr.hart g h m, σ) es' (e₂, σ₂, efs) → efs = [] :=
  fun _ _ _ _ _ hs => (primStep_hart_inv hs).2.1

/-- A hart that is not live attempts no assumption it owns. -/
theorem hart_not_enabled {tp : ThreadPool Expr} {σ : State} {i : ThreadId} {g : Nat} {h : HartId}
    {m : Prog} (hi : tp[i]? = some (Expr.hart g h m)) (hl : ¬ σ.Live g) (f : Idx)
    (hf : f.owner = i) : ¬ (Idx.action f).enabled (tp, σ) :=
  fun hen => not_attempts_of_crashed (crashed_hart_iff.2 hl) f ((attempts_iff hi).2 ⟨hf, hen⟩)

/-- A dead hart, at exact counts and any bill: it loops for ever at no cost, and its bill goes back
empty. -/
theorem wpHartAt_of_eraOver (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) :
    eraOver g ⊢ ∀ i c D, wpHartAt β d J γs g h i c D m rh gh := by
  iintro #Ho %i %c %D #Hera Hc Hb
  lwp_cofix as IH generalizing %c %D with gh' hg
  iapply glwp_ledger_step_mupd (keepsCrashed_hart i g h m) primStep_hart_efs_eq_nil $$ Hb
  iintro %tp %σ %es %n %hi %hS Hm Hent
  icases stateMirrors_eraOver $$ Hm Ho with ⟨%hlt, Hm⟩
  have hl : ¬ σ.Live g := fun hl => Nat.lt_irrefl g (hl.2 ▸ hlt)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  imodintro
  iintro %es' %e₂ %σ₂ %hstep
  obtain ⟨rfl, -, rfl, rfl⟩ := (primStep_hart_iff_of_not_live hl).1 hstep
  imodintro
  icases ledgerEntry_hart_count i g h m D $$ Hent with ⟨HD, %e, Hcnt⟩
  iexists D, ∅, ∅, ∅, ThOwns i, c
  iframe HD Hc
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
  iintro HD - - Hc
  imod Hclose
  imodintro
  rw [List.append_nil]
  iframe Hm
  iexists ∅
  isplitl [HD Hcnt]
  · iapply ledgerEntry_empty i (.hart g h m) nofun e
    iframe HD Hcnt
  iintro Hb
  iapply IH $$ %_ %∅ Hc Hb

/-- A dead hart loops for ever at no cost. -/
theorem wpHart_of_eraOver (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) :
    eraOver g ⊢ wpHart β d J γs g h m rh gh := by
  iintro #Ho %i %c
  iapply wpHartAt_of_eraOver γs g h m $$ Ho

/-- A live hart, at exact counts and a bill: the ledger pays a step that lands below and a store,
the caller pays any other with a large unit of each obligation, and gets the moves of the step. -/
theorem wpHartAt_lift_moves (γs : EraNames) (g : Nat) (h : HartId) (i : ThreadId) (c : Idx → Nat)
    (D : OblIds) (m : Prog) :
    (∀ (tp : ThreadPool Expr) (σ : State), ⌜tp[i]? = some (Expr.hart g h m)⌝ -∗ ⌜σ.Live g⌝ -∗
      eraMirror γs σ.m -∗ fupd β d ⊤ ∅ iprop(
      ∀ m' μ', ⌜HartStep h m σ.m m' μ'⌝ -∗ fupd β d ∅ ∅ iprop(
        (⌜Prog.Below m' m ∨ ∃ v k, m = .store v k⌝ ∨ Obl.fuels D hartLarge) ∗
        ∃ (R : OblIds) (Rf : FairWitIds), ⌜m' = m → Rf = ∅⌝ ∗ Wit.layers R ∗
          Fair.witnesses Rf ∗
        ∀ mv, ⌜mv = Fairness.Assumptions.move (Idx := Idx) (tp, σ)
            (tp.set i (Expr.hart g h m'), { σ with m := μ' })⌝ -∗
          Wit.creds R -∗ Fair.outcomes mv Rf -∗
          Fair.countsOn (ThOwns i) (fun f => c f + (mv f).grants) -∗
          fupd β d ∅ ⊤ iprop(eraMirror γs μ' ∗
            Fair.countsOn (ThOwns i) (fun f => c f + (mv f).grants) ∗
            wpHartAt β d J γs g h i (fun f => c f + (mv f).grants) D m' gh gh))))
    ⊢ wpHartAt β d J γs g h i c D m rh gh := by
  iintro H #Hera Hc Hb
  iapply glwp_ledger_step_mupd (keepsCrashed_hart i g h m) primStep_hart_efs_eq_nil $$ Hb
  iintro %tp %σ %es %n %hi %hS Hm Hent
  rw [ledgerEntry_hart]
  icases Hent with ⟨HD, HF, Hfair⟩
  by_cases hl : σ.Live g
  · icases stateMirrors_live hl $$ Hera Hm with ⟨Hμ, He, Ho, Hm⟩
    imod H $$ %tp %σ %hi %hl Hμ with H
    imodintro
    imod hartFair_refresh (β := β) (d := d) n i D $$ Hfair with Hfair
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
      iexists D, D, R, {kw}, (fun f : Idx => f.owner = i), _
      isplitr
      · ipureintro
        exact fun _ h _ => h
      iframe HD HR Hc
      isplitl [Hres]
      · ileft
        iframe Hres
        ipureintro
        rfl
      isplitr
      · iapply Fair.witnesses_singleton $$ Hw
      iintro HD HW HO Hc
      generalize hmv : Fairness.Assumptions.move (Idx := Idx) (tp, σ)
        (tp.set i (Expr.hart g h (.store v k)), { σ with m := σ.m }) = mv at hm ⊢
      have hzero (f : Idx) : (mv f).grants = 0 := by
        simpa using congrFun (hm.counts_eq_of_blocked hb (fun _ => 0)) f
      icases countsOn_split_hart i c _ e $$ Hc with ⟨Hcnt, Hc⟩
      ihave Hcnt := count_grants_zero (d := fun f => (mv f).grants) (hzero _) $$ Hcnt
      have hO := Fair.outcomes_singleton (B := B) (GF := GF) mv kw (.progress i) e
      rw [hm.progress_eq_drop hb] at hO
      ihave HO := hO $$ Hw HO
      icases Fair.count_outcome_drop (.progress i) e kw $$ [Hcnt HO] with ⟨Hcnt, Hcr⟩
      · iframe Hcnt HO
      ispecialize H $$ %mv %rfl HW [] Hc
      · iunfold Fair.outcomes
        iapply BigSepS.bigSepS_empty.mpr
        iempintro
      imod H with ⟨Hμ, Hc, Hwp⟩
      imod hartPackage_refill kw α P D hP $$ HP Hcr with ⟨%α₀, HP, Hres⟩
      imodintro
      rw [List.append_nil]
      isplitl [Hm Hμ He Ho]
      · iapply Hm $$ Hμ He Ho
      iexists D
      isplitl [HD HF Hcnt Hres HP]
      · rw [ledgerEntry_hart]
        iframe HD HF
        unfold hartFair hartWit
        iexists e
        iframe Hcnt Hres
        ileft
        iexists kw, α₀, P
        iframe Hw HP
        ipureintro
        exact hP
      iintro Hb
      iapply Hwp $$ Hera Hc Hb
    · ihave Hpay : ⌜Prog.Below m' m⌝ ∨ Obl.fuels D hartLarge $$ [Hpay]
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
      imod fuels_hartUnit_mul_step (m' := m') $$ HF Hpay with ⟨HF, H₁, Hst⟩
      imodintro
      iexists D, D, R, Rf, (fun f : Idx => f.owner = i), _
      isplitr
      · ipureintro
        exact fun _ h _ => h
      iframe HD HR HRf Hc
      isplitl [H₁]
      · ileft
        iframe H₁
        ipureintro
        rfl
      iintro HD HW HO Hc
      icases countsOn_split_hart i c _ e $$ Hc with ⟨Hcnt, Hc⟩
      ispecialize H $$ %_ %rfl HW HO Hc
      imod H with ⟨Hμ, Hc, Hwp⟩
      imodintro
      rw [List.append_nil]
      isplitl [Hm Hμ He Ho]
      · iapply Hm $$ Hμ He Ho
      iexists D
      isplitl [HD HF Hcnt Hres Hst]
      · rw [ledgerEntry_hart]
        iframe HD HF
        unfold hartFair
        iexists _
        iframe Hcnt Hres
        iright
        iexact Hst
      iintro Hb
      iapply Hwp $$ Hera Hc Hb
  · have hlt := lt_gen_of_not_live (hS.shape.gen_lt_eras_of_hart hi) hl
    icases stateMirrors_eraOver_of_lt hlt $$ Hm with ⟨Hm, #Ho⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    imodintro
    iintro %es' %e₂ %σ₂ %hstep
    obtain ⟨rfl, -, rfl, rfl⟩ := (primStep_hart_iff_of_not_live hl).1 hstep
    imodintro
    icases hartFair_count i D $$ Hfair with ⟨%e, Hcnt⟩
    iexists D, ∅, ∅, ∅, ThOwns i, c
    iframe HD Hc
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
    iintro HD - - Hc
    imod Hclose
    imodintro
    rw [List.append_nil]
    iframe Hm
    iexists ∅
    isplitl [HD Hcnt]
    · iapply ledgerEntry_empty i (.hart g h m) nofun e
      iframe HD Hcnt
    iintro Hb
    ihave Hw := wpHartAt_of_eraOver (β := β) (d := d) (J := J) (rh := gh) (gh := gh) γs g h m $$ Ho
    ispecialize Hw $$ %i %_ %∅
    iapply Hw $$ Hera Hc Hb

/-- A live hart, with the moves of the step, at every thread id and counts. -/
theorem wpHart_lift_moves (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) :
    (∀ (i : ThreadId) (tp : ThreadPool Expr) (σ : State), ⌜tp[i]? = some (Expr.hart g h m)⌝ -∗
      ⌜σ.Live g⌝ -∗ eraMirror γs σ.m -∗ fupd β d ⊤ ∅ iprop(
      ∀ m' μ', ⌜HartStep h m σ.m m' μ'⌝ -∗ fupd β d ∅ ∅ iprop(
        ∃ (R : OblIds) (Rf : FairWitIds), ⌜m' = m → Rf = ∅⌝ ∗ Wit.layers R ∗
          Fair.witnesses Rf ∗
        (Wit.creds R -∗
          Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ)
            (tp.set i (Expr.hart g h m'), { σ with m := μ' })) Rf -∗
          fupd β d ∅ ⊤ iprop(eraMirror γs μ' ∗ wpHart β d J γs g h m' gh gh)))))
    ⊢ wpHart β d J γs g h m rh gh := by
  iintro H %i %c
  iapply wpHartAt_lift_moves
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
  imod H with ⟨Hμ, Hwp⟩
  imodintro
  iframe Hμ Hc
  iapply wpThreadAt_of_wpThread $$ Hwp

/-- A live hart, in the shape of Iris-Lean's `wp_lift_step`. -/
theorem wpHart_lift (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) :
    (∀ μ, eraMirror γs μ -∗ fupd β d ⊤ ∅ iprop(
      ∀ m' μ', ⌜HartStep h m μ m' μ'⌝ -∗
        fupd β d ∅ ⊤ iprop(eraMirror γs μ' ∗ wpHart β d J γs g h m' gh gh)))
    ⊢ wpHart β d J γs g h m rh gh := by
  iintro H
  iapply wpHart_lift_moves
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
  iapply H $$ %m' %μ' %hs

/-! ## The device -/

/-- The device forks nothing. -/
theorem primStep_dev_efs_eq_nil {g : Nat} {m : DevProg} :
    ∀ σ es' e₂ σ₂ efs, primStep (Expr.dev g m, σ) es' (e₂, σ₂, efs) → efs = [] :=
  fun _ _ _ _ _ hs => (primStep_dev_inv hs).1

/-- A dead device, at exact counts and any bill: it loops for ever at no cost, and its bill goes
back empty. -/
theorem wpDevAt_of_eraOver (γs : EraNames) (g : Nat) (m : DevProg) :
    eraOver g ⊢ ∀ i c D, wpDevAt β d J γs g i c D m rh gh := by
  iintro #Ho %i %c %D #Hera Hc Hb
  lwp_cofix as IH generalizing %c %D with gh' hg
  iapply glwp_ledger_step (keepsCrashed_dev i g m) primStep_dev_efs_eq_nil $$ Hc Hb
  iintro %tp %σ %es %hi %hS Hm Hent
  icases stateMirrors_eraOver $$ Hm Ho with ⟨%hlt, Hm⟩
  have hl : ¬ σ.Live g := fun hl => Nat.lt_irrefl g (hl.2 ▸ hlt)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iintro %es' %e₂ %σ₂ %hstep
  obtain ⟨rfl, -, rfl, rfl⟩ := (primStep_dev_iff_of_not_live hl).1 hstep
  imodintro
  rw [ledgerEntry_dev]
  icases Hent with ⟨HD, -⟩
  iexists D, ∅, ∅, ∅
  iframe HD
  isplitr
  · iright
    ipureintro
    exact ⟨⟨_, hi, crashed_dev_iff.2 hl⟩, rfl⟩
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HD - - Hc
  imod Hclose
  imodintro
  rw [List.append_nil]
  iframe Hm
  iexists ∅
  isplitl [HD]
  · iapply ledgerEntry_dev_empty i g m $$ HD
  iintro Hb
  iapply IH $$ %_ %∅ Hc Hb

/-- A dead device loops for ever at no cost. -/
theorem wpDev_of_eraOver (γs : EraNames) (g : Nat) (m : DevProg) :
    eraOver g ⊢ wpDev β d J γs g m rh gh := by
  iintro #Ho %i %c
  iapply wpDevAt_of_eraOver γs g m $$ Ho

/-- A live device, at exact counts and a bill: as `wpHartAt_lift_moves`, and the caller also gets
half of the events so far and of the bytes the era has emitted, which it gives back after the
step. -/
theorem wpDevAt_lift_moves (γs : EraNames) (g : Nat) (i : ThreadId) (c : Idx → Nat) (D : OblIds)
    (m : DevProg) :
    (∀ (tp : ThreadPool Expr) (σ : State) (es : List Event),
      ⌜tp[i]? = some (Expr.dev g m)⌝ -∗ ⌜σ.Live g⌝ -∗ ⌜Eras es g true⌝ -∗
      eraMirror γs σ.m ∗ eventsVar es ∗ outVar γs (openBytes es) -∗ fupd β d ⊤ ∅ iprop(
      ∀ es' m' μ', ⌜DevStep m σ.m es' m' μ'⌝ -∗ fupd β d ∅ ∅ iprop(
        (⌜DevProg.Below m' m⌝ ∨ Obl.fuels D ℵ) ∗
        ∃ (R : OblIds) (Rf : FairWitIds), Wit.layers R ∗ Fair.witnesses Rf ∗
        ∀ mv, ⌜mv = Fairness.Assumptions.move (Idx := Idx) (tp, σ)
            (tp.set i (Expr.dev g m'), { σ with m := μ' })⌝ -∗
          Wit.creds R -∗ Fair.outcomes mv Rf -∗
          Fair.countsOn (fun f : Idx => f.owner = i) (fun f => c f + (mv f).grants) -∗
          fupd β d ∅ ⊤ iprop(eraMirror γs μ' ∗ eventsVar (es ++ es') ∗
            outVar γs (openBytes (es ++ es')) ∗
            Fair.countsOn (fun f : Idx => f.owner = i) (fun f => c f + (mv f).grants) ∗
            wpDevAt β d J γs g i (fun f => c f + (mv f).grants) D m' gh gh))))
    ⊢ wpDevAt β d J γs g i c D m rh gh := by
  iintro H #Hera Hc Hb
  iapply glwp_ledger_step (keepsCrashed_dev i g m) primStep_dev_efs_eq_nil $$ Hc Hb
  iintro %tp %σ %es %hi %hS Hm Hent
  by_cases hl : σ.Live g
  · icases stateMirrors_live hl $$ Hera Hm with ⟨Hμ, He, Ho, Hm⟩
    have heras : Eras es g true := by
      have h := hS.eras
      rw [hl.1, hl.2] at h
      exact h
    imod H $$ %tp %σ %es %hi %hl %heras [Hμ He Ho] with H
    · iframe Hμ He Ho
    imodintro
    iintro %es' %e₂ %σ₂ %hstep
    obtain ⟨-, m', μ', hs, rfl, rfl⟩ := (primStep_dev_iff_of_live hl).1 hstep
    imod H $$ %es' %m' %μ' %hs with ⟨Hpay, %R, %Rf, HR, HRf, H⟩
    imod ledgerEntry_dev_step $$ Hent Hpay with ⟨HD, HF, Hent⟩
    imodintro
    iexists D, D, R, Rf
    iframe HD HR HRf
    isplitl [HF]
    · ileft
      iframe HF
      ipureintro
      rfl
    iintro HD HW HO Hc
    ispecialize H $$ %_ %rfl HW HO Hc
    imod H with ⟨Hμ, He, Ho, Hc, Hwp⟩
    imodintro
    isplitl [Hm Hμ He Ho]
    · iapply Hm $$ Hμ He Ho
    iexists D
    isplitl [Hent HD]
    · iapply Hent $$ HD
    iintro Hb
    iapply Hwp $$ Hera Hc Hb
  · have hlt := lt_gen_of_not_live (hS.shape.gen_lt_eras_of_dev hi) hl
    icases stateMirrors_eraOver_of_lt hlt $$ Hm with ⟨Hm, #Ho⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    iintro %es' %e₂ %σ₂ %hstep
    obtain ⟨rfl, -, rfl, rfl⟩ := (primStep_dev_iff_of_not_live hl).1 hstep
    imodintro
    rw [ledgerEntry_dev]
    icases Hent with ⟨HD, -⟩
    iexists D, ∅, ∅, ∅
    iframe HD
    isplitr
    · iright
      ipureintro
      exact ⟨⟨_, hi, crashed_dev_iff.2 hl⟩, rfl⟩
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_empty
    iintro HD - - Hc
    imod Hclose
    imodintro
    rw [List.append_nil]
    iframe Hm
    iexists ∅
    isplitl [HD]
    · iapply ledgerEntry_dev_empty i g m $$ HD
    iintro Hb
    ihave Hw := wpDevAt_of_eraOver (β := β) (d := d) (J := J) (rh := gh) (gh := gh) γs g m $$ Ho
    ispecialize Hw $$ %i %_ %∅
    iapply Hw $$ Hera Hc Hb

/-- A live device, with the moves of the step, at every thread id and counts. -/
theorem wpDev_lift_moves (γs : EraNames) (g : Nat) (m : DevProg) :
    (∀ (i : ThreadId) (tp : ThreadPool Expr) (σ : State) (es : List Event),
      ⌜tp[i]? = some (Expr.dev g m)⌝ -∗ ⌜σ.Live g⌝ -∗ ⌜Eras es g true⌝ -∗
      eraMirror γs σ.m ∗ eventsVar es ∗ outVar γs (openBytes es) -∗ fupd β d ⊤ ∅ iprop(
      ∀ es' m' μ', ⌜DevStep m σ.m es' m' μ'⌝ -∗ fupd β d ∅ ∅ iprop(
        ∃ (R : OblIds) (Rf : FairWitIds), Wit.layers R ∗ Fair.witnesses Rf ∗
        (Wit.creds R -∗
          Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ)
            (tp.set i (Expr.dev g m'), { σ with m := μ' })) Rf -∗
          fupd β d ∅ ⊤ iprop(eraMirror γs μ' ∗ eventsVar (es ++ es') ∗
            outVar γs (openBytes (es ++ es')) ∗ wpDev β d J γs g m' gh gh)))))
    ⊢ wpDev β d J γs g m rh gh := by
  iintro H %i %c
  iapply wpDevAt_lift_moves
  iintro %tp %σ %es %hi %hl %heras Hμ
  imod H $$ %i %tp %σ %es %hi %hl %heras Hμ with H
  imodintro
  iintro %es' %m' %μ' %hs
  imod H $$ %es' %m' %μ' %hs with ⟨%R, %Rf, HR, HRf, H⟩
  imodintro
  isplitr
  · iright
    iapply Obl.fuels_empty
  iexists R, Rf
  iframe HR HRf
  iintro %mv %hmv HW HO Hc
  subst hmv
  ispecialize H $$ HW HO
  imod H with ⟨Hμ, He, Ho, Hwp⟩
  imodintro
  iframe Hμ He Ho Hc
  iapply wpThreadAt_of_wpThread $$ Hwp

/-- A live device, in the shape of Iris-Lean's `wp_lift_step`. -/
theorem wpDev_lift (γs : EraNames) (g : Nat) (m : DevProg) :
    (∀ μ es, ⌜Eras es g true⌝ -∗ eraMirror γs μ ∗ eventsVar es ∗ outVar γs (openBytes es) -∗
      fupd β d ⊤ ∅ iprop(∀ es' m' μ', ⌜DevStep m μ es' m' μ'⌝ -∗ fupd β d ∅ ⊤ iprop(
        eraMirror γs μ' ∗ eventsVar (es ++ es') ∗ outVar γs (openBytes (es ++ es')) ∗
          wpDev β d J γs g m' gh gh)))
    ⊢ wpDev β d J γs g m rh gh := by
  iintro H
  iapply wpDev_lift_moves
  iintro %i %tp %σ %es %hi %hl %heras Hμ
  imod H $$ %σ.m %es %heras Hμ with H
  imodintro
  iintro %es' %m' %μ' %hs
  imodintro
  iexists ∅, ∅
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro - -
  iapply H $$ %es' %m' %μ' %hs

/-! ## The ledger's operations -/

/-- Under thread `j`'s bill, a new obligation `k` with layer `ℓ` and fuel `μ` joins `j`'s children
and bill. -/
theorem billIs_insert_new {j : ThreadId} {D K : OblIds} {E : NSet Name} (ℓ : Layer)
    (μ : Measure) :
    billIs j D ⊢ thKids j K -∗ mupd β d E E iprop(∃ k, ⌜k ∉ K⌝ ∗ billIs j (D.insert k) ∗
      thKids j (K.insert k) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ∗ Wit.layer k ℓ ∗
      Obl.fuel k ℓ μ) := by
  iintro Hb Hk
  iapply mupd_of_stateInterp
  iintro %n %σ %es %tp Hs
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl, Hh⟩
  ihave %⟨e, hj, hne⟩ := ledger_lookup $$ Hl Hb
  icases ledger_acc hj $$ Hl Hb with ⟨Hent, Hl⟩
  icases ledgerEntry_insert hne $$ Hent with ⟨HD, Hent⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hback
  imod Obl.new_mupdBase n (.thread j) K D ℓ (hartLarge + μ) $$ [] Hk HD
    with ⟨%k, %hk, Hk, HD, Hkk, Ha, Hf, Hw⟩
  · iapply Par.le_thread
  icases (Obl.fuel_add k ℓ hartLarge μ).1 $$ Hf with ⟨Hf, Hr⟩
  imodintro
  imod Hback
  imod Hent $$ %k %ℓ HD Hf with Hent
  imod Hl $$ %e %(D.insert k) Hent with ⟨Hl, Hb⟩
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

/-- Under thread `j`'s bill, a discharged obligation `k` leaves the bill. -/
theorem billIs_erase_discharged {j : ThreadId} {D : OblIds} {k : OblId} {E : NSet Name} :
    billIs j D ⊢ Obl.discharged k -∗ mupd β d E E (billIs j (D.erase k)) := by
  iintro Hb Hd
  iapply mupd_of_stateInterp
  iintro %n %σ %es %tp Hs
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl, Hh⟩
  ihave %⟨e, hj, hne⟩ := ledger_lookup $$ Hl Hb
  icases ledger_acc hj $$ Hl Hb with ⟨Hent, Hl⟩
  icases ledgerEntry_erase hne k $$ Hent with ⟨HD, Hent⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hback
  imod Th.carriers_erase_discharged_mupdBase n j D k $$ HD Hd with HD
  imodintro
  imod Hback
  imod Hl $$ %e %(D.erase k) [Hent HD] with ⟨Hl, Hb⟩
  · iapply Hent $$ HD
  imodintro
  rw [List.set_eq_of_getElem? hj]
  iframe Hb Hm Hl Hh
  ipureintro
  exact hS

/-- A thread's weakest precondition whose bill a model update changes first. -/
theorem wpThreadAt_bill {γs : EraNames} {g : Nat} {own : Idx → Prop} {i : ThreadId}
    {c : Idx → Nat} {D : OblIds} {e : Expr} :
    (billIs i D -∗ mupd β d ⊤ ⊤ iprop(∃ D', billIs i D' ∗
      wpThreadAt β d J γs g own i c D' e rh gh)) ⊢
      wpThreadAt β d J γs g own i c D e rh gh := by
  iintro H #Hera Hc Hb
  iapply mupd_glwp
  ispecialize H $$ Hb
  iapply mupd_wand $$ [Hc] H
  iintro ⟨%D', Hb, Hwp⟩
  iapply Hwp $$ Hera Hc Hb

/-! ## A halted hart -/

/-- A hart at `halt` records that it has halted, through the custody of the state
interpretation. -/
theorem wpHartAt_halted {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {c : Idx → Nat}
    {D : OblIds} :
    (hartHalted i g h -∗ wpHartAt β d J γs g h i c D .halt rh gh) ⊢
      wpHartAt β d J γs g h i c D .halt rh gh := by
  iintro H #Hera Hc Hb
  iapply glwp_stateInterp_mupd rfl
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
  iapply Hw $$ Hera Hc Hb

/-! ## The power thread -/

/-- The power thread attempts no assumption it owns. -/
theorem power_not_enabled {tp : ThreadPool Expr} {σ : State} {i : ThreadId}
    (hi : tp[i]? = some .power) (f : Idx) (hf : f.owner = i) :
    ¬ (Idx.action f).enabled (tp, σ) :=
  fun hen => not_attempts_of_crashed (e₁ := .power) (σ₁ := σ) trivial f
    ((attempts_iff hi).2 ⟨hf, hen⟩)

omit [ToyIn B] [TraceIn Expr State Event B] [InvIn GF U] in
/-- The resources of the forked threads, split into their nodes and their bills. -/
theorem forks_split (tc n : Nat) :
    ([∗list] j ∈ List.range n, thActive (tc + j) ∗ thKids (tc + j) ∅ ∗ thCarriers (tc + j) ∅)
      ⊢@{iProp B GF} ([∗list] j ∈ List.range' tc n, thActive j ∗ thKids j ∅) ∗
        [∗list] j ∈ List.range n, thCarriers (tc + j) ∅ := by
  rw [List.range'_eq_map_range, BigSepL.bigSepL_map]
  refine (BigSepL.bigSepL_mono_of_forall fun {_ _} => sep_assoc.2).trans ?_
  exact BigSepL.bigSepL_sep_eqv.1

end Lantana.ToyMach

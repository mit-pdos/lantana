/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Resources
public import Lantana.ProgramLogic.OwnedActions
public import Lantana.ProgramLogic.Coind

/-! # ToyMach: the weakest preconditions and the base lemmas

The weakest preconditions of a hart and of the device at a thread id, with the counts that the
thread owns and half of the record of its bill (`wpHartAt`, `wpDevAt`; `wpHart`, `wpDev` at the
empty bill), and the power thread's (`wpPower`), each at the coinduction hypotheses `rh`, `gh`
of `lWP⟨rh, gh⟩` (plain by default).  A step over the toy's state interpretation
(`lwp_step_gen_mupd`, `lwp_step_gen`) gives the base lemmas of a live and of a dead thread
(`wpHartAt_lift_gen`, `wpHartAt_of_eraOver`, `wpDevAt_lift_gen`, `wpDevAt_of_eraOver`).
Coinduction over the threads is `wpHart_coind`, `wpDev_coind`; at one thread, over its counts
and bills, `wpHartAt_coind`, `wpDevAt_coind`; the power thread's is `wpPower_coind`.  The
ledger's operations are model updates (`bill_obl_new`, `bill_erase_discharged`, `wpHartAt_bill`,
`wpDevAt_bill`).
See `docs/toymach.md`, §3.2 and §6. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode
open scoped Lantana.Measure NoStepIndex.Lattice
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (primStep)

theorem fill_eq (K : Unit) (e : Expr) : EvContext.fill K e = e := rfl

variable {GF : WorldSig} [InvGS GF] [ModelGS Idx GF.G]
  [TemporalGS Expr State Event GF.I GF.G] [ToyGS GF]
  [TemporalInterp Expr State Event (IProp GF)] {rh gh : lwp.Hyp Expr Val (IProp GF)}

/-! ## The weakest preconditions -/

/-- Hart `h` of era `g` at thread `i`, holding the counts `c` of the assumptions `i` owns but its
progress assumption `progress i`, whose count its entry in the ledger holds (`ThOwns i`), and half
of the record of its bill `B`. -/
def wpHartAt (γs : EraNames) (g : Nat) (h : HartId) (i : ThreadId) (c : Idx → Nat) (B : OblIds)
    (m : Prog) (rh : lwp.Hyp Expr Val (IProp GF) := ⊥)
    (gh : lwp.Hyp Expr Val (IProp GF) := ⊥) : IProp GF :=
  iprop(isEra g γs -∗ Fair.countsOn (ThOwns i) c -∗ billIs i B -∗
    lWP⟨rh, gh⟩ (Expr.hart g h m) @ i; ⊤ {{ fun v : Empty => nomatch v }})

/-- The weakest precondition of hart `h` of era `g`, with the rest `m` of its program, at every
thread id and every counts, at the empty bill. -/
def wpHart (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) (rh : lwp.Hyp Expr Val (IProp GF) := ⊥)
    (gh : lwp.Hyp Expr Val (IProp GF) := ⊥) : IProp GF :=
  iprop(∀ i c, wpHartAt γs g h i c ∅ m rh gh)

/-- The device of era `g` at `d` and at thread `i`, holding the counts `c` of the assumptions `i`
owns and half of the record of its bill `B`. -/
def wpDevAt (γs : EraNames) (g : Nat) (i : ThreadId) (c : Idx → Nat) (B : OblIds) (d : DevProg)
    (rh : lwp.Hyp Expr Val (IProp GF) := ⊥) (gh : lwp.Hyp Expr Val (IProp GF) := ⊥) : IProp GF :=
  iprop(isEra g γs -∗ Fair.countsOn (fun f : Idx => f.owner = i) c -∗ billIs i B -∗
    lWP⟨rh, gh⟩ (Expr.dev g d) @ i; ⊤ {{ fun v : Empty => nomatch v }})

/-- The weakest precondition of the device of era `g` at `d`, at every thread id and every
counts, at the empty bill. -/
def wpDev (γs : EraNames) (g : Nat) (d : DevProg) (rh : lwp.Hyp Expr Val (IProp GF) := ⊥)
    (gh : lwp.Hyp Expr Val (IProp GF) := ⊥) : IProp GF :=
  iprop(∀ i c, wpDevAt γs g i c ∅ d rh gh)

/-- The weakest precondition of the power thread. -/
def wpPower (i : ThreadId) (rh : lwp.Hyp Expr Val (IProp GF) := ⊥)
    (gh : lwp.Hyp Expr Val (IProp GF) := ⊥) :
    IProp GF :=
  iprop(lWP⟨rh, gh⟩ Expr.power @ i; ⊤ {{ fun v : Empty => nomatch v }})

/-- A hart's weakest precondition at every thread id and every counts holds at any of them. -/
theorem wpHartAt_of_wpHart {γs : EraNames} {g : Nat} {h : HartId} {m : Prog} (i : ThreadId)
    (c : Idx → Nat) : wpHart γs g h m rh gh ⊢@{IProp GF} wpHartAt γs g h i c ∅ m rh gh := by
  iintro Hw
  iunfold wpHart at Hw
  iapply Hw

/-- The device's weakest precondition at every thread id and every counts holds at any of
them. -/
theorem wpDevAt_of_wpDev {γs : EraNames} {g : Nat} {d : DevProg} (i : ThreadId) (c : Idx → Nat) :
    wpDev γs g d rh gh ⊢@{IProp GF} wpDevAt γs g i c ∅ d rh gh := by
  iintro Hw
  iunfold wpDev at Hw
  iapply Hw

/-- A hart's weakest precondition at thread `j`, with the era's certificate, its counts and half
of the record of its bill, runs with any postcondition. -/
theorem wpHartAt_lwp {γs : EraNames} {g : Nat} {h : HartId} {m : Prog} {j : ThreadId}
    {c : Idx → Nat} {B : OblIds} (Φ : Val → IProp GF) :
    isEra g γs ⊢@{IProp GF} Fair.countsOn (ThOwns j) c -∗ billIs j B -∗
      wpHartAt γs g h j c B m rh gh -∗ lWP⟨rh, gh⟩ (Expr.hart g h m) @ j; ⊤ {{ Φ }} := by
  iintro #Hera Hc Hb Hw
  iunfold wpHartAt at Hw
  iapply lwp_mono (Φ := fun v : Empty => nomatch v) (fun v => nomatch v)
  iapply Hw $$ Hera Hc Hb

/-- A hart's weakest precondition depends on its counts only at the assumptions of `ThOwns i`. -/
theorem wpHartAt_congr {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {c c' : Idx → Nat}
    {B : OblIds} {m : Prog} (hc : ∀ f, ThOwns i f → c f = c' f) :
    wpHartAt γs g h i c B m rh gh ⊢@{IProp GF} wpHartAt γs g h i c' B m rh gh := by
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
      wpDevAt γs g j c B d rh gh -∗ lWP⟨rh, gh⟩ (Expr.dev g d) @ j; ⊤ {{ Φ }} := by
  iintro #Hera Hc Hb Hw
  iunfold wpDevAt at Hw
  iapply lwp_mono (Φ := fun v : Empty => nomatch v) (fun v => nomatch v)
  iapply Hw $$ Hera Hc Hb

section HypMono
variable {rh' gh' : lwp.Hyp Expr Val (IProp GF)} (hr : ∀ a, rh a ⊢ rh' a) (hg : ∀ a, gh a ⊢ gh' a)
include hr hg

theorem wpHartAt_hyp_mono {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {c : Idx → Nat}
    {B : OblIds} {m : Prog} :
    wpHartAt γs g h i c B m rh gh ⊢@{IProp GF} wpHartAt γs g h i c B m rh' gh' := by
  iintro Hw
  iunfold wpHartAt at Hw
  iunfold wpHartAt
  iintro #Hera Hc Hb
  iapply lwp_hyp_mono hr hg
  iapply Hw $$ Hera Hc Hb

theorem wpHart_hyp_mono {γs : EraNames} {g : Nat} {h : HartId} {m : Prog} :
    wpHart γs g h m rh gh ⊢@{IProp GF} wpHart γs g h m rh' gh' := by
  iintro Hw
  iunfold wpHart at Hw
  iunfold wpHart
  iintro %i %c
  iapply wpHartAt_hyp_mono hr hg $$ Hw

theorem wpDevAt_hyp_mono {γs : EraNames} {g : Nat} {i : ThreadId} {c : Idx → Nat} {B : OblIds}
    {d : DevProg} :
    wpDevAt γs g i c B d rh gh ⊢@{IProp GF} wpDevAt γs g i c B d rh' gh' := by
  iintro Hw
  iunfold wpDevAt at Hw
  iunfold wpDevAt
  iintro #Hera Hc Hb
  iapply lwp_hyp_mono hr hg
  iapply Hw $$ Hera Hc Hb

theorem wpDev_hyp_mono {γs : EraNames} {g : Nat} {d : DevProg} :
    wpDev γs g d rh gh ⊢@{IProp GF} wpDev γs g d rh' gh' := by
  iintro Hw
  iunfold wpDev at Hw
  iunfold wpDev
  iintro %i %c
  iapply wpDevAt_hyp_mono hr hg $$ Hw

theorem wpPower_hyp_mono {i : ThreadId} :
    wpPower i rh gh ⊢@{IProp GF} wpPower i rh' gh' :=
  lwp_hyp_mono hr hg

end HypMono

/-- Coinduction over a family of harts' weakest preconditions at all thread ids and counts:
those of `I x` hold at `⟨rh, gh⟩` if they hold at `⟨rh, gh'⟩` for every `gh' ≥ gh` at
which they hold at `⟨gh', gh'⟩`. -/
theorem wpHart_coind {A : Type _} {I : A → IProp GF} {γs : EraNames} {g : Nat} {h : HartId}
    {m : A → Prog} :
    □ (∀ gh' : lwp.Hyp Expr Val (IProp GF), ⌜gh ≤ gh'⌝ -∗
        □ (∀ x, I x -∗ wpHart γs g h (m x) gh' gh') -∗ ∀ x, I x -∗ wpHart γs g h (m x) rh gh') ⊢
      ∀ x, I x -∗ wpHart γs g h (m x) rh gh := by
  have key := lwp_coind_gen_le (r := rh) (g := gh) (s := .NotStuck)
    (I := fun y : A × ThreadId × (Idx → Nat) => iprop(I y.1 ∗ isEra g γs ∗
      Fair.countsOn (ThOwns y.2.1) y.2.2 ∗ billIs y.2.1 ∅))
    (i := fun y => y.2.1) (E := fun _ => ⊤) (e := fun y => Expr.hart g h (m y.1))
    (Φ := fun _ (w : Val) => nomatch w)
  iintro #H %x HI
  iunfold wpHart
  iintro %i %c
  iunfold wpHartAt
  iintro #Hera Hc Hb
  ihave Hco := key $$ []
  · iintro !> %gh' %hg #IH %y ⟨HI, #Hera, Hc, Hb⟩
    ihave Hw := H $$ %gh' %hg [] %y.1 HI
    · iintro !> %z HI
      iunfold wpHart
      iintro %i' %c'
      iunfold wpHartAt
      iintro #Hera' Hc' Hb'
      iapply lwp_mono (fun v => nomatch v)
      iapply lwp_base
      iapply IH $$ %(z, i', c')
      iframe HI Hera' Hc' Hb'
    iunfold wpHart at Hw
    ihave Hw := Hw $$ %y.2.1 %y.2.2
    iunfold wpHartAt at Hw
    iapply lwp_mono (fun v => nomatch v)
    iapply Hw $$ Hera Hc Hb
  ihave Hco := Hco $$ %(x, i, c) [HI Hc Hb]
  · iframe HI Hera Hc Hb
  iapply lwp_mono (fun v => nomatch v) $$ Hco

/-- `wpHart_coind` for the device. -/
theorem wpDev_coind {A : Type _} {I : A → IProp GF} {γs : EraNames} {g : Nat}
    {d : A → DevProg} :
    □ (∀ gh' : lwp.Hyp Expr Val (IProp GF), ⌜gh ≤ gh'⌝ -∗
        □ (∀ x, I x -∗ wpDev γs g (d x) gh' gh') -∗ ∀ x, I x -∗ wpDev γs g (d x) rh gh') ⊢
      ∀ x, I x -∗ wpDev γs g (d x) rh gh := by
  have key := lwp_coind_gen_le (r := rh) (g := gh) (s := .NotStuck)
    (I := fun y : A × ThreadId × (Idx → Nat) => iprop(I y.1 ∗ isEra g γs ∗
      Fair.countsOn (fun f : Idx => f.owner = y.2.1) y.2.2 ∗ billIs y.2.1 ∅))
    (i := fun y => y.2.1) (E := fun _ => ⊤) (e := fun y => Expr.dev g (d y.1))
    (Φ := fun _ (w : Val) => nomatch w)
  iintro #H %x HI
  iunfold wpDev
  iintro %i %c
  iunfold wpDevAt
  iintro #Hera Hc Hb
  ihave Hco := key $$ []
  · iintro !> %gh' %hg #IH %y ⟨HI, #Hera, Hc, Hb⟩
    ihave Hw := H $$ %gh' %hg [] %y.1 HI
    · iintro !> %z HI
      iunfold wpDev
      iintro %i' %c'
      iunfold wpDevAt
      iintro #Hera' Hc' Hb'
      iapply lwp_mono (fun v => nomatch v)
      iapply lwp_base
      iapply IH $$ %(z, i', c')
      iframe HI Hera' Hc' Hb'
    iunfold wpDev at Hw
    ihave Hw := Hw $$ %y.2.1 %y.2.2
    iunfold wpDevAt at Hw
    iapply lwp_mono (fun v => nomatch v)
    iapply Hw $$ Hera Hc Hb
  ihave Hco := Hco $$ %(x, i, c) [HI Hc Hb]
  · iframe HI Hera Hc Hb
  iapply lwp_mono (fun v => nomatch v) $$ Hco

/-- Coinduction over a family of a hart's weakest preconditions at one thread, at their counts
and bills. -/
theorem wpHartAt_coind {A : Type _} {I : A → IProp GF} {γs : EraNames} {g : Nat} {h : HartId}
    {i : ThreadId} {c : A → Idx → Nat} {B : A → OblIds} {m : A → Prog} :
    □ (∀ gh' : lwp.Hyp Expr Val (IProp GF), ⌜gh ≤ gh'⌝ -∗
        □ (∀ x, I x -∗ wpHartAt γs g h i (c x) (B x) (m x) gh' gh') -∗
        ∀ x, I x -∗ wpHartAt γs g h i (c x) (B x) (m x) rh gh') ⊢
      ∀ x, I x -∗ wpHartAt γs g h i (c x) (B x) (m x) rh gh := by
  have key := lwp_coind_gen_le (r := rh) (g := gh) (s := .NotStuck)
    (I := fun x : A => iprop(I x ∗ isEra g γs ∗ Fair.countsOn (ThOwns i) (c x) ∗ billIs i (B x)))
    (i := fun _ => i) (E := fun _ => ⊤) (e := fun x => Expr.hart g h (m x))
    (Φ := fun _ (w : Val) => nomatch w)
  iintro #H %x HI
  iunfold wpHartAt
  iintro #Hera Hc Hb
  ihave Hco := key $$ []
  · iintro !> %gh' %hg #IH %y ⟨HI, #Hera, Hc, Hb⟩
    ihave Hw := H $$ %gh' %hg [] %y HI
    · iintro !> %z HI
      iunfold wpHartAt
      iintro #Hera' Hc' Hb'
      iapply lwp_mono (fun v => nomatch v)
      iapply lwp_base
      iapply IH $$ %z
      iframe HI Hera' Hc' Hb'
    iunfold wpHartAt at Hw
    iapply lwp_mono (fun v => nomatch v)
    iapply Hw $$ Hera Hc Hb
  ihave Hco := Hco $$ %x [HI Hc Hb]
  · iframe HI Hera Hc Hb
  iapply lwp_mono (fun v => nomatch v) $$ Hco

/-- `wpHartAt_coind` for the device. -/
theorem wpDevAt_coind {A : Type _} {I : A → IProp GF} {γs : EraNames} {g : Nat} {i : ThreadId}
    {c : A → Idx → Nat} {B : A → OblIds} {d : A → DevProg} :
    □ (∀ gh' : lwp.Hyp Expr Val (IProp GF), ⌜gh ≤ gh'⌝ -∗
        □ (∀ x, I x -∗ wpDevAt γs g i (c x) (B x) (d x) gh' gh') -∗
        ∀ x, I x -∗ wpDevAt γs g i (c x) (B x) (d x) rh gh') ⊢
      ∀ x, I x -∗ wpDevAt γs g i (c x) (B x) (d x) rh gh := by
  have key := lwp_coind_gen_le (r := rh) (g := gh) (s := .NotStuck)
    (I := fun x : A => iprop(I x ∗ isEra g γs ∗
      Fair.countsOn (fun f : Idx => f.owner = i) (c x) ∗ billIs i (B x)))
    (i := fun _ => i) (E := fun _ => ⊤) (e := fun x => Expr.dev g (d x))
    (Φ := fun _ (w : Val) => nomatch w)
  iintro #H %x HI
  iunfold wpDevAt
  iintro #Hera Hc Hb
  ihave Hco := key $$ []
  · iintro !> %gh' %hg #IH %y ⟨HI, #Hera, Hc, Hb⟩
    ihave Hw := H $$ %gh' %hg [] %y HI
    · iintro !> %z HI
      iunfold wpDevAt
      iintro #Hera' Hc' Hb'
      iapply lwp_mono (fun v => nomatch v)
      iapply lwp_base
      iapply IH $$ %z
      iframe HI Hera' Hc' Hb'
    iunfold wpDevAt at Hw
    iapply lwp_mono (fun v => nomatch v)
    iapply Hw $$ Hera Hc Hb
  ihave Hco := Hco $$ %x [HI Hc Hb]
  · iframe HI Hera Hc Hb
  iapply lwp_mono (fun v => nomatch v) $$ Hco

/-- Coinduction over a family of the power thread's weakest preconditions at one thread. -/
theorem wpPower_coind {A : Type _} {I : A → IProp GF} {i : ThreadId} :
    □ (∀ gh' : lwp.Hyp Expr Val (IProp GF), ⌜gh ≤ gh'⌝ -∗ □ (∀ x, I x -∗ wpPower i gh' gh') -∗
        ∀ x, I x -∗ wpPower i rh gh') ⊢
      ∀ x, I x -∗ wpPower i rh gh := by
  have key := lwp_coind_gen_le (r := rh) (g := gh) (s := .NotStuck) (I := I)
    (i := fun _ => i) (E := fun _ => ⊤) (e := fun _ => Expr.power)
    (Φ := fun _ (w : Val) => nomatch w)
  iintro #H %x HI
  iunfold wpPower
  ihave Hco := key $$ []
  · iintro !> %gh' %hg #IH %y HI
    ihave Hw := H $$ %gh' %hg [] %y HI
    · iintro !> %z HI
      iunfold wpPower
      iapply lwp_mono (fun v => nomatch v)
      iapply lwp_base
      iapply IH $$ %z HI
    iunfold wpPower at Hw
    iapply lwp_mono (fun v => nomatch v) $$ Hw
  ihave Hco := Hco $$ %x HI
  iapply lwp_mono (fun v => nomatch v) $$ Hco

/-! ## A step that forks nothing and keeps the statuses -/

/-- A step of thread `i` that forks nothing and keeps the statuses, over the toy's state
interpretation, with a base model update in front of it: the thread's entry comes out of the
ledger at its bill `B`, the counts `c` of a part `S` of the assumptions come back with the
grants of the step, and the entry goes back at a bill `B'`; after the step `gh` is usable. -/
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
            |={∅,⊤}=> stateMirrors σ₂ (es ++ es') ∗
              ∃ B', ledgerEntry i e₂ B' ∗ (billIs i B' -∗ lWP⟨gh, gh⟩ e₂ @ i; ⊤ {{ Φ }}))) -∗
      lWP⟨rh, gh⟩ e @ i; ⊤ {{ Φ }} := by
  iintro Hb H
  iapply lwp_lift_step_or_crashed_fupd_owned_mupd rfl hkeep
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
  imod H with ⟨Hm, %B', Hent, Hwp⟩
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

/-- The form of `lwp_step_gen_mupd` without the update in front of the step, at the counts `c`
of the assumptions that thread `i` owns. -/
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
            |={∅,⊤}=> stateMirrors σ₂ (es ++ es') ∗
              ∃ B', ledgerEntry i e₂ B' ∗ (billIs i B' -∗ lWP⟨gh, gh⟩ e₂ @ i; ⊤ {{ Φ }}))) -∗
      lWP⟨rh, gh⟩ e @ i; ⊤ {{ Φ }} := by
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
    eraOver g ⊢@{IProp GF} ∀ i c B, wpHartAt γs g h i c B m rh gh := by
  iintro #Ho
  unfold wpHartAt
  iintro %i %c %B #Hera Hc Hb
  lwp_coind as IH generalizing %c %B with gh'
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
  imod Hclose
  imodintro
  rw [List.append_nil]
  iframe Hm
  iexists ∅
  isplitl [HG Hcnt]
  · iapply ledgerEntry_empty i (.hart g h m) nofun e
    iframe HG Hcnt
  iintro Hb
  iapply IH $$ %_ %∅ Hc Hb

/-- **A dead hart**: once its era is over, a hart loops for ever at no cost. -/
theorem wpHart_of_eraOver (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) :
    eraOver g ⊢@{IProp GF} wpHart γs g h m rh gh := by
  iintro #Ho
  iunfold wpHart
  iintro %i %c
  iapply wpHartAt_of_eraOver γs g h m $$ Ho

/-- **A live hart**, at exact counts and the bill `B`: of the steps `HartStep h m σ.m m' μ'`,
the ledger pays one that lands below (`Prog.Below m' m`) and a store, and the caller pays any
other with a large unit of each obligation of `B`. -/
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
          |={∅,⊤}=> eraMirror γs μ' ∗
            Fair.countsOn (ThOwns i) (fun f => c f + (mv f).grants) ∗
            wpHartAt γs g h i (fun f => c f + (mv f).grants) B m' gh gh)
    ⊢@{IProp GF} wpHartAt γs g h i c B m rh gh := by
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
      have hO := Fair.outcomes_singleton (PROP := IProp GF) mv kw (.progress i) e
      rw [hm.progress_eq_drop hb] at hO
      ihave HO := hO $$ Hw HO
      icases Fair.count_outcome_drop (.progress i) e kw $$ [Hcnt HO] with ⟨Hcnt, Hcr⟩
      · iframe Hcnt HO
      ispecialize H $$ %mv %rfl HW [] Hc
      · iunfold Fair.outcomes
        iapply BigSepS.bigSepS_empty.mpr
        iempintro
      imod H with ⟨Hμ, Hc, Hwp⟩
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
      imod H with ⟨Hμ, Hc, Hwp⟩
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
    imod Hclose
    imodintro
    rw [List.append_nil]
    iframe Hm
    iexists ∅
    isplitl [HG Hcnt]
    · iapply ledgerEntry_empty i (.hart g h m) nofun e
      iframe HG Hcnt
    iintro Hb
    ihave Hw := wpHartAt_of_eraOver (rh := gh) (gh := gh) γs g h m $$ Ho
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
          |={∅,⊤}=> eraMirror γs μ' ∗ wpHart γs g h m' gh gh))
    ⊢@{IProp GF} wpHart γs g h m rh gh := by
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
  imod H with ⟨Hμ, Hwp⟩
  imodintro
  iframe Hμ Hc
  iapply wpHartAt_of_wpHart $$ Hwp

/-- **A live hart**, in the shape of Iris-Lean's `wp_lift_step`: the caller is handed the era's
mirrors at the machine `μ`; for every step `HartStep h m μ m' μ'`, it gives back the mirrors at
`μ'` and `wpHart γs g h m'`. -/
theorem wpHart_lift (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) :
    (∀ μ, eraMirror γs μ ={⊤,∅}=∗
      ∀ m' μ', ⌜HartStep h m μ m' μ'⌝ ={∅,⊤}=∗ eraMirror γs μ' ∗ wpHart γs g h m' gh gh)
    ⊢@{IProp GF} wpHart γs g h m rh gh := by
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
  iapply H $$ %m' %μ' %hs

/-! ## The device -/

/-- The device's step forks nothing. -/
theorem dev_noFork {g : Nat} {d : DevProg} :
    ∀ σ es' e₂ σ₂ efs, primStep (Expr.dev g d, σ) es' (e₂, σ₂, efs) → efs = [] :=
  fun _ _ _ _ _ hs => (primStep_dev_inv hs).1

/-- **A dead device**, at exact counts and any bill: once its era is over, the device loops for
ever at no cost, and its bill goes back empty. -/
theorem wpDevAt_of_eraOver (γs : EraNames) (g : Nat) (d : DevProg) :
    eraOver g ⊢@{IProp GF} ∀ i c B, wpDevAt γs g i c B d rh gh := by
  iintro #Ho
  unfold wpDevAt
  iintro %i %c %B #Hera Hc Hb
  lwp_coind as IH generalizing %c %B with gh'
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
  imod Hclose
  imodintro
  rw [List.append_nil]
  iframe Hm
  iexists ∅
  isplitl [HG]
  · iapply ledgerEntry_dev_empty i g d $$ HG
  iintro Hb
  iapply IH $$ %_ %∅ Hc Hb

/-- **A dead device**: once its era is over, the device loops for ever at no cost. -/
theorem wpDev_of_eraOver (γs : EraNames) (g : Nat) (d : DevProg) :
    eraOver g ⊢@{IProp GF} wpDev γs g d rh gh := by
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
          |={∅,⊤}=> eraMirror γs μ' ∗ eventsVar (es ++ es') ∗
            outVar γs (openBytes (es ++ es')) ∗
            Fair.countsOn (fun f : Idx => f.owner = i) (fun f => c f + (mv f).grants) ∗
            wpDevAt γs g i (fun f => c f + (mv f).grants) B d' gh gh)
    ⊢@{IProp GF} wpDevAt γs g i c B d rh gh := by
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
    imod H with ⟨Hμ, He, Ho, Hc, Hwp⟩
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
    imod Hclose
    imodintro
    rw [List.append_nil]
    iframe Hm
    iexists ∅
    isplitl [HG]
    · iapply ledgerEntry_dev_empty i g d $$ HG
    iintro Hb
    ihave Hw := wpDevAt_of_eraOver (rh := gh) (gh := gh) γs g d $$ Ho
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
          |={∅,⊤}=> eraMirror γs μ' ∗ eventsVar (es ++ es') ∗
            outVar γs (openBytes (es ++ es')) ∗ wpDev γs g d' gh gh))
    ⊢@{IProp GF} wpDev γs g d rh gh := by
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
  imod H with ⟨Hμ, He, Ho, Hwp⟩
  imodintro
  iframe Hμ He Ho Hc
  iapply wpDevAt_of_wpDev $$ Hwp

/-- **A live device**, in the shape of Iris-Lean's `wp_lift_step`: the caller gets the era's
mirrors, half of the events so far and half of the bytes the era has emitted, and for every step
`DevStep d μ es' d' μ'` gives them back after the step, with `wpDev γs g d'`. -/
theorem wpDev_lift (γs : EraNames) (g : Nat) (d : DevProg) :
    (∀ μ es, ⌜Eras es g true⌝ -∗ eraMirror γs μ ∗ eventsVar es ∗ outVar γs (openBytes es)
      ={⊤,∅}=∗ ∀ es' d' μ', ⌜DevStep d μ es' d' μ'⌝ ={∅,⊤}=∗
        eraMirror γs μ' ∗ eventsVar (es ++ es') ∗ outVar γs (openBytes (es ++ es')) ∗
          wpDev γs g d' gh gh)
    ⊢@{IProp GF} wpDev γs g d rh gh := by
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
  iapply H $$ %es' %d' %μ' %hs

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
    (billIs i B -∗ |={⊤}=>m ∃ B', billIs i B' ∗ wpHartAt γs g h i c B' m rh gh) ⊢@{IProp GF}
      wpHartAt γs g h i c B m rh gh := by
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
    (billIs i B -∗ |={⊤}=>m ∃ B', billIs i B' ∗ wpDevAt γs g i c B' d rh gh) ⊢@{IProp GF}
      wpDevAt γs g i c B d rh gh := by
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
    (hartHalted i g h -∗ wpHartAt γs g h i c B .halt rh gh) ⊢@{IProp GF}
      wpHartAt γs g h i c B .halt rh gh := by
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

omit [InvGS GF] [TemporalGS Expr State Event GF.I GF.G] [ToyGS GF]
  [TemporalInterp Expr State Event (IProp GF)] in
/-- The pieces of the threads that a step forks: their nodes and their empty bills. -/
theorem forks_split (tc n : Nat) :
    ([∗list] j ∈ List.range n, thActive (tc + j) ∗ thKids (tc + j) ∅ ∗ thCarriers (tc + j) ∅)
      ⊢@{IProp GF} ([∗list] j ∈ List.range' tc n, thActive j ∗ thKids j ∅) ∗
        [∗list] j ∈ List.range n, thCarriers (tc + j) ∅ := by
  rw [List.range'_eq_map_range, BigSepL.bigSepL_map]
  refine (BigSepL.bigSepL_mono_of_forall fun {_ _} => sep_assoc.2).trans ?_
  exact BigSepL.bigSepL_sep_eqv.1

end Lantana.ToyMach

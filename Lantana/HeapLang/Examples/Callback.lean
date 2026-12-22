/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Adequacy
public import Lantana.HeapLang.Sig.Printing
public import Lantana.HeapLang.Sig.Standard
public import Lantana.HeapLang.TemporalLaws
public import NoStepIndex.ProofMode.Invariants
public import NoStepIndex.ProofMode.Codes

/-! # A callback that stores itself

The program `main k` allocates a cell, puts the task of the cell in it and runs what the cell
holds at `k`. The task of the cell `l`, at `n > 0`, exchanges itself for what the cell holds and
runs that at `n - 1`: once the cell holds the task, the task runs itself. A call at `n` is a
triple claim, paid with `cost n` units of fuel of each obligation of the caller's bill, that
returns `()`; the cell holds a task each call of which is known (`taskCell`).

What the hand-off and the task queue do not show: the stored function is in the cell that it
reads, so its calls are known from the cell's invariant, by coinduction over every argument and
bill at once (`task_known`); and no layer orders the calls, the fuel of the argument does: a call
at `n` pays for the call at `n - 1` out of its own fuel. The main thread commits to return `()` on
an obligation of its bill, stored as a finally, from which the closed theorems give liveness.

## Main statements
`task_known`, `main_spec`, `main_pre`, `safety`, `liveness`, `liveness_safety` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Callback
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-! ## The program -/

/-- `rec f n := if n ≤ 0 then () else (xchg(l, f)) (n - 1)`, the task of the cell `l`.
Reducible, so that instance search finds its β-step. -/
abbrev task (l : Loc) : Val :=
  hl_val(rec f n := if n ≤ #0 then #() else (xchg(#l, f)) (n - #1))

/-- `let c := ref (); c ← (rec f n := if n ≤ 0 then () else (xchg(c, f)) (n - 1)); (!c) k`. -/
def main (k : Int) : Exp :=
  hl(let c := ref(#()); c ← (rec f n := if n ≤ #0 then #() else (xchg(c, f)) (n - #1));
    (!c) #k)

/-- The fuel of a call at `n`: five steps for each level of the recursion, three for the last. -/
def cost (n : Int) : Nat := 5 * n.toNat + 3

/-- The fuel of `main k`: the call at `k`, and the program's own eight steps. -/
def mainCost (k : Int) : Nat := cost k + 8

/-- The namespace of the cell's invariant. -/
abbrev taskN : Namespace := nroot.@"task"

/-- The namespace of the main thread's commitment to return. -/
abbrev returnN : Namespace := nroot.@"return"

/-! ## The cell -/

section Cell
variable {S : Sig}

/-- The calls of `t` at every argument `n` and bill `D`: a thread `j` pays for a call at `n` with
`cost n` units of fuel of each obligation of `D`, and gets `()` and its bill back. -/
abbrev callsOf (t : Val) : S.Code :=
  code(∀ n : Int, ∀ D : OblIds, known(l{{ thCarriers j D ∗ Obl.fuels D (cost n : Measure) }}
    hl(v(&t) #n) @ j ; ⊤ l{{ v, ⌜v = hl_val(#())⌝ ∗ thCarriers j D }}))

/-- The cell `l` holds a task each call of which is known. -/
abbrev taskCell (l : Loc) : S.Code := code(∃ t : Val, l ↦ t ∗ □ callsOf t)

end Cell

/-! ## The specifications -/

section Spec
variable {S : Sig}

/-- The calls of the task of the cell `l` are known from the cell's invariant, by coinduction over
every argument and bill at once: after the β-step, paid from the bill, the task at `n ≤ 0`
returns, and at `n > 0` it puts itself in the cell, closes the cell with its own calls by the
hypothesis of the coinduction, and calls what it took at `n - 1`. -/
theorem task_known (l : Loc) (n : Int) (D : OblIds) :
    inv taskN (taskCell l) ⊢ known(l{{ thCarriers j D ∗ Obl.fuels D (cost n : Measure) }}
      hl(v(&(task l)) #n) @ j ; ⊤ l{{ v, ⌜v = hl_val(#())⌝ ∗ thCarriers j D }}) := by
  refine Sig.known_cofix_map_pure_step_triple (R := fun _ => S.inv taskN (taskCell l))
    (E := fun _ => ⊤) (e := fun x : Int × OblIds => hl(v(&(task l)) #(x.1)))
    (p := fun x j => code(thCarriers j x.2 ∗ Obl.fuels x.2 (cost x.1 : Measure)))
    (q := fun x j v => code(⌜v = hl_val(#())⌝ ∗ thCarriers j x.2))
    (fun G _ hself x C i {r g} => ?_) (fun _ => purePrimStep_of_pureExecCtx trivial) (n, D)
  obtain ⟨n, D⟩ := x
  dsimp only
  iintro %Φ ⟨#Hinv, HD, HF⟩ HΦ
  by_cases hn : n ≤ 0
  · icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 2) (by unfold cost; omega) $$ HF with ⟨HF1, HF⟩
    iexists D, ∅
    isplitl [HD HF1]
    · iapply stepPre_nil $$ HD HF1
    iintro ⟨HT, HD, -⟩
    lwp_pure
    rw [decide_eq_true hn]
    lwp_pure
    lwp_value
    imodintro
    iapply HΦ
    iframe HT HD
    ipureintro
    rfl
  icases Obl.fuels_add_nat D (m₁ := 5) (m₂ := cost (n - 1)) (by unfold cost; omega) $$ HF
    with ⟨HF, HFc⟩
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 4) rfl $$ HF with ⟨HF1, HF⟩
  iexists D, ∅
  isplitl [HD HF1]
  · iapply stepPre_nil $$ HD HF1
  iintro ⟨HT, HD, -⟩
  lwp_pure
  rw [decide_eq_false hn]
  lwp_pures
  lwp_bind hl(xchg(#l, v(&(task l))))
  iinv Hinv with ⟨%t, Hl, #Ht⟩ Hclose
  lwp_xchg
  lwp_value
  imodintro
  imod Hclose $$ [Hl]
  · iexists task l
    iframe Hl
    imodintro
    iintro %n' %D'
    iapply hself (n', D') $$ Hinv
  imodintro
  lwp_apply Ht $$ %(n - 1) %D [$HD $HFc]
  iexact HΦ

/-- `main k` returns `()`, its steps paid by the bill `D` of the thread with `mainCost k` units of
fuel of each obligation of `D`. The cell's invariant is allocated once the cell holds the task,
closed by the task's calls (`task_known`), which are known: the specification is at what is
known. -/
theorem main_spec (i : ThreadId) (D : OblIds) (k : Int) :
    l{{ thCarriers i D ∗ Obl.fuels D (mainCost k : Measure) }}
      (main k) @ S.known ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D }} := by
  lwp_start
  iintro ⟨HD, HF⟩ HΦ
  icases Obl.fuels_add_nat D (m₁ := 8) (m₂ := cost k) (by unfold mainCost; omega) $$ HF
    with ⟨HF, HFc⟩
  unfold main
  lwp_alloc l with Hl
  lwp_pures
  lwp_store
  iapply Sig.fupd_glwp
  imod Sig.inv_alloc_self taskN (taskCell l) $$ [Hl] with #Hinv
  · iintro #Hinv
    iexists task l
    iframe Hl
    imodintro
    iintro %n %D'
    iapply task_known l n D' $$ Hinv
  imodintro
  lwp_pures
  lwp_bind hl(!#l)
  iinv Hinv with ⟨%t, Hl, #Ht⟩ Hclose
  lwp_load
  lwp_value
  imodintro
  imod Hclose $$ [Hl]
  · iexists t
    iframe Hl Ht
  imodintro
  lwp_apply Ht $$ %k %D [$HD $HFc] with %v ⟨HT, %hv, HD⟩
  subst hv
  iapply HΦ
  iframe HT HD

end Spec

/-! ## The runs -/

/-- The thread `i` returns `()`: eventually it has returned `()`. -/
def returnsUnit (i : ThreadId) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val hl_val(#())))

/-! ## The premise of the adequacy theorems -/

/-- The initial state: the empty heap. -/
abbrev σ0 : State := ⟨∅⟩

section Premise
variable {S : Sig}

/-- The premise of the main thread at the initial state: its commitment `kr` to return `()` is
allocated as a finally, with the fuel of `main k` at layer `0`, which guarantees that it returns
`()`; and from the finally the main thread runs `main k` and terminates with `()`. -/
theorem main_pre (k : Int) :
    threadExpr 0 [] (main k) ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
      |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] returnsUnit 0) ∗ P ∗
        (P -∗ |={⊤}=>m LWP (main k) @ 0
          {{ lwp.liftTerm 0 fun _ v => iprop(⌜v = hl_val(#())⌝) }}) := by
  iintro HT HA HK HD - -
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) ∅ ∅ 0 (mainCost k : Measure) $$ [] HK HD with
    ⟨%kr, -, HK, HD, Hkr, Fkr, -, Akr⟩
  · iapply Par.le_thread
  imod Akr $$ %⊤ %0 %returnN %code(exits hl_val(#()) @ 0) with Hfr
  imodintro
  iexists 1, finallyI 0 returnN kr 1 (exits hl_val(#()) @ 0)
  isplitr
  · unfold returnsUnit
    iapply IntoGuarAt.into_guar
  iframe Hfr
  iintro Hfr
  imodintro
  iapply Sig.glwp_mupd
  ihave Fkr := Obl.fuels_singleton kr 0 _ $$ Fkr
  iapply main_spec 0 {kr} k [] $$ [$HT $HD $Fkr]
  iintro ⟨HT, -⟩
  imod Sig.terminate_finally 0 ⊤ hl_val(#()) kr 0 returnN $$ HT HA HK Hkr Hfr with ⟨-, Hdone⟩
  imodintro
  isplitl
  · iexact Hdone
  ipureintro
  rfl

end Premise

/-! ## Adequacy -/

/-- Safety of the callback: in every fair behavior from the program alone, no thread is ever
stuck, and the main thread, once it has returned, has returned `()`. -/
theorem safety (k : Int) (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = ([main k], σ0)) :
    safetyIris 0 (fun _ v => v = hl_val(#())) τ :=
  (Sig.plwp_adequacy_temporal_safety_main (S := heapSig) (fun v => v = hl_val(#())) (main_pre k)
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩).2

/-- Liveness of the callback: in every fair behavior from the program alone, the main thread
returns `()`. -/
theorem liveness (k : Int) (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = ([main k], σ0)) :
    returnsUnit 0 τ :=
  Sig.plwp_adequacy_temporal_main (S := heapSig) (main_pre k)
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

/-- Liveness and safety of the callback, on the same fair behaviors. -/
theorem liveness_safety (k : Int) (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = ([main k], σ0)) :
    returnsUnit 0 τ ∧ safetyIris 0 (fun _ v => v = hl_val(#())) τ :=
  Sig.plwp_adequacy_temporal_safety_main (S := heapSig) (fun v => v = hl_val(#())) (main_pre k)
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

end Lantana.HeapLang.Examples.Callback

end

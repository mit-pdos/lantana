/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.FlagSpec
public import Lantana.HeapLang.Examples.TaskQueue
public import Lantana.HeapLang.Examples.World

/-! # A client of the task queue: a reentrant task

The client of §7.3 of the paper: the main thread creates a task queue (whose worker thread is
forked) and a flag, picks a number `n`, and runs the task `decrReentrant ((q, x), n)`, which puts
itself back into the queue `n` times (decrementing `n`) and then sets the flag; the main thread
waits on the flag and returns its value `1`.

## Layers, ranks and measures

The task queue is at layer `ℓq = 2` (its tasks at layer `1 < ℓq`), the flag's obligation `k` at
`ℓf = ℓq.succ.succ` (the layer `putTask` asks of the queued obligations) and the main thread's
commitments at `ℓf.succ`, above the flag for the `wait`. The reentrancy is paid by the flag's
obligation itself: it is allocated with fuel `ℵ` before `n` is chosen, lowered to `n` once it is
known, and each re-enqueue pays one unit. The queue's tasks have the rank `taskRank` of `isFlag`
(two): the resource of the task at `n` (`decrRes`) holds the flag.

## The task

`decrReentrant_putSpec`: the task at every argument is client code against any `J` that contains
the queue's `putTask` (`TaskQueue.putSpec`), by coinduction (`lwp_cofix_indexed`; measure
`100 + (μ_set + μ_put)`); the recursive `putTask` is a call of its triples
(`TaskQueue.putSpec_call`), and the task at `n - 1` is stored as the floor of its judgment,
introduced from the flag's resources (`decrRes`, rank `taskRank`). `decrReentrant_spec`, the
direct call from the queue's handle, by closing (`TaskQueue.putSpec_close`). `main_spec`'s measure
is `100 + μ_init + μ_flagInit + μ_decr + μ_wait`.

## Adequacy

In the closed world `ExGF`: `TaskQueueClient.adequacy` (the main thread returns `1`, a flag gets
created that is `0` until it is `1` and then `1`, and a task queue gets created whose lock makes
release progress), through `lwp_adequacy_temporal`; `TaskQueueClient.safety_adequacy` through
`lwp_adequacy_safety`; and `TaskQueueClient.liveness_safety`. They depend only on the standard
axioms (checked in `LantanaTest.HeapLang.ExamplesQueue`).
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TaskQueueClient

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Flag (isFlagTr v1)
open Lantana.HeapLang.Examples.TicketLock (TicketLockG releaseProgress)
open Lantana.HeapLang.Examples.Queue (QueueG QueueName)
open Lantana.HeapLang.Examples.TaskQueue (isTaskQueue taskQueueTrSpec putMeasure putSpec taskQ)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal NoStepIndex.Lattice

/-! ## The program -/

/-- `rec f a := let q := fst (fst a); let x := snd (fst a); let n := snd a;
if n ≤ 0 then Flag.set x else TaskQueue.putTask q f ((q, x), n - 1)`. -/
def decrReentrant : Val :=
  hl_val(rec f a :=
    let q := fst(fst(a));
    let x := snd(fst(a));
    let n := snd(a);
    if n ≤ #0 then v(&Flag.set) x else v(&TaskQueue.putTask) q f ((q, x), n - #1))

/-- `λ _, let q := TaskQueue.init (); let x := Flag.init (); let n := chooseNat ();
decrReentrant ((q, x), n); let r := Flag.wait x; r`. -/
def main : Val :=
  hl_val(λ _,
    let q := v(&TaskQueue.init) #();
    let x := v(&Flag.init) #();
    let n := chooseNat();
    v(&decrReentrant) ((q, x), n);
    let r := v(&Flag.wait) x;
    r)

/-- The argument `((q, x), n)` of the task. -/
abbrev vArg (ql : Val) (x : Loc) (n : Int) : Val := hl_val(((&ql, #x), #n))

/-- The namespaces of the main thread's commitments: to return, and to create a flag and a
task queue. -/
def returnN : Namespace := nroot.@"return"
def flagN : Namespace := nroot.@"flag"

/-- The layer of the task queue. -/
abbrev ℓq : Layer := 2

/-- The layer of the flag's obligation. -/
abbrev ℓf : Layer := ℓq.succ.succ

/-- The tasks of the queue are at layer `1 < ℓq`. -/
theorem ℓq_cond : (1 : Layer) < ℓq := Ordinals.Ordinal.ofNat_lt_ofNat_iff.mpr (by decide)

theorem one_le_ℓf : (1 : Layer) ≤ ℓf :=
  (Ordinals.Ordinal.ofNat_le_ofNat_iff (m := 1) (n := 4)).mpr (by decide)

theorem one_le_ℓf_succ : (1 : Layer) ≤ ℓf.succ :=
  (Ordinals.Ordinal.ofNat_le_ofNat_iff (m := 1) (n := 5)).mpr (by decide)

/-! ## The specifications -/

section Task
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx] {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
  (F : FlagSpec GF flagTr tokenTr)

/-- The rank of the queue's tasks: that of the flag `F`. -/
abbrev taskRank : GF.I := Rank.succ F.rank

/-- The resource of the task at `n`: `n` units of fuel of the flag's obligation `k`, the flag's
token, `k` without children, and the flag. -/
abbrev decrRes (k : OblId) (x : Loc) (n : Int) : IProp GF :=
  iprop(Obl.fuel k ℓf (n.toNat : Measure) ∗ F.flagTk x k ∗ oblKids k ∅ ∗ F.isFlag x k ℓf)

variable [TicketLockG GF] [QueueG GF]

/-- The reentrant task as client code against any `J` that contains the queue's `putTask`
(`TaskQueue.putSpec`): with `n ≤ 0` it sets the flag, discharging its obligation `k`; else it
calls `putTask` with the task at `n - 1`, moving `k` into the queue at the price of one of its
`n` units of fuel, the task being stored as the floor of its judgment. By coinduction. -/
theorem decrReentrant_putSpec : ∃ μ : Measure, ∀ (ql : Val) (J : lwp.CallSpec Exp Val GF)
    [(putSpec (taskRank F) ql ℓq).Sub J] (i : ThreadId) (G : OblIds) (p : Parent) (K : OblIds)
    (k : OblId) (x : Loc) (n : Int) (C : List ECtxItem) (Φ : Val → IProp GF),
    threadExpr i C hl(v(&decrReentrant) v(&(vArg ql x n))) ∗ thKids i G ∗ thCarriers i G ∗
        ([∗set] g ∈ G, Obl.fuel g 1 μ) ∗ Par.kids p K ∗ ⌜{k} ⊆ K⌝ ∗ decrRes F k x n ∗
        (threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗ Par.kids p (K \ {k}) -∗
          Φ hl_val(#())) ⊢
      lWP[J] hl(v(&decrReentrant) v(&(vArg ql x n))) @ i {{ Φ }} := by
  obtain ⟨μs, hs⟩ := F.set_spec
  refine ⟨100 + (μs + putMeasure (taskRank F)), fun ql J _ i G p K k x n C Φ => ?_⟩
  refine lwp_cofix_indexed (s := .NotStuck) (J := J) (r := ⊥) (g := ⊥)
    (A := ThreadId × OblIds × Parent × OblIds × OblId × Loc × Int × List ECtxItem ×
      (Val → IProp GF))
    (I := fun (i, G, p, K, k, x, n, C, Φ) =>
      iprop(threadExpr i C hl(v(&decrReentrant) v(&(vArg ql x n))) ∗ thKids i G ∗
        thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 1 (100 + (μs + putMeasure (taskRank F)))) ∗
        Par.kids p K ∗ ⌜{k} ⊆ K⌝ ∗ decrRes F k x n ∗
        (threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗ Par.kids p (K \ {k}) -∗
          Φ hl_val(#()))))
    (i := fun (i, _) => i) (E := fun _ => ⊤)
    (e := fun (_, _, _, _, _, x, n, _) => hl(v(&decrReentrant) v(&(vArg ql x n))))
    (Φ := fun (_, _, _, _, _, _, _, _, Φ) => Φ) ?_ (i, G, p, K, k, x, n, C, Φ)
  rintro g' - hl ⟨i, G, p, K, k, x, n, C, Φ⟩
  have hG := fun c => (hl c).trans (lwp_base (s := .NotStuck) (J := J) (r := g') (g := g'))
  dsimp only
  iintro ⟨HT, HKi, HG, HF, HK, %hK, ⟨Fk, Htk, Kk, #Hflag⟩, HΦ⟩
  have hk : k ∈ K := hK k (LawfulSet.mem_singleton.mpr rfl)
  icases (Obl.fuel_add_set G _ 100 (μs + putMeasure (taskRank F))).mp $$ HF with ⟨HF, Fm⟩
  icases (Obl.fuel_add_set G _ μs (putMeasure (taskRank F))).mp $$ Fm with ⟨Fs, Fp⟩
  ihave HF := Obl.fuels_init G 100 _ $$ HF
  unfold decrReentrant
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  by_cases hn : n ≤ 0
  · -- Set the flag.
    simp only [hn, decide_true]
    lwp_step HT HG HF
    lwp_expr_simp
    imod Obl.fuel_layer_mono_set (ℓ₁ := 0) (ℓ₂ := 1) G μs (Ordinals.Ordinal.zero_le _) $$ Fs
      with Fs
    iapply hs i x G p K k ℓf C $$ [HT HG Fs HK Kk Htk]
    · iframe HT HG Fs HK Kk Htk Hflag
      ipureintro
      exact hk
    iintro ⟨HT, HG, HK, -⟩
    iapply HΦ
    iframe HT HKi HG
    rw [← OblIds.erase_eq_diff]
    iexact HK
  · -- Put the task at `n - 1`: the flag's obligation moves into the queue, and the task is
    -- stored as the floor of its judgment, proved from the coinduction hypothesis.
    simp only [hn, decide_false]
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_step HT HG HF
    lwp_expr_simp
    have hn' : n.toNat = 1 + (n - 1).toNat := by omega
    icases (Obl.fuel_add_nat k ℓf hn').mp $$ Fk with ⟨Fk1, Fk⟩
    rw [← decrReentrant.eq_def]
    iapply TaskQueue.putSpec_call (taskRank F) ql ℓq i G p K {k} decrReentrant
      (vArg ql x (n - 1)) C $$ [HT HKi HG Fp HK Fk1 Fk Htk Kk]
    · iframe HT HKi HG Fp HK
      isplitr
      · ipureintro
        exact hK
      isplitl [Fk1]
      · iapply BigSepS.bigSepS_singleton.mpr
        iexact Fk1
      unfold Task.isTask
      iexists 1
      isplitr
      · ipureintro
        exact ℓq_cond
      iexists 100 + (μs + putMeasure (taskRank F))
      imodintro
      unfold Task.taskAt
      iintro %i' %G' %p' %K' %C' ⟨HT', HKi', HG', HF', HK', %hK'⟩
      iapply hG (i', G', p', K', k, x, n - 1, C', _)
      dsimp only [decrRes]
      iframe HT' HKi' HG' HF' HK' Fk Htk Kk Hflag
      isplitr
      · ipureintro
        exact hK'
      iintro H
      iexact H
    · iintro ⟨HT, HKi, HG, HK⟩
      iapply HΦ
      iframe

end Task

section Spec
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [FairChoices Idx] [QueueG GF]
  {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)} (F : FlagSpec GF flagTr tokenTr)

/-- The persistent part of the task's argument: the flag and the task queue. -/
def isDecrReentrant (arg : Val) (γ : QueueName) (k : OblId) : IProp GF :=
  iprop(∃ (ql : Val) (x : Loc) (n : Int), ⌜arg = vArg ql x n⌝ ∧ F.isFlag x k ℓf ∗
    isTaskQueue (taskRank F) ql γ ℓq)

instance isDecrReentrant_persistent (arg : Val) (γ : QueueName) (k : OblId) :
    Persistent (isDecrReentrant F arg γ k) := by
  unfold isDecrReentrant; infer_instance

/-- The reentrant task, run directly from the handle of its queue. -/
theorem decrReentrant_spec : ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds)
    (p : Parent) (k : OblId) (K : OblIds) (γ : QueueName) (arg : Val) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&decrReentrant) v(&arg)) ∗ thKids i G ∗
          thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 1 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗
          (∃ (ql : Val) (x : Loc) (n : Int), ⌜arg = vArg ql x n⌝ ∗
            Obl.fuel k ℓf (n.toNat : Measure) ∗ F.flagTk x k ∗ isDecrReentrant F arg γ k) }}}
        hl(v(&decrReentrant) v(&arg)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ {k}) }}} := by
  obtain ⟨μ, ht⟩ := decrReentrant_putSpec F
  refine ⟨μ, fun i G p k K γ arg C => ?_⟩
  iintro %Φ !> ⟨HT, HKi, HG, HF, HK, %hk, Kk, %ql, %x, %n, %harg, Fk, Htk, #DRI⟩ HΦ
  subst harg
  iunfold isDecrReentrant at DRI
  icases DRI with ⟨%ql', %x', %n', %h, #Hflag, #ITQ⟩
  simp only [vArg, Val.pair.injEq, Val.lit.injEq, BaseLit.loc.injEq, BaseLit.int.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  iapply TaskQueue.putSpec_close (taskRank F) ql γ ℓq
  isplitr
  · iexact ITQ
  iapply ht ql (putSpec (taskRank F) ql ℓq) i G p K k x n C Φ
  unfold decrRes
  iframe HT HKi HG HF HK Fk Htk Kk Hflag HΦ
  ipureintro
  intro z hz
  rw [LawfulSet.mem_singleton] at hz
  subst hz
  exact hk

/-- What the main thread commits to: a flag and a task queue exist. -/
abbrev flagAndQueue : IProp GF :=
  iprop((∃ (x : Loc) (k : OblId) (ℓ : Layer), F.isFlag x k ℓ) ∗
    (∃ (ql : Val) (γ : QueueName) (ℓ : Layer), isTaskQueue (taskRank F) ql γ ℓ))

instance flagAndQueue_hasRank :
    HasRank (flagAndQueue F) (Rank.succ (Rank.succ (Rank.succ F.rank))) := by
  unfold flagAndQueue
  exact HasRank.mono RankLe.le

/-- On a thread with no fair choice, `main` returns `1` and keeps its commitment to create a flag
and a task queue. -/
theorem main_spec : ∃ μ : Measure, ∀ (i : ThreadId) (kl kc : OblId),
    (∀ f : Idx, (FairChoices.choice f).thread ≠ i) →
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&main) #()) ∗ thActive i ∗ thKids i {kl, kc} ∗
          thCarriers i {kl, kc} ∗ ([∗set] g ∈ ({kl, kc} : OblIds), Obl.fuel g ℓf.succ μ) ∗
          ⌜kl ≠ kc⌝ ∗ oblKids kl ∅ ∗ oblKids kc ∅ ∗ finallyI returnN kl 1 (exits v1 @ i) ∗
          finallyI flagN kc 1 (flagAndQueue F) }}}
        hl(v(&main) #()) @ i
      l{{{ (v : Val), RET v; threadExpr i [] hl(&v) ∗
        lwp.liftTerm i (fun _ v => iprop(⌜v = v1⌝)) v }}} := by
  obtain ⟨μti, hti⟩ := TaskQueue.init_spec (GF := GF) (taskRank F)
  obtain ⟨μfi, hfi⟩ := F.init_spec
  obtain ⟨μd, hd⟩ := decrReentrant_spec F
  obtain ⟨μfw, hfw⟩ := F.wait_spec
  refine ⟨100 + μti + μfi + μd + μfw, fun i kl kc hi => ?_⟩
  iintro %Φ !> ⟨HT, HA, HK, HG, HF, %hne, Hkl, Hkc, HFl, HFc⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Ffw⟩
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Fd⟩
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Ffi⟩
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Fti⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold main
  lwp_step HT HG HF
  lwp_expr_simp
  -- The task queue, at layer `ℓq`.
  lwp_bind hl(v(&TaskQueue.init) #()) HT
  imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0) μti (Ordinals.Ordinal.zero_le _) $$ Fti with Fti
  iapply hti (fun ql => taskQ (taskRank F) ql ℓq) i {kl, kc} ℓq _
    (fun ql γ => TaskQueue.runs_taskQ (taskRank F) ql γ ℓq) $$ [HT HK HG Fti]
  · iframe
    ipureintro
    exact Ordinals.Ordinal.le_of_lt ℓq_cond
  iintro %ql %γ ⟨HT, HK, HG, #ITQ⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  -- A container for the flag's obligation, at the flag's layer.
  imod Obl.new ⊤ (.thread i) {kl, kc} {kl, kc} ℓf (((7 : Nat) : Measure) + (μfi + μd))
    $$ [] HK HG with ⟨%g0, %hg0, HK, HG, Kg0, Ag0, Fg0, #Wg0⟩
  · iapply Par.le_thread
  icases (Obl.fuel_add g0 _ _ _).mp $$ Fg0 with ⟨F0, Fg0⟩
  icases (Obl.fuel_add g0 _ _ _).mp $$ Fg0 with ⟨F0fi, F0d⟩
  imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0) μfi (Ordinals.Ordinal.zero_le _) $$ Ffi with Ffi
  imod Obl.fuel_layer_mono g0 (ℓ₁ := 0) μfi (Ordinals.Ordinal.zero_le _) $$ F0fi with F0fi
  -- The flag, with fuel `ℵ` for its obligation: `n` is not known yet.
  lwp_bind hl(v(&Flag.init) #()) HT
  iapply hfi i (({kl, kc} : OblIds).insert g0) (.obl g0) ∅ ∅ ℓf ℵ _ $$ [HT HG Ffi F0fi Kg0]
  · iframe HT HG Kg0
    isplitl [Ffi F0fi]
    · iapply (OblIds.bigSepS_insert hg0).mpr
      iframe
    · iapply Par.le_obl (ℓq := ℓf) g0 (Ordinals.Ordinal.le_refl _) $$ Wg0
  iintro %x %k ⟨HT, HG, -, Kg0, -, Hkk, Fk, Htk, #Hflag⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  -- Keep the commitment: the flag and the task queue exist.
  imod finallyI_discharge (E := ⊤) (.thread i) (({kl, kc} : OblIds).insert g0)
    (fun _ _ => CoPset.mem_full) (by simp) $$ HK Hkc HFc [] with ⟨-, HK, #Dc⟩
  · isplitl
    · iexists x, k, ℓf
      iexact Hflag
    · iexists ql, γ, ℓq
      iexact ITQ
  imod Th.carriers_erase_discharged ⊤ i _ kc $$ HG Dc with HG
  have hkc : ∀ z, z ∈ (({kl, kc} : OblIds).insert g0).erase kc ↔ z ∈ ({kl} : OblIds).insert g0 := by
    intro z
    simp at hg0 ⊢
    grind
  ihave HG := Th.carriers_congr hkc $$ HG
  ihave HK := Par.kids_congr hkc $$ HK
  ihave HF := Obl.fuels_subset _ (B := {kl}) (fun z hz => by simp_all) $$ HF
  icases Obl.fuels_add 7 90 _ $$ HF with ⟨HF7, HF⟩
  ihave HF7 := Obl.fuels_insert _ g0 ℓf _ $$ F0 HF7
  lwp_step HT HG HF7
  lwp_step HT HG HF7
  lwp_expr_simp
  -- Choose `n`.
  lwp_bind hl(chooseNat()) HT
  icases Obl.fuels_add 1 4 _ $$ HF7 with ⟨HF1, HF7⟩
  iapply lwp_chooseNat (G := ({kl} : OblIds).insert g0) (R := ∅) hi $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %n ⟨HT, ⟨HG, -⟩⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF7
  lwp_step HT HG HF7
  lwp_expr_simp
  lwp_step HT HG HF7
  lwp_step HT HG HF7
  lwp_expr_simp
  -- The task, with the flag's obligation `k` and fuel `n` for it.
  lwp_bind hl(v(&decrReentrant) v(&(vArg ql x n))) HT
  have hg0' : g0 ∉ ({kl} : OblIds) := fun h => hg0 (by simp_all)
  ihave Fd := BigSepS.bigSepS_subseteq (Y := ({kl} : OblIds)) (fun z hz => by simp_all) $$ Fd
  imod Obl.fuel_layer_mono_set {kl} μd one_le_ℓf_succ $$ Fd with Fd
  imod Obl.fuel_layer_mono g0 μd one_le_ℓf $$ F0d with F0d
  imod Obl.fuel_mono k ℓf (μ₁ := (((n : Int).toNat : Nat) : Measure))
    (Ordinals.Ordinal.le_of_lt (Measure.rep_large_lt _ _ _)) $$ Fk with Fk
  iapply hd i (({kl} : OblIds).insert g0) (.obl g0) k ((∅ : OblIds).insert k) γ (vArg ql x n) _
    $$ [HT HK HG Fd F0d Kg0 Hkk Fk Htk]
  · iframe HT HK HG Kg0 Hkk
    isplitl [Fd F0d]
    · iapply (OblIds.bigSepS_insert hg0').mpr
      iframe
    isplitr
    · ipureintro
      exact Std.ExtTreeSet.mem_insert_self
    iexists ql, x, n
    iframe Fk Htk
    isplitr
    · ipureintro
      rfl
    unfold isDecrReentrant
    iexists ql, x, n
    isplitr
    · ipureintro
      rfl
    iframe Hflag ITQ
  iintro ⟨HT, HK, HG, Kg0⟩
  -- The container is empty: discharge it.
  imod Obl.discharge_leaf ⊤ (.thread i) _ g0 Std.ExtTreeSet.mem_insert_self $$ HK [Kg0] Ag0
    with ⟨HK, #D0⟩
  · iapply Par.kids_congr _ $$ Kg0
    intro z
    simp
  imod Th.carriers_erase_discharged ⊤ i _ g0 $$ HG D0 with HG
  have hg0e : ∀ z, z ∈ (({kl} : OblIds).insert g0).erase g0 ↔ z ∈ ({kl} : OblIds) := by
    intro z
    simp at hg0' ⊢
    grind
  ihave HG := Th.carriers_congr hg0e $$ HG
  ihave HK := Par.kids_congr hg0e $$ HK
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  -- Wait for the flag, above its layer.
  lwp_bind hl(v(&Flag.wait) #x) HT
  ihave Ffw := BigSepS.bigSepS_subseteq (Y := ({kl} : OblIds)) (fun z hz => by simp_all) $$ Ffw
  iapply hfw i x {kl} k ℓf _ $$ [HT HG Ffw]
  · iframe HT HG Ffw
    iexact Hflag
  iintro ⟨HT, HG, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  unfold v1
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  iapply lwp_value_mupd'.mpr
  imod threadExpr_terminate_finally i ⊤ hl_val(#1) kl returnN (fun _ _ => CoPset.mem_full)
    $$ HT HA HK Hkl HFl with ⟨HT, #Hd⟩
  imodintro
  iapply HΦ
  iframe HT
  unfold lwp.liftTerm
  isplitl
  · iexact Hd
  · ipureintro
    rfl

/-- The commitments of the main thread `i` and its resources. -/
def mainRes (i : ThreadId) (μ : Measure) : IProp GF :=
  iprop(∃ kl kc : OblId, finallyI returnN kl 1 (exits v1 @ i) ∗
    finallyI flagN kc 1 (flagAndQueue F) ∗
    (thActive i ∗ thKids i {kl, kc} ∗ thCarriers i {kl, kc} ∗ oblKids kl ∅ ∗ oblKids kc ∅ ∗
      ⌜kl ≠ kc⌝ ∗ [∗set] g ∈ ({kl, kc} : OblIds), Obl.fuel g ℓf.succ μ))

instance mainRes_hasRank (i : ThreadId) (μ : Measure) :
    HasRank (mainRes F i μ) (Rank.succ (Rank.succ (Rank.succ (Rank.succ F.rank)))) := by
  unfold mainRes
  exact HasRank.mono RankLe.le

/-- The postcondition of the main thread. -/
abbrev mainPost : ThreadId → Val → IProp GF := fun _ v => iprop(⌜v = v1⌝)

/-- From the main thread's token, its running handle, and its empty node and bill: its
commitments, and its `lWP` from them. -/
theorem main_pre (i : ThreadId) (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ i) :
    (threadExpr i [] hl(v(&main) #()) : IProp GF)
      ⊢ thActive i -∗ thKids i ∅ -∗ thCarriers i ∅ -∗
      |={⊤}=>m ∃ μ : Measure, mainRes F i μ ∗
        (mainRes F i μ -∗
          |={⊤}=>m lWP hl(v(&main) #()) @ i; ⊤ {{ lwp.liftTerm i mainPost }}) := by
  obtain ⟨μ, hmain⟩ := main_spec F
  iintro HT HA HK HG
  imod untilI_alloc (E := ⊤) (.thread i) ∅ ∅ ℓf.succ μ $$ [] HK HG with
    ⟨%kl, -, HK, HG, Hkl, Fkl, -, Akl⟩
  · iapply Par.le_thread
  imod Akl $$ %⊤ %returnN %iprop(True) %(exits v1 @ i) %_ %_ %_ %inferInstance %inferInstance
    %inferInstance [] with Ul
  · ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread i) _ _ ℓf.succ μ $$ [] HK HG with
    ⟨%kc, %hkc, HK, HG, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %flagN %iprop(True) %(flagAndQueue F) %_ %_ %_ %inferInstance
    %inferInstance %inferInstance [] with Uc
  · ipureintro
    trivial
  have hne : kl ≠ kc := by
    rintro rfl
    exact hkc Std.ExtTreeSet.mem_insert_self
  imodintro
  iexists μ
  have hpair : ∀ z, z ∈ (((∅ : OblIds).insert kl).insert kc) ↔ z ∈ ({kl, kc} : OblIds) := by
    intro z
    simp
    grind
  isplitl [Ul Uc HA HK HG Hkl Hkc Fkl Fkc]
  · unfold mainRes finallyI
    iexists kl, kc
    iframe Ul Uc HA Hkl Hkc
    isplitl [HK]
    · iapply Par.kids_congr hpair $$ HK
    isplitl [HG]
    · iapply Th.carriers_congr hpair $$ HG
    isplitr
    · ipureintro
      exact hne
    iapply (bigSepS_pair hne).mpr
    iframe
  iintro HP
  unfold mainRes
  icases HP with ⟨%kl, %kc, HFl, HFc, HA, HK, HG, Hkl, Hkc, %hne, HF⟩
  imodintro
  iapply hmain i kl kc hi $$ [HT HA HK HG HF Hkl Hkc HFl HFc]
  · iframe
    ipureintro
    exact hne
  iintro %v ⟨-, Hd⟩
  iexact Hd

end Spec

/-! ## Traces and the guarantee -/

section Guarantee

/-- The main thread `i` returns `1`, and a flag gets created that is `0` until it is `1` and
then stays `1`; in particular, the task chain run by the worker sets it. -/
def rMain (i : ThreadId) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val v1)) ∧ₜ ◇ₜ (∃ₜ x : Loc, isFlagTr x)

/-- Moreover, a task queue gets created whose lock makes release progress: whenever its lock
is held, it is eventually released. -/
def rQueue : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ (∃ₜ (next : Loc) (curr : Loc), releaseProgress next curr)

/-- What the commitments guarantee, over a flag that guarantees `flagTr`. -/
def gMain (flagTr : Loc → TrProp (EventCfg Exp State Empty)) (i : ThreadId) :
    TrProp (EventCfg Exp State Empty) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val v1)) ∧ₜ
    ◇ₜ ((∃ₜ x : Loc, flagTr x) ∧ₜ (∃ₜ ql : Val, taskQueueTrSpec ql)) ∧ₜ ⌜True⌝ₜ

theorem gMain_external_subset (i : ThreadId) :
    gMain Flag.flagTrSpec i ⊆ (rMain i ∧ₜ rQueue) := by
  intro τ ⟨hr, ⟨m, hm, ⟨⟨x, hx⟩, ⟨ql, hq⟩⟩, hbef⟩, _⟩
  obtain ⟨-, -, next, curr, -, hrp⟩ := TaskQueue.release_progress ql _ hq
  exact ⟨⟨hr, m, hm, ⟨x, Flag.flagTrSpec_external_subset x _ hx⟩, hbef⟩, m, hm,
    ⟨next, curr, hrp⟩, hbef⟩

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [QueueG GF] [FairChoices Idx]
  {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)} (F : FlagSpec GF flagTr tokenTr)

/-- A task queue exists: its value is trace-visible, its ghost names and layer are not. -/
theorem guar_exists_isTaskQueue :
    ⊢@{IProp GF} iprop(∃ (ql : Val) (γ : QueueName) (ℓ : Layer),
      isTaskQueue (taskRank F) ql γ ℓ) ⊨ₜ (∃ₜ ql : Val, taskQueueTrSpec ql) := by
  iapply guarAt_exists
  iintro %ql
  iapply guarAt_exists_ghost
  iintro %γ
  iapply guarAt_exists_ghost
  iintro %ℓ
  iapply TaskQueue.guar_isTaskQueueOf

/-- Inferred (`IntoGuarAt`), with the guarantees of the flag and of the task queue as instances:
the flag's location and the queue are trace-visible, the names and layers ghost. -/
theorem guar_mainRes (i : ThreadId) (μ : Measure) :
    ⊢@{IProp GF} mainRes F i μ ⊨ₜ gMain flagTr i := by
  have : IntoGuarAt (Rank.succ (Rank.succ (Rank.succ F.rank))) (flagAndQueue F)
      ((∃ₜ x : Loc, flagTr x) ∧ₜ (∃ₜ ql : Val, taskQueueTrSpec ql)) := inferInstance
  unfold mainRes gMain
  exact IntoGuarAt.into_guar

end Guarantee

/-! ## Adequacy -/

section Adequacy

/-- The initial pool: the main thread `0`. -/
abbrev tp0 : ThreadPool Exp := [hl(v(&main) #())]

/-- The initial state: the empty heap. -/
abbrev σ0 : State := ⟨∅⟩

/-- The initial resources and the `lWP` of the main thread, in the closed world (the common
part of the adequacy proofs). -/
theorem init {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
    (F : ∀ {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [HeapGS ExGF] [FairChoices Idx],
      FlagSpec ExGF flagTr tokenTr)
    {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [TemporalGS Exp State Empty ExGF]
    [FairChoices Idx] (hs : HeapStateGS ExGF)
    (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ 0) :
    letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
    ([∗list] j ↦ e ∈ tp0, threadExpr j [] e) ⊢
      ([∗list] j ∈ List.range tp0.length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) -∗
      |={⊤}=>m ∃ μ : Measure, mainRes F 0 μ ∗
        (mainRes F 0 μ -∗
          |={⊤}=>m [∗list] j ↦ e ∈ tp0,
            lWP e @ j; ⊤ {{ lwp.liftTerm j (mainPost (GF := ExGF)) }}) := by
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  iintro HT HG
  rw [show List.range (List.length tp0) = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HK, HG⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imod main_pre F 0 hi $$ HT HA HK HG with ⟨%μ, HP, Hwp⟩
  imodintro
  iexists μ
  iframe HP
  iintro HP
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

/-- Over any flag, in every fair behavior from the initial configuration, the commitments'
guarantee holds. -/
theorem gMain_of_isBehavior {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
    (F : ∀ {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [HeapGS ExGF] [FairChoices Idx],
      FlagSpec ExGF flagTr tokenTr)
    (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    gMain flagTr 0 τ := by
  refine lwp_adequacy_temporal (GF := ExGF) σ0 tp0 _ _ (TrProp.subset_refl _) τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit ?_
  intro _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  imod init F hs nofun $$ HT HG with ⟨%μ, HP, Hwp⟩
  imodintro
  iexists _, ⟨mainRes F 0 μ, HasRank.fits⟩
  isplitr
  · iapply guar_mainRes
  iframe

/-- In every fair behavior from the initial configuration, the main thread returns `1`, a flag
gets created that is `0` until it is `1` and then `1`, and a task queue gets created whose lock
makes release progress. -/
theorem adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ rQueue τ :=
  gMain_external_subset 0 τ (gMain_of_isBehavior Flag.spec τ hbeh hfair hpos hinit)

/-- Safety: in every fair behavior from the initial configuration, no thread is ever
stuck, and once the main thread has returned, its value is `1`. -/
theorem safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = v1) τ := by
  refine lwp_adequacy_safety (GF := ExGF) σ0 tp0 0 _ τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit (by decide) ?_
  intro _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplit
  · ipureintro
    exact fun _ => .rfl
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  imod init Flag.spec hs nofun $$ HT HG with ⟨%μ, HP, Hwp⟩
  iapply Hwp $$ HP

/-- Liveness and safety together, over the same fair behaviors. -/
theorem liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    (rMain 0 τ ∧ rQueue τ) ∧ safetyIris 0 (fun _ v => v = v1) τ :=
  ⟨adequacy τ hbeh hfair hpos hinit,
    safety_adequacy τ hbeh hfair hpos hinit⟩

end Adequacy

end Lantana.HeapLang.Examples.TaskQueueClient

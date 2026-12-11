/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Crash.Worker
public import LantanaTest.Crash.Reviver

/-! # A language whose threads crash: the closed systems and their liveness

`adequacy` and `revive_adequacy`: on every fairly scheduled behavior of
`[work N, kill]` and of `[work N, kill, revive]`, started alive, eventually the worker has
finished or is crashed. The worker's obligations, `k` and a chain of any length below it, are
allocated by `worker_obligations_alloc` and `chain_alloc`. See `docs/adequacy.md`, §6.
-/

@[expose] public noncomputable section

namespace LantanaTest.Crash

open Iris Iris.BI Iris.ProofMode Iris.Std
open Lantana
open scoped Lantana.TrProp
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)
open NoStepIndex (ghost_var_split ghost_var_alloc)

/-- Eventually the worker (thread `0`) has finished, or it is crashed. -/
def finishedOrCrashed : TrProp (EventCfg Exp St Empty) :=
  ◇ₜ TrProp.state fun σ tp => tp[0]? = some .ret ∨ σ = false

/-- What the finally on `k` guarantees: eventually the state fact of `doneOrCrashed`. -/
def gCrash : TrProp (EventCfg Exp St Empty) :=
  ◇ₜ TrProp.state fun σ tp => σ = false ∨ fin tp = true

theorem gCrash_external_subset : gCrash ⊆ finishedOrCrashed :=
  fun τ h => TrProp.eventually_mono (S := TrProp.state fun σ tp => σ = false ∨ fin tp = true)
    (TrProp.state_mono fun σ tp h => by
      rcases h with h | h
      · exact .inr h
      · refine .inl ?_
        unfold fin at h
        simpa using h) τ h

section Init
variable {GF : WorldSig} [InvGS GF] [InvDomain GF] [ModelGS Empty GF] [CrashGS GF]
  [FullDomain GF]

omit [InvDomain GF] [FullDomain GF] in
theorem guar_finallyI (k : OblId) :
    ⊢@{IProp GF} finallyI (oblN.@k) k 1 doneOrCrashed ⊨ₜ gCrash := by
  unfold gCrash
  exact IntoGuar.into_guar

omit [InvGS GF] [InvDomain GF] [CrashGS GF] [FullDomain GF] in
/-- An obligation whose children predicate is at hand is not one of a set whose children
predicates are at hand. -/
theorem kids_fresh (k : OblId) (c T : OblIds) (kids : OblId → OblIds) (Φ : OblId → IProp GF) :
    oblKids k c ∗ ([∗set] j ∈ T, Φ j ∗ oblKids j (kids j)) ⊢
      ⌜k ∉ T⌝ ∗ oblKids k c ∗ [∗set] j ∈ T, Φ j ∗ oblKids j (kids j) := by
  iintro ⟨Hk, HT⟩
  by_cases hk : k ∈ T
  · iexfalso
    icases BigSepS.bigSepS_elem_of_acc hk $$ HT with ⟨⟨-, Hk'⟩, -⟩
    iapply Par.kids_excl (.obl k) c (kids k) $$ Hk Hk'
  · iframe Hk HT
    ipureintro
    exact hk

omit [InvDomain GF] [FullDomain GF] in
/-- The finally and the children of a new obligation `k`, with those of `T`, make those of
`{k} ∪ T`. -/
theorem obligations_insert {k : OblId} {c T : OblIds} {kids : OblId → OblIds} (hk : k ∉ T) :
    finallyI (oblN.@k) k 1 doneOrCrashed ∗ oblKids k c ∗
      ([∗set] j ∈ T, finallyI (oblN.@j) j 1 doneOrCrashed ∗ oblKids j (kids j)) ⊢@{IProp GF}
      [∗set] j ∈ {k} ∪ T, finallyI (oblN.@j) j 1 doneOrCrashed ∗
        oblKids j (if j = k then c else kids j) :=
  sep_assoc.2.trans (BigSepS.bigSepS_fn_insert (Ψ := fun j K =>
    iprop(finallyI (oblN.@j) j 1 doneOrCrashed ∗ oblKids j K)) hk).2

omit [FullDomain GF] in
/-- A chain of `m` obligations below `q`, each a finally of `doneOrCrashed` in the namespace of
its obligation: the new children `c` of `q`, and the chain `T` hanging below `c`. -/
theorem chain_alloc (m : Nat) (q : OblId) :
    Wit.layer q 0 ⊢@{IProp GF} oblKids q ∅ -∗ |={⊤}=>m ∃ (c T : OblIds) (kids : OblId → OblIds),
      ⌜HangsBelow c T kids⌝ ∗ oblKids q c ∗
      [∗set] j ∈ T, finallyI (oblN.@j) j 1 doneOrCrashed ∗ oblKids j (kids j) := by
  induction m generalizing q with
  | zero =>
    iintro - Hq
    imodintro
    iexists ∅, ∅, fun _ => ∅
    iframe Hq
    isplitr
    · ipureintro
      exact ⟨fun _ h => h, fun _ _ _ h => h, fun _ h => .inl h⟩
    iapply BigSepS.bigSepS_empty.2
    iempintro
  | succ m ih =>
    iintro #W Hq
    imod untilI_alloc (E := ⊤) (.obl q) ∅ ∅ 0 1 $$ [] Hq [] with
      ⟨%k, -, Hq, -, Hkk, -, #Wk, Ak⟩
    · iapply Par.le_obl q (Std.IsPreorder.le_refl _) $$ W
    · iempintro
    imod Ak $$ %⊤ %(oblN.@k) %iprop(True) %doneOrCrashed %_ %_ %_ %inferInstance %inferInstance
      %inferInstance [] with Uk
    · ipureintro
      trivial
    imod ih k $$ Wk Hkk with ⟨%c, %T, %kids, %hT, Hkk, HT⟩
    icases kids_fresh k c T kids (fun j => finallyI (oblN.@j) j 1 doneOrCrashed)
      $$ [$Hkk $HT] with ⟨%hk, Hkk, HT⟩
    imodintro
    iexists {k}, {k} ∪ T, fun j => if j = k then c else kids j
    rw [OblIds.insert_empty]
    iframe Hq
    isplitr
    · ipureintro
      exact hT.insert hk
    iapply obligations_insert hk
    iframe HT Hkk
    unfold finallyI
    iexact Uk

omit [FullDomain GF] in
/-- The worker's obligations, from its initial pieces: `k` under thread `0` with the fuel of
`N + 1` steps, and a chain of `m` obligations below it, all finallies of `doneOrCrashed`. -/
theorem worker_obligations_alloc (N m : Nat) :
    thKids 0 ∅ ⊢@{IProp GF} thCarriers 0 ∅ -∗
      |={⊤}=>m ∃ (k : OblId) (c T : OblIds) (kids : OblId → OblIds), ⌜k ∉ T ∧ HangsBelow c T kids⌝ ∗
        thKids 0 {k} ∗ thCarriers 0 {k} ∗ Obl.fuels {k} ((N + 1 : Nat) : Measure) ∗
        finallyI (oblN.@k) k 1 doneOrCrashed ∗ oblKids k c ∗
        [∗set] j ∈ T, finallyI (oblN.@j) j 1 doneOrCrashed ∗ oblKids j (kids j) := by
  iintro Hk0 HB0
  imod untilI_alloc (E := ⊤) (.thread 0) ∅ ∅ 0 ((N + 1 : Nat) : Measure) $$ [] Hk0 HB0 with
    ⟨%k, -, Hk0, HB0, Hkk, Fk, #Wk, Ak⟩
  · iapply Par.le_thread
  imod Ak $$ %⊤ %(oblN.@k) %iprop(True) %doneOrCrashed %_ %_ %_ %inferInstance %inferInstance
    %inferInstance [] with Uk
  · ipureintro
    trivial
  imod chain_alloc m k $$ Wk Hkk with ⟨%c, %T, %kids, %hT, Hkk, HT⟩
  icases kids_fresh k c T kids (fun j => finallyI (oblN.@j) j 1 doneOrCrashed)
    $$ [$Hkk $HT] with ⟨%hk, Hkk, HT⟩
  imodintro
  iexists k, c, T, kids
  rw [OblIds.insert_empty]
  isplitr
  · ipureintro
    exact ⟨hk, hT⟩
  iframe Hk0 HB0 Hkk HT
  unfold finallyI
  iframe Uk
  iapply Obl.fuels_init {k} _ 0
  iapply BigSepS.bigSepS_singleton.mpr
  iexact Fk

omit [InvGS GF] [InvDomain GF] [ModelGS Empty GF] [FullDomain GF] in
/-- The ghost variable of the state splits in two halves. -/
theorem stVar_halves (b f : Bool) :
    stVar (GF := GF) 1 b f ⊢ stVar (Qp.half 1) b f ∗ stVar (Qp.half 1) b f := by
  have h := ghost_var_split (I := GF.I) (U := GF.U) (G := GF.G) (CrashGS.varName GF) (b, f)
    (Qp.half 1) (Qp.half 1)
  rw [Qp.half_add_half] at h
  exact wand_entails h

omit [InvGS GF] [InvDomain GF] [CrashGS GF] [FullDomain GF] in
/-- A terminated thread with the postcondition `True`. -/
theorem liftTerm_of_done (j : ThreadId) (v : Unit) :
    Th.done j ⊢@{IProp GF} lwp.liftTerm j (fun _ _ => iprop(True)) v := by
  iintro Hd
  unfold lwp.liftTerm
  iframe Hd

/-- The pool without the reviver: the worker and the killer. -/
abbrev tpKill (N : Nat) : ThreadPool Exp := [.work N, .kill]

omit [InvGS GF] [InvDomain GF] [ModelGS Empty GF] [FullDomain GF] in
/-- The state interpretation of an initial configuration: the worker, then threads that are not
workers. -/
theorem crashInterp_init (N : Nat) (rest : List Exp)
    (hrest : ∀ (j n : Nat), rest[j]? ≠ some (Exp.work n)) :
    stVar (GF := GF) (Qp.half 1) true false ⊢ crashInterp true (.work N :: rest) := by
  have hf : fin (.work N :: rest) = false := by simp [fin]
  iintro Hs
  iunfold crashInterp
  rw [hf]
  iframe Hs
  ipureintro
  refine ⟨fun j n hj => ?_, .inl ⟨N, rfl⟩⟩
  rcases j with _ | j
  · rfl
  · rw [List.getElem?_cons_succ] at hj
    exact (hrest j n hj).elim

/-- The worker's side of the initial resources: its obligations, the finally on `k` for
adequacy, the shared invariant and the worker's `lWP`. -/
theorem worker_init (N m : Nat) :
    stVar (GF := GF) (Qp.half 1) true false ⊢ thActive 0 -∗ thKids 0 ∅ -∗
      thCarriers 0 ∅ -∗ |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ gCrash) ∗ P.1 ∗
        (P.1 -∗ |={⊤}=>m ∃ (k : OblId) (S : OblIds) (kids : OblId → OblIds),
          ⌜HangsBelow {k} S kids⌝ ∗ inv invN (crashInv k S kids) ∗
          lWP (Exp.work N) @ 0; ⊤ {{ lwp.liftTerm 0 (fun _ _ => iprop(True)) }}) := by
  iintro Hv Ha0 Hk0 HB0
  imod worker_obligations_alloc N m $$ Hk0 HB0 with
    ⟨%k, %c, %T, %kids, %⟨hk, hT⟩, Hk0, HB0, HF, Uk, Hkk, HT⟩
  imodintro
  iexists _, ⟨finallyI (oblN.@k) k 1 doneOrCrashed, HasRank.fits⟩
  isplitr
  · iapply guar_finallyI
  iframe Uk
  iintro Uk
  imod inv_alloc invN ⊤ (crashInv k ({k} ∪ T) fun j => if j = k then c else kids j)
    $$ [Hv Ha0 Hk0 Uk Hkk HT] with #HI
  · iunfold crashInv
    iexists true, false
    iframe Hv
    simp only [crashProto]
    ileft
    iunfold workerObligations
    iframe Ha0 Hk0
    iapply obligations_insert hk
    iframe Uk Hkk HT
  imodintro
  iexists k, {k} ∪ T, fun j => if j = k then c else kids j
  iframe HI
  isplitr
  · ipureintro
    exact hT.insert hk
  iapply lwp_mono (liftTerm_of_done 0)
  iapply worker_spec k _ _ (hT.insert hk) $$ HI %N %{k} HB0 %(.inr rfl) HF

/-- The initial resources of `[work N, kill]`, the worker owing `m + 1` obligations: the worker's,
then the killer's `lWP`. -/
theorem init (N m : Nat) :
    stVar (GF := GF) (Qp.half 1) true false ⊢
      ([∗list] j ∈ List.range (tpKill N).length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) -∗
      |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ gCrash) ∗ P.1 ∗
        (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tpKill N,
          lWP e @ j; ⊤ {{ lwp.liftTerm j (fun _ _ => iprop(True)) }}) := by
  have hr : List.range (tpKill N).length = [0, 1] := rfl
  rw [hr]
  iintro Hv HT
  icases BigSepL.bigSepL_cons.mp $$ HT with ⟨⟨Ha0, Hk0, HB0⟩, HT⟩
  icases BigSepL.bigSepL_singleton.mp $$ HT with ⟨Ha1, Hk1, HB1⟩
  imod worker_init N m $$ Hv Ha0 Hk0 HB0 with ⟨%s, %P, #HG, HP, Hwp⟩
  imodintro
  iexists s, P
  iframe HG HP
  iintro HP
  imod Hwp $$ HP with ⟨%k, %S, %kids, %hF, #HI, Hw⟩
  imodintro
  iapply BigSepL.bigSepL_cons.mpr
  iframe Hw
  iapply BigSepL.bigSepL_singleton.mpr
  iapply lwp_mono (liftTerm_of_done 1)
  iapply killer_spec k S kids hF $$ HI Ha1 Hk1 HB1

/-- The pool with the reviver: the worker, the killer and the reviver. -/
abbrev tpRevive (N : Nat) : ThreadPool Exp := [.work N, .kill, .revive]

/-- The initial resources of `[work N, kill, revive]`, the worker owing `m + 1` obligations: the
worker's, then the killer's and the reviver's `lWP`s. -/
theorem init_revive (N m : Nat) :
    stVar (GF := GF) (Qp.half 1) true false ⊢
      ([∗list] j ∈ List.range (tpRevive N).length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) -∗
      |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ gCrash) ∗ P.1 ∗
        (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tpRevive N,
          lWP e @ j; ⊤ {{ lwp.liftTerm j (fun _ _ => iprop(True)) }}) := by
  have hr : List.range (tpRevive N).length = [0, 1, 2] := rfl
  rw [hr]
  iintro Hv HT
  icases BigSepL.bigSepL_cons.mp $$ HT with ⟨⟨Ha0, Hk0, HB0⟩, HT⟩
  icases BigSepL.bigSepL_cons.mp $$ HT with ⟨⟨Ha1, Hk1, HB1⟩, HT⟩
  icases BigSepL.bigSepL_singleton.mp $$ HT with ⟨Ha2, Hk2, HB2⟩
  imod worker_init N m $$ Hv Ha0 Hk0 HB0 with ⟨%s, %P, #HG, HP, Hwp⟩
  imodintro
  iexists s, P
  iframe HG HP
  iintro HP
  imod Hwp $$ HP with ⟨%k, %S, %kids, %hF, #HI, Hw⟩
  imodintro
  iapply BigSepL.bigSepL_cons.mpr
  iframe Hw
  iapply BigSepL.bigSepL_cons.mpr
  isplitl [Ha1 Hk1 HB1]
  · iapply lwp_mono (liftTerm_of_done 1)
    iapply killer_spec k S kids hF $$ HI Ha1 Hk1 HB1
  · iapply BigSepL.bigSepL_singleton.mpr
    iapply lwp_mono (liftTerm_of_done 2)
    iapply reviver_spec k S kids $$ HI Ha2 Hk2 HB2

end Init

/-- **Liveness of `[work N, kill]`.** On every behavior from the initial configuration, started
alive, on which the active threads are fairly scheduled, eventually the worker has finished or is
crashed. -/
theorem adequacy (N : Nat) (τ : Trace (EventCfg Exp St Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tpKill N, true)) :
    finishedOrCrashed τ := by
  refine lwp_adequacy_temporal (GF := CrashGF) true (tpKill N) gCrash finishedOrCrashed
    gCrash_external_subset τ hbeh hfair (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg))
    hpos hinit ?_
  intro _ _ _ _
  imod ghost_var_alloc (G := CrashGF.G) (true, false) with ⟨%γ, Hγ⟩
  letI : CrashGS CrashGF := { toTemporalGS := ‹_›, varName := γ }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), (fun _ _ => iprop(True))
  icases stVar_halves true false $$ Hγ with ⟨Hs, Hv⟩
  isplitl [Hs]
  · iapply crashInterp_init N [.kill] (fun j n h => by rcases j with _ | j <;> simp at h) $$ Hs
  iintro HT -
  ihave HT := init_threads_of_not_crashed (fun j => not_crashed_true _ j) $$ HT
  iapply init N N $$ Hv HT

/-- **Liveness of `[work N, kill, revive]`.** On every behavior from the initial configuration,
started alive, on which the active threads are fairly scheduled, eventually the worker has
finished or is crashed. -/
theorem revive_adequacy (N : Nat) (τ : Trace (EventCfg Exp St Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tpRevive N, true)) :
    finishedOrCrashed τ := by
  refine lwp_adequacy_temporal (GF := CrashGF) true (tpRevive N) gCrash finishedOrCrashed
    gCrash_external_subset τ hbeh hfair (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg))
    hpos hinit ?_
  intro _ _ _ _
  imod ghost_var_alloc (G := CrashGF.G) (true, false) with ⟨%γ, Hγ⟩
  letI : CrashGS CrashGF := { toTemporalGS := ‹_›, varName := γ }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), (fun _ _ => iprop(True))
  icases stVar_halves true false $$ Hγ with ⟨Hs, Hv⟩
  isplitl [Hs]
  · iapply crashInterp_init N [.kill, .revive]
      (fun j n h => by rcases j with _ | _ | j <;> simp at h) $$ Hs
  iintro HT -
  ihave HT := init_threads_of_not_crashed (fun j => not_crashed_true _ j) $$ HT
  iapply init_revive N N $$ Hv HT

/-! The theorems depend only on the standard axioms. -/

/--
info: 'LantanaTest.Crash.adequacy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

/--
info: 'LantanaTest.Crash.revive_adequacy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms revive_adequacy

end LantanaTest.Crash

/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.CrashWorker.Worker
public import Lantana.Examples.CrashWorker.Reviver
public import Lantana.ProgramLogic.Formula.Standard
public import Lantana.ProgramLogic.Adequacy.Temporal
public import Lantana.ProofMode.Guarantee

/-! # A language whose threads crash: the closed systems and their liveness

On every fairly scheduled behavior of `[work N, kill]` and of `[work N, kill, revive]`, started
alive, eventually the worker has finished or is crashed. The worker's obligations are `k` and a
chain below it (of length `N` in the closed theorems), finallies at any level, whose guarantee is
inferred. The closed world is the standard core over the ghost variable of the language and the
cells of the model and of the trace layer, with nothing added (`Core`, `level`, `theory`).
See `docs/adequacy.md`, §6.

## Main statements
`finishedOrCrashed`, `guar_finallyI_doneOrCrashed`, `chain_alloc`, `worker_obligations_alloc`,
`worker_init`, `init`, `init_revive`, `Core`, `level`, `theory`, `adequacy`, `revive_adequacy` -/

@[expose] public noncomputable section

namespace Lantana.CrashWorker

open Iris Iris.BI Iris.ProofMode Iris.Std ORA NoStepIndex NoStepIndex.Formula
open Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Ordinals (Ordinal)
open scoped Ordinals.Ordinal Lantana.TrProp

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

section Obligations
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [ModelIn Empty B]

theorem kids_fresh (k : OblId) (c T : OblIds) (kids : OblId → OblIds) (Φ : OblId → iProp B GF) :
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

end Obligations

section Init
variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  [FragmentIn handles.{3} S] [Handles L] {Ops : TyOps.{2}} [Connectives L (Ty.El (Ops := Ops))]
  [ModelIn Empty B] [TraceIn Exp St Empty B] [StVarIn B] {s : Ordinal.{0}} {G : L.Know}
  {J : LCallSpec B GF Exp Unit} {rh gh : LConf B GF Exp Unit → iProp B GF}

omit [FragmentIn handles.{3} S] [Handles L] in
/-- A finally of `doneOrCrashed` guarantees, at the level above, eventually its state fact;
inferred. -/
theorem guar_finallyI_doneOrCrashed (k : OblId) :
    ⊢ L.guarAt G (Rank.succ s) (L.finallyI s (oblN.@k) k 1 (Code.ofProp doneOrCrashed)) gCrash := by
  unfold gCrash
  exact IntoGuarAt.into_guar

omit [FragmentIn handles.{3} S] [Handles L] in
theorem obligations_insert {k : OblId} {c T : OblIds} {kids : OblId → OblIds} (hk : k ∉ T) :
    L.finallyI s (oblN.@k) k 1 (Code.ofProp doneOrCrashed) ∗ oblKids k c ∗
      ([∗set] j ∈ T, L.finallyI s (oblN.@j) j 1 (Code.ofProp doneOrCrashed) ∗
        oblKids j (kids j)) ⊢
      [∗set] j ∈ {k} ∪ T, L.finallyI s (oblN.@j) j 1 (Code.ofProp doneOrCrashed) ∗
        oblKids j (if j = k then c else kids j) :=
  sep_assoc.2.trans (BigSepS.bigSepS_fn_insert (Ψ := fun j K =>
    iprop(L.finallyI s (oblN.@j) j 1 (Code.ofProp doneOrCrashed) ∗ oblKids j K)) hk).2

omit [FragmentIn handles.{3} S] [Handles L] in
/-- A chain of `m` obligations below `q`, each a finally of `doneOrCrashed` in the namespace of
its obligation: the new children `c` of `q`, and the chain `T` hanging below `c`. -/
theorem chain_alloc (m : Nat) (q : OblId) :
    Wit.layer q 0 ⊢ oblKids q ∅ -∗ L.mupdAt G ⊤ ⊤ iprop(∃ (c T : OblIds) (kids : OblId → OblIds),
      ⌜HangsBelow c T kids⌝ ∗ oblKids q c ∗
      [∗set] j ∈ T, L.finallyI s (oblN.@j) j 1 (Code.ofProp doneOrCrashed) ∗
        oblKids j (kids j)) := by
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
    imod Level.finallyI_alloc (L := L) (G := G) (E := ⊤) (.obl q) ∅ ∅ 0 1 $$ [] Hq [] with
      ⟨%k, -, Hq, -, Hkk, -, #Wk, Ak⟩
    · iapply Par.le_obl q (Std.IsPreorder.le_refl _) $$ W
    · iempintro
    imod Ak $$ %⊤ %s %(oblN.@k) %(Code.ofProp doneOrCrashed) with Uk
    imod ih k $$ Wk Hkk with ⟨%c, %T, %kids, %hT, Hkk, HT⟩
    icases kids_fresh k c T kids
      (fun j => L.finallyI s (oblN.@j) j 1 (Code.ofProp doneOrCrashed))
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
    iexact Uk

omit [FragmentIn handles.{3} S] [Handles L] in
/-- The worker's obligations, from its initial pieces: `k` under thread `0` with the fuel of
`N + 1` steps, and a chain of `m` obligations below it, all finallies of `doneOrCrashed`. -/
theorem worker_obligations_alloc (N m : Nat) :
    thKids 0 ∅ ⊢ thCarriers 0 ∅ -∗ L.mupdAt G ⊤ ⊤ iprop(∃ (k : OblId) (c T : OblIds)
      (kids : OblId → OblIds), ⌜k ∉ T ∧ HangsBelow c T kids⌝ ∗
        thKids 0 {k} ∗ thCarriers 0 {k} ∗ Obl.fuels {k} ((N + 1 : Nat) : Measure) ∗
        L.finallyI s (oblN.@k) k 1 (Code.ofProp doneOrCrashed) ∗ oblKids k c ∗
        [∗set] j ∈ T, L.finallyI s (oblN.@j) j 1 (Code.ofProp doneOrCrashed) ∗
          oblKids j (kids j)) := by
  iintro Hk0 HB0
  imod Level.finallyI_alloc (L := L) (G := G) (E := ⊤) (.thread 0) ∅ ∅ 0
    ((N + 1 : Nat) : Measure) $$ [] Hk0 HB0 with ⟨%k, -, Hk0, HB0, Hkk, Fk, #Wk, Ak⟩
  · iapply Par.le_thread
  imod Ak $$ %⊤ %s %(oblN.@k) %(Code.ofProp doneOrCrashed) with Uk
  imod chain_alloc m k $$ Wk Hkk with ⟨%c, %T, %kids, %hT, Hkk, HT⟩
  icases kids_fresh k c T kids
    (fun j => L.finallyI s (oblN.@j) j 1 (Code.ofProp doneOrCrashed))
    $$ [$Hkk $HT] with ⟨%hk, Hkk, HT⟩
  imodintro
  iexists k, c, T, kids
  rw [OblIds.insert_empty]
  isplitr
  · ipureintro
    exact ⟨hk, hT⟩
  iframe Hk0 HB0 Hkk HT
  iframe Uk
  iapply Obl.fuels_init {k} _ 0
  iapply BigSepS.bigSepS_singleton.mpr
  iexact Fk

/-- The pool without the reviver: the worker and the killer. -/
abbrev tpKill (N : Nat) : ThreadPool Exp := [.work N, .kill]

omit [InvIn GF (Form S A)] [FragmentIn handles.{3} S] [Handles L]
  [Connectives L (Ty.El (Ops := Ops))] [ModelIn Empty B] [TraceIn Exp St Empty B] in
theorem crashInterp_init (N : Nat) (rest : List Exp)
    (hrest : ∀ (j n : Nat), rest[j]? ≠ some (Exp.work n)) :
    stVar (B := B) (GF := GF) (Qp.half 1) true false ⊢ crashInterp true (.work N :: rest) := by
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
adequacy, the shared invariant and the worker's judgment. -/
theorem worker_init (N m : Nat) :
    stVar (B := B) (GF := GF) (Qp.half 1) true false ⊢ thActive 0 -∗ thKids 0 ∅ -∗
      thCarriers 0 ∅ -∗ L.mupdAt G ⊤ ⊤ iprop(∃ (t : Ordinal.{0}) (P : iProp B GF),
        L.guarAt G t P gCrash ∗ P ∗
        (P -∗ L.mupdAt G ⊤ ⊤ iprop(∃ (k : OblId) (T : OblIds) (kids : OblId → OblIds),
          ⌜HangsBelow {k} T kids⌝ ∗ crashHandle L s k T kids ∗
          glwp L.bound (L.dec G) J rh gh 0 ⊤ (Exp.work N)
            (lwp.liftTerm 0 (fun _ _ => iprop(True)))))) := by
  iintro Hv Ha0 Hk0 HB0
  imod worker_obligations_alloc (L := L) (G := G) (s := s) N m $$ Hk0 HB0 with
    ⟨%k, %c, %T, %kids, %⟨hk, hT⟩, Hk0, HB0, HF, Uk, Hkk, HT⟩
  imodintro
  iexists Rank.succ s, L.finallyI s (oblN.@k) k 1 (Code.ofProp doneOrCrashed)
  isplitr
  · iapply guar_finallyI_doneOrCrashed
  iframe Uk
  iintro Uk
  ihave HC : crashInv L s k ({k} ∪ T) (fun j => if j = k then c else kids j)
    $$ [Hv Ha0 Hk0 Uk Hkk HT]
  · iunfold crashInv
    iexists true, false
    iframe Hv
    simp only [crashProto]
    ileft
    iunfold workerObligations
    iframe Ha0 Hk0
    iapply obligations_insert hk
    iframe Uk Hkk HT
  imod crashHandle_alloc L s G ⊤ k _ _ $$ HC with #HI
  imodintro
  iexists k, {k} ∪ T, fun j => if j = k then c else kids j
  iframe HI
  isplitr
  · ipureintro
    exact hT.insert hk
  iapply glwp_mono (lwp.liftTerm_of_done 0)
  iapply worker_spec k _ _ (hT.insert hk) $$ HI %N %{k} HB0 %(.inr rfl) HF

include Ops in
/-- The initial resources of `[work N, kill]`, the worker owing `m + 1` obligations, finallies at
the level zero: the worker's, then the killer's judgment. -/
theorem init (N m : Nat) :
    stVar (B := B) (GF := GF) (Qp.half 1) true false ⊢
      ([∗list] j ∈ List.range (tpKill N).length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) -∗
      L.mupdAt G ⊤ ⊤ iprop(∃ (t : Ordinal.{0}) (P : iProp B GF),
        L.guarAt G t P finishedOrCrashed ∗ P ∗
        (P -∗ L.mupdAt G ⊤ ⊤ iprop([∗list] j ↦ e ∈ tpKill N,
          glwp L.bound (L.dec G) J rh gh j ⊤ e (lwp.liftTerm j (fun _ _ => iprop(True)))))) := by
  have hr : List.range (tpKill N).length = [0, 1] := rfl
  rw [hr]
  iintro Hv HT
  icases BigSepL.bigSepL_cons.mp $$ HT with ⟨⟨Ha0, Hk0, HB0⟩, HT⟩
  icases BigSepL.bigSepL_singleton.mp $$ HT with ⟨Ha1, Hk1, HB1⟩
  imod worker_init (L := L) (G := G) (s := Rank.zero) (J := J) (rh := rh) (gh := gh) N m
    $$ Hv Ha0 Hk0 HB0 with ⟨%t, %P, #HG, HP, Hwp⟩
  imodintro
  iexists t, P
  iframe HP
  isplitr
  · iapply guarAt_weaken gCrash_external_subset $$ HG
  iintro HP
  imod Hwp $$ HP with ⟨%k, %T, %kids, %hF, #HI, Hw⟩
  imodintro
  iapply BigSepL.bigSepL_cons.mpr
  iframe Hw
  iapply BigSepL.bigSepL_singleton.mpr
  iapply glwp_mono (lwp.liftTerm_of_done 1)
  iapply killer_spec k T kids hF $$ HI Ha1 Hk1 HB1

/-- The pool with the reviver: the worker, the killer and the reviver. -/
abbrev tpRevive (N : Nat) : ThreadPool Exp := [.work N, .kill, .revive]

include Ops in
/-- The initial resources of `[work N, kill, revive]`, the worker owing `m + 1` obligations,
finallies at the level zero: the worker's, then the killer's and the reviver's judgments. -/
theorem init_revive (N m : Nat) :
    stVar (B := B) (GF := GF) (Qp.half 1) true false ⊢
      ([∗list] j ∈ List.range (tpRevive N).length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) -∗
      L.mupdAt G ⊤ ⊤ iprop(∃ (t : Ordinal.{0}) (P : iProp B GF),
        L.guarAt G t P finishedOrCrashed ∗ P ∗
        (P -∗ L.mupdAt G ⊤ ⊤ iprop([∗list] j ↦ e ∈ tpRevive N,
          glwp L.bound (L.dec G) J rh gh j ⊤ e (lwp.liftTerm j (fun _ _ => iprop(True)))))) := by
  have hr : List.range (tpRevive N).length = [0, 1, 2] := rfl
  rw [hr]
  iintro Hv HT
  icases BigSepL.bigSepL_cons.mp $$ HT with ⟨⟨Ha0, Hk0, HB0⟩, HT⟩
  icases BigSepL.bigSepL_cons.mp $$ HT with ⟨⟨Ha1, Hk1, HB1⟩, HT⟩
  icases BigSepL.bigSepL_singleton.mp $$ HT with ⟨Ha2, Hk2, HB2⟩
  imod worker_init (L := L) (G := G) (s := Rank.zero) (J := J) (rh := rh) (gh := gh) N m
    $$ Hv Ha0 Hk0 HB0 with ⟨%t, %P, #HG, HP, Hwp⟩
  imodintro
  iexists t, P
  iframe HP
  isplitr
  · iapply guarAt_weaken gCrash_external_subset $$ HG
  iintro HP
  imod Hwp $$ HP with ⟨%k, %T, %kids, %hF, #HI, Hw⟩
  imodintro
  iapply BigSepL.bigSepL_cons.mpr
  iframe Hw
  iapply BigSepL.bigSepL_cons.mpr
  isplitl [Ha1 Hk1 HB1]
  · iapply glwp_mono (lwp.liftTerm_of_done 1)
    iapply killer_spec k T kids hF $$ HI Ha1 Hk1 HB1
  · iapply BigSepL.bigSepL_singleton.mpr
    iapply glwp_mono (lwp.liftTerm_of_done 2)
    iapply reviver_spec k T kids $$ HI Ha2 Hk2 HB2

end Init

/-! ## The closed world -/

/-- The ghost state of the language in a base of the standard core, in its core. -/
instance StVarIn.baseOf {Core Res : Type 2} [UCMRA Core] [UCMRA Res] [StVarIn Core] :
    StVarIn (Sig.BaseOf Core Res) :=
  { toComponent := Sig.BaseOf.componentCore }

/-- The core of the closed base: the ghost variable of the language, the cells of the model,
with no fairness assumption, and those of the trace layer of the language. -/
def Core : Type 2 := StVarR × ModelR Empty × TraceR Exp St Empty

/-- Found in one step. -/
instance Core.instUCMRA : UCMRA Core := by unfold Core; infer_instance

/-- The ghost variable of the language in the core. -/
instance Core.stVarIn : StVarIn Core := by unfold Core; infer_instance

/-- The cells of the model in the core. -/
instance Core.modelIn : ModelIn Empty Core := by unfold Core; infer_instance

/-- The cells of the trace layer in the core. -/
instance Core.traceIn : TraceIn Exp St Empty Core := by unfold Core; infer_instance

/-- The level of the closed world: the standard core at `Core`, with no resource, ghost
constructor, node or ask added, at the rank `ω`. -/
abbrev level :=
  Sig.levelOf Exp Unit Core (ULift Unit) (fun _ => ULift Unit) .none .none ω .none

/-- The theory of the closed world: the standard validities, with none added. -/
abbrev theory : Theory level :=
  Sig.theoryOf Exp Unit Core (ULift Unit) (fun _ => ULift Unit) .none .none ω .none .none

/-- The initial element of the closed base, the whole of the ghost variable at the state alive
and not finished beside the initial element of the cells of the model and of the trace layer, is
initial under every bound, with the user's resource the whole ghost variable. -/
private theorem initial {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3}
    [InvIn GF U] (β : Bound Ordinal.{2}) (st : HistEntry Exp St Empty) :
    Initial (U := U) β (iprop(ownBaseIn (modelInit Empty 0) ∗ ownBaseIn (traceInit st) ∗
      stVar 1 true false) : iProp (Sig.BaseOf Core (ULift Unit)) GF) := by
  let v : StVarR := some (DFracAgree.mk (.own 1) ⟨(true, false)⟩)
  let b : Sig.BaseOf Core (ULift Unit) := (((v, modelInit Empty 0, traceInit st) : Core), unit)
  have hv : ✓ b :=
    ⟨⟨ghostVarAt_init_valid (true, false), modelInit_valid Empty 0, traceInit_valid st⟩,
      unit_valid⟩
  obtain ⟨w, hw⟩ := initial_ownBase (U := U) (GF := GF) (β := β) hv
  have hsplit : (ownBase b : iProp (Sig.BaseOf Core (ULift Unit)) GF) ⊢
      ownBaseIn (modelInit Empty 0) ∗ ownBaseIn (traceInit st) ∗ stVar 1 true false := by
    refine (ownOf_pair (c := Component.base) _ _).1.trans (sep_elim_left.trans ?_)
    refine (ownOf_pair _ _).1.trans ((sep_mono_right (ownOf_pair _ _).1).trans ?_)
    exact sep_comm.1.trans sep_assoc.1
  exact ⟨w, sep_mono_left hsplit w hw⟩

/-- Liveness of `[work N, kill]`: on every behavior from the initial configuration, started alive,
on which the active threads are fairly scheduled, eventually the worker has finished or is crashed.
-/
theorem adequacy (N : Nat) (τ : Trace (EventCfg Exp St Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tpKill N, true)) :
    finishedOrCrashed τ := by
  refine plwp_adequacy_temporal (Idx := Empty)
    (U := Form (Sig.nodesOf .none) (Sig.asksOf Exp Unit .none))
    (GF := Sig.GFOf Exp Unit .none .none fun _ => ULift Unit)
    (Rank.lt_succ_iff.2 (Rank.zero_le _)) (instLProgramRank.mono (Rank.zero_le _))
    (fun es => initial level.bound (true, tpKill N, es)) ?_
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩
  iintro Hγ HT -
  ihave HT := initPieces_of_not_crashed (fun j => not_crashed_true _ j) $$ HT
  imodintro
  iexists level.dec theory.known, fun _ _ => iprop(True)
  isplitr
  · ipureintro
    exact ⟨inferInstance, fun _ _ => fits_true _⟩
  icases ghostVarAt_halves $$ Hγ with ⟨Hs, Hv⟩
  iapply NoStepIndex.fupd_intro
  isplitl [Hs]
  · iapply crashInterp_init N [.kill] (fun j n h => by rcases j with _ | j <;> simp at h) $$ Hs
  iapply init (L := level) (G := theory.known) N N $$ Hv HT

/-- Liveness of `[work N, kill, revive]`: on every behavior from the initial configuration, started
alive, on which the active threads are fairly scheduled, eventually the worker has finished or is
crashed. -/
theorem revive_adequacy (N : Nat) (τ : Trace (EventCfg Exp St Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tpRevive N, true)) :
    finishedOrCrashed τ := by
  refine plwp_adequacy_temporal (Idx := Empty)
    (U := Form (Sig.nodesOf .none) (Sig.asksOf Exp Unit .none))
    (GF := Sig.GFOf Exp Unit .none .none fun _ => ULift Unit)
    (Rank.lt_succ_iff.2 (Rank.zero_le _)) (instLProgramRank.mono (Rank.zero_le _))
    (fun es => initial level.bound (true, tpRevive N, es)) ?_
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩
  iintro Hγ HT -
  ihave HT := initPieces_of_not_crashed (fun j => not_crashed_true _ j) $$ HT
  imodintro
  iexists level.dec theory.known, fun _ _ => iprop(True)
  isplitr
  · ipureintro
    exact ⟨inferInstance, fun _ _ => fits_true _⟩
  icases ghostVarAt_halves $$ Hγ with ⟨Hs, Hv⟩
  iapply NoStepIndex.fupd_intro
  isplitl [Hs]
  · iapply crashInterp_init N [.kill, .revive]
      (fun j n h => by rcases j with _ | _ | j <;> simp at h) $$ Hs
  iapply init_revive (L := level) (G := theory.known) N N $$ Hv HT

end Lantana.CrashWorker

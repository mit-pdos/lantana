/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.CrashGroup.Worker
public import Lantana.Extensions.CrashRegistry.Traces
public import Lantana.ProgramLogic.Formula.Standard
public import Lantana.ProgramLogic.Adequacy.Temporal

/-! # A group of workers crashed together: the closed system and its liveness

The start of the group, and the liveness of `[kill, work a, work b]`: on every fair run from the
live state, each worker eventually has returned or the state is `false`. It follows from the
registry's guarantee where the worker has not returned. The closed world is the standard core
over the list of the facts and the cells of the model and of the trace layer, with the four cells
of the registry as the user's resources and nothing else added (`Core`, `Res`, `level`,
`theory`). See `docs/adequacy.md`, §6.1.

## Main statements
`groupPool`, `eventuallyReturnedOrDead`, `eventuallyReturnedOrDead_of_spec`, `groupInterp_init`,
`init`, `Core`, `Res`, `level`, `theory`, `adequacy` -/

@[expose] public noncomputable section

namespace Lantana.CrashGroup

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap ORA NoStepIndex NoStepIndex.Formula
open Lantana.Model Lantana.CrashRegistry
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Ordinals (Ordinal)
open scoped Ordinals.Ordinal Lantana.TrProp

/-- The pool: the killer and two workers. -/
abbrev groupPool (a b : Nat) : ThreadPool Exp := [.kill, .work a, .work b]

/-- Eventually each worker has returned, or the state is `false`. -/
def eventuallyReturnedOrDead : TrProp (EventCfg Exp St Empty) :=
  fun τ => ∀ i, i = 1 ∨ i = 2 → (◇ₜ TrProp.state (ReturnedOrDead i)) τ

/-- Where the registry's reading always holds, each worker eventually has returned or the state is
`false`: where the worker has not returned, the link gives its promise `done i`, whose goal is
that reading. -/
theorem eventuallyReturnedOrDead_of_spec :
    (□ₜ groupReadings.spec : TrProp (EventCfg Exp St Empty)) ⊆ eventuallyReturnedOrDead := by
  intro τ h i hi
  by_cases hr : τ.now.cfg.1[i]? = some .ret
  · exact TrProp.eventually_intro τ (Or.inl hr)
  exact eventually_of_spec (G := groupReadings)
    (T := TrProp.state fun _ tp => tp[i]? ≠ some .ret) (fun t => t = .done i)
    (fun _ _ ⟨hl, hT⟩ => let ⟨k, hk⟩ := (hl i hi).resolve_left hT; ⟨k, _, hk, rfl⟩)
    (fun _ ht _ h => by subst ht; exact h)
    (fun τ ⟨hd, _⟩ => TrProp.eventually_intro τ (Or.inr hd)) τ ⟨TrProp.always_elim τ h, hr⟩

section Interp
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [FactsIn B]

theorem groupInterp_init (a b : Nat) :
    factsAuth (B := B) (GF := GF) [] ⊢ groupInterp true (groupPool a b) := by
  iintro Hf
  unfold groupInterp
  isplitr
  · ipureintro
    intro j n hj
    rcases j with _ | _ | _ | j <;> simp at hj
    · exact .inl rfl
    · exact .inr rfl
  iexists []
  iframe Hf
  ipureintro
  exact ⟨by simp, fun _ h => by simp at h⟩

end Interp

section Init
variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  [FragmentIn handles.{3} S] [Handles L] {Ops : TyOps.{2}} [Connectives L (Ty.El (Ops := Ops))]
  [ModelIn Empty B] [TraceIn Exp St Empty B] [FactsIn B]
  [Component (GenMap (GhostVarR (List Member))) B] [GhostMapIn Parent OblIds ParentMap B]
  [GhostMapIn OblId (Tag × Parent) OblMap B]
  [Component (GenMap (MonoList (DiscreteO (OblId × Tag)))) B] {G : L.Know}
  {J : LCallSpec B GF Exp Unit} {rh gh : LConf B GF Exp Unit → iProp B GF}

include Ops in
/-- The initial resources of `[kill, work a, work b]`: the group started with its promises
`done 1` and `done 2` at the level zero, its registry for the guarantee, and the threads'
judgments; worker `1`'s promise `mid 1` will hold `True`, worker `2`'s a unit of its fuel. -/
theorem init (a b : Nat) :
    ⊢@{iProp B GF}
      ([∗list] j ∈ List.range (groupPool a b).length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) -∗
      L.mupdAt G ⊤ ⊤ iprop(∃ (t : Ordinal.{0}) (P : iProp B GF),
        L.guarAt G t P (□ₜ groupReadings.spec) ∗ P ∗
        (P -∗ L.mupdAt G ⊤ ⊤ iprop([∗list] j ↦ e ∈ groupPool a b,
          glwp L.bound (L.dec G) J rh gh j ⊤ e (lwp.liftTerm j (fun _ _ => iprop(True)))))) := by
  have hr : List.range (groupPool a b).length = [0, 1, 2] := rfl
  rw [hr]
  iintro HT
  icases BigSepL.bigSepL_cons.mp $$ HT with ⟨⟨Ha0, Hk0, HB0⟩, HT⟩
  icases BigSepL.bigSepL_cons.mp $$ HT with ⟨⟨Ha1, Hk1, HB1⟩, HT⟩
  icases BigSepL.bigSepL_singleton.mp $$ HT with ⟨Ha2, Hk2, HB2⟩
  imod alloc (Y := groupS L Rank.zero) [1, 2] $$ [Ha1 Hk1 Ha2 Hk2] with ⟨%γ, Ho, Hm, Hks⟩
  · iapply BigSepL.bigSepL_cons.mpr
    iframe Ha1 Hk1
    iapply BigSepL.bigSepL_singleton.mpr
    iframe Ha2 Hk2
  icases BigSepL.bigSepL_cons.mp $$ Hks with ⟨Hkt1, Hks⟩
  icases BigSepL.bigSepL_singleton.mp $$ Hks with Hkt2
  icases promise_create_true (G := G) (E := ⊤) (Tag.done 1) (guar_groupS_left _ _)
    $$ Ho Hkt1 with ⟨Kp, Hcr⟩
  imod Obl.new ⊤ (.thread 1) ∅ ∅ ((groupS L Rank.zero).layer (.done 1))
    ((a + 1 : Nat) : Measure)
    $$ [] Kp HB1 with ⟨%k₁, -, Kp, HB1, Kk, Oa, F1, #W1⟩
  · iapply Par.le_thread
  imod Hcr $$ %k₁ Kp Kk Oa W1 with ⟨%-, Ho, Hkt1, Hown1, Hkd1, #U1⟩
  icases promise_create_true (G := G) (E := ⊤) (Tag.done 2) (guar_groupS_left _ _)
    $$ Ho Hkt2 with ⟨Kp, Hcr⟩
  imod Obl.new ⊤ (.thread 2) ∅ ∅ ((groupS L Rank.zero).layer (.done 2))
    ((b + 1 + 1 : Nat) : Measure)
    $$ [] Kp HB2 with ⟨%k₂, -, Kp, HB2, Kk, Oa, F2, #W2⟩
  · iapply Par.le_thread
  imod Hcr $$ %k₂ Kp Kk Oa W2 with ⟨%hk₂, Ho, Hkt2, Hown2, Hkd2, #U2⟩
  have hne : k₂ ≠ k₁ := fun h => by
    rw [h, get?_insert_eq rfl] at hk₂
    cases hk₂
  imod register (G := G) (E := ⊤) $$ Ho [] with #Hr
  · iapply (groupS_link _).2
    unfold linkOf
    isplitl
    · iright
      ipureintro
      exact ⟨k₁, by rw [get?_insert_ne hne, get?_insert_eq rfl]⟩
    · iright
      ipureintro
      exact ⟨k₂, get?_insert_eq rfl⟩
  imod memHandle_alloc G ⊤ γ $$ [Hm] with #HI
  · iunfold memInv
    ileft
    iexists [1, 2]
    iframe Hm
    unfold tieOf
    isplitl
    · ileft
      ipureintro
      simp
    · ileft
      ipureintro
      simp
  have hG : ⊢ L.guarAt G (Ordinal.succ (Ordinal.succ Rank.zero)) (registry (groupS L Rank.zero) γ)
      (□ₜ groupReadings.spec) :=
    guar_registry (Ordinal.lt_succ _)
  imodintro
  iexists Ordinal.succ (Ordinal.succ Rank.zero), registry (groupS L Rank.zero) γ
  isplitr
  · iapply hG
  iframe Hr
  iintro -
  imodintro
  rw [OblIds.insert_empty k₁, OblIds.insert_empty k₂]
  icases Obl.fuels_add (b + 1) 1 {k₂} $$ [F2] with ⟨F2, L2⟩
  · iapply Obl.fuels_init {k₂} _ ((groupS L Rank.zero).layer (.done 2))
    iapply BigSepS.bigSepS_singleton.mpr
    iexact F2
  iapply BigSepL.bigSepL_cons.mpr
  isplitl [Ha0 Hk0 HB0]
  · iapply glwp_mono (lwp.liftTerm_of_done 0)
    iapply killer_spec γ $$ Hr HI Ha0 Hk0 HB0
  iapply BigSepL.bigSepL_cons.mpr
  isplitl [Hown1 Hkt1 Hkd1 HB1 F1]
  · iapply glwp_mono (lwp.liftTerm_of_done 1)
    iapply worker_spec γ k₁ iprop(True) a $$ Hr HI U1 Hown1 Hkt1 Hkd1 HB1 [F1] []
    · iapply Obl.fuels_init {k₁} _ ((groupS L Rank.zero).layer (.done 1))
      iapply BigSepS.bigSepS_singleton.mpr
      iexact F1
    · itrivial
  iapply BigSepL.bigSepL_singleton.mpr
  iapply glwp_mono (lwp.liftTerm_of_done 2)
  iapply worker_spec γ k₂ (Obl.fuels {k₂} 1) b $$ Hr HI U2 Hown2 Hkt2 Hkd2 HB2 F2 L2

end Init

/-! ## The closed world -/

/-- The list of the facts in a base of the standard core, in its core. -/
instance FactsIn.baseOf {Core Res : Type 2} [UCMRA Core] [UCMRA Res] [FactsIn Core] :
    FactsIn (Sig.BaseOf Core Res) :=
  { toComponent := Sig.BaseOf.componentCore }

/-- The core of the closed base: the list of the facts, the cells of the model, with no fairness
assumption, and those of the trace layer of the language. -/
def Core : Type 2 := FactsR × ModelR Empty × TraceR Exp St Empty

/-- Found in one step. -/
instance Core.instUCMRA : UCMRA Core := by unfold Core; infer_instance

/-- The list of the facts in the core. -/
instance Core.factsIn : FactsIn Core := by unfold Core; infer_instance

/-- The cells of the model in the core. -/
instance Core.modelIn : ModelIn Empty Core := by unfold Core; infer_instance

/-- The cells of the trace layer in the core. -/
instance Core.traceIn : TraceIn Exp St Empty Core := by unfold Core; infer_instance

/-- The user's resources of the closed base: the four cells of the group's registry, the record
of the members, the children's records, the promises' records and the log, all in `Type`. -/
abbrev Res : Type 2 :=
  Sig.ResOf (GenMap (GhostVarR (List Member)) × GenMap (GhostMapR Parent OblIds ParentMap) ×
    GenMap (GhostMapR OblId (Tag × Parent) OblMap) × GenMap (MonoList (DiscreteO (OblId × Tag))))
    (ULift Unit) (ULift Unit)

/-- The level of the closed world: the standard core at `Core` and `Res`, with no ghost
constructor, node or ask added, at the rank `ω`. -/
abbrev level :=
  Sig.levelOf Exp Unit Core Res (fun _ => ULift Unit) .none .none ω .none

/-- The theory of the closed world: the standard validities, with none added. -/
abbrev theory : Theory level :=
  Sig.theoryOf Exp Unit Core Res (fun _ => ULift Unit) .none .none ω .none .none

/-- The initial element of the closed base, the whole authority of the empty list of the facts
beside the initial element of the cells of the model and of the trace layer, and the unit of the
user's resources, is initial under every bound, with the user's resource the list of the facts. -/
private theorem initial {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3}
    [InvIn GF U] (β : Bound Ordinal.{2}) (st : HistEntry Exp St Empty) :
    Initial (U := U) β (iprop(ownBaseIn (modelInit Empty 0) ∗ ownBaseIn (traceInit st) ∗
      factsAuth []) : iProp (Sig.BaseOf Core Res) GF) := by
  let f : FactsR := MonoList.auth (.own 1) (([] : List Fact).map DiscreteO.mk)
  let b : Sig.BaseOf Core Res := (((f, modelInit Empty 0, traceInit st) : Core), unit)
  have hv : ✓ b :=
    ⟨⟨monoListAt_init_valid [], modelInit_valid Empty 0, traceInit_valid st⟩, unit_valid⟩
  obtain ⟨w, hw⟩ := initial_ownBase (U := U) (GF := GF) (β := β) hv
  have hsplit : (ownBase b : iProp (Sig.BaseOf Core Res) GF) ⊢
      ownBaseIn (modelInit Empty 0) ∗ ownBaseIn (traceInit st) ∗ factsAuth [] := by
    refine (ownOf_pair (c := Component.base) _ _).1.trans (sep_elim_left.trans ?_)
    refine (ownOf_pair _ _).1.trans ((sep_mono_right (ownOf_pair _ _).1).trans ?_)
    exact sep_comm.1.trans sep_assoc.1
  exact ⟨w, sep_mono_left hsplit w hw⟩

/-- Liveness of `[kill, work a, work b]`: on every behavior from the initial configuration, started
alive, on which the active threads are fairly scheduled, each worker eventually has returned or the
state is `false`. -/
theorem adequacy (a b : Nat) (τ : Trace (EventCfg Exp St Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (groupPool a b, true)) : eventuallyReturnedOrDead τ := by
  refine eventuallyReturnedOrDead_of_spec τ (plwp_adequacy_temporal (Idx := Empty)
    (U := Form (Sig.nodesOf .none) (Sig.asksOf Exp Unit .none))
    (GF := Sig.GFOf Exp Unit .none .none fun _ => ULift Unit)
    (Rank.lt_succ_iff.2 (Rank.zero_le _)) (instLProgramRank.mono (Rank.zero_le _))
    (fun es => initial level.bound (true, groupPool a b, es)) ?_
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩)
  iintro Hf HT -
  ihave HT := initPieces_of_not_crashed (fun j => not_crashed_true _ j) $$ HT
  imodintro
  iexists level.dec theory.known, fun _ _ => iprop(True)
  isplitr
  · ipureintro
    exact ⟨inferInstance, fun _ _ => fits_true _⟩
  iapply NoStepIndex.fupd_intro
  isplitl [Hf]
  · iapply groupInterp_init a b $$ Hf
  iapply init (L := level) (G := theory.known) a b $$ HT

end Lantana.CrashGroup

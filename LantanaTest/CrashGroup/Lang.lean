/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! # A group of workers crashed together: the language, its world, its state interpretation

Workers `work n` with `n` steps of work left and a killer, over a boolean state "the workers are
alive"; a worker is crashed while the state is `false` (`instCrash`). The tags of the group's
promises (`Tag`), the closed world `GroupGF`, the facts recorded by the state interpretation
(`Fact`: the state is `false`, a thread has returned) and the state interpretation `groupInterp`.
See `docs/adequacy.md`, §6.1.
-/

@[expose] public noncomputable section

namespace LantanaTest.CrashGroup

open Iris Iris.BI Iris.ProofMode Iris.Std
open Ordinals Ordinal Lantana Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)

/-! ## The language -/

/-- The expressions: a worker with `n` steps of work left, the killer, the value. -/
inductive Exp where
  | work (n : Nat)
  | kill
  | ret
  deriving DecidableEq

/-- The state: the workers are alive. -/
abbrev St := Bool

/-- The steps of a thread. -/
inductive Step : Exp → St → Exp → St → Prop where
  /-- A worker works. -/
  | work (n : Nat) : Step (.work (n + 1)) true (.work n) true
  /-- A worker finishes. -/
  | finish : Step (.work 0) true .ret true
  /-- A crashed worker loops. -/
  | idle (n : Nat) : Step (.work n) false (.work n) false
  /-- The killer kills. -/
  | kill (b : St) : Step .kill b .ret false
  /-- The killer gives up. -/
  | giveUp (b : St) : Step .kill b .ret b

/-- The value of an expression: `ret` is the only one. -/
def Exp.toVal : Exp → Option Unit
  | .ret => some ()
  | _ => none

instance instLanguage : Language Exp St Empty Unit where
  primStep | (e, σ), _, (e', σ', efs) => Step e σ e' σ' ∧ efs = []
  toVal := Exp.toVal
  ofVal _ := .ret
  coe_of_toVal_eq_some {e _} h := by cases e <;> first | rfl | cases h
  toVal_coe _ := rfl
  val_stuck h := by
    obtain ⟨h, -⟩ := h
    cases h <;> rfl

/-- The trivial evaluation contexts. -/
instance instEvContext : EvContext Exp Unit where
  empty := ()
  comp _ _ := ()
  fill _ e := e
  fill_empty _ := rfl
  fill_comp _ _ _ := rfl
  fill_inj h := h

/-- A worker is crashed while the state is `false`. -/
instance instCrash : Crash Exp St Empty Unit where
  crashed e σ := (∃ n, e = .work n) ∧ σ = false
  crashed_not_val := by
    rintro _ _ ⟨⟨n, rfl⟩, -⟩
    rfl

/-- The language declares no fairness assumption. -/
instance : Fairness.Assumptions Empty Exp St := ⟨nofun, nofun⟩

/-- A step of the language. -/
theorem primStep_iff {e e' : Exp} {σ σ' : St} {es : List Empty} {efs : List Exp} :
    PrimStep.primStep (e, σ) es (e', σ', efs) ↔ Step e σ e' σ' ∧ efs = [] :=
  .rfl

/-! ## The tags and the facts -/

/-- The tags of the group's promises: `done i`, made at the start under thread `i`, and `mid i`,
made by worker `i` during its run under its promise `done i`. -/
inductive Tag where
  | done (i : ThreadId)
  | mid (i : ThreadId)

/-- The thread of a tag. -/
def Tag.thread : Tag → ThreadId
  | .done i => i
  | .mid i => i

/-- The facts that the state interpretation records: the state is `false`, thread `j` has
returned. -/
inductive Fact where
  | dead
  | ret (j : ThreadId)

/-! ## The closed world -/

/-- The functor of saved trace predicates of the language. -/
abbrev TrPredF : COFE.OFunctorPre :=
  DiscreteFunOF fun _ : Trace (EventCfg Exp St Empty) => LaterOF IdOF

/-- The contractivity of the functor of the record of the members, as `GhostVarG` expects it. -/
abbrev memberFContractive : RFunctorContractive (GhostVarF (List CrashRegistry.Member)) :=
  @instRFunctorContractiveProdOF _ _ OFunctor.constOF_RFunctorContractive
    instRFunctorContractiveAgreeRFOfOFunctorContractive

/-- The world: the temporal layer (slots 0–16 and 18–19), the facts (17) and the cameras of the
crash registry (20–22). -/
def GroupGF : BundledGFunctors.{0} := fun n =>
  match n with
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨ULiftOF (constOF CoPsetDisjL)⟩
  | 2 => ⟨ULiftOF (constOF (DisjointLeibnizSet PosSet))⟩
  | 3 => ⟨ULiftOF.{4} (CreditF Ordinal.{1})⟩
  | 4 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO Bool)) OblMap))⟩
  | 5 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO OblNames)) OblMap))⟩
  | 6 => ⟨ULiftOF.{4} (constOFP (Agree (DiscreteO Fuel)))⟩
  | 7 => ⟨ULiftOF.{4} (constOFP (Bank Fuel))⟩
  | 8 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO GName)) OblMap))⟩
  | 9 => ⟨ULiftOF.{4} (constOFP (BCred Fuel))⟩
  | 10 => ⟨ULiftOF (constOF (HeapView Parent (Agree (DiscreteO OblIds)) ParentMap))⟩
  | 11 => ⟨ULiftOF (constOF (HeapView ThreadId (Agree (DiscreteO ThreadStatus)) ThreadMap))⟩
  | 12 => ⟨ULiftOF.{4} (constOFP (MonoList (DiscreteO MEvent)))⟩
  | 13 => ⟨ULiftOF (constOF (MonoList (DiscreteO (Nat × RegEntry))))⟩
  | 14 => ⟨DFracAgree.DFracAgreeRF TrPredF⟩
  | 15 => ⟨ULiftOF (constOF (MonoList (DiscreteO (HistEntry Exp St Empty))))⟩
  | 16 => ⟨ULiftOF (constOF (HeapView ThreadId (Agree (DiscreteO OblIds)) ThreadMap))⟩
  | 17 => ⟨ULiftOF (constOF (MonoList (DiscreteO Fact)))⟩
  | 18 => ⟨ULiftOF (constOF (HeapView FairWitId (Agree (DiscreteO (Empty × Nat)))
      FairWitMap))⟩
  | 19 => ⟨ULiftOF (constOF (Empty → MonoNat))⟩
  | 20 => { F := ULiftOF (GhostVarF (List CrashRegistry.Member))
            contractive := @ULiftOF.instRFunctorContractive _ memberFContractive }
  | 21 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO (Tag × Parent))) OblMap))⟩
  | 22 => ⟨ULiftOF (constOF (MonoList (DiscreteO (OblId × Tag))))⟩
  | _ => ⟨constOFU Unit⟩

instance : WsatGpreS GroupGF where
  inv := ElemG.ofEq 0 (by unfold GroupGF; rfl)
  enabled := ElemG.ofEqLift 1 (by unfold GroupGF; rfl)
  disabled := ElemG.ofEqLift 2 (by unfold GroupGF; rfl)

instance : TlcGpreS GroupGF where
  elem := (ElemG.ofEq 3 (by unfold GroupGF; rfl)).ofLift

instance : InvGpreS GroupGF where
  toWsatGpreS := inferInstance
  toTlcGpreS := inferInstance

instance : OSatGpreS GroupGF where
  stateG := ⟨ElemG.ofEqLift 4 (by unfold GroupGF; rfl)⟩
  namesG := ⟨ElemG.ofEqLift 5 (by unfold GroupGF; rfl)⟩
  boundG := (ElemG.ofEq 6 (by unfold GroupGF; rfl) :
    ElemG GroupGF (ULiftOF.{4} (constOFP (Agree (DiscreteO Fuel))))).ofLift
  bankG := (ElemG.ofEq 7 (by unfold GroupGF; rfl) :
    ElemG GroupGF (ULiftOF.{4} (constOFP (Bank Fuel)))).ofLift

instance : OWitGpreS GroupGF where
  namesG := ⟨ElemG.ofEqLift 8 (by unfold GroupGF; rfl)⟩
  credG := (ElemG.ofEq 9 (by unfold GroupGF; rfl) :
    ElemG GroupGF (ULiftOF.{4} (constOFP (BCred Fuel)))).ofLift

instance : OForestGpreS GroupGF where
  kidsG := ⟨ElemG.ofEqLift 10 (by unfold GroupGF; rfl)⟩
  statusG := ⟨ElemG.ofEqLift 11 (by unfold GroupGF; rfl)⟩
  billG := ⟨ElemG.ofEqLift 16 (by unfold GroupGF; rfl)⟩

instance : MHistGpreS GroupGF where
  elem := (ElemG.ofEq 12 (by unfold GroupGF; rfl) :
    ElemG GroupGF (ULiftOF.{4} (constOFP (MonoList (DiscreteO MEvent))))).ofLift

instance : OFairGpreS Empty GroupGF where
  witG := inferInstance
  recordG := ⟨ElemG.ofEqLift 18 (by unfold GroupGF; rfl)⟩
  countsG := ElemG.ofEqLift 19 (by unfold GroupGF; rfl)

instance : ModelGpreS Empty GroupGF where

instance : RegGpreS Exp St Empty GroupGF where
  listG := ⟨ElemG.ofEqLift 13 (by unfold GroupGF; rfl)⟩
  predG := { elemG := ElemG.ofEq 14 (by unfold GroupGF; rfl) }

instance : MonoListG GroupGF (HistEntry Exp St Empty) :=
  ⟨ElemG.ofEqLift 15 (by unfold GroupGF; rfl)⟩

instance : TemporalGpreS Empty Exp St Empty GroupGF where

instance : MonoListG GroupGF Fact :=
  ⟨ElemG.ofEqLift 17 (by unfold GroupGF; rfl)⟩

instance : GhostVarG GroupGF (List CrashRegistry.Member) where
  elemG := @ElemG.ofEqLift _ (GhostVarF (List CrashRegistry.Member)) memberFContractive _ 20
    (by unfold GroupGF; rfl)

instance : GhostMapG GroupGF OblId (Tag × Parent) OblMap :=
  ⟨ElemG.ofEqLift 21 (by unfold GroupGF; rfl)⟩

instance : MonoListG GroupGF (OblId × Tag) :=
  ⟨ElemG.ofEqLift 22 (by unfold GroupGF; rfl)⟩

/-- The cameras of the crash registry with the tags `Tag`. -/
instance : CrashRegistryG GroupGF Tag where

/-! ## The ghost state and the state interpretation -/

/-- Only threads `1` and `2` may be workers. -/
def Shape (tp : ThreadPool Exp) : Prop :=
  ∀ j n, tp[j]? = some (.work n) → j = 1 ∨ j = 2

/-- The recorded facts `l` hold: the state is `false` exactly when it is recorded, and a thread
recorded as returned is at the value. -/
def FactsHold (σ : St) (tp : ThreadPool Exp) (l : List Fact) : Prop :=
  (Fact.dead ∈ l ↔ σ = false) ∧ ∀ j, Fact.ret j ∈ l → tp[j]? = some .ret

/-- The ghost state of the language: the temporal layer and the name of the facts. -/
class GroupGS (GF : BundledGFunctors) extends TemporalGS Exp St Empty GF where
  [factsG : MonoListG GF Fact]
  /-- The name of the facts. -/
  factsName : GName

attribute [reducible, instance] GroupGS.factsG

section
variable {GF : BundledGFunctors} [GroupGS GF]

/-- The authoritative list of the facts. -/
def factsAuth (l : List Fact) : IProp GF := MonoList.auth_own (GroupGS.factsName GF) (.own 1) l

/-- The fact `f` is recorded (persistent). -/
def factRec (f : Fact) : IProp GF := iprop(∃ n, MonoList.idx_own (GroupGS.factsName GF) n f)

/-- The state is `false` (persistent). -/
abbrev deadRec : IProp GF := factRec .dead

/-- Thread `j` has returned (persistent). -/
abbrev retRec (j : ThreadId) : IProp GF := factRec (.ret j)

instance factRec_persistent (f : Fact) : Persistent (factRec (GF := GF) f) := by
  unfold factRec; infer_instance

instance factRec_timeless (f : Fact) : Timeless (factRec (GF := GF) f) := by
  unfold factRec; infer_instance

instance factsAuth_timeless (l : List Fact) : Timeless (factsAuth (GF := GF) l) := by
  unfold factsAuth; infer_instance

/-- The state interpretation: the shape of the pool and the facts, which hold. -/
def groupInterp (σ : St) (tp : ThreadPool Exp) : IProp GF :=
  iprop(⌜Shape tp⌝ ∗ ∃ l, factsAuth l ∗ ⌜FactsHold σ tp l⌝)

/-- The language emits no event: the state interpretation ignores the events so far. -/
instance instStateInterp : StateInterp Exp St Empty GF := ⟨fun σ _ tp => groupInterp σ tp⟩

/-- The program logic of the language: forked threads have the postcondition `True`. -/
instance instLantanaGS : LantanaGS Exp St Empty Unit GF where
  toTemporalGS := inferInstance
  toStateInterp := instStateInterp
  forkPost _ _ := iprop(True)

theorem stateInterp_eq (σ : St) (es : List Empty) (tp : ThreadPool Exp) :
    stateInterp (GF := GF) σ es tp = groupInterp σ tp :=
  rfl

/-- A recorded fact is in the list of the facts. -/
theorem mem_of_factRec (l : List Fact) (f : Fact) :
    factsAuth (GF := GF) l ⊢ factRec f -∗ ⌜f ∈ l⌝ := by
  unfold factsAuth factRec
  iintro Hl ⟨%n, Hn⟩
  ihave %hn := MonoList.auth_idx_lookup _ _ _ _ _ $$ Hl Hn
  ipureintro
  exact List.mem_of_getElem? hn

/-- A fact of the list is recorded. -/
theorem factRec_of_mem {l : List Fact} {f : Fact} (h : f ∈ l) :
    factsAuth (GF := GF) l ⊢ factsAuth l ∗ factRec f := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 h
  unfold factsAuth factRec
  iintro Hl
  ihave #Hlb := MonoList.lb_own_get _ _ _ $$ Hl
  iframe Hl
  iexists n
  iapply MonoList.idx_own_get _ n f hn $$ Hlb

/-- A new fact recorded. -/
theorem factsAuth_add (l : List Fact) (f : Fact) :
    factsAuth (GF := GF) l ⊢ |==> (factsAuth (l ++ [f]) ∗ factRec f) := by
  unfold factsAuth factRec
  iintro Hl
  imod MonoList.auth_own_update_app _ [f] $$ Hl with ⟨Hl, Hlb⟩
  ihave #Hn := MonoList.idx_own_get _ l.length f (by simp) $$ Hlb
  imodintro
  iframe Hl
  iexists l.length
  iexact Hn

/-- The dead state says that the state is `false`. -/
theorem deadRec_state (σ : St) (tp : ThreadPool Exp) :
    groupInterp (GF := GF) σ tp ⊢ deadRec -∗ ⌜σ = false⌝ := by
  unfold groupInterp
  iintro ⟨-, %l, Hl, %hl⟩ Hd
  ihave %h := mem_of_factRec l .dead $$ Hl Hd
  ipureintro
  exact hl.1.1 h

/-- A record that thread `j` has returned says that it is at the value. -/
theorem retRec_state (σ : St) (tp : ThreadPool Exp) (j : ThreadId) :
    groupInterp (GF := GF) σ tp ⊢ retRec j -∗ ⌜tp[j]? = some .ret⌝ := by
  unfold groupInterp
  iintro ⟨-, %l, Hl, %hl⟩ Hr
  ihave %h := mem_of_factRec l (.ret j) $$ Hl Hr
  ipureintro
  exact hl.2 j h

/-- While the state is `false`, the dead state is recorded. -/
theorem deadRec_of_state (tp : ThreadPool Exp) :
    groupInterp (GF := GF) false tp ⊢ groupInterp false tp ∗ deadRec := by
  unfold groupInterp
  iintro ⟨%hS, %l, Hl, %hl⟩
  icases factRec_of_mem (hl.1.2 rfl) $$ Hl with ⟨Hl, Hd⟩
  iframe Hd
  iframe %hS
  iexists l
  iframe Hl %hl

end

/-! ## Checks -/

example : TemporalGpreS Empty Exp St Empty GroupGF := inferInstance

example : CrashRegistryG GroupGF Tag := inferInstance

/-- A crashed worker steps (to itself), so it is not stuck. -/
example (n : Nat) : PrimStep.Reducible (Exp.work n, false) :=
  ⟨[], .work n, false, [], .idle n, rfl⟩

end LantanaTest.CrashGroup

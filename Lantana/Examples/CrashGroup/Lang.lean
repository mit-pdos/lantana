/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic
public import Lantana.ProgramLogic
public import Lantana.Trace
public import Lantana.Trace.Cameras

/-! # A group of workers crashed together: the language, its world, its state interpretation

Workers `work n` with `n` steps of work left and a killer, over a boolean state "the workers are
alive"; a worker is crashed while the state is `false` (`instCrash`). The tags of the group's
promises (`Tag`), the closed world `GroupGF`, the facts recorded by the state interpretation
(`Fact`: the state is `false`, a thread has returned) and the state interpretation `groupInterp`.
See `docs/adequacy.md`, §6.1.
-/

@[expose] public noncomputable section

namespace Lantana.CrashGroup

open Iris Iris.BI Iris.ProofMode Iris.Std
open Lantana Lantana.Model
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

section World

/-- The cameras of the example after those of the temporal layer: the facts (slot 14) and the
cameras of the crash registry (15–17), lifted to `Type 2`, the universe of fuel. -/
def groupG : GSig.{2} := fun
  | 14 => ⟨ULift.{2} (MonoList (DiscreteO Fact))⟩
  | 15 => ⟨ULift.{2} (GhostVarR (List CrashRegistry.Member))⟩
  | 16 => ⟨ULift.{2} (HeapView OblId (Agree (DiscreteO (Tag × Parent))) OblMap)⟩
  | 17 => ⟨ULift.{2} (MonoList (DiscreteO (OblId × Tag)))⟩
  | _ => ⟨ULift.{2} Unit⟩

/-- The world: the closed world of the cameras of the temporal layer (`temporalG`) and
`groupG`. -/
abbrev GroupGF : WorldSig.{1} := WorldSig.closed (temporalG Empty Exp St Empty groupG)

instance : MonoListG GroupGF Fact := ⟨ElemG.ofEqLift 14 rfl⟩

/-- The cameras of the crash registry with the tags `Tag`. -/
instance : CrashRegistryG GroupGF Tag where
  memberG := { elemG := ElemG.ofEqLift 15 rfl }
  recordG := ⟨ElemG.ofEqLift 16 rfl⟩
  logG := ⟨ElemG.ofEqLift 17 rfl⟩

end World

/-! ## The ghost state and the state interpretation -/

/-- Only threads `1` and `2` may be workers. -/
def Shape (tp : ThreadPool Exp) : Prop :=
  ∀ j n, tp[j]? = some (.work n) → j = 1 ∨ j = 2

/-- The recorded facts `l` hold: the state is `false` exactly when it is recorded, and a thread
recorded as returned is at the value. -/
def FactsHold (σ : St) (tp : ThreadPool Exp) (l : List Fact) : Prop :=
  (Fact.dead ∈ l ↔ σ = false) ∧ ∀ j, Fact.ret j ∈ l → tp[j]? = some .ret

/-- The ghost state of the language: the temporal layer and the name of the facts. -/
class GroupGS (GF : WorldSig) extends toTemporalGS : TemporalGS Exp St Empty GF where
  [factsG : MonoListG GF Fact]
  /-- The name of the facts. -/
  factsName : GName

attribute [reducible, instance] GroupGS.factsG

section
variable {GF : WorldSig} [GroupGS GF]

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

instance factRec_hasRank (f : Fact) : HasRank (factRec (GF := GF) f) Rank.zero := by
  unfold factRec; infer_instance

instance factsAuth_hasRank (l : List Fact) : HasRank (factsAuth (GF := GF) l) Rank.zero := by
  unfold factsAuth; infer_instance

/-- The state interpretation: the shape of the pool and the facts, which hold. -/
def groupInterp (σ : St) (tp : ThreadPool Exp) : IProp GF :=
  iprop(⌜Shape tp⌝ ∗ ∃ l, factsAuth l ∗ ⌜FactsHold σ tp l⌝)

instance groupInterp_hasRank (σ : St) (tp : ThreadPool Exp) :
    HasRank (groupInterp (GF := GF) σ tp) Rank.zero := by
  unfold groupInterp; infer_instance

/-- The language emits no event: the state interpretation ignores the events so far. -/
instance instStateInterp : StateInterp Exp St Empty GF := ⟨fun σ _ tp => groupInterp σ tp⟩

/-- The program logic of the language: forked threads have the postcondition `True`. -/
instance instLantanaGS : LantanaGS Exp St Empty Unit GF where
  toTemporalGS := inferInstance
  toStateInterp := instStateInterp
  forkPost _ _ := iprop(True)

theorem stateInterp_eq (σ : St) (es : List Empty) (tp : ThreadPool Exp) :
    (stateInterp σ es tp : IProp GF) = groupInterp σ tp :=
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

end Lantana.CrashGroup

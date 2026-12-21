/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.Program
public import Lantana.ProgramLogic.Fairness
public import Lantana.Lib.MonoListAt

/-! # A group of workers crashed together: the language, its ghost state, its state interpretation

Workers `work n` with `n` steps of work left and a killer, over a boolean state "the workers are
alive"; a worker is crashed while the state is `false` (`instCrash`). The tags of the group's
promises (`Tag`), the facts recorded by the state interpretation (`Fact`: the state is `false`, a
thread has returned), the ghost state of the language, the list of the facts (`FactsR`), in any
base that holds it (`FactsIn`), and the state interpretation `groupInterp`, at the rank zero.
See `docs/adequacy.md`, §6.1.

## Main statements
`Exp`, `Step`, `instCrash`, `Tag`, `Fact`, `Shape`, `FactsHold`, `FactsR`, `FactsIn`,
`factsAuth`, `factRec`, `groupInterp`, `instLProgramG`, `instLProgramRank`, `factsAuth_add`,
`deadRec_state`, `retRec_state`, `deadRec_of_state` -/

@[expose] public noncomputable section

namespace Lantana.CrashGroup

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (toVal Language PrimStep EvContext)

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

/-- The language of the workers and the killer: no event, no fork. -/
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
instance instAssumptions : Fairness.Assumptions Empty Exp St := ⟨nofun, nofun⟩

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

/-! ## The pool -/

/-- Only threads `1` and `2` may be workers. -/
def Shape (tp : ThreadPool Exp) : Prop :=
  ∀ j n, tp[j]? = some (.work n) → j = 1 ∨ j = 2

/-- The recorded facts `l` hold: the state is `false` exactly when it is recorded, and a thread
recorded as returned is at the value. -/
def FactsHold (σ : St) (tp : ThreadPool Exp) (l : List Fact) : Prop :=
  (Fact.dead ∈ l ↔ σ = false) ∧ ∀ j, Fact.ret j ∈ l → tp[j]? = some .ret

/-! ## The ghost state -/

/-- The ghost state of the language: the append-only list of the facts recorded. -/
def FactsR : Type := MonoList (DiscreteO Fact)

/-- Found in one step. -/
instance FactsR.instUCMRA : UCMRA FactsR := by unfold FactsR; infer_instance

universe v v₁ v₂

/-- The base `B` holds the ghost state of the language. -/
class FactsIn (B : Type v) [UCMRA B] extends Component FactsR B

namespace FactsIn

/-- The ghost state of the language is a base. -/
instance refl : FactsIn FactsR where
  toComponent := Component.refl

/-- The ghost state of the language in the first factor of a product of bases. -/
instance left {B₁ : Type v₁} {B₂ : Type v₂} [UCMRA B₁] [UCMRA B₂] [FactsIn B₁] :
    FactsIn (B₁ × B₂) where
  toComponent := Component.left

/-- The ghost state of the language in the second factor of a product of bases. -/
instance right {B₁ : Type v₁} {B₂ : Type v₂} [UCMRA B₁] [UCMRA B₂] [FactsIn B₂] :
    FactsIn (B₁ × B₂) where
  toComponent := Component.right

/-- The list of the facts in the base. -/
@[instance_reducible] def list {B : Type v} [UCMRA B] [FactsIn B] :
    Component (MonoList (DiscreteO Fact)) B :=
  toComponent

end FactsIn

section Facts
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [FactsIn B]

/-- The authoritative list of the facts. -/
def factsAuth (l : List Fact) : iProp B GF := monoListAuthAt FactsIn.list (.own 1) l

/-- The fact `f` is recorded (persistent). -/
def factRec (f : Fact) : iProp B GF := iprop(∃ n, monoListIdxAt FactsIn.list n f)

/-- The state is `false` (persistent). -/
abbrev deadRec : iProp B GF := factRec .dead

/-- Thread `j` has returned (persistent). -/
abbrev retRec (j : ThreadId) : iProp B GF := factRec (.ret j)

/-- A recorded fact is persistent. -/
instance factRec_persistent (f : Fact) : Persistent (factRec (B := B) (GF := GF) f) := by
  unfold factRec; infer_instance

/-- A recorded fact lives in the base. -/
instance factRec_hasRank (f : Fact) : HasRank (factRec (B := B) (GF := GF) f) Rank.zero := by
  unfold factRec; infer_instance

/-- The authoritative list of the facts lives in the base. -/
instance factsAuth_hasRank (l : List Fact) :
    HasRank (factsAuth (B := B) (GF := GF) l) Rank.zero := by
  unfold factsAuth; infer_instance

/-- The state interpretation: the shape of the pool and the facts, which hold. -/
def groupInterp (σ : St) (tp : ThreadPool Exp) : iProp B GF :=
  iprop(⌜Shape tp⌝ ∗ ∃ l, factsAuth l ∗ ⌜FactsHold σ tp l⌝)

/-- The state interpretation lives in the base. -/
instance groupInterp_hasRank (σ : St) (tp : ThreadPool Exp) :
    HasRank (groupInterp (B := B) (GF := GF) σ tp) Rank.zero := by
  unfold groupInterp; infer_instance

/-- The parameters of a program of the language: it emits no event, so the state interpretation
ignores the events so far; forked threads have the postcondition `True`. -/
instance instLProgramG : LProgramG B GF Exp St Empty Unit where
  stateInterp σ _ tp := groupInterp σ tp
  forkPost _ _ := iprop(True)

theorem stateInterp_eq (σ : St) (es : List Empty) (tp : ThreadPool Exp) :
    (stateInterp σ es tp : iProp B GF) = groupInterp σ tp :=
  rfl

/-- The program parameters live in the base: they fit at the rank zero. -/
instance instLProgramRank : LProgramRank B GF Exp St Empty Unit Rank.zero where
  fits_stateInterp σ _ tp := HasRank.fits (P := groupInterp σ tp)
  fits_forkPost _ _ := fits_true _

theorem mem_of_factRec (l : List Fact) (f : Fact) :
    factsAuth (B := B) (GF := GF) l ⊢ factRec f -∗ ⌜f ∈ l⌝ := by
  unfold factsAuth factRec
  iintro Hl ⟨%n, Hn⟩
  ihave %hn := monoListAt_auth_idx_lookup $$ [$Hl $Hn]
  ipureintro
  exact List.mem_of_getElem? hn

theorem factRec_of_mem {l : List Fact} {f : Fact} (h : f ∈ l) :
    factsAuth (B := B) (GF := GF) l ⊢ factsAuth l ∗ factRec f := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 h
  unfold factsAuth factRec
  iintro Hl
  ihave #Hlb := monoListAt_lb_get $$ Hl
  iframe Hl
  iexists n
  iapply monoListAt_idx_get n hn $$ Hlb

theorem factsAuth_add (l : List Fact) (f : Fact) :
    factsAuth (B := B) (GF := GF) l ⊢ |==> (factsAuth (l ++ [f]) ∗ factRec f) := by
  unfold factsAuth factRec
  iintro Hl
  imod monoListAt_auth_update_app [f] $$ Hl with ⟨Hl, #Hlb⟩
  ihave #Hn := monoListAt_idx_get (l := l ++ [f]) l.length (a := f) (by simp) $$ Hlb
  imodintro
  iframe Hl
  iexists l.length
  iexact Hn

theorem deadRec_state (σ : St) (tp : ThreadPool Exp) :
    groupInterp (B := B) (GF := GF) σ tp ⊢ deadRec -∗ ⌜σ = false⌝ := by
  unfold groupInterp
  iintro ⟨-, %l, Hl, %hl⟩ Hd
  ihave %h := mem_of_factRec l .dead $$ Hl Hd
  ipureintro
  exact hl.1.1 h

theorem retRec_state (σ : St) (tp : ThreadPool Exp) (j : ThreadId) :
    groupInterp (B := B) (GF := GF) σ tp ⊢ retRec j -∗ ⌜tp[j]? = some .ret⌝ := by
  unfold groupInterp
  iintro ⟨-, %l, Hl, %hl⟩ Hr
  ihave %h := mem_of_factRec l (.ret j) $$ Hl Hr
  ipureintro
  exact hl.2 j h

theorem deadRec_of_state (tp : ThreadPool Exp) :
    groupInterp (B := B) (GF := GF) false tp ⊢ groupInterp false tp ∗ deadRec := by
  unfold groupInterp
  iintro ⟨%hS, %l, Hl, %hl⟩
  icases factRec_of_mem (hl.1.2 rfl) $$ Hl with ⟨Hl, #Hd⟩
  iframe Hd
  iframe %hS
  iexists l
  iframe Hl %hl

end Facts

end Lantana.CrashGroup

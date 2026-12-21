/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Fairness
public import Lantana.HeapLang.TemporalLaws
public import Lantana.ProgramLogic.TraceCells

/-! # Tests of HeapLang's state

At a closed base with the heap, the thread map, the cells of the model and of the trace layer and
a user's algebra: the notation of the points-to and of a returned thread prints back, HeapLang's
program parameters are found by instance search and fit at the least rank, a points-to splits
in halves, the initial resources give the state interpretation at the first configuration with
the points-to of its heap and the tokens of its threads, and a points-to is a state fact. See
`Lantana/HeapLang/State.lean` and `Lantana/HeapLang/TemporalLaws.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.State

open Iris Iris.BI Iris.ProofMode ORA NoStepIndex Lantana Lantana.Model Lantana.HeapLang
open Lantana.HeapLangNotation
open Ordinals (Ordinal)

/-- The factors of the base after the heap and the thread map: the cells of the model and of the
trace layer of HeapLang, and a user's algebra. -/
abbrev Rest : Type 2 := ModelR Nat × TraceR Exp State Empty × GenMap (Agree (DiscreteO Nat))

/-- The base of the tests: the heap, the thread map, then the rest. -/
def Base : Type 2 := HeapR Loc (Option Val) HeapF × ThreadMapR × Rest

/-- Found in one step. -/
instance Base.instUCMRA : UCMRA Base := by unfold Base; infer_instance

/-- The heap in the base. -/
instance Base.heapLangIn : HeapLangIn Base := by unfold Base; infer_instance

/-- The thread map in the base. -/
instance Base.threadMapIn : ThreadMapIn Base := by unfold Base; infer_instance

/-- The cells of the model in the base. -/
instance Base.modelIn : ModelIn Nat Base := by unfold Base; infer_instance

/-- The cells of the trace layer in the base. -/
instance Base.traceIn : TraceIn Exp State Empty Base := by unfold Base; infer_instance

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-! ## The notation, printed -/

section Notation

variable (l : Loc) (dq : DFrac) (v : Val) (n : BaseLit) (i : ThreadId)

/--
info: l ↦{dq} v : iProp Base GF
-/
#guard_msgs in
#check (l ↦{dq} v : iProp Base GF)

/--
info: l ↦ v : iProp Base GF
-/
#guard_msgs in
#check (l ↦ v : iProp Base GF)

/--
info: l ↦□ v : iProp Base GF
-/
#guard_msgs in
#check (l ↦□ v : iProp Base GF)

-- A literal prints as a value.
/--
info: l ↦ hl_val(#n) : iProp Base GF
-/
#guard_msgs in
#check (l ↦# n : iProp Base GF)

/--
info: l ↦ hl_val(#0) : iProp Base GF
-/
#guard_msgs in
#check (l ↦ hl_val(#0) : iProp Base GF)

-- The value prints as an expression, and the token as the token.
/--
info: threadExpr i [] hl(v(&v)) : iProp Base GF
-/
#guard_msgs in
#check (exits v @ i : iProp Base GF)

end Notation

/-! ## The program parameters -/

/-- HeapLang's program parameters at the closed base, found by instance search. -/
example : LProgramG Base GF Exp State Empty Val := inferInstance

/-- They fit at the least rank. -/
example : LProgramRank Base GF Exp State Empty Val Rank.zero := inferInstance

/-- The state interpretation is the heap interpretation with the authority of the thread map,
taken apart once its equation is rewritten. -/
example (σ : State) (es : List Empty) (tp : ThreadPool Exp) :
    stateInterp σ es tp ⊢ (threadMapAuth tp ∗ heapInterp (H := HeapF) σ.heap : iProp Base GF) := by
  rw [stateInterp_eq]
  iintro ⟨Hh, Ha⟩
  iframe

/-- The state, a points-to, the token of a thread and the bill of a step have the least rank. -/
example (σ : State) (tp : ThreadPool Exp) (l : Loc) (v : Val) (i : ThreadId) (G R : OblIds) :
    HasRank (iprop(stateInterp σ [] tp ∗ l ↦ v ∗ (exits v @ i) ∗ stepPre i G R ∗ stepPost i G R) :
      iProp Base GF) Rank.zero :=
  inferInstance

/-- A points-to splits in halves, by Iris-Lean's instances of fractions. -/
example (l : Loc) (v : Val) :
    (l ↦ v : iProp Base GF) ⊢ l ↦{.own (1 : Qp).half} v ∗ l ↦{.own (1 : Qp).half} v := by
  iintro ⟨H₁, H₂⟩
  iframe

/-- A points-to is a quarter and three quarters, by the sum of fractions. -/
example (l : Loc) (v : Val) :
    (l ↦ v : iProp Base GF) ⊣⊢ l ↦{.own Qp.quarter} v ∗ l ↦{.own Qp.threeQuarters} v := by
  rw [← Qp.quarter_add_threeQuarters]
  exact (pointsTo_fractional l (some v)).fractional Qp.quarter Qp.threeQuarters

/-! ## The initial resources -/

/-- The initial resources: an element of the base, valid, whose ownership gives the state
interpretation at the first configuration, the points-to of the cells of the heap, the token
of each thread and the initial element of the rest. -/
example (σ : State) (tp : ThreadPool Exp) (l : Loc) (v : Val) (hl : σ.get? l = some (some v)) :
    ∃ b : Base, ✓ b ∧ ((ownBase b : iProp Base GF) ⊢
      stateInterp σ [] tp ∗ l ↦ v ∗ [∗list] j ↦ e ∈ tp, threadExpr j [] e) := by
  obtain ⟨b, hb, hinit⟩ := exists_heapLang_init (GF := GF) (b' := (unit : Rest)) σ tp
    (ls := [l]) (by simp) (by simp [hl]) unit_valid
  -- The lemma is at the product that `Base` unfolds to: its conclusion is taken apart there.
  have h : (stateInterp σ [] tp ∗
        ([∗list] l ∈ [l], ∃ v, ⌜σ.get? l = some v⌝ ∗ pointsTo l (.own 1) v) ∗
        ([∗list] j ↦ e ∈ tp, threadExpr j [] e) ∗ ownBaseIn (unit : Rest) :
          iProp (HeapR Loc (Option Val) HeapF × ThreadMapR × Rest) GF) ⊢
      stateInterp σ [] tp ∗ l ↦ v ∗ [∗list] j ↦ e ∈ tp, threadExpr j [] e := by
    iintro ⟨Hσ, ⟨⟨%v', %hv', Hl⟩, -⟩, HT, -⟩
    rw [hl] at hv'
    cases hv'
    iframe
  exact ⟨b, hb, hinit.trans h⟩

/-- The initial pieces of the threads of the model. -/
example (σ : State) (tp : ThreadPool Exp) :
    ([∗list] j ∈ List.range tp.length,
        (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) ⊢@{iProp Base GF}
      [∗list] j ∈ List.range tp.length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅ :=
  init_threads σ tp

/-! ## A state fact -/

/-- A points-to guarantees its atom on traces, found as a state fact. -/
example [FairChoices Nat] {U : Type 3 → Type 3} [InvIn GF U] {β : Bound Ordinal.{2}}
    {d : Label Ordinal.{2} Base GF U → iProp Base GF} {s : Ordinal.{0}} (l : Loc) (v : Val) :
    ⊢ guarAt β d s (l ↦ v : iProp Base GF) (pointsToTr l v) :=
  guarAt_stateFact (Idx := Nat) _ _

end LantanaTest.HeapLang.State

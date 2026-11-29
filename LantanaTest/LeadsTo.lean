/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Temporal

/-! Tests for leads-to (`Lantana.Temporal.LeadsTo`): its rules on small properties, a run on
which leads-to with an exception holds and the plain form fails, and the axioms of the rules. -/

namespace LantanaTest.LeadsTo

open Lantana
open scoped Lantana.TrProp

section Rules

variable {C : Type} (req grant done off : TrProp C)

/-- The reading at positions. -/
example (τ : Trace C) (h : ∀ n, τ.pos ≤ n → req { τ with pos := n } → done { τ with pos := n }) :
    (req ⇝ₜ done) τ :=
  TrProp.leadsTo_iff.mpr fun n hn hr => ⟨n, Nat.le_refl n, h n hn hr⟩

/-- A trigger that holds now gives its goal eventually. -/
example : ((req ⇝ₜ done) ∧ₜ req) ⊆ (◇ₜ done) := TrProp.leadsTo_elim

/-- Every property leads to itself. -/
example : off ⊆ (req ⇝ₜ req) := TrProp.leadsTo_refl req

/-- A request leads to a grant, a grant to done: a request leads to done. -/
example : ((req ⇝ₜ grant) ∧ₜ (grant ⇝ₜ done)) ⊆ (req ⇝ₜ done) := TrProp.leadsTo_trans

/-- A stronger trigger and a weaker goal, by entailments. -/
example : (req ⇝ₜ done) ⊆ ((req ∧ₜ grant) ⇝ₜ (done ∨ₜ off)) :=
  TrProp.leadsTo_mono TrProp.and_elim_left TrProp.or_intro_left

/-- A stronger trigger, by an implication that always holds. -/
example : ((□ₜ (grant →ₜ req)) ∧ₜ (req ⇝ₜ done)) ⊆ (grant ⇝ₜ done) :=
  TrProp.leadsTo_mono_always_left

/-- A weaker goal, by an implication that always holds. -/
example : ((req ⇝ₜ grant) ∧ₜ (□ₜ (grant →ₜ done))) ⊆ (req ⇝ₜ done) :=
  TrProp.leadsTo_mono_always_right

/-- A disjunction of triggers. -/
example : ((req ⇝ₜ done) ∧ₜ (grant ⇝ₜ done)) ⊆ ((req ∨ₜ grant) ⇝ₜ done) := TrProp.or_leadsTo

/-- An implication that always holds is a leads-to. -/
example : (□ₜ (grant →ₜ done)) ⊆ (grant ⇝ₜ done) := TrProp.leadsTo_of_always_imp

/-- A request at some point is followed by done at some point. -/
example : ((req ⇝ₜ done) ∧ₜ (◇ₜ req)) ⊆ (◇ₜ done) := TrProp.leadsTo_eventually

/-- Infinitely many requests give infinitely many dones. -/
example : ((req ⇝ₜ done) ∧ₜ (□ₜ ◇ₜ req)) ⊆ (□ₜ ◇ₜ done) := TrProp.leadsTo_always_eventually

/-- Leads-to holds at every later position. -/
example (τ : Trace C) (h : (req ⇝ₜ done) τ) : (req ⇝ₜ done) τ.next.next :=
  TrProp.leadsTo_subset_always τ h _ (by simp; omega)

/-- With an absolute trigger, leads-to is absolute. -/
example (τ : Trace C) (m : Nat) :
    ((□ₜ ◇ₜ req) ⇝ₜ done) τ ↔ ((□ₜ ◇ₜ req) ⇝ₜ done) { τ with pos := m } :=
  TrProp.absolute_leadsTo TrProp.absolute_always_eventually τ m

/-- Plain leads-to gives leads-to with an exception. -/
example : (req ⇝ₜ done) ⊆ (req ⇝ₜ (done ∨ₜ off)) := TrProp.leadsTo_or_of_leadsTo

/-- A chain with an exception keeps it: the chain ends where the power goes off. -/
example : ((req ⇝ₜ (grant ∨ₜ off)) ∧ₜ (grant ⇝ₜ (done ∨ₜ off))) ⊆ (req ⇝ₜ (done ∨ₜ off)) :=
  TrProp.leadsTo_or_trans

/-- A weaker goal and a weaker exception. -/
example : (req ⇝ₜ (grant ∨ₜ (off ∧ₜ done))) ⊆ (req ⇝ₜ ((grant ∨ₜ done) ∨ₜ off)) :=
  TrProp.leadsTo_or_mono TrProp.or_intro_left TrProp.and_elim_left

/-- Where the power is never off, the plain form. -/
example : ((req ⇝ₜ (done ∨ₜ off)) ∧ₜ (□ₜ ¬ₜ off)) ⊆ (req ⇝ₜ done) :=
  TrProp.leadsTo_of_leadsTo_or

/-- Where the power eventually stays on, the plain form from some position on. -/
example : ((req ⇝ₜ (done ∨ₜ off)) ∧ₜ (◇ₜ □ₜ ¬ₜ off)) ⊆ (◇ₜ (req ⇝ₜ done)) :=
  TrProp.eventually_leadsTo_of_leadsTo_or

end Rules

/-! ## A run that crashes

A request is waiting at position 0 and the power is off from position 1 on: the request leads
to its service or the power off, but not to its service. -/

section Crash

/-- The phase of a request, or the power off. -/
inductive Phase where
  | waiting
  | served
  | off

/-- Waiting at position 0, off after. -/
def run : Nat → Phase
  | 0 => .waiting
  | _ + 1 => .off

def waiting : TrProp Phase := TrProp.atomic (· = .waiting)
def served : TrProp Phase := TrProp.atomic (· = .served)
def off : TrProp Phase := TrProp.atomic (· = .off)

example : (waiting ⇝ₜ (served ∨ₜ off)) ⟨0, run⟩ :=
  TrProp.leadsTo_iff.mpr fun n _ _ => ⟨n + 1, Nat.le_succ n, .inr rfl⟩

example : ¬ (waiting ⇝ₜ served) ⟨0, run⟩ := fun h => by
  obtain ⟨m, -, hm⟩ := TrProp.leadsTo_iff.mp h 0 (Nat.le_refl 0) rfl
  cases m <;> cases hm

/-- Leads-to is not absolute: the plain form holds from position 1 on, where nothing waits. -/
example : (waiting ⇝ₜ served) ⟨1, run⟩ := TrProp.leadsTo_iff.mpr fun n hn hw => by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
  cases hw

end Crash

/-- info: 'Lantana.TrProp.leadsTo_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms TrProp.leadsTo_iff

/-- info: 'Lantana.TrProp.leadsTo_trans' does not depend on any axioms -/
#guard_msgs in
#print axioms TrProp.leadsTo_trans

/-- info: 'Lantana.TrProp.leadsTo_always_eventually' does not depend on any axioms -/
#guard_msgs in
#print axioms TrProp.leadsTo_always_eventually

/-- info: 'Lantana.TrProp.leadsTo_or_trans' does not depend on any axioms -/
#guard_msgs in
#print axioms TrProp.leadsTo_or_trans

/-- info: 'Lantana.TrProp.eventually_leadsTo_of_leadsTo_or' does not depend on any axioms -/
#guard_msgs in
#print axioms TrProp.eventually_leadsTo_of_leadsTo_or

/-- info: 'Lantana.TrProp.absolute_leadsTo' depends on axioms: [propext] -/
#guard_msgs in
#print axioms TrProp.absolute_leadsTo

end LantanaTest.LeadsTo

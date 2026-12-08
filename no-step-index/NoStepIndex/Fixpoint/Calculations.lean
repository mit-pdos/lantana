/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Fixpoint.Lattice

/-! # The calculations of note 2 on lattices of sets

The exact calculations of `docs/positive-recursion-and-wp-inside-invariants.md` ("note 2"),
carried out on sets, which are predicates `α → Prop` ordered by inclusion
(`NoStepIndex/Fixpoint/Lattice.lean`).

* §2, an exact same-invariant WP: the overwrite contract `OverwriteSpec I k`, the invariant body
  `CellBody I = {0} ∪ {k + 2 | OverwriteSpec I k}`, its monotonicity on the sets containing `0`
  (and its failure on all sets), and the even numbers as its unique fixed point.
* §2, the read–modify–write counterexample: `UpdateSpec · f` is neither monotone nor antitone.
* §5, the cost of the uniform contract: `(∀ Y ⊇ X, f[Y] ⊆ Y) ↔ ∀ y, f y = y ∨ f y ∈ X`.
* §6, induction versus coinduction for liveness: the job operator `JobBody`, its least fixed
  point (the finite countdowns) and its greatest fixed point (the countdowns and the
  self-publishing job `c`), and a protocol reading in terms of handoff chains. -/

@[expose] public section

namespace NoStepIndex
namespace Calculations
open Lattice

/-! ## §2: an exact same-invariant WP -/

section Cell

/-- The overwrite contract `W_I(k)`: overwriting the cell with `k` restores its invariant `I`
from any admissible content `x`. -/
def OverwriteSpec (I : Nat → Prop) (k : Nat) : Prop := ∀ x, I x → I k

/-- With `0` admissible, the overwrite contract is membership: `W_I(k) ↔ k ∈ I`. -/
theorem overwriteSpec_iff {I : Nat → Prop} {k : Nat} (h0 : I 0) : OverwriteSpec I k ↔ I k :=
  ⟨fun h => h 0 h0, fun h _ _ => h⟩

/-- The invariant body `F(I) = {0} ∪ {k + 2 | W_I(k)}`. -/
def CellBody (I : Nat → Prop) (x : Nat) : Prop := x = 0 ∨ ∃ k, x = k + 2 ∧ OverwriteSpec I k

theorem cellBody_zero (I : Nat → Prop) : CellBody I 0 := .inl rfl

/-- `F` is monotone on the sets containing `0`. -/
theorem cellBody_mono {I J : Nat → Prop} (h0 : I 0) (h : I ≤ J) : CellBody I ≤ CellBody J :=
  fun _ hx => hx.imp_right fun ⟨k, hk, hW⟩ => ⟨k, hk, fun _ _ => h k (hW 0 h0)⟩

/-- `F` is not monotone on all sets: `∅ ⊆ {0}`, but `3 ∈ F ∅` and `3 ∉ F {0}`. -/
theorem not_monotone_cellBody : ¬ Monotone CellBody := by
  intro h
  have h3 : CellBody (fun _ => False) 3 := .inr ⟨1, rfl, fun _ h => h.elim⟩
  rcases h (y := fun n => n = 0) (fun _ h => h.elim) 3 h3 with h | ⟨k, hk, hW⟩
  · exact absurd h (by decide)
  · exact absurd (hW 0 rfl) (by omega)

/-- The even numbers. -/
def Even (n : Nat) : Prop := n % 2 = 0

/-- The unfolding of the even numbers used by the note:
`x ∈ Even ↔ x = 0 ∨ ∃ k, x = k + 2 ∧ W_Even(k)`. -/
theorem even_iff {x : Nat} : Even x ↔ x = 0 ∨ ∃ k, x = k + 2 ∧ OverwriteSpec Even k := by
  have h0 : Even 0 := rfl
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact .inl hx0
    · refine .inr ⟨x - 2, by unfold Even at hx; omega, (overwriteSpec_iff h0).2 ?_⟩
      unfold Even at hx ⊢; omega
  · rintro (rfl | ⟨k, rfl, hW⟩)
    · exact h0
    · have := (overwriteSpec_iff h0).1 hW
      unfold Even at this ⊢; omega

/-- The even numbers are a fixed point of `F`. -/
theorem cellBody_even : CellBody Even = Even := funext fun _ => propext even_iff.symm

/-- The even numbers are the only fixed point of `F` (among all sets). -/
theorem eq_even_of_cellBody_eq {I : Nat → Prop} (h : CellBody I = I) : I = Even := by
  have hI : ∀ n, I n ↔ CellBody I n := fun n => by rw [h]
  have h0 : I 0 := (hI 0).2 (cellBody_zero I)
  funext n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n, ih with
    | 0, _ => exact propext ⟨fun _ => rfl, fun _ => h0⟩
    | 1, _ =>
      refine propext ⟨fun h1 => ?_, fun h1 => absurd h1 (by unfold Even; decide)⟩
      rcases (hI 1).1 h1 with h | ⟨k, hk, _⟩ <;> omega
    | k + 2, ih =>
      have hk : I (k + 2) ↔ I k := by
        rw [hI (k + 2), ← overwriteSpec_iff h0]
        refine ⟨fun h => ?_, fun h => .inr ⟨k, rfl, h⟩⟩
        rcases h with h | ⟨k', hk', hW⟩
        · omega
        · obtain rfl : k' = k := by omega
          exact hW
      rw [propext hk, ih k (by omega)]
      unfold Even; exact propext (by omega)

/-- `F` extended to all sets by first adding `0`: `F' I = F (I ∪ {0})`. On the sets containing
`0` it is `F`. -/
def CellBodyZero (I : Nat → Prop) : Nat → Prop := CellBody fun n => n = 0 ∨ I n

theorem cellBodyZero_eq {I : Nat → Prop} (h0 : I 0) : CellBodyZero I = CellBody I := by
  unfold CellBodyZero
  congr
  funext n
  exact propext ⟨fun h => h.elim (· ▸ h0) id, .inr⟩

/-- The extension `F'` is monotone on all sets. -/
theorem cellBodyZero_monotone : Monotone CellBodyZero :=
  fun _ _ h => cellBody_mono (.inl rfl) fun n => Or.imp_right (h n)

/-- The fixed points of `F'` are those of `F`, so `Even` is its only fixed point. -/
theorem eq_even_of_cellBodyZero_eq {I : Nat → Prop} (h : CellBodyZero I = I) : I = Even := by
  have h0 : I 0 := h ▸ cellBody_zero _
  exact eq_even_of_cellBody_eq ((cellBodyZero_eq h0).symm.trans h)

/-- Knaster–Tarski on the sets containing `0`: the least fixed point of `F'` is `Even`. -/
theorem lfp_cellBodyZero : lfp CellBodyZero = Even :=
  eq_even_of_cellBodyZero_eq (lfp_unfold cellBodyZero_monotone).symm

/-- Knaster–Tarski on the sets containing `0`: the greatest fixed point of `F'` is `Even`. -/
theorem gfp_cellBodyZero : gfp CellBodyZero = Even :=
  eq_even_of_cellBodyZero_eq (gfp_unfold cellBodyZero_monotone).symm

end Cell

/-! ## §2: the read–modify–write counterexample -/

section ReadModifyWrite
variable {α : Type _}

/-- The contract `V_I(f)` of a total atomic action `f`: it preserves the invariant `I`. -/
def UpdateSpec (I : α → Prop) (f : α → α) : Prop := ∀ x, I x → I (f x)

variable {f : Nat → Nat}

/-- `V_{1}(f)` holds, for `f 1 = 1`. -/
theorem updateSpec_one (hf1 : f 1 = 1) : UpdateSpec (· = 1) f := by
  rintro x rfl; exact hf1

/-- `V_{0,1}(f)` fails, for `f 0 = 2`. -/
theorem not_updateSpec_zero_one (hf0 : f 0 = 2) : ¬ UpdateSpec (fun n => n = 0 ∨ n = 1) f := by
  intro h
  have := h 0 (.inl rfl)
  rw [hf0] at this; omega

/-- `V_{0,1,2}(f)` holds, for `f 0 = 2`, `f 1 = 1` and `f 2 = 2`. -/
theorem updateSpec_zero_one_two (hf0 : f 0 = 2) (hf1 : f 1 = 1) (hf2 : f 2 = 2) :
    UpdateSpec (fun n => n = 0 ∨ n = 1 ∨ n = 2) f := by
  rintro x (rfl | rfl | rfl)
  · rw [hf0]; omega
  · rw [hf1]; omega
  · rw [hf2]; omega

/-- For `f 0 = 2` and `f 1 = 1`, `I ↦ V_I(f)` is not monotone: `{1} ⊆ {0, 1}`, true then
false. -/
theorem not_monotone_updateSpec (hf0 : f 0 = 2) (hf1 : f 1 = 1) :
    ¬ Monotone fun I => UpdateSpec I f :=
  fun h => not_updateSpec_zero_one hf0
    (h (x := (· = 1)) (fun _ h => .inr h) (updateSpec_one hf1))

/-- For `f 0 = 2`, `f 1 = 1` and `f 2 = 2`, `I ↦ V_I(f)` is not antitone: `{0, 1} ⊆ {0, 1, 2}`,
false then true. -/
theorem not_antitone_updateSpec (hf0 : f 0 = 2) (hf1 : f 1 = 1) (hf2 : f 2 = 2) :
    ¬ Antitone fun I => UpdateSpec I f :=
  fun h => not_updateSpec_zero_one hf0
    (h (y := fun n => n = 0 ∨ n = 1 ∨ n = 2) (fun _ h => h.imp_right .inl)
      (updateSpec_zero_one_two hf0 hf1 hf2))

end ReadModifyWrite

/-! ## §5: what the uniform contract demands -/

section Uniform
variable {α : Type _}

/-- The uniform contract of a callback `f` above `X`: `f` preserves every `Y ⊇ X` iff each
output either equals its input or lands in `X`. -/
theorem forall_le_updateSpec_iff {X : α → Prop} {f : α → α} :
    (∀ Y, X ≤ Y → UpdateSpec Y f) ↔ ∀ y, f y = y ∨ X (f y) := by
  constructor
  · intro h y
    exact (h (fun z => X z ∨ z = y) (fun _ => .inl) y (.inr rfl)).symm
  · intro h Y hXY y hy
    rcases h y with he | hX
    · rw [he]; exact hy
    · exact hXY _ hX

/-- The same, stated with the monotone envelope of `Y ↦ V_Y(f)` (`env`, §5). -/
theorem env_updateSpec_iff {X : α → Prop} {f : α → α} :
    env (fun Y => UpdateSpec Y f) X ↔ ∀ y, f y = y ∨ X (f y) :=
  env_prop_iff.trans forall_le_updateSpec_iff

end Uniform

/-! ## §6: induction versus coinduction for liveness -/

section Jobs

/-- The jobs: the countdowns `j n`, the self-publishing job `c` and the spinning job `s`. -/
inductive Job where
  /-- The countdown from `n`. -/
  | j (n : Nat)
  /-- The job that publishes itself. -/
  | c
  /-- The job that spins for ever. -/
  | s
  deriving DecidableEq

open Job

/-- The operator `B(X) = {j 0} ∪ {j (n + 1) | j n ∈ X} ∪ {c | c ∈ X}`. -/
def JobBody (X : Job → Prop) (x : Job) : Prop :=
  x = j 0 ∨ (∃ n, x = j (n + 1) ∧ X (j n)) ∨ (x = c ∧ X c)

theorem jobBody_monotone : Monotone JobBody :=
  fun _ _ h _ hx => hx.imp_right <| Or.imp (fun ⟨n, hn, hX⟩ => ⟨n, hn, h _ hX⟩)
    (fun ⟨hc, hX⟩ => ⟨hc, h _ hX⟩)

/-- The countdowns. -/
def IsCountdown (x : Job) : Prop := ∃ n, x = j n

/-- The least fixed point of `B` is exactly the set of countdowns. -/
theorem lfp_jobBody : lfp JobBody = IsCountdown := by
  apply le_antisymm
  · refine lfp_ind fun x hx => ?_
    rcases hx with rfl | ⟨n, rfl, _⟩ | ⟨rfl, ⟨n, hn⟩⟩
    · exact ⟨0, rfl⟩
    · exact ⟨n + 1, rfl⟩
    · exact absurd hn (by simp)
  · rintro _ ⟨n, rfl⟩
    rw [lfp_unfold jobBody_monotone]
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      refine .inr (.inl ⟨n, rfl, ?_⟩)
      rw [lfp_unfold jobBody_monotone]; exact ih

/-- `s` is in no fixed point of `B`: no clause of `B` admits it. -/
theorem not_jobBody_s (X : Job → Prop) : ¬ JobBody X s := by
  rintro (h | ⟨_, h, _⟩ | ⟨h, _⟩) <;> cases h

/-- The greatest fixed point of `B` is the set of countdowns together with `c`. -/
theorem gfp_jobBody : gfp JobBody = fun x => IsCountdown x ∨ x = c := by
  apply le_antisymm
  · intro x hx
    rw [gfp_unfold jobBody_monotone] at hx
    match x, hx with
    | j n, _ => exact .inl ⟨n, rfl⟩
    | c, _ => exact .inr rfl
    | s, hx => exact absurd hx (not_jobBody_s _)
  · refine gfp_coind fun x hx => ?_
    rcases hx with ⟨n, rfl⟩ | rfl
    · cases n with
      | zero => exact .inl rfl
      | succ n => exact .inr (.inl ⟨n, rfl, .inl ⟨n, rfl⟩⟩)
    · exact .inr (.inr ⟨rfl, .inr rfl⟩)

/-- `c` is in the greatest fixed point of `B` but not in the least. -/
theorem gfp_jobBody_c_and_not_lfp_jobBody_c : gfp JobBody c ∧ ¬ lfp JobBody c := by
  rw [gfp_jobBody, lfp_jobBody]
  exact ⟨.inr rfl, fun ⟨_, h⟩ => by cases h⟩

/-- `s` is in neither fixed point of `B`. -/
theorem not_gfp_jobBody_s : ¬ gfp JobBody s := by
  rw [gfp_unfold jobBody_monotone]; exact not_jobBody_s _

theorem not_lfp_jobBody_s : ¬ lfp JobBody s :=
  fun h => not_gfp_jobBody_s (lfp_le_gfp jobBody_monotone s h)

/-! ### The protocol reading -/

/-- The outcome of one invocation of a job holding the reservation. -/
inductive Outcome where
  /-- The invocation returns, having discharged the obligation. -/
  | discharge
  /-- The invocation returns, having published the successor `k` to the same slot. -/
  | handoff (k : Job)
  /-- The invocation does not return. -/
  | spin

/-- One invocation: `j 0` discharges, `j (n + 1)` hands off to `j n`, `c` hands off to itself,
and `s` spins. -/
def Job.step : Job → Outcome
  | j 0 => .discharge
  | j (n + 1) => .handoff (j n)
  | c => .handoff c
  | s => .spin

/-- `B(X)` is the set of jobs whose invocation returns, having either discharged the obligation
or handed off to a member of `X`. -/
theorem jobBody_iff_step {X : Job → Prop} {x : Job} :
    JobBody X x ↔ x.step = .discharge ∨ ∃ k, x.step = .handoff k ∧ X k := by
  cases x with
  | j n =>
    cases n with
    | zero => simp [JobBody, Job.step]
    | succ n => simp [JobBody, Job.step]
  | c => simp [JobBody, Job.step]
  | s => simp [JobBody, Job.step]

/-- `DischargesAfter n x`: the handoff chain from `x` discharges after exactly `n` handoffs. -/
def DischargesAfter : Nat → Job → Prop
  | 0, x => x.step = .discharge
  | n + 1, x => ∃ k, x.step = .handoff k ∧ DischargesAfter n k

/-- A job is in the least fixed point of `B` iff its handoff chain discharges after finitely
many handoffs. -/
theorem lfp_jobBody_iff {x : Job} : lfp JobBody x ↔ ∃ n, DischargesAfter n x := by
  constructor
  · refine fun h => lfp_ind (F := JobBody) (x := fun x => ∃ n, DischargesAfter n x)
      (fun x hx => ?_) x h
    rcases jobBody_iff_step.1 hx with h | ⟨k, hk, n, hn⟩
    · exact ⟨0, h⟩
    · exact ⟨n + 1, k, hk, hn⟩
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero =>
      rw [lfp_unfold jobBody_monotone]; exact jobBody_iff_step.2 (.inl hn)
    | succ n ih =>
      obtain ⟨k, hk, hn⟩ := hn
      rw [lfp_unfold jobBody_monotone]; exact jobBody_iff_step.2 (.inr ⟨k, hk, ih hn⟩)

/-- `c` is in the greatest fixed point of `B`, each of its invocations returns (handing off to
`c` itself), and its handoff chain never discharges. -/
theorem gfp_jobBody_c_and_not_dischargesAfter :
    gfp JobBody c ∧ c.step = .handoff c ∧ ∀ n, ¬ DischargesAfter n c := by
  refine ⟨gfp_jobBody_c_and_not_lfp_jobBody_c.1, rfl, fun n h => ?_⟩
  exact gfp_jobBody_c_and_not_lfp_jobBody_c.2 (lfp_jobBody_iff.2 ⟨n, h⟩)

end Jobs

end Calculations
end NoStepIndex

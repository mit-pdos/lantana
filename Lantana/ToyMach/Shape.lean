/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Step
public import Lantana.ProgramLogic.Configuration

/-! # ToyMach: the shape of the pool

`Shape tp σ`: the pool is the power thread followed, for each generation powered on, by its
primary, its secondary and its device, in order; the generations powered on are `State.eras`,
the current one included while the power is on.  Each thread sits at its slot (`Expr.slot`).
The shape holds initially (`Shape.init`), every step keeps it (`Shape.step`, `Shape.threadStep`,
`Shape.traceStep`), and it gives the positions of the current generation's threads
(`Shape.getElem?_current`) and bounds the generation of every thread
(`Shape.gen_lt_eras_of_hart`, `Shape.gen_lt_eras_of_dev`).
Every step keeps every view an index of the stores (`viewOk_of_traceStep`), and where it is, a
trace step is a thread step (`traceStep_iff_threadStep_of_viewOk`).
See `docs/toymach.md`, §1. -/

@[expose] public section

namespace Lantana.ToyMach

open Iris.ProgramLogic (toVal Language PrimStep)
open Iris.ProgramLogic.PrimStep (primStep)

/-- The slot of a thread in the pool: `0` for the power thread, then the primary, the secondary
and the device of each generation. -/
def Expr.slot : Expr → Nat
  | .power => 0
  | .hart gen .primary _ => 3 * gen + 1
  | .hart gen .secondary _ => 3 * gen + 2
  | .dev gen _ => 3 * gen + 3

/-- The number of generations powered on: the current one counts while the power is on. -/
def State.eras (σ : State) : Nat := if σ.pow then σ.gen + 1 else σ.gen

/-- The shape of the pool: the power thread, then for each generation powered on its primary,
its secondary and its device, in order. -/
def Shape (tp : ThreadPool Expr) (σ : State) : Prop :=
  tp.length = 3 * σ.eras + 1 ∧ ∀ j (e : Expr), tp[j]? = some e → e.slot = j

variable {tp : ThreadPool Expr} {σ σ' : State} {i j gen g : Nat} {h : HartId} {m : Prog}
  {d : DevProg} {e e' : Expr} {es : List Event} {efs : List Expr}

/-! ## Slots -/

namespace Expr

theorem slot_eq_zero_iff : e.slot = 0 ↔ e = .power := by
  refine ⟨fun hs => ?_, fun he => he ▸ rfl⟩
  rcases e with _ | ⟨_, _ | _, _⟩ | _ <;> simp_all [slot]

theorem slot_hart_eq_slot_hart {m' : Prog} : (hart gen h m').slot = (hart gen h m).slot := by
  cases h <;> rfl

theorem slot_dev_eq_slot_dev {d' : DevProg} : (dev gen d').slot = (dev gen d).slot := rfl

/-- The thread at slot `3 * g + 1` is the primary of generation `g`. -/
theorem slot_eq_primary_iff : e.slot = 3 * g + 1 ↔ ∃ m, e = .hart g .primary m := by
  refine ⟨fun hs => ?_, fun ⟨_, he⟩ => he ▸ rfl⟩
  rcases e with _ | ⟨g', _ | _, m⟩ | _ <;> simp only [slot] at hs
  · omega
  · exact ⟨m, by rw [show g' = g by omega]⟩
  · omega
  · omega

/-- The thread at slot `3 * g + 2` is the secondary of generation `g`. -/
theorem slot_eq_secondary_iff : e.slot = 3 * g + 2 ↔ ∃ m, e = .hart g .secondary m := by
  refine ⟨fun hs => ?_, fun ⟨_, he⟩ => he ▸ rfl⟩
  rcases e with _ | ⟨g', _ | _, m⟩ | _ <;> simp only [slot] at hs
  · omega
  · omega
  · exact ⟨m, by rw [show g' = g by omega]⟩
  · omega

/-- The thread at slot `3 * g + 3` is the device of generation `g`. -/
theorem slot_eq_dev_iff : e.slot = 3 * g + 3 ↔ ∃ d, e = .dev g d := by
  refine ⟨fun hs => ?_, fun ⟨_, he⟩ => he ▸ rfl⟩
  rcases e with _ | ⟨g', _ | _, m⟩ | ⟨g', d⟩ <;> simp only [slot] at hs
  · omega
  · omega
  · omega
  · exact ⟨d, by rw [show g' = g by omega]⟩

/-- A hart of generation `gen` sits at slot `3 * gen + 1` or `3 * gen + 2`. -/
theorem slot_hart_eq :
    (hart gen h m).slot = 3 * gen + 1 ∨ (hart gen h m).slot = 3 * gen + 2 := by
  cases h
  · exact .inl rfl
  · exact .inr rfl

end Expr

/-! ## The shape and its positions -/

namespace Shape

theorem slot_eq (hS : Shape tp σ) (hj : tp[j]? = some e) : e.slot = j := hS.2 j e hj

/-- The power thread is at position `0`. -/
theorem getElem?_zero (hS : Shape tp σ) : tp[0]? = some .power := by
  obtain ⟨e, he⟩ : ∃ e, tp[0]? = some e :=
    Option.isSome_iff_exists.mp (by simp [hS.1])
  rw [he, Expr.slot_eq_zero_iff.mp (hS.slot_eq he)]

/-- Every hart belongs to a generation powered on. -/
theorem gen_lt_eras_of_hart (hS : Shape tp σ) (hj : tp[j]? = some (.hart g h m)) :
    g < σ.eras := by
  have hs := hS.slot_eq hj
  have hlt := (List.getElem?_eq_some_iff.mp hj).1
  have := Expr.slot_hart_eq (gen := g) (h := h) (m := m)
  rw [hS.1] at hlt
  omega

/-- Every device belongs to a generation powered on. -/
theorem gen_lt_eras_of_dev (hS : Shape tp σ) (hj : tp[j]? = some (.dev g d)) : g < σ.eras := by
  have hs := hS.slot_eq hj
  have hlt := (List.getElem?_eq_some_iff.mp hj).1
  simp only [Expr.slot] at hs
  rw [hS.1] at hlt
  omega

/-- While the power is on, the pool ends with the threads of the current generation. -/
theorem length_of_pow_eq_true (hS : Shape tp σ) (hp : σ.pow = true) :
    tp.length = 3 * σ.gen + 4 := by
  rw [hS.1]
  simp [State.eras, hp]
  omega

/-- While the power is off, every hart and device is of an older generation. -/
theorem length_of_pow_eq_false (hS : Shape tp σ) (hp : σ.pow = false) :
    tp.length = 3 * σ.gen + 1 := by
  rw [hS.1]
  simp [State.eras, hp]

/-- While the power is on, the primary, the secondary and the device of the current generation
are at positions `3 * σ.gen + 1` to `3 * σ.gen + 3`. -/
theorem getElem?_current (hS : Shape tp σ) (hp : σ.pow = true) :
    (∃ m, tp[3 * σ.gen + 1]? = some (.hart σ.gen .primary m)) ∧
      (∃ m, tp[3 * σ.gen + 2]? = some (.hart σ.gen .secondary m)) ∧
      ∃ d, tp[3 * σ.gen + 3]? = some (.dev σ.gen d) := by
  have hlen := hS.length_of_pow_eq_true hp
  have hget (k : Nat) (hk : k < 4) : ∃ e, tp[3 * σ.gen + k]? = some e :=
    Option.isSome_iff_exists.mp (by simp [hlen]; omega)
  obtain ⟨e₁, h₁⟩ := hget 1 (by omega)
  obtain ⟨e₂, h₂⟩ := hget 2 (by omega)
  obtain ⟨e₃, h₃⟩ := hget 3 (by omega)
  obtain ⟨m₁, rfl⟩ := Expr.slot_eq_primary_iff.mp (hS.slot_eq h₁)
  obtain ⟨m₂, rfl⟩ := Expr.slot_eq_secondary_iff.mp (hS.slot_eq h₂)
  obtain ⟨d, rfl⟩ := Expr.slot_eq_dev_iff.mp (hS.slot_eq h₃)
  exact ⟨⟨m₁, h₁⟩, ⟨m₂, h₂⟩, ⟨d, h₃⟩⟩

/-! ## Every step keeps the shape -/

/-- The shape holds initially: the power thread alone, the power off, generation `0`. -/
theorem init (μ : MState) : Shape [.power] ⟨μ, 0, false⟩ := by
  refine ⟨rfl, fun j e hj => ?_⟩
  rcases j with _ | j
  · cases hj
    rfl
  · simp at hj

/-- Thread `i` replaced by a thread of its slot and threads of the next slots appended. -/
theorem set_append (hS : Shape tp σ) (hi : tp[i]? = some e) (he : e'.slot = e.slot)
    (hefs : ∀ j (e : Expr), efs[j]? = some e → e.slot = tp.length + j)
    (hlen : tp.length + efs.length = 3 * σ'.eras + 1) : Shape (tp.set i e' ++ efs) σ' := by
  refine ⟨by simpa using hlen, fun j e'' hj => ?_⟩
  rcases Nat.lt_or_ge j tp.length with hlt | hge
  · rw [List.getElem?_append_left (by simpa using hlt)] at hj
    by_cases hij : i = j
    · subst hij
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1] at hj
      cases hj
      rw [he]
      exact hS.slot_eq hi
    · rw [List.getElem?_set_ne hij] at hj
      exact hS.slot_eq hj
  · rw [List.getElem?_append_right (by simpa using hge), List.length_set] at hj
    have := hefs _ _ hj
    omega

/-- Every step keeps the shape. -/
theorem step (hS : Shape tp σ) (hi : tp[i]? = some e) (hs : primStep (e, σ) es (e', σ', efs)) :
    Shape (tp.set i e' ++ efs) σ' := by
  have heras (hg : σ'.gen = σ.gen) (hp : σ'.pow = σ.pow) : σ'.eras = σ.eras := by
    simp only [State.eras, hg, hp]
  cases e with
  | power =>
    obtain ⟨rfl, ⟨hp, -, rfl, rfl⟩ | ⟨hp, -, rfl, rfl⟩⟩ := hs
    · refine hS.set_append hi rfl (fun _ _ h => by simp at h) ?_
      simp [hS.1, State.eras, hp]
    · refine hS.set_append hi rfl (fun j e hj => ?_) ?_
      · rw [hS.length_of_pow_eq_false hp]
        rcases j with _ | _ | _ | j <;> simp [powerFork] at hj <;> subst hj <;> simp [Expr.slot]
      · simp [hS.length_of_pow_eq_false hp, State.eras, powerFork]
        omega
  | hart =>
    obtain ⟨-, rfl, ⟨_, rfl⟩, hg, hp⟩ := primStep_hart_inv hs
    exact hS.set_append hi Expr.slot_hart_eq_slot_hart (fun _ _ h => by simp at h)
      (by simpa [heras hg hp] using hS.1)
  | dev =>
    obtain ⟨rfl, ⟨_, rfl⟩, hg, hp, -⟩ := primStep_dev_inv hs
    exact hS.set_append hi Expr.slot_dev_eq_slot_dev (fun _ _ h => by simp at h)
      (by simpa [heras hg hp] using hS.1)

/-- Every thread step keeps the shape. -/
theorem threadStep {ρ ρ' : Cfg Expr State} (hS : Shape ρ.1 ρ.2) (hs : ThreadStep i ρ es ρ') :
    Shape ρ'.1 ρ'.2 := by
  cases hs with
  | step hi hp => exact hS.step hi hp

/-- Every trace step keeps the shape. -/
theorem traceStep {ρ ρ' : Cfg Expr State} (hS : Shape ρ.1 ρ.2) (hs : TraceStep i ρ es ρ') :
    Shape ρ'.1 ρ'.2 := by
  rcases hs with hs | ⟨-, ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩
  · exact hS.threadStep hs
  · exact hS
  · exact hS

end Shape

/-! ## Views along configurations -/

/-- Every thread step keeps every view an index of the stores. -/
theorem viewOk_of_threadStep {ρ ρ' : Cfg Expr State} (hs : ThreadStep i ρ es ρ')
    (hv : ρ.2.m.ViewOk) : ρ'.2.m.ViewOk := by
  cases hs with
  | step _ hp => exact viewOk_of_primStep hp hv

/-- Every trace step keeps every view an index of the stores. -/
theorem viewOk_of_traceStep {ρ ρ' : Cfg Expr State} (hs : TraceStep i ρ es ρ')
    (hv : ρ.2.m.ViewOk) : ρ'.2.m.ViewOk := by
  rcases hs with hs | ⟨-, ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩
  · exact viewOk_of_threadStep hs hv
  · exact hv
  · exact hv

/-- Where every view is an index of the stores, a trace step is a thread step: no thread is a
value and none is stuck. -/
theorem traceStep_iff_threadStep_of_viewOk {ρ ρ' : Cfg Expr State} (hv : ρ.2.m.ViewOk) :
    TraceStep i ρ es ρ' ↔ ThreadStep i ρ es ρ' := by
  refine ⟨fun hs => ?_, .inl⟩
  rcases hs with hs | ⟨-, ⟨_, _, hval, -⟩ | ⟨e, _, hst, -⟩⟩
  · exact hs
  · cases hval
  · exact absurd hst (not_stuck_of_viewOk hv e)

end Lantana.ToyMach

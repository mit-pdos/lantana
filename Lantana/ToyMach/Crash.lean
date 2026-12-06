/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Shape
public import Lantana.ProgramLogic.Lifting

/-! # ToyMach: crashed threads

The crashed threads of a configuration (`Cfg.Crashed`) under the toy's `Crash` instance.  A step
of a hart or of the device keeps the statuses (`crashed_eq_of_primStep_hart`,
`crashed_eq_of_primStep_dev`, `keepsCrashed_hart`, `keepsCrashed_dev`).  The power thread is
crashed wherever it is (`crashed_of_power`).  The cut crashes the harts and the device of the
current generation and no thread recovers (`crashed_cut_iff`, `crashed_of_cut`), which with the
shape of the pool are the threads at positions `3 * gen + 1` to `3 * gen + 3`
(`Shape.crashed_cut_eq`).  The power-on keeps the statuses (`Shape.crashed_powerOn_eq`): the
forked threads are not crashed after it (`not_crashed_powerOn`) and, by the shape, no older
thread is of the current generation.
See `docs/toymach.md`, §1. -/

@[expose] public section

namespace Lantana.ToyMach

open Iris.ProgramLogic (toVal Language PrimStep)
open Iris.ProgramLogic.PrimStep (primStep)

variable {tp : ThreadPool Expr} {i j gen : Nat} {h : HartId} {m : Prog} {d : DevProg}
  {e e₁ e₂ : Expr} {σ σ₁ σ₂ : State} {es : List Event} {efs : List Expr}

/-! ## The status of a thread -/

theorem crashed_power (σ : State) : Crash.crashed Expr.power σ := trivial

theorem crashed_hart_iff : Crash.crashed (Expr.hart gen h m) σ ↔ ¬ σ.Live gen := .rfl

theorem crashed_dev_iff : Crash.crashed (Expr.dev gen d) σ ↔ ¬ σ.Live gen := .rfl

/-- The status of a thread depends on the state only through the generation and the power bit. -/
theorem crashed_congr (hg : σ₂.gen = σ₁.gen) (hp : σ₂.pow = σ₁.pow) (e : Expr) :
    Crash.crashed e σ₂ ↔ Crash.crashed e σ₁ := by
  have hl (g : Nat) : σ₂.Live g ↔ σ₁.Live g := by simp only [State.Live, hg, hp]
  cases e with
  | power => exact .rfl
  | hart g _ _ => exact not_congr (hl g)
  | dev g _ => exact not_congr (hl g)

/-- While the power is off, every thread is crashed. -/
theorem crashed_of_pow_eq_false (hp : σ.pow = false) (e : Expr) : Crash.crashed e σ := by
  have hl (g : Nat) : ¬ σ.Live g := fun h' => by rw [h'.1] at hp; cases hp
  cases e with
  | power => trivial
  | hart g _ _ => exact hl g
  | dev g _ => exact hl g

instance (e : Expr) (σ : State) : Decidable (Crash.crashed e σ) :=
  match e with
  | .power => isTrue trivial
  | .hart gen _ _ => inferInstanceAs (Decidable (¬ σ.Live gen))
  | .dev gen _ => inferInstanceAs (Decidable (¬ σ.Live gen))

/-! ## The crashed threads of a configuration -/

/-- Thread `j` is crashed when its entry is. -/
theorem crashed_iff_mem_getElem? {ρ : Cfg Expr State} :
    Cfg.Crashed ρ j ↔ ∃ e ∈ ρ.1[j]?, Crash.crashed e ρ.2 :=
  .rfl

instance (ρ : Cfg Expr State) (j : ThreadId) : Decidable (Cfg.Crashed ρ j) :=
  decidable_of_iff _ crashed_iff_mem_getElem?.symm

/-- The power thread is crashed wherever it is in the pool. -/
theorem crashed_of_power (hi : tp[i]? = some .power) (σ : State) : Cfg.Crashed (tp, σ) i :=
  ⟨_, hi, trivial⟩

/-- While the power is off, every thread of the pool is crashed. -/
theorem crashed_iff_of_pow_eq_false (hp : σ.pow = false) :
    Cfg.Crashed (tp, σ) j ↔ j < tp.length := by
  refine ⟨Cfg.Crashed.lt_length, fun hj => ?_⟩
  exact ⟨_, List.getElem?_eq_getElem hj, crashed_of_pow_eq_false hp _⟩

/-- A step of thread `i` to an expression of the same status, with every status kept by the
state, keeps the statuses. -/
theorem crashed_set_eq (hi : tp[i]? = some e₁) (h₂ : Crash.crashed e₂ σ₂ ↔ Crash.crashed e₁ σ₁)
    (h : ∀ e : Expr, Crash.crashed e σ₂ ↔ Crash.crashed e σ₁) :
    Cfg.Crashed (tp.set i e₂, σ₂) = Cfg.Crashed (tp, σ₁) := by
  refine Cfg.crashed_eq_of_iff fun j => ?_
  by_cases hij : i = j
  · subst hij
    rw [show Cfg.Crashed (tp.set i e₂, σ₂) i ↔ Crash.crashed e₂ σ₂ from
      ⟨fun ⟨e, he, hc⟩ => by
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1] at he
          cases he
          exact hc,
        fun hc => ⟨e₂, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1, hc⟩⟩,
      h₂]
    exact ⟨fun hc => ⟨e₁, hi, hc⟩, fun ⟨e, he, hc⟩ => by rw [hi] at he; cases he; exact hc⟩
  · exact exists_congr fun e => by
      dsimp only
      rw [List.getElem?_set_ne hij]
      exact and_congr_right fun _ => h e

/-- A hart's step keeps the statuses. -/
theorem crashed_eq_of_primStep_hart (hi : tp[i]? = some (.hart gen h m))
    (hs : primStep (Expr.hart gen h m, σ₁) es (e₂, σ₂, efs)) :
    Cfg.Crashed (tp.set i e₂ ++ efs, σ₂) = Cfg.Crashed (tp, σ₁) := by
  obtain ⟨-, rfl, ⟨m', rfl⟩, hg, hp⟩ := primStep_hart_inv hs
  rw [List.append_nil]
  exact crashed_set_eq hi (crashed_congr hg hp (.hart gen h m')) (crashed_congr hg hp)

/-- The device's step keeps the statuses. -/
theorem crashed_eq_of_primStep_dev (hi : tp[i]? = some (.dev gen d))
    (hs : primStep (Expr.dev gen d, σ₁) es (e₂, σ₂, efs)) :
    Cfg.Crashed (tp.set i e₂ ++ efs, σ₂) = Cfg.Crashed (tp, σ₁) := by
  obtain ⟨rfl, ⟨d', rfl⟩, hg, hp, -⟩ := primStep_dev_inv hs
  rw [List.append_nil]
  exact crashed_set_eq hi (crashed_congr hg hp (.dev gen d')) (crashed_congr hg hp)

/-- Every step of a hart keeps the statuses. -/
theorem keepsCrashed_hart (i : ThreadId) (gen : Nat) (h : HartId) (m : Prog) :
    KeepsCrashed (Ectx := Unit) i (Expr.hart gen h m) :=
  fun _ _ _ _ _ _ _ _ hi hs => crashed_eq_of_primStep_hart hi hs

/-- Every step of the device keeps the statuses. -/
theorem keepsCrashed_dev (i : ThreadId) (gen : Nat) (d : DevProg) :
    KeepsCrashed (Ectx := Unit) i (Expr.dev gen d) :=
  fun _ _ _ _ _ _ _ _ hi hs => crashed_eq_of_primStep_dev hi hs

/-! ## The cut -/

section Cut

variable (hi : tp[i]? = some .power) (hp : σ₁.pow = true)
  (hs : primStep (Expr.power, σ₁) es (e₂, σ₂, efs))
include hi hp hs

/-- The cut leaves the pool as it is. -/
theorem set_append_eq_of_cut : tp.set i e₂ ++ efs = tp := by
  obtain ⟨rfl, -, rfl, -⟩ := (primStep_power_iff_of_pow_eq_true hp).1 hs
  rw [List.append_nil]
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hi
  rw [← he, List.set_getElem_self]

/-- After the cut, every thread of the pool is crashed. -/
theorem crashed_cut_iff_lt_length : Cfg.Crashed (tp.set i e₂ ++ efs, σ₂) j ↔ j < tp.length := by
  obtain ⟨-, -, -, rfl⟩ := (primStep_power_iff_of_pow_eq_true hp).1 hs
  rw [set_append_eq_of_cut hi hp hs]
  exact crashed_iff_of_pow_eq_false rfl

/-- A thread crashed before the cut is crashed after it. -/
theorem crashed_of_cut (hc : Cfg.Crashed (tp, σ₁) j) : Cfg.Crashed (tp.set i e₂ ++ efs, σ₂) j :=
  (crashed_cut_iff_lt_length hi hp hs).2 hc.lt_length

/-- The threads that the cut crashes: the harts and the device of the current generation. -/
theorem crashed_cut_iff :
    (¬ Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i e₂ ++ efs, σ₂) j) ↔
      (∃ h m, tp[j]? = some (.hart σ₁.gen h m)) ∨ ∃ d, tp[j]? = some (.dev σ₁.gen d) := by
  rw [crashed_cut_iff_lt_length hi hp hs]
  constructor
  · rintro ⟨hnc, hj⟩
    obtain ⟨e, he⟩ : ∃ e, tp[j]? = some e := ⟨_, List.getElem?_eq_getElem hj⟩
    have hl : ¬ Crash.crashed e σ₁ := fun hc => hnc ⟨e, he, hc⟩
    cases e with
    | power => exact absurd trivial hl
    | hart g h m =>
      obtain rfl : σ₁.gen = g := (Classical.not_not.mp hl).2
      exact .inl ⟨h, m, he⟩
    | dev g d =>
      obtain rfl : σ₁.gen = g := (Classical.not_not.mp hl).2
      exact .inr ⟨d, he⟩
  · rintro (⟨h, m, he⟩ | ⟨d, he⟩)
    · refine ⟨fun ⟨e, he', hc⟩ => ?_, (List.getElem?_eq_some_iff.mp he).1⟩
      rw [he] at he'
      cases he'
      exact hc ⟨hp, rfl⟩
    · refine ⟨fun ⟨e, he', hc⟩ => ?_, (List.getElem?_eq_some_iff.mp he).1⟩
      rw [he] at he'
      cases he'
      exact hc ⟨hp, rfl⟩

/-- No thread recovers at the cut. -/
theorem recovered_cut_eq :
    (fun j => Cfg.Crashed (tp, σ₁) j ∧ ¬ Cfg.Crashed (tp.set i e₂ ++ efs, σ₂) j) = fun _ => False :=
  funext fun _ => propext ⟨fun ⟨hc, hnc⟩ => hnc (crashed_of_cut hi hp hs hc), False.elim⟩

/-- With the shape, the threads that the cut crashes are those at positions `3 * σ₁.gen + 1` to
`3 * σ₁.gen + 3`. -/
theorem Shape.crashed_cut_eq (hS : Shape tp σ₁) :
    (fun j => ¬ Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i e₂ ++ efs, σ₂) j) =
      fun j => 3 * σ₁.gen + 1 ≤ j ∧ j < 3 * σ₁.gen + 4 := by
  refine funext fun j => propext ((crashed_cut_iff hi hp hs).trans ⟨fun h' => ?_, fun h' => ?_⟩)
  · have hlen := hS.length_of_pow_eq_true hp
    rcases h' with ⟨h, m, he⟩ | ⟨d, he⟩
    · have := hS.slot_eq he
      have := Expr.slot_hart_eq (gen := σ₁.gen) (h := h) (m := m)
      have := (List.getElem?_eq_some_iff.mp he).1
      omega
    · have := hS.slot_eq he
      have := (List.getElem?_eq_some_iff.mp he).1
      simp only [Expr.slot] at *
      omega
  · obtain ⟨⟨m₁, h₁⟩, ⟨m₂, h₂⟩, ⟨d, h₃⟩⟩ := hS.getElem?_current hp
    obtain ⟨hlo, hhi⟩ := h'
    have hj : @Eq Nat j (3 * σ₁.gen + 1) ∨ @Eq Nat j (3 * σ₁.gen + 2) ∨
        @Eq Nat j (3 * σ₁.gen + 3) := by
      omega
    rcases hj with rfl | rfl | rfl
    · exact .inl ⟨_, _, h₁⟩
    · exact .inl ⟨_, _, h₂⟩
    · exact .inr ⟨_, h₃⟩

end Cut

/-! ## The power-on -/

section PowerOn

variable (hi : tp[i]? = some .power) (hp : σ₁.pow = false)
  (hs : primStep (Expr.power, σ₁) es (e₂, σ₂, efs))
include hi hp hs

/-- The power-on appends the threads of the current generation to the pool. -/
theorem set_append_eq_of_powerOn : tp.set i e₂ ++ efs = tp ++ powerFork σ₁.gen := by
  obtain ⟨rfl, -, rfl, -⟩ := (primStep_power_iff_of_pow_eq_false hp).1 hs
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hi
  rw [← he, List.set_getElem_self]

/-- The threads that the power-on forks are not crashed after it. -/
theorem not_crashed_powerOn (hj : tp.length ≤ j) :
    ¬ Cfg.Crashed (tp.set i e₂ ++ efs, σ₂) j := by
  obtain ⟨-, -, -, rfl⟩ := (primStep_power_iff_of_pow_eq_false hp).1 hs
  rw [set_append_eq_of_powerOn hi hp hs]
  rintro ⟨e, he, hc⟩
  rw [List.getElem?_append_right hj] at he
  rcases hk : j - tp.length with _ | _ | _ | k <;> rw [hk] at he <;> simp [powerFork] at he <;>
    subst he <;> exact hc ⟨rfl, rfl⟩

/-- With the shape, the power-on keeps the statuses: the forked threads are not crashed after
it, and no older thread is of the current generation. -/
theorem Shape.crashed_powerOn_eq (hS : Shape tp σ₁) :
    Cfg.Crashed (tp.set i e₂ ++ efs, σ₂) = Cfg.Crashed (tp, σ₁) := by
  refine Cfg.crashed_eq_of_iff fun j => ?_
  rw [crashed_iff_of_pow_eq_false hp]
  rcases Nat.lt_or_ge j tp.length with hj | hj
  · refine iff_of_true ?_ hj
    have hσ := ((primStep_power_iff_of_pow_eq_false hp).1 hs).2.2.2
    rw [set_append_eq_of_powerOn hi hp hs]
    obtain ⟨e, he⟩ : ∃ e, tp[j]? = some e := ⟨_, List.getElem?_eq_getElem hj⟩
    refine ⟨e, by rw [List.getElem?_append_left hj, he], ?_⟩
    have heras : σ₁.eras = σ₁.gen := by simp [State.eras, hp]
    subst hσ
    cases e with
    | power => trivial
    | hart g h m =>
      have := hS.gen_lt_eras_of_hart he
      exact fun hl => by rw [heras] at this; exact Nat.lt_irrefl _ (hl.2 ▸ this)
    | dev g d =>
      have := hS.gen_lt_eras_of_dev he
      exact fun hl => by rw [heras] at this; exact Nat.lt_irrefl _ (hl.2 ▸ this)
  · exact iff_of_false (not_crashed_powerOn hi hp hs hj) (Nat.not_lt.mpr hj)

end PowerOn

end Lantana.ToyMach

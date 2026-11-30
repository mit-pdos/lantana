/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Lang

/-! # ToyMach: the steps

The step of each kind of thread as an `iff` to rewrite with: a hart (`primStep_hart_iff_of_live`,
`primStep_hart_iff_of_not_live`), the device (`primStep_dev_iff_of_live`,
`primStep_dev_iff_of_not_live`) and the power thread (`primStep_power_iff_of_pow_eq_true`,
`primStep_power_iff_of_pow_eq_false`); a live hart's step by instruction (`HartStep.halt_iff` to
`HartStep.jump_iff`) and the device's by arm (`DevStep.top_iff`, `DevStep.pop_iff`).  What a step
emits and forks (`primStep_hart_inv`, `primStep_dev_inv`).  No thread is stuck: a hart whose view
is an index of the stores steps (`reducible_hart`), the device and the power thread always do;
`MState.ViewOk`, every hart's view is an index of the stores, holds after a reset and every step
keeps it (`MState.viewOk_reset`, `viewOk_of_primStep`), so that every thread steps
(`reducible_of_viewOk`).
-/

@[expose] public section

namespace Lantana.ToyMach

open Iris.ProgramLogic (toVal Language PrimStep)
open Iris.ProgramLogic.PrimStep (primStep)

variable {gen : Nat} {h : HartId} {m m' : Prog} {d d' : DevProg} {μ μ' : MState}
  {σ σ' : State} {es : List Event} {e e' : Expr} {efs : List Expr}

instance (σ : State) (gen : Nat) : Decidable (σ.Live gen) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (μ : MState) (h : HartId) : Decidable (μ.Blocked h) :=
  match hr : μ.resv with
  | none => isFalse fun ⟨_, h', _⟩ => by rw [hr] at h'; cases h'
  | some h' =>
    if hh : h' = h then isFalse fun ⟨_, h'', hne⟩ => by
      rw [hr] at h''
      cases h''
      exact hne hh
    else isTrue ⟨h', hr, hh⟩

/-! ## The step of each kind of thread -/

/-- The step of a hart. -/
theorem primStep_hart_iff : primStep (Expr.hart gen h m, σ) es (e', σ', efs) ↔
    es = [] ∧ efs = [] ∧
      ((σ.Live gen ∧ ∃ m' μ', HartStep h m σ.m m' μ' ∧ e' = .hart gen h m' ∧
          σ' = { σ with m := μ' }) ∨
        (¬ σ.Live gen ∧ e' = .hart gen h m ∧ σ' = σ)) :=
  .rfl

/-- The step of a live hart: one instruction of its program. -/
theorem primStep_hart_iff_of_live (hl : σ.Live gen) :
    primStep (Expr.hart gen h m, σ) es (e', σ', efs) ↔
      es = [] ∧ efs = [] ∧
        ∃ m' μ', HartStep h m σ.m m' μ' ∧ e' = .hart gen h m' ∧ σ' = { σ with m := μ' } := by
  rw [primStep_hart_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h' => h'.elim And.right fun h'' => absurd hl h''.1, fun h' => .inl ⟨hl, h'⟩⟩

/-- The step of a hart that is not live: it loops in place. -/
theorem primStep_hart_iff_of_not_live (hl : ¬ σ.Live gen) :
    primStep (Expr.hart gen h m, σ) es (e', σ', efs) ↔
      es = [] ∧ efs = [] ∧ e' = .hart gen h m ∧ σ' = σ := by
  rw [primStep_hart_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h' => h'.elim (fun h'' => absurd h''.1 hl) And.right, fun h' => .inr ⟨hl, h'⟩⟩

/-- The step of the device. -/
theorem primStep_dev_iff : primStep (Expr.dev gen d, σ) es (e', σ', efs) ↔
    efs = [] ∧
      ((σ.Live gen ∧ ∃ d' μ', DevStep d σ.m es d' μ' ∧ e' = .dev gen d' ∧
          σ' = { σ with m := μ' }) ∨
        (¬ σ.Live gen ∧ es = [] ∧ e' = .dev gen d ∧ σ' = σ)) :=
  .rfl

/-- The step of the live device: one step of its program. -/
theorem primStep_dev_iff_of_live (hl : σ.Live gen) :
    primStep (Expr.dev gen d, σ) es (e', σ', efs) ↔
      efs = [] ∧ ∃ d' μ', DevStep d σ.m es d' μ' ∧ e' = .dev gen d' ∧ σ' = { σ with m := μ' } := by
  rw [primStep_dev_iff]
  exact and_congr_right fun _ =>
    ⟨fun h' => h'.elim And.right fun h'' => absurd hl h''.1, fun h' => .inl ⟨hl, h'⟩⟩

/-- The step of a device that is not live: it loops in place. -/
theorem primStep_dev_iff_of_not_live (hl : ¬ σ.Live gen) :
    primStep (Expr.dev gen d, σ) es (e', σ', efs) ↔
      es = [] ∧ efs = [] ∧ e' = .dev gen d ∧ σ' = σ := by
  rw [primStep_dev_iff]
  refine ⟨fun ⟨hf, h'⟩ => ?_, fun ⟨he, hf, h'⟩ => ⟨hf, .inr ⟨hl, he, h'⟩⟩⟩
  rcases h' with h' | ⟨-, he, h'⟩
  · exact absurd h'.1 hl
  · exact ⟨he, hf, h'⟩

/-- The step of the power thread. -/
theorem primStep_power_iff : primStep (Expr.power, σ) es (e', σ', efs) ↔
    e' = .power ∧
      ((σ.pow = true ∧ es = [.powerOff] ∧ efs = [] ∧
          σ' = { σ with gen := σ.gen + 1, pow := false }) ∨
        (σ.pow = false ∧ es = [.powerOn] ∧ efs = powerFork σ.gen ∧
          σ' = { σ with m := MState.reset, pow := true })) :=
  .rfl

/-- The step of the power thread while the power is on: the cut. -/
theorem primStep_power_iff_of_pow_eq_true (hp : σ.pow = true) :
    primStep (Expr.power, σ) es (e', σ', efs) ↔
      e' = .power ∧ es = [.powerOff] ∧ efs = [] ∧
        σ' = { σ with gen := σ.gen + 1, pow := false } := by
  rw [primStep_power_iff]
  refine and_congr_right fun _ => ⟨fun h' => ?_, fun h' => .inl ⟨hp, h'⟩⟩
  rcases h' with ⟨-, h'⟩ | ⟨hp', -⟩
  · exact h'
  · rw [hp] at hp'
    cases hp'

/-- The step of the power thread while the power is off: the power-on. -/
theorem primStep_power_iff_of_pow_eq_false (hp : σ.pow = false) :
    primStep (Expr.power, σ) es (e', σ', efs) ↔
      e' = .power ∧ es = [.powerOn] ∧ efs = powerFork σ.gen ∧
        σ' = { σ with m := MState.reset, pow := true } := by
  rw [primStep_power_iff]
  refine and_congr_right fun _ => ⟨fun h' => ?_, fun h' => .inr ⟨hp, h'⟩⟩
  rcases h' with ⟨hp', -⟩ | ⟨-, h'⟩
  · rw [hp] at hp'
    cases hp'
  · exact h'

/-! ## A live hart's step by instruction -/

@[simp] theorem HartStep.halt_iff : HartStep h .halt μ m' μ' ↔ m' = .halt ∧ μ' = μ :=
  ⟨fun hs => by cases hs; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact .halt _⟩

@[simp] theorem HartStep.send_iff {b : Nat} {k : Prog} :
    HartStep h (.send b k) μ m' μ' ↔ m' = k ∧ μ' = { μ with queue := μ.queue ++ [b] } :=
  ⟨fun hs => by cases hs; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact .send _ _ _⟩

@[simp] theorem HartStep.store_iff {v : Nat} {k : Prog} :
    HartStep h (.store v k) μ m' μ' ↔
      (¬ μ.Blocked h ∧ m' = k ∧
          μ' = { μ with stores := μ.stores ++ [v],
                        view := fun h' => if h' = h then μ.stores.length else μ.view h' }) ∨
        (μ.Blocked h ∧ m' = .store v k ∧ μ' = μ) := by
  refine ⟨fun hs => ?_, fun h' => ?_⟩
  · cases hs with
    | store _ _ _ hb => exact .inl ⟨hb, rfl, rfl⟩
    | storeBlocked _ _ _ hb => exact .inr ⟨hb, rfl, rfl⟩
  · rcases h' with ⟨hb, rfl, rfl⟩ | ⟨hb, rfl, rfl⟩
    · exact .store _ _ _ hb
    · exact .storeBlocked _ _ _ hb

@[simp] theorem HartStep.load_iff {k : Nat → Prog} :
    HartStep h (.load k) μ m' μ' ↔
      ∃ t v, μ.view h ≤ t ∧ μ.stores[t]? = some v ∧ m' = k v ∧
        μ' = { μ with view := fun h' => if h' = h then t else μ.view h' } := by
  refine ⟨fun hs => ?_, ?_⟩
  · cases hs with
    | load _ _ t v ht hv => exact ⟨t, v, ht, hv, rfl, rfl⟩
  · rintro ⟨t, v, ht, hv, rfl, rfl⟩
    exact .load _ _ t v ht hv

@[simp] theorem HartStep.reserve_iff {k : Prog} :
    HartStep h (.reserve k) μ m' μ' ↔ m' = k ∧ μ' = { μ with resv := some h } :=
  ⟨fun hs => by cases hs; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact .reserve _ _⟩

@[simp] theorem HartStep.release_iff {k : Prog} :
    HartStep h (.release k) μ m' μ' ↔ m' = k ∧ μ' = { μ with resv := none } :=
  ⟨fun hs => by cases hs; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact .release _ _⟩

@[simp] theorem HartStep.jump_iff {l : Label} :
    HartStep h (.jump l) μ m' μ' ↔ m' = code l ∧ μ' = μ :=
  ⟨fun hs => by cases hs; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact .jump _ _⟩

/-! ## The live device's step by arm -/

@[simp] theorem DevStep.top_iff :
    DevStep .top μ es d' μ' ↔ es = [] ∧ μ' = μ ∧ (d' = .top ∨ d' = .pop) := by
  refine ⟨fun hs => ?_, fun ⟨hes, hμ, hd⟩ => ?_⟩
  · cases hs with
    | idle => exact ⟨rfl, rfl, .inl rfl⟩
    | choose => exact ⟨rfl, rfl, .inr rfl⟩
  · subst hes hμ
    rcases hd with rfl | rfl
    · exact .idle _
    · exact .choose _

@[simp] theorem DevStep.pop_iff :
    DevStep .pop μ es d' μ' ↔ d' = .top ∧
      ((∃ b q, μ.queue = b :: q ∧ es = [.byteOut b] ∧ μ' = { μ with queue := q }) ∨
        (μ.queue = [] ∧ es = [] ∧ μ' = μ)) := by
  refine ⟨fun hs => ?_, fun ⟨hd, h'⟩ => ?_⟩
  · cases hs with
    | pop b q _ hq => exact ⟨rfl, .inl ⟨b, q, hq, rfl, rfl⟩⟩
    | popEmpty _ hq => exact ⟨rfl, .inr ⟨hq, rfl, rfl⟩⟩
  · subst hd
    rcases h' with ⟨b, q, hq, rfl, rfl⟩ | ⟨hq, rfl, rfl⟩
    · exact .pop b q _ hq
    · exact .popEmpty _ hq

/-! ## What a step emits and forks -/

/-- A hart's step emits nothing and forks nothing; it leaves a hart of the same generation and id,
and keeps the generation and the power bit. -/
theorem primStep_hart_inv (hs : primStep (Expr.hart gen h m, σ) es (e', σ', efs)) :
    es = [] ∧ efs = [] ∧ (∃ m', e' = .hart gen h m') ∧ σ'.gen = σ.gen ∧ σ'.pow = σ.pow := by
  obtain ⟨rfl, rfl, ⟨-, m', μ', -, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ := hs
  · exact ⟨rfl, rfl, ⟨m', rfl⟩, rfl, rfl⟩
  · exact ⟨rfl, rfl, ⟨m, rfl⟩, rfl, rfl⟩

/-- A halted hart steps to itself. -/
theorem primStep_hart_halt (hs : primStep (Expr.hart gen h .halt, σ) es (e', σ', efs)) :
    e' = .hart gen h .halt := by
  obtain ⟨-, -, ⟨-, m', μ', hst, rfl, -⟩ | ⟨-, rfl, -⟩⟩ := hs
  · rw [(HartStep.halt_iff.1 hst).1]
  · rfl

/-- The device's step forks nothing and emits a byte only at a pop of a nonempty queue; it leaves
a device of the same generation, and keeps the generation and the power bit. -/
theorem primStep_dev_inv (hs : primStep (Expr.dev gen d, σ) es (e', σ', efs)) :
    efs = [] ∧ (∃ d', e' = .dev gen d') ∧ σ'.gen = σ.gen ∧ σ'.pow = σ.pow ∧
      (es = [] ∨ ∃ b q, σ.Live gen ∧ d = .pop ∧ σ.m.queue = b :: q ∧ es = [.byteOut b]) := by
  obtain ⟨rfl, ⟨hl, d', μ', hd, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩⟩ := hs
  · refine ⟨rfl, ⟨d', rfl⟩, rfl, rfl, ?_⟩
    cases hd with
    | idle => exact .inl rfl
    | choose => exact .inl rfl
    | pop b q _ hq => exact .inr ⟨b, q, hl, rfl, hq, rfl⟩
    | popEmpty => exact .inl rfl
  · exact ⟨rfl, ⟨d, rfl⟩, rfl, rfl, .inl rfl⟩

/-! ## No thread is stuck -/

/-- Every hart's view is an index of the stores. -/
def MState.ViewOk (μ : MState) : Prop := ∀ h, μ.view h < μ.stores.length

theorem MState.viewOk_reset : MState.reset.ViewOk := fun _ => Nat.zero_lt_one

/-- A hart's step keeps every view an index of the stores. -/
theorem MState.viewOk_of_hartStep (hs : HartStep h m μ m' μ') (hv : μ.ViewOk) : μ'.ViewOk := by
  cases hs with
  | halt => exact hv
  | send => exact hv
  | store =>
    intro h'
    simp only [List.length_append, List.length_singleton]
    split
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hv h')
  | storeBlocked => exact hv
  | load _ _ t _ _ ht =>
    intro h'
    dsimp only
    split
    · exact (List.getElem?_eq_some_iff.mp ht).1
    · exact hv h'
  | reserve => exact hv
  | release => exact hv
  | jump => exact hv

/-- The device's step keeps every view an index of the stores. -/
theorem MState.viewOk_of_devStep (hs : DevStep d μ es d' μ') (hv : μ.ViewOk) : μ'.ViewOk := by
  cases hs with
  | idle => exact hv
  | choose => exact hv
  | pop => exact hv
  | popEmpty => exact hv

/-- Every step keeps every view an index of the stores. -/
theorem viewOk_of_primStep (hs : primStep (e, σ) es (e', σ', efs)) (hv : σ.m.ViewOk) :
    σ'.m.ViewOk := by
  cases e with
  | power =>
    obtain ⟨-, ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩⟩ := hs
    · exact hv
    · exact MState.viewOk_reset
  | hart =>
    obtain ⟨-, -, ⟨-, _, _, hh, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := hs
    · exact MState.viewOk_of_hartStep hh hv
    · exact hv
  | dev =>
    obtain ⟨-, ⟨-, _, _, hd, -, rfl⟩ | ⟨-, -, -, rfl⟩⟩ := hs
    · exact MState.viewOk_of_devStep hd hv
    · exact hv

/-- A live hart whose view is an index of the stores can take a step at every instruction. -/
theorem exists_hartStep (hv : μ.view h < μ.stores.length) (m : Prog) :
    ∃ m' μ', HartStep h m μ m' μ' := by
  cases m with
  | halt => exact ⟨_, _, .halt μ⟩
  | send b k => exact ⟨_, _, .send b k μ⟩
  | store v k =>
    by_cases hb : μ.Blocked h
    · exact ⟨_, _, .storeBlocked v k μ hb⟩
    · exact ⟨_, _, .store v k μ hb⟩
  | load k => exact ⟨_, _, .load k μ _ _ (Nat.le_refl _) (List.getElem?_eq_getElem hv)⟩
  | reserve k => exact ⟨_, _, .reserve k μ⟩
  | release k => exact ⟨_, _, .release k μ⟩
  | jump l => exact ⟨_, _, .jump l μ⟩

/-- The live device can always take a step. -/
theorem exists_devStep (d : DevProg) (μ : MState) : ∃ es d' μ', DevStep d μ es d' μ' := by
  cases d with
  | top => exact ⟨_, _, _, .idle μ⟩
  | pop =>
    cases hq : μ.queue with
    | nil => exact ⟨_, _, _, .popEmpty μ hq⟩
    | cons b q => exact ⟨_, _, _, .pop b q μ hq⟩

/-- A hart that could take an instruction if it were live can step. -/
theorem reducible_hart_of_hartStep (hs : HartStep h m σ.m m' μ') :
    PrimStep.Reducible (Expr.hart gen h m, σ) := by
  by_cases hl : σ.Live gen
  · exact ⟨[], _, _, [], (primStep_hart_iff_of_live hl).2 ⟨rfl, rfl, m', μ', hs, rfl, rfl⟩⟩
  · exact ⟨[], _, _, [], (primStep_hart_iff_of_not_live hl).2 ⟨rfl, rfl, rfl, rfl⟩⟩

/-- A hart whose view is an index of the stores can step. -/
theorem reducible_hart (hv : σ.m.view h < σ.m.stores.length) :
    PrimStep.Reducible (Expr.hart gen h m, σ) :=
  let ⟨_, _, hs⟩ := exists_hartStep hv m
  reducible_hart_of_hartStep hs

/-- The device can always step. -/
theorem reducible_dev : PrimStep.Reducible (Expr.dev gen d, σ) := by
  by_cases hl : σ.Live gen
  · obtain ⟨es, d', μ', hs⟩ := exists_devStep d σ.m
    exact ⟨es, _, _, [], (primStep_dev_iff_of_live hl).2 ⟨rfl, d', μ', hs, rfl, rfl⟩⟩
  · exact ⟨[], _, _, [], (primStep_dev_iff_of_not_live hl).2 ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The power thread can always step. -/
theorem reducible_power : PrimStep.Reducible (Expr.power, σ) := by
  cases hp : σ.pow
  · exact ⟨_, _, _, _, (primStep_power_iff_of_pow_eq_false hp).2 ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨_, _, _, _, (primStep_power_iff_of_pow_eq_true hp).2 ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Where every view is an index of the stores, every thread can step. -/
theorem reducible_of_viewOk (hv : σ.m.ViewOk) (e : Expr) : PrimStep.Reducible (e, σ) := by
  cases e with
  | power => exact reducible_power
  | hart _ h _ => exact reducible_hart (hv h)
  | dev => exact reducible_dev

/-- Where every view is an index of the stores, no thread is stuck. -/
theorem not_stuck_of_viewOk (hv : σ.m.ViewOk) (e : Expr) : ¬ PrimStep.Stuck (e, σ) :=
  fun ⟨_, hirr⟩ =>
    let ⟨_, _, _, _, hs⟩ := reducible_of_viewOk hv e
    hirr _ _ _ _ hs

end Lantana.ToyMach

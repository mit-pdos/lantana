/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Lang

/-! # ToyMach: the order on programs

`Prog.Below m' m`: `m'` is what is left of `m` after one instruction that moves on.  The order is
well-founded (`Prog.wellFounded_below`) and irreflexive (`Prog.Below.irrefl`); `halt` and
`jump l` have nothing below them.  A hart's step lands below exactly when it changes the program
and is not a jump (`Prog.below_iff_of_hartStep`): a blocked store, a halt and a jump do not land
below (`Prog.below_or_of_hartStep`).
-/

@[expose] public section

namespace Lantana.ToyMach

/-- `m'` is what is left of `m` after one instruction that moves on. -/
inductive Prog.Below : Prog → Prog → Prop where
  | send (b : Nat) (k : Prog) : Below k (.send b k)
  | store (v : Nat) (k : Prog) : Below k (.store v k)
  | load (k : Nat → Prog) (v : Nat) : Below (k v) (.load k)
  | reserve (k : Prog) : Below k (.reserve k)
  | release (k : Prog) : Below k (.release k)

namespace Prog

/-- Every program is accessible from below. -/
theorem acc_below (m : Prog) : Acc Below m := by
  induction m with
  | halt => exact ⟨_, fun _ h => nomatch h⟩
  | send _ _ ih => exact ⟨_, fun _ h => by cases h; exact ih⟩
  | store _ _ ih => exact ⟨_, fun _ h => by cases h; exact ih⟩
  | load _ ih => exact ⟨_, fun _ h => by cases h; exact ih _⟩
  | reserve _ ih => exact ⟨_, fun _ h => by cases h; exact ih⟩
  | release _ ih => exact ⟨_, fun _ h => by cases h; exact ih⟩
  | jump _ => exact ⟨_, fun _ h => nomatch h⟩

/-- The order on programs is well-founded. -/
theorem wellFounded_below : WellFounded Below := ⟨acc_below⟩

/-- No program is below itself. -/
theorem Below.irrefl {m : Prog} : ¬ Below m m := by
  intro h
  induction acc_below m with
  | intro x _ ih => exact ih x h h

theorem Below.ne {m m' : Prog} (h : Below m' m) : m' ≠ m :=
  fun he => Below.irrefl (he ▸ h)

/-- Nothing is below `halt`. -/
theorem not_below_halt {m : Prog} : ¬ Below m .halt := nofun

/-- Nothing is below a jump. -/
theorem not_below_jump {m : Prog} {l : Label} : ¬ Below m (.jump l) := nofun

/-- A hart's step lands below, retries a halt or a blocked store in place, or jumps. -/
theorem below_or_of_hartStep {h : HartId} {m m' : Prog} {μ μ' : MState}
    (hs : HartStep h m μ m' μ') :
    Below m' m ∨ (m = .halt ∧ m' = m) ∨ (∃ v k, m = .store v k ∧ μ.Blocked h ∧ m' = m) ∨
      ∃ l, m = .jump l ∧ m' = code l := by
  cases hs with
  | halt => exact .inr (.inl ⟨rfl, rfl⟩)
  | send => exact .inl (.send _ _)
  | store => exact .inl (.store _ _)
  | storeBlocked v k _ hb => exact .inr (.inr (.inl ⟨v, k, rfl, hb, rfl⟩))
  | load k _ _ v => exact .inl (.load k v)
  | reserve => exact .inl (.reserve _)
  | release => exact .inl (.release _)
  | jump l => exact .inr (.inr (.inr ⟨l, rfl, rfl⟩))

/-- A hart's step lands below exactly when it changes the program and is not a jump. -/
theorem below_iff_of_hartStep {h : HartId} {m m' : Prog} {μ μ' : MState}
    (hs : HartStep h m μ m' μ') : Below m' m ↔ m' ≠ m ∧ ∀ l, m ≠ .jump l := by
  refine ⟨fun hb => ⟨hb.ne, fun l hl => not_below_jump (hl ▸ hb)⟩, fun ⟨hne, hj⟩ => ?_⟩
  rcases below_or_of_hartStep hs with hb | ⟨-, he⟩ | ⟨-, -, -, -, he⟩ | ⟨l, hl, -⟩
  · exact hb
  · exact absurd he hne
  · exact absurd he hne
  · exact absurd hl (hj l)

end Prog

end Lantana.ToyMach

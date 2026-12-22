/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.TemporalLaws

/-! # The ticket locks: what both locks use

Both ticket locks are the pair `(next, curr)` of the next ticket and the ticket served
(`vLock`), keep maps keyed by the tickets (`IntMap`), whose domain is an interval from `0` that a
new ticket extends (`dom_insert_succ`), and state starvation freedom as one trace property
(`starvationFree`): every pending ticket is eventually served. The ticket lock
(`Lantana/HeapLang/Lib/TicketLock.lean`) and the starvation-free ticket lock
(`Lantana/HeapLang/Lib/TicketLock2.lean`) import this file.

## Main statements
`vLock`, `IntMap`, `dom_insert_succ`, `dom_insert_same`, `starvationFree` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.TicketLock
open Iris Iris.Std
open Lantana Lantana.HeapLangNotation
open scoped Lantana.TrProp

/-- The lock `(next, curr)`. -/
abbrev vLock (next curr : Loc) : Val := hl_val((#next, #curr))

/-- Finite maps keyed by the integers, the tickets. -/
abbrev IntMap (V : Type _) := Std.ExtTreeMap Int V compare

/-- A ticket map whose domain is `0 ≤ t ≤ n` has no ticket `n + 1`, and with it inserted, its
domain is `0 ≤ t ≤ n + 1`. -/
theorem dom_insert_succ {V : Type _} {m : IntMap V} {n : Int}
    (h : ∀ t, (get? m t).isSome ↔ 0 ≤ t ∧ t ≤ n) (hn : 0 ≤ n) (v : V) :
    get? m (n + 1) = none ∧ ∀ t, (get? (insert m (n + 1) v) t).isSome ↔ 0 ≤ t ∧ t ≤ n + 1 := by
  refine ⟨?_, fun t => ?_⟩
  · have := h (n + 1)
    cases hm : get? m (n + 1) with
    | none => rfl
    | some _ => simp [hm] at this; omega
  · rw [LawfulPartialMap.get?_insert_isSome, h t]
    omega

/-- A ticket map whose domain is `0 ≤ t ≤ n` keeps it when a ticket of the domain is set. -/
theorem dom_insert_same {V : Type _} {m : IntMap V} {n k : Int}
    (h : ∀ t, (get? m t).isSome ↔ 0 ≤ t ∧ t ≤ n) (hk : 0 ≤ k ∧ k ≤ n) (v : V) :
    ∀ t, (get? (insert m k v) t).isSome ↔ 0 ≤ t ∧ t ≤ n := by
  intro t
  rw [LawfulPartialMap.get?_insert_isSome, h t]
  omega

/-- Starvation freedom: every pending ticket `t` (`c < t ≤ n`) is eventually served. -/
def starvationFree (next curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ (∀ₜ (n : Int) (c : Int) (t : Int), pointsToTr next hl_val(#n) →ₜ pointsToTr curr hl_val(#c) →ₜ
    ⌜c < t ∧ t ≤ n⌝ₜ →ₜ ◇ₜ pointsToTr curr hl_val(#t))

end Lantana.HeapLang.TicketLock

end

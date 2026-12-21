/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.ProgramLogic.TraceCells

/-! # Tests of the temporal registry

At the base of `LantanaTest/ProgramLogic/TraceCells.lean` for HeapLang: two registrations from
the empty registry, the agreement of snapshots, the marker argument, the base in fractions, and
a registration in the registry state, given the history.
See `Lantana/ProgramLogic/Registry.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.Registry
open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.HeapLang
open LantanaTest.ProgramLogic.TraceCells (Base Entry)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-! ## Registrations -/

/-- From the empty registry, register two entries; the second is at index `1`. The levels are
ordinals. -/
example (φ : TrProp (EventCfg Exp State Empty)) :
    regAuth [] ⊢@{iProp Base GF}
      |==> (regAuth [(0, .mark), (3, .always 1 nroot φ)] ∗ regIdx 1 3 (.always 1 nroot φ)) := by
  iintro Ha
  imod regAuth_append [] 0 .mark (by simp) $$ Ha with ⟨Ha, -⟩
  simp only [List.nil_append]
  imod regAuth_append [(0, .mark)] 3 (.always 1 nroot φ) (by simp) $$ Ha with ⟨Ha, Hi⟩
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
  imodintro
  iframe

/-! ## Lookups

The language of the registry is an output parameter: no annotations. -/

example (l : List (Nat × Entry)) (j p : Nat) (e : Entry) :
    regAuth l ⊢@{iProp Base GF} regIdx j p e -∗ ⌜l[j]? = some (p, e)⌝ :=
  regAuth_idx_lookup l j p e

/-- Two snapshots of the same index agree. -/
example (j p p' : Nat) (e e' : Entry) :
    regIdx j p e ∗ regIdx j p' e' ⊢@{iProp Base GF} ⌜p = p'⌝ := by
  iintro ⟨H, H'⟩
  icases regIdx_agree j p p' e e' $$ H H' with %⟨hp, -⟩
  ipureintro
  exact hp

/-- The marker argument: an entry not in the prefix that ends with the marker of position `5`
was registered at position `5` or later. -/
example (l : List (Nat × Entry)) (j p : Nat) (e : Entry) (hj : l.length ≤ j) :
    regLb (l ++ [(5, .mark)]) ∗ regIdx j p e ⊢@{iProp Base GF} ⌜5 ≤ p⌝ := by
  iintro ⟨Hl, Hi⟩
  icases regIdx_lb_pos (l := l ++ [(5, .mark)]) (m := 5) j p e (by simp) $$ Hl Hi with %h
  ipureintro
  rcases h with h | h
  · rw [List.getElem?_append_right hj] at h
    rcases hk : j - l.length with _ | k
    · rw [hk] at h
      cases h
      exact Nat.le_refl _
    · rw [hk] at h
      cases h
  · exact h

/-! ## The base -/

/-- The base is two halves at the same position. -/
example (m : Nat) :
    regBase 1 m ⊣⊢@{iProp Base GF} regBase (1 : Qp).half m ∗ regBase (1 : Qp).half m := by
  have e := (regBase_fractional (B := Base) (GF := GF) m).fractional (1 : Qp).half (1 : Qp).half
  rwa [Qp.half_add_half] at e

/-! ## Registration in the registry state, given the history -/

section
variable [LProgramG Base GF Exp State Empty Val]

example (Hd : Nat → Entry → iProp Base GF) (e : Entry) (h : List (HistEntry Exp State Empty))
    (n : Nat) (σ : State) (tp : ThreadPool Exp) (he : ⊢ Hd n e) :
    regStateWith Hd ∗ historyInterp h n σ tp ⊢@{iProp Base GF}
      |==> (historyInterp h n σ tp ∗ regStateWith Hd ∗ ∃ j, regIdx j n e) := by
  iintro ⟨Hs, HI⟩
  iapply regStateWith_register Hd e h n σ tp $$ Hs [] HI
  iintro %st -
  iapply he

end

end LantanaTest.ProgramLogic.Registry

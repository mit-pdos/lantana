/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Trace.Cameras
public import Lantana.HeapLang

/-! # Tests of the temporal registry

At the closed world of `LantanaTest.Trace.Cameras` for HeapLang: the allocation, a registration,
the agreement of snapshots, and the marker argument.
See `Lantana/ProgramLogic/TemporalRegistry.lean`. -/

namespace LantanaTest.ProgramLogic.TemporalRegistry

open Iris Iris.BI Iris.ProofMode Lantana Lantana.HeapLang

/-- The closed world for HeapLang. -/
noncomputable abbrev TestGF : WorldSig := Trace.Cameras.modelSig Empty Exp State Empty

/-- The entries of the registry at the closed world. -/
abbrev Entry := RegEntry TestGF.I (EventCfg Exp State Empty)

/-! ## Allocation -/

example : ⊢@{IProp TestGF} |==> ∃ _ : RegGS Exp State Empty TestGF, regAuth [] :=
  regGS_alloc

/-- Allocate the registry and register two entries; the second is at index `1`. -/
example (φ : TrProp (EventCfg Exp State Empty)) :
    ⊢@{IProp TestGF} |==> ∃ _ : RegGS Exp State Empty TestGF,
      regAuth [(0, .mark), (3, .always 0 nroot φ)] ∗ regIdx 1 3 (.always 0 nroot φ) := by
  imod regGS_alloc with ⟨%G, Ha⟩
  imod @regAuth_append _ _ _ _ _ _ _ G [] 0 .mark (by simp) $$ Ha with ⟨Ha, -⟩
  simp only [List.nil_append]
  imod @regAuth_append _ _ _ _ _ _ _ G [(0, .mark)] 3 (.always 0 nroot φ) (by simp) $$ Ha
    with ⟨Ha, Hi⟩
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
  imodintro
  iexists G
  iframe

/-! ## Lookups

The language of the registry is an output parameter: no annotations. -/

section
variable [RegGS Exp State Empty TestGF]

example (l : List (Nat × Entry)) (j p : Nat) (e : Entry) :
    regAuth l ⊢@{IProp TestGF} regIdx j p e -∗ ⌜l[j]? = some (p, e)⌝ :=
  regAuth_idx_lookup l j p e

/-- Two snapshots of the same index agree. -/
example (j p p' : Nat) (e e' : Entry) :
    regIdx j p e ∗ regIdx j p' e' ⊢@{IProp TestGF} ⌜p = p'⌝ := by
  iintro ⟨H, H'⟩
  icases regIdx_agree j p p' e e' $$ H H' with %⟨hp, -⟩
  ipureintro
  exact hp

/-- The marker argument: an entry not in the prefix that ends with the marker of position `5`
was registered at position `5` or later. -/
example (l : List (Nat × Entry)) (j p : Nat) (e : Entry) (hj : l.length ≤ j) :
    regLb (l ++ [(5, .mark)]) ∗ regIdx j p e ⊢@{IProp TestGF} ⌜5 ≤ p⌝ := by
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

end

/-! ## Registration in the registry state, given the history -/

section
variable [RegGS Exp State Empty TestGF] [HistGS Exp State Empty TestGF]
  [StateInterp Exp State Empty TestGF]

example (Hd : Nat → Entry → IProp TestGF) (e : Entry) (h : List (HistEntry Exp State Empty))
    (n : Nat) (σ : State) (tp : ThreadPool Exp) (he : ⊢ Hd n e) :
    regStateWith Hd ∗ historyInterp h n σ tp ⊢@{IProp TestGF}
      |==> (historyInterp h n σ tp ∗ regStateWith Hd ∗ ∃ j, regIdx j n e) := by
  iintro ⟨Hs, HI⟩
  iapply regStateWith_register Hd e h n σ tp $$ Hs [] HI
  iintro %st -
  iapply he

end

end LantanaTest.ProgramLogic.TemporalRegistry

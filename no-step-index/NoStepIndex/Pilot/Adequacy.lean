/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Pilot.OneStep

/-! # Adequacy of guarantees and registered formulas

`guar_adequacy`: if the system starts with the history of the run, the registry and `Q`, and
`⊢ Q ⊨ₜ G`, then `G` holds of the run, by `fupd_soundness`. `alwaysI_adequacy` registers a state
fact at the start and concludes it at every position; `alwaysI_nest_adequacy` registers a formula
nested in the invariant of another and concludes `always (always G)`. The ranks of the nested
formula at `I := Nat` are checked at the end. See `docs/trace-without-step-indexing.md`, §5. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode

universe u v

section Adequacy

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u} {C : Type v}
  [TraceG I B U C] [RunSpec C]

/-- **Adequacy of a guarantee**: a trace property guaranteed by a proposition held at the start
holds of the run. -/
theorem guar_adequacy {Rest : Nat → IProp I B U} {Q : IProp I B U} {t : I} [HasRank Q t]
    {G : TrProp C} {b : B} (hb : ✓ b) {τf : Nat → C} (hrun : Run τf)
    (hstep : ⊢ physStep (sys Rest)) (hQ : ⊢ Q ⊨ₜ G)
    (hinit : Pred.ownM (World.base b) ⊢ upd iprop(hist [τf 0] ∗ sys Rest 0 ∗ Q)) :
    G ⟨0, τf⟩ := by
  refine fupd_soundness (S := NSet.univ) (d := dec (TraceG.interp (C := C))) hb
    (hinit.trans ?_)
  have hr : RunAt [τf 0] 0 τf := ⟨hrun, histTrace_singleton τf, rfl⟩
  iintro H
  imod H with ⟨Hh, HS, HQ⟩
  ihave #Hg := hQ
  ihave #R := guar_elim (h := [τf 0]) (n := 0) rfl $$ [Hh HQ]
  · isplitl []
    · iexact Hg
    isplitl [Hh]
    · iexact Hh
    · iexact HQ
  ihave #ST := sysStep_sys hstep t
  ihave #R' := recordAt_elim $$ R
  iapply record_elim hr $$ [Hh HS]
  isplitl []
  · iexact R'
  isplitl []
  · iexact ST
  isplitl [Hh]
  · iexact Hh
  · iexact HS

/-- Registration at the start: from the empty registry and `P` with its guarantee, the system
and the formula `alwaysI N P G`. -/
theorem alwaysI_alloc_init {Rest : Nat → IProp I B U} {N : Name → Prop}
    (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) {P : IProp I B U} {s : I} [HasRank P s]
    {G : TrProp C} {c : C} (hG : ⊢ P ⊨ₜ G) :
    hist [c] ∗ regAuth ([] : List (Nat × RegEntry I C)) ∗ Rest 0 ∗ P ⊢
      upd iprop(hist [c] ∗ sys Rest 0 ∗ alwaysI N P G) := by
  iintro ⟨Hh, Ha, HR, HP⟩
  ihave HI := regInterp_init $$ Ha
  ihave #Hg := hG
  imod alwaysI_alloc hN (G := G) (h := [c]) (n := 0) rfl $$ [Hh HI HP] with ⟨Hh, HI, #HA⟩
  · isplitl [Hh]
    · iexact Hh
    isplitl [HI]
    · iexact HI
    isplitl [HP]
    · iexact HP
    · iexact Hg
  imodintro
  isplitl [Hh]
  · iexact Hh
  isplitl [HR HI]
  · unfold sys
    isplitl [HR]
    · iexact HR
    · iexact HI
  · iexact HA

/-- **A state fact registered at the start holds at every position of the run.** -/
theorem alwaysI_adequacy {Rest : Nat → IProp I B U} {N : Name → Prop}
    (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) {P : IProp I B U} {s : I} [HasRank P s]
    {φ : C → Prop} [StateFact P φ] {b : B} (hb : ✓ b) {τf : Nat → C} (hrun : Run τf)
    (hstep : ⊢ physStep (sys Rest))
    (hinit : Pred.ownM (World.base b) ⊢
      upd iprop(hist [τf 0] ∗ regAuth ([] : List (Nat × RegEntry I C)) ∗ Rest 0 ∗ P)) :
    ∀ n, φ (τf n) := by
  have h := guar_adequacy (Q := alwaysI N P (TrProp.now φ)) hb hrun hstep
    (guar_alwaysI (Rank.lt_succ s))
    (hinit.trans (fupd_mono (alwaysI_alloc_init hN (guar_now P φ))) |>.trans fupd_trans)
  intro n
  simpa [TrProp.always, TrProp.now] using h n

/-- The content of a nested formula guarantees `always G`, by the guarantee of the inner
formula. -/
theorem guar_alwaysI_sep {N : Name → Prop} {P R : IProp I B U} {s r : I} [HasRank P s]
    [HasRank R r] {G : TrProp C} : ⊢ iprop(alwaysI N P G ∗ R) ⊨ₜ TrProp.always G := by
  iapply guar_mono (P := alwaysI N P G) (Rank.le_max_left _ _)
  isplitl []
  · iintro !> ⟨HA, -⟩
    iexact HA
  · iapply guar_alwaysI (Rank.lt_succ s)

/-- **A formula nested in the invariant of another**: registered at the start, it gives
`always (always G)`. -/
theorem alwaysI_nest_adequacy {Rest : Nat → IProp I B U} {N₁ N₂ : Name → Prop}
    (hN₁ : ∀ l : List Name, ∃ i, i ∉ l ∧ N₁ i) (hN₂ : ∀ l : List Name, ∃ i, i ∉ l ∧ N₂ i)
    {P R : IProp I B U} {s r : I} [HasRank P s] [HasRank R r] {G : TrProp C}
    (hG : ⊢ P ⊨ₜ G) {b : B} (hb : ✓ b) {τf : Nat → C} (hrun : Run τf)
    (hstep : ⊢ physStep (sys Rest))
    (hinit : Pred.ownM (World.base b) ⊢
      upd iprop(hist [τf 0] ∗ regAuth ([] : List (Nat × RegEntry I C)) ∗ Rest 0 ∗ P ∗ R)) :
    ∀ n k, G ⟨n + k, τf⟩ := by
  have halloc : iprop(hist [τf 0] ∗ regAuth ([] : List (Nat × RegEntry I C)) ∗ Rest 0 ∗ P ∗ R)
      ⊢ upd iprop(hist [τf 0] ∗ sys Rest 0 ∗
        alwaysI N₁ iprop(alwaysI N₂ P G ∗ R) (TrProp.always G)) := by
    iintro ⟨Hh, Ha, HR, HP, HR'⟩
    ihave HI := regInterp_init $$ Ha
    ihave #Hg := hG
    imod alwaysI_alloc hN₂ (G := G) (h := [τf 0]) (n := 0) rfl $$ [Hh HI HP] with
      ⟨Hh, HI, #HA⟩
    · isplitl [Hh]
      · iexact Hh
      isplitl [HI]
      · iexact HI
      isplitl [HP]
      · iexact HP
      · iexact Hg
    ihave #Hg' := guar_alwaysI_sep (N := N₂) (P := P) (R := R) (G := G)
    imod alwaysI_alloc hN₁ (P := iprop(alwaysI N₂ P G ∗ R)) (G := TrProp.always G)
      (h := [τf 0]) (n := 0) rfl $$
      [Hh HI HR'] with ⟨Hh, HI, #HA'⟩
    · isplitl [Hh]
      · iexact Hh
      isplitl [HI]
      · iexact HI
      isplitl [HR']
      · isplitl []
        · iexact HA
        · iexact HR'
      · iexact Hg'
    imodintro
    isplitl [Hh]
    · iexact Hh
    isplitl [HR HI]
    · unfold sys
      isplitl [HR]
      · iexact HR
      · iexact HI
    · iexact HA'
  have h := guar_adequacy hb hrun hstep (guar_alwaysI (Rank.lt_succ _))
    ((hinit.trans (fupd_mono halloc)).trans fupd_trans)
  intro n k
  simpa [TrProp.always, Nat.add_assoc] using h n k

end Adequacy

/-! ## Ranks of a nested formula at `I := Nat` -/

section Nat

variable {B : Type} [UCMRA B] {U : Type → Type} {C : Type} [TraceG Nat B U C] [RunSpec C]

example (N : Name → Prop) (P : IProp Nat B U) [HasRank P 2] (G : TrProp C) :
    HasRank (alwaysI N P G) 3 := inferInstance

example (N₁ N₂ : Name → Prop) (P R : IProp Nat B U) [HasRank P 2] [HasRank R 3]
    (G : TrProp C) : HasRank (alwaysI N₁ iprop(alwaysI N₂ P G ∗ R) (TrProp.always G)) 4 :=
  inferInstance

example (N₁ N₂ : Name → Prop) (P R : IProp Nat B U) [HasRank P 2] [HasRank R 3]
    (G : TrProp C) :
    ⊢ alwaysI N₁ iprop(alwaysI N₂ P G ∗ R) (TrProp.always G) ⊨ₜ
      TrProp.always (TrProp.always G) :=
  guar_alwaysI (by decide)

end Nat

end NoStepIndex

end

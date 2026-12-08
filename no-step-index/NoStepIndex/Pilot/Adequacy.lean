/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Pilot.OneStep
public import NoStepIndex.Pilot.Until

/-! # Adequacy of guarantees and registered formulas

`guar_adequacy`: a trace property guaranteed by a proposition held at the start holds of the run,
by `fupd_soundness`. From the ghost state of the start of a run (`hstart`), `alwaysI_adequacy`
and `untilI_adequacy` register a formula and conclude its property; `countdown` is a system that
holds an `untilI`, counts the measure of its obligation down and discharges it, so that
`countdown_adequacy` needs no step premise. The nested cases register an `always` formula in the
content of another formula. Ranks at `I := Nat` are checked at the end. See
`docs/trace-without-step-indexing.md`, §5 and §6. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode

universe u v

section Adequacy

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u} {C : Type v}
  {W : Type v} [MeasureOrder W] [TraceG I B U C W] [RunSpec C]

/-- **Adequacy of a guarantee**: a trace property guaranteed by a proposition `Q` held at the
start holds of the run; `Q` is kept for the system. -/
theorem guar_adequacy {Rest : Nat → Obls W → IProp I B U} {Q : IProp I B U} {t : I}
    [HasRank Q t] {G : TrProp C} {b : B} (hb : ✓ b) {τf : Nat → C} (hrun : Run τf)
    (hstep : ⊢ physStep (sys Rest)) (hQ : ⊢ Q ⊨ₜ G)
    (hinit : Pred.ownM (World.base b) ⊢
      upd iprop(∃ Ω : Obls W, hist [τf 0] ∗ oblAuth 0 Ω ∗ Q ∗ (Q -∗ sys Rest 0 Ω))) :
    G ⟨0, τf⟩ := by
  refine fupd_soundness (S := NSet.univ) (d := dec (TraceG.interp (C := C) (W := W))) hb
    (hinit.trans ?_)
  have hr : RunAt [τf 0] 0 τf := ⟨hrun, histTrace_singleton τf, rfl⟩
  iintro H
  imod H with ⟨%Ω, Hh, Ho, HQ, HW⟩
  ihave #Hg := hQ
  ihave #R := guar_elim (h := [τf 0]) (n := 0) (Ω := Ω) rfl $$ [Hh Ho HQ]
  · isplitl []
    · iexact Hg
    isplitl [Hh]
    · iexact Hh
    isplitl [Ho]
    · iexact Ho
    · iexact HQ
  ihave HS := HW $$ HQ
  ihave #ST := sysStep_sys hstep t
  ihave #R' := recordAt_elim $$ R
  iapply record_elim_step Rank.le_rfl hr $$ [Hh Ho HS]
  isplitl []
  · iexact R'
  isplitl []
  · iexact ST
  isplitl [Hh]
  · iexact Hh
  isplitl [Ho]
  · iexact Ho
  · iexact HS

/-- The start of a run from the ghost state of the start and resources `X` of the user. -/
theorem start_upd {b : B} {c : C} {X Y : IProp I B U}
    (hstart : (Pred.ownM (World.base b) : IProp I B U) ⊢ upd iprop(hist [c] ∗
      oblAuth 0 (Obls.empty : Obls W) ∗ regAuth ([] : List (Nat × RegEntry I C))))
    (hX : ⊢ upd X)
    (hY : hist [c] ∗ oblAuth 0 (Obls.empty : Obls W) ∗ regInterp 0 ∗ X ⊢ upd Y) :
    (Pred.ownM (World.base b) : IProp I B U) ⊢ upd Y := by
  refine hstart.trans ((fupd_mono ?_).trans fupd_trans)
  iintro ⟨Hh, Ho, Ha⟩
  ihave HI := regInterp_init $$ Ha
  ihave HX := hX
  imod HX
  iapply hY
  isplitl [Hh]
  · iexact Hh
  isplitl [Ho]
  · iexact Ho
  isplitl [HI]
  · iexact HI
  · iexact HX

/-- **A state fact registered at the start holds at every position of the run.** -/
theorem alwaysI_adequacy {Rest : Nat → Obls W → IProp I B U} {N : Name → Prop}
    (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) {P : IProp I B U} {s : I} [HasRank P s]
    {φ : C → Prop} [StateFact P φ] {b : B} (hb : ✓ b) {τf : Nat → C} (hrun : Run τf)
    (hstart : (Pred.ownM (World.base b) : IProp I B U) ⊢ upd iprop(hist [τf 0] ∗
      oblAuth 0 (Obls.empty : Obls W) ∗ regAuth ([] : List (Nat × RegEntry I C))))
    (hstep : ⊢ physStep (sys Rest)) (hR : ⊢ upd iprop(Rest 0 Obls.empty ∗ P)) :
    ∀ n, φ (τf n) := by
  suffices hinit : (Pred.ownM (World.base b) : IProp I B U) ⊢ upd iprop(∃ Ω : Obls W,
      hist [τf 0] ∗ oblAuth 0 Ω ∗ alwaysI N P (TrProp.now φ) ∗
      (alwaysI N P (TrProp.now φ) -∗ sys Rest 0 Ω)) by
    have h := guar_adequacy hb hrun hstep (guar_alwaysI (Rank.lt_succ s)) hinit
    intro n
    simpa [TrProp.always, TrProp.now] using h n
  refine start_upd hstart hR ?_
  iintro ⟨Hh, Ho, HI, HR, HP⟩
  ihave #Hg := guar_now P φ
  imod alwaysI_alloc hN (G := TrProp.now φ) (h := [τf 0]) (n := 0) rfl $$ [Hh Ho HI HP] with
    ⟨Hh, Ho, HI, #HA⟩
  · isplitl [Hh]
    · iexact Hh
    isplitl [Ho]
    · iexact Ho
    isplitl [HI]
    · iexact HI
    isplitl [HP]
    · iexact HP
    · iexact Hg
  imodintro
  iexists Obls.empty
  isplitl [Hh]
  · iexact Hh
  isplitl [Ho]
  · iexact Ho
  isplitl []
  · iexact HA
  iintro -
  unfold sys
  isplitl [HR]
  · iexact HR
  · iexact HI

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
theorem alwaysI_nest_adequacy {Rest : Nat → Obls W → IProp I B U} {N₁ N₂ : Name → Prop}
    (hN₁ : ∀ l : List Name, ∃ i, i ∉ l ∧ N₁ i) (hN₂ : ∀ l : List Name, ∃ i, i ∉ l ∧ N₂ i)
    {P R : IProp I B U} {s r : I} [HasRank P s] [HasRank R r] {G : TrProp C}
    (hG : ⊢ P ⊨ₜ G) {b : B} (hb : ✓ b) {τf : Nat → C} (hrun : Run τf)
    (hstart : (Pred.ownM (World.base b) : IProp I B U) ⊢ upd iprop(hist [τf 0] ∗
      oblAuth 0 (Obls.empty : Obls W) ∗ regAuth ([] : List (Nat × RegEntry I C))))
    (hstep : ⊢ physStep (sys Rest)) (hR : ⊢ upd iprop(Rest 0 Obls.empty ∗ P ∗ R)) :
    ∀ n k, G ⟨n + k, τf⟩ := by
  suffices hinit : (Pred.ownM (World.base b) : IProp I B U) ⊢ upd iprop(∃ Ω : Obls W,
      hist [τf 0] ∗ oblAuth 0 Ω ∗
      alwaysI N₁ iprop(alwaysI N₂ P G ∗ R) (TrProp.always G) ∗
      (alwaysI N₁ iprop(alwaysI N₂ P G ∗ R) (TrProp.always G) -∗ sys Rest 0 Ω)) by
    have h := guar_adequacy hb hrun hstep (guar_alwaysI (Rank.lt_succ _)) hinit
    intro n k
    simpa [TrProp.always, Nat.add_assoc] using h n k
  refine start_upd hstart hR ?_
  iintro ⟨Hh, Ho, HI, HRest, HP, HR'⟩
  ihave #Hg := hG
  imod alwaysI_alloc hN₂ (G := G) (h := [τf 0]) (n := 0) rfl $$ [Hh Ho HI HP] with
    ⟨Hh, Ho, HI, #HA⟩
  · isplitl [Hh]
    · iexact Hh
    isplitl [Ho]
    · iexact Ho
    isplitl [HI]
    · iexact HI
    isplitl [HP]
    · iexact HP
    · iexact Hg
  ihave #Hg' := guar_alwaysI_sep (N := N₂) (P := P) (R := R) (G := G)
  imod alwaysI_alloc hN₁ (P := iprop(alwaysI N₂ P G ∗ R)) (G := TrProp.always G)
    (h := [τf 0]) (n := 0) rfl $$ [Hh Ho HI HR'] with ⟨Hh, Ho, HI, #HA'⟩
  · isplitl [Hh]
    · iexact Hh
    isplitl [Ho]
    · iexact Ho
    isplitl [HI]
    · iexact HI
    isplitl [HR']
    · isplitl []
      · iexact HA
      · iexact HR'
    · iexact Hg'
  imodintro
  iexists Obls.empty
  isplitl [Hh]
  · iexact Hh
  isplitl [Ho]
  · iexact Ho
  isplitl []
  · iexact HA'
  iintro -
  unfold sys
  isplitl [HRest]
  · iexact HRest
  · iexact HI

/-- **An `until` formula registered at the start**: if the system, given the formula, steps,
`G₁` holds until `G₂` on the run. -/
theorem untilI_adequacy {Rest : Nat → Obls W → IProp I B U} {N : Name → Prop}
    (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) {k : Nat} {P Q : IProp I B U} {r r' : I}
    [HasRank P r] [HasRank Q r'] {G₁ G₂ : TrProp C} (hG₁ : ⊢ P ⊨ₜ G₁) (hG₂ : ⊢ Q ⊨ₜ G₂)
    (w : W) {b : B} (hb : ✓ b) {τf : Nat → C} (hrun : Run τf)
    (hstart : (Pred.ownM (World.base b) : IProp I B U) ⊢ upd iprop(hist [τf 0] ∗
      oblAuth 0 (Obls.empty : Obls W) ∗ regAuth ([] : List (Nat × RegEntry I C))))
    (hstep : ⊢ physStep (sys Rest))
    (hR : ⊢ upd iprop(P ∗ (untilI N k P Q G₁ G₂ -∗ Rest 0 (Obls.empty.set k (.assigned w))))) :
    TrProp.until G₁ G₂ ⟨0, τf⟩ := by
  suffices hinit : (Pred.ownM (World.base b) : IProp I B U) ⊢ upd iprop(∃ Ω : Obls W,
      hist [τf 0] ∗ oblAuth 0 Ω ∗ untilI N k P Q G₁ G₂ ∗
      (untilI N k P Q G₁ G₂ -∗ sys Rest 0 Ω)) from
    guar_adequacy hb hrun hstep (guar_untilI (Rank.lt_succ _)) hinit
  refine start_upd hstart hR ?_
  iintro ⟨Hh, Ho, HI, HP, HW⟩
  ihave #Hg₁ := hG₁
  ihave #Hg₂ := hG₂
  imod untilI_alloc hN (N := N) (k := k) (G₁ := G₁) (G₂ := G₂) w (h := [τf 0]) (n := 0)
    (Ω := Obls.empty) rfl rfl $$ [Hh Ho HI HP] with ⟨Hh, Ho, HI, HU⟩
  · isplitl [Hh]
    · iexact Hh
    isplitl [Ho]
    · iexact Ho
    isplitl [HI]
    · iexact HI
    isplitl [HP]
    · iexact HP
    isplitl []
    · iexact Hg₁
    · iexact Hg₂
  imodintro
  iexists Obls.empty.set k (.assigned w)
  isplitl [Hh]
  · iexact Hh
  isplitl [Ho]
  · iexact Ho
  isplitl [HU]
  · iexact HU
  iintro HU
  unfold sys
  isplitl [HW HU]
  · iapply HW $$ HU
  · iexact HI

end Adequacy

/-! ## A system that discharges its obligation -/

section Countdown

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u} {C : Type}
  [TraceG I B U C Nat] [RunSpec C]

theorem oblStep_count (n k c : Nat) :
    OblStep n (Obls.empty.set k (.assigned (c + 1))) (Obls.empty.set k (.assigned c)) where
  le k' n' h := by by_cases hk : k' = k <;> simp [Obls.set, Obls.empty, hk] at h
  stay k' n' h := by by_cases hk : k' = k <;> simp [Obls.set, Obls.empty, hk] at h
  drop k' w h := by
    by_cases hk : k' = k
    · subst hk
      simp only [Obls.set_self, Option.some.injEq, OblSt.assigned.injEq] at h
      subst h
      exact .inr ⟨c, by simp, Nat.lt_succ_self c⟩
    · simp [Obls.set, Obls.empty, hk] at h

theorem oblStep_discharge (n k : Nat) :
    OblStep n (Obls.empty.set k (.assigned (0 : Nat))) (Obls.empty.set k (.discharged n)) where
  le k' n' h := by
    by_cases hk : k' = k
    · subst hk
      simp only [Obls.set_self, Option.some.injEq, OblSt.discharged.injEq] at h
      omega
    · simp [Obls.set, Obls.empty, hk] at h
  stay k' n' h := by by_cases hk : k' = k <;> simp [Obls.set, Obls.empty, hk] at h
  drop k' w h := by
    by_cases hk : k' = k
    · subst hk
      exact .inl ⟨n, by simp⟩
    · simp [Obls.set, Obls.empty, hk] at h

theorem oblStep_stay {n k n' : Nat} (h : n' ≤ n) :
    OblStep n (Obls.empty.set k (.discharged n') : Obls Nat)
      (Obls.empty.set k (.discharged n')) where
  le k' n'' h' := by
    by_cases hk : k' = k
    · subst hk
      simp only [Obls.set_self, Option.some.injEq, OblSt.discharged.injEq] at h'
      omega
    · simp [Obls.set, Obls.empty, hk] at h'
  stay _ _ h' := h'
  drop k' w h' := by by_cases hk : k' = k <;> simp [Obls.set, Obls.empty, hk] at h'

/-- A system that holds `untilI N k P Q G₁ G₂` and `Q` while the measure of `k` counts down, and
discharges `k` when it reaches zero. -/
def countdown (N : Name → Prop) (k : Nat) (P Q : IProp I B U) {r r' : I} [HasRank P r]
    [HasRank Q r'] (G₁ G₂ : TrProp C) (_n : Nat) (Ω : Obls Nat) : IProp I B U :=
  iprop((∃ c : Nat, ⌜Ω = Obls.empty.set k (.assigned c)⌝ ∗ untilI N k P Q G₁ G₂ ∗ Q) ∨
    ⌜∃ n', Ω = Obls.empty.set k (.discharged n')⌝)

theorem countdown_step {N : Name → Prop} {k : Nat} {P Q : IProp I B U} {r r' : I}
    [HasRank P r] [HasRank Q r'] {G₁ G₂ : TrProp C} :
    ⊢ physStep (countdown N k P Q G₁ G₂) := by
  unfold physStep countdown
  iintro !> %h %n %Ω %τf %hr ⟨Hh, Ho, HR⟩
  ihave %hle := TraceG.oblAuth_discharged_le n Ω $$ Ho
  icases HR with (⟨%c, %hΩ, HU, HQ⟩ | %⟨n', hΩ⟩)
  · subst hΩ
    cases c with
    | zero =>
      imod untilI_discharge hr.2.2 $$ [Hh Ho HU HQ] with ⟨Hh, Ho, -, -, -⟩
      · isplitl [Hh]
        · iexact Hh
        isplitl [Ho]
        · iexact Ho
        isplitl [HU]
        · iexact HU
        · iexact HQ
      imod TraceG.hist_snoc h (τf (n + 1)) $$ Hh with Hh
      imod TraceG.oblAuth_update (C := C) n (n + 1) _ (Obls.empty.set k (.discharged n))
        (Nat.le_succ n) (fun _ => by rw [Obls.set_set]; exact OblSt.SameKind.rfl) $$ Ho with Ho
      imodintro
      iexists Obls.empty.set k (.discharged n)
      isplitr
      · ipureintro; exact oblStep_discharge n k
      isplitl [Hh]
      · iexact Hh
      isplitl [Ho]
      · iexact Ho
      · iright
        ipureintro
        exact ⟨n, rfl⟩
    | succ c =>
      imod TraceG.hist_snoc h (τf (n + 1)) $$ Hh with Hh
      imod TraceG.oblAuth_update (C := C) n (n + 1) _ (Obls.empty.set k (.assigned c))
        (Nat.le_succ n) (fun k' => by
          by_cases hk : k' = k
          · subst hk; simp only [Obls.set_self]; trivial
          · rw [Obls.set_of_ne _ hk, Obls.set_of_ne _ hk]; exact OblSt.SameKind.rfl) $$ Ho
        with Ho
      imodintro
      iexists Obls.empty.set k (.assigned c)
      isplitr
      · ipureintro; exact oblStep_count n k c
      isplitl [Hh]
      · iexact Hh
      isplitl [Ho]
      · iexact Ho
      · ileft
        iexists c
        isplitr
        · ipureintro; rfl
        isplitl [HU]
        · iexact HU
        · iexact HQ
  · subst hΩ
    imod TraceG.hist_snoc h (τf (n + 1)) $$ Hh with Hh
    imod TraceG.oblAuth_update (C := C) n (n + 1) _ _ (Nat.le_succ n)
      (fun _ => OblSt.SameKind.rfl) $$ Ho with Ho
    imodintro
    iexists Obls.empty.set k (.discharged n')
    isplitr
    · ipureintro; exact oblStep_stay (hle k n' (by simp))
    isplitl [Hh]
    · iexact Hh
    isplitl [Ho]
    · iexact Ho
    · iright
      ipureintro
      exact ⟨n', rfl⟩

/-- **The system discharges the obligation of a registered `until` formula**: `G₁` holds until
`G₂` on every run, with no premise on the steps. -/
theorem countdown_adequacy {N : Name → Prop} (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    {k : Nat} {P Q : IProp I B U} {r r' : I} [HasRank P r] [HasRank Q r'] {G₁ G₂ : TrProp C}
    (hG₁ : ⊢ P ⊨ₜ G₁) (hG₂ : ⊢ Q ⊨ₜ G₂) (c : Nat) {b : B} (hb : ✓ b) {τf : Nat → C}
    (hrun : Run τf)
    (hstart : (Pred.ownM (World.base b) : IProp I B U) ⊢ upd iprop(hist [τf 0] ∗
      oblAuth 0 (Obls.empty : Obls Nat) ∗ regAuth ([] : List (Nat × RegEntry I C))))
    (hPQ : ⊢ upd iprop(P ∗ Q)) :
    TrProp.until G₁ G₂ ⟨0, τf⟩ := by
  refine untilI_adequacy hN (k := k) hG₁ hG₂ c hb hrun hstart
    (physStep_sys (countdown_step (N := N) (k := k) (P := P) (Q := Q) (G₁ := G₁) (G₂ := G₂)))
    (hPQ.trans (fupd_mono ?_))
  iintro ⟨HP, HQ⟩
  isplitl [HP]
  · iexact HP
  iintro HU
  unfold countdown
  ileft
  iexists c
  isplitr
  · ipureintro; rfl
  isplitl [HU]
  · iexact HU
  · iexact HQ

/-- **An `always` formula nested in the content of an `until` formula**, both registered at the
start and the obligation discharged by `countdown`: `always G` holds until `G₂`. -/
theorem countdown_nest_adequacy {N₁ N₂ : Name → Prop}
    (hN₁ : ∀ l : List Name, ∃ i, i ∉ l ∧ N₁ i) (hN₂ : ∀ l : List Name, ∃ i, i ∉ l ∧ N₂ i)
    {k : Nat} {P R Q : IProp I B U} {s r r' : I} [HasRank P s] [HasRank R r] [HasRank Q r']
    {G G₂ : TrProp C} (hG : ⊢ P ⊨ₜ G) (hG₂ : ⊢ Q ⊨ₜ G₂) (c : Nat) {b : B} (hb : ✓ b)
    {τf : Nat → C} (hrun : Run τf)
    (hstart : (Pred.ownM (World.base b) : IProp I B U) ⊢ upd iprop(hist [τf 0] ∗
      oblAuth 0 (Obls.empty : Obls Nat) ∗ regAuth ([] : List (Nat × RegEntry I C))))
    (hPRQ : ⊢ upd iprop(P ∗ R ∗ Q)) :
    TrProp.until (TrProp.always G) G₂ ⟨0, τf⟩ := by
  suffices hinit : (Pred.ownM (World.base b) : IProp I B U) ⊢ upd iprop(∃ Ω : Obls Nat,
      hist [τf 0] ∗ oblAuth 0 Ω ∗
      untilI N₁ k iprop(alwaysI N₂ P G ∗ R) Q (TrProp.always G) G₂ ∗
      (untilI N₁ k iprop(alwaysI N₂ P G ∗ R) Q (TrProp.always G) G₂ -∗
        sys (countdown N₁ k iprop(alwaysI N₂ P G ∗ R) Q (TrProp.always G) G₂) 0 Ω)) from
    guar_adequacy hb hrun (physStep_sys countdown_step) (guar_untilI (Rank.lt_succ _)) hinit
  refine start_upd hstart hPRQ ?_
  iintro ⟨Hh, Ho, HI, HP, HR, HQ⟩
  ihave #Hg := hG
  imod alwaysI_alloc hN₂ (G := G) (h := [τf 0]) (n := 0) rfl $$ [Hh Ho HI HP] with
    ⟨Hh, Ho, HI, #HA⟩
  · isplitl [Hh]
    · iexact Hh
    isplitl [Ho]
    · iexact Ho
    isplitl [HI]
    · iexact HI
    isplitl [HP]
    · iexact HP
    · iexact Hg
  ihave #Hg₁ := guar_alwaysI_sep (N := N₂) (P := P) (R := R) (G := G)
  ihave #Hg₂ := hG₂
  imod untilI_alloc hN₁ (k := k) (P := iprop(alwaysI N₂ P G ∗ R)) (Q := Q)
    (G₁ := TrProp.always G) (G₂ := G₂) c (h := [τf 0]) (n := 0) (Ω := Obls.empty) rfl rfl
    $$ [Hh Ho HI HR] with ⟨Hh, Ho, HI, HU⟩
  · isplitl [Hh]
    · iexact Hh
    isplitl [Ho]
    · iexact Ho
    isplitl [HI]
    · iexact HI
    isplitl [HR]
    · isplitl []
      · iexact HA
      · iexact HR
    isplitl []
    · iexact Hg₁
    · iexact Hg₂
  imodintro
  iexists Obls.empty.set k (.assigned c)
  isplitl [Hh]
  · iexact Hh
  isplitl [Ho]
  · iexact Ho
  isplitl [HU]
  · iexact HU
  iintro HU
  unfold sys countdown
  isplitl [HU HQ]
  · ileft
    iexists c
    isplitr
    · ipureintro; rfl
    isplitl [HU]
    · iexact HU
    · iexact HQ
  · iexact HI

end Countdown

/-! ## Ranks of nested formulas at `I := Nat` -/

section Nat

variable {B : Type} [UCMRA B] {U : Type → Type} {C : Type} {W : Type} [MeasureOrder W]
  [TraceG Nat B U C W] [RunSpec C]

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

example (N : Name → Prop) (k : Nat) (P Q : IProp Nat B U) [HasRank P 2] [HasRank Q 4]
    (G₁ G₂ : TrProp C) : HasRank (untilI N k P Q G₁ G₂) 5 := inferInstance

example (N₁ N₂ : Name → Prop) (k : Nat) (P R Q : IProp Nat B U) [HasRank P 2] [HasRank R 3]
    [HasRank Q 1] (G G₂ : TrProp C) :
    HasRank (untilI N₁ k iprop(alwaysI N₂ P G ∗ R) Q (TrProp.always G) G₂) 4 := inferInstance

example (N₁ N₂ : Name → Prop) (k : Nat) (P R Q : IProp Nat B U) [HasRank P 2] [HasRank R 3]
    [HasRank Q 1] (G G₂ : TrProp C) :
    ⊢ untilI N₁ k iprop(alwaysI N₂ P G ∗ R) Q (TrProp.always G) G₂ ⊨ₜ
      TrProp.until (TrProp.always G) G₂ :=
  guar_untilI (by rw [Rank.max_eq_nat_max]; exact Rank.lt_succ _)

end Nat

end NoStepIndex

end

/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Guarantee

/-! # Rules for temporal guarantees

The interface of `P ⊨ₜ G` (`Lantana.Trace.Guarantee`): monotonicity in `P` (`guar_mono`) and
in `G` (`guar_weaken`, `guar_cast`), the rules for the connectives of `P`, the canonical
specification `TrSpec.canon P` and its completeness, the atoms of the state and the events
(`StateEventsFact`, `StateFact` and their forms under `◇`), implications (also with an atom as
antecedent) and big separating conjunctions. Guarantees are inferred from the shape of `P`
(`GuarOf`) and checked against a target (`IntoGuar`). The rules for the temporal formulas
`alwaysI` and `untilI` are in `Lantana.Trace.TemporalFormulaRules`.

The rules for the connectives combine records (`record_and`, `record_forall`, `record_mono`): a
record of a conjunction or a universal is assembled from the records of its parts, against
the same system and bundle.
See `docs/adequacy.md`, §2.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrSpec Lantana.TrProp

variable {Expr State Event Val : Type} {GF : BundledGFunctors}
variable [Language Expr State Event Val] [Crash Expr State Event Val] {Idx : Type} [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

/-! ## Combining records -/

section Records

theorem recordTrI_forall {X : Sort _} (f : X → Trace (EventCfg Expr State Event) → IProp GF)
    (n : Nat) :
    iprop(∀ x, recordTrI (f x) n) ⊢ recordTrI (fun τ => iprop(∀ x, f x τ)) n := by
  iintro #H
  iapply recordTrI_intro
  imodintro
  iintro %Sys %l %h %g %v %Ω %W %FW %τf %sched %γ %δ %σ %tp #ST %hf #B HW
  iintro %x
  iapply recordTrI_elim (f x) $$ [H] ST %hf B HW
  iapply H

theorem recordTrI_and (f₁ f₂ : Trace (EventCfg Expr State Event) → IProp GF) (n : Nat) :
    iprop(recordTrI f₁ n ∧ recordTrI f₂ n) ⊢ recordTrI (fun τ => iprop(f₁ τ ∧ f₂ τ)) n := by
  iintro ⟨#H₁, #H₂⟩
  iapply recordTrI_intro
  imodintro
  iintro %Sys %l %h %g %v %Ω %W %FW %τf %sched %γ %δ %σ %tp #ST %hf #B HW
  isplit
  · iapply recordTrI_elim f₁ $$ H₁ ST %hf B HW
  · iapply recordTrI_elim f₂ $$ H₂ ST %hf B HW

theorem record_forall {X : Type _} (G : X → TrSpec Expr State Event GF) (n : Nat) :
    iprop(∀ x, record (G x) n) ⊢ record (TrSpec.forall G) n :=
  recordTrI_forall (fun x => (G x).internal) n

theorem record_and (G₁ G₂ : TrSpec Expr State Event GF) (n : Nat) :
    iprop(record G₁ n ∧ record G₂ n) ⊢ record (G₁ ∧ₛ G₂) n :=
  recordTrI_and G₁.internal G₂.internal n

/-- The right formula of an until fulfils it at once (rank `0`): a later-guarded record of the
right formula suffices, the until's step strips the later. -/
theorem record_until_now (G₁ G₂ : TrSpec Expr State Event GF) (n : Nat) :
    ▷ record G₂ n ⊢ record (G₁ Uₛ G₂) n := by
  iintro #H
  iapply record_intro
  imodintro
  iintro %Sys %l %h %g %v %Ω %W %FW %τf %sched %γ %δ %σ %tp #ST %hf #B HW
  have hU : ▷ G₂.internal ⟨n, τf⟩ ⊢ (G₁ Uₛ G₂).internal ⟨n, τf⟩ :=
    (later_mono or_intro_l).trans <| TrIProp.defer_intro_later.trans <|
      (TrIProp.until_unfold G₁.internal G₂.internal 0 _).mpr.trans <|
        exists_intro (Ψ := fun a : Fuel =>
          TrIProp.strongUntil G₁.internal G₂.internal a ⟨n, τf⟩) 0
  iapply hU
  inext
  iapply record_elim G₂ $$ H ST %hf B HW

end Records

/-! ## Monotonicity -/

section Rules
variable {P Q : IProp GF} {G G₁ G₂ H : TrSpec Expr State Event GF}

theorem guar_weaken (h : G ⊑ₛ H) : (P ⊨ₜ G) ⊢ P ⊨ₜ H := by
  unfold guar
  refine intuitionistically_mono ?_
  iterate 11 refine forall_mono fun _ => ?_
  exact wand_mono_right (record_mono h _)

/-- Exporting trace-level consequences. -/
theorem guar_cast (R : TrProp (EventCfg Expr State Event)) (pf : G.external ⊆ R) :
    (P ⊨ₜ G) ⊢ P ⊨ₜ G.cast R pf :=
  guar_weaken (TrSpec.cast_le R pf)

theorem guar_mono : □ (Q -∗ P) ⊢ (P ⊨ₜ G) -∗ Q ⊨ₜ G := by
  iintro #HQP #HG
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HQ⟩
  iapply guar_elim P G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe HI MI
  iapply HQP $$ HQ

/-! ## Connectives -/

theorem guar_true : ⊢@{IProp GF} P ⊨ₜ TrSpec.true (Expr := Expr) (State := State) := by
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed -
  iapply record_intro
  imodintro
  iintro %Sys %l %h' %g %v %Ω' %W' %FW %τf %sched %γ %δ %σ' %tp' - - - -
  have hτ : ⊢@{IProp GF} TrSpec.true.internal (⟨n, τf⟩ : Trace (EventCfg Expr State Event)) :=
    pure_intro trivial
  iapply hτ

theorem guar_false : ⊢@{IProp GF} iprop(False) ⊨ₜ G := by
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨-, -, H⟩
  iexfalso
  iexact H

theorem guar_pure (φ : Prop) :
    ⊢@{IProp GF} iprop(⌜φ⌝) ⊨ₜ TrSpec.pure (Expr := Expr) (State := State) φ := by
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨-, -, %hφ⟩
  iapply record_intro
  imodintro
  iintro %Sys %l %h' %g %v %Ω' %W' %FW %τf %sched %γ %δ %σ' %tp' - - - -
  have hτ : ⊢@{IProp GF} (TrSpec.pure φ).internal (⟨n, τf⟩ : Trace (EventCfg Expr State Event)) :=
    pure_intro hφ
  iapply hτ

theorem guar_and : (P ⊨ₜ G₁) ⊢ (Q ⊨ₜ G₂) -∗ iprop(P ∧ Q) ⊨ₜ (G₁ ∧ₛ G₂) := by
  iintro #HG₁ #HG₂
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HPQ⟩
  iapply record_and
  isplit
  · iapply guar_elim P G₁ h n σ tp m i Ω W FW tc crashed $$ HG₁
    iframe HI MI
    icases HPQ with ⟨HP, -⟩
    iexact HP
  · iapply guar_elim Q G₂ h n σ tp m i Ω W FW tc crashed $$ HG₂
    iframe HI MI
    icases HPQ with ⟨-, HQ⟩
    iexact HQ

theorem guar_sep : (P ⊨ₜ G₁) ⊢ (Q ⊨ₜ G₂) -∗ iprop(P ∗ Q) ⊨ₜ (G₁ ∧ₛ G₂) := by
  iintro #HG₁ #HG₂
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HP, HQ⟩
  iapply record_and
  isplit
  · iapply guar_elim P G₁ h n σ tp m i Ω W FW tc crashed $$ HG₁
    iframe
  · iapply guar_elim Q G₂ h n σ tp m i Ω W FW tc crashed $$ HG₂
    iframe

theorem guar_or : (P ⊨ₜ G₁) ⊢ (Q ⊨ₜ G₂) -∗ iprop(P ∨ Q) ⊨ₜ (G₁ ∨ₛ G₂) := by
  iintro #HG₁ #HG₂
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HP | HQ⟩
  · iapply record_mono (G := G₁) (fun _ => or_intro_l)
    iapply guar_elim P G₁ h n σ tp m i Ω W FW tc crashed $$ HG₁
    iframe
  · iapply record_mono (G := G₂) (fun _ => or_intro_r)
    iapply guar_elim Q G₂ h n σ tp m i Ω W FW tc crashed $$ HG₂
    iframe

/-- An until fulfilled now (rank `0`; the until's step strips the later). -/
theorem guar_until_now : ▷ (P ⊨ₜ G₂) ⊢ P ⊨ₜ (G₁ Uₛ G₂) := by
  iintro #HG
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HP⟩
  iapply record_until_now
  iapply guar_elim_later_guar P G₂ h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

/-- Universal quantification over any type. -/
theorem guar_forall {X : Type _} (P : X → IProp GF) (G : X → TrSpec Expr State Event GF) :
    (∀ x, P x ⊨ₜ G x) ⊢ iprop(∀ x, P x) ⊨ₜ TrSpec.forall G := by
  iintro #HG
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HP⟩
  iapply record_forall
  iintro %x
  iapply guar_elim (P x) (G x) h n σ tp m i Ω W FW tc crashed $$ HG
  iframe HI MI
  iapply HP

/-- Trace-visible existential quantification, over small types. -/
theorem guar_exists {X : Type _} [SIdxLarge SI X] (P : X → IProp GF)
    (G : X → TrSpec Expr State Event GF) :
    (∀ x, P x ⊨ₜ G x) ⊢ iprop(∃ x, P x) ⊨ₜ TrSpec.exists G := by
  iintro #HG
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, %x, HP⟩
  iapply record_mono (G := G x) (fun τ => exists_intro (Ψ := fun x => (G x).internal τ) x)
  iapply guar_elim (P x) (G x) h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

/-- A ghost existential: the witness is not trace-visible. -/
theorem guar_exists_ghost {X : Type _} (P : X → IProp GF) :
    (∀ x, P x ⊨ₜ G) ⊢ iprop(∃ x, P x) ⊨ₜ G := by
  iintro #HG
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, %x, HP⟩
  iapply guar_elim (P x) G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

/-- An iProp carrying its own guarantee: such pairs can be stored in invariants and saved
propositions, and quantified over. -/
theorem guar_packed (G : TrSpec Expr State Event GF) :
    ⊢@{IProp GF} iprop(∃ P : IProp GF, P ∗ (P ⊨ₜ G)) ⊨ₜ G := by
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, %P, HP, #HG⟩
  iapply guar_elim P G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

theorem guar_persistently : (P ⊨ₜ G) ⊢ iprop(□ P) ⊨ₜ G := by
  iintro #HG
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, #HP⟩
  iapply guar_elim P G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe HI MI
  iexact HP

/-- A persistent token `C` excluding `A`: a guarantee of `B` is one of `A ∨ B`. -/
theorem guar_or_excl (A B C : IProp GF) [Persistent C] (hexcl : C ∗ A ⊢ False) :
    C ⊢ (B ⊨ₜ G) -∗ iprop(A ∨ B) ⊨ₜ G := by
  iintro #HC #HB
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HA | HB'⟩
  · iexfalso
    iapply hexcl
    isplitr [HA]
    · iexact HC
    · iexact HA
  · iapply guar_elim B G h n σ tp m i Ω W FW tc crashed $$ HB
    iframe

/-! ## Implications

The antecedent of `A →ₛ G` is read on the trace (`TrSpec.imp`), so `A →ₛ G` is `¬A ∨ G`
(`TrSpec.imp_or_not`), a statement about traces: the general way to export one is the cast of
a guarantee (`guar_cast`) after trace-level reasoning. The rules below stay in the logic and
produce `TrSpec.imp` itself: from a complete antecedent (`guar_imp_intro`), by weakening
(`guar_imp_weaken`), and for a pure antecedent of an iProp implication (`guar_imp`). An atom as
antecedent is decided by the state (`guar_imp_stateEvents`, in the section on state atoms). -/

theorem guar_imp_intro (A : TrSpec Expr State Event GF) [TrSpec.Complete A] (h : (A ∧ₛ H) ⊑ₛ G) :
    (P ⊨ₜ H) ⊢ P ⊨ₜ (A →ₛ G) :=
  guar_weaken (TrSpec.imp_intro h)

theorem guar_imp_weaken (A : TrSpec Expr State Event GF) : (P ⊨ₜ G) ⊢ P ⊨ₜ (A →ₛ G) :=
  guar_weaken TrSpec.imp_intro_le

/-- A pure antecedent is decided outside the logic (classical). -/
theorem guar_imp (φ : Prop) : (P ⊨ₜ G) ⊢ iprop(⌜φ⌝ → P) ⊨ₜ (⌜φ⌝ₛ →ₛ G) := by
  by_cases hφ : φ
  · refine .trans ?_ (guar_imp_weaken ⌜φ⌝ₛ)
    iintro #HG
    iapply guar_mono $$ [] HG
    imodintro
    iintro HP
    iapply HP
    ipureintro
    exact hφ
  · refine .trans ?_ (guar_weaken (G := TrSpec.true) fun τ =>
      BI.imp_intro (pure_elim _ and_elim_r fun h => absurd h hφ))
    exact affine.trans guar_true

end Rules

/-! ## The canonical specification -/

section Canon

theorem guar_canon (Q : IProp GF) :
    ⊢@{IProp GF} Q ⊨ₜ TrSpec.canon (Expr := Expr) (State := State) Q := by
  iapply guar_mono (P := iprop(∀ _ : {G : TrSpec Expr State Event GF // ⊢ Q ⊨ₜ G}, Q)) $$ []
  · imodintro
    iintro HQ %_
    iexact HQ
  · have hall : (∀ G : {G : TrSpec Expr State Event GF // ⊢ Q ⊨ₜ G}, Q ⊨ₜ G.1) ⊢
        iprop(∀ _ : {G : TrSpec Expr State Event GF // ⊢ Q ⊨ₜ G}, Q) ⊨ₜ TrSpec.canon Q :=
      guar_forall _ _
    iapply hall
    iintro %G
    have hG : ⊢ Q ⊨ₜ G.1 := G.2
    iapply hG

theorem TrSpec.canon_le {Q : IProp GF} {G : TrSpec Expr State Event GF} (h : ⊢ Q ⊨ₜ G) :
    TrSpec.canon Q ⊑ₛ G := by
  let Sub := {G : TrSpec Expr State Event GF // ⊢ Q ⊨ₜ G}
  intro _ _ _ τ
  exact forall_elim (Ψ := fun G' : Sub => G'.1.internal τ) ⟨G, h⟩

theorem TrSpec.canon_external {Q : IProp GF} {G : TrSpec Expr State Event GF} (h : ⊢ Q ⊨ₜ G)
    {τ : Trace (EventCfg Expr State Event)} (hτ : (TrSpec.canon Q).external τ) : G.external τ :=
  hτ ⟨G, h⟩

/-- `TrSpec.canon Q` is the greatest lower bound of what `Q` validly guarantees: through it,
the rules are complete up to in-logic entailment. -/
theorem guar_canon_complete (Q : IProp GF) (G : TrSpec Expr State Event GF) :
    (⊢ Q ⊨ₜ G) ↔ TrSpec.canon Q ⊑ₛ G :=
  ⟨TrSpec.canon_le, fun h => (guar_canon Q).trans (guar_weaken h)⟩

/-- The trace reading of the canonical specification: the strongest trace property that `Q`
validly guarantees. -/
def trCanon (Q : IProp GF) : TrProp (EventCfg Expr State Event) := (TrSpec.canon Q).external

theorem trCanon_subset_iff (Q : IProp GF) (R : TrProp (EventCfg Expr State Event)) :
    trCanon Q ⊆ R ↔ ∃ G : TrSpec Expr State Event GF, (⊢ Q ⊨ₜ G) ∧ G.external ⊆ R := by
  constructor
  · intro hR
    exact ⟨TrSpec.canon Q, guar_canon Q, hR⟩
  · rintro ⟨G, hG, hR⟩ τ hτ
    exact hR τ (TrSpec.canon_external hG hτ)

end Canon

/-! ## State atoms

The atoms of temporal properties are facts about the current state and the events so far: an
iProp `P` determines `φ` when the state interpretation and `P` entail `φ` under `◇`
(`StateEventsFactExcept0`), and then `P` guarantees `TrSpec.stateEvents φ`
(`guar_stateEventsFactExcept0`); a fact entailed without `◇` (`StateEventsFact`) is a case of it.
`StateFact`, `StateFactExcept0` and their rules are the case of a fact about the state alone. A
language provides the facts of its assertions, e.g. `l ↦ v` for HeapLang
(`Lantana.HeapLang.TemporalLaws`). An implication whose antecedent is an atom is decided by the
state where the guarantee is used (`guar_imp_stateEvents`, `guar_imp_state`). -/

section State

/-- A snapshot of the history pins the position `n`: a persistent `R` gives the record of `G` at
`n` when it gives the reading of `G` on every run whose position `n` has the configuration and
the events so far of the history. -/
theorem histLb_record {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State}
    {tp : ThreadPool Expr} (R : IProp GF) [Persistent R] {G : TrSpec Expr State Event GF}
    (hwf : h.length = n + 1 ∧ ∃ es, h.getLast? = some (σ, tp, es))
    (hG : ∀ τf : Nat → EventCfg Expr State Event, (τf n).cfg = (tp, σ) →
      Trace.events ⟨n, τf⟩ = histEvents h → R ⊢ G.internal ⟨n, τf⟩) :
    histLb h ∗ R ⊢ record G n := by
  iintro ⟨#HL, #HR⟩
  iapply record_intro
  imodintro
  iintro %Sys %l %h' %g %v %Ω' %W' %FW %τf %sched %γ %δ %σ' %tp' - %hf - ⟨HI', -, -⟩
  ihave %hpre := historyInterp_histLb_prefix h' h (n + 1) σ' tp' $$ [HI']
  · isplitl [HI']
    · iexact HI'
    · iexact HL
  have hh := hf.2.2.2.2.2.of_prefix hpre
  obtain ⟨hlen, es, hlast⟩ := hwf
  have hτ := hh n σ tp es (List.getLast?_eq_getElem?_of_length hlen hlast)
  iapply hG τf (by rw [hτ]) (hh.histEvents_eq hlen).symm
  iexact HR

/-- A resource that, with the state interpretation, entails the predicate under `◇` guarantees
its atom. -/
theorem guar_stateEvents_except0 (φ : State → List Event → ThreadPool Expr → Prop) (P : IProp GF)
    (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ◇ ⌜φ σ es tp⌝) :
    ⊢@{IProp GF} P ⊨ₜ TrSpec.stateEvents φ := by
  have hs : ∀ (h : List (HistEntry Expr State Event)) n σ tp,
      historyInterp (GF := GF) h n σ tp ∗ P ⊢ ◇ ⌜φ σ (histEvents h) tp⌝ := by
    intro h n σ tp
    unfold historyInterp
    iintro ⟨⟨-, -, HS⟩, HP⟩
    iapply hφ σ (histEvents h) tp
    iframe
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, -, HP⟩
  ihave #HL := historyInterp_histLb h n σ tp $$ HI
  ihave %hwf := historyInterp_wf h n σ tp $$ HI
  ihave #Hσ := hs h n σ tp $$ [HI HP]
  · iframe
  have hG : ∀ τf : Nat → EventCfg Expr State Event, (τf n).cfg = (tp, σ) →
      Trace.events ⟨n, τf⟩ = histEvents h →
      iprop(◇ ⌜φ σ (histEvents h) tp⌝) ⊢ (TrSpec.stateEvents (GF := GF) φ).internal ⟨n, τf⟩ := by
    intro τf hcfg hev
    change iprop(◇ ⌜φ σ (histEvents h) tp⌝) ⊢
      iprop(◇ ⌜φ (τf n).cfg.2 (Trace.events ⟨n, τf⟩) (τf n).cfg.1⌝)
    rw [hcfg, hev]
  iapply histLb_record iprop(◇ ⌜φ σ (histEvents h) tp⌝) hwf hG
  iframe HL Hσ

theorem guar_stateEventsFactExcept0 (P : IProp GF)
    (φ : State → List Event → ThreadPool Expr → Prop) [StateEventsFactExcept0 P φ] :
    ⊢@{IProp GF} P ⊨ₜ TrSpec.stateEvents φ :=
  guar_stateEvents_except0 φ P StateEventsFactExcept0.stateEvents_fact_except0

/-- A predicate entailed without `◇`. -/
theorem guar_stateEvents (φ : State → List Event → ThreadPool Expr → Prop) (P : IProp GF)
    (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ⌜φ σ es tp⌝) :
    ⊢@{IProp GF} P ⊨ₜ TrSpec.stateEvents φ :=
  guar_stateEvents_except0 φ P fun σ es tp => (hφ σ es tp).trans except0_intro

theorem guar_stateEventsFact (P : IProp GF) (φ : State → List Event → ThreadPool Expr → Prop)
    [StateEventsFact P φ] : ⊢@{IProp GF} P ⊨ₜ TrSpec.stateEvents φ :=
  guar_stateEvents φ P StateEventsFact.stateEvents_fact

/-- The state atom is the case of `guar_stateEvents_except0` that ignores the events. -/
theorem guar_state_except0 (φ : State → ThreadPool Expr → Prop) (P : IProp GF)
    (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ◇ ⌜φ σ tp⌝) :
    ⊢@{IProp GF} P ⊨ₜ TrSpec.state φ :=
  guar_stateEvents_except0 (fun σ _ tp => φ σ tp) P hφ

theorem guar_stateFactExcept0 (P : IProp GF) (φ : State → ThreadPool Expr → Prop)
    [StateFactExcept0 P φ] : ⊢@{IProp GF} P ⊨ₜ TrSpec.state φ :=
  guar_state_except0 φ P StateFactExcept0.state_fact_except0

/-- The state atom is the case of `guar_stateEvents` that ignores the events. -/
theorem guar_state (φ : State → ThreadPool Expr → Prop) (P : IProp GF)
    (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ⌜φ σ tp⌝) :
    ⊢@{IProp GF} P ⊨ₜ TrSpec.state φ :=
  guar_stateEvents (fun σ _ tp => φ σ tp) P hφ

theorem guar_stateFact (P : IProp GF) (φ : State → ThreadPool Expr → Prop) [StateFact P φ] :
    ⊢@{IProp GF} P ⊨ₜ TrSpec.state φ :=
  guar_state φ P StateFact.state_fact

/-- An implication whose antecedent is the atom of `φ`, decided by the state where the guarantee
is used: where `φ` holds, `P` gives `Q` beside the state interpretation. -/
theorem guar_imp_stateEvents (φ : State → List Event → ThreadPool Expr → Prop)
    {G : TrSpec Expr State Event GF} (P Q : IProp GF)
    (hφ : ∀ σ es tp, φ σ es tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q) :
    (Q ⊨ₜ G) ⊢ P ⊨ₜ (TrSpec.stateEvents φ →ₛ G) := by
  iintro #HG
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HP⟩
  by_cases hφn : φ σ (histEvents h) tp
  · iapply record_mono TrSpec.imp_intro_le
    iapply guar_elim Q G h n σ tp m i Ω W FW tc crashed $$ HG
    iframe MI
    unfold historyInterp
    icases HI with ⟨%hwf, Ha, Hs⟩
    ihave ⟨Hs, HQ⟩ := hφ σ (histEvents h) tp hφn $$ [Hs HP]
    · iframe
    iframe
    ipureintro
    exact hwf
  · ihave #HL := historyInterp_histLb h n σ tp $$ HI
    ihave %hwf := historyInterp_wf h n σ tp $$ HI
    have hG : ∀ τf : Nat → EventCfg Expr State Event, (τf n).cfg = (tp, σ) →
        Trace.events ⟨n, τf⟩ = histEvents h →
        iprop(True) ⊢ (TrSpec.stateEvents (GF := GF) φ →ₛ G).internal ⟨n, τf⟩ := by
      intro τf hcfg hev
      refine BI.imp_intro (pure_elim _ and_elim_r fun hA => absurd ?_ hφn)
      change φ (τf n).cfg.2 (Trace.events ⟨n, τf⟩) (τf n).cfg.1 at hA
      rwa [hcfg, hev] at hA
    iapply histLb_record iprop(True) hwf hG
    iframe HL

/-- An implication whose antecedent is the state atom of `φ`: where `φ` holds, `P` gives `Q` beside
the state interpretation. -/
theorem guar_imp_state (φ : State → ThreadPool Expr → Prop) {G : TrSpec Expr State Event GF}
    (P Q : IProp GF)
    (hφ : ∀ σ es tp, φ σ tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q) :
    (Q ⊨ₜ G) ⊢ P ⊨ₜ (TrSpec.state φ →ₛ G) :=
  guar_imp_stateEvents (fun σ _ tp => φ σ tp) P Q hφ

end State

/-! ## Big separating conjunctions

A big separating conjunction guarantees the guarded family of its elements' guarantees. -/

section BigOps

open Iris.Std LawfulPartialMap

theorem guar_bigSepL {A : Type _} (l : List A) (Φ : Nat → A → IProp GF)
    (G : Nat → A → TrSpec Expr State Event GF) :
    (∀ k x, Φ k x ⊨ₜ G k x) ⊢
      iprop([∗list] k ↦ x ∈ l, Φ k x) ⊨ₜ ∀ₛ k, ∀ₛ x, (⌜l[k]? = some x⌝ₛ →ₛ G k x) := by
  iintro #HG
  iapply guar_mono (P := iprop(∀ k x, ⌜l[k]? = some x⌝ → Φ k x)) $$ []
  · imodintro
    iintro H %k %x %hk
    iapply BigSepL.bigSepL_lookup hk $$ H
  · iapply guar_forall
    iintro %k
    iapply guar_forall
    iintro %x
    iapply guar_imp
    iapply HG

theorem guar_bigSepM {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K] (m : M V)
    (Φ : K → V → IProp GF) (G : K → V → TrSpec Expr State Event GF) :
    (∀ k x, Φ k x ⊨ₜ G k x) ⊢
      iprop([∗map] k ↦ x ∈ m, Φ k x) ⊨ₜ ∀ₛ k, ∀ₛ x, (⌜get? m k = some x⌝ₛ →ₛ G k x) := by
  iintro #HG
  iapply guar_mono (P := iprop(∀ k x, ⌜get? m k = some x⌝ → Φ k x)) $$ []
  · imodintro
    iintro H %k %x %hk
    iapply BigSepM.bigSepM_lookup hk $$ H
  · iapply guar_forall
    iintro %k
    iapply guar_forall
    iintro %x
    iapply guar_imp
    iapply HG

theorem guar_bigSepS {S A : Type _} [LawfulFiniteSet S A] (X : S) (Φ : A → IProp GF)
    (G : A → TrSpec Expr State Event GF) :
    (∀ x, Φ x ⊨ₜ G x) ⊢ iprop([∗set] x ∈ X, Φ x) ⊨ₜ ∀ₛ x, (⌜x ∈ X⌝ₛ →ₛ G x) := by
  iintro #HG
  iapply guar_mono (P := iprop(∀ x, ⌜x ∈ X⌝ → Φ x)) $$ []
  · imodintro
    iintro H %x %hx
    iapply BigSepS.bigSepS_elem_of hx $$ H
  · iapply guar_forall
    iintro %x
    iapply guar_imp
    iapply HG

end BigOps

/-! ## Inference: `GuarOf` infers from the shape, `IntoGuar` checks against a target -/

/-- The specification inferred from the shape of `P`. -/
class GuarOf (P : IProp GF) (G : outParam (TrSpec Expr State Event GF)) : Prop where
  guar_of : ⊢ P ⊨ₜ G

/-- `P` guarantees the given `G`. -/
class IntoGuar (P : IProp GF) (G : TrSpec Expr State Event GF) : Prop where
  into_guar : ⊢ P ⊨ₜ G

instance (priority := low) intoGuar_of_guarOf (P : IProp GF) (G : TrSpec Expr State Event GF)
    [GuarOf P G] : IntoGuar P G := ⟨GuarOf.guar_of⟩

instance (priority := low) guarOf_default (P : IProp GF) :
    GuarOf P (TrSpec.true (Expr := Expr) (State := State)) :=
  ⟨guar_true⟩

end Lantana

/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Guarantee

/-! # Rules for temporal guarantees

The rules of `P ⊨ₜ[s] G` (`Lantana.Trace.Guarantee`) hold at one level `s` with no side
condition: monotonicity in `G` (`guarAt_weaken`), in `P` (`guarAt_mono`) and in the level
(`guarAt_mono_rank`), the connectives and quantifiers of `P`, implications (also with an atom as
antecedent), the atoms of the state and the events (`StateEventsFact`, `StateFact`), big
separating conjunctions, and the canonical property `TrProp.canonAt` with its completeness. The
rules of a family of guarantees ask that the persistence modality commutes with universal
quantification (`BIPersistentlyForall`). Guarantees are inferred from the shape of `P` in
`Lantana.Trace.GuaranteeInfer`. See `docs/trace-without-step-indexing.md`, §3–§4.
-/
@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig}
  {Nm K : Type _} [LogicG PROP GS Nm K]
variable [Language Expr State Event Val] [Crash Expr State Event Val] {Idx : Type} [DecGS PROP K]
  [ModelGS Idx GS] [TemporalGS Expr State Event Lv GS]
  [StateInterp Expr State Event PROP]
  [Fairness.Assumptions Idx Expr State]

/-! ## Records of valid facts -/

section Records

/-- The record of a fact that holds on every run. -/
theorem record_of_forall {s : Lv} {G : TrProp (EventCfg Expr State Event)} {n : Nat}
    (hG : ∀ τf, G ⟨n, τf⟩) : ⊢ record (PROP := PROP) s G n := by
  rw [record_unfold]
  iintro !> %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp - - - - -
  imodintro
  ipureintro
  exact hG τf

end Records

/-! ## Monotonicity -/

section Rules
variable {s t : Lv} {P Q : PROP} {G G₁ G₂ H : TrProp (EventCfg Expr State Event)}

theorem guarAt_weaken (h : G ⊆ H) : (P ⊨ₜ[s] G) ⊢ P ⊨ₜ[s] H := by
  unfold guarAt
  refine intuitionistically_mono ?_
  iterate 11 refine forall_mono fun _ => ?_
  exact wand_mono_right (record_mono h _)

/-- A guarantee at a rank is one at any rank above it. -/
theorem guarAt_mono_rank (hst : s ≤ t) : (P ⊨ₜ[s] G) ⊢ P ⊨ₜ[t] G := by
  unfold guarAt
  refine intuitionistically_mono ?_
  iterate 11 refine forall_mono fun _ => ?_
  exact wand_mono_right (record_mono_rank hst)

/-- Antitonicity in the proposition, in the logic. -/
theorem guarAt_mono : □ (Q -∗ P) ⊢ (P ⊨ₜ[s] G) -∗ Q ⊨ₜ[s] G := by
  iintro #HQP #HG
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HQ⟩
  iapply guarAt_elim s P G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe HI MI
  iapply HQP $$ HQ

theorem guarAt_of_entails (hQP : Q ⊢ P) : (P ⊨ₜ[s] G) ⊢ Q ⊨ₜ[s] G := by
  unfold guarAt
  refine intuitionistically_mono ?_
  iterate 11 refine forall_mono fun _ => ?_
  exact wand_mono_left (sep_mono_right (sep_mono_right hQP))

/-! ## Connectives -/

theorem guarAt_true : ⊢ P ⊨ₜ[s] (⌜True⌝ₜ : TrProp (EventCfg Expr State Event)) := by
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed -
  iapply record_of_forall
  exact fun _ => trivial

theorem guarAt_false : ⊢@{PROP} iprop(False) ⊨ₜ[s] G := by
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨-, -, H⟩
  iexfalso
  iexact H

theorem guarAt_pure (φ : Prop) :
    ⊢@{PROP} iprop(⌜φ⌝) ⊨ₜ[s] (⌜φ⌝ₜ : TrProp (EventCfg Expr State Event)) := by
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨-, -, %hφ⟩
  iapply record_of_forall
  exact fun _ => hφ

theorem guarAt_and : (P ⊨ₜ[s] G₁) ⊢ (Q ⊨ₜ[s] G₂) -∗ iprop(P ∧ Q) ⊨ₜ[s] (G₁ ∧ₜ G₂) := by
  iintro #HG₁ #HG₂
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HPQ⟩
  ihave #R₁ := guarAt_elim s P G₁ h n σ tp m i Ω W FW tc crashed $$ HG₁ [HI MI HPQ]
  · iframe HI MI
    icases HPQ with ⟨HP, -⟩
    iexact HP
  ihave #R₂ := guarAt_elim s Q G₂ h n σ tp m i Ω W FW tc crashed $$ HG₂ [HI MI HPQ]
  · iframe HI MI
    icases HPQ with ⟨-, HQ⟩
    iexact HQ
  iapply record_and G₁ G₂ n
  isplit
  · iexact R₁
  · iexact R₂

theorem guarAt_sep : (P ⊨ₜ[s] G₁) ⊢ (Q ⊨ₜ[s] G₂) -∗ iprop(P ∗ Q) ⊨ₜ[s] (G₁ ∧ₜ G₂) := by
  iintro #HG₁ #HG₂
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HP, HQ⟩
  ihave R₁ := guarAt_elim_keep s P G₁ h n σ tp m i Ω W FW tc crashed $$ HG₁ [HI MI HP]
  · iframe HI MI HP
  icases R₁ with ⟨#R₁, HI, MI, -⟩
  ihave #R₂ := guarAt_elim s Q G₂ h n σ tp m i Ω W FW tc crashed $$ HG₂ [HI MI HQ]
  · iframe HI MI HQ
  iapply record_and G₁ G₂ n
  isplit
  · iexact R₁
  · iexact R₂

theorem guarAt_or : (P ⊨ₜ[s] G₁) ⊢ (Q ⊨ₜ[s] G₂) -∗ iprop(P ∨ Q) ⊨ₜ[s] (G₁ ∨ₜ G₂) := by
  iintro #HG₁ #HG₂
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HP | HQ⟩
  · iapply record_mono (G := G₁) TrProp.or_intro_left
    iapply guarAt_elim s P G₁ h n σ tp m i Ω W FW tc crashed $$ HG₁
    iframe
  · iapply record_mono (G := G₂) TrProp.or_intro_right
    iapply guarAt_elim s Q G₂ h n σ tp m i Ω W FW tc crashed $$ HG₂
    iframe

/-- An until fulfilled now. -/
theorem guarAt_until_now : (P ⊨ₜ[s] G₂) ⊢ P ⊨ₜ[s] (G₁ Uₜ G₂) :=
  guarAt_weaken TrProp.until_now

/-- Universal quantification over any type. -/
theorem guarAt_forall [BIPersistentlyForall PROP] {X : Type _} (P : X → PROP)
    (G : X → TrProp (EventCfg Expr State Event)) :
    (∀ x, P x ⊨ₜ[s] G x) ⊢ iprop(∀ x, P x) ⊨ₜ[s] ∀ₜ x, G x := by
  iintro #HG
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HP⟩
  ihave #R : ∀ x, record s (G x) n $$ [HI MI HP]
  · iintro %x
    iapply guarAt_elim s (P x) (G x) h n σ tp m i Ω W FW tc crashed $$ HG
    iframe HI MI
    iapply HP
  iapply record_forall G n
  iexact R

/-- Trace-visible existential quantification. -/
theorem guarAt_exists [BIPersistentlyForall PROP] {X : Type _} (P : X → PROP)
    (G : X → TrProp (EventCfg Expr State Event)) :
    (∀ x, P x ⊨ₜ[s] G x) ⊢ iprop(∃ x, P x) ⊨ₜ[s] ∃ₜ x, G x := by
  iintro #HG
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, %x, HP⟩
  iapply record_mono (G := G x) (TrProp.exists_intro x)
  iapply guarAt_elim s (P x) (G x) h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

/-- A ghost existential over any sort: the witness is not trace-visible. -/
theorem guarAt_exists_ghost [BIPersistentlyForall PROP] {X : Sort _} (P : X → PROP) :
    (∀ x, P x ⊨ₜ[s] G) ⊢ iprop(∃ x, P x) ⊨ₜ[s] G := by
  iintro #HG
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, %x, HP⟩
  iapply guarAt_elim s (P x) G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

/-- A proposition carrying its own guarantee at `s`. -/
theorem guarAt_packed (s : Lv) (G : TrProp (EventCfg Expr State Event)) :
    ⊢@{PROP} iprop(∃ P : PROP, P ∗ (P ⊨ₜ[s] G)) ⊨ₜ[s] G := by
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, %P, HP, #HG⟩
  iapply guarAt_elim s P G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

/-- A proposition beside its own guarantee at `s`. -/
theorem guarAt_packed_sep (s : Lv) (P : PROP) (G : TrProp (EventCfg Expr State Event)) :
    ⊢@{PROP} iprop((P ⊨ₜ[s] G) ∗ P) ⊨ₜ[s] G :=
  (guarAt_packed s G).trans (guarAt_of_entails (sep_comm.1.trans
    (exists_intro (Ψ := fun Q : PROP => iprop(Q ∗ (Q ⊨ₜ[s] G))) P)))

theorem guarAt_persistently : (P ⊨ₜ[s] G) ⊢ iprop(□ P) ⊨ₜ[s] G :=
  guarAt_of_entails intuitionistically_elim

/-- A persistent token `C` excluding `A`: a guarantee of `B` is one of `A ∨ B`. -/
theorem guarAt_or_excl (A B C : PROP) [Persistent C] (hexcl : C ∗ A ⊢ False) :
    C ⊢ (B ⊨ₜ[s] G) -∗ iprop(A ∨ B) ⊨ₜ[s] G := by
  iintro #HC #HB
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HA | HB'⟩
  · iexfalso
    iapply hexcl
    isplitr [HA]
    · iexact HC
    · iexact HA
  · iapply guarAt_elim s B G h n σ tp m i Ω W FW tc crashed $$ HB
    iframe

/-! ## Implications

The antecedent of `A →ₜ G` is read on the trace, so `A →ₜ G` is a statement about traces: the
general way to export one is the weakening of a guarantee (`guarAt_weaken`) after trace-level
reasoning. The rules below produce `→ₜ` itself: by weakening (`guarAt_imp_weaken`), and for a
pure antecedent of an iProp implication (`guarAt_imp`). An atom as antecedent is decided by the
state (`guarAt_imp_stateEvents`, in the section on state atoms). -/

theorem guarAt_imp_weaken (A : TrProp (EventCfg Expr State Event)) :
    (P ⊨ₜ[s] G) ⊢ P ⊨ₜ[s] (A →ₜ G) :=
  guarAt_weaken fun _ hG _ => hG

/-- A pure antecedent is decided outside the logic (classical). -/
theorem guarAt_imp (φ : Prop) : (P ⊨ₜ[s] G) ⊢ iprop(⌜φ⌝ → P) ⊨ₜ[s] (⌜φ⌝ₜ →ₜ G) := by
  by_cases hφ : φ
  · exact (guarAt_of_entails ((and_intro (pure_intro hφ) .rfl).trans imp_elim_right)).trans
      (guarAt_imp_weaken ⌜φ⌝ₜ)
  · exact affine.trans (guarAt_true.trans (guarAt_weaken fun _ _ h => absurd h hφ))

end Rules

/-! ## The canonical trace property -/

section Canon

theorem guarAt_canon [BIPersistentlyForall PROP] (s : Lv) (Q : PROP) :
    ⊢@{PROP} Q ⊨ₜ[s] TrProp.canonAt (Expr := Expr) (State := State) s Q := by
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed HQ
  ihave #R : ∀ G : {G : TrProp (EventCfg Expr State Event) // ⊢ Q ⊨ₜ[s] G}, record s G.1 n $$
    [HQ]
  · iintro %G
    iapply guarAt_elim s Q G.1 h n σ tp m i Ω W FW tc crashed $$ [] HQ
    iapply G.2
  have hrec : iprop(∀ G : {G : TrProp (EventCfg Expr State Event) // ⊢ Q ⊨ₜ[s] G},
      record (PROP := PROP) s G.1 n) ⊢ record s (TrProp.canonAt s Q) n :=
    record_forall (fun G : {G : TrProp (EventCfg Expr State Event) // ⊢ Q ⊨ₜ[s] G} => G.1) n
  iapply hrec
  iexact R

theorem TrProp.canonAt_le {s : Lv} {Q : PROP} {G : TrProp (EventCfg Expr State Event)}
    (h : ⊢ Q ⊨ₜ[s] G) : TrProp.canonAt s Q ⊆ G :=
  fun _ hτ => hτ ⟨G, h⟩

/-- `TrProp.canonAt s Q` is the greatest lower bound of what `Q` validly guarantees at `s`:
through it, the rules are complete up to in-logic entailment. -/
theorem guarAt_canon_complete [BIPersistentlyForall PROP] (s : Lv) (Q : PROP)
    (G : TrProp (EventCfg Expr State Event)) : (⊢ Q ⊨ₜ[s] G) ↔ TrProp.canonAt s Q ⊆ G :=
  ⟨TrProp.canonAt_le, fun h => (guarAt_canon s Q).trans (guarAt_weaken h)⟩

/-- A higher rank guarantees more. -/
theorem TrProp.canonAt_anti {s t : Lv} (hst : s ≤ t) (Q : PROP) :
    TrProp.canonAt (Expr := Expr) (State := State) t Q ⊆ TrProp.canonAt s Q :=
  fun _ hτ G => hτ ⟨G.1, G.2.trans (guarAt_mono_rank hst)⟩

end Canon

/-! ## State atoms

The atoms of temporal properties are facts about the current state and the events so far: an
iProp `P` determines `φ` when the state interpretation and `P` entail `φ` (`StateEventsFact`),
and then `P` guarantees `TrProp.stateEvents φ` at any rank (`guarAt_stateEventsFact`): the
record is introduced from a snapshot of the history, of rank zero. `StateFact` and its rules are
the case of a fact about the state alone. A language provides the facts of its assertions, e.g.
`l ↦ v` for HeapLang (`Lantana.HeapLang.TemporalLaws`). An implication whose antecedent is an
atom is decided by the state where the guarantee is used (`guarAt_imp_stateEvents`). -/

section State

/-- A snapshot of the history pins the position `n`: it gives the record of `G` at `n` when `G`
holds on every run whose position `n` has the configuration and the events so far of the
history. -/
theorem histLb_record {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State}
    {tp : ThreadPool Expr} {s : Lv} {G : TrProp (EventCfg Expr State Event)}
    (hwf : h.length = n + 1 ∧ ∃ es, h.getLast? = some (σ, tp, es))
    (hG : ∀ τf : Nat → EventCfg Expr State Event, (τf n).cfg = (tp, σ) →
      Trace.events ⟨n, τf⟩ = histEvents h → G ⟨n, τf⟩) :
    histLb (PROP := PROP) h ⊢ record s G n := by
  rw [record_unfold]
  iintro #HL !> %Sys %l %h' %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ' %tp' - - %⟨-, hr⟩ - ⟨HI', -, -⟩
  ihave %hpre := historyInterp_histLb_prefix h' h (n + 1) σ' tp' $$ [HI']
  · iframe HI' HL
  have hh := hr.hist.of_prefix hpre
  obtain ⟨hlen, es, hlast⟩ := hwf
  have hτ := hh n σ tp es (List.getLast?_eq_getElem?_of_length hlen hlast)
  imodintro
  ipureintro
  exact hG τf (by rw [hτ]) (hh.histEvents_eq hlen).symm

/-- A resource that, with the state interpretation, entails the predicate guarantees its atom. -/
theorem guarAt_stateEvents {s : Lv} (φ : State → List Event → ThreadPool Expr → Prop)
    (P : PROP) (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ⌜φ σ es tp⌝) :
    ⊢@{PROP} P ⊨ₜ[s] TrProp.stateEvents φ := by
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, -, HP⟩
  ihave #HL := historyInterp_histLb h n σ tp $$ HI
  ihave %hwf := historyInterp_wf h n σ tp $$ HI
  ihave %hσ : ⌜φ σ (histEvents h) tp⌝ $$ [HI HP]
  · unfold historyInterp
    icases HI with ⟨-, -, HS⟩
    iapply hφ σ (histEvents h) tp
    iframe
  iapply histLb_record hwf ?_ $$ HL
  intro τf hcfg hev
  change φ (τf n).cfg.2 (Trace.events ⟨n, τf⟩) (τf n).cfg.1
  rw [hcfg, hev]
  exact hσ

theorem guarAt_stateEventsFact {s : Lv} (P : PROP)
    (φ : State → List Event → ThreadPool Expr → Prop) [StateEventsFact P φ] :
    ⊢@{PROP} P ⊨ₜ[s] TrProp.stateEvents φ :=
  guarAt_stateEvents φ P StateEventsFact.stateEvents_fact

/-- The state atom is the case of `guarAt_stateEvents` that ignores the events. -/
theorem guarAt_state {s : Lv} (φ : State → ThreadPool Expr → Prop) (P : PROP)
    (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ⌜φ σ tp⌝) :
    ⊢@{PROP} P ⊨ₜ[s] TrProp.state φ :=
  guarAt_stateEvents (fun σ _ tp => φ σ tp) P hφ

theorem guarAt_stateFact {s : Lv} (P : PROP) (φ : State → ThreadPool Expr → Prop)
    [StateFact P φ] : ⊢@{PROP} P ⊨ₜ[s] TrProp.state φ :=
  guarAt_state φ P StateFact.state_fact

/-- An implication whose antecedent is the atom of `φ`, decided by the state where the guarantee
is used: where `φ` holds, `P` gives `Q` beside the state interpretation. -/
theorem guarAt_imp_stateEvents {s : Lv} (φ : State → List Event → ThreadPool Expr → Prop)
    {G : TrProp (EventCfg Expr State Event)} (P Q : PROP)
    (hφ : ∀ σ es tp, φ σ es tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q) :
    (Q ⊨ₜ[s] G) ⊢ P ⊨ₜ[s] (TrProp.stateEvents φ →ₜ G) := by
  iintro #HG
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HP⟩
  by_cases hφn : φ σ (histEvents h) tp
  · iapply record_mono (G := G) (G' := TrProp.stateEvents φ →ₜ G) (fun _ hG _ => hG)
    iapply guarAt_elim s Q G h n σ tp m i Ω W FW tc crashed $$ HG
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
    iapply histLb_record hwf ?_ $$ HL
    intro τf hcfg hev hA
    change φ (τf n).cfg.2 (Trace.events ⟨n, τf⟩) (τf n).cfg.1 at hA
    rw [hcfg, hev] at hA
    exact absurd hA hφn

/-- An implication whose antecedent is the state atom of `φ`: where `φ` holds, `P` gives `Q` beside
the state interpretation. -/
theorem guarAt_imp_state {s : Lv} (φ : State → ThreadPool Expr → Prop)
    {G : TrProp (EventCfg Expr State Event)} (P Q : PROP)
    (hφ : ∀ σ es tp, φ σ tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q) :
    (Q ⊨ₜ[s] G) ⊢ P ⊨ₜ[s] (TrProp.state φ →ₜ G) :=
  guarAt_imp_stateEvents (fun σ _ tp => φ σ tp) P Q hφ

end State

/-! ## Big separating conjunctions

A big separating conjunction guarantees the guarded family of its elements' guarantees. -/

section BigOps

open Iris.Std LawfulPartialMap

variable {s : Lv}

theorem guarAt_bigSepL [BIPersistentlyForall PROP] {A : Type _} (l : List A) (Φ : Nat → A → PROP)
    (G : Nat → A → TrProp (EventCfg Expr State Event)) :
    (∀ k x, Φ k x ⊨ₜ[s] G k x) ⊢
      iprop([∗list] k ↦ x ∈ l, Φ k x) ⊨ₜ[s] ∀ₜ k, ∀ₜ x, (⌜l[k]? = some x⌝ₜ →ₜ G k x) :=
  ((forall_mono fun _ => (forall_mono fun _ => guarAt_imp _).trans (guarAt_forall _ _)).trans
    (guarAt_forall _ _)).trans
    (guarAt_of_entails (forall_intro fun _ => forall_intro fun _ =>
      imp_intro_swap (pure_elim_left fun hk => BigSepL.bigSepL_lookup hk)))

theorem guarAt_bigSepM [BIPersistentlyForall PROP] {K V : Type _} {M : Type _ → Type _}
    [LawfulFiniteMap M K] (m : M V)
    (Φ : K → V → PROP) (G : K → V → TrProp (EventCfg Expr State Event)) :
    (∀ k x, Φ k x ⊨ₜ[s] G k x) ⊢
      iprop([∗map] k ↦ x ∈ m, Φ k x) ⊨ₜ[s] ∀ₜ k, ∀ₜ x, (⌜get? m k = some x⌝ₜ →ₜ G k x) :=
  ((forall_mono fun _ => (forall_mono fun _ => guarAt_imp _).trans (guarAt_forall _ _)).trans
    (guarAt_forall _ _)).trans
    (guarAt_of_entails (forall_intro fun _ => forall_intro fun _ =>
      imp_intro_swap (pure_elim_left fun hk => BigSepM.bigSepM_lookup hk)))

theorem guarAt_bigSepS [BIPersistentlyForall PROP] {S A : Type _} [LawfulFiniteSet S A] (X : S)
    (Φ : A → PROP)
    (G : A → TrProp (EventCfg Expr State Event)) :
    (∀ x, Φ x ⊨ₜ[s] G x) ⊢ iprop([∗set] x ∈ X, Φ x) ⊨ₜ[s] ∀ₜ x, (⌜x ∈ X⌝ₜ →ₜ G x) :=
  ((forall_mono fun _ => guarAt_imp _).trans (guarAt_forall _ _)).trans
    (guarAt_of_entails (forall_intro fun _ =>
      imp_intro_swap (pure_elim_left fun hx => BigSepS.bigSepS_elem_of hx)))

end BigOps

end Lantana

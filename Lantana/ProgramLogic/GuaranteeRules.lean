/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Record

/-! # Rules for temporal guarantees

The rules of the guarantee `guarAt β d s P G` (`Lantana/ProgramLogic/Record.lean`) hold under any
bound `β` at any decoder `d`, at one level `s`, with no side condition: monotonicity, the
connectives and quantifiers of `P`, implications, the atoms of the state and the events, big
separating conjunctions, and the canonical property (`TrProp.canonAt`) with its completeness.
A resource that, beside the state interpretation, determines a fact of the state is a state fact
(`StateFact`, `StateEventsFact`). See `docs/adequacy.md`, §2.

## Main statements
`record_of_forall`, `guarAt_weaken`, `guarAt_mono`, `guarAt_and`, `guarAt_sep`, `guarAt_or`,
`guarAt_forall`, `guarAt_exists`, `TrProp.canonAt`, `guarAt_canon`, `guarAt_canon_complete`,
`StateFact`, `guarAt_stateFact`, `guarAt_imp_state`, `guarAt_bigSepL` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

/-! ## State facts -/

section Facts

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {Expr State Event Val : Type} [LProgramG B GF Expr State Event Val]

/-- `StateFact P φ`: the state interpretation, after any events, and `P` determine the state
predicate `φ` (the rule is `guarAt_stateFact`). -/
class StateFact (P : iProp B GF) (φ : outParam (State → ThreadPool Expr → Prop)) : Prop where
  state_fact : ∀ (σ : State) (es : List Event) (tp : ThreadPool Expr),
    stateInterp σ es tp ∗ P ⊢ ⌜φ σ tp⌝

/-- `StateEventsFact P φ`: the state interpretation and `P` determine the predicate `φ` of the
state, the events so far and the thread pool (the rule is `guarAt_stateEventsFact`). -/
class StateEventsFact (P : iProp B GF)
    (φ : outParam (State → List Event → ThreadPool Expr → Prop)) : Prop where
  stateEvents_fact : ∀ (σ : State) (es : List Event) (tp : ThreadPool Expr),
    stateInterp σ es tp ∗ P ⊢ ⌜φ σ es tp⌝

end Facts

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U]
  {Expr State Event Val : Type} {Idx : Type} [ModelIn Idx B] [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}

/-! ## Records of valid facts -/

section Records

/-- A fact of every run from `n` is recorded at `n`, at any level. -/
theorem record_of_forall {s : Ordinal.{0}} {G : TrProp (EventCfg Expr State Event)} {n : Nat}
    (hG : ∀ τf, G ⟨n, τf⟩) : ⊢ record β d s G n := by
  rw [record_unfold]
  iintro !> %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp - - - - -
  imodintro
  ipureintro
  exact hG τf

end Records

/-! ## Monotonicity -/

section Rules
variable {s t : Ordinal.{0}} {P Q : iProp B GF} {G G₁ G₂ H : TrProp (EventCfg Expr State Event)}

/-- Monotone in the trace property. -/
theorem guarAt_weaken (h : G ⊆ H) : guarAt β d s P G ⊢ guarAt β d s P H := by
  unfold guarAt
  refine intuitionistically_mono ?_
  iterate 11 refine forall_mono fun _ => ?_
  exact wand_mono_right (record_mono h _)

/-- Monotone in the level: a guarantee at `s` is one at any `t ≥ s`. -/
theorem guarAt_mono_level (hst : s ≤ t) : guarAt β d s P G ⊢ guarAt β d t P G := by
  unfold guarAt
  refine intuitionistically_mono ?_
  iterate 11 refine forall_mono fun _ => ?_
  exact wand_mono_right (record_mono_level hst)

/-- Antitone in the proposition, in the logic: a guarantee for `P` is one for any `Q` that gives
`P`. -/
theorem guarAt_mono : □ (Q -∗ P) ⊢ guarAt β d s P G -∗ guarAt β d s Q G := by
  iintro #HQP #HG
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HQ⟩
  iapply guarAt_elim s P G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe HI MI
  iapply HQP $$ HQ

/-- Antitone in the proposition: a guarantee for `P` is one for any `Q` that entails `P`. -/
theorem guarAt_of_entails (hQP : Q ⊢ P) : guarAt β d s P G ⊢ guarAt β d s Q G := by
  unfold guarAt
  refine intuitionistically_mono ?_
  iterate 11 refine forall_mono fun _ => ?_
  exact wand_mono_left (sep_mono_right (sep_mono_right hQP))

/-! ## Connectives -/

/-- Everything guarantees the true property. -/
theorem guarAt_true : ⊢ guarAt β d s P (⌜True⌝ₜ : TrProp (EventCfg Expr State Event)) := by
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed -
  iapply record_of_forall
  exact fun _ => trivial

/-- `False` guarantees every property. -/
theorem guarAt_false : ⊢ guarAt β d s iprop(False) G := by
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨-, -, H⟩
  iexfalso
  iexact H

/-- A pure fact guarantees itself. -/
theorem guarAt_pure (φ : Prop) :
    ⊢ guarAt β d s iprop(⌜φ⌝) (⌜φ⌝ₜ : TrProp (EventCfg Expr State Event)) := by
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨-, -, %hφ⟩
  iapply record_of_forall
  exact fun _ => hφ

/-- A pure fact, read as a weaker one. -/
theorem guarAt_pure_weaken {φ ψ : Prop} (h : φ → ψ) :
    ⊢ guarAt β d s iprop(⌜φ⌝) (⌜ψ⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  (guarAt_pure φ).trans (guarAt_weaken fun _ => h)

/-- A conjunction guarantees the conjunction of what each side guarantees. -/
theorem guarAt_and :
    guarAt β d s P G₁ ⊢ guarAt β d s Q G₂ -∗ guarAt β d s iprop(P ∧ Q) (G₁ ∧ₜ G₂) := by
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

/-- A separating conjunction guarantees the conjunction of what each side guarantees. -/
theorem guarAt_sep :
    guarAt β d s P G₁ ⊢ guarAt β d s Q G₂ -∗ guarAt β d s iprop(P ∗ Q) (G₁ ∧ₜ G₂) := by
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

/-- Dropping the left resource of a separating conjunction. -/
theorem guarAt_sep_drop_left : guarAt β d s Q G ⊢ guarAt β d s iprop(P ∗ Q) G :=
  guarAt_of_entails sep_elim_right

/-- Dropping the right resource of a separating conjunction. -/
theorem guarAt_sep_drop_right : guarAt β d s P G ⊢ guarAt β d s iprop(P ∗ Q) G :=
  guarAt_of_entails sep_elim_left

/-- A disjunction guarantees the disjunction of what each side guarantees. -/
theorem guarAt_or :
    guarAt β d s P G₁ ⊢ guarAt β d s Q G₂ -∗ guarAt β d s iprop(P ∨ Q) (G₁ ∨ₜ G₂) := by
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

/-- What guarantees the right property of an until guarantees the until. -/
theorem guarAt_until_now : guarAt β d s P G₂ ⊢ guarAt β d s P (G₁ Uₜ G₂) :=
  guarAt_weaken TrProp.until_now

/-- A universal quantification guarantees the universal property of the guarantees. -/
theorem guarAt_forall {X : Type _} (P : X → iProp B GF)
    (G : X → TrProp (EventCfg Expr State Event)) :
    iprop(∀ x, guarAt β d s (P x) (G x)) ⊢ guarAt β d s iprop(∀ x, P x) (∀ₜ x, G x) := by
  iintro #HG
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HP⟩
  ihave #R : ∀ x, record β d s (G x) n $$ [HI MI HP]
  · iintro %x
    iapply guarAt_elim s (P x) (G x) h n σ tp m i Ω W FW tc crashed $$ HG
    iframe HI MI
    iapply HP
  iapply record_forall G n
  iexact R

/-- Trace-visible existential quantification. -/
theorem guarAt_exists {X : Type _} (P : X → iProp B GF)
    (G : X → TrProp (EventCfg Expr State Event)) :
    iprop(∀ x, guarAt β d s (P x) (G x)) ⊢ guarAt β d s iprop(∃ x, P x) (∃ₜ x, G x) := by
  iintro #HG
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, %x, HP⟩
  iapply record_mono (G := G x) (TrProp.exists_intro x)
  iapply guarAt_elim s (P x) (G x) h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

/-- A ghost existential over any sort: the witness is not trace-visible. -/
theorem guarAt_exists_ghost {X : Sort _} (P : X → iProp B GF) :
    iprop(∀ x, guarAt β d s (P x) G) ⊢ guarAt β d s iprop(∃ x, P x) G := by
  iintro #HG
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, %x, HP⟩
  iapply guarAt_elim s (P x) G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

/-- A resource packed with its guarantee guarantees it. -/
theorem guarAt_packed (s : Ordinal.{0}) (G : TrProp (EventCfg Expr State Event)) :
    ⊢ guarAt β d s iprop(∃ P : iProp B GF, P ∗ guarAt β d s P G) G := by
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, %P, HP, #HG⟩
  iapply guarAt_elim s P G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

/-- A resource beside its guarantee guarantees it. -/
theorem guarAt_packed_sep (s : Ordinal.{0}) (P : iProp B GF)
    (G : TrProp (EventCfg Expr State Event)) :
    ⊢ guarAt β d s iprop(guarAt β d s P G ∗ P) G :=
  (guarAt_packed s G).trans (guarAt_of_entails (sep_comm.1.trans
    (exists_intro (Ψ := fun Q : iProp B GF => iprop(Q ∗ guarAt β d s Q G)) P)))

/-- The persistent part of a resource guarantees what the resource does. -/
theorem guarAt_persistently : guarAt β d s P G ⊢ guarAt β d s iprop(□ P) G :=
  guarAt_of_entails intuitionistically_elim

/-- A persistent token `C` excluding `A`: a guarantee of `P` is one of `A ∨ P`. -/
theorem guarAt_or_excl (A P C : iProp B GF) [Persistent C] (hexcl : C ∗ A ⊢ False) :
    C ⊢ guarAt β d s P G -∗ guarAt β d s iprop(A ∨ P) G := by
  iintro #HC #HB
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HA | HB'⟩
  · iexfalso
    iapply hexcl
    isplitr [HA]
    · iexact HC
    · iexact HA
  · iapply guarAt_elim s P G h n σ tp m i Ω W FW tc crashed $$ HB
    iframe

/-! ## Implications

The antecedent of `A →ₜ G` is read on the trace; in general one exports it by weakening a
guarantee (`guarAt_weaken`) after trace-level reasoning. -/

/-- A guarantee of `G` is one of `A →ₜ G` for any antecedent `A` on the trace. -/
theorem guarAt_imp_weaken (A : TrProp (EventCfg Expr State Event)) :
    guarAt β d s P G ⊢ guarAt β d s P (A →ₜ G) :=
  guarAt_weaken fun _ hG _ => hG

/-- A pure antecedent is decided outside the logic (classical). -/
theorem guarAt_imp (φ : Prop) :
    guarAt β d s P G ⊢ guarAt β d s iprop(⌜φ⌝ → P) (⌜φ⌝ₜ →ₜ G) := by
  by_cases hφ : φ
  · exact (guarAt_of_entails ((and_intro (pure_intro hφ) .rfl).trans imp_elim_right)).trans
      (guarAt_imp_weaken ⌜φ⌝ₜ)
  · exact affine.trans (guarAt_true.trans (guarAt_weaken fun _ _ h => absurd h hφ))

end Rules

/-! ## The canonical trace property -/

section Canon

/-- The canonical trace property guaranteed by `Q` at `s` under the bound `β` at the decoder `d`:
the meet of all trace properties that `Q` validly guarantees there. -/
def TrProp.canonAt (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (s : Ordinal.{0}) (Q : iProp B GF) : TrProp (EventCfg Expr State Event) :=
  fun τ => ∀ G : {G : TrProp (EventCfg Expr State Event) // ⊢ guarAt β d s Q G}, G.1 τ

/-- `Q` guarantees its canonical property. -/
theorem guarAt_canon (s : Ordinal.{0}) (Q : iProp B GF) :
    ⊢ guarAt β d s Q (TrProp.canonAt β d s Q) := by
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed HQ
  ihave #R : ∀ G : {G : TrProp (EventCfg Expr State Event) // ⊢ guarAt β d s Q G},
      record β d s G.1 n $$ [HQ]
  · iintro %G
    iapply guarAt_elim s Q G.1 h n σ tp m i Ω W FW tc crashed $$ [] HQ
    iapply G.2
  have hrec : iprop(∀ G : {G : TrProp (EventCfg Expr State Event) // ⊢ guarAt β d s Q G},
      record β d s G.1 n) ⊢ record β d s (TrProp.canonAt β d s Q) n :=
    record_forall (fun G : {G : TrProp (EventCfg Expr State Event) // ⊢ guarAt β d s Q G} => G.1)
      n
  iapply hrec
  iexact R

/-- The canonical property is below every property validly guaranteed. -/
theorem TrProp.canonAt_le {s : Ordinal.{0}} {Q : iProp B GF}
    {G : TrProp (EventCfg Expr State Event)} (h : ⊢ guarAt β d s Q G) :
    TrProp.canonAt β d s Q ⊆ G :=
  fun _ hτ => hτ ⟨G, h⟩

/-- `TrProp.canonAt β d s Q` is the greatest lower bound of what `Q` validly guarantees at `s`:
through it, the rules are complete up to in-logic entailment. -/
theorem guarAt_canon_complete (s : Ordinal.{0}) (Q : iProp B GF)
    (G : TrProp (EventCfg Expr State Event)) :
    (⊢ guarAt β d s Q G) ↔ TrProp.canonAt β d s Q ⊆ G :=
  ⟨TrProp.canonAt_le, fun h => (guarAt_canon s Q).trans (guarAt_weaken h)⟩

/-- Antitone in the level: what is guaranteed at a lower level is guaranteed at a higher one. -/
theorem TrProp.canonAt_anti {s t : Ordinal.{0}} (hst : s ≤ t) (Q : iProp B GF) :
    TrProp.canonAt β d t Q ⊆ (TrProp.canonAt β d s Q : TrProp (EventCfg Expr State Event)) :=
  fun _ hτ G => hτ ⟨G.1, G.2.trans (guarAt_mono_level hst)⟩

end Canon

/-! ## State atoms

A resource that, with the state interpretation, determines a fact about the state and the events
guarantees its atom at any level, by a snapshot of the history (`histLb_record`). -/

section State

/-- A snapshot of the history pins the position `n`: it gives the record of `G` at `n` when `G`
holds on every run whose position `n` has the configuration and the events so far of the
history. -/
theorem histLb_record {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State}
    {tp : ThreadPool Expr} {s : Ordinal.{0}} {G : TrProp (EventCfg Expr State Event)}
    (hwf : h.length = n + 1 ∧ ∃ es, h.getLast? = some (σ, tp, es))
    (hG : ∀ τf : Nat → EventCfg Expr State Event, (τf n).cfg = (tp, σ) →
      Trace.events ⟨n, τf⟩ = histEvents h → G ⟨n, τf⟩) :
    histLb h ⊢ record β d s G n := by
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

/-- A resource that determines a fact of the state, the events so far and the thread pool
beside the state interpretation guarantees its atom. -/
theorem guarAt_stateEvents {s : Ordinal.{0}} (φ : State → List Event → ThreadPool Expr → Prop)
    (P : iProp B GF) (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ⌜φ σ es tp⌝) :
    ⊢ guarAt β d s P (TrProp.stateEvents φ) := by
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

/-- A state fact over the events guarantees its atom. -/
theorem guarAt_stateEventsFact {s : Ordinal.{0}} (P : iProp B GF)
    (φ : State → List Event → ThreadPool Expr → Prop) [StateEventsFact P φ] :
    ⊢ guarAt β d s P (TrProp.stateEvents φ) :=
  guarAt_stateEvents φ P StateEventsFact.stateEvents_fact

/-- The state atom is the case of `guarAt_stateEvents` that ignores the events. -/
theorem guarAt_state {s : Ordinal.{0}} (φ : State → ThreadPool Expr → Prop) (P : iProp B GF)
    (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ⌜φ σ tp⌝) :
    ⊢ guarAt β d s P (TrProp.state φ) :=
  guarAt_stateEvents (fun σ _ tp => φ σ tp) P hφ

/-- A state fact guarantees its atom. -/
theorem guarAt_stateFact {s : Ordinal.{0}} (P : iProp B GF) (φ : State → ThreadPool Expr → Prop)
    [StateFact P φ] : ⊢ guarAt β d s P (TrProp.state φ) :=
  guarAt_state φ P StateFact.state_fact

/-- An implication whose antecedent is the atom of `φ`, decided by the state where the guarantee
is used: where `φ` holds, `P` gives `Q` beside the state interpretation. -/
theorem guarAt_imp_stateEvents {s : Ordinal.{0}} (φ : State → List Event → ThreadPool Expr → Prop)
    {G : TrProp (EventCfg Expr State Event)} (P Q : iProp B GF)
    (hφ : ∀ σ es tp, φ σ es tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q) :
    guarAt β d s Q G ⊢ guarAt β d s P (TrProp.stateEvents φ →ₜ G) := by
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

/-- The case of `guarAt_imp_stateEvents` for a state atom. -/
theorem guarAt_imp_state {s : Ordinal.{0}} (φ : State → ThreadPool Expr → Prop)
    {G : TrProp (EventCfg Expr State Event)} (P Q : iProp B GF)
    (hφ : ∀ σ es tp, φ σ tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q) :
    guarAt β d s Q G ⊢ guarAt β d s P (TrProp.state φ →ₜ G) :=
  guarAt_imp_stateEvents (fun σ _ tp => φ σ tp) P Q hφ

end State

/-! ## Big separating conjunctions

A big separating conjunction guarantees the guarded family of its elements' guarantees. -/

section BigOps

open Iris.Std LawfulPartialMap

variable {s : Ordinal.{0}}

/-- A big separating conjunction over a list guarantees the guarantees of its elements. -/
theorem guarAt_bigSepL {A : Type _} (l : List A) (Φ : Nat → A → iProp B GF)
    (G : Nat → A → TrProp (EventCfg Expr State Event)) :
    iprop(∀ k x, guarAt β d s (Φ k x) (G k x)) ⊢
      guarAt β d s iprop([∗list] k ↦ x ∈ l, Φ k x)
        (∀ₜ k, ∀ₜ x, (⌜l[k]? = some x⌝ₜ →ₜ G k x)) :=
  ((forall_mono fun _ => (forall_mono fun _ => guarAt_imp _).trans (guarAt_forall _ _)).trans
    (guarAt_forall _ _)).trans
    (guarAt_of_entails (forall_intro fun _ => forall_intro fun _ =>
      imp_intro_swap (pure_elim_left fun hk => BigSepL.bigSepL_lookup hk)))

/-- A big separating conjunction over a map guarantees the guarantees of its elements. -/
theorem guarAt_bigSepM {K V : Type _} {M : Type _ → Type _}
    [LawfulFiniteMap M K] (m : M V)
    (Φ : K → V → iProp B GF) (G : K → V → TrProp (EventCfg Expr State Event)) :
    iprop(∀ k x, guarAt β d s (Φ k x) (G k x)) ⊢
      guarAt β d s iprop([∗map] k ↦ x ∈ m, Φ k x)
        (∀ₜ k, ∀ₜ x, (⌜get? m k = some x⌝ₜ →ₜ G k x)) :=
  ((forall_mono fun _ => (forall_mono fun _ => guarAt_imp _).trans (guarAt_forall _ _)).trans
    (guarAt_forall _ _)).trans
    (guarAt_of_entails (forall_intro fun _ => forall_intro fun _ =>
      imp_intro_swap (pure_elim_left fun hk => BigSepM.bigSepM_lookup hk)))

/-- A big separating conjunction over a set guarantees the guarantees of its elements. -/
theorem guarAt_bigSepS {S A : Type _} [LawfulFiniteSet S A] (X : S)
    (Φ : A → iProp B GF)
    (G : A → TrProp (EventCfg Expr State Event)) :
    iprop(∀ x, guarAt β d s (Φ x) (G x)) ⊢
      guarAt β d s iprop([∗set] x ∈ X, Φ x) (∀ₜ x, (⌜x ∈ X⌝ₜ →ₜ G x)) :=
  ((forall_mono fun _ => guarAt_imp _).trans (guarAt_forall _ _)).trans
    (guarAt_of_entails (forall_intro fun _ =>
      imp_intro_swap (pure_elim_left fun hx => BigSepS.bigSepS_elem_of hx)))

end BigOps

end Lantana

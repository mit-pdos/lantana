/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Guarantee

/-! # Rules for temporal guarantees

The rules of `P ⊨ₜ[s] G` (`Lantana.Trace.Guarantee`) hold at one rank `s` with no side
condition: monotonicity in `G` (`guarAt_weaken`), in `P` (`guarAt_mono`) and in the rank
(`guarAt_mono_rank`), the connectives and quantifiers of `P`, implications (also with an atom as
antecedent), the atoms of the state and the events (`StateEventsFact`, `StateFact`), big
separating conjunctions, and the canonical property `TrProp.canonAt` with its completeness. The
rules of `P ⊨ₜ G`, at the rank found for `P`, are their corollaries, with the ranks of the parts
below the rank of the whole as side conditions (`guar_sep`). Guarantees are inferred from the
shape of `P` (`GuarOf`) and checked against a target (`IntoGuar`), with rank side conditions
(`RankLe`). The rules are proved at the full domain, where the records are. The rules for the
temporal formulas `alwaysI` and `untilI` are in `Lantana.Trace.TemporalFormulaRules`.
See `docs/trace-without-step-indexing.md`, §3–§4.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig}
variable [Language Expr State Event Val] [Crash Expr State Event Val] {Idx : Type} [InvGS GF]
  [ModelGS Idx GF] [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

attribute [local instance] InvDomain.full

/-! ## Records of valid facts -/

section Records

/-- The record of a fact that holds on every run. -/
theorem record_of_forall {s : GF.I} {G : TrProp (EventCfg Expr State Event)} {n : Nat}
    (hG : ∀ τf, G ⟨n, τf⟩) : ⊢ record s G n := by
  unfold record
  iintro !> %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp - - - -
  imodintro
  ipureintro
  exact hG τf

theorem recordAt_of_forall {s : GF.I} {G : TrProp (EventCfg Expr State Event)} {n : Nat}
    (hG : ∀ τf, G ⟨n, τf⟩) : ⊢ recordAt s G n :=
  recordAt_intro (HasRank.fits_of_le (P := iprop(emp)) (Rank.zero_le s)) (record_of_forall hG)

end Records

/-! ## Monotonicity -/

section Rules
variable {s t : GF.I} {P Q : IProp GF} {G G₁ G₂ H : TrProp (EventCfg Expr State Event)}

theorem guarAt_weaken (h : G ⊆ H) : (P ⊨ₜ[s] G) ⊢ P ⊨ₜ[s] H := by
  unfold guarAt
  refine intuitionistically_mono ?_
  iterate 11 refine forall_mono fun _ => ?_
  exact wand_mono_right (recordAt_mono h _)

/-- A guarantee at a rank is one at any rank above it. -/
theorem guarAt_mono_rank (hst : s ≤ t) : (P ⊨ₜ[s] G) ⊢ P ⊨ₜ[t] G := by
  unfold guarAt
  refine intuitionistically_mono ?_
  iterate 11 refine forall_mono fun _ => ?_
  exact wand_mono_right (recordAt_mono_rank hst)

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
  iapply recordAt_of_forall
  exact fun _ => trivial

theorem guarAt_false : ⊢@{IProp GF} iprop(False) ⊨ₜ[s] G := by
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨-, -, H⟩
  iexfalso
  iexact H

theorem guarAt_pure (φ : Prop) :
    ⊢@{IProp GF} iprop(⌜φ⌝) ⊨ₜ[s] (⌜φ⌝ₜ : TrProp (EventCfg Expr State Event)) := by
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨-, -, %hφ⟩
  iapply recordAt_of_forall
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
  iapply recordAt_intro (Γ := iprop(recordAt s G₁ n ∧ recordAt s G₂ n)) HasRank.fits
    ((and_mono recordAt_elim recordAt_elim).trans (record_and G₁ G₂ n))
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
  iapply recordAt_intro (Γ := iprop(recordAt s G₁ n ∧ recordAt s G₂ n)) HasRank.fits
    ((and_mono recordAt_elim recordAt_elim).trans (record_and G₁ G₂ n))
  isplit
  · iexact R₁
  · iexact R₂

theorem guarAt_or : (P ⊨ₜ[s] G₁) ⊢ (Q ⊨ₜ[s] G₂) -∗ iprop(P ∨ Q) ⊨ₜ[s] (G₁ ∨ₜ G₂) := by
  iintro #HG₁ #HG₂
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HP | HQ⟩
  · iapply recordAt_mono (G := G₁) TrProp.or_intro_left
    iapply guarAt_elim s P G₁ h n σ tp m i Ω W FW tc crashed $$ HG₁
    iframe
  · iapply recordAt_mono (G := G₂) TrProp.or_intro_right
    iapply guarAt_elim s Q G₂ h n σ tp m i Ω W FW tc crashed $$ HG₂
    iframe

/-- An until fulfilled now. -/
theorem guarAt_until_now : (P ⊨ₜ[s] G₂) ⊢ P ⊨ₜ[s] (G₁ Uₜ G₂) :=
  guarAt_weaken TrProp.until_now

/-- Universal quantification over any type. -/
theorem guarAt_forall {X : Type _} (P : X → IProp GF)
    (G : X → TrProp (EventCfg Expr State Event)) :
    (∀ x, P x ⊨ₜ[s] G x) ⊢ iprop(∀ x, P x) ⊨ₜ[s] ∀ₜ x, G x := by
  iintro #HG
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HP⟩
  ihave #R : ∀ x, recordAt s (G x) n $$ [HI MI HP]
  · iintro %x
    iapply guarAt_elim s (P x) (G x) h n σ tp m i Ω W FW tc crashed $$ HG
    iframe HI MI
    iapply HP
  iapply recordAt_intro (Γ := iprop(∀ x, recordAt s (G x) n)) HasRank.fits
    ((forall_mono fun _ => recordAt_elim).trans (record_forall G n))
  iexact R

/-- Trace-visible existential quantification. -/
theorem guarAt_exists {X : Type _} (P : X → IProp GF)
    (G : X → TrProp (EventCfg Expr State Event)) :
    (∀ x, P x ⊨ₜ[s] G x) ⊢ iprop(∃ x, P x) ⊨ₜ[s] ∃ₜ x, G x := by
  iintro #HG
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, %x, HP⟩
  iapply recordAt_mono (G := G x) (TrProp.exists_intro x)
  iapply guarAt_elim s (P x) (G x) h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

/-- A ghost existential over any sort: the witness is not trace-visible. -/
theorem guarAt_exists_ghost {X : Sort _} (P : X → IProp GF) :
    (∀ x, P x ⊨ₜ[s] G) ⊢ iprop(∃ x, P x) ⊨ₜ[s] G := by
  iintro #HG
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, %x, HP⟩
  iapply guarAt_elim s (P x) G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

/-- A proposition carrying its own guarantee at `s`: such pairs can be stored in invariants and
quantified over. -/
theorem guarAt_packed (s : GF.I) (G : TrProp (EventCfg Expr State Event)) :
    ⊢@{IProp GF} iprop(∃ P : IProp GF, P ∗ (P ⊨ₜ[s] G)) ⊨ₜ[s] G := by
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, %P, HP, #HG⟩
  iapply guarAt_elim s P G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

/-- A proposition beside its own guarantee at `s`. -/
theorem guarAt_packed_sep (s : GF.I) (P : IProp GF) (G : TrProp (EventCfg Expr State Event)) :
    ⊢@{IProp GF} iprop((P ⊨ₜ[s] G) ∗ P) ⊨ₜ[s] G :=
  (guarAt_packed s G).trans (guarAt_of_entails (sep_comm.1.trans
    (exists_intro (Ψ := fun Q : IProp GF => iprop(Q ∗ (Q ⊨ₜ[s] G))) P)))

theorem guarAt_persistently : (P ⊨ₜ[s] G) ⊢ iprop(□ P) ⊨ₜ[s] G :=
  guarAt_of_entails intuitionistically_elim

/-- A persistent token `C` excluding `A`: a guarantee of `B` is one of `A ∨ B`. -/
theorem guarAt_or_excl (A B C : IProp GF) [Persistent C] (hexcl : C ∗ A ⊢ False) :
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

theorem guarAt_canon (s : GF.I) (Q : IProp GF) :
    ⊢@{IProp GF} Q ⊨ₜ[s] TrProp.canonAt (Expr := Expr) (State := State) s Q := by
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed HQ
  ihave #R : ∀ G : {G : TrProp (EventCfg Expr State Event) // ⊢ Q ⊨ₜ[s] G}, recordAt s G.1 n $$
    [HQ]
  · iintro %G
    iapply guarAt_elim s Q G.1 h n σ tp m i Ω W FW tc crashed $$ [] HQ
    iapply G.2
  have hrec : iprop(∀ G : {G : TrProp (EventCfg Expr State Event) // ⊢ Q ⊨ₜ[s] G},
      recordAt s G.1 n) ⊢ record s (TrProp.canonAt s Q) n :=
    (forall_mono fun _ => recordAt_elim).trans
      (record_forall (fun G : {G : TrProp (EventCfg Expr State Event) // ⊢ Q ⊨ₜ[s] G} => G.1) n)
  iapply recordAt_intro HasRank.fits hrec
  iexact R

theorem TrProp.canonAt_le {s : GF.I} {Q : IProp GF} {G : TrProp (EventCfg Expr State Event)}
    (h : ⊢ Q ⊨ₜ[s] G) : TrProp.canonAt s Q ⊆ G :=
  fun _ hτ => hτ ⟨G, h⟩

/-- `TrProp.canonAt s Q` is the greatest lower bound of what `Q` validly guarantees at `s`:
through it, the rules are complete up to in-logic entailment. -/
theorem guarAt_canon_complete (s : GF.I) (Q : IProp GF)
    (G : TrProp (EventCfg Expr State Event)) : (⊢ Q ⊨ₜ[s] G) ↔ TrProp.canonAt s Q ⊆ G :=
  ⟨TrProp.canonAt_le, fun h => (guarAt_canon s Q).trans (guarAt_weaken h)⟩

/-- A higher rank guarantees more. -/
theorem TrProp.canonAt_anti {s t : GF.I} (hst : s ≤ t) (Q : IProp GF) :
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
    {tp : ThreadPool Expr} {s : GF.I} {G : TrProp (EventCfg Expr State Event)}
    (hwf : h.length = n + 1 ∧ ∃ es, h.getLast? = some (σ, tp, es))
    (hG : ∀ τf : Nat → EventCfg Expr State Event, (τf n).cfg = (tp, σ) →
      Trace.events ⟨n, τf⟩ = histEvents h → G ⟨n, τf⟩) :
    histLb h ⊢ record s G n := by
  unfold record
  iintro #HL !> %Sys %l %h' %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ' %tp' - %⟨-, hr⟩ - ⟨HI', -, -⟩
  ihave %hpre := historyInterp_histLb_prefix h' h (n + 1) σ' tp' $$ [HI']
  · iframe HI' HL
  have hh := hr.hist.of_prefix hpre
  obtain ⟨hlen, es, hlast⟩ := hwf
  have hτ := hh n σ tp es (List.getLast?_eq_getElem?_of_length hlen hlast)
  imodintro
  ipureintro
  exact hG τf (by rw [hτ]) (hh.histEvents_eq hlen).symm

/-- `histLb_record`, cut down to any rank. -/
theorem histLb_recordAt {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State}
    {tp : ThreadPool Expr} {s : GF.I} {G : TrProp (EventCfg Expr State Event)}
    (hwf : h.length = n + 1 ∧ ∃ es, h.getLast? = some (σ, tp, es))
    (hG : ∀ τf : Nat → EventCfg Expr State Event, (τf n).cfg = (tp, σ) →
      Trace.events ⟨n, τf⟩ = histEvents h → G ⟨n, τf⟩) :
    histLb h ⊢ recordAt s G n :=
  recordAt_intro (HasRank.fits_of_le (Rank.zero_le s)) (histLb_record hwf hG)

/-- A resource that, with the state interpretation, entails the predicate guarantees its atom. -/
theorem guarAt_stateEvents {s : GF.I} (φ : State → List Event → ThreadPool Expr → Prop)
    (P : IProp GF) (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ⌜φ σ es tp⌝) :
    ⊢@{IProp GF} P ⊨ₜ[s] TrProp.stateEvents φ := by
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
  iapply histLb_recordAt hwf ?_ $$ HL
  intro τf hcfg hev
  change φ (τf n).cfg.2 (Trace.events ⟨n, τf⟩) (τf n).cfg.1
  rw [hcfg, hev]
  exact hσ

theorem guarAt_stateEventsFact {s : GF.I} (P : IProp GF)
    (φ : State → List Event → ThreadPool Expr → Prop) [StateEventsFact P φ] :
    ⊢@{IProp GF} P ⊨ₜ[s] TrProp.stateEvents φ :=
  guarAt_stateEvents φ P StateEventsFact.stateEvents_fact

/-- The state atom is the case of `guarAt_stateEvents` that ignores the events. -/
theorem guarAt_state {s : GF.I} (φ : State → ThreadPool Expr → Prop) (P : IProp GF)
    (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ⌜φ σ tp⌝) :
    ⊢@{IProp GF} P ⊨ₜ[s] TrProp.state φ :=
  guarAt_stateEvents (fun σ _ tp => φ σ tp) P hφ

theorem guarAt_stateFact {s : GF.I} (P : IProp GF) (φ : State → ThreadPool Expr → Prop)
    [StateFact P φ] : ⊢@{IProp GF} P ⊨ₜ[s] TrProp.state φ :=
  guarAt_state φ P StateFact.state_fact

/-- An implication whose antecedent is the atom of `φ`, decided by the state where the guarantee
is used: where `φ` holds, `P` gives `Q` beside the state interpretation. -/
theorem guarAt_imp_stateEvents {s : GF.I} (φ : State → List Event → ThreadPool Expr → Prop)
    {G : TrProp (EventCfg Expr State Event)} (P Q : IProp GF)
    (hφ : ∀ σ es tp, φ σ es tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q) :
    (Q ⊨ₜ[s] G) ⊢ P ⊨ₜ[s] (TrProp.stateEvents φ →ₜ G) := by
  iintro #HG
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HP⟩
  by_cases hφn : φ σ (histEvents h) tp
  · iapply recordAt_mono (G := G) (G' := TrProp.stateEvents φ →ₜ G) (fun _ hG _ => hG)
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
    iapply histLb_recordAt hwf ?_ $$ HL
    intro τf hcfg hev hA
    change φ (τf n).cfg.2 (Trace.events ⟨n, τf⟩) (τf n).cfg.1 at hA
    rw [hcfg, hev] at hA
    exact absurd hA hφn

/-- An implication whose antecedent is the state atom of `φ`: where `φ` holds, `P` gives `Q` beside
the state interpretation. -/
theorem guarAt_imp_state {s : GF.I} (φ : State → ThreadPool Expr → Prop)
    {G : TrProp (EventCfg Expr State Event)} (P Q : IProp GF)
    (hφ : ∀ σ es tp, φ σ tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q) :
    (Q ⊨ₜ[s] G) ⊢ P ⊨ₜ[s] (TrProp.state φ →ₜ G) :=
  guarAt_imp_stateEvents (fun σ _ tp => φ σ tp) P Q hφ

end State

/-! ## Big separating conjunctions

A big separating conjunction guarantees the guarded family of its elements' guarantees. -/

section BigOps

open Iris.Std LawfulPartialMap

variable {s : GF.I}

theorem guarAt_bigSepL {A : Type _} (l : List A) (Φ : Nat → A → IProp GF)
    (G : Nat → A → TrProp (EventCfg Expr State Event)) :
    (∀ k x, Φ k x ⊨ₜ[s] G k x) ⊢
      iprop([∗list] k ↦ x ∈ l, Φ k x) ⊨ₜ[s] ∀ₜ k, ∀ₜ x, (⌜l[k]? = some x⌝ₜ →ₜ G k x) :=
  ((forall_mono fun _ => (forall_mono fun _ => guarAt_imp _).trans (guarAt_forall _ _)).trans
    (guarAt_forall _ _)).trans
    (guarAt_of_entails (forall_intro fun _ => forall_intro fun _ =>
      imp_intro_swap (pure_elim_left fun hk => BigSepL.bigSepL_lookup hk)))

theorem guarAt_bigSepM {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K] (m : M V)
    (Φ : K → V → IProp GF) (G : K → V → TrProp (EventCfg Expr State Event)) :
    (∀ k x, Φ k x ⊨ₜ[s] G k x) ⊢
      iprop([∗map] k ↦ x ∈ m, Φ k x) ⊨ₜ[s] ∀ₜ k, ∀ₜ x, (⌜get? m k = some x⌝ₜ →ₜ G k x) :=
  ((forall_mono fun _ => (forall_mono fun _ => guarAt_imp _).trans (guarAt_forall _ _)).trans
    (guarAt_forall _ _)).trans
    (guarAt_of_entails (forall_intro fun _ => forall_intro fun _ =>
      imp_intro_swap (pure_elim_left fun hk => BigSepM.bigSepM_lookup hk)))

theorem guarAt_bigSepS {S A : Type _} [LawfulFiniteSet S A] (X : S) (Φ : A → IProp GF)
    (G : A → TrProp (EventCfg Expr State Event)) :
    (∀ x, Φ x ⊨ₜ[s] G x) ⊢ iprop([∗set] x ∈ X, Φ x) ⊨ₜ[s] ∀ₜ x, (⌜x ∈ X⌝ₜ →ₜ G x) :=
  ((forall_mono fun _ => guarAt_imp _).trans (guarAt_forall _ _)).trans
    (guarAt_of_entails (forall_intro fun _ =>
      imp_intro_swap (pure_elim_left fun hx => BigSepS.bigSepS_elem_of hx)))

end BigOps

/-! ## The rules at the rank found

Each rule of `P ⊨ₜ G` is the rule at one rank, at the rank found for the whole, after
`guarAt_mono_rank` on the parts whose rank is below it. -/

section Found
variable {P Q : IProp GF} {G G₁ G₂ H : TrProp (EventCfg Expr State Event)}

theorem guar_weaken {s : GF.I} [HasRank P s] (h : G ⊆ H) : (P ⊨ₜ G) ⊢ P ⊨ₜ H :=
  guarAt_weaken h

/-- Weakening of the content, at a rank at least the rank of the guarantee. -/
theorem guar_mono {s t : GF.I} [HasRank P s] [HasRank Q t] (hst : s ≤ t) :
    □ (Q -∗ P) ⊢ (P ⊨ₜ G) -∗ Q ⊨ₜ G :=
  guarAt_mono.trans (wand_mono .rfl (guarAt_mono_rank hst))

theorem guar_true {s : GF.I} [HasRank P s] :
    ⊢ P ⊨ₜ (⌜True⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  guarAt_true

theorem guar_false : ⊢@{IProp GF} iprop(False) ⊨ₜ G :=
  guarAt_false

theorem guar_pure (φ : Prop) :
    ⊢@{IProp GF} iprop(⌜φ⌝) ⊨ₜ (⌜φ⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  guarAt_pure φ

/-- A conjunction guarantees the conjunction, at a rank above the ranks of both parts. -/
theorem guar_and {r r' t : GF.I} [HasRank P r] [HasRank Q r'] [HasRank iprop(P ∧ Q) t]
    (h₁ : r ≤ t) (h₂ : r' ≤ t) : (P ⊨ₜ G₁) ⊢ (Q ⊨ₜ G₂) -∗ iprop(P ∧ Q) ⊨ₜ (G₁ ∧ₜ G₂) :=
  (guarAt_mono_rank h₁).trans (guarAt_and.trans (wand_mono (guarAt_mono_rank h₂) .rfl))

/-- A separating conjunction guarantees the conjunction, at a rank above the ranks of both
parts. -/
theorem guar_sep {r r' t : GF.I} [HasRank P r] [HasRank Q r'] [HasRank iprop(P ∗ Q) t]
    (h₁ : r ≤ t) (h₂ : r' ≤ t) : (P ⊨ₜ G₁) ⊢ (Q ⊨ₜ G₂) -∗ iprop(P ∗ Q) ⊨ₜ (G₁ ∧ₜ G₂) :=
  (guarAt_mono_rank h₁).trans (guarAt_sep.trans (wand_mono (guarAt_mono_rank h₂) .rfl))

/-- A disjunction guarantees the disjunction, at a rank above the ranks of both parts. -/
theorem guar_or {r r' t : GF.I} [HasRank P r] [HasRank Q r'] [HasRank iprop(P ∨ Q) t]
    (h₁ : r ≤ t) (h₂ : r' ≤ t) : (P ⊨ₜ G₁) ⊢ (Q ⊨ₜ G₂) -∗ iprop(P ∨ Q) ⊨ₜ (G₁ ∨ₜ G₂) :=
  (guarAt_mono_rank h₁).trans (guarAt_or.trans (wand_mono (guarAt_mono_rank h₂) .rfl))

/-- An until fulfilled now. -/
theorem guar_until_now {s : GF.I} [HasRank P s] : (P ⊨ₜ G₂) ⊢ P ⊨ₜ (G₁ Uₜ G₂) :=
  guarAt_until_now

/-- Universal quantification over any type. -/
theorem guar_forall {X : Type _} {r : GF.I} (P : X → IProp GF) [∀ x, HasRank (P x) r]
    (G : X → TrProp (EventCfg Expr State Event)) :
    (∀ x, P x ⊨ₜ G x) ⊢ iprop(∀ x, P x) ⊨ₜ ∀ₜ x, G x :=
  guarAt_forall P G

/-- Trace-visible existential quantification. -/
theorem guar_exists {X : Type _} {r : GF.I} (P : X → IProp GF) [∀ x, HasRank (P x) r]
    (G : X → TrProp (EventCfg Expr State Event)) :
    (∀ x, P x ⊨ₜ G x) ⊢ iprop(∃ x, P x) ⊨ₜ ∃ₜ x, G x :=
  guarAt_exists P G

/-- A ghost existential: the witness is not trace-visible. -/
theorem guar_exists_ghost {X : Type _} {r : GF.I} (P : X → IProp GF) [∀ x, HasRank (P x) r] :
    (∀ x, P x ⊨ₜ G) ⊢ iprop(∃ x, P x) ⊨ₜ G :=
  guarAt_exists_ghost P

/-- A proposition of rank `s` carrying its own guarantee: such pairs can be stored in invariants
and quantified over. -/
theorem guar_packed [StateInterpRank Expr State Event GF] (s : GF.I)
    (G : TrProp (EventCfg Expr State Event)) :
    ⊢@{IProp GF} iprop(∃ P : {P : IProp GF // Fits s P}, P.1 ∗ (P.1 ⊨ₜ G)) ⊨ₜ G :=
  (guarAt_packed s G).trans (guarAt_of_entails (exists_elim fun P => exists_intro_trans P.1 .rfl))

theorem guar_persistently {s : GF.I} [HasRank P s] : (P ⊨ₜ G) ⊢ iprop(□ P) ⊨ₜ G :=
  guarAt_persistently

/-- A persistent token `C` excluding `A`: a guarantee of `B` is one of `A ∨ B`, at a rank above
the rank of `B`. -/
theorem guar_or_excl (A B C : IProp GF) {b t : GF.I} [HasRank B b] [HasRank iprop(A ∨ B) t]
    [Persistent C] (hb : b ≤ t) (hexcl : C ∗ A ⊢ False) :
    C ⊢ (B ⊨ₜ G) -∗ iprop(A ∨ B) ⊨ₜ G :=
  (guarAt_or_excl A B C hexcl).trans (wand_mono (guarAt_mono_rank hb) .rfl)

theorem guar_imp_weaken {s : GF.I} [HasRank P s] (A : TrProp (EventCfg Expr State Event)) :
    (P ⊨ₜ G) ⊢ P ⊨ₜ (A →ₜ G) :=
  guarAt_imp_weaken A

/-- A pure antecedent is decided outside the logic (classical). -/
theorem guar_imp {s : GF.I} [HasRank P s] (φ : Prop) :
    (P ⊨ₜ G) ⊢ iprop(⌜φ⌝ → P) ⊨ₜ (⌜φ⌝ₜ →ₜ G) :=
  guarAt_imp φ

/-- The guarantee of `P` at the rank `s` is one at any rank `t` above it; both instances are given,
as inside an instance whose context holds one of them. -/
theorem guar_mono_rank {s t : GF.I} (hs : HasRank P s) (ht : HasRank P t) (hst : s ≤ t) :
    @guar Expr State Event Val GF Idx _ _ _ _ _ _ _ P s hs G ⊢
      @guar Expr State Event Val GF Idx _ _ _ _ _ _ _ P t ht G :=
  guarAt_mono_rank hst

end Found

section FoundCanon

theorem guar_canon (Q : IProp GF) {s : GF.I} [HasRank Q s] :
    ⊢@{IProp GF} Q ⊨ₜ TrProp.canon (Expr := Expr) (State := State) Q :=
  guarAt_canon s Q

theorem TrProp.canon_le {Q : IProp GF} {s : GF.I} [HasRank Q s]
    {G : TrProp (EventCfg Expr State Event)} (h : ⊢ Q ⊨ₜ G) : TrProp.canon Q ⊆ G :=
  TrProp.canonAt_le h

/-- `TrProp.canon Q` is the greatest lower bound of what `Q` validly guarantees: through it,
the rules are complete up to in-logic entailment. -/
theorem guar_canon_complete (Q : IProp GF) {s : GF.I} [HasRank Q s]
    (G : TrProp (EventCfg Expr State Event)) : (⊢ Q ⊨ₜ G) ↔ TrProp.canon Q ⊆ G :=
  guarAt_canon_complete s Q G

end FoundCanon

section FoundState

/-- A resource that, with the state interpretation, entails the predicate guarantees its atom. -/
theorem guar_stateEvents (φ : State → List Event → ThreadPool Expr → Prop) (P : IProp GF)
    {s : GF.I} [HasRank P s] (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ⌜φ σ es tp⌝) :
    ⊢@{IProp GF} P ⊨ₜ TrProp.stateEvents φ :=
  guarAt_stateEvents φ P hφ

theorem guar_stateEventsFact (P : IProp GF) {s : GF.I} [HasRank P s]
    (φ : State → List Event → ThreadPool Expr → Prop) [StateEventsFact P φ] :
    ⊢@{IProp GF} P ⊨ₜ TrProp.stateEvents φ :=
  guarAt_stateEventsFact P φ

/-- The state atom is the case of `guar_stateEvents` that ignores the events. -/
theorem guar_state (φ : State → ThreadPool Expr → Prop) (P : IProp GF) {s : GF.I} [HasRank P s]
    (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ⌜φ σ tp⌝) :
    ⊢@{IProp GF} P ⊨ₜ TrProp.state φ :=
  guarAt_state φ P hφ

theorem guar_stateFact (P : IProp GF) {s : GF.I} [HasRank P s] (φ : State → ThreadPool Expr → Prop)
    [StateFact P φ] : ⊢@{IProp GF} P ⊨ₜ TrProp.state φ :=
  guarAt_stateFact P φ

/-- An implication whose antecedent is the atom of `φ`, decided by the state where the guarantee
is used: where `φ` holds, `P` gives `Q` beside the state interpretation. -/
theorem guar_imp_stateEvents (φ : State → List Event → ThreadPool Expr → Prop)
    {G : TrProp (EventCfg Expr State Event)} (P Q : IProp GF) {r s : GF.I} [HasRank P s]
    [HasRank Q r] (hrs : r ≤ s)
    (hφ : ∀ σ es tp, φ σ es tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q) :
    (Q ⊨ₜ G) ⊢ P ⊨ₜ (TrProp.stateEvents φ →ₜ G) :=
  (guarAt_mono_rank hrs).trans (guarAt_imp_stateEvents φ P Q hφ)

/-- An implication whose antecedent is the state atom of `φ`: where `φ` holds, `P` gives `Q` beside
the state interpretation. -/
theorem guar_imp_state (φ : State → ThreadPool Expr → Prop) {G : TrProp (EventCfg Expr State Event)}
    (P Q : IProp GF) {r s : GF.I} [HasRank P s] [HasRank Q r] (hrs : r ≤ s)
    (hφ : ∀ σ es tp, φ σ tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q) :
    (Q ⊨ₜ G) ⊢ P ⊨ₜ (TrProp.state φ →ₜ G) :=
  (guarAt_mono_rank hrs).trans (guarAt_imp_state φ P Q hφ)

end FoundState

section FoundBigOps

open Iris.Std LawfulPartialMap

theorem guar_bigSepL {A : Type _} {r : GF.I} (l : List A) (Φ : Nat → A → IProp GF)
    [∀ k x, HasRank (Φ k x) r] (G : Nat → A → TrProp (EventCfg Expr State Event)) :
    (∀ k x, Φ k x ⊨ₜ G k x) ⊢
      iprop([∗list] k ↦ x ∈ l, Φ k x) ⊨ₜ ∀ₜ k, ∀ₜ x, (⌜l[k]? = some x⌝ₜ →ₜ G k x) :=
  guarAt_bigSepL l Φ G

theorem guar_bigSepM {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K] {r : GF.I} (m : M V)
    (Φ : K → V → IProp GF) [∀ k x, HasRank (Φ k x) r]
    (G : K → V → TrProp (EventCfg Expr State Event)) :
    (∀ k x, Φ k x ⊨ₜ G k x) ⊢
      iprop([∗map] k ↦ x ∈ m, Φ k x) ⊨ₜ ∀ₜ k, ∀ₜ x, (⌜get? m k = some x⌝ₜ →ₜ G k x) :=
  guarAt_bigSepM m Φ G

theorem guar_bigSepS {S A : Type _} [LawfulFiniteSet S A] {r : GF.I} (X : S) (Φ : A → IProp GF)
    [∀ x, HasRank (Φ x) r] (G : A → TrProp (EventCfg Expr State Event)) :
    (∀ x, Φ x ⊨ₜ G x) ⊢ iprop([∗set] x ∈ X, Φ x) ⊨ₜ ∀ₜ x, (⌜x ∈ X⌝ₜ →ₜ G x) :=
  guarAt_bigSepS X Φ G

end FoundBigOps

/-! ## Inference: `GuarOf` infers from the shape, `IntoGuar` checks against a target

Both classes carry the rank found for their proposition; an instance for a connective takes
the rank of its conclusion from the goal and its rank side conditions as `RankLe`
(`NoStepIndex/Tower/RankLe.lean`). -/

/-- The trace property inferred from the shape of `P`. -/
class GuarOf (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : outParam (TrProp (EventCfg Expr State Event))) : Prop where
  guar_of : ⊢ P ⊨ₜ G

/-- `P` guarantees the given `G`. -/
class IntoGuar (P : IProp GF) {s : GF.I} [HasRank P s] (G : TrProp (EventCfg Expr State Event)) :
    Prop where
  into_guar : ⊢ P ⊨ₜ G

instance (priority := low) intoGuar_of_guarOf (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) [GuarOf P G] : IntoGuar P G :=
  ⟨GuarOf.guar_of⟩

instance (priority := low) guarOf_default (P : IProp GF) {s : GF.I} [HasRank P s] :
    GuarOf P (⌜True⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  ⟨guar_true⟩

end Lantana

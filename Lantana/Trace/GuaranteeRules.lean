/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Guarantee

/-! # Rules for temporal guarantees

The interface of `P ⊨ₜ G` (`Lantana.Trace.Guarantee`): monotonicity in `P` and in the rank
(`guar_mono`) and in `G` (`guar_weaken`), the rules for the connectives of `P` at a rank above
the ranks of their parts, the canonical property `TrProp.canon P` and its completeness, the
atoms of the state and the events (`StateEventsFact`, `StateFact`), implications (also with an
atom as antecedent) and big separating conjunctions. Guarantees are inferred from the shape of
`P` (`GuarOf`) and checked against a target (`IntoGuar`), with rank side conditions (`RankLe`).
The rules are proved at the full domain, where the records are. The rules for the temporal
formulas `alwaysI` and `untilI` are in `Lantana.Trace.TemporalFormulaRules`.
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
variable {P Q : IProp GF} {G G₁ G₂ H : TrProp (EventCfg Expr State Event)}

theorem guar_weaken {s : GF.I} [HasRank P s] (h : G ⊆ H) : (P ⊨ₜ G) ⊢ P ⊨ₜ H := by
  unfold guar
  refine intuitionistically_mono ?_
  iterate 11 refine forall_mono fun _ => ?_
  exact wand_mono_right (recordAt_mono h _)

/-- Weakening of the content, at a rank at least the rank of the guarantee. -/
theorem guar_mono {s t : GF.I} [HasRank P s] [HasRank Q t] (hst : s ≤ t) :
    □ (Q -∗ P) ⊢ (P ⊨ₜ G) -∗ Q ⊨ₜ G := by
  iintro #HQP #HG
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HQ⟩
  iapply recordAt_mono_rank hst
  iapply guar_elim P G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe HI MI
  iapply HQP $$ HQ

/-! ## Connectives -/

theorem guar_true {s : GF.I} [HasRank P s] :
    ⊢ P ⊨ₜ (⌜True⌝ₜ : TrProp (EventCfg Expr State Event)) := by
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed -
  iapply recordAt_of_forall
  exact fun _ => trivial

theorem guar_false : ⊢@{IProp GF} iprop(False) ⊨ₜ G := by
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨-, -, H⟩
  iexfalso
  iexact H

theorem guar_pure (φ : Prop) :
    ⊢@{IProp GF} iprop(⌜φ⌝) ⊨ₜ (⌜φ⌝ₜ : TrProp (EventCfg Expr State Event)) := by
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨-, -, %hφ⟩
  iapply recordAt_of_forall
  exact fun _ => hφ

/-- A conjunction guarantees the conjunction, at a rank above the ranks of both parts. -/
theorem guar_and {r r' t : GF.I} [HasRank P r] [HasRank Q r'] [HasRank iprop(P ∧ Q) t]
    (h₁ : r ≤ t) (h₂ : r' ≤ t) : (P ⊨ₜ G₁) ⊢ (Q ⊨ₜ G₂) -∗ iprop(P ∧ Q) ⊨ₜ (G₁ ∧ₜ G₂) := by
  iintro #HG₁ #HG₂
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HPQ⟩
  ihave #R₁ := guar_elim P G₁ h n σ tp m i Ω W FW tc crashed $$ HG₁ [HI MI HPQ]
  · iframe HI MI
    icases HPQ with ⟨HP, -⟩
    iexact HP
  ihave #R₂ := guar_elim Q G₂ h n σ tp m i Ω W FW tc crashed $$ HG₂ [HI MI HPQ]
  · iframe HI MI
    icases HPQ with ⟨-, HQ⟩
    iexact HQ
  iapply recordAt_intro (Γ := iprop(recordAt t G₁ n ∧ recordAt t G₂ n)) HasRank.fits
    ((and_mono recordAt_elim recordAt_elim).trans (record_and G₁ G₂ n))
  isplit
  · iapply recordAt_mono_rank h₁ $$ R₁
  · iapply recordAt_mono_rank h₂ $$ R₂

/-- A separating conjunction guarantees the conjunction, at a rank above the ranks of both
parts. -/
theorem guar_sep {r r' t : GF.I} [HasRank P r] [HasRank Q r'] [HasRank iprop(P ∗ Q) t]
    (h₁ : r ≤ t) (h₂ : r' ≤ t) : (P ⊨ₜ G₁) ⊢ (Q ⊨ₜ G₂) -∗ iprop(P ∗ Q) ⊨ₜ (G₁ ∧ₜ G₂) := by
  iintro #HG₁ #HG₂
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HP, HQ⟩
  ihave R₁ := guar_elim_keep P G₁ h n σ tp m i Ω W FW tc crashed $$ HG₁ [HI MI HP]
  · iframe HI MI HP
  icases R₁ with ⟨#R₁, HI, MI, -⟩
  ihave #R₂ := guar_elim Q G₂ h n σ tp m i Ω W FW tc crashed $$ HG₂ [HI MI HQ]
  · iframe HI MI HQ
  iapply recordAt_intro (Γ := iprop(recordAt t G₁ n ∧ recordAt t G₂ n)) HasRank.fits
    ((and_mono recordAt_elim recordAt_elim).trans (record_and G₁ G₂ n))
  isplit
  · iapply recordAt_mono_rank h₁ $$ R₁
  · iapply recordAt_mono_rank h₂ $$ R₂

/-- A disjunction guarantees the disjunction, at a rank above the ranks of both parts. -/
theorem guar_or {r r' t : GF.I} [HasRank P r] [HasRank Q r'] [HasRank iprop(P ∨ Q) t]
    (h₁ : r ≤ t) (h₂ : r' ≤ t) : (P ⊨ₜ G₁) ⊢ (Q ⊨ₜ G₂) -∗ iprop(P ∨ Q) ⊨ₜ (G₁ ∨ₜ G₂) := by
  iintro #HG₁ #HG₂
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HP | HQ⟩
  · iapply recordAt_mono_rank h₁
    iapply recordAt_mono (G := G₁) TrProp.or_intro_left
    iapply guar_elim P G₁ h n σ tp m i Ω W FW tc crashed $$ HG₁
    iframe
  · iapply recordAt_mono_rank h₂
    iapply recordAt_mono (G := G₂) TrProp.or_intro_right
    iapply guar_elim Q G₂ h n σ tp m i Ω W FW tc crashed $$ HG₂
    iframe

/-- An until fulfilled now. -/
theorem guar_until_now {s : GF.I} [HasRank P s] : (P ⊨ₜ G₂) ⊢ P ⊨ₜ (G₁ Uₜ G₂) :=
  guar_weaken TrProp.until_now

/-- Universal quantification over any type. -/
theorem guar_forall {X : Type _} {r : GF.I} (P : X → IProp GF) [∀ x, HasRank (P x) r]
    (G : X → TrProp (EventCfg Expr State Event)) :
    (∀ x, P x ⊨ₜ G x) ⊢ iprop(∀ x, P x) ⊨ₜ ∀ₜ x, G x := by
  iintro #HG
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HP⟩
  ihave #R : ∀ x, recordAt r (G x) n $$ [HI MI HP]
  · iintro %x
    iapply guar_elim (P x) (G x) h n σ tp m i Ω W FW tc crashed $$ HG
    iframe HI MI
    iapply HP
  iapply recordAt_intro (Γ := iprop(∀ x, recordAt r (G x) n)) HasRank.fits
    ((forall_mono fun _ => recordAt_elim).trans (record_forall G n))
  iexact R

/-- Trace-visible existential quantification. -/
theorem guar_exists {X : Type _} {r : GF.I} (P : X → IProp GF) [∀ x, HasRank (P x) r]
    (G : X → TrProp (EventCfg Expr State Event)) :
    (∀ x, P x ⊨ₜ G x) ⊢ iprop(∃ x, P x) ⊨ₜ ∃ₜ x, G x := by
  iintro #HG
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, %x, HP⟩
  iapply recordAt_mono (G := G x) (TrProp.exists_intro x)
  iapply guar_elim (P x) (G x) h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

/-- A ghost existential: the witness is not trace-visible. -/
theorem guar_exists_ghost {X : Type _} {r : GF.I} (P : X → IProp GF) [∀ x, HasRank (P x) r] :
    (∀ x, P x ⊨ₜ G) ⊢ iprop(∃ x, P x) ⊨ₜ G := by
  iintro #HG
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, %x, HP⟩
  iapply guar_elim (P x) G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

/-- A proposition of rank `s` carrying its own guarantee: such pairs can be stored in invariants
and quantified over. -/
theorem guar_packed [StateInterpRank Expr State Event GF] (s : GF.I)
    (G : TrProp (EventCfg Expr State Event)) :
    ⊢@{IProp GF} iprop(∃ P : {P : IProp GF // Fits s P}, P.1 ∗ (P.1 ⊨ₜ G)) ⊨ₜ G := by
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, %P, HP, #HG⟩
  iapply guar_elim P.1 G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

theorem guar_persistently {s : GF.I} [HasRank P s] : (P ⊨ₜ G) ⊢ iprop(□ P) ⊨ₜ G := by
  iintro #HG
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, #HP⟩
  iapply guar_elim P G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe HI MI
  iexact HP

/-- A persistent token `C` excluding `A`: a guarantee of `B` is one of `A ∨ B`, at a rank above
the rank of `B`. -/
theorem guar_or_excl (A B C : IProp GF) {b t : GF.I} [HasRank B b] [HasRank iprop(A ∨ B) t]
    [Persistent C] (hb : b ≤ t) (hexcl : C ∗ A ⊢ False) :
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
  · iapply recordAt_mono_rank hb
    iapply guar_elim B G h n σ tp m i Ω W FW tc crashed $$ HB
    iframe

/-! ## Implications

The antecedent of `A →ₜ G` is read on the trace, so `A →ₜ G` is a statement about traces: the
general way to export one is the weakening of a guarantee (`guar_weaken`) after trace-level
reasoning. The rules below produce `→ₜ` itself: by weakening (`guar_imp_weaken`), and for a pure
antecedent of an iProp implication (`guar_imp`). An atom as antecedent is decided by the state
(`guar_imp_stateEvents`, in the section on state atoms). -/

theorem guar_imp_weaken {s : GF.I} [HasRank P s] (A : TrProp (EventCfg Expr State Event)) :
    (P ⊨ₜ G) ⊢ P ⊨ₜ (A →ₜ G) :=
  guar_weaken fun _ hG _ => hG

/-- A pure antecedent is decided outside the logic (classical). -/
theorem guar_imp {s : GF.I} [HasRank P s] (φ : Prop) :
    (P ⊨ₜ G) ⊢ iprop(⌜φ⌝ → P) ⊨ₜ (⌜φ⌝ₜ →ₜ G) := by
  by_cases hφ : φ
  · refine .trans ?_ (guar_imp_weaken ⌜φ⌝ₜ)
    iintro #HG
    iapply guar_mono (P := P) Rank.le_rfl $$ [] HG
    imodintro
    iintro HP
    iapply HP
    ipureintro
    exact hφ
  · refine .trans ?_ (guar_weaken (G := ⌜True⌝ₜ) fun _ _ h => absurd h hφ)
    exact affine.trans guar_true

/-- The guarantee of `P` at the rank `s` is one at any rank `t` above it; both instances are given,
as inside an instance whose context holds one of them. -/
theorem guar_mono_rank {s t : GF.I} (hs : HasRank P s) (ht : HasRank P t) (hst : s ≤ t) :
    @guar Expr State Event Val GF Idx _ _ _ _ _ _ _ P s hs G ⊢
      @guar Expr State Event Val GF Idx _ _ _ _ _ _ _ P t ht G := by
  unfold guar
  refine intuitionistically_mono ?_
  iterate 11 refine forall_mono fun _ => ?_
  exact wand_mono_right (recordAt_mono_rank hst)

end Rules

/-! ## The canonical trace property -/

section Canon

theorem guar_canon (Q : IProp GF) {s : GF.I} [HasRank Q s] :
    ⊢@{IProp GF} Q ⊨ₜ TrProp.canon (Expr := Expr) (State := State) Q := by
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed HQ
  ihave #R : ∀ G : {G : TrProp (EventCfg Expr State Event) // ⊢ Q ⊨ₜ G}, recordAt s G.1 n $$ [HQ]
  · iintro %G
    iapply guar_elim Q G.1 h n σ tp m i Ω W FW tc crashed $$ [] HQ
    iapply G.2
  have hrec : iprop(∀ G : {G : TrProp (EventCfg Expr State Event) // ⊢ Q ⊨ₜ G},
      recordAt s G.1 n) ⊢ record s (TrProp.canon Q) n :=
    (forall_mono fun _ => recordAt_elim).trans
      (record_forall (fun G : {G : TrProp (EventCfg Expr State Event) // ⊢ Q ⊨ₜ G} => G.1) n)
  iapply recordAt_intro HasRank.fits hrec
  iexact R

theorem TrProp.canon_le {Q : IProp GF} {s : GF.I} [HasRank Q s]
    {G : TrProp (EventCfg Expr State Event)} (h : ⊢ Q ⊨ₜ G) : TrProp.canon Q ⊆ G :=
  fun _ hτ => hτ ⟨G, h⟩

/-- `TrProp.canon Q` is the greatest lower bound of what `Q` validly guarantees: through it,
the rules are complete up to in-logic entailment. -/
theorem guar_canon_complete (Q : IProp GF) {s : GF.I} [HasRank Q s]
    (G : TrProp (EventCfg Expr State Event)) : (⊢ Q ⊨ₜ G) ↔ TrProp.canon Q ⊆ G :=
  ⟨TrProp.canon_le, fun h => (guar_canon Q).trans (guar_weaken h)⟩

end Canon

/-! ## State atoms

The atoms of temporal properties are facts about the current state and the events so far: an
iProp `P` determines `φ` when the state interpretation and `P` entail `φ` (`StateEventsFact`),
and then `P` guarantees `TrProp.stateEvents φ` (`guar_stateEventsFact`). `StateFact` and its
rules are the case of a fact about the state alone. A language provides the facts of its
assertions, e.g. `l ↦ v` for HeapLang (`Lantana.HeapLang.TemporalLaws`). An implication whose
antecedent is an atom is decided by the state where the guarantee is used
(`guar_imp_stateEvents`, `guar_imp_state`). -/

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
theorem guar_stateEvents (φ : State → List Event → ThreadPool Expr → Prop) (P : IProp GF)
    {s : GF.I} [HasRank P s] (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ⌜φ σ es tp⌝) :
    ⊢@{IProp GF} P ⊨ₜ TrProp.stateEvents φ := by
  iapply guar_intro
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

theorem guar_stateEventsFact (P : IProp GF) {s : GF.I} [HasRank P s]
    (φ : State → List Event → ThreadPool Expr → Prop) [StateEventsFact P φ] :
    ⊢@{IProp GF} P ⊨ₜ TrProp.stateEvents φ :=
  guar_stateEvents φ P StateEventsFact.stateEvents_fact

/-- The state atom is the case of `guar_stateEvents` that ignores the events. -/
theorem guar_state (φ : State → ThreadPool Expr → Prop) (P : IProp GF) {s : GF.I} [HasRank P s]
    (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ⌜φ σ tp⌝) :
    ⊢@{IProp GF} P ⊨ₜ TrProp.state φ :=
  guar_stateEvents (fun σ _ tp => φ σ tp) P hφ

theorem guar_stateFact (P : IProp GF) {s : GF.I} [HasRank P s] (φ : State → ThreadPool Expr → Prop)
    [StateFact P φ] : ⊢@{IProp GF} P ⊨ₜ TrProp.state φ :=
  guar_state φ P StateFact.state_fact

/-- An implication whose antecedent is the atom of `φ`, decided by the state where the guarantee
is used: where `φ` holds, `P` gives `Q` beside the state interpretation. -/
theorem guar_imp_stateEvents (φ : State → List Event → ThreadPool Expr → Prop)
    {G : TrProp (EventCfg Expr State Event)} (P Q : IProp GF) {r s : GF.I} [HasRank P s]
    [HasRank Q r] (hrs : r ≤ s)
    (hφ : ∀ σ es tp, φ σ es tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q) :
    (Q ⊨ₜ G) ⊢ P ⊨ₜ (TrProp.stateEvents φ →ₜ G) := by
  iintro #HG
  iapply guar_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, HP⟩
  by_cases hφn : φ σ (histEvents h) tp
  · iapply recordAt_mono_rank hrs
    iapply recordAt_mono (G := G) (G' := TrProp.stateEvents φ →ₜ G) (fun _ hG _ => hG)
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
    iapply histLb_recordAt hwf ?_ $$ HL
    intro τf hcfg hev hA
    change φ (τf n).cfg.2 (Trace.events ⟨n, τf⟩) (τf n).cfg.1 at hA
    rw [hcfg, hev] at hA
    exact absurd hA hφn

/-- An implication whose antecedent is the state atom of `φ`: where `φ` holds, `P` gives `Q` beside
the state interpretation. -/
theorem guar_imp_state (φ : State → ThreadPool Expr → Prop) {G : TrProp (EventCfg Expr State Event)}
    (P Q : IProp GF) {r s : GF.I} [HasRank P s] [HasRank Q r] (hrs : r ≤ s)
    (hφ : ∀ σ es tp, φ σ tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q) :
    (Q ⊨ₜ G) ⊢ P ⊨ₜ (TrProp.state φ →ₜ G) :=
  guar_imp_stateEvents (fun σ _ tp => φ σ tp) P Q hrs hφ

end State

/-! ## Big separating conjunctions

A big separating conjunction guarantees the guarded family of its elements' guarantees. -/

section BigOps

open Iris.Std LawfulPartialMap

theorem guar_bigSepL {A : Type _} {r : GF.I} (l : List A) (Φ : Nat → A → IProp GF)
    [∀ k x, HasRank (Φ k x) r] (G : Nat → A → TrProp (EventCfg Expr State Event)) :
    (∀ k x, Φ k x ⊨ₜ G k x) ⊢
      iprop([∗list] k ↦ x ∈ l, Φ k x) ⊨ₜ ∀ₜ k, ∀ₜ x, (⌜l[k]? = some x⌝ₜ →ₜ G k x) := by
  iintro #HG
  iapply guar_mono (P := iprop(∀ k x, ⌜l[k]? = some x⌝ → Φ k x)) Rank.le_rfl $$ []
  · imodintro
    iintro H %k %x %hk
    iapply BigSepL.bigSepL_lookup hk $$ H
  · iapply guar_forall
    iintro %k
    iapply guar_forall
    iintro %x
    iapply guar_imp
    iapply HG

theorem guar_bigSepM {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K] {r : GF.I} (m : M V)
    (Φ : K → V → IProp GF) [∀ k x, HasRank (Φ k x) r]
    (G : K → V → TrProp (EventCfg Expr State Event)) :
    (∀ k x, Φ k x ⊨ₜ G k x) ⊢
      iprop([∗map] k ↦ x ∈ m, Φ k x) ⊨ₜ ∀ₜ k, ∀ₜ x, (⌜get? m k = some x⌝ₜ →ₜ G k x) := by
  iintro #HG
  iapply guar_mono (P := iprop(∀ k x, ⌜get? m k = some x⌝ → Φ k x)) Rank.le_rfl $$ []
  · imodintro
    iintro H %k %x %hk
    iapply BigSepM.bigSepM_lookup hk $$ H
  · iapply guar_forall
    iintro %k
    iapply guar_forall
    iintro %x
    iapply guar_imp
    iapply HG

theorem guar_bigSepS {S A : Type _} [LawfulFiniteSet S A] {r : GF.I} (X : S) (Φ : A → IProp GF)
    [∀ x, HasRank (Φ x) r] (G : A → TrProp (EventCfg Expr State Event)) :
    (∀ x, Φ x ⊨ₜ G x) ⊢ iprop([∗set] x ∈ X, Φ x) ⊨ₜ ∀ₜ x, (⌜x ∈ X⌝ₜ →ₜ G x) := by
  iintro #HG
  iapply guar_mono (P := iprop(∀ x, ⌜x ∈ X⌝ → Φ x)) Rank.le_rfl $$ []
  · imodintro
    iintro H %x %hx
    iapply BigSepS.bigSepS_elem_of hx $$ H
  · iapply guar_forall
    iintro %x
    iapply guar_imp
    iapply HG

end BigOps

/-! ## Inference: `GuarOf` infers from the shape, `IntoGuar` checks against a target

Both classes carry the rank found for their proposition; an instance for a connective takes
the rank of its conclusion from the goal and its rank side conditions as `RankLe`. -/

/-- `a ≤ b` between ranks, found by instance search. -/
class RankLe {I : Type _} [Rank I] (a b : I) : Prop where
  le : a ≤ b

instance RankLe.refl {I : Type _} [Rank I] (a : I) : RankLe a a := ⟨Rank.le_rfl⟩

instance RankLe.zero_le {I : Type _} [Rank I] (a : I) : RankLe Rank.zero a := ⟨Rank.zero_le a⟩

instance RankLe.le_max_left {I : Type _} [Rank I] (a b c : I) [h : RankLe a b] :
    RankLe a (Rank.max b c) :=
  ⟨Rank.le_trans h.le (Rank.le_max_left b c)⟩

instance RankLe.le_max_right {I : Type _} [Rank I] (a b c : I) [h : RankLe a c] :
    RankLe a (Rank.max b c) :=
  ⟨Rank.le_trans h.le (Rank.le_max_right b c)⟩

instance RankLe.le_succ {I : Type _} [Rank I] (a b : I) [h : RankLe a b] :
    RankLe a (Rank.succ b) :=
  ⟨Rank.le_trans h.le (Rank.le_succ b)⟩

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

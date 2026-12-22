/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Ghost.Cells

/-! # The model history

An append-only list of events `(n, Ω)` (position in the trace, obligation map), the cell
`ModelIn.history` of the model (`Lantana/Model/Ghost/Cells.lean`), owned authoritatively by the
model interpretation, so that users can take persistent snapshots `eventObl i e k o` ("at event
`i`, obligation `k` was `o`") and compare snapshots across time through the order
`Obligations.le`. Every model round appends an event (`modelHistoryInterp_step`); the trace layer
reads the snapshots. The initial authority of the history, one event, gives the interpretation
(`modelHistoryInterp_init`). They have the rank zero. See `docs/model.md`, §5.

## Main statements
`MHist.auth_append`, `MHist.event_compare`, `modelHistoryInterp_step`,
`eventObl_modelHistoryInterp_lookup`, `modelHistoryInterp_init` -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

/-- Events are ordered by index and by `Obligations.le`. -/
def EventLe (e₁ e₂ : MEvent) : Prop := e₁.1 ≤ e₂.1 ∧ Obligations.le e₁.2 e₂.2

theorem eventLe_refl (e : MEvent) : EventLe e e := ⟨Nat.le_refl _, Obligations.le_refl _⟩

theorem eventLe_trans {e₁ e₂ e₃ : MEvent} (h₁₂ : EventLe e₁ e₂) (h₂₃ : EventLe e₂ e₃) :
    EventLe e₁ e₃ :=
  ⟨Nat.le_trans h₁₂.1 h₂₃.1, Obligations.le_trans h₁₂.2 h₂₃.2⟩

/-- A well-formed history: consecutive events are ordered. -/
def ModelHistoryWf (h : List MEvent) : Prop :=
  ∀ i e₁ e₂, h[i]? = some e₁ → h[i + 1]? = some e₂ → EventLe e₁ e₂

namespace ModelHistoryWf

theorem lookup_add {h : List MEvent} (wf : ModelHistoryWf h) {i : Nat} {e₁ : MEvent}
    (hi : h[i]? = some e₁) : ∀ d e₂, h[i + d]? = some e₂ → EventLe e₁ e₂ := by
  intro d
  induction d with
  | zero => intro e₂ hj; rw [Nat.add_zero, hi] at hj; cases hj; exact eventLe_refl _
  | succ d ih =>
    intro e₂ hj
    have hlt : i + d < h.length := by have := List.lt_length_of_getElem? hj; omega
    exact eventLe_trans (ih _ (List.getElem?_eq_getElem hlt))
      (wf _ _ _ (List.getElem?_eq_getElem hlt) hj)

theorem lookup {h : List MEvent} (wf : ModelHistoryWf h) {i j : Nat} {e₁ e₂ : MEvent}
    (hi : h[i]? = some e₁) (hj : h[j]? = some e₂) (hij : i ≤ j) : EventLe e₁ e₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact wf.lookup_add hi d e₂ hj

theorem nil : ModelHistoryWf [] := fun _ _ _ h => by simp at h

theorem singleton (e : MEvent) : ModelHistoryWf [e] := fun _ _ _ _ h₂ => by simp at h₂

theorem of_isPrefix {h h' : List MEvent} (wf : ModelHistoryWf h) (hp : h' <+: h) :
    ModelHistoryWf h' := fun i e₁ e₂ h₁ h₂ =>
  wf i e₁ e₂ (hp.getElem?_eq_some h₁) (hp.getElem?_eq_some h₂)

theorem append_one {h : List MEvent} (wf : ModelHistoryWf h) {e : MEvent}
    (hlast : ∀ e', h.getLast? = some e' → EventLe e' e) : ModelHistoryWf (h ++ [e]) := by
  intro i e₁ e₂ h₁ h₂
  have hlt₂ := List.lt_length_of_getElem? h₂
  rw [List.length_append, List.length_singleton] at hlt₂
  rcases Nat.lt_or_ge (i + 1) h.length with hlt | hge
  · rw [List.getElem?_append_left (by omega)] at h₁ h₂
    exact wf i e₁ e₂ h₁ h₂
  · have hi : i + 1 = h.length := by omega
    rw [List.getElem?_append_right (by omega), hi, Nat.sub_self] at h₂
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h₂
    subst h₂
    rw [List.getElem?_append_left (by omega)] at h₁
    apply hlast
    rw [List.getLast?_eq_getElem?, ← hi, Nat.add_sub_cancel]
    exact h₁

end ModelHistoryWf

namespace MHist

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B]

/-- The authoritative, well-formed model history. -/
def auth (h : List MEvent) : iProp B GF :=
  iprop(⌜ModelHistoryWf h⌝ ∗ monoListAuthAt ModelIn.history (.own 1) h)

instance auth_hasRank (h : List MEvent) : HasRank (auth h : iProp B GF) Rank.zero := by
  unfold auth; infer_instance

/-- A persistent snapshot: event `e` is the `i`-th of the history. -/
def event (i : Nat) (e : MEvent) : iProp B GF :=
  iprop(∃ h : List MEvent, ⌜h.length = i + 1 ∧ h.getLast? = some e ∧ ModelHistoryWf h⌝ ∧
    monoListLbAt ModelIn.history h)

instance event_hasRank (i : Nat) (e : MEvent) : HasRank (event i e : iProp B GF) Rank.zero := by
  unfold event; infer_instance

instance event_persistent (i : Nat) (e : MEvent) : Persistent (event i e : iProp B GF) := by
  unfold event; infer_instance

theorem auth_wf (h : List MEvent) : auth h ⊢@{iProp B GF} ⌜ModelHistoryWf h⌝ := by
  unfold auth
  iintro ⟨%wf, -⟩
  ipureintro
  exact wf

theorem auth_append (h : List MEvent) (e : MEvent)
    (hlast : ∀ e', h.getLast? = some e' → EventLe e' e) :
    auth h ⊢@{iProp B GF} |==> auth (h ++ [e]) := by
  unfold auth
  iintro ⟨%wf, H⟩
  imod monoListAt_auth_update_app [e] $$ H with ⟨$, -⟩
  ipureintro
  exact wf.append_one hlast

theorem auth_event {h : List MEvent} {i : Nat} {e : MEvent} (hi : h[i]? = some e) :
    auth h ⊢@{iProp B GF} event i e := by
  unfold auth event
  iintro ⟨%wf, H⟩
  iexists h.take (i + 1)
  isplit
  · ipureintro
    refine ⟨?_, List.getLast?_take_succ_of_getElem? hi, wf.of_isPrefix (List.take_prefix _ _)⟩
    have := List.lt_length_of_getElem? hi
    rw [List.length_take]
    omega
  · iapply monoListAt_lb_le (List.take_prefix _ _)
    iapply monoListAt_lb_get $$ H

private theorem event_lookup_auth_own (h : List MEvent) (i : Nat) (e : MEvent) :
    monoListAuthAt ModelIn.history (.own 1) h ⊢@{iProp B GF}
      event i e -∗ ⌜h[i]? = some e⌝ := by
  unfold event
  iintro H ⟨%h', %⟨hlen, hlast, -⟩, E⟩
  icases monoListAt_auth_lb_valid $$ [$H $E] with %⟨-, hp⟩
  ipureintro
  exact hp.getElem?_eq_some (List.getLast?_eq_getElem?_of_length hlen hlast)

theorem event_lookup (h : List MEvent) (i : Nat) (e : MEvent) :
    auth h ⊢@{iProp B GF} event i e -∗ ⌜h[i]? = some e⌝ := by
  unfold auth
  iintro ⟨-, H⟩
  iapply event_lookup_auth_own $$ H

theorem event_compare {i j : Nat} (e₁ e₂ : MEvent) (hij : i ≤ j) :
    event i e₁ ⊢@{iProp B GF} event j e₂ -∗ ⌜EventLe e₁ e₂⌝ := by
  unfold event
  iintro ⟨%h₁, %⟨hlen₁, hlast₁, -⟩, E₁⟩ ⟨%h₂, %⟨hlen₂, hlast₂, wf₂⟩, E₂⟩
  icases monoListAt_lb_valid $$ [$E₁ $E₂] with %hp
  ipureintro
  have h₁e : h₁[i]? = some e₁ := List.getLast?_eq_getElem?_of_length hlen₁ hlast₁
  have h₂e : h₂[j]? = some e₂ := List.getLast?_eq_getElem?_of_length hlen₂ hlast₂
  have hp' : h₁ <+: h₂ := by
    rcases hp with hp | hp
    · exact hp
    · have := hp.length_le
      exact (hp.eq_of_length_le (by omega)) ▸ List.prefix_refl _
  exact wf₂.lookup (hp'.getElem?_eq_some h₁e) h₂e hij

end MHist

section Interp

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B]

/-- The model history interpretation: `h` has `i + 1` events ending with `(n, Ω)`. -/
def modelHistoryInterp (h : List MEvent) (i n : Nat) (Ω : Obligations) : iProp B GF :=
  iprop(⌜h.length = i + 1 ∧ h.getLast? = some (n, Ω)⌝ ∗ MHist.auth h)

instance modelHistoryInterp_hasRank (h : List MEvent) (i n : Nat) (Ω : Obligations) :
    HasRank (modelHistoryInterp h i n Ω : iProp B GF) Rank.zero := by
  unfold modelHistoryInterp; infer_instance

/-- At event `i` (which was `e`), obligation `k` was `o`. -/
def eventObl (i : Nat) (e : MEvent) (k : OblId) (o : Obligation) : iProp B GF :=
  iprop(MHist.event i e ∗ ⌜get? e.2 k = some o⌝)

instance eventObl_hasRank (i : Nat) (e : MEvent) (k : OblId) (o : Obligation) :
    HasRank (eventObl i e k o : iProp B GF) Rank.zero := by
  unfold eventObl; infer_instance

instance eventObl_persistent (i : Nat) (e : MEvent) (k : OblId) (o : Obligation) :
    Persistent (eventObl i e k o : iProp B GF) := by
  unfold eventObl; infer_instance

theorem modelHistoryInterp_wf (h : List MEvent) (i n : Nat) (Ω : Obligations) :
    modelHistoryInterp h i n Ω ⊢@{iProp B GF}
      ⌜h.length = i + 1 ∧ h.getLast? = some (n, Ω) ∧ ModelHistoryWf h⌝ := by
  unfold modelHistoryInterp MHist.auth
  iintro ⟨%⟨hlen, hlast⟩, %wf, -⟩
  ipureintro
  exact ⟨hlen, hlast, wf⟩

theorem modelHistoryInterp_lookup (h : List MEvent) (i n : Nat) (Ω : Obligations) :
    modelHistoryInterp h i n Ω ⊢@{iProp B GF} ⌜h[i]? = some (n, Ω)⌝ := by
  unfold modelHistoryInterp
  iintro ⟨%⟨hlen, hlast⟩, -⟩
  ipureintro
  exact List.getLast?_eq_getElem?_of_length hlen hlast

theorem modelHistoryInterp_step (h : List MEvent) (i : Nat) {n₁ n₂ : Nat} {Ω₁ Ω₂ : Obligations}
    (hn : n₁ ≤ n₂) (hΩ : Obligations.le Ω₁ Ω₂) :
    modelHistoryInterp h i n₁ Ω₁ ⊢@{iProp B GF}
      |==> modelHistoryInterp (h ++ [(n₂, Ω₂)]) (i + 1) n₂ Ω₂ := by
  unfold modelHistoryInterp
  iintro ⟨%⟨hlen, hlast⟩, Ha⟩
  have hlink : ∀ e', h.getLast? = some e' → EventLe e' (n₂, Ω₂) := by
    intro e' he'
    rw [hlast] at he'
    cases he'
    exact ⟨hn, hΩ⟩
  imod MHist.auth_append h (n₂, Ω₂) hlink $$ Ha with Ha
  iframe Ha
  ipureintro
  simp [hlen]

theorem modelHistoryInterp_eventObl_now (h : List MEvent) (i n : Nat) (Ω : Obligations) {k : OblId}
    {o : Obligation} (hk : get? Ω k = some o) :
    modelHistoryInterp h i n Ω ⊢@{iProp B GF} eventObl i (n, Ω) k o := by
  unfold modelHistoryInterp eventObl
  iintro ⟨%⟨hlen, hlast⟩, Ha⟩
  isplitl [Ha]
  · iapply MHist.auth_event (List.getLast?_eq_getElem?_of_length hlen hlast) $$ Ha
  · ipureintro
    exact hk

theorem modelHistoryInterp_eventObl_any (h : List MEvent) (i n : Nat) (Ω : Obligations) {j : Nat}
    {e : MEvent} {k : OblId} {o : Obligation} (hj : h[j]? = some e) (hk : get? e.2 k = some o) :
    modelHistoryInterp h i n Ω ⊢@{iProp B GF} eventObl j e k o := by
  unfold modelHistoryInterp eventObl
  iintro ⟨-, Ha⟩
  isplitl [Ha]
  · iapply MHist.auth_event hj $$ Ha
  · ipureintro
    exact hk

theorem eventObl_modelHistoryInterp_lookup (h : List MEvent) (i n : Nat) (Ω : Obligations) (j : Nat)
    (e : MEvent) (k : OblId) (o : Obligation) :
    modelHistoryInterp h i n Ω ∗ eventObl j e k o ⊢@{iProp B GF}
      ⌜h[j]? = some e ∧ get? e.2 k = some o ∧ j ≤ i ∧ e.1 ≤ n ∧ Obligations.le e.2 Ω⌝ := by
  unfold modelHistoryInterp eventObl MHist.auth
  iintro ⟨⟨%⟨hlen, hlast⟩, %wf, Ha⟩, ⟨He, %hk⟩⟩
  icases MHist.event_lookup_auth_own h j e $$ Ha He with %hj
  ipureintro
  have hji : j ≤ i := by have := List.lt_length_of_getElem? hj; omega
  have hle := wf.lookup hj (List.getLast?_eq_getElem?_of_length hlen hlast) hji
  exact ⟨hj, hk, hji, hle.1, hle.2⟩

theorem eventObl_compare {i j : Nat} (e₁ e₂ : MEvent) (k : OblId) (o₁ o₂ : Obligation)
    (hij : i ≤ j) :
    eventObl i e₁ k o₁ ∗ eventObl j e₂ k o₂ ⊢@{iProp B GF}
      ⌜e₁.1 ≤ e₂.1 ∧ Obligations.le e₁.2 e₂.2 ∧ Obligation.le o₁ o₂⌝ := by
  unfold eventObl
  iintro ⟨⟨E₁, %h₁⟩, ⟨E₂, %h₂⟩⟩
  icases MHist.event_compare e₁ e₂ hij $$ E₁ E₂ with %⟨hn, hΩ⟩
  ipureintro
  exact ⟨hn, hΩ, hΩ.2 k o₁ o₂ h₁ h₂⟩

/-- The whole authority of a history of one event, which the initial element of the model gives
(`ownBaseIn_modelInit`), is the interpretation at that event. -/
theorem modelHistoryInterp_init (n : Nat) (Ω : Obligations) :
    monoListAuthAt ModelIn.history (.own 1) [((n, Ω) : MEvent)] ⊢@{iProp B GF}
      modelHistoryInterp [(n, Ω)] 0 n Ω := by
  unfold modelHistoryInterp MHist.auth
  iintro Ha
  iframe Ha
  ipureintro
  exact ⟨⟨rfl, rfl⟩, ModelHistoryWf.singleton _⟩

end Interp

end Lantana.Model

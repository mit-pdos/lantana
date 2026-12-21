/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.ProofMode
public import Lantana.Prelude.List
public import Lantana.ProgramLogic.TraceCells
public import Lantana.ProgramLogic.WeakestPre.Program

/-! # The history of configurations and the history interpretation

The history of configurations is the cell `TraceIn.history` of the trace layer
(`Lantana/ProgramLogic/TraceCells.lean`): an append-only list whose entries are a configuration
with the events of the step into it, with persistent snapshots of an entry (`histEvent`) and of a
prefix (`histLb`). The history interpretation `historyInterp` holds the authority over the history
and the state interpretation of the program (`LProgramG`) after the events of the history; the
program logic threads it between steps. The whole authority of a history of one entry, which the
initial element of the trace cells gives, with the state interpretation before any event, is the
history interpretation at that entry (`historyInterp_init`). The authority and the snapshots
have the rank zero. See `docs/program-logic.md`, §2.

## Main statements
`histAuth_append`, `histAuth_event`, `histEvent_lookup`, `historyInterp_step`,
`historyInterp_histEvent_now`, `historyInterp_histEvent_lookup`, `historyInterp_init` -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.ProofMode NoStepIndex

/-- The events of a history: those of the steps into its entries, the first entry apart. -/
def histEvents {Expr State Event : Type} (h : List (HistEntry Expr State Event)) : List Event :=
  h.tail.flatMap (·.2.2)

/-- A history of one entry has no events. -/
@[simp] theorem histEvents_singleton {Expr State Event : Type} (st : HistEntry Expr State Event) :
    histEvents [st] = [] := rfl

/-- An entry appended to a history adds the events of its step. -/
theorem histEvents_append_singleton {Expr State Event : Type}
    {h : List (HistEntry Expr State Event)} (hne : h ≠ []) (st : HistEntry Expr State Event) :
    histEvents (h ++ [st]) = histEvents h ++ st.2.2 := by
  cases h with
  | nil => exact absurd rfl hne
  | cons _ t => simp [histEvents]

section
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {Expr State Event : Type} [TraceIn Expr State Event B]

/-! ## The history -/

/-- The authoritative history. -/
def histAuth (h : List (HistEntry Expr State Event)) : iProp B GF :=
  monoListAuthAt TraceIn.history (.own 1) h

/-- The authority has the rank zero. -/
instance histAuth_hasRank (h : List (HistEntry Expr State Event)) :
    HasRank (histAuth h : iProp B GF) Rank.zero := by
  unfold histAuth; infer_instance

/-- A persistent snapshot: the history has entry `st` at position `n`. -/
def histEvent (n : Nat) (st : HistEntry Expr State Event) : iProp B GF :=
  monoListIdxAt TraceIn.history n st

/-- A snapshot of an entry has the rank zero. -/
instance histEvent_hasRank (n : Nat) (st : HistEntry Expr State Event) :
    HasRank (histEvent n st : iProp B GF) Rank.zero := by
  unfold histEvent; infer_instance

/-- A persistent snapshot: the history has the prefix `h`. -/
def histLb (h : List (HistEntry Expr State Event)) : iProp B GF :=
  monoListLbAt TraceIn.history h

/-- A snapshot of a prefix has the rank zero. -/
instance histLb_hasRank (h : List (HistEntry Expr State Event)) :
    HasRank (histLb h : iProp B GF) Rank.zero := by
  unfold histLb; infer_instance

/-- A snapshot of an entry is persistent. -/
instance histEvent_persistent (n : Nat) (st : HistEntry Expr State Event) :
    Persistent (histEvent n st : iProp B GF) := by
  unfold histEvent; infer_instance

/-- A snapshot of a prefix is persistent. -/
instance histLb_persistent (h : List (HistEntry Expr State Event)) :
    Persistent (histLb h : iProp B GF) := by
  unfold histLb; infer_instance

/-- The history grows by appending entries. -/
theorem histAuth_append (h₁ h₂ : List (HistEntry Expr State Event)) :
    histAuth h₁ ⊢@{iProp B GF} |==> histAuth (h₁ ++ h₂) := by
  unfold histAuth
  iintro H
  imod monoListAt_auth_update_app h₂ $$ H with ⟨$, -⟩

/-- The authority gives a snapshot of each of its entries. -/
theorem histAuth_event {h : List (HistEntry Expr State Event)} {n : Nat}
    {st : HistEntry Expr State Event} (hn : h[n]? = some st) :
    histAuth h ⊢@{iProp B GF} histEvent n st :=
  monoListAt_lb_get.trans (monoListAt_idx_get n hn)

/-- A snapshot of an entry is an entry of the authoritative history. -/
theorem histEvent_lookup (h : List (HistEntry Expr State Event)) (n : Nat)
    (st : HistEntry Expr State Event) :
    histAuth h ∗ histEvent n st ⊢@{iProp B GF} ⌜h[n]? = some st⌝ :=
  monoListAt_auth_idx_lookup

/-- The authority gives a snapshot of the whole history. -/
theorem histAuth_lb (h : List (HistEntry Expr State Event)) :
    histAuth h ⊢@{iProp B GF} histLb h :=
  monoListAt_lb_get

/-- A snapshot of a prefix is a prefix of the authoritative history. -/
theorem histAuth_lb_prefix (h h' : List (HistEntry Expr State Event)) :
    histAuth h ∗ histLb h' ⊢@{iProp B GF} ⌜h' <+: h⌝ :=
  monoListAt_auth_lb_valid.trans (pure_mono And.right)

/-! ## The history interpretation -/

variable {Val : Type} [LProgramG B GF Expr State Event Val]

/-- The history interpretation: the history `h` has `n + 1` entries ending with the current
configuration, with the authoritative history and the state interpretation after the events of
the history. -/
def historyInterp (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) : iProp B GF :=
  iprop(⌜h.length = n + 1 ∧ ∃ es, h.getLast? = some (σ, tp, es)⌝ ∗ histAuth h ∗
    stateInterp σ (histEvents h) tp)

/-- The history interpretation has `n + 1` entries and ends with the current configuration. -/
theorem historyInterp_wf (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) :
    historyInterp h n σ tp ⊢@{iProp B GF}
      ⌜h.length = n + 1 ∧ ∃ es, h.getLast? = some (σ, tp, es)⌝ := by
  unfold historyInterp
  iintro ⟨%h, -, -⟩
  ipureintro
  exact h

/-- The entry `n` of the history interpretation is the current configuration. -/
theorem historyInterp_lookup (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) :
    historyInterp h n σ tp ⊢@{iProp B GF} ⌜∃ es, h[n]? = some (σ, tp, es)⌝ := by
  unfold historyInterp
  iintro ⟨%⟨hlen, es, hlast⟩, -, -⟩
  ipureintro
  exact ⟨es, List.getLast?_eq_getElem?_of_length hlen hlast⟩

/-- A step from the configuration `(σ₁, tp₁)` to `(σ₂, tp₂)` with the events `es`: the state
interpretation is handed out, and given back after the step, the history grows by the entry of
the step. -/
theorem historyInterp_step (h : List (HistEntry Expr State Event)) (n : Nat)
    (σ₁ σ₂ : State) (tp₁ tp₂ : ThreadPool Expr) (es : List Event) :
    historyInterp h n σ₁ tp₁ ⊢@{iProp B GF} stateInterp σ₁ (histEvents h) tp₁ ∗
      (stateInterp σ₂ (histEvents h ++ es) tp₂ ==∗
        historyInterp (h ++ [(σ₂, tp₂, es)]) (n + 1) σ₂ tp₂) := by
  unfold historyInterp
  iintro ⟨%⟨hlen, -⟩, Ha, $⟩ Hs
  have hne : h ≠ [] := fun he => by simp [he] at hlen
  imod histAuth_append h [(σ₂, tp₂, es)] $$ Ha with Ha
  rw [histEvents_append_singleton hne]
  iframe Ha Hs
  ipureintro
  simp [hlen]

/-- The history interpretation gives a snapshot of the current entry. -/
theorem historyInterp_histEvent_now (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) :
    historyInterp h n σ tp ⊢@{iProp B GF} ∃ es : List Event, histEvent n (σ, tp, es) := by
  unfold historyInterp
  iintro ⟨%⟨hlen, es, hlast⟩, Ha, -⟩
  iexists es
  iapply histAuth_event (List.getLast?_eq_getElem?_of_length hlen hlast) $$ Ha

/-- A snapshot of an entry is an entry of the history interpretation. -/
theorem historyInterp_histEvent_lookup (h : List (HistEntry Expr State Event)) (n : Nat)
    (σ : State) (tp : ThreadPool Expr) (m : Nat) (st : HistEntry Expr State Event) :
    historyInterp h n σ tp ∗ histEvent m st ⊢@{iProp B GF} ⌜h[m]? = some st⌝ := by
  unfold historyInterp
  iintro ⟨⟨-, Ha, -⟩, He⟩
  iapply histEvent_lookup
  iframe

/-- The history interpretation gives a snapshot of the whole history. -/
theorem historyInterp_histLb (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) : historyInterp h n σ tp ⊢@{iProp B GF} histLb h := by
  unfold historyInterp
  iintro ⟨-, Ha, -⟩
  iapply histAuth_lb $$ Ha

/-- A snapshot of a prefix is a prefix of the history of the interpretation. -/
theorem historyInterp_histLb_prefix (h h' : List (HistEntry Expr State Event)) (n : Nat)
    (σ : State) (tp : ThreadPool Expr) :
    historyInterp h n σ tp ∗ histLb h' ⊢@{iProp B GF} ⌜h' <+: h⌝ := by
  unfold historyInterp
  iintro ⟨⟨-, Ha, -⟩, Hl⟩
  iapply histAuth_lb_prefix
  iframe

/-- The whole authority of a history of one entry, which the initial element of the trace cells
gives (`ownBaseIn_traceInit`), with the state interpretation before any event, is the history
interpretation at that entry, whose events `es` are given. -/
theorem historyInterp_init (σ : State) (tp : ThreadPool Expr) (es : List Event) :
    histAuth [(σ, tp, es)] ∗ stateInterp σ [] tp ⊢@{iProp B GF}
      historyInterp [(σ, tp, es)] 0 σ tp := by
  unfold historyInterp
  iintro ⟨Ha, Hs⟩
  rw [histEvents_singleton]
  iframe Ha Hs
  ipureintro
  simp

end

end Lantana

end

/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.IProp
public import Iris.BI
public import Lantana.BaseLogic.Ghost.Lib.MonoList
public import Iris.ProofMode
public import Lantana.ProgramLogic.Configuration
public import Lantana.Prelude.List

/-! # The history of configurations and the state interpretation

The history of configurations as ghost state (an append-only list, Iris-Lean's `MonoList`, with
persistent snapshots of an entry, `histEvent n st`, and of a prefix, `histLb h`), each entry with
the events of the step into it (`histEvents`), the state interpretation of a language, which
receives the events so far, and the history interpretation that the program logic threads
between steps, of rank zero when the state interpretation is (`StateInterpRank`).
See `docs/program-logic.md`, §2.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex


/-- A history entry: a state, a thread pool and the events of the step into it. -/
abbrev HistEntry (Expr State Event : Type) := State × ThreadPool Expr × List Event

/-- The events of a history: those of the steps into its entries, the first entry apart. -/
def histEvents {Expr State Event : Type} (h : List (HistEntry Expr State Event)) : List Event :=
  h.tail.flatMap (·.2.2)

@[simp] theorem histEvents_singleton {Expr State Event : Type} (st : HistEntry Expr State Event) :
    histEvents [st] = [] := rfl

theorem histEvents_append_singleton {Expr State Event : Type}
    {h : List (HistEntry Expr State Event)} (hne : h ≠ []) (st : HistEntry Expr State Event) :
    histEvents (h ++ [st]) = histEvents h ++ st.2.2 := by
  cases h with
  | nil => exact absurd rfl hne
  | cons _ t => simp [histEvents]

/-- The ghost state of the history: a monotone list of history entries. -/
class HistGS (Expr State Event : Type) (GF : WorldSig) where
  [elemG : MonoListG GF.G (HistEntry Expr State Event)]
  /-- The ghost name of the history. -/
  name : GName

attribute [reducible, instance] HistGS.elemG

/-- The ghost name of the history, with the language and the world explicit. -/
abbrev histName (Expr State Event : Type) (GF : WorldSig)
    [HistGS Expr State Event GF] : GName :=
  HistGS.name (Expr := Expr) (State := State) (Event := Event) (GF := GF)

/-- The state interpretation of a language: a predicate on the state, the events so far and the
thread pool, held between steps. -/
class StateInterp (Expr State : Type) (Event : outParam Type) (GF : WorldSig) where
  /-- The interpretation of the state `σ` after the events `es`, with thread pool `tp`. -/
  stateInterp : State → List Event → ThreadPool Expr → IProp GF

export StateInterp (stateInterp)

section
variable {Expr State Event : Type} {GF : WorldSig} [HistGS Expr State Event GF]

open MonoList

/-- The authoritative history. -/
def histAuth (h : List (HistEntry Expr State Event)) : IProp GF :=
  histName Expr State Event GF ↪●ML h

/-- A persistent snapshot: the history has entry `st` at position `n`. -/
def histEvent (n : Nat) (st : HistEntry Expr State Event) : IProp GF :=
  histName Expr State Event GF ↪◯ML[n] st

/-- A persistent snapshot: the history has the prefix `h`. -/
def histLb (h : List (HistEntry Expr State Event)) : IProp GF :=
  histName Expr State Event GF ↪◯ML h

instance histAuth_hasRank (h : List (HistEntry Expr State Event)) :
    HasRank (histAuth (GF := GF) h) Rank.zero := by
  unfold histAuth; infer_instance

instance histEvent_persistent (n : Nat) (st : HistEntry Expr State Event) :
    Persistent (histEvent (GF := GF) n st) := by
  unfold histEvent; infer_instance

instance histEvent_hasRank (n : Nat) (st : HistEntry Expr State Event) :
    HasRank (histEvent (GF := GF) n st) Rank.zero := by
  unfold histEvent; infer_instance

instance histLb_persistent (h : List (HistEntry Expr State Event)) :
    Persistent (histLb (GF := GF) h) := by
  unfold histLb; infer_instance

instance histLb_hasRank (h : List (HistEntry Expr State Event)) :
    HasRank (histLb (GF := GF) h) Rank.zero := by
  unfold histLb; infer_instance

theorem histAuth_append (h₁ h₂ : List (HistEntry Expr State Event)) :
    histAuth (GF := GF) h₁ ⊢ |==> histAuth (h₁ ++ h₂) := by
  unfold histAuth
  iintro H
  imod auth_own_update_app _ h₂ $$ H with ⟨$, -⟩

theorem histAuth_event {h : List (HistEntry Expr State Event)} {n : Nat}
    {st : HistEntry Expr State Event} (hn : h[n]? = some st) :
    histAuth (GF := GF) h ⊢ histEvent n st := by
  unfold histAuth histEvent
  iintro H
  iapply idx_own_get _ n st hn
  iapply lb_own_get $$ H

theorem histEvent_lookup (h : List (HistEntry Expr State Event)) (n : Nat)
    (st : HistEntry Expr State Event) :
    histAuth (GF := GF) h ∗ histEvent n st ⊢ ⌜h[n]? = some st⌝ := by
  unfold histAuth histEvent
  iintro ⟨H, E⟩
  iapply auth_idx_lookup $$ H E

/-- The authoritative history has a snapshot of itself. -/
theorem histAuth_lb (h : List (HistEntry Expr State Event)) :
    histAuth (GF := GF) h ⊢ histLb h := by
  unfold histAuth histLb
  iintro H
  iapply lb_own_get $$ H

/-- A snapshot of the history is a prefix of the authoritative history. -/
theorem histAuth_lb_prefix (h h' : List (HistEntry Expr State Event)) :
    histAuth (GF := GF) h ∗ histLb h' ⊢ ⌜h' <+: h⌝ := by
  unfold histAuth histLb
  iintro ⟨Ha, Hl⟩
  icases auth_lb_own_valid _ _ _ _ $$ Ha Hl with %⟨-, hpre⟩
  ipureintro
  exact hpre

variable [StateInterp Expr State Event GF]

/-- The history interpretation: the history `h` has `n + 1` entries ending with the current
configuration, with the authoritative history and the state interpretation after the events of
the history. -/
def historyInterp (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) : IProp GF :=
  iprop(⌜h.length = n + 1 ∧ ∃ es, h.getLast? = some (σ, tp, es)⌝ ∗ histAuth h ∗
    stateInterp σ (histEvents h) tp)

/-- The state interpretation has rank zero: it holds no invariant. -/
class StateInterpRank (Expr State Event : Type) (GF : WorldSig)
    [StateInterp Expr State Event GF] : Prop where
  rank : ∀ (σ : State) (es : List Event) (tp : ThreadPool Expr),
    HasRank (stateInterp (GF := GF) σ es tp) Rank.zero

attribute [instance] StateInterpRank.rank

instance historyInterp_hasRank [StateInterpRank Expr State Event GF]
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr) :
    HasRank (historyInterp (GF := GF) h n σ tp) Rank.zero := by
  unfold historyInterp; infer_instance

theorem historyInterp_wf (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) :
    historyInterp (GF := GF) h n σ tp ⊢
      ⌜h.length = n + 1 ∧ ∃ es, h.getLast? = some (σ, tp, es)⌝ := by
  unfold historyInterp
  iintro ⟨%h, -, -⟩
  ipureintro
  exact h

theorem historyInterp_lookup (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) :
    historyInterp (GF := GF) h n σ tp ⊢ ⌜∃ es, h[n]? = some (σ, tp, es)⌝ := by
  unfold historyInterp
  iintro ⟨%⟨hlen, es, hlast⟩, -, -⟩
  ipureintro
  exact ⟨es, List.getLast?_eq_getElem?_of_length hlen hlast⟩

/-- A step that emits the events `es` appends its entry to the history. -/
theorem historyInterp_step (h : List (HistEntry Expr State Event)) (n : Nat)
    (σ₁ σ₂ : State) (tp₁ tp₂ : ThreadPool Expr) (es : List Event) :
    historyInterp (GF := GF) h n σ₁ tp₁ ⊢ stateInterp σ₁ (histEvents h) tp₁ ∗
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

theorem historyInterp_histEvent_now (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) :
    historyInterp (GF := GF) h n σ tp ⊢ ∃ es : List Event, histEvent n (σ, tp, es) := by
  unfold historyInterp
  iintro ⟨%⟨hlen, es, hlast⟩, Ha, -⟩
  iexists es
  iapply histAuth_event (List.getLast?_eq_getElem?_of_length hlen hlast) $$ Ha

theorem historyInterp_histEvent_lookup (h : List (HistEntry Expr State Event)) (n : Nat)
    (σ : State) (tp : ThreadPool Expr) (m : Nat) (st : HistEntry Expr State Event) :
    historyInterp (GF := GF) h n σ tp ∗ histEvent m st ⊢ ⌜h[m]? = some st⌝ := by
  unfold historyInterp
  iintro ⟨⟨-, Ha, -⟩, He⟩
  iapply histEvent_lookup
  iframe

/-- The history interpretation has a snapshot of its history. -/
theorem historyInterp_histLb (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) : historyInterp (GF := GF) h n σ tp ⊢ histLb h := by
  unfold historyInterp
  iintro ⟨-, Ha, -⟩
  iapply histAuth_lb $$ Ha

/-- A snapshot of the history is a prefix of the history of the history interpretation. -/
theorem historyInterp_histLb_prefix (h h' : List (HistEntry Expr State Event)) (n : Nat)
    (σ : State) (tp : ThreadPool Expr) :
    historyInterp (GF := GF) h n σ tp ∗ histLb h' ⊢ ⌜h' <+: h⌝ := by
  unfold historyInterp
  iintro ⟨⟨-, Ha, -⟩, Hl⟩
  iapply histAuth_lb_prefix
  iframe

end

/-- The ghost state of the history at the name `γ`, over the world's camera. -/
@[reducible] def HistGS.ofName {Expr State Event : Type} {GF : WorldSig}
    [MonoListG GF.G (HistEntry Expr State Event)] (γ : GName) : HistGS Expr State Event GF where
  name := γ

/-- Allocating the history with its first entry, whose events `es` are given, at the name `γ`,
for every state interpretation (chosen after the allocation). -/
theorem historyInterp_init_names {Expr State Event : Type} {GF : WorldSig}
    [MonoListG GF.G (HistEntry Expr State Event)] (σ : State) (tp : ThreadPool Expr)
    (es : List Event) :
    ⊢@{IProp GF} |==> ∃ γ : GName,
      letI := HistGS.ofName (Expr := Expr) (State := State) (Event := Event) (GF := GF) γ
      iprop(∀ _ : StateInterp Expr State Event GF,
        stateInterp σ [] tp ==∗ historyInterp [(σ, tp, es)] 0 σ tp) := by
  iintro
  imod MonoList.own_alloc [(σ, tp, es)] with ⟨%γ, Ha, -⟩
  imodintro
  iexists γ
  iintro %_SI Hs
  imodintro
  unfold historyInterp histAuth
  simp only [histName, histEvents_singleton]
  iframe Ha Hs
  ipureintro
  simp

/-- Allocating the history with its first entry, whose events `es` are given (the state
interpretation is given). -/
theorem historyInterp_init {Expr State Event : Type} {GF : WorldSig}
    [MonoListG GF.G (HistEntry Expr State Event)] [StateInterp Expr State Event GF] (σ : State)
    (tp : ThreadPool Expr) (es : List Event) :
    ⊢@{IProp GF} |==> ∃ _ : HistGS Expr State Event GF,
      stateInterp σ [] tp ==∗ historyInterp [(σ, tp, es)] 0 σ tp := by
  imod historyInterp_init_names (GF := GF) σ tp es with ⟨%γ, H⟩
  imodintro
  iexists HistGS.ofName γ
  iapply H

end Lantana

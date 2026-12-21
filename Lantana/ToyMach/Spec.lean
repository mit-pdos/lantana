/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Lang
public import Lantana.ProgramLogic.StateAtom
public import Lantana.Temporal.LeadsTo

/-! # ToyMach: the trace properties

What the toy's theorem says about its runs, over the language and the trace definitions only: no
thread is stuck, the events so far are well formed, the primary does not hold the reservation
while the power is on, the secondary of a generation eventually halts or the power is off, and
every byte an era has sent is eventually emitted or the power is off.  The events so far are read
as a list of eras (`eraBytes_iff`), and the bytes of the open era are `openBytes`.  The runs start
from `initState` with `initPool`.
See `docs/toymach.md`, §4. -/

@[expose] public section

namespace Lantana.ToyMach

open scoped Lantana.TrProp

/-! ## The events so far -/

/-- `EraBytes es g none`: the events `es` are `g` closed eras.  `EraBytes es g (some bs)`: they
are `g` closed eras followed by an open era that has emitted the bytes `bs`.  An era is
`powerOn`, bytes, `powerOff`, and the bytes of every era are a prefix of `1, 2`. -/
inductive EraBytes : List Event → Nat → Option (List Nat) → Prop where
  | nil : EraBytes [] 0 none
  | powerOn {es : List Event} {g : Nat} :
      EraBytes es g none → EraBytes (es ++ [.powerOn]) g (some [])
  | byteOut {es : List Event} {g : Nat} {bs : List Nat} (b : Nat) : bs ++ [b] <+: [1, 2] →
      EraBytes es g (some bs) → EraBytes (es ++ [.byteOut b]) g (some (bs ++ [b]))
  | powerOff {es : List Event} {g : Nat} {bs : List Nat} :
      EraBytes es g (some bs) → EraBytes (es ++ [.powerOff]) (g + 1) none

/-- One event's effect on the bytes emitted since the last power event: a byte is appended, a
power event starts afresh. -/
def openBytesStep (bs : List Nat) : Event → List Nat
  | .byteOut b => bs ++ [b]
  | .powerOn => []
  | .powerOff => []

/-- The bytes emitted since the last power event: in the open era, the bytes it has emitted. -/
def openBytes (es : List Event) : List Nat := es.foldl openBytesStep []

@[simp] theorem openBytes_nil : openBytes [] = [] := rfl

@[simp] theorem openBytes_append_byteOut (es : List Event) (b : Nat) :
    openBytes (es ++ [.byteOut b]) = openBytes es ++ [b] := by
  simp [openBytes, List.foldl_append, openBytesStep]

@[simp] theorem openBytes_append_powerOn (es : List Event) :
    openBytes (es ++ [.powerOn]) = [] := by
  simp [openBytes, List.foldl_append, openBytesStep]

@[simp] theorem openBytes_append_powerOff (es : List Event) :
    openBytes (es ++ [.powerOff]) = [] := by
  simp [openBytes, List.foldl_append, openBytesStep]

/-- The events so far are well formed: closed eras, then at most one open era, the bytes of every
era a prefix of `1, 2`. -/
def EventsWellFormed (es : List Event) : Prop := ∃ g o, EraBytes es g o

/-- The events of an open era that has emitted the bytes `bs`. -/
def openEra (bs : List Nat) : List Event := .powerOn :: bs.map .byteOut

/-- The events of a closed era with the bytes `bs`. -/
def closedEra (bs : List Nat) : List Event := openEra bs ++ [.powerOff]

/-- The events of the closed eras with the bytes `eras`, in order. -/
def closedEras (eras : List (List Nat)) : List Event := (eras.map closedEra).flatten

theorem closedEras_append_singleton (eras : List (List Nat)) (bs : List Nat) :
    closedEras (eras ++ [bs]) = closedEras eras ++ closedEra bs := by
  simp [closedEras]

theorem openEra_append_singleton (bs : List Nat) (b : Nat) :
    openEra (bs ++ [b]) = openEra bs ++ [.byteOut b] := by
  simp [openEra]

variable {es : List Event} {g g' : Nat} {o o' : Option (List Nat)} {bs : List Nat}

theorem EraBytes.cases_eq (h : EraBytes es g o) :
    (es = [] ∧ g = 0 ∧ o = none) ∨
      (∃ es₀, es = es₀ ++ [.powerOn] ∧ EraBytes es₀ g none ∧ o = some []) ∨
      (∃ es₀ b bs, es = es₀ ++ [.byteOut b] ∧ bs ++ [b] <+: [1, 2] ∧ EraBytes es₀ g (some bs) ∧
        o = some (bs ++ [b])) ∨
      (∃ es₀ g₀ bs, es = es₀ ++ [.powerOff] ∧ EraBytes es₀ g₀ (some bs) ∧ g = g₀ + 1 ∧
        o = none) := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl, rfl⟩
  | powerOn h => exact .inr (.inl ⟨_, rfl, h, rfl⟩)
  | byteOut b hb h => exact .inr (.inr (.inl ⟨_, b, _, rfl, hb, h, rfl⟩))
  | powerOff h => exact .inr (.inr (.inr ⟨_, _, _, rfl, h, rfl, rfl⟩))

theorem EraBytes.unique (h : EraBytes es g o) (h' : EraBytes es g' o') : g = g' ∧ o = o' := by
  induction h generalizing g' o' with
  | nil =>
    rcases h'.cases_eq with ⟨-, rfl, rfl⟩ | ⟨_, he, -⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, _, he, -⟩
    · exact ⟨rfl, rfl⟩
    all_goals simp at he
  | powerOn _ ih =>
    rcases h'.cases_eq with ⟨he, -⟩ | ⟨_, he, h₀, rfl⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, _, he, -⟩
    · simp at he
    · obtain ⟨rfl, -⟩ := List.append_singleton_inj.mp he
      exact ⟨(ih h₀).1, rfl⟩
    all_goals cases (List.append_singleton_inj.mp he).2
  | byteOut b _ _ ih =>
    rcases h'.cases_eq with ⟨he, -⟩ | ⟨_, he, -⟩ | ⟨_, _, _, he, -, h₀, rfl⟩ | ⟨_, _, _, he, -⟩
    · simp at he
    · cases (List.append_singleton_inj.mp he).2
    · obtain ⟨rfl, hb⟩ := List.append_singleton_inj.mp he
      cases hb
      obtain ⟨rfl, ho⟩ := ih h₀
      cases ho
      exact ⟨rfl, rfl⟩
    · cases (List.append_singleton_inj.mp he).2
  | powerOff _ ih =>
    rcases h'.cases_eq with ⟨he, -⟩ | ⟨_, he, -⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, _, he, h₀, rfl, rfl⟩
    · simp at he
    · cases (List.append_singleton_inj.mp he).2
    · cases (List.append_singleton_inj.mp he).2
    · obtain ⟨rfl, -⟩ := List.append_singleton_inj.mp he
      exact ⟨by rw [(ih h₀).1], rfl⟩

theorem EraBytes.append_openEra {bs : List Nat} (h : EraBytes es g none) (hbs : bs <+: [1, 2]) :
    EraBytes (es ++ openEra bs) g (some bs) := by
  induction bs using FromMathlib.List.reverseRec with
  | nil => exact .powerOn h
  | append_singleton bs b ih =>
    rw [openEra_append_singleton, ← List.append_assoc]
    exact .byteOut b hbs (ih ((List.prefix_append bs [b]).trans hbs))

theorem EraBytes.closedEras {eras : List (List Nat)} (h : ∀ bs ∈ eras, bs <+: [1, 2]) :
    EraBytes (closedEras eras) eras.length none := by
  induction eras using FromMathlib.List.reverseRec with
  | nil => exact .nil
  | append_singleton eras bs ih =>
    rw [closedEras_append_singleton, closedEra, ← List.append_assoc, List.length_append,
      List.length_singleton]
    exact .powerOff ((ih fun bs' hbs' => h bs' (List.mem_append_left _ hbs')).append_openEra
      (h bs (List.mem_append_right _ (List.mem_singleton_self _))))

theorem EraBytes.openBytes_eq (h : EraBytes es g (some bs)) : bs = openBytes es := by
  generalize ho : some bs = o at h
  induction h generalizing bs with
  | nil => cases ho
  | powerOn _ _ =>
    cases ho
    simp
  | byteOut b _ _ ih =>
    cases ho
    rw [openBytes_append_byteOut, ← ih rfl]
  | powerOff _ _ => cases ho

theorem EraBytes.pop {q sent : List Nat} (h : EraBytes es g (some bs)) (hq : bs ++ q = sent)
    (hs : sent <+: [1, 2]) : EraBytes (es ++ popEvents q) g (some (bs ++ q.take 1)) := by
  cases q with
  | nil => simpa [popEvents] using h
  | cons b q =>
    simp only [popEvents, List.take_succ_cons, List.take_zero]
    refine .byteOut b ?_ h
    rw [← hq] at hs
    exact (List.prefix_append_right_inj bs |>.mpr (List.prefix_cons_inj b |>.mpr
      List.nil_prefix)).trans hs

/-- `EraBytes` without the induction. -/
theorem eraBytes_iff : EraBytes es g o ↔ ∃ eras : List (List Nat), eras.length = g ∧
    (∀ bs ∈ eras, bs <+: [1, 2]) ∧
    match o with
    | none => es = closedEras eras
    | some bs => bs <+: [1, 2] ∧ es = closedEras eras ++ openEra bs := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], rfl, by simp, rfl⟩
    | powerOn _ ih =>
      obtain ⟨eras, hlen, hp, rfl⟩ := ih
      exact ⟨eras, hlen, hp, List.nil_prefix, rfl⟩
    | byteOut b hb _ ih =>
      obtain ⟨eras, hlen, hp, -, rfl⟩ := ih
      exact ⟨eras, hlen, hp, hb, by rw [openEra_append_singleton, List.append_assoc]⟩
    | @powerOff _ _ bs _ ih =>
      obtain ⟨eras, rfl, hp, hbs, rfl⟩ := ih
      refine ⟨eras ++ [bs], by simp, fun bs' hbs' => ?_, ?_⟩
      · rcases List.mem_append.mp hbs' with hbs' | hbs'
        · exact hp bs' hbs'
        · rw [List.mem_singleton.mp hbs']
          exact hbs
      · rw [closedEras_append_singleton, closedEra, List.append_assoc]
  · rintro ⟨eras, rfl, hp, he⟩
    cases o with
    | none =>
      rw [he]
      exact EraBytes.closedEras hp
    | some bs =>
      obtain ⟨hbs, rfl⟩ := he
      exact (EraBytes.closedEras hp).append_openEra hbs

/-- `EventsWellFormed` without the induction. -/
theorem eventsWellFormed_iff : EventsWellFormed es ↔ ∃ eras : List (List Nat),
    (∀ bs ∈ eras, bs <+: [1, 2]) ∧
      (es = closedEras eras ∨ ∃ bs, bs <+: [1, 2] ∧ es = closedEras eras ++ openEra bs) := by
  constructor
  · rintro ⟨g, o, h⟩
    obtain ⟨eras, -, hp, he⟩ := eraBytes_iff.mp h
    cases o with
    | none => exact ⟨eras, hp, .inl he⟩
    | some bs => exact ⟨eras, hp, .inr ⟨bs, he⟩⟩
  · rintro ⟨eras, hp, he | ⟨bs, hbs, he⟩⟩
    · exact ⟨eras.length, none, eraBytes_iff.mpr ⟨eras, rfl, hp, he⟩⟩
    · exact ⟨eras.length, some bs, eraBytes_iff.mpr ⟨eras, rfl, hp, hbs, he⟩⟩

/-! ## The properties -/

/-- Always, no thread of the pool is stuck. -/
def noStuck : TrProp (EventCfg Expr State Event) :=
  □ₜ TrProp.atomic fun c => c.cfg.NotStuck

/-- Always, the events so far are well formed. -/
def eventsWellFormed : TrProp (EventCfg Expr State Event) :=
  □ₜ TrProp.stateEvents fun _ es _ => EventsWellFormed es

/-- Always, while the power is on, the primary does not hold the reservation. -/
def resvSafe : TrProp (EventCfg Expr State Event) :=
  □ₜ TrProp.state fun σ _ => σ.pow = true → σ.m.resv ≠ some .primary

/-- The secondary of generation `g`, thread `3 * g + 2`, has halted. -/
def SecHalted (g : Nat) (tp : ThreadPool Expr) : Prop :=
  tp[3 * g + 2]? = some (Expr.hart g .secondary .halt)

/-- The power is off. -/
def powerOff : TrProp (EventCfg Expr State Event) := TrProp.state fun σ _ => σ.pow = false

/-- Whenever the power is on in generation `g`, eventually the secondary of generation `g` has
halted or the power is off; for every `g`. -/
def secHaltsLive : TrProp (EventCfg Expr State Event) := fun τ =>
  ∀ g, ((TrProp.state fun σ _ => σ.Live g) ⇝ₜ
    (TrProp.state (fun _ tp => SecHalted g tp) ∨ₜ powerOff)) τ

/-- Whenever era `g` is live and has sent more than `n` bytes (those it has emitted and those in
its queue), eventually it has emitted more than `n` bytes or the power is off; for every `g` and
`n`. -/
def bytesLive : TrProp (EventCfg Expr State Event) := fun τ =>
  ∀ g n, ((TrProp.stateEvents fun σ es _ =>
      σ.Live g ∧ n < (openBytes es).length + σ.m.queue.length)
    ⇝ₜ ((TrProp.stateEvents fun σ es _ => σ.Live g ∧ n < (openBytes es).length) ∨ₜ
      powerOff)) τ

/-! ## Where the power eventually stays on -/

/-- From some position on, the power is never off. -/
def powerStaysOn : TrProp (EventCfg Expr State Event) := ◇ₜ □ₜ ¬ₜ powerOff

/-- `secHaltsLive` without "or the power is off": whenever the power is on in generation `g`,
eventually the secondary of generation `g` has halted; for every `g`. -/
def secHaltsPlain : TrProp (EventCfg Expr State Event) :=
  ∀ₜ g, (TrProp.state fun σ _ => σ.Live g) ⇝ₜ TrProp.state fun _ tp => SecHalted g tp

/-- `bytesLive` without "or the power is off": whenever era `g` is live and has sent more than `n`
bytes, eventually it has emitted more than `n` bytes; for every `g` and `n`. -/
def bytesPlain : TrProp (EventCfg Expr State Event) :=
  ∀ₜ g n, (TrProp.stateEvents fun σ es _ =>
      σ.Live g ∧ n < (openBytes es).length + σ.m.queue.length)
    ⇝ₜ TrProp.stateEvents fun σ es _ => σ.Live g ∧ n < (openBytes es).length

/-! ## The initial configuration -/

/-- The initial state: the power off, generation `0`, the machine reset. -/
def initState : State := ⟨MState.reset, 0, false⟩

/-- The initial pool: the power thread alone. -/
def initPool : ThreadPool Expr := [.power]

end Lantana.ToyMach

/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Prog
public import Lantana.ToyMach.Step
public import Lantana.ProgramLogic.OwnedActions

/-! # ToyMach: the declared fairness assumptions

The toy declares three families of actions, each owned by a thread named by its position in the
pool (`Idx`, `Idx.owner`, `Idx.action`, `instOwnedActions`): stores become visible to a hart at
a load, a hart at a store progresses, the device at its loop head takes its pop arm.  The
assumptions that a thread attempts at its next step (`Attempts`) are those it owns and that are
enabled (`attempts_iff`), and a step grants only those (`grantsOnly_attempts_move`).  The moves
of each kind of step: a load (`loadMoves_move`), a store (`storeMoves_move`), a step of the
device from its loop head (`topMoves_move`); every other step grants nothing
(`ungranted_of_not_attempts`, `ungranted_of_crashed`, `ungranted_power`, `ungranted_hart`,
`ungranted_dev_pop`).  Where every action is strongly fair, the declared assumptions hold
(`hold_of_strongFair`).  The counts after a step, `fun f => c f + (mv f).grants`: unchanged at a
step that grants nothing (`counts_eq_of_grantsOnly_false`), `loadCounts` after a load
(`LoadMoves.counts_eq`), and `addGrant` of the assumption after a granted store or arm
(`StoreMoves.counts_eq_addGrant_of_not`, `TopMoves.counts_eq_addGrant_of`).
-/

@[expose] public section

namespace Lantana.ToyMach

open Iris.ProgramLogic (toVal Language PrimStep)
open Iris.ProgramLogic.PrimStep (primStep)
open Fairness.FairnessAssumption (CounterMove GrantsOnly counterMove_eq_reset_iff
  counterMove_eq_drop_iff counterMove_eq_stay_iff)

/-! ## The declaration -/

/-- The index of a declared fairness assumption, with the thread that owns it. -/
inductive Idx where
  /-- Store `t` becomes visible to the hart at `i`. -/
  | visible (i : ThreadId) (t : Nat)
  /-- The hart at `i` progresses past its store. -/
  | progress (i : ThreadId)
  /-- The device at `i` takes its pop arm. -/
  | arm (i : ThreadId)
  deriving DecidableEq

namespace Idx

/-- The thread that owns an assumption. -/
def owner : Idx → ThreadId
  | visible i _ => i
  | progress i => i
  | arm i => i

/-- The action of an assumption.  `visible i t` is enabled where the thread at `i` is a live hart
at a load and store `t` exists, and granted by a step of `i` that loads, after which the hart's
view is at or past `t`.  `progress i` is enabled where the thread at `i` is a live hart at a
store, and granted by a step of `i` at which the store is not blocked.  `arm i` is enabled where
the thread at `i` is the live device at its loop head, and granted by a step of `i` that takes
it to its pop arm. -/
def action : Idx → Fairness.Action (Cfg Expr State)
  | visible i t =>
    { enabled := fun c => ∃ gen h k, c.1[i]? = some (.hart gen h (.load k)) ∧ c.2.Live gen ∧
        t < c.2.m.stores.length
      grant := fun c c' => ThreadSystem.step i c c' ∧ ∃ gen h k v,
        c.1[i]? = some (.hart gen h (.load k)) ∧ c'.1[i]? = some (.hart gen h (k v)) ∧
          t ≤ c'.2.m.view h }
  | progress i =>
    { enabled := fun c => ∃ gen h v k, c.1[i]? = some (.hart gen h (.store v k)) ∧ c.2.Live gen
      grant := fun c c' => ThreadSystem.step i c c' ∧ ∃ gen h v k,
        c.1[i]? = some (.hart gen h (.store v k)) ∧ ¬ c.2.m.Blocked h }
  | arm i =>
    { enabled := fun c => ∃ gen, c.1[i]? = some (.dev gen .top) ∧ c.2.Live gen
      grant := fun c c' => ThreadSystem.step i c c' ∧ ∃ gen,
        c.1[i]? = some (.dev gen .top) ∧ c'.1[i]? = some (.dev gen .pop) }

/-- A grant of `progress i` from a configuration where it is enabled moves the hart past its
store. -/
theorem getElem?_ne_of_progress {i : ThreadId} {c c' : Cfg Expr State}
    (hen : (action (progress i)).enabled c) (hg : (action (progress i)).grant c c') :
    c.1[i]? ≠ c'.1[i]? := by
  obtain ⟨gen, h, v, k, h₁, hl⟩ := hen
  obtain ⟨⟨es, hs⟩, gen', h', v', k', h₁', hb⟩ := hg
  rw [h₁] at h₁'
  cases h₁'
  rcases hs with hs | ⟨-, ⟨e, he, hval, -⟩ | ⟨e, he, hst, -⟩⟩
  · cases hs with
    | step hi hp =>
      rw [h₁] at hi
      cases hi
      obtain ⟨-, rfl, m', μ', hh, rfl, -⟩ := (primStep_hart_iff_of_live hl).1 hp
      rcases HartStep.store_iff.1 hh with ⟨-, rfl, -⟩ | ⟨hb', -⟩
      · rw [h₁, List.getElem?_set_append h₁]
        intro he
        cases he
      · exact absurd hb' hb
  · rw [h₁] at he
    cases he
    cases hval
  · rw [h₁] at he
    cases he
    obtain ⟨-, hirr⟩ := hst
    obtain ⟨_, _, _, _, hs⟩ := reducible_hart_of_hartStep (gen := gen) (σ := c.2)
      (HartStep.store _ _ c.2.m hb)
    exact absurd hs (hirr _ _ _ _)

end Idx

/-- The toy's declaration: the three families, each action owned by its thread. -/
instance instOwnedActions : Fairness.OwnedActions Idx Expr State where
  owner := Idx.owner
  action := Idx.action
  ownGrant f := by cases f <;> exact fun h => h.1
  grant_changes f c c' hen hg := by
    cases f with
    | visible i t =>
      obtain ⟨-, gen, h, k, v, h₁, h₂, -⟩ := hg
      change c.1[i]? ≠ c'.1[i]?
      rw [h₁, h₂]
      intro he
      obtain ⟨-, -, hm⟩ := Expr.hart.inj (Option.some.inj he)
      exact (Prog.Below.load k v).ne hm.symm
    | progress i => exact Idx.getElem?_ne_of_progress hen hg
    | arm i =>
      obtain ⟨-, gen, h₁, h₂⟩ := hg
      change c.1[i]? ≠ c'.1[i]?
      rw [h₁, h₂]
      intro he
      cases he

/-- Where every action of the three families is strongly fair, the declared assumptions hold. -/
theorem hold_of_strongFair {τ : Trace (Cfg Expr State)}
    (hv : ∀ i t, (Idx.action (.visible i t)).strongFair τ)
    (hp : ∀ i, (Idx.action (.progress i)).strongFair τ)
    (ha : ∀ i, (Idx.action (.arm i)).strongFair τ) :
    Fairness.Assumptions.hold (Idx := Idx) τ :=
  Fairness.OwnedActions.hold_of_strongFair fun
    | .visible i t => hv i t
    | .progress i => hp i
    | .arm i => ha i

/-! ## The assumptions a thread attempts -/

/-- The assumptions that the thread at `i` attempts at its next step, running `e` in state `σ`:
the visibility of every existing store for a live hart at a load, the progress of a live hart at
a store, the arm of the live device at its loop head. -/
def Attempts (i : ThreadId) : Expr → State → Idx → Prop
  | .hart gen _ (.load _), σ, .visible j t => j = i ∧ σ.Live gen ∧ t < σ.m.stores.length
  | .hart gen _ (.store _ _), σ, .progress j => j = i ∧ σ.Live gen
  | .dev gen .top, σ, .arm j => j = i ∧ σ.Live gen
  | _, _, _ => False

variable {tp : ThreadPool Expr} {i : ThreadId} {gen : Nat} {h : HartId} {m : Prog}
  {e₁ e₂ : Expr} {σ₁ σ₂ : State} {es : List Event} {efs : List Expr} {f : Idx}

/-- The assumptions that a thread attempts are those it owns and that are enabled. -/
theorem attempts_iff (hi : tp[i]? = some e₁) :
    Attempts i e₁ σ₁ f ↔ f.owner = i ∧ f.action.enabled (tp, σ₁) := by
  constructor
  · intro ha
    rcases e₁ with _ | ⟨gen, h, _ | _ | _ | _ | _ | _ | _⟩ | ⟨gen, _ | _⟩ <;>
      rcases f with ⟨j, t⟩ | j | j <;> simp only [Attempts] at ha
    · obtain ⟨rfl, hl⟩ := ha
      exact ⟨rfl, _, _, _, _, hi, hl⟩
    · obtain ⟨rfl, hl, ht⟩ := ha
      exact ⟨rfl, _, _, _, hi, hl, ht⟩
    · obtain ⟨rfl, hl⟩ := ha
      exact ⟨rfl, _, hi, hl⟩
  · rintro ⟨hown, hen⟩
    rcases f with ⟨j, t⟩ | j | j <;> simp only [Idx.owner] at hown <;> subst hown
    · obtain ⟨gen, h, k, he, hl, ht⟩ := hen
      rw [hi] at he
      cases he
      exact ⟨rfl, hl, ht⟩
    · obtain ⟨gen, h, v, k, he, hl⟩ := hen
      rw [hi] at he
      cases he
      exact ⟨rfl, hl⟩
    · obtain ⟨gen, he, hl⟩ := hen
      rw [hi] at he
      cases he
      exact ⟨rfl, hl⟩

/-- A step of the thread at `i` grants only assumptions that it attempts. -/
theorem grantsOnly_attempts_move (hi : tp[i]? = some e₁) (σ₂ : State) (e₂ : Expr)
    (efs : List Expr) :
    GrantsOnly (Attempts i e₁ σ₁) (Fairness.Assumptions.move (tp, σ₁) (tp.set i e₂ ++ efs, σ₂)) :=
  (Fairness.OwnedActions.grantsOnly_move tp σ₁ σ₂ i e₂ efs).mono fun _ hf => (attempts_iff hi).2 hf

/-- A crashed thread attempts nothing. -/
theorem not_attempts_of_crashed (hc : Crash.crashed e₁ σ₁) (f : Idx) : ¬ Attempts i e₁ σ₁ f := by
  rcases e₁ with _ | ⟨gen, h, _ | _ | _ | _ | _ | _ | _⟩ | ⟨gen, _ | _⟩ <;>
    rcases f with ⟨j, t⟩ | j | j <;> simp only [Attempts, not_false_eq_true] <;>
    first | exact fun ha => hc ha.2.1 | exact fun ha => hc ha.2

/-! ## Steps that grant nothing -/

/-- A step of a thread that attempts nothing grants nothing. -/
theorem ungranted_of_not_attempts (hi : tp[i]? = some e₁) (ha : ∀ f, ¬ Attempts i e₁ σ₁ f)
    (σ₂ : State) (e₂ : Expr) (efs : List Expr) :
    Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) :=
  fun f hf => ha f (grantsOnly_attempts_move hi σ₂ e₂ efs f hf)

/-- A step of a crashed thread grants nothing. -/
theorem ungranted_of_crashed (hi : tp[i]? = some e₁) (hc : Crash.crashed e₁ σ₁) (σ₂ : State)
    (e₂ : Expr) (efs : List Expr) :
    Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) :=
  ungranted_of_not_attempts hi (not_attempts_of_crashed hc) σ₂ e₂ efs

/-- A step of the power thread grants nothing. -/
theorem ungranted_power (hi : tp[i]? = some .power) (σ₂ : State) (e₂ : Expr) (efs : List Expr) :
    Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) :=
  ungranted_of_crashed hi trivial σ₂ e₂ efs

/-- A step of a hart at an instruction other than a load or a store grants nothing. -/
theorem ungranted_hart (hi : tp[i]? = some (.hart gen h m)) (hl : ∀ k, m ≠ .load k)
    (hs : ∀ v k, m ≠ .store v k) (σ₂ : State) (e₂ : Expr) (efs : List Expr) :
    Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) := by
  refine ungranted_of_not_attempts hi (fun f => ?_) σ₂ e₂ efs
  rcases m with _ | _ | ⟨v, k⟩ | k | _ | _ | _ <;> rcases f with ⟨j, t⟩ | j | j <;>
    simp only [Attempts, not_false_eq_true]
  · exact absurd rfl (hs v k)
  · exact absurd rfl (hl k)

/-- A step of the device at its pop arm grants nothing. -/
theorem ungranted_dev_pop (hi : tp[i]? = some (.dev gen .pop)) (σ₂ : State) (e₂ : Expr)
    (efs : List Expr) :
    Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) := by
  refine ungranted_of_not_attempts hi (fun f => ?_) σ₂ e₂ efs
  rcases f with ⟨j, t⟩ | j | j <;> simp only [Attempts, not_false_eq_true]

/-- No step of a thread that never attempts anything is a granted attempt. -/
theorem neverGranted_of_not_attempts (ha : ∀ σ f, ¬ Attempts i e₁ σ f) :
    NeverGranted (Ectx := Unit) (Idx := Idx) i e₁ :=
  fun _ _ σ₁ _ e₂ σ₂ efs _ hi _ => ungranted_of_not_attempts hi (ha σ₁) σ₂ e₂ efs

/-! ## The moves of a load, a store and the device's loop head -/

/-- The moves at a load by the hart at `i` that reads store `t'`, with `n` stores: `visible i t`
is granted when `t < n` and `t ≤ t'`, refused when `t < n` and `t' < t`, and not attempted when
`n ≤ t`; nothing else is granted. -/
structure LoadMoves (i t' n : Nat) (mv : Idx → CounterMove) : Prop where
  visible_eq_reset : ∀ t, t < n → t ≤ t' → mv (.visible i t) = .reset
  visible_eq_drop : ∀ t, t < n → t' < t → mv (.visible i t) = .drop
  visible_eq_stay : ∀ t, n ≤ t → mv (.visible i t) = .stay
  grantsOnly : GrantsOnly (fun f => ∃ t, f = .visible i t) mv

/-- The moves at a store by the hart at `i`, blocked when `b`: `progress i` is granted when the
store is not blocked and refused when it is; nothing else is granted. -/
structure StoreMoves (i : ThreadId) (b : Prop) (mv : Idx → CounterMove) : Prop where
  progress_eq_reset : ¬ b → mv (.progress i) = .reset
  progress_eq_drop : b → mv (.progress i) = .drop
  grantsOnly : GrantsOnly (· = .progress i) mv

/-- The moves at a step of the device at `i` from its loop head, which takes the pop arm when
`p`: `arm i` is granted when it takes the arm and refused when it stays; nothing else is
granted. -/
structure TopMoves (i : ThreadId) (p : Prop) (mv : Idx → CounterMove) : Prop where
  arm_eq_reset : p → mv (.arm i) = .reset
  arm_eq_drop : ¬ p → mv (.arm i) = .drop
  grantsOnly : GrantsOnly (· = .arm i) mv

/-- The moves of a load by a live hart: the store it reads is its view after the step. -/
theorem loadMoves_move {k : Nat → Prog} (hi : tp[i]? = some (.hart gen h (.load k)))
    (hl : σ₁.Live gen) (hs : primStep (Expr.hart gen h (.load k), σ₁) es (e₂, σ₂, efs)) :
    LoadMoves i (σ₂.m.view h) σ₁.m.stores.length
      (Fairness.Assumptions.move (tp, σ₁) (tp.set i e₂ ++ efs, σ₂)) := by
  have hstep : ThreadSystem.step i (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) := ⟨es, .inl (.step hi hs)⟩
  have hen {t : Nat} (ht : t < σ₁.m.stores.length) :
      (Idx.action (.visible i t)).enabled (tp, σ₁) := ⟨gen, h, k, hi, hl, ht⟩
  obtain ⟨rfl, rfl, m', μ', hh, rfl, rfl⟩ := (primStep_hart_iff_of_live hl).1 hs
  obtain ⟨t', v, -, -, rfl, rfl⟩ := HartStep.load_iff.1 hh
  refine ⟨fun t ht hle => ?_, fun t ht hlt => ?_, fun t ht => ?_, ?_⟩
  · exact counterMove_eq_reset_iff.2
      ⟨⟨hstep, hen ht⟩, hstep, gen, h, k, v, hi, List.getElem?_set_append hi, hle⟩
  · refine counterMove_eq_drop_iff.2 ⟨⟨hstep, hen ht⟩, ?_⟩
    rintro ⟨-, gen', h', k', v', h₁, -, hle⟩
    rw [hi] at h₁
    cases h₁
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hle)
  · exact counterMove_eq_stay_iff.2 fun ⟨_, _, _, _, _, _, ht'⟩ => Nat.lt_irrefl _
      (Nat.lt_of_lt_of_le ht' ht)
  · refine (grantsOnly_attempts_move hi _ _ _).mono fun f hf => ?_
    rcases f with ⟨j, t⟩ | j | j <;> simp only [Attempts] at hf
    exact ⟨t, by rw [hf.1]⟩

/-- The moves of a store by a live hart. -/
theorem storeMoves_move {v : Nat} {k : Prog} (hi : tp[i]? = some (.hart gen h (.store v k)))
    (hl : σ₁.Live gen) (hs : primStep (Expr.hart gen h (.store v k), σ₁) es (e₂, σ₂, efs)) :
    StoreMoves i (σ₁.m.Blocked h)
      (Fairness.Assumptions.move (tp, σ₁) (tp.set i e₂ ++ efs, σ₂)) := by
  have hstep : ThreadSystem.step i (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) := ⟨es, .inl (.step hi hs)⟩
  have hen : (Idx.action (.progress i)).enabled (tp, σ₁) := ⟨gen, h, v, k, hi, hl⟩
  refine ⟨fun hb => counterMove_eq_reset_iff.2 ⟨⟨hstep, hen⟩, hstep, gen, h, v, k, hi, hb⟩,
    fun hb => counterMove_eq_drop_iff.2 ⟨⟨hstep, hen⟩, ?_⟩, ?_⟩
  · rintro ⟨-, gen', h', v', k', h₁, hb'⟩
    rw [hi] at h₁
    cases h₁
    exact hb' hb
  · refine (grantsOnly_attempts_move hi _ _ _).mono fun f hf => ?_
    rcases f with ⟨j, t⟩ | j | j <;> simp only [Attempts] at hf
    rw [hf.1]

/-- The moves of a step of the live device from its loop head. -/
theorem topMoves_move (hi : tp[i]? = some (.dev gen .top)) (hl : σ₁.Live gen)
    (hs : primStep (Expr.dev gen .top, σ₁) es (e₂, σ₂, efs)) :
    TopMoves i (e₂ = .dev gen .pop)
      (Fairness.Assumptions.move (tp, σ₁) (tp.set i e₂ ++ efs, σ₂)) := by
  have hstep : ThreadSystem.step i (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) := ⟨es, .inl (.step hi hs)⟩
  have hen : (Idx.action (.arm i)).enabled (tp, σ₁) := ⟨gen, hi, hl⟩
  have hset : (tp.set i e₂ ++ efs)[i]? = some e₂ := List.getElem?_set_append hi
  refine ⟨fun hp => counterMove_eq_reset_iff.2 ⟨⟨hstep, hen⟩, hstep, gen, hi, hp ▸ hset⟩,
    fun hp => counterMove_eq_drop_iff.2 ⟨⟨hstep, hen⟩, ?_⟩, ?_⟩
  · rintro ⟨-, gen', h₁, h₂⟩
    rw [hi] at h₁
    cases h₁
    rw [hset] at h₂
    exact hp (Option.some.inj h₂)
  · refine (grantsOnly_attempts_move hi _ _ _).mono fun f hf => ?_
    rcases f with ⟨j, t⟩ | j | j <;> simp only [Attempts] at hf
    rw [hf.1]

/-! ## The counts after a step -/

/-- The counts `c` with one more grant of `f`. -/
def addGrant (f : Idx) (c : Idx → Nat) : Idx → Nat :=
  fun f' => if f' = f then c f' + 1 else c f'

/-- The counts `c` after a load by the hart at `i` that reads store `t'`: one more grant of
`visible i t` for every `t ≤ t'`. -/
def loadCounts (i t' : Nat) (c : Idx → Nat) : Idx → Nat
  | .visible j t => if j = i ∧ t ≤ t' then c (.visible j t) + 1 else c (.visible j t)
  | .progress j => c (.progress j)
  | .arm j => c (.arm j)

variable {mv : Idx → CounterMove} {c : Idx → Nat}

/-- After a load that reads a store older than `t`, the count of `visible i t` is unchanged. -/
theorem loadCounts_visible_of_lt {t t' : Nat} (h : t' < t) :
    loadCounts i t' c (.visible i t) = c (.visible i t) := by
  simp only [loadCounts, true_and, Nat.not_le.mpr h, ite_false]

/-- After a load that reads store `t` or a later one, `visible i t` has one more grant. -/
theorem loadCounts_visible_of_le {t t' : Nat} (h : t ≤ t') :
    loadCounts i t' c (.visible i t) = c (.visible i t) + 1 := by
  simp only [loadCounts, true_and, h, ite_true]

theorem addGrant_self (f : Idx) : addGrant f c f = c f + 1 := by
  simp only [addGrant, ite_true]

theorem addGrant_of_ne {f f' : Idx} (h : f' ≠ f) : addGrant f c f' = c f' := by
  simp only [addGrant, h, ite_false]

/-- Moves that grant nothing leave the counts unchanged. -/
theorem counts_eq_of_grantsOnly_false (hmv : GrantsOnly (fun _ => False) mv) (c : Idx → Nat) :
    (fun f => c f + (mv f).grants) = c :=
  funext fun f => by rw [CounterMove.grants_of_ne_reset fun h => hmv f h, Nat.add_zero]

/-- Moves that grant `f` and nothing else add one grant of `f`. -/
theorem counts_eq_addGrant {f : Idx} (hmv : GrantsOnly (· = f) mv) (hf : mv f = .reset)
    (c : Idx → Nat) : (fun f' => c f' + (mv f').grants) = addGrant f c := by
  funext f'
  by_cases h : f' = f
  · subst h
    rw [hf, CounterMove.grants_reset, addGrant_self]
  · rw [CounterMove.grants_of_ne_reset fun h' => h (hmv f' h'), Nat.add_zero, addGrant_of_ne h]

/-- The counts after a load by the hart at `i` that reads store `t'`, an index of the stores. -/
theorem LoadMoves.counts_eq {t' n : Nat} (hmv : LoadMoves i t' n mv) (ht' : t' < n)
    (c : Idx → Nat) : (fun f => c f + (mv f).grants) = loadCounts i t' c := by
  funext f
  have hne (h : ¬ ∃ t, f = .visible i t) : (mv f).grants = 0 :=
    CounterMove.grants_of_ne_reset fun h' => h (hmv.grantsOnly f h')
  rcases f with ⟨j, t⟩ | j | j
  · simp only [loadCounts]
    by_cases hj : j = i
    · subst hj
      by_cases ht : t ≤ t'
      · rw [hmv.visible_eq_reset t (Nat.lt_of_le_of_lt ht ht') ht, CounterMove.grants_reset,
          ite_eq_left ⟨rfl, ht⟩]
      · rw [ite_eq_right fun h => ht h.2]
        by_cases hn : t < n
        · rw [hmv.visible_eq_drop t hn (Nat.lt_of_not_le ht), CounterMove.grants_drop,
            Nat.add_zero]
        · rw [hmv.visible_eq_stay t (Nat.le_of_not_lt hn), CounterMove.grants_stay, Nat.add_zero]
    · rw [ite_eq_right fun h => hj h.1, hne fun ⟨_, h⟩ => hj (Idx.visible.inj h).1,
        Nat.add_zero]
  · rw [hne fun ⟨_, h⟩ => Idx.noConfusion h]
    rfl
  · rw [hne fun ⟨_, h⟩ => Idx.noConfusion h]
    rfl

/-- The counts after a store that is not blocked: one more grant of `progress i`. -/
theorem StoreMoves.counts_eq_addGrant_of_not {b : Prop} (hmv : StoreMoves i b mv) (hb : ¬ b)
    (c : Idx → Nat) : (fun f => c f + (mv f).grants) = addGrant (.progress i) c :=
  counts_eq_addGrant hmv.grantsOnly (hmv.progress_eq_reset hb) c

/-- The counts after a blocked store: unchanged. -/
theorem StoreMoves.counts_eq_of {b : Prop} (hmv : StoreMoves i b mv) (hb : b) (c : Idx → Nat) :
    (fun f => c f + (mv f).grants) = c := by
  refine counts_eq_of_grantsOnly_false (fun f hf => ?_) c
  obtain rfl := hmv.grantsOnly f hf
  rw [hmv.progress_eq_drop hb] at hf
  cases hf

/-- The counts after the device takes its pop arm: one more grant of `arm i`. -/
theorem TopMoves.counts_eq_addGrant_of {p : Prop} (hmv : TopMoves i p mv) (hp : p) (c : Idx → Nat) :
    (fun f => c f + (mv f).grants) = addGrant (.arm i) c :=
  counts_eq_addGrant hmv.grantsOnly (hmv.arm_eq_reset hp) c

/-- The counts after the device stays at its loop head: unchanged. -/
theorem TopMoves.counts_eq_of_not {p : Prop} (hmv : TopMoves i p mv) (hp : ¬ p)
    (c : Idx → Nat) : (fun f => c f + (mv f).grants) = c := by
  refine counts_eq_of_grantsOnly_false (fun f hf => ?_) c
  obtain rfl := hmv.grantsOnly f hf
  rw [hmv.arm_eq_drop hp] at hf
  cases hf

end Lantana.ToyMach

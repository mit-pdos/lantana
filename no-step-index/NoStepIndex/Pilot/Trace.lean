/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Tower.Floor
public import NoStepIndex.Inv.Plain
public import NoStepIndex.Tower.Invariants

/-! # Runs, trace properties and the first-order ghost state of the trace layer

Traces `⟨n, τf⟩` and trace properties `TrProp C` (`now`, `always`, `until`), histories that match
a run (`HistTrace`), model states of obligations (`Obls`) and the facts of a step about them
(`OblStep`), registry entries (`RegEntry`: markers, `always` and `until` entries), and the
interface `TraceG` of the ghost state (history, registry, obligations, all of rank `Rank.zero`).
See `docs/trace-without-step-indexing.md`, §2 and §6. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode

universe u v

/-! ## Traces and trace properties -/

/-- A trace: a position on a run. -/
structure Trace (C : Type v) where
  pos : Nat
  run : Nat → C

/-- Trace properties. -/
abbrev TrProp (C : Type v) := Trace C → Prop

namespace TrProp

variable {C : Type v}

/-- The configuration at the position satisfies `φ`. -/
def now (φ : C → Prop) : TrProp C := fun t => φ (t.run t.pos)

/-- `G` holds at every later position. -/
def always (G : TrProp C) : TrProp C := fun t => ∀ k, G ⟨t.pos + k, t.run⟩

/-- `G₂` holds at some later position, and `G₁` at every position before it. -/
def «until» (G₁ G₂ : TrProp C) : TrProp C :=
  fun t => ∃ k, G₂ ⟨t.pos + k, t.run⟩ ∧ ∀ i < k, G₁ ⟨t.pos + i, t.run⟩

/-- Conjunction. -/
def and (G₁ G₂ : TrProp C) : TrProp C := fun t => G₁ t ∧ G₂ t

theorem until_iff {G₁ G₂ : TrProp C} {n : Nat} {τf : Nat → C} :
    «until» G₁ G₂ ⟨n, τf⟩ ↔ ∃ m, n ≤ m ∧ G₂ ⟨m, τf⟩ ∧ ∀ i, n ≤ i → i < m → G₁ ⟨i, τf⟩ := by
  refine ⟨fun ⟨k, h₂, h₁⟩ => ⟨n + k, by omega, h₂, fun i hi hik => ?_⟩,
    fun ⟨m, hm, h₂, h₁⟩ => ⟨m - n, ?_, fun i hi => h₁ (n + i) (by omega) (by omega)⟩⟩
  · have := h₁ (i - n) (by omega)
    rwa [show n + (i - n) = i by omega] at this
  · rwa [show n + (m - n) = m by omega]

theorem until_now {G₁ G₂ : TrProp C} {n : Nat} {τf : Nat → C} (h : G₂ ⟨n, τf⟩) :
    «until» G₁ G₂ ⟨n, τf⟩ :=
  ⟨0, h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

theorem until_next {G₁ G₂ : TrProp C} {n : Nat} {τf : Nat → C} (h₁ : G₁ ⟨n, τf⟩)
    (h : «until» G₁ G₂ ⟨n + 1, τf⟩) : «until» G₁ G₂ ⟨n, τf⟩ := by
  obtain ⟨k, hk₂, hk₁⟩ := h
  refine ⟨k + 1, by rwa [show n + (k + 1) = n + 1 + k by omega], fun i hi => ?_⟩
  cases i with
  | zero => exact h₁
  | succ i =>
    have := hk₁ i (by omega)
    rwa [show n + 1 + i = n + (i + 1) by omega] at this

end TrProp

/-! ## Histories -/

section History

variable {C : Type v}

/-- The history `h` is the prefix of the run `τf` of its length. -/
def HistTrace (h : List C) (τf : Nat → C) : Prop := ∀ i (hi : i < h.length), h[i] = τf i

theorem histTrace_singleton (τf : Nat → C) : HistTrace [τf 0] τf := by
  intro i hi
  simp only [List.length_singleton, Nat.lt_one_iff] at hi
  subst hi
  rfl

theorem HistTrace.snoc {h : List C} {τf : Nat → C} (hh : HistTrace h τf) :
    HistTrace (h ++ [τf h.length]) τf := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hil : i < h.length
  · rw [List.getElem_append_left hil]; exact hh i hil
  · have : i = h.length := by omega
    subst this
    simp

theorem HistTrace.of_prefix {h h' : List C} {τf : Nat → C} (hh : HistTrace h' τf)
    (hpre : h <+: h') : HistTrace h τf := by
  obtain ⟨t, rfl⟩ := hpre
  intro i hi
  have := hh i (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left hi] at this

theorem prefix_getElem? {α : Type _} {l₁ l₂ : List α} {i : Nat} {a : α} (h : l₁ <+: l₂)
    (hi : l₁[i]? = some a) : l₂[i]? = some a := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
  exact hi

end History

/-! ## Obligations -/

/-- The state of an allocated obligation: assigned with a measure, or discharged at a position. -/
inductive OblSt (W : Type v) where
  | assigned (w : W)
  | discharged (n : Nat)

/-- A model state: the state of every obligation (`none`: not allocated). -/
abbrev Obls (W : Type v) := Nat → Option (OblSt W)

section Obls

variable {W : Type v}

/-- The model state without obligations. -/
def Obls.empty : Obls W := fun _ => none

/-- The model state `Ω` with the obligation `k` set to `st`. -/
def Obls.set (Ω : Obls W) (k : Nat) (st : OblSt W) : Obls W :=
  fun k' => if k' = k then some st else Ω k'

@[simp] theorem Obls.set_self (Ω : Obls W) (k : Nat) (st : OblSt W) : Ω.set k st k = some st := by
  simp [Obls.set]

theorem Obls.set_of_ne {Ω : Obls W} {k k' : Nat} (st : OblSt W) (h : k' ≠ k) :
    Ω.set k st k' = Ω k' := by
  simp [Obls.set, h]

theorem Obls.set_set (Ω : Obls W) (k : Nat) (st st' : OblSt W) :
    (Ω.set k st).set k st' = Ω.set k st' := by
  funext k'
  by_cases h : k' = k <;> simp [Obls.set, h]

/-- The obligation `k` is not discharged in `Ω`. -/
def Undischarged (Ω : Obls W) (k : Nat) : Prop := ∀ n', Ω k ≠ some (.discharged n')

/-- Two states of an obligation of the same kind: both unallocated, both assigned (measures may
differ), or discharged at the same position. -/
def OblSt.SameKind : Option (OblSt W) → Option (OblSt W) → Prop
  | none, none => True
  | some (.assigned _), some (.assigned _) => True
  | some (.discharged n), some (.discharged n') => n = n'
  | _, _ => False

theorem OblSt.SameKind.rfl : ∀ {o : Option (OblSt W)}, OblSt.SameKind o o
  | none => trivial
  | some (.assigned _) => trivial
  | some (.discharged _) => (Eq.refl _)

/-- The well-founded order of the measures of obligations. -/
class MeasureOrder (W : Type v) where
  lt : W → W → Prop
  lt_wf : WellFounded lt

instance MeasureOrder.nat : MeasureOrder Nat := ⟨(· < ·), Nat.lt_wfRel.wf⟩

/-- The facts about the obligations across the step at `n`: after the step every discharge
happened at or before `n`, discharged obligations stay discharged, and an obligation assigned
before the step is discharged by it or has a smaller measure after it. -/
structure OblStep [MeasureOrder W] (n : Nat) (Ω Ω' : Obls W) : Prop where
  le : ∀ k n', Ω' k = some (.discharged n') → n' ≤ n
  stay : ∀ k n', Ω k = some (.discharged n') → Ω' k = some (.discharged n')
  drop : ∀ k w, Ω k = some (.assigned w) → (∃ n', Ω' k = some (.discharged n')) ∨
    ∃ w', Ω' k = some (.assigned w') ∧ MeasureOrder.lt w' w

theorem OblStep.undischarged [MeasureOrder W] {n : Nat} {Ω Ω' : Obls W} {k : Nat}
    (h : OblStep n Ω Ω') {w : W} (hk : Ω' k = some (.assigned w)) : Undischarged Ω k :=
  fun n' hn' => by rw [h.stay k n' hn'] at hk; cases hk

end Obls

/-! ## Registry entries -/

/-- An entry of the registry: a marker (one per check), an `always` entry with the rank `s` of its
content, the namespace of its invariant and its trace property, or an `until` entry with the rank
of its content, its namespace, its obligation and its two trace properties. -/
inductive RegEntry (I : Type u) (C : Type v) where
  | mark
  | always (s : I) (N : Name → Prop) (G : TrProp C)
  | «until» (s : I) (N : Name → Prop) (k : Nat) (G₁ G₂ : TrProp C)

section Entries

variable {I : Type u} {C : Type v}

/-- The registry is well formed: positions are non-decreasing along the list. -/
def RegWf (l : List (Nat × RegEntry I C)) : Prop :=
  ∀ (i j : Nat) (pi pj : Nat × RegEntry I C), i ≤ j → l[i]? = some pi → l[j]? = some pj →
    pi.1 ≤ pj.1

theorem regWf_nil : RegWf ([] : List (Nat × RegEntry I C)) := by
  intro _ _ _ _ _ hi
  simp at hi

theorem regWf_append {l : List (Nat × RegEntry I C)} {p : Nat} {e : RegEntry I C}
    (hwf : RegWf l) (hle : ∀ pe ∈ l, pe.1 ≤ p) : RegWf (l ++ [(p, e)]) := by
  intro i j pi pj hij hi hj
  by_cases hjl : j < l.length
  · rw [List.getElem?_append_left hjl] at hj
    rw [List.getElem?_append_left (Nat.lt_of_le_of_lt hij hjl)] at hi
    exact hwf i j pi pj hij hi hj
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hjl), List.getElem?_singleton] at hj
    split at hj
    · cases hj
      by_cases hil : i < l.length
      · rw [List.getElem?_append_left hil] at hi
        exact hle _ (List.mem_of_getElem? hi)
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hil), List.getElem?_singleton] at hi
        split at hi
        · cases hi
          exact Nat.le_refl _
        · cases hi
    · cases hj

/-- The marker argument: an entry of a well-formed extension of a prefix that ends with the
marker of `m` is in the prefix, or was registered at a position at least `m`. -/
theorem regWf_prefix_mark {l l' : List (Nat × RegEntry I C)} {j p m : Nat} {e : RegEntry I C}
    (hlast : l.getLast? = some (m, .mark)) (hpre : l <+: l') (hwf' : RegWf l')
    (hl' : l'[j]? = some (p, e)) : l[j]? = some (p, e) ∨ m ≤ p := by
  by_cases hj : j < l.length
  · left
    obtain ⟨x, hx⟩ : ∃ x, l[j]? = some x := ⟨l[j], List.getElem?_eq_getElem hj⟩
    rw [hx, ← hl', prefix_getElem? hpre hx]
  · right
    have hlen : l.length - 1 < l.length := by
      cases l with
      | nil => cases hlast
      | cons _ _ => simp
    rw [List.getLast?_eq_getElem?] at hlast
    exact hwf' _ j _ _ (by omega) (prefix_getElem? hpre hlast) hl'

end Entries

/-! ## The ghost state -/

/-- The world of the trace layer: the interpretation of the application labels (the decoder of
world satisfaction), the history `hist h` and its snapshots, the registry `regAuth l` and its
snapshots, and the obligations: the authority `oblAuth n Ω` of the model state `Ω` at position
`n`, two halves `assigned k` of the token of an assigned obligation, and the persistent snapshots
`dischargedAt k n'` (discharged at `n'`) and `assignedAt k n` (assigned at `n`, so discharged at
`n` or later). All the ghost state has rank `Rank.zero`. -/
class TraceG (I : Type u) [Rank I] (B : Type u) [UCMRA B] (U : Type u → Type u)
    (C : outParam (Type v)) (W : outParam (Type v)) where
  interp : (r : I) → U (Carrier B U r) → IProp I B U
  hist : List C → IProp I B U
  histLb : List C → IProp I B U
  regAuth : List (Nat × RegEntry I C) → IProp I B U
  regLb : List (Nat × RegEntry I C) → IProp I B U
  histLb_persistent (h : List C) : Persistent (histLb h)
  regLb_persistent (l : List (Nat × RegEntry I C)) : Persistent (regLb l)
  hist_lb (h : List C) : hist h ⊢ histLb h
  hist_lb_prefix (h h' : List C) : hist h ∗ histLb h' ⊢ ⌜h' <+: h⌝
  hist_snoc (h : List C) (c : C) : hist h ⊢ |==> hist (h ++ [c])
  regAuth_lb (l : List (Nat × RegEntry I C)) : regAuth l ⊢ regLb l
  regLb_agree (l l' : List (Nat × RegEntry I C)) : regLb l ∗ regLb l' ⊢ ⌜l <+: l' ∨ l' <+: l⌝
  regAuth_snoc (l : List (Nat × RegEntry I C)) (pe : Nat × RegEntry I C) :
    regAuth l ⊢ |==> regAuth (l ++ [pe])
  oblAuth : Nat → Obls W → IProp I B U
  assigned : Nat → IProp I B U
  dischargedAt : Nat → Nat → IProp I B U
  assignedAt : Nat → Nat → IProp I B U
  dischargedAt_persistent (k n : Nat) : Persistent (dischargedAt k n)
  assignedAt_persistent (k n : Nat) : Persistent (assignedAt k n)
  oblAuth_assigned (n : Nat) (Ω : Obls W) (k : Nat) :
    oblAuth n Ω ∗ assigned k ⊢ ⌜∃ w, Ω k = some (.assigned w)⌝
  oblAuth_dischargedAt (n : Nat) (Ω : Obls W) (k n' : Nat) :
    oblAuth n Ω ∗ dischargedAt k n' ⊢ ⌜Ω k = some (.discharged n')⌝
  oblAuth_assignedAt (n : Nat) (Ω : Obls W) (k m : Nat) :
    oblAuth n Ω ∗ assignedAt k m ⊢ ⌜∃ st, Ω k = some st ∧ ∀ n', st = .discharged n' → m ≤ n'⌝
  oblAuth_discharged_le (n : Nat) (Ω : Obls W) :
    oblAuth n Ω ⊢ ⌜∀ k n', Ω k = some (.discharged n') → n' ≤ n⌝
  assignedAt_intro (n : Nat) (Ω : Obls W) (k : Nat) (w : W) (h : Ω k = some (.assigned w)) :
    oblAuth n Ω ⊢ assignedAt k n
  oblAuth_discharge (n : Nat) (Ω : Obls W) (k : Nat) :
    oblAuth n Ω ∗ assigned k ∗ assigned k ⊢
      |==> (oblAuth n (Ω.set k (.discharged n)) ∗ dischargedAt k n)
  oblAuth_alloc (n : Nat) (Ω : Obls W) (k : Nat) (w : W) (h : Ω k = none) :
    oblAuth n Ω ⊢ |==> (oblAuth n (Ω.set k (.assigned w)) ∗ assigned k ∗ assigned k)
  oblAuth_update (n n' : Nat) (Ω Ω' : Obls W) (hn : n ≤ n')
    (h : ∀ k, OblSt.SameKind (Ω k) (Ω' k)) : oblAuth n Ω ⊢ |==> oblAuth n' Ω'
  fits_hist (h : List C) : Fits Rank.zero (hist h)
  fits_histLb (h : List C) : Fits Rank.zero (histLb h)
  fits_regAuth (l : List (Nat × RegEntry I C)) : Fits Rank.zero (regAuth l)
  fits_regLb (l : List (Nat × RegEntry I C)) : Fits Rank.zero (regLb l)
  fits_oblAuth (n : Nat) (Ω : Obls W) : Fits Rank.zero (oblAuth n Ω)
  fits_assigned (k : Nat) : Fits Rank.zero (assigned k)
  fits_dischargedAt (k n : Nat) : Fits Rank.zero (dischargedAt k n)
  fits_assignedAt (k n : Nat) : Fits Rank.zero (assignedAt k n)

/-- The runs the system is checked against (in Lantana: the fair runs of the program). -/
class RunSpec (C : Type v) where
  Run : (Nat → C) → Prop

attribute [instance] TraceG.histLb_persistent TraceG.regLb_persistent
  TraceG.dischargedAt_persistent TraceG.assignedAt_persistent

export TraceG (hist histLb regAuth regLb oblAuth assigned dischargedAt assignedAt)
export RunSpec (Run)

section Ghost

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u} {C : Type v}
  {W : Type v} [TraceG I B U C W]

/-- The masked update of the trace layer: over the whole domain, with the full mask. -/
abbrev upd (P : IProp I B U) : IProp I B U :=
  fupd NSet.univ (dec TraceG.interp) NSet.univ NSet.univ P

/-- A snapshot: the `j`-th entry of the registry is `pe`. -/
def regIdx (j : Nat) (pe : Nat × RegEntry I C) : IProp I B U :=
  iprop(∃ l, ⌜l[j]? = some pe ∧ RegWf l⌝ ∗ regLb l)

instance regIdx_persistent (j : Nat) (pe : Nat × RegEntry I C) :
    Persistent (regIdx (I := I) (B := B) (U := U) j pe) := by
  unfold regIdx; infer_instance

namespace HasRank

instance hist (h : List C) : HasRank (TraceG.hist h : IProp I B U) Rank.zero :=
  ⟨TraceG.fits_hist h⟩

instance histLb (h : List C) : HasRank (TraceG.histLb h : IProp I B U) Rank.zero :=
  ⟨TraceG.fits_histLb h⟩

instance regAuth (l : List (Nat × RegEntry I C)) :
    HasRank (TraceG.regAuth l : IProp I B U) Rank.zero := ⟨TraceG.fits_regAuth l⟩

instance regLb (l : List (Nat × RegEntry I C)) :
    HasRank (TraceG.regLb l : IProp I B U) Rank.zero := ⟨TraceG.fits_regLb l⟩

instance oblAuth (n : Nat) (Ω : Obls W) :
    HasRank (TraceG.oblAuth (C := C) n Ω : IProp I B U) Rank.zero := ⟨TraceG.fits_oblAuth n Ω⟩

instance assigned (k : Nat) :
    HasRank (TraceG.assigned (C := C) (W := W) k : IProp I B U) Rank.zero :=
  ⟨TraceG.fits_assigned k⟩

instance dischargedAt (k n : Nat) :
    HasRank (TraceG.dischargedAt (C := C) (W := W) k n : IProp I B U) Rank.zero :=
  ⟨TraceG.fits_dischargedAt k n⟩

instance assignedAt (k n : Nat) :
    HasRank (TraceG.assignedAt (C := C) (W := W) k n : IProp I B U) Rank.zero :=
  ⟨TraceG.fits_assignedAt k n⟩

instance regIdx (j : Nat) (pe : Nat × RegEntry I C) :
    HasRank (NoStepIndex.regIdx j pe : IProp I B U) Rank.zero := by
  unfold NoStepIndex.regIdx; exact inferInstance

end HasRank

theorem regLb_idx {l : List (Nat × RegEntry I C)} {j : Nat} {pe : Nat × RegEntry I C}
    (hwf : RegWf l) (h : l[j]? = some pe) : regLb l ⊢ (regIdx j pe : IProp I B U) := by
  unfold regIdx
  iintro #H
  iexists l
  isplitr
  · ipureintro; exact ⟨h, hwf⟩
  · iexact H

/-- The marker argument in the logic. -/
theorem regIdx_lb_pos {l : List (Nat × RegEntry I C)} {m j p : Nat} {e : RegEntry I C}
    (hlast : l.getLast? = some (m, .mark)) :
    regLb l ∗ regIdx j (p, e) ⊢ (iprop(⌜l[j]? = some (p, e) ∨ m ≤ p⌝) : IProp I B U) := by
  unfold regIdx
  iintro ⟨#Hl, ⟨%l', %⟨hl', hwf'⟩, #Hl'⟩⟩
  icases TraceG.regLb_agree l l' $$ [Hl Hl'] with %hpre
  · isplitl [Hl]
    · iexact Hl
    · iexact Hl'
  ipureintro
  rcases hpre with hpre | hpre
  · exact regWf_prefix_mark hlast hpre hwf' hl'
  · exact .inl (prefix_getElem? hpre hl')

/-- A snapshot of the history of length `p + 1` and the history of length `n + 1`: `p ≤ n`. -/
theorem hist_histLb_le {h h' : List C} {n p : Nat} (hlen : h.length = n + 1)
    (hlen' : h'.length = p + 1) :
    hist h ∗ histLb h' ⊢ (iprop(⌜p ≤ n⌝) : IProp I B U) :=
  (TraceG.hist_lb_prefix h h').trans <| pure_mono fun hpre => by
    have := hpre.length_le
    omega

end Ghost

end NoStepIndex

end

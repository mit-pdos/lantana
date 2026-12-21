/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.History

/-! # The temporal registry

The registry is the cell `TraceIn.registry` of the trace layer
(`Lantana/ProgramLogic/TraceCells.lean`): an append-only list of the trace-visible structures
(`alwaysI`, `untilI`), of the records of trace properties they keep, and of a marker per check of
the adequacy (`RegEntry`), each tagged with its registration position (a history index).
Positions are non-decreasing (`RegWf`), so a record about position `n` can tell whether an item
was registered before the check at `n` (then the check certified it) or during step `n`
(`regIdx_lb_pos`). The base of the registry (`regBase`), the cell `TraceIn.registryBase`, is a
prefix of the list owned in fractions. The registry state holds the list and, for each entry, a
history event at its position and its interpretation there, given by the temporal layer; the
program logic threads it, so registering an entry is a plain ghost update
(`regStateWith_register`). The empty registry and base, which the initial element of the trace
cells gives, are `regAuth []` and `regBase 1 0`. The authority, the snapshots and the base have
the rank zero. See `docs/adequacy.md`, §1.

## Main statements
`regAuth_idx_lookup`, `regIdx_agree`, `regIdx_lb_pos`, `regAuth_append`, `regEntries_bound`,
`regStateWith_register`, `regAuth_init`, `regBase_init` -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.ProofMode NoStepIndex

/-! ## Well-formed lists of entries -/

section Entries

variable {C : Type}

/-- The registry is well formed: positions are non-decreasing along the list. -/
def RegWf (l : List (Nat × RegEntry C)) : Prop :=
  ∀ (i j : Nat) (pi pj : Nat × RegEntry C), i ≤ j → l[i]? = some pi → l[j]? = some pj →
    pi.1 ≤ pj.1

/-- The empty registry is well formed. -/
theorem regWf_nil : RegWf ([] : List (Nat × RegEntry C)) := by
  intro _ _ _ _ _ hi
  simp at hi

/-- An entry at a position after those of a well-formed registry extends it. -/
theorem regWf_append {l : List (Nat × RegEntry C)} {p : Nat} {e : RegEntry C} (hwf : RegWf l)
    (hle : ∀ pe ∈ l, pe.1 ≤ p) : RegWf (l ++ [(p, e)]) := by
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

/-- The pure part of the marker argument (`regIdx_lb_pos`): an entry of a well-formed extension
of a list that ends with the marker of position `m` is in the list or at a position at least
`m`. -/
theorem regWf_prefix_mark {l l' : List (Nat × RegEntry C)} {j p m : Nat} {e : RegEntry C}
    (hlast : l.getLast? = some (m, .mark)) (hpre : l <+: l') (hwf' : RegWf l')
    (hl' : l'[j]? = some (p, e)) : l[j]? = some (p, e) ∨ m ≤ p := by
  by_cases hj : j < l.length
  · left
    obtain ⟨x, hx⟩ : ∃ x, l[j]? = some x := ⟨l[j], List.getElem?_eq_getElem hj⟩
    rw [hx, ← hl', hpre.getElem?_eq_some hx]
  · right
    have hlen : l.length - 1 < l.length := by
      cases l with
      | nil => cases hlast
      | cons _ _ => simp
    rw [List.getLast?_eq_getElem?] at hlast
    exact hwf' _ j _ _ (by omega) (hpre.getElem?_eq_some hlast) hl'

end Entries

/-! ## The registry -/

section
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {Expr State Event : Type} [TraceIn Expr State Event B]

/-- The authoritative registry list. -/
def regAuth (l : List (Nat × RegEntry (EventCfg Expr State Event))) : iProp B GF :=
  iprop(⌜RegWf l⌝ ∗ monoListAuthAt TraceIn.registry (.own 1) l)

/-- The authority has the rank zero. -/
instance regAuth_hasRank (l : List (Nat × RegEntry (EventCfg Expr State Event))) :
    HasRank (regAuth l : iProp B GF) Rank.zero := by
  unfold regAuth; infer_instance

/-- A persistent snapshot: the registry list has the prefix `l`. -/
def regLb (l : List (Nat × RegEntry (EventCfg Expr State Event))) : iProp B GF :=
  iprop(⌜RegWf l⌝ ∗ monoListLbAt TraceIn.registry l)

/-- A prefix has the rank zero. -/
instance regLb_hasRank (l : List (Nat × RegEntry (EventCfg Expr State Event))) :
    HasRank (regLb l : iProp B GF) Rank.zero := by
  unfold regLb; infer_instance

/-- A persistent snapshot: the `j`-th entry of the registry is `e`, registered at
position `p`. -/
def regIdx (j p : Nat) (e : RegEntry (EventCfg Expr State Event)) : iProp B GF :=
  iprop(∃ l : List (Nat × RegEntry (EventCfg Expr State Event)),
    ⌜l[j]? = some (p, e) ∧ RegWf l⌝ ∗ monoListLbAt TraceIn.registry l)

/-- An entry has the rank zero. -/
instance regIdx_hasRank (j p : Nat) (e : RegEntry (EventCfg Expr State Event)) :
    HasRank (regIdx j p e : iProp B GF) Rank.zero := by
  unfold regIdx; infer_instance

/-- A prefix is persistent. -/
instance regLb_persistent (l : List (Nat × RegEntry (EventCfg Expr State Event))) :
    Persistent (regLb l : iProp B GF) := by
  unfold regLb; infer_instance

/-- An entry is persistent. -/
instance regIdx_persistent (j p : Nat) (e : RegEntry (EventCfg Expr State Event)) :
    Persistent (regIdx j p e : iProp B GF) := by
  unfold regIdx; infer_instance

/-- The authoritative list is well formed. -/
theorem regAuth_wf (l : List (Nat × RegEntry (EventCfg Expr State Event))) :
    regAuth l ⊢@{iProp B GF} ⌜RegWf l⌝ := by
  unfold regAuth
  iintro ⟨%hwf, -⟩
  ipureintro
  exact hwf

/-- A prefix is well formed. -/
theorem regLb_wf (l : List (Nat × RegEntry (EventCfg Expr State Event))) :
    regLb l ⊢@{iProp B GF} ⌜RegWf l⌝ := by
  unfold regLb
  iintro ⟨%hwf, -⟩
  ipureintro
  exact hwf

/-- The authority gives a snapshot of the whole list. -/
theorem regAuth_lb (l : List (Nat × RegEntry (EventCfg Expr State Event))) :
    regAuth l ⊢@{iProp B GF} regLb l := by
  unfold regAuth regLb
  iintro ⟨%hwf, H⟩
  isplitr
  · ipureintro
    exact hwf
  · iapply monoListAt_lb_get $$ H

/-- A prefix gives a snapshot of each of its entries. -/
theorem regLb_idx {l : List (Nat × RegEntry (EventCfg Expr State Event))} {j p : Nat}
    {e : RegEntry (EventCfg Expr State Event)} (h : l[j]? = some (p, e)) :
    regLb l ⊢@{iProp B GF} regIdx j p e := by
  unfold regLb regIdx
  iintro ⟨%hwf, H⟩
  iexists l
  iframe H
  ipureintro
  exact ⟨h, hwf⟩

/-- A snapshot of an entry is an entry of the authoritative list. -/
theorem regAuth_idx_lookup (l : List (Nat × RegEntry (EventCfg Expr State Event)))
    (j p : Nat) (e : RegEntry (EventCfg Expr State Event)) :
    regAuth l ⊢@{iProp B GF} regIdx j p e -∗ ⌜l[j]? = some (p, e)⌝ := by
  unfold regAuth regIdx
  iintro ⟨-, Ha⟩ ⟨%l', %⟨hl', -⟩, Hl⟩
  icases monoListAt_auth_lb_valid $$ [$Ha $Hl] with %⟨-, hpre⟩
  ipureintro
  exact hpre.getElem?_eq_some hl'

/-- Two snapshots of the same index agree. -/
theorem regIdx_agree (j p p' : Nat) (e e' : RegEntry (EventCfg Expr State Event)) :
    regIdx j p e ⊢@{iProp B GF} regIdx j p' e' -∗ ⌜p = p' ∧ e = e'⌝ := by
  unfold regIdx
  iintro ⟨%l, %⟨hl, -⟩, H⟩ ⟨%l', %⟨hl', -⟩, H'⟩
  icases monoListAt_lb_valid $$ [$H $H'] with %hpre
  ipureintro
  have heq : some (p, e) = some (p', e') := by
    rcases hpre with hpre | hpre
    · rw [← hl', hpre.getElem?_eq_some hl]
    · rw [← hl, hpre.getElem?_eq_some hl']
  cases heq
  exact ⟨rfl, rfl⟩

/-- The marker argument: an entry is either in the prefix that ends with the marker of
position `m`, or it was registered at a position at least `m`. -/
theorem regIdx_lb_pos {l : List (Nat × RegEntry (EventCfg Expr State Event))} {m : Nat}
    (j p : Nat) (e : RegEntry (EventCfg Expr State Event))
    (hlast : l.getLast? = some (m, .mark)) :
    regLb l ⊢@{iProp B GF} regIdx j p e -∗ ⌜l[j]? = some (p, e) ∨ m ≤ p⌝ := by
  unfold regLb regIdx
  iintro ⟨-, Hl⟩ ⟨%l', %⟨hl', hwf'⟩, Hl'⟩
  icases monoListAt_lb_valid $$ [$Hl $Hl'] with %hpre
  ipureintro
  rcases hpre with hpre | hpre
  · exact regWf_prefix_mark hlast hpre hwf' hl'
  · exact .inl (hpre.getElem?_eq_some hl')

/-- Registering the entry `e` at a position `p` after those of the list, with a snapshot of it at
the end of the list. -/
theorem regAuth_append (l : List (Nat × RegEntry (EventCfg Expr State Event))) (p : Nat)
    (e : RegEntry (EventCfg Expr State Event)) (hle : ∀ pe ∈ l, pe.1 ≤ p) :
    regAuth l ⊢@{iProp B GF} |==> (regAuth (l ++ [(p, e)]) ∗ regIdx l.length p e) := by
  unfold regAuth regIdx
  iintro ⟨%hwf, Ha⟩
  have hwf' := regWf_append (e := e) hwf hle
  imod monoListAt_auth_update_app [(p, e)] $$ Ha with ⟨Ha, #Hl⟩
  imodintro
  isplitl [Ha]
  · iframe Ha
    ipureintro
    exact hwf'
  · iexists l ++ [(p, e)]
    iframe Hl
    ipureintro
    exact ⟨by simp, hwf'⟩

/-- The whole authority of the empty list, which the initial element of the trace cells gives
(`ownBaseIn_traceInit`), is the empty registry. -/
theorem regAuth_init :
    monoListAuthAt TraceIn.registry (.own 1)
        ([] : List (Nat × RegEntry (EventCfg Expr State Event))) ⊢@{iProp B GF}
      regAuth [] := by
  unfold regAuth
  iintro Ha
  iframe Ha
  ipureintro
  exact regWf_nil

/-! ### The base

A prefix of the list, owned in fractions at a cell of its own. -/

/-- The fraction `q` of the base of the registry at the position `m`: a prefix of length `m` of
the list. -/
def regBase (q : Qp) (m : Nat) : iProp B GF :=
  iprop(∃ lb : List (Nat × RegEntry (EventCfg Expr State Event)),
    ⌜lb.length = m⌝ ∗ regLb lb ∗ monoListAuthAt TraceIn.registryBase (.own q) lb)

/-- The base has the rank zero. -/
instance regBase_hasRank (q : Qp) (m : Nat) : HasRank (regBase q m : iProp B GF) Rank.zero := by
  unfold regBase; infer_instance

/-- The base is owned in fractions, which agree on the prefix. -/
instance regBase_fractional (m : Nat) :
    Fractional (fun q => (regBase q m : iProp B GF)) where
  fractional p q := by
    unfold regBase
    constructor
    · iintro ⟨%lb, %h, #Hlb, H⟩
      icases H with ⟨H₁, H₂⟩
      isplitl [H₁]
      · iexists lb
        iframe Hlb H₁ %h
      · iexists lb
        iframe Hlb H₂ %h
    · iintro ⟨⟨%lb, %h, #Hlb, H₁⟩, ⟨%lb₂, %-, -, H₂⟩⟩
      icases monoListAt_auth_agree $$ [$H₁ $H₂] with %⟨-, rfl⟩
      iexists lb
      iframe Hlb %h
      isplitl [H₁]
      · iexact H₁
      · iexact H₂

/-- The whole authority of the empty base, which the initial element of the trace cells gives
(`ownBaseIn_traceInit`), is the whole base at the position `0`. -/
theorem regBase_init :
    monoListAuthAt TraceIn.registryBase (.own 1)
        ([] : List (Nat × RegEntry (EventCfg Expr State Event))) ⊢@{iProp B GF}
      regBase 1 0 := by
  unfold regBase regLb
  iintro Hb
  iexists []
  iframe Hb
  isplitr
  · ipureintro
    rfl
  isplitr
  · ipureintro
    exact regWf_nil
  · iapply monoListAt_lb_nil

/-! ## The registry state -/

/-- Each entry of `l` has a history event at its position and its interpretation there. -/
def regEntries (Hd : Nat → RegEntry (EventCfg Expr State Event) → iProp B GF)
    (l : List (Nat × RegEntry (EventCfg Expr State Event))) : iProp B GF :=
  iprop([∗list] pe ∈ l,
    (∃ st : HistEntry Expr State Event, histEvent pe.1 st) ∗ Hd pe.1 pe.2)

/-- The registry state: the authoritative list and its entries. -/
def regStateWith (Hd : Nat → RegEntry (EventCfg Expr State Event) → iProp B GF) : iProp B GF :=
  iprop(∃ l, regAuth l ∗ regEntries Hd l)

/-- The empty registry is a registry state. -/
theorem regStateWith_init (Hd : Nat → RegEntry (EventCfg Expr State Event) → iProp B GF) :
    regAuth [] ⊢@{iProp B GF} regStateWith Hd := by
  unfold regStateWith regEntries
  iintro Ha
  iexists []
  iframe Ha
  iapply BigSepL.bigSepL_nil.mpr
  iempintro

variable {Val : Type} [LProgramG B GF Expr State Event Val]

/-- The entries of the registry are registered at positions up to the current one. -/
theorem regEntries_bound (Hd : Nat → RegEntry (EventCfg Expr State Event) → iProp B GF)
    (l : List (Nat × RegEntry (EventCfg Expr State Event)))
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr) :
    regEntries Hd l ⊢@{iProp B GF} historyInterp h n σ tp -∗ ⌜∀ pe ∈ l, pe.1 ≤ n⌝ := by
  have key : ∀ (i : Nat) (pe : Nat × RegEntry (EventCfg Expr State Event)),
      l[i]? = some pe → regEntries Hd l ∗ historyInterp h n σ tp ⊢@{iProp B GF} ⌜pe.1 ≤ n⌝ := by
    intro i pe hi
    unfold regEntries
    iintro ⟨Hl, HI⟩
    ihave %⟨hlen, -⟩ := historyInterp_wf h n σ tp $$ HI
    icases BigSepL.bigSepL_lookup hi $$ Hl with ⟨⟨%st, He⟩, -⟩
    icases historyInterp_histEvent_lookup h n σ tp pe.1 st $$ [HI He] with %hst
    · iframe
    ipureintro
    have := (List.getElem?_eq_some_iff.mp hst).1
    omega
  refine wand_intro (.trans ?_ pure_forall.mpr)
  refine forall_intro fun pe => ?_
  by_cases hpe : pe ∈ l
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hpe
    exact (key i pe hi).trans (pure_mono fun h _ => h)
  · exact pure_intro fun h => absurd h hpe

/-- Registering the entry `e` at the current position `n`, given its interpretation at every
history event of that position. -/
theorem regStateWith_register (Hd : Nat → RegEntry (EventCfg Expr State Event) → iProp B GF)
    (e : RegEntry (EventCfg Expr State Event))
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr) :
    regStateWith Hd ⊢@{iProp B GF} (∀ st : HistEntry Expr State Event, histEvent n st -∗ Hd n e) -∗
      historyInterp h n σ tp ==∗
      historyInterp h n σ tp ∗ regStateWith Hd ∗ ∃ j, regIdx j n e := by
  unfold regStateWith
  iintro ⟨%l, Ha, Hl⟩ He HI
  ihave %hb := regEntries_bound Hd l h n σ tp $$ Hl HI
  ihave ⟨%es, #Hnow⟩ := historyInterp_histEvent_now h n σ tp $$ HI
  imod regAuth_append l n e hb $$ Ha with ⟨Ha, #Hj⟩
  imodintro
  iframe HI
  isplitl [Ha Hl He]
  · iexists l ++ [(n, e)]
    iframe Ha
    unfold regEntries
    iapply BigSepL.bigSepL_snoc.mpr
    iframe Hl
    isplitr
    · iexists (σ, tp, es)
      iexact Hnow
    · iapply He $$ Hnow
  · iexists l.length
    iexact Hj

end

end Lantana

end

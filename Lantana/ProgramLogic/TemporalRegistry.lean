/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.HistoryInterp

/-! # The temporal registry

An append-only list of the trace-visible structures (`alwaysI`, `untilI`), each tagged with its
registration position (a history index), and of a marker per check of the adequacy. Positions
are non-decreasing, so a record about position `n` can tell whether an item was registered
before the check at `n` (then the check certified it) or during step `n`. The list is
`MonoList` ghost state; an entry holds the rank of its content and its trace properties
(`RegEntry`), see `docs/trace-without-step-indexing.md`, §2.

The registry state `regStateWith Hd` holds the list and, for each entry, a history event at
its position and its interpretation `Hd` (given by the temporal layer). The program logic
threads this state, so registering an entry (`reg_register`) is a plain ghost update.
See `docs/adequacy.md`, §1. The base `regBase q m` owns in fractions a prefix of length `m` of
the list (a second name of the same camera): a judgment over a cut keeps half of it while the
entries it registers come after it.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex

universe u

/-! ## Entries -/

/-- An entry of the registry: a marker (one per check of the adequacy), a registered
`alwaysI` (the rank `s` of its content, its namespace and its trace property) or a registered
`untilI` (the rank of its content, its namespace, its obligation and the trace properties of
its two sides). -/
inductive RegEntry (I : Type u) (C : Type) where
  | mark
  | always (s : I) (N : Namespace) (G : TrProp C)
  | until (s : I) (N : Namespace) (k : OblId) (G₁ G₂ : TrProp C)
  deriving Inhabited

section Entries

variable {I : Type u} {C : Type}

/-- The rank of the content of an entry; zero for a marker. -/
def RegEntry.rank [Rank I] : RegEntry I C → I
  | .mark => Rank.zero
  | .always s _ _ => s
  | .until s _ _ _ _ => s

/-- The registry is well formed: positions are non-decreasing along the list. -/
def RegWf (l : List (Nat × RegEntry I C)) : Prop :=
  ∀ (i j : Nat) (pi pj : Nat × RegEntry I C), i ≤ j → l[i]? = some pi → l[j]? = some pj →
    pi.1 ≤ pj.1

theorem regWf_nil : RegWf ([] : List (Nat × RegEntry I C)) := by
  intro _ _ _ _ _ hi
  simp at hi

theorem regWf_append {l : List (Nat × RegEntry I C)} {p : Nat} {e : RegEntry I C} (hwf : RegWf l)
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

theorem regWf_lookup_pos {l : List (Nat × RegEntry I C)} {i j : Nat} {pi pj : Nat × RegEntry I C}
    (hwf : RegWf l) (hij : i ≤ j) (hi : l[i]? = some pi) (hj : l[j]? = some pj) :
    pi.1 ≤ pj.1 :=
  hwf i j pi pj hij hi hj

end Entries

/-! ## Ghost state -/

/-- The ghost state of the registry that a world provides: a monotone list of entries. The
language is an output parameter: a world carries one language. -/
class RegGpreS (Expr State Event : outParam Type) (GF : WorldSig) where
  [listG : MonoListG GF.G (Nat × RegEntry GF.I (EventCfg Expr State Event))]

attribute [reducible, instance] RegGpreS.listG

/-- The ghost state of the registry: the world's ghost state, the ghost name of the list and that
of its base. -/
class RegGS (Expr State Event : outParam Type) (GF : WorldSig)
    extends RegGpreS Expr State Event GF where
  /-- The ghost name of the registry list. -/
  regName : GName
  /-- The ghost name of the base of the registry: a prefix of the list, owned in fractions. -/
  regBaseName : GName

section
variable {Expr State Event : Type} {GF : WorldSig} [RegGS Expr State Event GF]

open MonoList

/-- The authoritative registry list. -/
def regAuth (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) : IProp GF :=
  iprop(⌜RegWf l⌝ ∗ (RegGS.regName (GF := GF) ↪●ML l))

/-- A persistent snapshot: the registry list has the prefix `l`. -/
def regLb (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) : IProp GF :=
  iprop(⌜RegWf l⌝ ∗ (RegGS.regName (GF := GF) ↪◯ML l))

/-- A persistent snapshot: the `j`-th entry of the registry is `e`, registered at
position `p`. -/
def regIdx (j p : Nat) (e : RegEntry GF.I (EventCfg Expr State Event)) : IProp GF :=
  iprop(∃ l : List (Nat × RegEntry GF.I (EventCfg Expr State Event)),
    ⌜l[j]? = some (p, e) ∧ RegWf l⌝ ∗ (RegGS.regName (GF := GF) ↪◯ML l))

instance regLb_persistent (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) :
    Persistent (regLb (GF := GF) l) := by
  unfold regLb; infer_instance

instance regIdx_persistent (j p : Nat) (e : RegEntry GF.I (EventCfg Expr State Event)) :
    Persistent (regIdx (GF := GF) j p e) := by
  unfold regIdx; infer_instance

instance regAuth_hasRank (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) :
    HasRank (regAuth (GF := GF) l) Rank.zero := by
  unfold regAuth; infer_instance

instance regLb_hasRank (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) :
    HasRank (regLb (GF := GF) l) Rank.zero := by
  unfold regLb; infer_instance

instance regIdx_hasRank (j p : Nat) (e : RegEntry GF.I (EventCfg Expr State Event)) :
    HasRank (regIdx (GF := GF) j p e) Rank.zero := by
  unfold regIdx; infer_instance

theorem regAuth_wf (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) :
    regAuth (GF := GF) l ⊢ ⌜RegWf l⌝ := by
  unfold regAuth
  iintro ⟨%hwf, -⟩
  ipureintro
  exact hwf

theorem regLb_wf (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) :
    regLb (GF := GF) l ⊢ ⌜RegWf l⌝ := by
  unfold regLb
  iintro ⟨%hwf, -⟩
  ipureintro
  exact hwf

theorem regAuth_lb (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) :
    regAuth (GF := GF) l ⊢ regLb l := by
  unfold regAuth regLb
  iintro ⟨%hwf, H⟩
  isplitr
  · ipureintro
    exact hwf
  · iapply lb_own_get $$ H

theorem regLb_idx {l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))} {j p : Nat}
    {e : RegEntry GF.I (EventCfg Expr State Event)} (h : l[j]? = some (p, e)) :
    regLb (GF := GF) l ⊢ regIdx j p e := by
  unfold regLb regIdx
  iintro ⟨%hwf, H⟩
  iexists l
  iframe H
  ipureintro
  exact ⟨h, hwf⟩

theorem regAuth_idx_lookup (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event)))
    (j p : Nat) (e : RegEntry GF.I (EventCfg Expr State Event)) :
    regAuth (GF := GF) l ⊢ regIdx j p e -∗ ⌜l[j]? = some (p, e)⌝ := by
  unfold regAuth regIdx
  iintro ⟨-, Ha⟩ ⟨%l', %⟨hl', -⟩, Hl⟩
  icases auth_lb_own_valid _ _ _ _ $$ Ha Hl with %⟨-, hpre⟩
  ipureintro
  exact prefix_getElem? hpre hl'

theorem regAuth_lb_prefix (l l' : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) :
    regAuth (GF := GF) l ⊢ regLb l' -∗ ⌜l' <+: l⌝ := by
  unfold regAuth regLb
  iintro ⟨-, Ha⟩ ⟨-, Hl⟩
  icases auth_lb_own_valid _ _ _ _ $$ Ha Hl with %⟨-, hpre⟩
  ipureintro
  exact hpre

theorem regIdx_agree (j p p' : Nat) (e e' : RegEntry GF.I (EventCfg Expr State Event)) :
    regIdx (GF := GF) j p e ⊢ regIdx j p' e' -∗ ⌜p = p' ∧ e = e'⌝ := by
  unfold regIdx
  iintro ⟨%l, %⟨hl, -⟩, H⟩ ⟨%l', %⟨hl', -⟩, H'⟩
  icases lb_own_valid _ _ _ $$ H H' with %hpre
  ipureintro
  have heq : some (p, e) = some (p', e') := by
    rcases hpre with hpre | hpre
    · rw [← hl', prefix_getElem? hpre hl]
    · rw [← hl, prefix_getElem? hpre hl']
  cases heq
  exact ⟨rfl, rfl⟩

/-- The pure part of the marker argument. -/
theorem regWf_prefix_mark {I : Type u} {C : Type} {l l' : List (Nat × RegEntry I C)}
    {j p m : Nat} {e : RegEntry I C} (hlast : l.getLast? = some (m, .mark)) (hpre : l <+: l')
    (hwf' : RegWf l') (hl' : l'[j]? = some (p, e)) : l[j]? = some (p, e) ∨ m ≤ p := by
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

/-- The marker argument: an entry is either in the prefix that ends with the marker of
position `m`, or it was registered at a position at least `m`. -/
theorem regIdx_lb_pos {l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))} {m : Nat}
    (j p : Nat) (e : RegEntry GF.I (EventCfg Expr State Event))
    (hlast : l.getLast? = some (m, .mark)) :
    regLb (GF := GF) l ⊢ regIdx j p e -∗ ⌜l[j]? = some (p, e) ∨ m ≤ p⌝ := by
  unfold regLb regIdx
  iintro ⟨-, Hl⟩ ⟨%l', %⟨hl', hwf'⟩, Hl'⟩
  icases lb_own_valid _ _ _ $$ Hl Hl' with %hpre
  ipureintro
  rcases hpre with hpre | hpre
  · exact regWf_prefix_mark hlast hpre hwf' hl'
  · exact .inl (prefix_getElem? hpre hl')

theorem regAuth_append (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) (p : Nat)
    (e : RegEntry GF.I (EventCfg Expr State Event)) (hle : ∀ pe ∈ l, pe.1 ≤ p) :
    regAuth (GF := GF) l ⊢ |==> (regAuth (l ++ [(p, e)]) ∗ regIdx l.length p e) := by
  unfold regAuth regIdx
  iintro ⟨%hwf, Ha⟩
  have hwf' := regWf_append (e := e) hwf hle
  imod auth_own_update_app _ [(p, e)] $$ Ha with ⟨Ha, #Hl⟩
  imodintro
  isplitl [Ha]
  · iframe Ha
    ipureintro
    exact hwf'
  · iexists l ++ [(p, e)]
    iframe Hl
    ipureintro
    exact ⟨by simp, hwf'⟩

/-! ### The base

A prefix of the list, owned in fractions at a ghost name of its own. A judgment over a cut holds
a fraction of it, which fixes the position from which it registers only entries below the cut. -/

/-- The fraction `q` of the base of the registry at the position `m`: a prefix of length `m` of
the list. -/
def regBase (q : Qp) (m : Nat) : IProp GF :=
  iprop(∃ lb : List (Nat × RegEntry GF.I (EventCfg Expr State Event)),
    ⌜lb.length = m⌝ ∗ regLb lb ∗ (RegGS.regBaseName (GF := GF) ↪●ML{DFrac.own q} lb))

instance regBase_hasRank (q : Qp) (m : Nat) :
    HasRank (regBase (GF := GF) (Expr := Expr) (State := State) (Event := Event) q m)
      Rank.zero := by
  unfold regBase; infer_instance

theorem regBase_agree (q₁ q₂ : Qp) (m₁ m₂ : Nat) :
    regBase (GF := GF) (Expr := Expr) (State := State) (Event := Event) q₁ m₁ ⊢
      regBase (Expr := Expr) (State := State) (Event := Event) q₂ m₂ -∗ ⌜m₁ = m₂⌝ := by
  unfold regBase
  iintro ⟨%lb₁, %h₁, -, H₁⟩ ⟨%lb₂, %h₂, -, H₂⟩
  icases auth_own_agree _ _ _ _ _ $$ H₁ H₂ with %⟨-, rfl⟩
  ipureintro
  omega

instance regBase_fractional (m : Nat) :
    Fractional (fun q => regBase (GF := GF) (Expr := Expr) (State := State) (Event := Event) q m)
    where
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
      icases auth_own_agree _ _ _ _ _ $$ H₁ H₂ with %⟨-, rfl⟩
      iexists lb
      iframe Hlb %h
      isplitl [H₁]
      · iexact H₁
      · iexact H₂

theorem regBase_halves (m : Nat) :
    regBase (GF := GF) (Expr := Expr) (State := State) (Event := Event) 1 m ⊣⊢
      regBase (Expr := Expr) (State := State) (Event := Event) (1 : Qp).half m ∗
        regBase (Expr := Expr) (State := State) (Event := Event) (1 : Qp).half m := by
  have h := (regBase_fractional (GF := GF) (Expr := Expr) (State := State) (Event := Event)
    m).fractional (1 : Qp).half (1 : Qp).half
  rwa [Qp.half_add_half] at h

/-- The whole base moves to the end of the list. -/
theorem regBase_update (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) (m : Nat) :
    regAuth (GF := GF) l ⊢ regBase 1 m ==∗ regAuth l ∗ regBase 1 l.length := by
  unfold regBase
  iintro Ha ⟨%lb, -, #Hlb, H⟩
  ihave %hpre := regAuth_lb_prefix l lb $$ Ha Hlb
  imod auth_own_update _ l hpre $$ H with ⟨H, -⟩
  ihave #Hl := regAuth_lb l $$ Ha
  imodintro
  iframe Ha
  iexists l
  iframe Hl H
  ipureintro
  rfl

end

/-- The ghost state of the registry at the names `γ` of the list and `γb` of its base, over the
world's cameras. -/
@[reducible] def RegGS.ofName {Expr State Event : Type} {GF : WorldSig}
    [RegGpreS Expr State Event GF] (γ γb : GName) : RegGS Expr State Event GF where
  regName := γ
  regBaseName := γb

/-- Allocating the registry with an empty list and the whole base at its start, at the names
`γ` and `γb`. -/
theorem regGS_alloc_names {Expr State Event : Type} {GF : WorldSig}
    [RegGpreS Expr State Event GF] :
    ⊢@{IProp GF} |==> ∃ γ γb : GName,
      letI := RegGS.ofName (Expr := Expr) (State := State) (Event := Event) (GF := GF) γ γb;
      iprop(regAuth [] ∗ regBase 1 0) := by
  imod MonoList.own_alloc ([] : List (Nat × RegEntry GF.I (EventCfg Expr State Event)))
    with ⟨%γ, Ha, Hl⟩
  imod MonoList.own_alloc ([] : List (Nat × RegEntry GF.I (EventCfg Expr State Event)))
    with ⟨%γb, Hb, -⟩
  imodintro
  iexists γ, γb
  unfold regAuth regBase regLb
  iframe Ha
  isplitr
  · ipureintro
    exact regWf_nil
  iexists []
  iframe Hl Hb
  ipureintro
  exact ⟨rfl, regWf_nil⟩

/-- Allocating the registry with an empty list. -/
theorem regGS_alloc {Expr State Event : Type} {GF : WorldSig}
    [RegGpreS Expr State Event GF] :
    ⊢@{IProp GF} |==> ∃ _ : RegGS Expr State Event GF, regAuth [] := by
  imod regGS_alloc_names (Expr := Expr) (State := State) (Event := Event) (GF := GF)
    with ⟨%γ, %γb, H, -⟩
  imodintro
  iexists RegGS.ofName γ γb
  iexact H

/-! ## The registry state

The list, and for each entry a history event at its position and its interpretation `Hd`
(given by the temporal layer). The program logic threads this state, so registering is a
plain ghost update. -/

/-- Each entry of `l` has a history event at its position and its interpretation `Hd`. The
registry's ghost state (unused here) determines the language, an output parameter, so that
`regEntries Hd l` needs no language annotations. -/
def regEntries {Expr State Event : Type} {GF : WorldSig} [RegGS Expr State Event GF]
    [HistGS Expr State Event GF] (Hd : RegEntry GF.I (EventCfg Expr State Event) → IProp GF)
    (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) : IProp GF :=
  iprop([∗list] pe ∈ l, (∃ st : HistEntry Expr State Event, histEvent pe.1 st) ∗ Hd pe.2)

section
variable {Expr State Event : Type} {GF : WorldSig} [RegGS Expr State Event GF]
  [HistGS Expr State Event GF]

/-- The registry state: the authoritative list and its entries. -/
def regStateWith (Hd : RegEntry GF.I (EventCfg Expr State Event) → IProp GF) : IProp GF :=
  iprop(∃ l, regAuth l ∗ regEntries Hd l)

theorem regStateWith_init (Hd : RegEntry GF.I (EventCfg Expr State Event) → IProp GF) :
    regAuth (GF := GF) [] ⊢ regStateWith Hd := by
  unfold regStateWith regEntries
  iintro Ha
  iexists []
  iframe Ha
  iapply BigSepL.bigSepL_nil.mpr
  iempintro

variable [StateInterp Expr State Event GF]

/-- The entries of the registry were registered at positions up to the current one. -/
theorem regEntries_bound (Hd : RegEntry GF.I (EventCfg Expr State Event) → IProp GF)
    (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event)))
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr) :
    regEntries Hd l ⊢ historyInterp (GF := GF) h n σ tp -∗ ⌜∀ pe ∈ l, pe.1 ≤ n⌝ := by
  have key : ∀ (i : Nat) (pe : Nat × RegEntry GF.I (EventCfg Expr State Event)),
      l[i]? = some pe →
      regEntries Hd l ∗ historyInterp (GF := GF) h n σ tp ⊢ ⌜pe.1 ≤ n⌝ := by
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

/-- Registering the entry `e` at the current position `n`, given its interpretation. -/
theorem reg_register (Hd : RegEntry GF.I (EventCfg Expr State Event) → IProp GF)
    (e : RegEntry GF.I (EventCfg Expr State Event))
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr) :
    regStateWith Hd ⊢ (∀ st : HistEntry Expr State Event, histEvent n st -∗ Hd e) -∗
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

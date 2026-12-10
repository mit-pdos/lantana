/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TemporalFormula

/-! # The registry over a cut

`regStateCut b`, the temporal layer of a judgment over the cut at `b`: the registry list, half of
its base, the interpretations of its entries below `b`, and only such entries after the base. It
has rank `b` (`regStateCut_hasRank`). A step over the cut runs between `regStateFull_open`, which
moves the base to the end of the list and leaves the frame `regCutFrame` (the other half and the
interpretations of the entries), and `regStateFull_close`, which restores the full layer. It
registers entries below `b` (`regTemporalInterpCut_register`).
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]

/-- The interpretation of an entry whose rank is below `b`. -/
def regEntryInterpBelow (b : GF.I) (e : RegEntry GF.I (EventCfg Expr State Event)) : IProp GF :=
  iprop(∀ _ : e.rank < b, regEntryInterp (Expr := Expr) (State := State) e)

/-- The registry over the cut at `b`: the whole list, the interpretations of its entries below
`b`, half of the base `m`, and only entries below `b` after `m`. -/
def regStateCut (b : GF.I) : IProp GF :=
  iprop(∃ (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) (m : Nat),
    regAuth l ∗ regBase (Expr := Expr) (State := State) (Event := Event) (1 : Qp).half m ∗
    ⌜m ≤ l.length ∧ ∀ j pe, m ≤ j → l[j]? = some pe → pe.2.rank < b⌝ ∗
    regEntries (regEntryInterpBelow (Expr := Expr) (State := State) b) l)

/-- The temporal layer of a judgment over the cut at `b`. -/
@[reducible] def regTemporalInterpCut (b : GF.I) : TemporalInterp Expr State Event GF :=
  ⟨regStateCut (Expr := Expr) (State := State) b⟩

/-- What the full layer keeps during a step over a cut: the other half of the base, at the end of
the list `l`, and the entries of `l` with their interpretations. -/
def regCutFrame : IProp GF :=
  iprop(∃ l : List (Nat × RegEntry GF.I (EventCfg Expr State Event)),
    regBase (Expr := Expr) (State := State) (Event := Event) (1 : Qp).half l.length ∗ regLb l ∗
    regEntries (regEntryInterp (Expr := Expr) (State := State)) l)

instance regEntryInterpBelow_persistent (b : GF.I) (e : RegEntry GF.I (EventCfg Expr State Event)) :
    Persistent (regEntryInterpBelow (Expr := Expr) (State := State) b e) := by
  unfold regEntryInterpBelow; infer_instance

instance regEntries_below_persistent (b : GF.I)
    (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) :
    Persistent (regEntries (regEntryInterpBelow (Expr := Expr) (State := State) b) l) := by
  unfold regEntries; infer_instance

/-! ## The rank -/

section Rank
variable [StateInterpRank Expr State Event GF]

/-- The interpretation of an entry fits above the rank of the entry. -/
theorem fits_regEntryInterp (e : RegEntry GF.I (EventCfg Expr State Event)) :
    Fits (Rank.succ e.rank) (regEntryInterp (Expr := Expr) (State := State) e) := by
  rcases e with _ | ⟨s, N, G⟩ | ⟨s, N, k, G₁, G₂⟩
  · exact fits_true _
  · refine Fits.exists fun P => ?_
    haveI : HasRank P.1 s := ⟨P.2⟩
    exact (HasRank.fits_of_le (P := inv N P.1) Rank.le_rfl).sep
      (HasRank.fits_of_le (P := P.1 ⊨ₜ G) (Rank.le_succ s))
  · refine Fits.exists fun P => ?_
    haveI : HasRank P.1 s := ⟨P.2⟩
    exact (HasRank.fits_of_le (P := Obl.inv N k P.1 (untilDischarged s k G₂)) Rank.le_rfl).sep
      (HasRank.fits_of_le (P := P.1 ⊨ₜ G₁) (Rank.le_succ s))

instance regEntryInterpBelow_hasRank (b : GF.I) (e : RegEntry GF.I (EventCfg Expr State Event)) :
    HasRank (regEntryInterpBelow (Expr := Expr) (State := State) b e) b :=
  ⟨Fits.forall fun h => (fits_regEntryInterp e).mono (Rank.succ_le_iff.mpr h)⟩

instance regStateCut_hasRank (b : GF.I) :
    HasRank (regStateCut (Expr := Expr) (State := State) b) b := by
  unfold regStateCut regEntries; infer_instance

end Rank

/-! ## The bracket of a step over a cut -/

theorem regEntries_below (b : GF.I) (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) :
    regEntries (regEntryInterp (Expr := Expr) (State := State)) l ⊢
      regEntries (regEntryInterpBelow (Expr := Expr) (State := State) b) l :=
  BigSepL.bigSepL_mono_of_forall fun {_ _} => sep_mono_right (forall_intro fun _ => .rfl)

/-- The entries of a list `l'` whose entries from the position `l.length` on are below `b`, from
the entries of its prefix `l` and its entries below `b`. -/
theorem regEntries_of_below {b : GF.I}
    {l l' : List (Nat × RegEntry GF.I (EventCfg Expr State Event))} (hpre : l <+: l')
    (hlow : ∀ j pe, l.length ≤ j → l'[j]? = some pe → pe.2.rank < b) :
    regEntries (regEntryInterp (Expr := Expr) (State := State)) l ⊢
      regEntries (regEntryInterpBelow (Expr := Expr) (State := State) b) l' -∗
      regEntries (regEntryInterp (Expr := Expr) (State := State)) l' := by
  iintro #Hl #Hl'
  unfold regEntries regEntryInterpBelow
  iapply BigSepL.bigSepL_forall_elim
  iintro %j %pe %hj
  by_cases hjl : j < l.length
  · have h1 : l[j]? = some l[j] := List.getElem?_eq_getElem hjl
    have hl : l[j]? = some pe := by
      rw [h1]
      exact congrArg some (Option.some.inj ((MonoList.prefix_getElem? hpre h1).symm.trans hj))
    iapply BigSepL.bigSepL_lookup hl $$ Hl
  · icases BigSepL.bigSepL_lookup hj $$ Hl' with ⟨He, Hd⟩
    iframe He
    iapply Hd $$ %(hlow j pe (Nat.le_of_not_lt hjl) hj)

/-- Before a step over the cut at `b`: the base moves to the end of the list, half of it goes to
the layer of the cut and half to the frame. -/
theorem regStateFull_open (b : GF.I) :
    regStateFull (Expr := Expr) (State := State) ⊢
      |==> (regStateCut (Expr := Expr) (State := State) b ∗
        regCutFrame (Expr := Expr) (State := State)) := by
  unfold regStateFull regState regStateWith regStateCut regCutFrame
  iintro ⟨⟨%l, Ha, #Hl⟩, %m, HB⟩
  imod regBase_update l m $$ Ha HB with ⟨Ha, HB⟩
  icases (regBase_halves _).1 $$ HB with ⟨HB₁, HB₂⟩
  ihave #Hlb := regAuth_lb l $$ Ha
  imodintro
  isplitl [Ha HB₁]
  · iexists l, l.length
    iframe Ha HB₁
    isplitr
    · ipureintro
      refine ⟨Nat.le_refl _, fun j pe hj hpe => ?_⟩
      rw [List.getElem?_eq_none hj] at hpe
      cases hpe
    · iapply regEntries_below b l $$ Hl
  · iexists l
    iframe HB₂ Hlb Hl

/-- Registering an entry below `b` in the registry over the cut at `b`. -/
theorem regStateCut_register (b : GF.I) (e : RegEntry GF.I (EventCfg Expr State Event))
    (he : e.rank < b) (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) :
    regStateCut (Expr := Expr) (State := State) b ⊢
      (∀ st : HistEntry Expr State Event, histEvent n st -∗
        regEntryInterp (Expr := Expr) (State := State) e) -∗
      historyInterp h n σ tp ==∗
      historyInterp h n σ tp ∗ regStateCut (Expr := Expr) (State := State) b ∗
        ∃ j, regIdx j n e := by
  unfold regStateCut
  iintro ⟨%l, %m, Ha, HB, %⟨hm, hlow⟩, #Hl⟩ He HI
  ihave %hb := regEntries_bound _ l h n σ tp $$ Hl HI
  ihave ⟨%es, #Hnow⟩ := historyInterp_histEvent_now h n σ tp $$ HI
  imod regAuth_append l n e hb $$ Ha with ⟨Ha, #Hj⟩
  imodintro
  iframe HI
  isplitl [Ha HB He]
  · iexists l ++ [(n, e)], m
    iframe Ha HB
    isplitr
    · ipureintro
      refine ⟨by simp; omega, fun j pe hj hpe => ?_⟩
      by_cases hjl : j < l.length
      · rw [List.getElem?_append_left hjl] at hpe
        exact hlow j pe hj hpe
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hjl), List.getElem?_singleton] at hpe
        split at hpe
        · cases hpe
          exact he
        · cases hpe
    · unfold regEntries regEntryInterpBelow
      iapply BigSepL.bigSepL_snoc.mpr
      iframe Hl
      isplitr
      · iexists (σ, tp, es)
        iexact Hnow
      · iintro %_
        iapply He $$ Hnow
  · iexists l.length
    iexact Hj

/-- The registry over the cut at `b` registers the entries of every rank in the cut domain. -/
instance regTemporalInterpCut_register (b : GF.I) :
    @TemporalRegister Expr State Event GF Val Idx _ _ _ _ _ _ _ (InvDomain.cut b)
      (regTemporalInterpCut (Expr := Expr) (State := State) b) :=
  @TemporalRegister.mk Expr State Event GF Val Idx _ _ _ _ _ _ _ (InvDomain.cut b)
    (regTemporalInterpCut (Expr := Expr) (State := State) b)
    fun e he => regStateCut_register b e (@InDomain.mem GF (InvDomain.cut b) _ he 0)

/-- After a step over the cut at `b`: the halves of the base agree, so the list of the frame is a
prefix of the new list whose later entries are below `b`, and the full layer is restored. -/
theorem regStateFull_close (b : GF.I) :
    regStateCut (Expr := Expr) (State := State) b ∗ regCutFrame (Expr := Expr) (State := State) ⊢
      regStateFull (Expr := Expr) (State := State) := by
  unfold regStateFull regState regStateWith regStateCut regCutFrame
  iintro ⟨⟨%l', %m, Ha, HB₁, %⟨-, hlow⟩, #Hl'⟩, ⟨%l, HB₂, #Hlb, #Hl⟩⟩
  ihave %hm := regBase_agree _ _ _ _ $$ HB₁ HB₂
  subst hm
  ihave %hpre := regAuth_lb_prefix l' l $$ Ha Hlb
  isplitl [Ha]
  · iexists l'
    iframe Ha
    iapply regEntries_of_below hpre hlow $$ Hl Hl'
  · iexists l.length
    iapply (regBase_halves _).2
    iframe HB₁ HB₂

end Lantana

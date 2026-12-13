/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TemporalFormula
public import Lantana.Trace.Ranks.GuaranteeRules

/-! # Temporal formulas at the rank of the content: `alwaysI`, `untilI`, `finallyI`, `untilIDone`

In the tower, a content `P` of rank `s` is stored under its native label, and the forms of
`Lantana.Trace.TemporalFormula` at the rank of the content are the short forms: `alwaysIGuar N P G`
is `alwaysIGuarAt s N P G`, `alwaysIAs` and `alwaysI` read it with canonical properties, and
`untilI`, `finallyI` and `untilIDone` are `untilIGuar` and `untilIDoneGuar` at the ranks of their
formulas. The ranks of the formulas: a formula has the rank of the handle of its invariant. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS_gen Idx GF.G]
  [TemporalGS_gen Expr State Event GF.I GF.G]
  [StateInterp_gen Expr State Event (IProp GF)] [Fairness.Assumptions Idx Expr State]

instance untilDischarged_hasRank (s : GF.I) (k : OblId)
    (G₂ : TrProp (EventCfg Expr State Event)) :
    HasRank (untilDischarged (PROP := IProp GF) s k G₂) Rank.zero := by
  unfold untilDischarged; infer_instance

/-! ## The short forms -/

/-- The invariant `P` of rank `s`, registered at the level `s` with the trace property `G` of its
content. -/
@[reducible]
def alwaysIGuar (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : IProp GF :=
  alwaysIGuarAt s N P G

omit [StateInterp_gen Expr State Event (IProp GF)] in
theorem alwaysIGuar_unfold (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) :
    alwaysIGuar N P G = iprop(∃ (j j' p : Nat) (st : HistEntry Expr State Event),
      regIdx j p (.always s N G) ∗ regIdx j' p (.record s G) ∗ histEvent p st ∗ inv N P) :=
  alwaysIGuarAt_unfold s N P G

/-- The invariant `P` read as the canonical property of `V`. -/
@[irreducible]
def alwaysIAs (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] (V : IProp GF) {r : GF.I}
    [HasRank V r] : IProp GF :=
  alwaysIGuar (Expr := Expr) (State := State) N P (TrProp.canon V)

/-- `alwaysI N P`: a registered invariant holding `P`, read as `TrProp.canon P`. -/
@[irreducible]
def alwaysI (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] : IProp GF :=
  alwaysIAs (Expr := Expr) (State := State) N P P

theorem alwaysIAs_eq (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] (V : IProp GF)
    {r : GF.I} [HasRank V r] :
    alwaysIAs N P V = alwaysIGuar (Expr := Expr) (State := State) N P (TrProp.canon V) := by
  unfold alwaysIAs; rfl

theorem alwaysI_eq (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] :
    alwaysI N P = alwaysIGuar (Expr := Expr) (State := State) N P (TrProp.canon P) := by
  unfold alwaysI; rw [alwaysIAs_eq]

/-- `untilI N k q P Q`: `P` until `Q` on the obligation `k` (fraction `q`), read with the
canonical properties of its formulas, at the greater of their ranks. -/
@[irreducible]
def untilI (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF) {r r' : GF.I} [HasRank P r]
    [HasRank Q r'] : IProp GF :=
  untilIGuar (Expr := Expr) (State := State) (Rank.max r r') N k q P Q (TrProp.canon P)
    (TrProp.canon Q)

theorem untilI_eq (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF) {r r' : GF.I}
    [HasRank P r] [HasRank Q r'] :
    untilI N k q P Q = untilIGuar (Expr := Expr) (State := State) (Rank.max r r') N k q P Q
      (TrProp.canon P) (TrProp.canon Q) := by
  unfold untilI; rfl

/-- `finallyI N k q Q`: eventually `Q`, on the obligation `k`. -/
def finallyI (N : Namespace) (k : OblId) (q : Qp) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] :
    IProp GF :=
  untilI (Expr := Expr) (State := State) N k q iprop(True) Q

/-- A fulfilled until: `Q` holds and `k` is discharged. -/
@[irreducible]
def untilIDone (k : OblId) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] : IProp GF :=
  untilIDoneGuar (Expr := Expr) (State := State) r' k Q (TrProp.canon Q)

theorem untilIDone_eq (k : OblId) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] :
    untilIDone k Q = untilIDoneGuar (Expr := Expr) (State := State) r' k Q (TrProp.canon Q) := by
  unfold untilIDone; rfl

/-! ## Structure of `alwaysI` -/

section AlwaysStruct

instance alwaysIGuar_persistent (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : Persistent (alwaysIGuar N P G) :=
  alwaysIGuarAt_persistent s N P G

instance alwaysIAs_persistent (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (V : IProp GF) {r : GF.I} [HasRank V r] :
    Persistent (alwaysIAs (Expr := Expr) (State := State) N P V) := by
  rw [alwaysIAs_eq]; infer_instance

instance alwaysI_persistent (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] :
    Persistent (alwaysI (Expr := Expr) (State := State) N P) := by
  rw [alwaysI_eq]; infer_instance

/-- The formula has the rank of the handle of its invariant. -/
instance alwaysIGuarAt_hasRank (t : GF.I) (N : Namespace) (P : IProp GF) {s u : GF.I}
    [HasRank P s] [e : RankEq (Rank.succ s) u] (G : TrProp (EventCfg Expr State Event)) :
    HasRank (alwaysIGuarAt t N P G) u := by
  obtain ⟨rfl⟩ := e
  rw [alwaysIGuarAt_unfold]; infer_instance

instance alwaysIGuar_hasRank (N : Namespace) (P : IProp GF) {s t : GF.I} [HasRank P s]
    [RankEq (Rank.succ s) t] (G : TrProp (EventCfg Expr State Event)) :
    HasRank (alwaysIGuar N P G) t :=
  alwaysIGuarAt_hasRank s N P G

instance alwaysIAs_hasRank (N : Namespace) (P : IProp GF) {s t : GF.I} [HasRank P s]
    [RankEq (Rank.succ s) t] (V : IProp GF) {r : GF.I} [HasRank V r] :
    HasRank (alwaysIAs (Expr := Expr) (State := State) N P V) t := by
  rw [alwaysIAs_eq]; infer_instance

instance alwaysI_hasRank (N : Namespace) (P : IProp GF) {s t : GF.I} [HasRank P s]
    [RankEq (Rank.succ s) t] :
    HasRank (alwaysI (Expr := Expr) (State := State) N P) t := by
  rw [alwaysI_eq]; infer_instance

omit [StateInterp_gen Expr State Event (IProp GF)] in
theorem alwaysIGuar_inv (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : alwaysIGuar N P G ⊢ inv N P :=
  alwaysIGuarAt_inv s N P G

theorem alwaysIAs_inv (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] (V : IProp GF)
    {r : GF.I} [HasRank V r] : alwaysIAs (Expr := Expr) (State := State) N P V ⊢ inv N P := by
  rw [alwaysIAs_eq]; exact alwaysIGuar_inv N P _

theorem alwaysI_inv (N : Namespace) (P : IProp GF) {s : GF.I} [HasRank P s] :
    alwaysI (Expr := Expr) (State := State) N P ⊢ inv N P := by
  rw [alwaysI_eq]; exact alwaysIGuar_inv N P _

end AlwaysStruct

/-! ## Structure of `untilI` -/

section UntilStruct

instance untilIDone_persistent (k : OblId) (Q : IProp GF) {r' : GF.I} [HasRank Q r']
    [Persistent Q] : Persistent (untilIDone (Expr := Expr) (State := State) k Q) := by
  rw [untilIDone_eq]; infer_instance

/-- The persistent part has the rank of the handle of its obligation invariant. -/
instance untilIGuarPers_hasRank (s : GF.I) (N : Namespace) (k : OblId) (P : IProp GF)
    {r t : GF.I} [HasRank P r] [e : RankEq (Rank.succ r) t]
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) : HasRank (untilIGuarPers s N k P G₁ G₂) t := by
  obtain ⟨rfl⟩ := e
  unfold untilIGuarPers; infer_instance

omit [StateInterp_gen Expr State Event (IProp GF)] [Fairness.Assumptions Idx Expr State] in
/-- The persistent part, its content stored under any label, fits at the rank above the
label's. -/
theorem untilIGuarPers_fits (s : GF.I) (N : Namespace) (k : OblId) (P : IProp GF)
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) {c : Label GF.I (GRes GF.G) GF.F GF.U}
    [Stored (Obl.content k P (untilDischarged s k G₂)) c] :
    Fits (Rank.succ c.1) (untilIGuarPers s N k P G₁ G₂) := by
  have : HasRank (Obl.inv N k P (untilDischarged s k G₂)) (Rank.succ c.1) :=
    ⟨Obl.fits_inv N k P _⟩
  unfold untilIGuarPers
  exact HasRank.fits

/-- The formula has the rank of the handle of its obligation invariant. -/
instance untilIGuar_hasRank (s : GF.I) (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF)
    {r t : GF.I} [HasRank P r] [RankEq (Rank.succ r) t]
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) :
    HasRank (untilIGuar s N k q P Q G₁ G₂) t := by
  rw [untilIGuar_unfold]; infer_instance

/-- The formula at the rank of a handle of a content of the greater of the ranks of its
formulas. -/
instance untilI_hasRank (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF)
    {r r' m t : GF.I} [HasRank P r] [HasRank Q r'] [e₁ : RankEq (Rank.max r r') m]
    [e : RankEq (Rank.succ m) t] :
    HasRank (untilI (Expr := Expr) (State := State) N k q P Q) t := by
  obtain ⟨rfl⟩ := e₁
  obtain ⟨rfl⟩ := e
  rw [untilI_eq]
  exact ⟨HasRank.fits_of_le (P := untilIGuar (Expr := Expr) (State := State) (Rank.max r r') N k
    q P Q (TrProp.canon P) (TrProp.canon Q))
    (Rank.succ_le_of_lt (Rank.lt_of_le_of_lt (Rank.le_max_left r r') (Rank.lt_succ _)))⟩

instance finallyI_hasRank (N : Namespace) (k : OblId) (q : Qp) (Q : IProp GF) {r' t : GF.I}
    [HasRank Q r'] [RankEq (Rank.succ r') t] :
    HasRank (finallyI (Expr := Expr) (State := State) N k q Q) t := by
  unfold finallyI; infer_instance

instance untilIDoneGuar_hasRank (s : GF.I) (k : OblId) (Q : IProp GF) {r' : GF.I}
    [HasRank Q r'] (G₂ : TrProp (EventCfg Expr State Event)) :
    HasRank (untilIDoneGuar s k Q G₂) r' := by
  rw [untilIDoneGuar_unfold]; infer_instance

instance untilIDone_hasRank (k : OblId) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] :
    HasRank (untilIDone (Expr := Expr) (State := State) k Q) r' := by
  rw [untilIDone_eq]; infer_instance

/-! ### Fractions -/

instance untilI_fractional (N : Namespace) (k : OblId) (P Q : IProp GF) {r r' : GF.I}
    [HasRank P r] [HasRank Q r'] :
    Fractional (fun q => untilI (Expr := Expr) (State := State) N k q P Q) where
  fractional p q := by
    simp only [untilI_eq]
    exact (untilIGuar_fractional _ N k P Q _ _).fractional p q

instance untilI_asFractional (N : Namespace) (k : OblId) (q : Qp) (P Q : IProp GF) {r r' : GF.I}
    [HasRank P r] [HasRank Q r'] {ioΦ ioq} :
    AsFractional (untilI (Expr := Expr) (State := State) N k q P Q) ioΦ
      (fun q => untilI (Expr := Expr) (State := State) N k q P Q) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := untilI_fractional N k P Q

end UntilStruct

end Lantana

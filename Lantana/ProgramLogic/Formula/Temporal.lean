/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Formula.ModelUpdate
public import Lantana.ProgramLogic.GuaranteeRules
public import Lantana.Upstream.CodeBinders
public import Lantana.Upstream.CodeLabel

/-! # Temporal formulas over codes, at a level

The temporal formulas whose contents are codes of a level `L` of the formula layer, at every
knowledge `G : L.Know`, under the bound of the level and at its decoder at `G`. First the word of
the level for guarantees (`Level.guarAt`; the model update of a level is `Level.mupdAt` of
`Lantana/ProgramLogic/Formula/ModelUpdate.lean`), and the canonical trace property
of a code at a level of the registry (`Level.canon`): the meet of what the meaning of the code
guarantees at every knowledge, one trace property for all knowledges. Then the formulas, each a
token of `Lantana/ProgramLogic/Temporal.lean` at the label of the formula of a code, read with the
canonical properties of its codes: an always registered with a chosen trace property
(`Level.alwaysIAs`) and an always (`Level.alwaysI`), its instance at the canonical property; an
until (`Level.untilI`) with its persistent part (`Level.untilIPers`), a finally
(`Level.finallyI`); and the invariant over the state of an obligation (`Level.oblInv`), whose
content is a code of the connectives (`Obl.contentCode`). A token holds a label and no decoder, and its trace properties
are the same at every knowledge, so that a formula means the same at every knowledge: it has a
code (`HasCode`), and stands inside the code of another. Its rank is that of a handle, above the
rank of the level. The rules are `Lantana/ProgramLogic/Formula/TemporalRules.lean`.

## Main statements
`Level.guarAt`, `Level.canon`, `Level.guarAt_canon`, `Level.canon_le`,
`Obl.contentCode`, `Level.alwaysIAs`, `Level.alwaysI`, `Level.alwaysI_eq`, `Level.untilI`,
`Level.untilIPers`, `Level.finallyI`, `Level.oblInv`, `Level.alwaysIAs_hasCode`,
`Level.alwaysI_hasCode`, `Level.untilI_hasCode`, `Level.oblInv_hasCode` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula

open Iris Iris.BI Iris.ProofMode Lantana
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] {r : Ordinal.{2}}
  [InvIn GF (Form S A)] {Idx : Type} [ModelIn Idx B] {Expr State Event Val : Type}
  [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Language Expr State Event Val] [Crash Expr State Event Val]
  [Fairness.Assumptions Idx Expr State]

/-! ## The guarantee of a level, and the canonical property of a code -/

section Words
variable (L : Level S A B GF r)

/-- The guarantee of a level at the knowledge `G`, under its bound and at its decoder: whenever
`P` holds, the rest of the execution satisfies the trace property `T`, recorded at the level `s`
of the registry. -/
abbrev Level.guarAt (G : L.Know) (s : Ordinal.{0}) (P : iProp B GF)
    (T : TrProp (EventCfg Expr State Event)) : iProp B GF :=
  Lantana.guarAt L.bound (L.dec G) s P T

/-- The canonical trace property of the code `p` at the level `s` of the registry: the meet of
the trace properties that the meaning of `p` guarantees at `s` at every knowledge. It does not
depend on a knowledge, so that a token read with it means the same at every knowledge. -/
def Level.canon (s : Ordinal.{0}) (p : Code L) : TrProp (EventCfg Expr State Event) :=
  fun τ => ∀ T : {T : TrProp (EventCfg Expr State Event) //
    ∀ G : L.Know, ⊢ L.guarAt G s (p.pred G) T}, T.1 τ

end Words

/-! ## The canonical trace property -/

section Canon
variable {L : Level S A B GF r}

/-- At every knowledge, the meaning of a code guarantees its canonical property. -/
theorem Level.guarAt_canon (s : Ordinal.{0}) (p : Code L) {P : L.PredK} [h : p.Means P]
    (G : L.Know) : ⊢ L.guarAt G s (P G) (L.canon s p) := by
  obtain rfl := h.pred_eq
  exact (Lantana.guarAt_canon s (p.pred G)).trans (guarAt_weaken fun _ hτ T => hτ ⟨T.1, T.2 G⟩)

/-- The canonical property is below every trace property that the meaning of the code
guarantees at every knowledge. -/
theorem Level.canon_le {s : Ordinal.{0}} {p : Code L} {P : L.PredK} [h : p.Means P]
    {T : TrProp (EventCfg Expr State Event)} (hT : ∀ G, ⊢ L.guarAt G s (P G) T) :
    L.canon s p ⊆ T :=
  fun _ hτ => hτ ⟨T, fun G => by rw [h.pred_eq]; exact hT G⟩

/-- The canonical property is the greatest lower bound of what the meaning of the code
guarantees at every knowledge: through it, the guarantees of a code are complete up to
entailment. -/
theorem Level.guarAt_canon_complete (s : Ordinal.{0}) (p : Code L) {P : L.PredK} [p.Means P]
    (T : TrProp (EventCfg Expr State Event)) :
    (∀ G, ⊢ L.guarAt G s (P G) T) ↔ L.canon s p ⊆ T :=
  ⟨Level.canon_le, fun hT G => (L.guarAt_canon s p G).trans (guarAt_weaken hT)⟩

/-- Antitone in the level: what is guaranteed at a lower level is guaranteed at a higher one. -/
theorem Level.canon_anti {s t : Ordinal.{0}} (hst : s ≤ t) (p : Code L) :
    L.canon t p ⊆ (L.canon s p : TrProp (EventCfg Expr State Event)) :=
  fun _ hτ T => hτ ⟨T.1, fun G => (T.2 G).trans (guarAt_mono_level hst)⟩

end Canon

end Formula
end NoStepIndex

/-! ## The content of an obligation's invariant as a code -/

namespace Lantana

open Iris Iris.BI NoStepIndex NoStepIndex.Formula
open Lantana.Model
open Ordinals (Ordinal)

section Content
variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] {r : Ordinal.{2}} {L : Level S A B GF r} {TyCode : Type 3}
  {El : Type 3 → TyCode → Type 3} [Connectives L El] {Idx : Type} [ModelIn Idx B]

/-- The code of the content of an invariant over the obligation `k` (`Obl.content k`): a quarter
of the assignment of `k` and the code `p` while `k` is assigned, the discharge of `k` and the
code `p'` once it is discharged. It is built with the codes of the connectives; the predicates of
the obligation have the rank zero, and are native leaves. -/
abbrev Obl.contentCode (k : OblId) (p p' : Code L) : Code L :=
  (((Code.ofProp (OSat.assigned k (Qp.half (Qp.half 1)))).sep p).or
    ((Code.ofProp (OSat.discharged k)).sep p')).stated
    fun G => Obl.content k (p.pred G) (p'.pred G)

/-- The content code means the content of the meanings of its codes. -/
instance Obl.contentCode_means (k : OblId) {p p' : Code L} {P P' : L.PredK} [hp : p.Means P]
    [hp' : p'.Means P'] : (Obl.contentCode k p p').Means fun G => Obl.content k (P G) (P' G) :=
  ⟨by rw [← hp.pred_eq, ← hp'.pred_eq]⟩

end Content

end Lantana

/-! ## The formulas -/

namespace NoStepIndex
namespace Formula

open Iris Iris.BI Iris.ProofMode Lantana
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {Idx : Type} [ModelIn Idx B]
  {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

section Formulas
variable (L : Level S A B GF r)

/-! ### Always -/

/-- The always of the code `p` at the level `s`, in the namespace `N`, registered with the trace
property `T` in place of the canonical property of `p`: the invariant of the formula of `p`,
registered at `s` with `T`. -/
@[irreducible]
def Level.alwaysIAs (s : Ordinal.{0}) (N : Namespace) (p : Code L)
    (T : TrProp (EventCfg Expr State Event)) : iProp B GF :=
  alwaysIGuarAt s N ⟨r, p.form⟩ T

/-- An always registered with `T` is the token of an always at the label of its code. -/
theorem Level.alwaysIAs_eq (s : Ordinal.{0}) (N : Namespace) (p : Code L)
    (T : TrProp (EventCfg Expr State Event)) :
    L.alwaysIAs s N p T = alwaysIGuarAt s N ⟨r, p.form⟩ T := by
  unfold Level.alwaysIAs; rfl

/-- The always of the code `p` at the level `s`, in the namespace `N`: the always registered with
the canonical property of `p`. -/
@[irreducible]
def Level.alwaysI (s : Ordinal.{0}) (N : Namespace) (p : Code L) : iProp B GF :=
  L.alwaysIAs s N p (L.canon s p)

/-- An always is the always registered with the canonical property of its code. -/
theorem Level.alwaysI_eq (s : Ordinal.{0}) (N : Namespace) (p : Code L) :
    L.alwaysI s N p = L.alwaysIAs s N p (L.canon s p) := by
  unfold Level.alwaysI; rfl

/-! ### Until -/

section Until
variable {TyCode : Type 3} {El : Type 3 → TyCode → Type 3} [Connectives L El]

/-- The code of the content of the invariant of an until on the obligation `k` at the level `s`,
with left code `p` and right code `p'`: `p` while `k` is assigned; once it is discharged, the
registration at the discharge of the record of the canonical property of `p'`. -/
abbrev Level.untilContent (s : Ordinal.{0}) (k : OblId) (p p' : Code L) : Code L :=
  Obl.contentCode k p (Code.ofProp (untilDischarged s k (L.canon s p')))

/-- The decoder reads the label of the content of an until as the content of its obligation. -/
theorem Level.untilContent_dec (s : Ordinal.{0}) (k : OblId) (p p' : Code L) {P : L.PredK}
    [h : p.Means P] (G : L.Know) :
    L.dec G ⟨r, (L.untilContent s k p p').form⟩ =
      Obl.content k (P G) (untilDischarged s k (L.canon s p')) := by
  obtain rfl := h.pred_eq
  exact (L.untilContent s k p p').dec_form G

/-- The until on the obligation `k` at the level `s`, in the namespace `N`, with the fraction `q`
of the user's half of `k`: `p` until `p'`, read with their canonical properties; its invariant is
at the label of the formula of `L.untilContent s k p p'`. -/
@[irreducible]
def Level.untilI (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp) (p p' : Code L) :
    iProp B GF :=
  untilIGuar s N k q ⟨r, (L.untilContent s k p p').form⟩ (L.canon s p) (L.canon s p')

/-- The persistent part of `L.untilI s N k q p p'`: what is left without the share of the
assignment. -/
@[irreducible]
def Level.untilIPers (s : Ordinal.{0}) (N : Namespace) (k : OblId) (p p' : Code L) :
    iProp B GF :=
  untilIGuarPers s N k ⟨r, (L.untilContent s k p p').form⟩ (L.canon s p) (L.canon s p')

/-- The finally on the obligation `k`: eventually `p'`, the until of `True`. -/
abbrev Level.finallyI (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp) (p' : Code L) :
    iProp B GF :=
  L.untilI s N k q (Code.pure True) p'

/-- An until is the token of an until at the label of its content code. -/
theorem Level.untilI_eq (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp) (p p' : Code L) :
    L.untilI s N k q p p' =
      untilIGuar s N k q ⟨r, (L.untilContent s k p p').form⟩ (L.canon s p) (L.canon s p') := by
  unfold Level.untilI; rfl

/-- The persistent part of an until is the token's persistent part at the label of its content
code. -/
theorem Level.untilIPers_eq (s : Ordinal.{0}) (N : Namespace) (k : OblId) (p p' : Code L) :
    L.untilIPers s N k p p' =
      untilIGuarPers s N k ⟨r, (L.untilContent s k p p').form⟩ (L.canon s p) (L.canon s p') := by
  unfold Level.untilIPers; rfl

/-- An until is its share of the assignment and its persistent part. -/
theorem Level.untilI_unfold (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp)
    (p p' : Code L) :
    L.untilI s N k q p p' = iprop(Obl.assigned k q.half ∗ L.untilIPers s N k p p') := by
  rw [Level.untilI_eq, Level.untilIPers_eq, untilIGuar_unfold]

end Until

/-! ### The invariant of an obligation -/

section OblInv
variable {TyCode : Type 3} {El : Type 3 → TyCode → Type 3} [Connectives L El]

/-- The invariant over the state of the obligation `k` in the namespace `N`, with the code `p`
while `k` is assigned and `p'` once it is discharged: the existence of `k` and the handle of the
content code. -/
@[irreducible]
def Level.oblInv (N : Namespace) (k : OblId) (p p' : Code L) : iProp B GF :=
  iprop(OSat.elem k ∗ (Obl.contentCode k p p').handle ↑N)

/-- The invariant of an obligation is the existence of the obligation and the handle of its
content code. -/
theorem Level.oblInv_eq (N : Namespace) (k : OblId) (p p' : Code L) :
    L.oblInv N k p p' = iprop(OSat.elem k ∗ (Obl.contentCode k p p').handle ↑N) := by
  unfold Level.oblInv; rfl

end OblInv

end Formulas

/-! ## Persistence, fractions, ranks -/

section Structure
variable {L : Level S A B GF r} {s : Ordinal.{0}} {N : Namespace} {k : OblId} {p p' : Code L}
  {T : TrProp (EventCfg Expr State Event)}

/-- An always registered with a trace property is persistent. -/
instance Level.alwaysIAs_persistent : Persistent (L.alwaysIAs s N p T) := by
  rw [Level.alwaysIAs_eq]; infer_instance

/-- An always registered with a trace property has the rank of a handle, above the rank of the
level. -/
instance Level.alwaysIAs_hasRank {t : Ordinal.{2}} [RankEq (Rank.succ r) t] :
    HasRank (L.alwaysIAs s N p T) t := by
  rw [Level.alwaysIAs_eq]; infer_instance

/-- An always registered with a trace property holds the handle of its code. -/
theorem Level.alwaysIAs_handle : L.alwaysIAs s N p T ⊢ p.handle ↑N := by
  rw [Level.alwaysIAs_eq, Code.handle_eq]
  exact alwaysIGuarAt_inv s N _ _

/-- An always is persistent. -/
instance Level.alwaysI_persistent : Persistent (L.alwaysI s N p) := by
  rw [Level.alwaysI_eq]; infer_instance

/-- An always has the rank of a handle, above the rank of the level. -/
instance Level.alwaysI_hasRank {t : Ordinal.{2}} [RankEq (Rank.succ r) t] :
    HasRank (L.alwaysI s N p) t := by
  rw [Level.alwaysI_eq]; infer_instance

/-- An always holds the handle of its code. -/
theorem Level.alwaysI_handle : L.alwaysI s N p ⊢ p.handle ↑N := by
  rw [Level.alwaysI_eq]; exact Level.alwaysIAs_handle

variable {TyCode : Type 3} {El : Type 3 → TyCode → Type 3} [Connectives L El]

/-- The persistent part of an until is persistent. -/
instance Level.untilIPers_persistent : Persistent (L.untilIPers s N k p p') := by
  rw [Level.untilIPers_eq]; infer_instance

/-- The persistent part of an until has the rank of a handle. -/
instance Level.untilIPers_hasRank {t : Ordinal.{2}} [RankEq (Rank.succ r) t] :
    HasRank (L.untilIPers s N k p p') t := by
  rw [Level.untilIPers_eq]; infer_instance

/-- An until has the rank of a handle. -/
instance Level.untilI_hasRank {q : Qp} {t : Ordinal.{2}} [RankEq (Rank.succ r) t] :
    HasRank (L.untilI s N k q p p') t := by
  rw [Level.untilI_eq]; infer_instance

/-- An until is fractional in the share of the assignment. -/
instance Level.untilI_fractional : Fractional (fun q => L.untilI s N k q p p') where
  fractional q₁ q₂ := by
    simp only [Level.untilI_eq]
    exact (untilIGuar_fractional s N k _ _ _).fractional q₁ q₂

/-- An until at the fraction `q`, for the proof mode. -/
instance Level.untilI_asFractional {q : Qp} {ioΦ ioq} :
    AsFractional (L.untilI s N k q p p') ioΦ (fun q => L.untilI s N k q p p') ioq q where
  as_fractional := .rfl
  as_fractional_fractional := Level.untilI_fractional

/-- The invariant of an obligation is persistent. -/
instance Level.oblInv_persistent : Persistent (L.oblInv N k p p') := by
  rw [Level.oblInv_eq]; infer_instance

/-- The invariant of an obligation has the rank of a handle. -/
instance Level.oblInv_hasRank {t : Ordinal.{2}} [RankEq (Rank.succ r) t] :
    HasRank (L.oblInv N k p p') t := by
  rw [Level.oblInv_eq]; infer_instance

end Structure

/-! ## The codes of the formulas

A formula has the rank of a handle, which is not in the bound of the level, so that its code is
declared, by unfolding it to the handle of its code beside the predicates of the registry and of
the model, of the rank zero, under quantifiers over data. -/

section Codes
variable {L : Level S A B GF r} {Ops : TyOps.{2}} [Connectives L (Ty.El (Ops := Ops))]

/-- A done until has a code when its right formula has one. -/
instance _root_.Lantana.untilIDone_hasCode (k : OblId) (Q : iProp B GF) [HasCode L Q] :
    HasCode L (untilIDone k Q) := by
  rw [untilIDone_unfold]; infer_instance

variable [FragmentIn handles.{3} S] [Handles L]

/-- An always registered with a trace property has a code: the handle of its code beside the
records of the registry. -/
instance Level.alwaysIAs_hasCode (s : Ordinal.{0}) (N : Namespace) (p : Code L)
    (T : TrProp (EventCfg Expr State Event)) : HasCode L (L.alwaysIAs s N p T) := by
  rw [Level.alwaysIAs_eq, alwaysIGuarAt_unfold, Code.invAt_form]; infer_instance

/-- An always has a code. -/
instance Level.alwaysI_hasCode (s : Ordinal.{0}) (N : Namespace) (p : Code L) :
    HasCode L (L.alwaysI s N p) := by
  rw [Level.alwaysI_eq]; infer_instance

/-- The persistent part of an until has a code, as an always. -/
instance Level.untilIPers_hasCode (s : Ordinal.{0}) (N : Namespace) (k : OblId)
    (p p' : Code L) : HasCode L (L.untilIPers s N k p p') := by
  rw [Level.untilIPers_eq]; unfold untilIGuarPers; rw [Code.invAt_form]
  -- The body first: the search through the eight binders at once exceeds the default size.
  have (j j' q v : Nat) (st : HistEntry Expr State Event) (Ω : Obligations) (fu : Fuel)
      (o : ThreadId) : HasCode L iprop(regIdx j q (.until s N k (L.canon s p) (L.canon s p')) ∗
        regIdx j' q (.record s (L.canon s p)) ∗ histEvent q st ∗ OSat.elem k ∗
        (L.untilContent s k p p').handle ↑N ∗ eventObl v (q, Ω) k (.assigned fu o)) :=
    inferInstance
  infer_instance

/-- An until has a code: its share and its persistent part. -/
instance Level.untilI_hasCode (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp)
    (p p' : Code L) : HasCode L (L.untilI s N k q p p') := by
  rw [Level.untilI_unfold]; infer_instance

/-- The invariant of an obligation has a code. -/
instance Level.oblInv_hasCode (N : Namespace) (k : OblId) (p p' : Code L) :
    HasCode L (L.oblInv N k p p') := by
  rw [Level.oblInv_eq]; infer_instance

end Codes

end Formula
end NoStepIndex

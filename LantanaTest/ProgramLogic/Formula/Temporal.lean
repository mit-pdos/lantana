/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Formula.Temporal
public import Lantana.ProofMode.CodeBinders
public import Lantana.Prelude.Ordinal

/-! # Tests of the temporal formulas over codes

At a level of Lantana's universes with handles and the standard connectives, given as a
variable, over any language: the ranks of the formulas (that of a handle), their persistence and
fractions, their codes (`HasCode`), so that a formula is a leaf of the code of another, the
meaning of the content code of an obligation, the label of a code read by the decoder, and the
canonical property below what a code guarantees at every knowledge. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.Formula.Temporal
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex Formula Lantana
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  [Connectives L (Ty.El (Ops := TyOps.none.{2}))]
  {Idx : Type} [ModelIn Idx B] {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp) (p p' : Code L)

/-! ## Ranks, persistence and fractions -/

example : HasRank (L.alwaysI s N p) (Rank.succ r) := inferInstance
example : HasRank (L.untilI s N k q p p') (Rank.succ r) := inferInstance
example : HasRank (L.untilIPers s N k p p') (Rank.succ r) := inferInstance
example : HasRank (L.finallyI s N k q p') (Rank.succ r) := inferInstance
example : HasRank (L.oblInv N k p p') (Rank.succ r) := inferInstance

example : Persistent (L.alwaysI s N p) := inferInstance
example : Persistent (L.untilIPers s N k p p') := inferInstance
example : Persistent (L.oblInv N k p p') := inferInstance

example (q₁ q₂ : Qp) :
    L.untilI s N k (q₁ + q₂) p p' ⊣⊢ L.untilI s N k q₁ p p' ∗ L.untilI s N k q₂ p p' :=
  Level.untilI_fractional.fractional q₁ q₂

/-- An always holds the handle of its code. -/
example : L.alwaysI s N p ⊢ p.handle ↑N := Level.alwaysI_handle

/-! ## Codes of the formulas, and a formula inside the code of another -/

section Codes
variable [FragmentIn handles.{3} S] [Handles L]

example : HasCode L (L.alwaysI s N p) := inferInstance
example : HasCode L (L.untilI s N k q p p') := inferInstance
example : HasCode L (L.untilIPers s N k p p') := inferInstance
example : HasCode L (L.finallyI s N k q p') := inferInstance
example : HasCode L (L.oblInv N k p p') := inferInstance
example : HasCode L (untilIDoneGuar k (p.handle ↑N)) := inferInstance

/-- A finally under a binder over data, beside a pure proposition: a leaf of `code(…)`. -/
example : (code(∃ n : Nat, ⌜n = 0⌝ ∗ L.finallyI s N k 1 p') : Code L).Means
    fun _ => iprop(∃ n : Nat, ⌜n = 0⌝ ∗ L.finallyI s N k 1 p') :=
  inferInstance

/-- An always whose content holds an until and an obligation's invariant. -/
example : (code(L.untilI s N k q p p' ∗ L.oblInv N k p p') : Code L).Means
    fun _ => iprop(L.untilI s N k q p p' ∗ L.oblInv N k p p') :=
  inferInstance

example : HasCode L (L.alwaysI s N code(∃ n : Nat, ⌜n = 0⌝ ∗ L.finallyI s N k 1 p')) :=
  inferInstance

end Codes

/-! ## The content code of an obligation and the labels of codes -/

example {P P' : L.PredK} [p.Means P] [p'.Means P'] :
    (Obl.contentCode k p p').Means fun G => Obl.content k (P G) (P' G) :=
  inferInstance

/-- The meaning of the content code is the content of the meanings, by `rfl`. -/
example (G : L.Know) :
    (Obl.contentCode k p p').pred G = Obl.content k (p.pred G) (p'.pred G) :=
  rfl

example (G : L.Know) : L.dec G ⟨r, p.form⟩ = p.pred G := p.dec_form G

example (G : L.Know) {P : L.PredK} [p.Means P] :
    L.dec G ⟨r, (L.untilContent s k p p').form⟩ =
      Obl.content k (P G) (untilDischarged s k (L.canon s p')) :=
  L.untilContent_dec s k p p' G

/-! ## The canonical property -/

section Canon
variable {P : L.PredK} [p.Means P] {T : TrProp (EventCfg Expr State Event)}

example (G : L.Know) : ⊢ L.guarAt G s (P G) (L.canon s p) := L.guarAt_canon s p G

example (hT : ∀ G, ⊢ L.guarAt G s (P G) T) : L.canon s p ⊆ T := Level.canon_le hT

example : (∀ G, ⊢ L.guarAt G s (P G) T) ↔ L.canon s p ⊆ T := L.guarAt_canon_complete s p T

example {t : Ordinal.{0}} (hst : s ≤ t) :
    L.canon t p ⊆ (L.canon s p : TrProp (EventCfg Expr State Event)) :=
  Level.canon_anti hst p

end Canon

end LantanaTest.ProgramLogic.Formula.Temporal

end

/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Formula.TemporalRules
public import Lantana.ProofMode.CodeBinders
public import Lantana.Lib.Token
public import Lantana.Prelude.Ordinal

/-! # Tests of the rules of the temporal formulas over codes

At a level of Lantana's universes with handles and the standard connectives, given as a
variable, over any language, with no guarantee and no equation of the decoder written: an always
over a code with a binder over data allocated and its guarantee read; an until allocated with a
new obligation and discharged; a finally allocated and stored in an always; the invariant of an
obligation allocated and opened; and the guarantee of the shape of the flag, an always of an
until or a discharge, by the guarantee rules. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.Formula.TemporalRules
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex Formula Lantana
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  [Connectives L (Ty.El (Ops := TyOps.none.{2}))] [Component (GenMap TokenR) B]
  {Idx : Type} [ModelIn Idx B] {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  {s s' t : Ordinal.{0}} (N N' : Namespace) (G : L.Know)

/-! ## An always over a code with a binder -/

section Always
variable (γ : GName)

/-- A token and a number under a binder. -/
abbrev cell : Code L := code(∃ n : Nat, ⌜n = 0⌝ ∗ token γ)

/-- The always is allocated from the meaning of its code. -/
example : token γ ⊢ L.mupdAt G ⊤ ⊤ (L.alwaysI s N (cell γ)) := by
  iintro Ht
  iapply Level.alwaysI_alloc
  iexists 0
  iframe Ht
  ipureintro
  rfl

/-- Its guarantee at a higher level: the canonical property of its code at every position. -/
example (hst : s < t) :
    ⊢ L.guarAt G t (L.alwaysI s N (cell (L := L) γ)) (□ₜ L.canon s (cell γ)) :=
  Level.guar_alwaysI hst

/-- An always registered from the handle of its code. -/
example : (cell (L := L) γ).handle ↑N ⊢ L.mupdAt G ⊤ ⊤ (L.alwaysI s N (cell γ)) :=
  Level.alwaysI_register

end Always

/-! ## An until, allocated and discharged -/

/-- A new obligation below `par` becomes an until of the codes `a` and `b`, which is discharged
with the meaning of `b`; the meaning of `a` comes back. -/
example (par : Parent) (K D : OblIds) (ℓ : Layer) (μ : Measure) (a b : Code L) :
    Par.le par ℓ ⊢ Par.kids par K -∗ Par.bill par D -∗ a.pred G -∗ b.pred G -∗
      L.mupdAt G ⊤ ⊤ iprop(∃ k, Obl.discharged k ∗ a.pred G ∗ b.pred G) := by
  iintro Hl Kp HD Ha Hb
  imod Level.untilI_alloc par K D ℓ μ $$ Hl Kp HD with ⟨%k, %-, Kp, -, Kk, -, -, U⟩
  imod U $$ %⊤ %s %N %a %b Ha with U
  imod Level.untilI_discharge_mupd (E := ⊤) (P := a.pred) (Q := b.pred) par (K.insert k)
    Std.ExtTreeSet.mem_insert_self $$ Kp Kk U Hb with ⟨Ha, Hb, -, #D⟩
  imodintro
  iexists k
  iframe D Ha Hb

/-- The until's left meaning, read and put back. -/
example (k : OblId) (q : Qp) (a b : Code L) :
    L.untilI s N k q a b ⊢ L.fupdAt G ⊤ ⊤ (L.untilI s N k q a b) := by
  iintro U
  imod Level.untilI_acc (E := ⊤) (P := a.pred) $$ U with ⟨Ha, Hclose⟩
  iapply Hclose $$ Ha

/-! ## A finally stored in an always -/

section Finally
variable [FragmentIn handles.{3} S] [Handles L] (k : OblId) (b : Code L)

/-- A promise: a finally on `k`, or the discharge of `k`. -/
abbrev promise : Code L := code(L.finallyI s' N' k 1 b ∨ Obl.discharged k)

/-- The finally is made from the whole assignment of `k` and stored in an always. -/
example : Obl.assigned k 1 ⊢ L.mupdAt G ⊤ ⊤ (L.alwaysI s N (promise (s' := s') N' k b)) := by
  iintro Oa
  imod Level.finallyI_init s' N' b (E := ⊤) $$ Oa with F
  iapply Level.alwaysI_alloc
  ileft
  iexact F

end Finally

/-! ## The invariant of an obligation -/

section OblInv
variable (k : OblId) (γ : GName) (b : Code L)

/-- Allocated from half of the assignment and the left meaning, then opened with the other half,
which pins the assigned branch, and closed again. -/
example : Obl.assigned k 1 ∗ token γ ⊢
    L.fupdAt G ⊤ ⊤ iprop(L.oblInv N k (cell γ) b ∗ Obl.assigned k (Qp.half 1)) := by
  iintro ⟨Oa, Ht⟩
  icases (Obl.assigned_halves k).mp $$ Oa with ⟨Oa, Oa'⟩
  imod Level.oblInv_alloc_assigned (E := ⊤) N k (cell γ) b $$ Oa [Ht] with #I
  · iexists 0
    iframe Ht
    ipureintro
    rfl
  imod Level.oblInv_acc_assigned (E := ⊤) (Q := b.pred) $$ I with H
  icases H $$ %(Qp.half 1) Oa' with ⟨⟨Oa', Oa, Hc⟩, Hclose⟩
  imod Hclose $$ [Oa Hc] with -
  · iapply (Obl.variant_unfold k _ _).2
    ileft
    iframe Oa Hc
  imodintro
  iframe I Oa'

end OblInv

/-! ## The guarantee of the flag

An always at the level `s'` of an until at the level `s` of `PA` and `PB`, or the discharge with
`PB`, where `PA` and `PB` determine state predicates. -/

section Flag
variable [FragmentIn handles.{3} S] [Handles L] {φ ψ : State → ThreadPool Expr → Prop}
  (PA PB : iProp B GF) [HasRank PA Rank.zero] [HasRank PB Rank.zero] [StateFact PA φ]
  [StateFact PB ψ] (k : OblId) (q : Qp)

/-- The content of the flag. -/
abbrev flag : Code L := code(L.untilI s N' k q PA PB ∨ Obl.discharged k ∗ PB)

/-- The flag's guarantee by the rules: the until's from the state facts at every knowledge, the
discharge's from `True` and the state fact. -/
example (hs : s < s') (ht : s' < t) :
    ⊢ L.guarAt G t (L.alwaysI s' N (flag (L := L) (s := s) N' PA PB k q))
      (□ₜ ((TrProp.state φ Uₜ TrProp.state ψ) ∨ₜ (⌜True⌝ₜ ∧ₜ TrProp.state ψ))) := by
  refine Level.guar_alwaysI_valid ht fun G => ?_
  iapply guarAt_or $$ [] []
  · iapply Level.guar_untilI_valid hs (fun _ => guarAt_stateFact PA φ)
      (fun _ => guarAt_stateFact PB ψ)
  · iapply guarAt_sep $$ [] []
    · iapply guarAt_true
    · iapply guarAt_stateFact

end Flag

end LantanaTest.ProgramLogic.Formula.TemporalRules

end

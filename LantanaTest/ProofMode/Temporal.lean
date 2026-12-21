/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProofMode.Temporal
public import Lantana.ProofMode.CodeBinders
public import Lantana.Lib.Token
public import Lantana.Prelude.Ordinal

/-! # Tests of `iinv` on the temporal formulas over codes

At a level of Lantana's universes with handles and the standard connectives, given as a
variable, over any language: an always over a code with a binder over data, allocated, opened by
`iinv` at the meaning of its code with its binder destructed, and its guarantee read; an always
whose content holds a finally, opened to take the finally out and put it back; and the invariant
of an obligation opened by `iinv` at the variant of its codes. -/

@[expose] public noncomputable section

namespace LantanaTest.ProofMode.Temporal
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

/-- The always, allocated from the meaning of its code. -/
theorem cell_alloc : token γ ⊢ L.mupdAt G ⊤ ⊤ (L.alwaysI s N (cell γ)) := by
  iintro Ht
  iapply Level.alwaysI_alloc
  iexists 0
  iframe Ht
  ipureintro
  rfl

/-- `iinv` opens the always at the meaning of its code and destructs its binder; the token taken
out is put back at another number. -/
theorem cell_open :
    L.alwaysI s N (cell (L := L) γ) ⊢ L.fupdAt G ⊤ ⊤ iprop(∃ n : Nat, ⌜n = 0⌝) := by
  iintro #H
  iinv H with ⟨%n, %hn, Ht⟩ Hclose
  imod Hclose $$ [Ht]
  · iexists n
    iframe Ht
    ipureintro
    exact hn
  imodintro
  iexists n
  ipureintro
  exact hn

/-- The guarantee of the always at a higher level. -/
theorem cell_guar (hst : s < t) :
    ⊢ L.guarAt G t (L.alwaysI s N (cell (L := L) γ)) (□ₜ L.canon s (cell γ)) :=
  Level.guar_alwaysI hst

end Always

/-! ## An always whose content holds a finally -/

section Finally
variable [FragmentIn handles.{3} S] [Handles L] (k : OblId) (b : Code L)

/-- A promise: a finally on `k`, or the discharge of `k`. -/
abbrev promise : Code L := code(L.finallyI s' N' k 1 b ∨ Obl.discharged k)

/-- `iinv` takes the finally out of the always, and it is put back. -/
example : L.alwaysI s N (promise (L := L) (s' := s') N' k b) ⊢ L.fupdAt G ⊤ ⊤ emp := by
  iintro #H
  iinv H with (F | #D) Hclose
  · iapply Hclose
    ileft
    iexact F
  · iapply Hclose
    iright
    iexact D

end Finally

/-! ## The invariant of an obligation -/

section OblInv
variable (k : OblId) (γ : GName) (b : Code L)

/-- `iinv` opens the invariant of an obligation at the variant of its codes; with half of the
assignment, the discharged branch is excluded. -/
example : L.oblInv N k (cell γ) b ∗ Obl.assigned k (Qp.half 1) ⊢
    L.fupdAt G ⊤ ⊤ iprop(Obl.assigned k (Qp.half 1)) := by
  iintro ⟨#I, Oa⟩
  iinv I with V Hclose
  icases (Obl.variant_unfold k _ _).1 $$ V with (⟨Oa', Hc⟩ | ⟨#D, -⟩)
  · imod Hclose $$ [Oa' Hc] with -
    · iapply (Obl.variant_unfold k _ _).2
      ileft
      iframe Oa' Hc
    imodintro
    iexact Oa
  · iexfalso
    iapply Obl.assigned_discharged_false k _ $$ Oa D

end OblInv

end LantanaTest.ProofMode.Temporal

end

/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre
public import Lantana.BaseLogic.Model.Cut

/-! # The weakest precondition over a cut

`lwpCut b s i E e Φ` is the plain `lWP e @ s; i; E {{ Φ }}` over the invariant domain cut at
the rank `b` (`ModelGS.cut`), with a temporal layer that registers nothing
(`TemporalInterp.empty`): it opens only invariants below `b`, so it has a rank and can be stored
in an invariant, and it is run over the whole domain after lifting.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (Language EvContext)

variable {Expr State Event Val Ectx : Type} {GF : WorldSig}
variable [Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type}
  [Fairness.Assumptions Idx Expr State] [Crash Expr State Event Val]

/-- The temporal layer that holds nothing: the layer of a judgment over a cut. -/
@[reducible] def TemporalInterp.empty [ModelGS Idx GF] [TemporalGS Expr State Event GF]
    [StateInterp Expr State Event GF] : TemporalInterp Expr State Event GF :=
  ⟨iprop(emp)⟩

/-- `lWP e @ s; i; E {{ Φ }}` over the invariant domain cut at `b`, registering nothing. -/
def lwpCut [M : ModelGS Idx GF] [LantanaGS Expr State Event Val GF] (b : GF.I) (s : Stuckness)
    (i : ThreadId) (E : CoPset) (e : Expr) (Φ : Val → IProp GF) : IProp GF :=
  letI := M.cut b
  letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
  lWP e @ s; i; E {{ Φ }}

section Rules

variable [M : ModelGS Idx GF] [LantanaGS Expr State Event Val GF] {b : GF.I} {s : Stuckness}
  {i : ThreadId} {E : CoPset} {e : Expr} {Φ Ψ : Val → IProp GF}

theorem lwpCut_eq : lwpCut b s i E e Φ =
    (letI := M.cut b
     letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
     lWP e @ s; i; E {{ Φ }}) :=
  rfl

/-- One unfolding of `lwpCut`: `lwp.pre` over the cut, its recursive occurrences over the
same cut. -/
theorem lwpCut_unfold : lwpCut b s i E e Φ ⊣⊢
    (letI := M.cut b
     letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
     lwp.pre s (fun i E e Φ => lwpCut (M := M) b s i E e Φ) i E e Φ) :=
  letI := M.cut b
  letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
  lwp_unfold

end Rules

end Lantana

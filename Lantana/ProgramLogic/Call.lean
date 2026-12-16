/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPreRules

/-! # Calls of a call specification

A call of `J` is one step of `lWP[J]` (`lwp_call`, in `WeakestPre.lean`). Here the rules that
callers use: a call of a specification `C` contained in `J` (`lwp.CallSpec_gen.lwp_call_le`, and
`lwp_call_of_sub` by instance search, `lwp.CallSpec_gen.Sub`), whose weakest preconditions are at
the guarded hypothesis; and a call of a specification given by triples
(`lwp.CallSpec_gen.lwp_call_triples`): the index of the call, a mask that contains the mask of
the triple, the precondition with its callbacks at the guarded hypothesis, and the continuation
from the postcondition. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (ToVal toVal Language EvContext)
open scoped NoStepIndex.Lattice

section Lwp

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {G : GSig} {Nm K : Type _}
  [LogicG PROP G Nm K] {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterp_gen Expr State Event PROP]

namespace lwp.CallSpec_gen

variable {s : Stuckness} {C J : CallSpec_gen Expr Val PROP} {r g : lwp.Hyp_gen Expr Val PROP}
  {i : ThreadId} {E : CoPset} {e : Expr} {Φ : Val → PROP}

/-- **The call of a specification `C` contained in `J`**: a call that satisfies `C`, with the
weakest preconditions it mentions at the guarded hypothesis, satisfies `lWP[J]` at all
hypotheses. -/
theorem lwp_call_le (h : C ≤ J) :
    C.spec (lwp.judgment s J g g) i E e Φ ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  (C.mono_post fun _ => lwp_value').trans <| call_intro.trans <| (call_le h _).trans lwp_call

/-- `lwp_call_le` for a specification `C` contained in `J` by instance search. -/
theorem lwp_call_of_sub (C : CallSpec_gen Expr Val PROP) [h : C.Sub J] :
    C.spec (lwp.judgment s J g g) i E e Φ ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  lwp_call_le h.le

/-- **The call of a specification given by triples** contained in `J`: the caller gives the index
`a` of the call, at a mask that contains `M a`, the precondition with its callbacks at the guarded
hypothesis, and the continuation from the postcondition. -/
theorem lwp_call_triples {A : Type _} {pre : Hyp_gen Expr Val PROP → A → ThreadId → PROP}
    {call : A → Expr} {M : A → CoPset} {post : A → ThreadId → Val → PROP}
    {hpre : ∀ ⦃W W' : Hyp_gen Expr Val PROP⦄, (∀ a, W a ⊢ W' a) → ∀ a i, pre W a i ⊢ pre W' a i}
    (h : triples pre call M post hpre ≤ J) (a : A) (hE : M a ⊆ E)
    (hv : toVal (call a) = none) :
    pre (lwp.judgment s J g g) a i ∗ (∀ v, post a i v -∗ Φ v) ⊢
      lWP[J]⟨r, g⟩ (call a) @ s; i; E {{ Φ }} := by
  iintro ⟨Hpre, HΦ⟩
  iapply lwp_call_le h
  iexists a
  isplitl [Hpre]
  · iexact Hpre
  isplitr
  · ipureintro
    exact ⟨rfl, hE, hv⟩
  · iexact HΦ

end lwp.CallSpec_gen

end Lwp

end Lantana

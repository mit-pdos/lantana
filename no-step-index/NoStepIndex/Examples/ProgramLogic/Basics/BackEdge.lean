module

public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre

/-! # A back edge right after a return

Coinduction of the weakest precondition (`ProgramLogic/WeakestPre/WeakestPre.lean`), generic over
the language, the logic, the registry and the call specification. A loop `ctx e₀` reaches its head
again when
`e₀`, which is not a value, returns with no step of the context between (`hspec`), as on a
machine whose return lands on the head of the loop. The head is closed by the hypothesis of the
coinduction, which the continuation of `gwp_bind` cannot use and that of `gwp_bind_guarded` can,
since `e₀` takes a step before it returns.

`loop_pwp` is conditional: for a context that fills syntactically, `ctx v = ctx e₀` never holds,
and the file has no instance whose `e₀` returns. It shows the shape of the rule
`gwp_bind_guarded`, not a loop that returns. -/

@[expose] public section

namespace NoStepIndex
namespace Basics.BackEdge
open Iris BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {S : NSet Nm} {d : K → PROP} {J : CallSpec PROP Nm Expr Val} {E : NSet Nm}
  {Φ : Val → PROP}

/-- The loop satisfies every postcondition: its head is the candidate of the coinduction
(`pwp_pcoind`), reached from the return of `e₀` with no step between (`gwp_bind_guarded`). -/
theorem loop_pwp {ctx : Expr → Expr} [Context ctx] {e₀ : Expr} (he₀ : toVal e₀ = none)
    (hspec : ⊢ pwp S d J ⊥ E e₀ fun v => iprop(⌜ctx (ofVal v) = ctx e₀⌝)) :
    ⊢ pwp S d J ⊥ E (ctx e₀) Φ := by
  have h : ∀ a, iprop(⌜a = (E, ctx e₀, Φ)⌝) ⊢
      pwp S d J (fun a => iprop(⌜a = (E, ctx e₀, Φ)⌝)) a.1 a.2.1 a.2.2 := by
    intro a
    iintro %ha
    subst ha
    iapply gwp_bind_guarded ctx he₀
    isplitl
    · iapply gwp_of_pwp_bot
      iapply hspec
    · iintro %v %hv
      rw [hv]
      iapply gwp_base
      ipureintro
      rfl
  exact (pure_intro rfl).trans (pwp_pcoind h)

end Basics.BackEdge
end NoStepIndex

end

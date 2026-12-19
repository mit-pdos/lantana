module

public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre

/-! # A back edge right after a return

A test of `gwp_bind_guarded`, the bind whose continuation may use the hypothesis of the
coinduction of the weakest precondition (`ProgramLogic/WeakestPre/WeakestPre.lean`), generic over
the language, under every bound, at every decoder and against every call specification. A loop
`ctx e₀` reaches its head again when `e₀`, which is not a value, returns with no step of the
context between (`hspec`), as on a machine whose return lands on the head of the loop. The head is
closed by the hypothesis of the coinduction, which the continuation of `gwp_bind` cannot use and
that of `gwp_bind_guarded` can, since `e₀` takes a step before it returns.

`loop_pwp` is conditional: for a context that fills syntactically, `ctx v = ctx e₀` never holds,
and the file has no instance whose `e₀` returns. It shows the shape of the rule
`gwp_bind_guarded`, not a loop that returns. -/

@[expose] public section

namespace NoStepIndex
namespace Tests.ProgramLogic.WeakestPre.BackEdge
open Iris BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open ToVal (ofVal)
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG B GF State Val]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J : CallSpec B GF Expr Val} {E : NSet Name} {Φ : Val → iProp B GF}

/-- The loop satisfies every postcondition: its head is the candidate of the coinduction
(`pwp_pcoind`), reached from the return of `e₀` with no step between (`gwp_bind_guarded`). -/
theorem loop_pwp {ctx : Expr → Expr} [Context ctx] {e₀ : Expr} (he₀ : toVal e₀ = none)
    (hspec : ⊢ pwp β d J ⊥ E e₀ fun v => iprop(⌜ctx (ofVal v) = ctx e₀⌝)) :
    ⊢ pwp β d J ⊥ E (ctx e₀) Φ := by
  have h : ∀ a, iprop(⌜a = (E, ctx e₀, Φ)⌝) ⊢
      pwpConf β d J (fun a => iprop(⌜a = (E, ctx e₀, Φ)⌝)) a := by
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

end Tests.ProgramLogic.WeakestPre.BackEdge
end NoStepIndex

end

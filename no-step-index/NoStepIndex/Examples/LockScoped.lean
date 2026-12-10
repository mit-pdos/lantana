import NoStepIndex.Scoped.Instance
import NoStepIndex.Examples.Lock

/-! # Locks created at run time, in the logic of scopes

TODO docstring. -/

noncomputable section

namespace NoStepIndex
namespace LockScoped
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QBase QProp Cfg QIface acquireV releaseV taskWp fits_taskWp)
open Lock (newLockV incrV isLock newLock_spec isLock_alloc acquire_spec release_spec counterRes
  fits_counterRes)

variable {I : Type} [Rank I] {U : Type → Type}

/-! ## Scopes -/

/-- A scope: the lock instances a thread knows about, each a value and the proposition it
protects. -/
abbrev Scope (I : Type) [Rank I] (U : Type → Type) : Type := List (Val × QProp I U)

/-- Inclusion of the members of scopes. (Not an instance: `Scope I U` is a list.) -/
abbrev scopeLE (I : Type) [Rank I] (U : Type → Type) : LE (Scope I U) :=
  ⟨fun σ σ' => ∀ x ∈ σ, x ∈ σ'⟩

/-- The index of the logic: scopes, ordered by inclusion of their members. -/
abbrev scopeIndex (I : Type) [Rank I] (U : Type → Type) : BiIndex :=
  @BiIndex.mk (Scope I U) ⟨[]⟩ (scopeLE I U)
    (@Std.IsPreorder.mk _ (scopeLE I U) (fun _ _ h => h) (fun _ _ _ h₁ h₂ x hx => h₂ x (h₁ x hx)))

/-- The propositions of the logic of scopes: monotone predicates over scopes, valued in the
propositions of the tower. -/
abbrev SProp (I : Type) [Rank I] (U : Type → Type) : Type := MonPred (scopeIndex I U) (QProp I U)

/-- A configuration of the lifted judgment. -/
abbrev SCfg (I : Type) [Rank I] (U : Type → Type) : Type :=
  NSet (IName I) × Exp × (Val → SProp I U)

/-- An interface of the lifted judgment. -/
abbrev SIface (I : Type) [Rank I] (U : Type → Type) : Type :=
  Iface (SProp I U) (IName I) Exp Val

/-- A scope is below a scope that extends it. -/
theorem scope_le_cons (σ : Scope I U) (x : Val × QProp I U) :
    (scopeIndex I U).rel.le σ (x :: σ) :=
  fun _ hy => List.mem_cons_of_mem _ hy

/-- The order on scopes, unfolded. -/
theorem scope_le_iff {σ σ' : Scope I U} :
    (scopeIndex I U).rel.le σ σ' ↔ ∀ x ∈ σ, x ∈ σ' := Iff.rfl

/-! ## Knowing a lock -/

/-- `knows l P`: the value `l` is a lock protecting `P` in the current scope. -/
def knows (l : Val) (P : QProp I U) : SProp I U where
  monPred_at σ := iprop(⌜(l, P) ∈ σ⌝)
  monPred_mono h := pure_mono fun hm => h _ hm

/-- `knows l P`, at a scope. -/
theorem knows_at {l : Val} {P : QProp I U} {σ : Scope I U} :
    (knows l P).monPred_at σ = iprop(⌜(l, P) ∈ σ⌝) := rfl

/-- `knows l P` is persistent. -/
instance knows_persistent {l : Val} {P : QProp I U} : Persistent (knows l P) :=
  @MonPred.monPred_persistent _ _ _ _ fun σ =>
    inferInstanceAs (Persistent (iprop(⌜(l, P) ∈ σ⌝) : QProp I U))

end LockScoped
end NoStepIndex

end

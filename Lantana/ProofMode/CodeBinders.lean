/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Upstream.CodeBinders
public import NoStepIndex.ProofMode.CodeNotation

/-! # The binders of `code(…)` over data at the universe of the base

The package's notation (`NoStepIndex/ProofMode/CodeNotation.lean`) reads `code(∃ x : τ, p)`
and `code(∀ x : τ, p)` over a type of data `τ : Type e` as `Code.existsData fun x : τ => p` and
`Code.forallData fun x : τ => p`, whose base is in `Type (max d e)`. Lean solves `max ?d e` for
the universe of the base only when `e` is `0`: over a base in `Type 2`, a layer or a measure
(`Type 1`) leaves `max ?d 1 =?= 2` and fuel (`Type 2`) `max ?d 2 =?= 2`, and the code is refused.
Here an elaborator of the same two forms, tried before the package's, that gives `d` the universe
of the base: that of the expected type of codes, or, when it is not known, that of the level of
the code once its family is elaborated. Then `max d e` is that universe for every datum the base
holds, and nothing is written at the use. The code is the package's constant, so its meaning
(`Code.Means.existsData`), its printing and the package's laws are those of any code; over data in
`Type` it is the term that the package's elaborator gives. A binder over a type code is the
package's elaborator's.

With the codes of `∃` and `∀` over such data (`Lantana/Upstream/CodeBinders.lean`), imported here,
a leaf `iprop(∃ x : τ, P x)` of `code(…)` whose body has a code is a code too.

## Main statements
`elabCodeExistsData`, `elabCodeForallData` -/

public meta section

namespace Lantana
open Lean Elab Term Meta
open NoStepIndex.Formula

/-- Give the universe `d` the universe of the base of `ty`, when `ty` is a type of codes whose
level is in a known universe: `Level.{u, v} S A B GF r` has its base `B` in `Type v`. -/
def assignCodeBaseUniverse (d : Lean.Level) (ty : Expr) : TermElabM Unit := do
  let some L ← Code.levelOf? ty | return
  let ([_, v], _) ← Code.levelType L | return
  let v ← instantiateLevelMVars v
  unless v.hasMVar do discard <| isLevelDefEq d v

/-- A binder of `code(…)` over data, `x : τ` or `x` alone: the constant `data` applied to the
family `fun x : τ => p`, as the package's `Code.elabBinder` does, at the universe of the base.
The universe is read off the expected type before the family is elaborated, so that its leaves
are elaborated at it, and otherwise off the type of the code. A binder over a type code is left
to the package's elaborator. -/
def elabCodeDataBinder (data : Lean.Name) : TermElab := fun stx ety? => do
  let x : Term := ⟨stx[1]⟩
  let p : Term := ⟨stx[4]⟩
  let family ← if stx[2].isNone then `(fun $x => $p) else do
    let τ : Term := ⟨stx[2][1]⟩
    if ← Code.isTypeCode τ then throwUnsupportedSyntax
    `(fun ($x : $τ) => $p)
  tryPostponeIfNoneOrMVar ety?
  let d ← mkFreshLevelMVar
  if let some ety := ety? then assignCodeBaseUniverse d ety
  let e ← elabAppArgs (.const data [d, ← mkFreshLevelMVar]) #[] #[.stx family] ety?
    (explicit := false) (ellipsis := false)
  if (← instantiateLevelMVars d).hasMVar then assignCodeBaseUniverse d (← inferType e)
  ensureHasType ety? e

/-- `code_exists% x : τ, p` over data: the package's `Code.existsData` at the universe of the
base. -/
@[term_elab NoStepIndex.Formula.Code.codeExists]
def elabCodeExistsData : TermElab := elabCodeDataBinder ``Code.existsData

/-- `code_forall% x : τ, p` over data: the package's `Code.forallData` at the universe of the
base. -/
@[term_elab NoStepIndex.Formula.Code.codeForall]
def elabCodeForallData : TermElab := elabCodeDataBinder ``Code.forallData

end Lantana

end

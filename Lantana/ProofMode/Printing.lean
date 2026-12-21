/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.PrettyPrinter.Delaborator

/-! # What the delaborators share

* A delaborator abbreviates a term only after comparing it with the term the notation stands
  for (`isTerm`): definitional equality at reducible and instance transparency, with no
  metavariable assigned.
* The arguments of an application are found by the names of the parameters of its constant
  (`appUpTo?`, `argOf?`, `withParam`), so that no delaborator holds a position.

## Main statements
`isTerm`, `appUpTo?`, `argOf?`, `withParam`, `withPath` -/

public meta section

namespace Lantana.Printing
open Lean Meta PrettyPrinter Delaborator SubExpr

/-- Whether `e` is the term that `w` builds: definitionally equal, unfolding reducible definitions
and instances only, with no metavariable of `e` assigned. -/
def isTerm (e : Expr) (w : MetaM Expr) : MetaM Bool :=
  withNewMCtxDepth <| withTransparency .instances do
    try isDefEq e (← w) catch _ => return false

/-! ## The arguments of an application -/

/-- The names of the parameters of the constant `c`, as its type binds them, without their macro
scopes. -/
def paramNames (c : Lean.Name) : MetaM (Array Lean.Name) := do
  let mut ty := (← getConstInfo c).type
  let mut r := #[]
  while ty.isForall do
    r := r.push ty.bindingName!.eraseMacroScopes
    ty := ty.bindingBody!
  return r

/-- The position of the parameter `x` of the constant `c`. -/
def paramIdx? (c x : Lean.Name) : MetaM (Option Nat) :=
  return (← paramNames c).findIdx? (· == x)

/-- The arguments of `e`, when it is the constant `c` applied up to its parameter `last` and to no
more. -/
def appUpTo? (c last : Lean.Name) (e : Expr) : MetaM (Option (Array Expr)) := do
  unless e.isAppOf c do return none
  let some n ← paramIdx? c last | return none
  return if e.getAppNumArgs == n + 1 then some e.getAppArgs else none

/-- The argument of the parameter `x` in the arguments `args` of an application of `c`. -/
def argOf? (c x : Lean.Name) (args : Array Expr) : MetaM (Option Expr) := do
  let some n ← paramIdx? c x | return none
  return args[n]?

/-- Run `d` at the argument of the parameter `x` of the application of `c` being printed. -/
def withParam {α : Type} (c x : Lean.Name) (d : DelabM α) : DelabM α := do
  let some n ← paramIdx? c x | failure
  withNaryArg n d

/-- Run `d` at the subterm at the path of argument positions. -/
def withPath {α : Type} (d : DelabM α) : List Nat → DelabM α
  | [] => d
  | n :: ns => withNaryArg n (withPath d ns)

end Lantana.Printing

end

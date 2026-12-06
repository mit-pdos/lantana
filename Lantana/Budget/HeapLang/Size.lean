/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Syntax

/-! # The size of HeapLang code

`Exp.size e` counts the nodes of `e` that are not values or variables; a closure that is applied
where it is written counts with its body (`Val.bodySize`).  A step of straight code makes the
size smaller.  The gas tactics choose the sizes they record with it; no rule depends on it.
See `docs/budget.md`, §7. -/

@[expose] public section

namespace Lantana.HeapLang

mutual
/-- The size of code: one for each node that is not a value or a variable, and the body of a
closure that is applied where it is written; `case` counts two, as its step makes the application
of a branch, and `fork e` counts one, as `e` runs in the forked thread. -/
def Exp.size : Exp → Nat
  | .val _ => 0
  | .var _ => 0
  | .rec_ _ _ e => e.size + 1
  | .app (.val v) e₂ => v.bodySize + e₂.size + 1
  | .app e₁ e₂ => e₁.size + e₂.size + 1
  | .unOp _ e => e.size + 1
  | .binOp _ e₁ e₂ => e₁.size + e₂.size + 1
  | .if e₀ e₁ e₂ => e₀.size + max e₁.size e₂.size + 1
  | .pair e₁ e₂ => e₁.size + e₂.size + 1
  | .fst e => e.size + 1
  | .snd e => e.size + 1
  | .injL e => e.size + 1
  | .injR e => e.size + 1
  | .case e₀ e₁ e₂ => e₀.size + max e₁.size e₂.size + 2
  | .allocN e₁ e₂ => e₁.size + e₂.size + 1
  | .free e => e.size + 1
  | .load e => e.size + 1
  | .store e₁ e₂ => e₁.size + e₂.size + 1
  | .cmpXchg e₀ e₁ e₂ => e₀.size + e₁.size + e₂.size + 1
  | .xchg e₁ e₂ => e₁.size + e₂.size + 1
  | .faa e₁ e₂ => e₁.size + e₂.size + 1
  | .fork _ => 1
  | .label _ e => e.size + 1
  | .chooseNat => 1

/-- The size of the body of a closure. -/
def Val.bodySize : Val → Nat
  | .rec_ _ _ e => e.size
  | _ => 0
end

end Lantana.HeapLang

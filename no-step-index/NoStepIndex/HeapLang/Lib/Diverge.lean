module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # A program that runs forever

Iris-Lean's `diverge` (`Iris.HeapLang.Lib.Diverge`) at a signature `S`: the function that calls
itself at its argument, forever. Its weakest precondition holds at every postcondition, `False`
among them, as it returns no value (`wp_diverge`, Iris-Lean's statement). The proof is the
coinduction of the weakest precondition (`wp_cofix`) where Iris-Lean has Löb induction
(`iloeb`): the coinduction hypothesis is the goal itself, usable after the step of the call.

The total weakest precondition has no rule for `diverge v`: the program does not terminate, and a
total weakest precondition of it, closed at the full mask, would make it terminate
(`Sig.twpAt_total`). Beside Iris-Lean's rule: it is stated at a knowledge `G`, and it has no
`Stuckness` argument, as the weakest precondition of this logic is the one that does not get
stuck.

## Main statements
`wp_diverge` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.Diverge
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Val)
open HeapLangNotation
open scoped Sig

/-- Call itself at the argument, forever. -/
def diverge : Val := hl_val(rec diverge v := diverge v)

variable {S : Sig} {G : S.Know}

/-- `diverge v` is safe and returns no value: its weakest precondition holds at every
postcondition. -/
theorem wp_diverge (E : NSet Name) (Φ : Val → S.iProp) (v : Val) :
    ⊢ WP hl(v(&diverge) v(&v)) @ G ; E {{ Φ }} := by
  wp_cofix as IH
  wp_lam
  iapply IH

end HeapLang.Diverge
end NoStepIndex

end

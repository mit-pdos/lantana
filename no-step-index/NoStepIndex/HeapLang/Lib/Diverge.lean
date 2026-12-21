module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # A program that runs forever

Iris-Lean's `diverge` (`Iris.HeapLang.Lib.Diverge`). Its weakest precondition holds at every
postcondition (`wp_diverge`), by `wp_cofix` where Iris-Lean uses Löb induction (`iloeb`). -/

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

theorem wp_diverge (E : NSet Name) (Φ : Val → S.iProp) (v : Val) :
    ⊢ WP hl(&diverge &v) @ G ; E {{ Φ }} := by
  wp_cofix as IH
  wp_lam
  iapply IH

end HeapLang.Diverge
end NoStepIndex

end

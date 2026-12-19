module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # A total triple at every signature

The total weakest precondition of a signature, `WP e @ G ; E [{ v, Q }]`, takes the notation and
tactics of the partial one: a countdown loop by induction, as a total triple at every knowledge
(`countdown_spec`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Interface.Total
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig

variable {S : Sig}

/-! ## A countdown loop -/

/-- Count the cell `l` down to zero. -/
def countdown : Val :=
  hl_val(rec f l := let n := !l; if n = #0 then #() else (l ← n - #1; f l))

theorem countdown_spec {E : NSet Name} (n : Nat) (l : Loc) :
    [{ l ↦# (n : Int) }] hl(&countdown #l) @ E [{ RET hl_val(#()); l ↦# (0 : Int) }] := by
  wp_start
  induction n with
  | zero =>
    iintro %Φ Hl HΦ
    wp_rec
    wp_load
    wp_pures
    iapply HΦ $$ Hl
  | succ k ih =>
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
    iintro %Φ Hl HΦ
    wp_rec
    wp_load
    wp_pures
    isimp only [hdec]
    wp_store
    wp_pures
    iapply ih $$ Hl HΦ

end Tests.Interface.Total
end NoStepIndex

end

module

public import NoStepIndex.HeapLang.Sig.Claims
public import NoStepIndex.HeapLang.Sig.Triple

/-! # A family of triple claims, known together

Two programs that count a cell down by turns, each calling the other: their triple claims are
known together by coinduction over the family (`Sig.known_cofix_map_pure_step_triple`), stated for
every member so that the families are found from the statement (`member_known`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Interface.ClaimFamily
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig

/-- The member `b`: on `(l, (f, g))`, return if `l` holds `0`, else decrement it and call the other
member, `g` for `true`, `f` for `false`. -/
def member : Bool → Val
  | true => hl_val(λ p, let n := !fst(p); if n = #0 then #() else (fst(p) ← n - #1; snd(snd(p)) p))
  | false => hl_val(λ p, let n := !fst(p); if n = #0 then #() else (fst(p) ← n - #1; fst(snd(p)) p))

/-- The body of the member `b` on the argument `a`. -/
def memberBody (a : Val) : Bool → Exp
  | true => hl(let n := !fst(&a); if n = #0 then #() else
      (fst(&a) ← n - #1; snd(snd(&a)) &a))
  | false => hl(let n := !fst(&a); if n = #0 then #() else
      (fst(&a) ← n - #1; fst(snd(&a)) &a))

theorem member_beta (a : Val) (b : Bool) : hl(&(member b) &a) -ᵖ-> memberBody a b := by
  cases b <;> pure_step

/-- The argument of both members: the cell `l` and the two members. -/
abbrev pairArg (l : Loc) : Val :=
  hl_val((#l, (&(member true), &(member false))))

variable {S : Sig}

theorem member_known (l : Loc) :
    ∀ b, ⊢@{S.iProp} known({{ ∃ n : Int, ⌜0 ≤ n⌝ ∗ l ↦ hl_val(#n) }}
      hl(&(member b) &(pairArg l)) {{ _u, l ↦ hl_val(#0) }}) := by
  refine Sig.known_cofix_map_pure_step_triple (fun G _ IH b => ?_) (member_beta _)
  wp_start
  iintro %Φ ⟨-, %n, %hn, Hl⟩ HΦ
  ihave Hc := IH (!b)
  obtain rfl | hpos := (show n = 0 ∨ 0 < n by omega)
  all_goals
    cases b <;> simp only [Bool.not_true, Bool.not_false] <;> unfold memberBody <;> wp_pures <;>
      wp_load <;> wp_pures
  · iapply HΦ $$ Hl
  · iapply HΦ $$ Hl
  all_goals
    wp_store
    wp_pures
    wp_apply Sig.known_wp_triple $$ Hc [Hl] HΦ
    iexists n - 1
    iframe Hl
    ipureintro; omega

end Tests.Interface.ClaimFamily
end NoStepIndex

end

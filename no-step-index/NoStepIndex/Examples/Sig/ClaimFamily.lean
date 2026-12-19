module

public import NoStepIndex.HeapLang.Sig.Claims
public import NoStepIndex.HeapLang.Sig.Triple

/-! # A family of triple claims, known together

Two programs count a cell down to `0` by turns: the member `b` of the pair, on the argument
`(l, (f, g))`, returns if the cell `l` holds `0`, and else decrements it and calls the other
member on the same argument, `g` for `true` and `f` for `false` (`member`). The claim of each is a
triple claim, from the cell at a natural number to the cell at `0`. The proof of each runs the
claim of the other, so the two are known together, by coinduction over the family of both
(`Sig.known_cofix_map_pure_step_triple`). The theorem is stated for every member
(`member_known`), so that the families of the masks, the programs, the preconditions and the
postconditions are found from the statement; the steps of the members to their bodies are given
(`member_beta`). A program calls the first member on a cell at `3` and reads `0`, at every
generated knowledge (`countdown_spec`), and is closed by the adequacy of a triple at what is known
(`countdown_adequate`).

## Main statements
`member_known`, `countdown_spec`, `countdown_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Interface.ClaimFamily
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig

/-- The member `b` of the pair: on `(l, (f, g))`, return if the cell `l` holds `0`, and else
decrement it and call the other member on the same argument, `g` for `true`, `f` for `false`. -/
def member : Bool → Val
  | true => hl_val(λ p, let n := !fst(p); if n = #0 then #() else (fst(p) ← n - #1; snd(snd(p)) p))
  | false => hl_val(λ p, let n := !fst(p); if n = #0 then #() else (fst(p) ← n - #1; fst(snd(p)) p))

/-- The body of the member `b` on the argument `a`. -/
def memberBody (a : Val) : Bool → Exp
  | true => hl(let n := !fst(v(&a)); if n = #0 then #() else
      (fst(v(&a)) ← n - #1; snd(snd(v(&a))) v(&a)))
  | false => hl(let n := !fst(v(&a)); if n = #0 then #() else
      (fst(v(&a)) ← n - #1; fst(snd(v(&a))) v(&a)))

/-- The member `b` on `a` steps purely to its body. -/
theorem member_beta (a : Val) (b : Bool) : hl(v(&(member b)) v(&a)) -ᵖ-> memberBody a b := by
  cases b <;> pure_step

/-- The argument of both members: the cell `l` and the two members. -/
abbrev pairArg (l : Loc) : Val :=
  hl_val((#l, (&(member true), &(member false))))

variable {S : Sig}

/-- Each member counts the cell down to `0`, from a natural number: both claims at once, since
each member calls the other. -/
theorem member_known (l : Loc) :
    ∀ b, ⊢@{S.iProp} known({{ ∃ n : Int, ⌜0 ≤ n⌝ ∗ l ↦ hl_val(#n) }}
      hl(v(&(member b)) v(&(pairArg l))) {{ _u, l ↦ hl_val(#0) }}) := by
  refine Sig.known_cofix_map_pure_step_triple (fun G _ IH b => ?_) (member_beta _)
  iintro - ⟨%n, %hn, Hl⟩
  ihave Hc := IH (!b) $$ []
  · iempintro
  obtain rfl | hpos := (show n = 0 ∨ 0 < n by omega)
  all_goals
    cases b <;> simp only [Bool.not_true, Bool.not_false] <;> unfold memberBody <;> wp_pures <;>
      wp_load <;> wp_pures
  · iexact Hl
  · iexact Hl
  all_goals
    wp_store
    wp_pures
    wp_apply Sig.known_wp_triple $$ Hc [Hl]
    · iexists n - 1
      iframe Hl
      ipureintro; omega
    iintro %u Hl
    iexact Hl

/-- The program: allocate a cell at `3`, call the first member on it, and read it. -/
def countdown : Exp :=
  hl(let l := ref(#3); v(&(member true)) (l, (v(&(member true)), v(&(member false)))); !l)

/-- The program reads `0`, at every generated knowledge, where the claim of the first member is a
claim of the knowledge. -/
theorem countdown_spec {G : S.Know} [S.Generated G] :
    {{ emp }} countdown @ G ; ⊤ {{ v, RET v; ⌜v = hl_val(#0)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold countdown
  wp_alloc l with Hl
  wp_pures
  ihave Hc := member_known (S := S) l true
  ihave Hc := Sig.known_le (G := G) _ $$ Hc
  wp_apply Sig.known_wp_triple $$ Hc [Hl] with %u Hl
  · iexists 3
    iframe Hl
    ipureintro; omega
  wp_pures
  wp_load
  iapply HΦ
  ipureintro; rfl

/-- The program is safe from every state and reads `0`. -/
theorem countdown_adequate (σ : State) : Adequate countdown σ (fun v => v = hl_val(#0)) :=
  Sig.triple_adequacy (S := heapSig) countdown_spec σ

end Examples.Interface.ClaimFamily
end NoStepIndex

end

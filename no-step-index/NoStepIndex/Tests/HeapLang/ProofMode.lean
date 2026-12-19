module

public import NoStepIndex.HeapLang.HeapLang

/-! # The proof mode of HeapLang

The specification of the tactics of `HeapLang/Tactics.lean` and of `wp_cofix`: one example per
tactic and kind of goal, at an explicit bound `β`, decoder `d`, call specification `J` and
coinduction hypotheses `r g`, for the weakest precondition `gwp`, the partial `pwp` (the case of
the empty `r`) and the total `twp`: pure steps (with a test that is not of literals, decided by
`omega` from the context, and a substitution into an assertion), the heap (with reads at an owned
fraction and at a persistent points-to in the intuitionistic context), arrays (the allocation of
`n` locations, at a count whose positivity `omega` proves or leaves as a goal, and the loads and
stores at an offset, at a list and at a vector), binding and the application of a specification
(with its side conditions after the rule is applied, its instances once the hypotheses given fix
their inputs, its Lean premises left open after the main goals, and its premises `True` and `emp`
closed), also after the pure steps that `wp_smart_apply` takes, the
first step of a claim (`pure_step`), coinduction, and Iris-Lean's `iinv` at the invariants of the
package, at a masked update and at an atomic expression. At a value the tactics leave the
postcondition under the masked update of the goal's mask, as Iris's do, and the proof mode goes
through that update: `iapply HΦ`, `iexact`, `ipureintro`, `iframe` (`Model/Inv/FUpd.lean`). A
step, a bind at the empty `r` and an application leave the continuation at the hypotheses `g g`,
where the coinduction hypothesis is usable. The refusals of the tactics are in
`ProofModeErrors.lean`. -/

@[expose] public section

namespace NoStepIndex
namespace Tests.HeapLang.ProofMode
open Iris BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language.Notation
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapLangIn B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J : CallSpec B GF Exp Val} {E : NSet Name} {r g : Conf B GF Exp Val → iProp B GF}

/-! ## Pure steps -/

/-- The successor, a named function. -/
def succ : Val := hl_val(λ x, x + #1)

/-- The pure tactics one by one, at `gwp`. -/
example : ⊢ gwp β d J r g E
    hl(let x := #1; let y := x + #2; if y = #3 then (x, y) else (#0, #0))
    (fun v => iprop(⌜v = hl_val((#1, #3))⌝)) := by
  wp_let
  wp_op
  wp_let
  wp_op
  wp_if
  wp_pair
  ipureintro
  rfl

/-- `wp_pures` at `twp`. -/
example : ⊢ twp β d E hl(let x := #1; let y := x + #2; if y = #3 then (x, y) else (#0, #0))
    (fun v => iprop(⌜v = hl_val((#1, #3))⌝)) := by
  wp_pures
  ipureintro
  rfl

/-- `wp_pures` at `pwp`. -/
example : ⊢ pwp β d J g E hl(let x := #1; x + #1) (fun v => iprop(⌜v = hl_val(#2)⌝)) := by
  wp_pures
  ipureintro
  rfl

/-- `wp_pure e` at the subexpression `e`, then the next pure step. -/
example : ⊢ gwp β d J r g E hl((#1 + #2) + (#3 + #4)) (fun v => iprop(⌜v = hl_val(#10)⌝)) := by
  wp_pure (#3 + #4)
  wp_pure
  wp_pure +!failOnUnsolved
  ipureintro
  rfl

/-- A side condition that the solver does not close is left as a goal, before the main goal. -/
example (v : Val) (h : v = hl_val(#1)) (Φ : Val → iProp B GF)
    (HΦ : ⊢ Φ ((Iris.HeapLang.BinOp.eval .plus v hl_val(#1)).getD v)) :
    ⊢ gwp β d J r g E hl(v(&v) + #1) Φ := by
  wp_pure
  · subst h
    rfl
  · iapply HΦ

/-- `wp_expr_simp` simplifies the substitution of a β-step written out; `wp_finish` leaves the
postcondition at a value. -/
example : ⊢ gwp β d J r g E (Exp.subst (.named "x") hl_val(#1) (.var "x"))
    (fun v => iprop(⌜v = hl_val(#1)⌝)) := by
  wp_expr_simp
  wp_finish
  ipureintro
  rfl

-- After a β-step the substitution goes into an assertion (`subst_assert`) and leaves the stuck
-- expression (`subst_stuck`), formers that are definitions: the goal shows no `Exp.subst`.
/--
trace: B : Type
inst✝³ : UCMRA B
GF : Type 1 → Type 1
inst✝² : (X : Type 1) → UCMRA (GF X)
U : Type 1 → Type 1
inst✝¹ : InvIn GF U
inst✝ : HeapLangIn B
β : Bound Ordinal
d : Label Ordinal B GF U → iProp B GF
J : CallSpec B GF Exp Val
E : NSet Name
r g : Conf B GF Exp Val → iProp B GF
Φ : Val → iProp B GF
H : ⊢ gwp β d J g g E hl(assert((#1 = #1)); &Exp.stuck) Φ
⊢
  ⊢ gwp β d J g g E hl(assert((#1 = #1)); &Exp.stuck) Φ
-/
#guard_msgs (whitespace := lax) in
example (Φ : Val → iProp B GF) (H : ⊢ gwp β d J g g E hl(assert(#1 = #1); &Exp.stuck) Φ) :
    ⊢ gwp β d J r g E hl((λ x, assert(x = #1); &Exp.stuck) #1) Φ := by
  wp_pures
  trace_state
  iapply H

/-- A call of a named function (`wp_rec`), a sequence and projections. -/
example : ⊢ gwp β d J r g E hl(v(&succ) #41; fst((#1, #2)) + snd((#3, #4)))
    (fun v => iprop(⌜v = hl_val(#5)⌝)) := by
  wp_rec
  wp_op
  wp_seq
  wp_pair
  wp_proj
  wp_pures
  ipureintro
  rfl

/-- An injection and a match, at `twp`. -/
example : ⊢ twp β d E hl(match injl(#1) with | injl(x) => x + #1 | injr(y) => #0)
    (fun v => iprop(⌜v = hl_val(#2)⌝)) := by
  wp_inj
  wp_match
  wp_op
  ipureintro
  rfl

/-- A closure and its call. -/
example : ⊢ gwp β d J r g E hl((λ x, x) #7) (fun v => iprop(⌜v = hl_val(#7)⌝)) := by
  wp_closure
  wp_lam
  ipureintro
  rfl

/-- A test that is not of literals, decided by `omega` from the context: the test of a count
`((k + 1 : Nat) : Int) = 0`, and an order from a hypothesis. -/
example (k : Nat) (x : Int) (hx : 7 ≤ x) (Φ : Val → iProp B GF) :
    Φ hl_val(#x) ⊢
      twp β d E hl(if #(((k + 1 : Nat) : Int)) = #0 then #0 else if #x < #5 then #0 else #x) Φ := by
  iintro HΦ
  wp_pures
  iexact HΦ

/-- A test that the context does not decide stays; after a case split, `wp_expr_simp` decides
it. -/
example (x : Int) (Φ : Val → iProp B GF) (H₀ : ⊢ Φ hl_val(#0)) (H₁ : ⊢ Φ hl_val(#x)) :
    ⊢ twp β d E hl(if #x = #0 then #0 else #x) Φ := by
  wp_pures
  by_cases hx : x = 0
  · wp_expr_simp
    wp_pures
    iapply H₀
  · wp_expr_simp
    wp_pures
    iapply H₁

/-- `wp_value` at a value: the postcondition under the masked update of the mask. -/
example (Φ : Val → iProp B GF) (v : Val) : Φ v ⊢ gwp β d J r g E (ToVal.ofVal v : Exp) Φ := by
  iintro HΦ
  wp_value
  iexact HΦ

/-- `wp_value` at a postcondition that is a weakest precondition. -/
example (v : Val) (Φ : Val → iProp B GF) :
    gwp β d J r g E hl(#1 + #1) Φ ⊢
      gwp β d J r g E (ToVal.ofVal v : Exp) (fun _ => gwp β d J r g E hl(#1 + #1) Φ) := by
  iintro H
  wp_value
  iexact H

/-! ## The heap -/

/-- Allocation, store, fetch-and-add and load, at `gwp`. -/
example : ⊢ gwp β d J r g E hl(let x := ref(#0); x ← #42; faa(x, #1); !x)
    (fun v => iprop(⌜v = hl_val(#43)⌝)) := by
  wp_alloc l with Hl
  wp_let
  wp_store
  wp_faa
  wp_seq
  wp_load
  ipureintro
  rfl

/-- The same at `twp`. -/
example : ⊢ twp β d E hl(let x := ref(#0); x ← #42; faa(x, #1); !x)
    (fun v => iprop(⌜v = hl_val(#43)⌝)) := by
  wp_alloc l with Hl
  wp_pures
  wp_store
  wp_faa
  wp_pures
  wp_load
  ipureintro
  rfl

/-- `wp_alloc l` without a name for the points-to, at `pwp`. -/
example : ⊢ pwp β d J g E hl(!ref(#7)) (fun v => iprop(⌜v = hl_val(#7)⌝)) := by
  wp_alloc l
  wp_load
  ipureintro
  rfl

/-- Exchange and the two compare-and-exchanges, at `gwp`. -/
example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ (l ↦ hl_val(#3) -∗ Φ hl_val(#true)) ⊢
      gwp β d J r g E hl(xchg(#l, #2); cmpXchg(#l, #0, #5); snd(cmpXchg(#l, #2, #3))) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_xchg
  wp_cmpxchg_fail
  wp_seq
  wp_cmpxchg_suc
  wp_proj
  iapply HΦ $$ Hl

/-- The same at `twp`, with `wp_free`. -/
example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ (l ↦ hl_val(#3) -∗ Φ hl_val(#true)) ⊢
      twp β d E hl(xchg(#l, #2); cmpXchg(#l, #0, #5); let b := snd(cmpXchg(#l, #2, #3)); b) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_xchg
  wp_cmpxchg_fail
  wp_seq
  wp_cmpxchg_suc
  wp_proj
  wp_pures
  iapply HΦ $$ Hl

/-- `wp_free` at `twp`. -/
example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ Φ hl_val(#()) ⊢ twp β d E hl(free(#l)) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_free
  iexact HΦ

/-- `wp_cmpxchg with` at a comparison that is not decided, at `gwp`: one goal per outcome. -/
example (l : Loc) (v : Val) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ (∀ b : Bool, l ↦ hl_val(#1) -∗ Φ hl_val(#b)) ⊢
      gwp β d J r g E hl(snd(cmpXchg(#l, v(&v), #1))) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_cmpxchg with h h
  · wp_proj
    iapply HΦ $$ Hl
  · wp_proj
    iapply HΦ $$ Hl

/-- `wp_cmpxchg with` at `twp`. -/
example (l : Loc) (v : Val) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ (∀ b : Bool, l ↦ hl_val(#1) -∗ Φ hl_val(#b)) ⊢
      twp β d E hl(snd(cmpXchg(#l, v(&v), #1))) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_cmpxchg with h h
  · wp_proj
    iapply HΦ $$ Hl
  · wp_proj
    iapply HΦ $$ Hl

/-- `wp_free` at `gwp`. -/
example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ Φ hl_val(#()) ⊢ gwp β d J r g E hl(free(#l)) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_free
  iexact HΦ

/-- A read from a persistent points-to `l ↦□ v` in the intuitionistic context, a failing
compare-and-exchange and a load, at `gwp`: the points-to stays there. -/
example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦□ hl_val(#1) ∗ (l ↦□ hl_val(#1) -∗ Φ hl_val(#1)) ⊢
      gwp β d J r g E hl(cmpXchg(#l, #0, #5); !#l) Φ := by
  iintro ⟨#Hl, HΦ⟩
  wp_cmpxchg_fail
  wp_seq
  wp_load
  iapply HΦ $$ Hl

/-- A load from an owned fraction `l ↦{.own q} v` in the spatial context, which stays as it is, at
`twp`. -/
example (l : Loc) (q : Qp) (Φ : Val → iProp B GF) :
    l ↦{.own q} hl_val(#1) ∗ (l ↦{.own q} hl_val(#1) -∗ Φ hl_val(#1)) ⊢ twp β d E hl(!#l) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_load
  iapply HΦ $$ Hl

/-- A whole points-to made persistent (`pointsTo_persist`), then read twice, at `pwp`. -/
example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ (l ↦□ hl_val(#1) -∗ Φ hl_val(#2)) ⊢ pwp β d J g E hl(!#l + !#l) Φ := by
  iintro ⟨Hl, HΦ⟩
  imod pointsTo_persist $$ Hl with #Hl
  wp_load
  wp_load
  wp_pures
  iapply HΦ $$ Hl

/-- `wp_fork` at `gwp`: the thread is a goal at the hypotheses `g g`, at the full mask. -/
example (Φ : Val → iProp B GF) :
    Φ hl_val(#()) ⊢ gwp β d J r g E hl(fork(#1 + #1); #()) Φ := by
  iintro HΦ
  wp_fork
  · wp_pures
    itrivial
  wp_pures
  iexact HΦ

/-- `wp_fork $$ H`: the thread takes the hypothesis `H`, at `pwp`. -/
example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#0) ∗ Φ hl_val(#()) ⊢ pwp β d J g E hl(fork(#l ← #1); #()) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_fork $$ [Hl]
  · wp_store
    itrivial
  wp_pures
  iexact HΦ

/-- `wp_fork` at `twp`. -/
example (Φ : Val → iProp B GF) :
    Φ hl_val(#()) ⊢ twp β d E hl(fork(#1 + #1); #()) Φ := by
  iintro HΦ
  wp_fork
  · wp_pures
    itrivial
  wp_pures
  iexact HΦ

/-! ## Arrays

`wp_alloc` at a count other than one gives the array of the copies of the value; the offset
`l +ₗ #i` steps to the location `l + i`, at which the laws of a load and a store at an offset of
the array apply by `wp_apply`, as in Iris-Lean. -/

/-- The allocation of three locations, a store and a load at the offset `1`, at `gwp`. -/
example : ⊢ gwp β d J r g E hl(let x := allocn(#3, #0); (x +ₗ #1) ← #5; !(x +ₗ #1))
    (fun v => iprop(⌜v = hl_val(#5)⌝)) := by
  wp_alloc l with Hl
  wp_pures
  wp_apply gwp_store_offset (off := 1) rfl $$ Hl
  iintro Hl
  wp_pures
  wp_apply gwp_load_offset (off := 1) rfl $$ Hl
  iintro Hl
  ipureintro
  rfl

/-- The same at `twp`, with a load at an owned fraction of the array, which stays as it is. -/
example (q : Qp) (l : Loc) (Φ : Val → iProp B GF) :
    l ↦∗{.own q} [hl_val(#1), hl_val(#2)] ∗
      (l ↦∗{.own q} [hl_val(#1), hl_val(#2)] -∗ Φ hl_val(#2)) ⊢
      twp β d E hl(!(#l +ₗ #1)) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_pures
  wp_apply twp_load_offset (off := 1) rfl $$ Hl
  iexact HΦ

/-- The allocation at a count whose positivity `omega` proves from the hypotheses, at `pwp`. -/
example (n : Int) (hn : 2 ≤ n) (Φ : Val → iProp B GF)
    (hΦ : ∀ l : Loc, l ↦∗ List.replicate n.toNat hl_val(#0) ⊢ Φ hl_val(#l)) :
    ⊢ pwp β d J g E hl(allocn(#n, #0)) Φ := by
  wp_alloc l with Hl
  iapply hΦ $$ Hl

/-- The allocation at a count whose positivity `omega` does not prove: the goal `0 < n` after the
main goal, at `gwp`. -/
example (n : Int) (hpos : ∀ m : Int, m = n → 0 < m) (Φ : Val → iProp B GF)
    (hΦ : ∀ l : Loc, l ↦∗ List.replicate n.toNat hl_val(#0) ⊢ Φ hl_val(#l)) :
    ⊢ gwp β d J r g E hl(allocn(#n, #0)) Φ := by
  wp_alloc l with Hl
  · iapply hΦ $$ Hl
  · exact hpos n rfl

/-- A load at an index of a vector (`gwp_load_offset_vec`). -/
example (l : Loc) (ws : Vector Val 2) (Φ : Val → iProp B GF) :
    l ↦∗ ws.toList ∗ (l ↦∗ ws.toList -∗ Φ ws[(1 : Fin 2)]) ⊢
      gwp β d J r g E hl(!#(l + ((1 : Fin 2) : Nat))) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_apply gwp_load_offset_vec $$ Hl
  iexact HΦ

/-! ## Binding and specifications -/

/-- The increment of a cell. -/
def incr : Val := hl_val(λ c, c ← !c + #1)

/-- The specification of `incr`, in the form of Iris's: a precondition, and a wand from the
postcondition to every `Φ`. -/
theorem incr_spec (l : Loc) (n : Int) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#n) -∗ (l ↦ hl_val(#(n + 1 : Int)) -∗ Φ hl_val(#())) -∗
      gwp β d J r g E hl(v(&incr) #l) Φ := by
  iintro Hl HΦ
  wp_rec
  wp_load
  wp_op
  wp_store
  iapply HΦ $$ Hl

/-- `wp_apply` of a specification stated as a wand, with `$$` and `with`. -/
example (l : Loc) :
    l ↦ hl_val(#1) ⊢ gwp β d J r g E hl(v(&incr) #l; v(&incr) #l; !#l)
      (fun v => iprop(⌜v = hl_val(#3)⌝)) := by
  iintro Hl
  wp_apply incr_spec $$ Hl with Hl
  wp_pures
  wp_apply incr_spec $$ Hl with Hl
  wp_pures
  wp_load
  ipureintro
  rfl

/-- `wp_smart_apply` takes the pure steps before the call that the specification is about, the
`let` and then the sequence, with `$$` and `with` as `wp_apply`. -/
example (l : Loc) :
    l ↦ hl_val(#1) ⊢ gwp β d J r g E hl(let x := #l; v(&incr) x; v(&incr) x; !x)
      (fun v => iprop(⌜v = hl_val(#3)⌝)) := by
  iintro Hl
  wp_smart_apply incr_spec $$ Hl with Hl
  wp_smart_apply incr_spec $$ Hl with Hl
  wp_pures
  wp_load
  ipureintro
  rfl

/-- `wp_bind e` at a subexpression, at hypotheses `r g`: the continuation keeps them. -/
example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ (l ↦ hl_val(#1) -∗ Φ hl_val(#2)) ⊢
      gwp β d J r g E hl(!#l + #1) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_bind (!_)
  wp_load
  wp_op
  iapply HΦ $$ Hl

/-- At the empty `r`, `wp_bind e; wp_load` and `wp_load` leave the same continuation, at the
hypotheses `g g` (`tac_gwp_bind_guarded`): the hypothesis `HΦ`, at `g g`, closes both. -/
example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ (l ↦ hl_val(#1) -∗ gwp β d J g g E hl(#1 + #1) Φ) ⊢
      pwp β d J g E hl(!#l + #1) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_bind (!_)
  wp_load
  iapply HΦ $$ Hl

/-- The same goal by `wp_load` alone. -/
example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ (l ↦ hl_val(#1) -∗ gwp β d J g g E hl(#1 + #1) Φ) ⊢
      pwp β d J g E hl(!#l + #1) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_load
  iapply HΦ $$ Hl

/-- A function of two arguments. -/
def add : Val := hl_val(λ x y, x + y)

/-- `wp_bind` without an argument at a curried call binds the whole call. -/
example (Φ : Val → iProp B GF)
    (Hcall : ⊢ pwp β d J g E hl(v(&add) #1 #2) fun v => gwp β d J g g E hl(v(&v) + #0) Φ) :
    ⊢ pwp β d J g E hl(v(&add) #1 #2 + #0) Φ := by
  wp_bind
  iapply Hcall

/-- A specification stated as an entailment, at `twp`. -/
theorem incr_twp (l : Loc) (n : Int) (Φ : Val → iProp B GF) :
    iprop(l ↦ hl_val(#n) ∗ (l ↦ hl_val(#(n + 1 : Int)) -∗ Φ hl_val(#()))) ⊢
      twp β d E hl(v(&incr) #l) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_rec
  wp_load
  wp_op
  wp_store
  iapply HΦ $$ Hl

/-- `wp_apply` of an entailment at `twp`. -/
example (l : Loc) :
    l ↦ hl_val(#1) ⊢ twp β d E hl(v(&incr) #l; !#l) (fun v => iprop(⌜v = hl_val(#2)⌝)) := by
  iintro Hl
  wp_apply incr_twp
  iframe Hl
  iintro Hl
  wp_pures
  wp_load
  ipureintro
  rfl

/-- `wp_smart_apply` at `twp`, of a specification stated as an entailment. -/
example (l : Loc) :
    l ↦ hl_val(#1) ⊢ twp β d E hl(let x := #l; v(&incr) x; !x)
      (fun v => iprop(⌜v = hl_val(#2)⌝)) := by
  iintro Hl
  wp_smart_apply incr_twp
  iframe Hl
  iintro Hl
  wp_pures
  wp_load
  ipureintro
  rfl

/-- A specification stated for `pwp` at the hypothesis `g`. -/
theorem incr_pwp (l : Loc) (n : Int) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#n) -∗ (l ↦ hl_val(#(n + 1 : Int)) -∗ Φ hl_val(#())) -∗
      pwp β d J g E hl(v(&incr) #l) Φ :=
  incr_spec l n Φ

/-- `wp_apply` of a rule for `pwp g` at a `gwp r g` goal (`tac_gwp_of_pwp`). -/
example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ (l ↦ hl_val(#(1 + 1 : Int)) -∗ Φ hl_val(#())) ⊢
      gwp β d J r g E hl(v(&incr) #l) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_apply incr_pwp $$ Hl with Hl
  iapply HΦ $$ Hl

/-- `wp_apply` of a rule for `pwp ⊥` at a `gwp r g` goal (`tac_gwp_of_pwp_bot`). -/
example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ (l ↦ hl_val(#(1 + 1 : Int)) -∗ Φ hl_val(#())) ⊢
      gwp β d J r g E hl(v(&incr) #l) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_apply (incr_pwp (g := ⊥)) $$ Hl with Hl
  iapply HΦ $$ Hl

/-- A specification at a general mask with a side condition given by a tactic. -/
theorem masked_spec (N : Namespace) {E : NSet Name} (_hNE : ↑N ⊆ E := by solve_ndisj)
    (Φ : Val → iProp B GF) : Φ hl_val(#1) ⊢ gwp β d J r g E hl(#0 + #1) Φ := by
  iintro HΦ
  wp_pures
  iexact HΦ

/-- `wp_apply` runs the side condition of the rule after the rule has fixed the mask. -/
example (N : Namespace) (hN : ↑N ⊆ E) (Φ : Val → iProp B GF) :
    Φ hl_val(#2) ⊢ gwp β d J r g E hl((#0 + #1) + #1) Φ := by
  iintro HΦ
  wp_apply masked_spec N
  wp_pures
  iexact HΦ

/-- `wp_smart_apply` closes the side conditions as `wp_apply` does: here after the pure step
`#0 + #0`, at which the rule does not apply. -/
example (N : Namespace) (hN : ↑N ⊆ E) (Φ : Val → iProp B GF) :
    Φ hl_val(#1) ⊢ gwp β d J r g E hl((#0 + #0) + #1) Φ := by
  iintro HΦ
  wp_smart_apply masked_spec N
  iexact HΦ

/-- A specification with an instance argument that only its hypothesis determines. -/
theorem split_spec {P A₁ A₂ : iProp B GF} [IntoSep P A₁ A₂] (Φ : Val → iProp B GF) :
    P -∗ (A₁ -∗ A₂ -∗ Φ hl_val(#0)) -∗ gwp β d J r g E hl(#0 + #0) Φ := by
  iintro HP HΦ
  icases HP with ⟨H₁, H₂⟩
  wp_pures
  iapply HΦ $$ H₁ H₂

/-- `wp_apply` synthesises the instance argument after the specialisation `$$ HPQ`. -/
example (P Q : iProp B GF) (Φ : Val → iProp B GF) :
    iprop(P ∗ Q) ∗ (P -∗ Q -∗ Φ hl_val(#1)) ⊢ gwp β d J r g E hl((#0 + #0) + #1) Φ := by
  iintro ⟨HPQ, HΦ⟩
  wp_apply split_spec $$ HPQ
  iintro H₁ H₂
  wp_pures
  iapply HΦ $$ H₁ H₂

/-- A rule of the shape of the run of a known claim (`Sig.known_wp`): a weakest precondition at
the mask `E` whose postcondition `p` has a pure meaning `φ`, given by an instance, runs at every
larger mask, the inclusion closed by `solve_ndisj`. The instance is left pending by the elaborator,
before the binders that follow it. -/
theorem gwp_mask_mono_pure {E E' : NSet Name} {e : Exp} {p : Val → iProp B GF} {φ : Val → Prop}
    [∀ v, IntoPure (p v) (φ v)] {Φ : Val → iProp B GF} (hE : E ⊆ E' := by solve_ndisj) :
    ⊢ gwp β d J r g E e p -∗ (∀ v, ⌜φ v⌝ -∗ Φ v) -∗ gwp β d J r g E' e Φ := by
  iintro Hwp HΦ
  iapply gwp_mask_mono hE
  iapply gwp_wand
  isplitl [Hwp]
  · iexact Hwp
  · iintro %v Hp
    icases Hp with %h
    iapply HΦ
    ipureintro
    exact h

/-- `wp_apply` of the rule at a premise from a hypothesis: its mask and postcondition are found
from the hypothesis, then the instance and the inclusion, and no goal is left. -/
example (N : Namespace) (hN : ↑N ⊆ E) (l : Loc) (Φ : Val → iProp B GF) :
    gwp β d J r g ↑N hl(!#l) (fun v => iprop(⌜v = hl_val(#1)⌝)) ∗
      (∀ v, ⌜v = hl_val(#1)⌝ -∗ Φ v) ⊢ gwp β d J r g E hl(!#l) Φ := by
  iintro ⟨Hc, HΦ⟩
  wp_apply gwp_mask_mono_pure $$ Hc HΦ

/-- `wp_apply` of the rule at a premise left as a goal: the premise is the first goal, whose proof
finds its mask and postcondition, and the instance and the inclusion, which wait for them, are the
last goals. -/
example (N : Namespace) (hN : ↑N ⊆ E) (l : Loc) (Φ : Val → iProp B GF)
    (hc : ⊢ gwp β d J r g ↑N hl(!#l) (fun v => iprop(⌜v = hl_val(#1)⌝))) :
    (∀ v, ⌜v = hl_val(#1)⌝ -∗ Φ v) ⊢ gwp β d J r g E hl(!#l) Φ := by
  iintro HΦ
  wp_apply gwp_mask_mono_pure $$ [] HΦ
  · iapply hc
  · exact fun _ => inferInstance
  · solve_ndisj

/-- A specification with a Lean premise `hupd`, an exchange of the resource `A` that only the
precondition fixes: the shape of the counter's `incr_spec` (`HeapLang/Lib/Counter.lean`). -/
theorem exchange_spec {A : Nat → iProp B GF} (P Q : iProp B GF)
    (hupd : ∀ c : Nat, A c ∗ P ⊢ A (c + 1) ∗ Q) (Φ : Val → iProp B GF) :
    (∃ c, A c) -∗ P -∗ ((∃ c, A c) ∗ Q -∗ Φ hl_val(#0)) -∗ gwp β d J r g E hl(#0 + #0) Φ := by
  iintro ⟨%c, HA⟩ HP HΦ
  wp_pures
  ihave ⟨HA, HQ⟩ := hupd c $$ [$HA $HP]
  iapply HΦ
  iframe HQ
  iexists c + 1
  iexact HA

/-- `wp_apply` of the rule with its premise left open (`?_`): the premise is the goal after the
main goal, at the resource `A` that the hypothesis `HA` given with `$$` fixes, and the proof mode
proves it. -/
example (own : Nat → iProp B GF) (P : iProp B GF) (h : ∀ c, own c ⊢ own (c + 1))
    (Φ : Val → iProp B GF) :
    iprop(∃ c, own c) ∗ P ∗ (iprop(∃ c, own c) ∗ P -∗ Φ hl_val(#1)) ⊢
      gwp β d J r g E hl((#0 + #0) + #1) Φ := by
  iintro ⟨HA, HP, HΦ⟩
  wp_apply exchange_spec P P ?_ $$ HA HP with HP
  · wp_pures
    iapply HΦ $$ HP
  · guard_target =ₛ ∀ c : Nat, own c ∗ P ⊢ own (c + 1) ∗ P
    iintro %c ⟨Hc, HP⟩
    iframe HP
    iapply h $$ Hc

/-- `wp_apply` of the rule with its premise not given, and the resource `A` fixed only by the proof
of the goal of the precondition (`$$ [HA]`): the premise, named `hupd` as Lean's `apply` names
it, comes after the main goals, whose proofs fix `A`. -/
example (own : Nat → iProp B GF) (P : iProp B GF) (h : ∀ c, own c ⊢ own (c + 1))
    (Φ : Val → iProp B GF) :
    iprop(∃ c, own c) ∗ P ∗ (iprop(∃ c, own c) ∗ P -∗ Φ hl_val(#1)) ⊢
      gwp β d J r g E hl((#0 + #0) + #1) Φ := by
  iintro ⟨HA, HP, HΦ⟩
  wp_apply exchange_spec P P $$ [HA] HP with HP
  · iexact HA
  · wp_pures
    iapply HΦ $$ HP
  case hupd =>
    iintro %c ⟨Hc, HP⟩
    iframe HP
    iapply h $$ Hc

/-- A specification whose precondition is `True`, the shape of `{{ True }} e {{ … }}`. -/
theorem true_spec (Φ : Val → iProp B GF) :
    True -∗ (∀ v, ⌜v = hl_val(#0)⌝ -∗ Φ v) -∗ gwp β d J r g E hl(#0 + #0) Φ := by
  iintro - HΦ
  wp_pures
  iapply HΦ
  ipureintro
  rfl

/-- `wp_apply` closes the precondition `True` (`iprop(True)`, which is `⌜True⌝`): the
continuation is the one goal. -/
example (Φ : Val → iProp B GF) : Φ hl_val(#1) ⊢ gwp β d J r g E hl((#0 + #0) + #1) Φ := by
  iintro HΦ
  wp_apply true_spec with %v %hv
  subst hv
  wp_pures
  iexact HΦ

/-- A specification whose precondition is `emp`. -/
theorem emp_spec (Φ : Val → iProp B GF) :
    emp -∗ (∀ v, ⌜v = hl_val(#0)⌝ -∗ Φ v) -∗ gwp β d J r g E hl(#0 + #0) Φ := by
  iintro - HΦ
  wp_pures
  iapply HΦ
  ipureintro
  rfl

/-- `wp_apply` closes the precondition `emp`, whose goal has an affine context. -/
example (Φ : Val → iProp B GF) : Φ hl_val(#1) ⊢ gwp β d J r g E hl((#0 + #0) + #1) Φ := by
  iintro HΦ
  wp_apply emp_spec with %v %hv
  subst hv
  wp_pures
  iexact HΦ

/-- A proposition that is `True` by its definition. -/
abbrev trueByDef : iProp B GF := iprop(True)

/-- A specification whose precondition unfolds to `True`. -/
theorem trueByDef_spec (Φ : Val → iProp B GF) :
    trueByDef -∗ (∀ v, ⌜v = hl_val(#0)⌝ -∗ Φ v) -∗ gwp β d J r g E hl(#0 + #0) Φ := by
  iintro - HΦ
  wp_pures
  iapply HΦ
  ipureintro
  rfl

/-- `wp_apply` leaves a precondition that only unfolds to `True` as a goal, the first: it closes a
premise that is syntactically `True`, and nothing else. -/
example (Φ : Val → iProp B GF) : Φ hl_val(#1) ⊢ gwp β d J r g E hl((#0 + #0) + #1) Φ := by
  iintro HΦ
  wp_apply trueByDef_spec with %v %hv
  · itrivial
  subst hv
  wp_pures
  iexact HΦ

/-! ## The pure step of a claim: `pure_step` -/

/-- A rule whose premise is at the reduct of a pure step that `pure_step` finds, as the
introduction of a claim by its first step (`Sig.known_intro_pure_step`). -/
theorem gwp_pure_step_reduct {e e' : Exp} {P : iProp B GF} {Φ : Val → iProp B GF}
    (h : P ⊢ gwp β d J g g E e' Φ) (hstep : e -ᵖ-> e' := by pure_step) :
    P ⊢ gwp β d J r g E e Φ :=
  h.trans (gwp_pure_step hstep)

/-- `pure_step` takes the β-step of a named function, which stays folded, and gives the reduct
with the substitution computed, as `wp_rec` leaves it. -/
example (P : iProp B GF) (Φ : Val → iProp B GF) (h : P ⊢ gwp β d J g g E hl(#41 + #1) Φ) :
    P ⊢ gwp β d J r g E hl(v(&succ) #41) Φ := by
  refine gwp_pure_step_reduct ?_
  guard_target =ₛ P ⊢ gwp β d J g g E hl(#41 + #1) Φ
  exact h

/-- `pure_step` finds the step under an evaluation context, and gives the reduct in the form that
`wp_pure` leaves. -/
example (P : iProp B GF) (Φ : Val → iProp B GF) (h : P ⊢ gwp β d J g g E hl(#3 + #3) Φ) :
    P ⊢ gwp β d J r g E hl((#1 + #2) + #3) Φ := by
  refine gwp_pure_step_reduct ?_
  guard_target =ₛ P ⊢ gwp β d J g g E hl(#3 + #3) Φ
  exact h

/-! ## Coinduction -/

/-- A loop that counts for ever. -/
def count : Val := hl_val(rec count x := count (x + #1))

/-- A loop runs for ever, at every postcondition, at `gwp`: the coinduction hypothesis, at
`g' g'`, is usable after the β-step. -/
example (n : Int) (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(v(&count) #n) Φ := by
  wp_cofix as IH generalizing %n
  wp_rec
  wp_op
  iapply IH

/-- At `pwp`: the spatial context is reverted into the coinduction hypothesis and introduced again,
and the intuitionistic context stays. -/
example (P Q : iProp B GF) (l : Loc) (n : Int) :
    □ Q ∗ l ↦ hl_val(#0) ∗ P ⊢ pwp β d J g E hl(v(&count) #n) (fun _ => P) := by
  iintro ⟨#HQ, Hl, HP⟩
  wp_cofix as IH generalizing %n
  wp_rec
  wp_pures
  iapply IH $$ Hl HP

-- The coinduction hypothesis quantifies the generalized variables under their names.
/--
trace: B : Type
inst✝³ : UCMRA B
GF : Type 1 → Type 1
inst✝² : (X : Type 1) → UCMRA (GF X)
U : Type 1 → Type 1
inst✝¹ : InvIn GF U
inst✝ : HeapLangIn B
β : Bound Ordinal
d : Label Ordinal B GF U → iProp B GF
J : CallSpec B GF Exp Val
E : NSet Name
r g : Conf B GF Exp Val → iProp B GF
Φ : Val → iProp B GF
g' : Conf B GF Exp Val → iProp B GF
hg : ∀ (a : Conf B GF Exp Val), g a ⊢ g' a
k m n : Int
⊢
  □IH : ∀ k m n, gwp β d J g' g' E hl(v(&count) #(k + m + n)) Φ
  ⊢ gwp β d J r g' E hl(v(&count) #(k + m + n)) Φ
-/
#guard_msgs (whitespace := lax) in
example (k m n : Int) (Φ : Val → iProp B GF) :
    ⊢ gwp β d J r g E hl(v(&count) #(k + m + n)) Φ := by
  wp_cofix as IH generalizing %k %m %n
  trace_state
  wp_rec
  wp_op
  iapply IH

/-- `generalizing!` also reverts the hypotheses that depend on those given: here `hn`. -/
example (n : Int) (hn : 0 ≤ n) (Φ : Val → iProp B GF) :
    ⊢ gwp β d J r g E hl(v(&count) #n) Φ := by
  wp_cofix as IH generalizing! %n
  wp_rec
  wp_op
  iapply IH
  ipureintro
  omega

/-! ## Invariants: `iinv` -/

section Inv

variable [NativeLabel U] {D : (r : Ordinal.{0}) → LabelAt B GF U r → iProp B GF} [ReadsNative D]
  {rk : Ordinal.{0}} [RankIn rk β] {N : NSet Name}

/-- At a masked update: two invariants opened at once, in two namespaces. -/
example (N : Namespace) (P Q R : iProp B GF) [HasRank P rk] [HasRank Q rk] (hN : ↑N ⊆ E) :
    invP ↑(N.@"left") P ∗ invP ↑(N.@"right") Q ∗ □ (P -∗ Q -∗ P ∗ Q ∗ R) ⊢
      fupd β (dec D) E E R := by
  iintro ⟨#Hl, #Hr, #Huse⟩
  iinv Hl with HP Hclose
  iinv Hr with HQ Hclose₂
  icases Huse $$ HP HQ with ⟨HP, HQ, HR⟩
  imod Hclose₂ $$ HQ
  imod Hclose $$ HP
  imodintro
  iexact HR

/-- At an atomic expression of a `gwp` goal: the invariant is open around the load. -/
example (l : Loc) [HasRank (iprop(∃ n : Int, l ↦ hl_val(#n)) : iProp B GF) rk] (hN : N ⊆ E) :
    invP N (iprop(∃ n : Int, l ↦ hl_val(#n))) ⊢
      gwp β (dec D) J r g E hl(!#l + #0) (fun v => iprop(⌜∃ n : Int, v = hl_val(#n)⌝)) := by
  iintro #HI
  wp_bind (!_)
  iinv HI with ⟨%n, Hl⟩ Hclose
  wp_load
  imod Hclose $$ [Hl]
  · iexists n
    iexact Hl
  imodintro
  wp_op
  ipureintro
  exact ⟨n + 0, rfl⟩

/-- At an atomic expression of a `twp` goal, without a closing pattern: the invariant closes at
the end of the atomic step. -/
example (l : Loc) [HasRank (iprop(∃ n : Int, l ↦ hl_val(#n)) : iProp B GF) rk] (hN : N ⊆ E) :
    invP N (iprop(∃ n : Int, l ↦ hl_val(#n))) ⊢
      twp β (dec D) E hl(#l ← #5) (fun _ => iprop(True)) := by
  iintro #HI
  iinv HI with ⟨%n, Hl⟩
  wp_store
  imodintro
  isplitl [Hl]
  · iexists 5
    iexact Hl
  · itrivial

/-- The namespace of the cell, an `abbrev`. -/
abbrev cellN : Namespace := nroot.@"cell"

/-- `iinv N with …` by the namespace, at an invariant of a raw label (`intoInv_invAt`), whose
namespace is an `abbrev`. -/
example (x : LabelAt B GF U rk) (Q : iProp B GF) (hN : ↑cellN ⊆ E)
    (huse : D rk x ⊢ fupd β (dec D) (E \ ↑cellN) (E \ ↑cellN) iprop(D rk x ∗ Q)) :
    invAt (↑cellN : NSet Name) rk x ⊢ fupd β (dec D) E E Q := by
  iintro #HI
  iinv cellN with HD Hclose
  imod huse $$ HD with ⟨HD, HQ⟩
  imod Hclose $$ HD
  imodintro
  iexact HQ

end Inv

/-! ## The masked update -/

/-- Framing the whole body of a masked update at one mask closes the goal (`frame_fupd`,
`makeFUpd_true`). -/
example (P : iProp B GF) : P ⊢ fupd β d E E P := by
  iintro HP
  iframe HP

/-- An accessor at one mask opened around a non-atomic expression of a `gwp` goal
(`elimAcc_gwp_nonatomic`), and of a `twp` goal (`elimAcc_twp_nonatomic`); `iinv` uses it at an
accessor whose masks are equal. -/
example (P : iProp B GF) (e : Exp) (Φ : Val → iProp B GF) :
    ⊢ (∀ _ : Unit, P -∗ gwp β d J r g E e fun v => fupd β d E E iprop(P ∗ (none -∗? Φ v))) -∗
      accessor (fupd β d E E) (fupd β d E E) (fun _ : Unit => P) (fun _ => P) (fun _ => none) -∗
      gwp β d J r g E e Φ :=
  ElimAcc.elim_acc (self := elimAcc_gwp_nonatomic _ _ _) trivial

/-- The same at `twp`. -/
example (P : iProp B GF) (e : Exp) (Φ : Val → iProp B GF) :
    ⊢ (∀ _ : Unit, P -∗ twp β d E e fun v => fupd β d E E iprop(P ∗ (none -∗? Φ v))) -∗
      accessor (fupd β d E E) (fupd β d E E) (fun _ : Unit => P) (fun _ => P) (fun _ => none) -∗
      twp β d E e Φ :=
  ElimAcc.elim_acc (self := elimAcc_twp_nonatomic _ _ _) trivial

/-! ## Inclusions of namespaces: `trivial` -/

/-- `trivial` closes an inclusion of namespaces by `solve_ndisj`, in the namespace `NoStepIndex`
(`Model/Inv/Namespaces.lean`). -/
example (N : Namespace) (E : NSet Name) (h : ↑N ⊆ E) : ↑(N.@"a") ⊆ E := by
  trivial

end Tests.HeapLang.ProofMode
end NoStepIndex

end

module

public import NoStepIndex.HeapLang.HeapLang

/-! # The proof mode of HeapLang

One example per tactic of `HeapLang/Tactics.lean` and kind of goal, at `gwp`, `pwp` and `twp`. At
a value the tactics leave the postcondition under the masked update of the goal's mask, as Iris's
do; a step, a bind at the empty `r` and an application leave the continuation at `g g`. -/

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
    ⊢ gwp β d J r g E hl(&v + #1) Φ := by
  wp_pure
  · subst h
    rfl
  · iapply HΦ

/-- `wp_expr_simp` simplifies a substitution written out; `wp_finish` leaves the postcondition. -/
example : ⊢ gwp β d J r g E (Exp.subst (.named "x") hl_val(#1) (.var "x"))
    (fun v => iprop(⌜v = hl_val(#1)⌝)) := by
  wp_expr_simp
  wp_finish
  ipureintro
  rfl

-- After a β-step the substitution goes into `assert` and `Exp.stuck`: no `Exp.subst` is left.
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
example : ⊢ gwp β d J r g E hl(&succ #41; fst((#1, #2)) + snd((#3, #4)))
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

/-- A test that is not of literals, decided by `omega` from the context. -/
example (k : Nat) (x : Int) (hx : 7 ≤ x) (Φ : Val → iProp B GF) :
    Φ hl_val(#x) ⊢
      twp β d E hl(if #(((k + 1 : Nat) : Int)) = #0 then #0 else if #x < #5 then #0 else #x) Φ := by
  iintro HΦ
  wp_pures
  iexact HΦ

/-- A test that the context does not decide stays; after a case split `wp_expr_simp` decides it. -/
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
      gwp β d J r g E hl(snd(cmpXchg(#l, &v, #1))) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_cmpxchg with h h
  · wp_proj
    iapply HΦ $$ Hl
  · wp_proj
    iapply HΦ $$ Hl

/-- `wp_cmpxchg with` at `twp`. -/
example (l : Loc) (v : Val) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ (∀ b : Bool, l ↦ hl_val(#1) -∗ Φ hl_val(#b)) ⊢
      twp β d E hl(snd(cmpXchg(#l, &v, #1))) Φ := by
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

/-- Reads from a persistent points-to in the intuitionistic context, which stays there, at `gwp`. -/
example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦□ hl_val(#1) ∗ (l ↦□ hl_val(#1) -∗ Φ hl_val(#1)) ⊢
      gwp β d J r g E hl(cmpXchg(#l, #0, #5); !#l) Φ := by
  iintro ⟨#Hl, HΦ⟩
  wp_cmpxchg_fail
  wp_seq
  wp_load
  iapply HΦ $$ Hl

/-- A load from an owned fraction in the spatial context, which stays as it is, at `twp`. -/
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

`wp_alloc` at a count other than one gives an array; the laws of a load and a store at an offset
apply by `wp_apply`, as in Iris-Lean. -/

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

/-- A count whose positivity `omega` does not prove: the goal `0 < n` after the main goal. -/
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

/-- The specification of `incr` in Iris's form: a precondition, and a wand to every `Φ`. -/
theorem incr_spec (l : Loc) (n : Int) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#n) -∗ (l ↦ hl_val(#(n + 1 : Int)) -∗ Φ hl_val(#())) -∗
      gwp β d J r g E hl(&incr #l) Φ := by
  iintro Hl HΦ
  wp_rec
  wp_load
  wp_op
  wp_store
  iapply HΦ $$ Hl

/-- `wp_apply` of a specification stated as a wand, with `$$` and `with`. -/
example (l : Loc) :
    l ↦ hl_val(#1) ⊢ gwp β d J r g E hl(&incr #l; &incr #l; !#l)
      (fun v => iprop(⌜v = hl_val(#3)⌝)) := by
  iintro Hl
  wp_apply incr_spec $$ Hl with Hl
  wp_pures
  wp_apply incr_spec $$ Hl with Hl
  wp_pures
  wp_load
  ipureintro
  rfl

/-- `wp_smart_apply` takes the pure steps before the call, with `$$` and `with` as `wp_apply`. -/
example (l : Loc) :
    l ↦ hl_val(#1) ⊢ gwp β d J r g E hl(let x := #l; &incr x; &incr x; !x)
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

/-- At the empty `r`, `wp_bind e; wp_load` leaves the continuation at the hypotheses `g g`
(`tac_gwp_bind_guarded`), as `wp_load` does. -/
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
    (Hcall : ⊢ pwp β d J g E hl(&add #1 #2) fun v => gwp β d J g g E hl(&v + #0) Φ) :
    ⊢ pwp β d J g E hl(&add #1 #2 + #0) Φ := by
  wp_bind
  iapply Hcall

/-- A specification stated as an entailment, at `twp`. -/
theorem incr_twp (l : Loc) (n : Int) (Φ : Val → iProp B GF) :
    iprop(l ↦ hl_val(#n) ∗ (l ↦ hl_val(#(n + 1 : Int)) -∗ Φ hl_val(#()))) ⊢
      twp β d E hl(&incr #l) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_rec
  wp_load
  wp_op
  wp_store
  iapply HΦ $$ Hl

/-- `wp_apply` of an entailment at `twp`. -/
example (l : Loc) :
    l ↦ hl_val(#1) ⊢ twp β d E hl(&incr #l; !#l) (fun v => iprop(⌜v = hl_val(#2)⌝)) := by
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
    l ↦ hl_val(#1) ⊢ twp β d E hl(let x := #l; &incr x; !x)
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
      pwp β d J g E hl(&incr #l) Φ :=
  incr_spec l n Φ

/-- `wp_apply` of a rule for `pwp g` at a `gwp r g` goal (`tac_gwp_of_pwp`). -/
example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ (l ↦ hl_val(#(1 + 1 : Int)) -∗ Φ hl_val(#())) ⊢
      gwp β d J r g E hl(&incr #l) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_apply incr_pwp $$ Hl with Hl
  iapply HΦ $$ Hl

/-- `wp_apply` of a rule for `pwp ⊥` at a `gwp r g` goal (`tac_gwp_of_pwp_bot`). -/
example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ (l ↦ hl_val(#(1 + 1 : Int)) -∗ Φ hl_val(#())) ⊢
      gwp β d J r g E hl(&incr #l) Φ := by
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

/-- `wp_smart_apply` closes the side conditions as `wp_apply` does, after a pure step. -/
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

/-- A rule of the shape of `Sig.known_wp`, with an instance that the elaborator leaves pending
before the binders that follow it, and an inclusion closed by `solve_ndisj`. -/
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

/-- At a premise from a hypothesis: its mask and postcondition are found first; no goal is left. -/
example (N : Namespace) (hN : ↑N ⊆ E) (l : Loc) (Φ : Val → iProp B GF) :
    gwp β d J r g ↑N hl(!#l) (fun v => iprop(⌜v = hl_val(#1)⌝)) ∗
      (∀ v, ⌜v = hl_val(#1)⌝ -∗ Φ v) ⊢ gwp β d J r g E hl(!#l) Φ := by
  iintro ⟨Hc, HΦ⟩
  wp_apply gwp_mask_mono_pure $$ Hc HΦ

/-- At a premise left as a goal: the premise is the first goal, and the instance and the inclusion,
which wait for its proof, are the last. -/
example (N : Namespace) (hN : ↑N ⊆ E) (l : Loc) (Φ : Val → iProp B GF)
    (hc : ⊢ gwp β d J r g ↑N hl(!#l) (fun v => iprop(⌜v = hl_val(#1)⌝))) :
    (∀ v, ⌜v = hl_val(#1)⌝ -∗ Φ v) ⊢ gwp β d J r g E hl(!#l) Φ := by
  iintro HΦ
  wp_apply gwp_mask_mono_pure $$ [] HΦ
  · iapply hc
  · exact fun _ => inferInstance
  · solve_ndisj

/-- A specification with a Lean premise on a resource `A` that only the precondition fixes. -/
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

/-- With the premise left open (`?_`): it is the goal after the main goal, at the `A` that the
hypothesis given with `$$` fixes. -/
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

/-- With the premise not given and `A` fixed only by the proof of the precondition: the premise,
named `hupd`, comes after the main goals. -/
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

/-- `wp_apply` closes the precondition `True`: the continuation is the one goal. -/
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

/-- A precondition that only unfolds to `True` is the first goal: `wp_apply` closes only `True`. -/
example (Φ : Val → iProp B GF) : Φ hl_val(#1) ⊢ gwp β d J r g E hl((#0 + #0) + #1) Φ := by
  iintro HΦ
  wp_apply trueByDef_spec with %v %hv
  · itrivial
  subst hv
  wp_pures
  iexact HΦ

/-! ## The pure step of a claim: `pure_step` -/

/-- A rule whose premise is at the reduct of a pure step, as `Sig.known_intro_pure_step`. -/
theorem gwp_pure_step_reduct {e e' : Exp} {P : iProp B GF} {Φ : Val → iProp B GF}
    (h : P ⊢ gwp β d J g g E e' Φ) (hstep : e -ᵖ-> e' := by pure_step) :
    P ⊢ gwp β d J r g E e Φ :=
  h.trans (gwp_pure_step hstep)

/-- `pure_step` at the β-step of a named function gives the reduct as `wp_rec` leaves it. -/
example (P : iProp B GF) (Φ : Val → iProp B GF) (h : P ⊢ gwp β d J g g E hl(#41 + #1) Φ) :
    P ⊢ gwp β d J r g E hl(&succ #41) Φ := by
  refine gwp_pure_step_reduct ?_
  guard_target =ₛ P ⊢ gwp β d J g g E hl(#41 + #1) Φ
  exact h

/-- `pure_step` under an evaluation context gives the reduct as `wp_pure` leaves it. -/
example (P : iProp B GF) (Φ : Val → iProp B GF) (h : P ⊢ gwp β d J g g E hl(#3 + #3) Φ) :
    P ⊢ gwp β d J r g E hl((#1 + #2) + #3) Φ := by
  refine gwp_pure_step_reduct ?_
  guard_target =ₛ P ⊢ gwp β d J g g E hl(#3 + #3) Φ
  exact h

/-! ## Coinduction -/

/-- A loop that counts for ever. -/
def count : Val := hl_val(rec count x := count (x + #1))

/-- A loop at `gwp`: the coinduction hypothesis, at `g' g'`, is usable after the β-step. -/
example (n : Int) (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(&count #n) Φ := by
  wp_cofix as IH generalizing %n
  wp_rec
  wp_op
  iapply IH

/-- At `pwp`: the spatial context is reverted into the coinduction hypothesis and introduced again,
and the intuitionistic context stays. -/
example (P Q : iProp B GF) (l : Loc) (n : Int) :
    □ Q ∗ l ↦ hl_val(#0) ∗ P ⊢ pwp β d J g E hl(&count #n) (fun _ => P) := by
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
    ⊢ gwp β d J r g E hl(&count #(k + m + n)) Φ := by
  wp_cofix as IH generalizing %k %m %n
  trace_state
  wp_rec
  wp_op
  iapply IH

/-- `generalizing!` also reverts the hypotheses that depend on those given: here `hn`. -/
example (n : Int) (hn : 0 ≤ n) (Φ : Val → iProp B GF) :
    ⊢ gwp β d J r g E hl(&count #n) Φ := by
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

/-- At an atomic expression of a `twp` goal, with no closing pattern: it closes after the step. -/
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

/-- `iinv N with …` by the namespace, an `abbrev`, at an invariant of a raw label. -/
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

/-- Framing the whole body of a masked update at one mask closes the goal. -/
example (P : iProp B GF) : P ⊢ fupd β d E E P := by
  iintro HP
  iframe HP

/-- An accessor at one mask opened around a non-atomic expression; `iinv` uses it at an accessor
whose masks are equal. -/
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

/-- `trivial` closes an inclusion of namespaces by `solve_ndisj`, in the namespace `NoStepIndex`. -/
example (N : Namespace) (E : NSet Name) (h : ↑N ⊆ E) : ↑(N.@"a") ⊆ E := by
  trivial

end Tests.HeapLang.ProofMode
end NoStepIndex

end

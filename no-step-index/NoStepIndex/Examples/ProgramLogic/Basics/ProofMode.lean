module

public import NoStepIndex.HeapLang.HeapLang

/-! # The proof mode of HeapLang

The tactics of `HeapLang/Tactics.lean` on small goals, at an explicit bound `β`, decoder `d`,
call specification `J` and coinduction hypotheses `r g`, for the weakest precondition `gwp` (and
`pwp`, the case of the empty `r`) and for the total `twp`: pure steps, the heap, binding and the
application of a specification, coinduction (`wp_cofix`), and Iris-Lean's `iinv` at the
invariants of the package, at a masked update and at an atomic expression, one and two at once.
At a value the tactics leave the postcondition under the masked update of the goal's mask, as
Iris's do, and the proof mode goes through that update: `iapply HΦ`, `iexact`, `ipureintro`,
`iframe` (`Model/Inv/ProofMode.lean`). -/

@[expose] public section

namespace NoStepIndex
namespace Basics.ProofMode
open Iris BI Iris.ProofMode
open Iris.ProgramLogic
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapIn Loc (Option Val) B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J : CallSpec B GF Exp Val} {E : NSet Name} {r g : Conf B GF Exp Val → iProp B GF}

/-! ## Pure steps -/

/-- The successor, a named function. -/
def succ : Val := hl_val(λ x, x + #1)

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

example : ⊢ twp β d E hl(let x := #1; let y := x + #2; if y = #3 then (x, y) else (#0, #0))
    (fun v => iprop(⌜v = hl_val((#1, #3))⌝)) := by
  wp_pures
  ipureintro
  rfl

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

example : ⊢ twp β d E hl(match injl(#1) with | injl(x) => x + #1 | injr(y) => #0)
    (fun v => iprop(⌜v = hl_val(#2)⌝)) := by
  wp_inj
  wp_match
  wp_op
  ipureintro
  rfl

example : ⊢ gwp β d J r g E hl((λ x, x) #7) (fun v => iprop(⌜v = hl_val(#7)⌝)) := by
  wp_closure
  wp_lam
  ipureintro
  rfl

/-- `wp_value` at a value; at a postcondition that is a weakest precondition, the masked update
is eliminated into it. -/
example (Φ : Val → iProp B GF) (v : Val) : Φ v ⊢ gwp β d J r g E (ToVal.ofVal v : Exp) Φ := by
  iintro HΦ
  wp_value
  iexact HΦ

example (v : Val) (Φ : Val → iProp B GF) :
    gwp β d J r g E hl(#1 + #1) Φ ⊢
      gwp β d J r g E (ToVal.ofVal v : Exp) (fun _ => gwp β d J r g E hl(#1 + #1) Φ) := by
  iintro H
  wp_value
  iexact H

/-! ## The heap -/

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

example (l : Loc) (v : Val) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ (∀ b : Bool, l ↦ hl_val(#1) -∗ Φ hl_val(#b)) ⊢
      twp β d E hl(snd(cmpXchg(#l, v(&v), #1))) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_cmpxchg with h h
  · wp_proj
    iapply HΦ $$ Hl
  · wp_proj
    iapply HΦ $$ Hl

example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ Φ hl_val(#()) ⊢ gwp β d J r g E hl(free(#l)) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_free
  iexact HΦ

example (Φ : Val → iProp B GF) :
    Φ hl_val(#()) ⊢ gwp β d J r g E hl(fork(#1 + #1); #()) Φ := by
  iintro HΦ
  wp_bind (fork(_))
  wp_fork
  · wp_pures
    itrivial
  wp_pures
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

example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#1) ∗ (l ↦ hl_val(#1) -∗ Φ hl_val(#2)) ⊢
      gwp β d J r g E hl(!#l + #1) Φ := by
  iintro ⟨Hl, HΦ⟩
  wp_bind (!_)
  wp_load
  wp_op
  iapply HΦ $$ Hl

/-! ## Coinduction -/

/-- A loop that counts for ever. -/
def count : Val := hl_val(rec count x := count (x + #1))

/-- A loop runs for ever, at every postcondition: the coinduction hypothesis, at `g' g'`, is
usable after the β-step. -/
example (n : Int) (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(v(&count) #n) Φ := by
  wp_cofix as IH generalizing %n
  wp_rec
  wp_op
  iapply IH

/-- The spatial context is reverted into the coinduction hypothesis and introduced again, and
the intuitionistic context stays. -/
example (P Q : iProp B GF) (l : Loc) (n : Int) :
    □ Q ∗ l ↦ hl_val(#0) ∗ P ⊢ pwp β d J g E hl(v(&count) #n) (fun _ => P) := by
  iintro ⟨#HQ, Hl, HP⟩
  wp_cofix as IH generalizing %n
  wp_rec
  wp_pures
  iapply IH $$ Hl HP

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

end Inv

end Basics.ProofMode
end NoStepIndex

end

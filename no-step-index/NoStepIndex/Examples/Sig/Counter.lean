module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics
public import NoStepIndex.Lib.MonoNat

/-! # A user's first-order resource, at every signature that has it

A counter that only grows, at a variable signature whose base has the monotone natural numbers of
`Lib/MonoNat.lean`, a first-order resource of the user's: the library asks their algebra in the
base of the signature, `[Component (GenMap MonoNat) S.Base]`, which a signature has when its
user's resources do (`Sig.BaseOf.component`), as `heapSig (ExtRes := GenMap MonoNat)`.

The invariant of the counter holds the number of the cell and the authority over it
(`counterBody`); the client takes a lower bound when it adds one, and the number it then reads
is at least that bound (`counterClient_wp`). The resources live in the base, so they have the
rank `0` and the body is a code at every signature. The client is closed at a concrete signature
in `Examples/Sig/Extended.lean`.

## Main statements
`counterClient_wp` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Interface.Counter
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig

/-- The namespace of the counter. -/
abbrev counterN : Namespace := nroot.@"counter"

/-- The client: it allocates a counter, adds one, and reads it. -/
def counterClient : Exp := hl(let l := ref(#0); faa(l, #1); !l)

variable {S : Sig} [Component (GenMap MonoNat) S.Base]

/-- The body of the invariant of the counter `l` named `γ`: the cell holds the number of the
authority. -/
abbrev counterBody (γ : GName) (l : Loc) : S.iProp :=
  iprop(∃ n : Nat, l ↦ hl_val(#(n : Int)) ∗ monoNatAuth γ (.own 1) n)

/-- At every signature whose base has the monotone natural numbers, the client reads a number at
least `1`: the lower bound it takes when it adds one stays below the number of the authority. -/
theorem counterClient_wp :
    ⊢ WP counterClient {{ v, ∃ n : Nat, ⌜v = hl_val(#(n : Int)) ∧ 1 ≤ n⌝ }} := by
  unfold counterClient
  wp_alloc l with Hl
  wp_pures
  imod monoNat_alloc 0 with ⟨%γ, Ha, -⟩
  imod Sig.inv_alloc counterN ↑(counterBody γ l) $$ [Ha Hl] with #Hinv
  · iexists 0
    iframe Ha
    iexact Hl
  wp_bind
  iinv Hinv with ⟨%n, Hl, Ha⟩ Hclose
  wp_faa
  imod monoNatAuth_update (Nat.le_succ n) $$ Ha with ⟨Ha, #Hlb⟩
  imod Hclose $$ [Ha Hl]
  · iexists n + 1
    iframe Ha
    rw [Int.natCast_add, Int.natCast_one]
    iexact Hl
  imodintro
  wp_pures
  iinv Hinv with ⟨%m, Hl, Ha⟩ Hclose
  ihave %h := monoNat_auth_lb_valid $$ [$Ha $Hlb]
  wp_load
  imod Hclose $$ [Ha Hl]
  · iexists m
    iframe Ha
    iexact Hl
  imodintro
  ipureintro
  exact ⟨m, rfl, Nat.le_trans (Nat.le_add_left 1 n) h.2⟩

end Examples.Interface.Counter
end NoStepIndex

end

module

public import NoStepIndex.HeapLang.Lib.Lock

/-! # Converting what a lock's rules give and take

Iris-Lean changes the resource that a lock protects by `is_lock_iff`, from `▷ □ (R₁ ∗-∗ R₂)`.
Here the handle keeps the code it was made with, whose invariant is that of its formula
(`HeapLang/Sig/Invariants.lean`), and a client of the interface of a lock
(`HeapLang/Lib/Lock.lean`) converts what the rules give and take: taking the lock gives every
proposition that what `R` means entails (`acquire_spec_wand`), and giving it back takes every
proposition that entails it (`release_spec_wand`), each a triple proved from the interface's by
`wp_apply`.

## Main statements
`acquire_spec_wand`, `release_spec_wand` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Interface.Lock
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Val)
open HeapLangNotation
open scoped Sig
open HeapLang (Lock)

variable {S : Sig} [L : Lock S] {G : S.Know} {P : S.Know → S.iProp}

/-- Taking the lock gives the token and every proposition that what `R` means entails. -/
theorem acquire_spec_wand (γ : L.name) (lk : Val) (R : S.Code) [R.Means P] {Q : S.iProp} :
    {{ L.isLock γ lk R ∗ □ (P G -∗ Q) }} hl(v(&L.acquire) v(&lk)) @ G ; ⊤
    {{ RET hl_val(#()); L.locked γ ∗ Q }} := by
  wp_start
  iintro %Φ ⟨Hlk, #Hc⟩ HΦ
  wp_apply L.acquire_spec γ lk R $$ Hlk with ⟨Hγ, HR⟩
  iapply HΦ
  iframe Hγ
  iapply Hc $$ HR

/-- Giving the lock back takes the token and every proposition that entails what `R` means. -/
theorem release_spec_wand (γ : L.name) (lk : Val) (R : S.Code) [R.Means P] {Q : S.iProp} :
    {{ L.isLock γ lk R ∗ L.locked γ ∗ □ (Q -∗ P G) ∗ Q }} hl(v(&L.release) v(&lk)) @ G ; ⊤
    {{ RET hl_val(#()); True }} := by
  wp_start
  iintro %Φ ⟨Hlk, Hγ, #Hc, HQ⟩ HΦ
  wp_apply L.release_spec γ lk R $$ [Hlk Hγ HQ]
  · iframe Hlk Hγ
    iapply Hc $$ HQ
  iexact HΦ

end Examples.Interface.Lock
end NoStepIndex

end

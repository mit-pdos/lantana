module

public import NoStepIndex.HeapLang.Lib.Lock

/-! # Converting what a lock's rules give and take

Where Iris-Lean changes the resource of a lock by `is_lock_iff`, a client of the interface of a
lock converts what the rules give and take: taking the lock gives what `R` means entails
(`acquire_spec_wand`), and giving it back takes what entails it (`release_spec_wand`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Interface.Lock
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Val)
open HeapLangNotation
open scoped Sig
open HeapLang (Lock)

variable {S : Sig} [L : Lock S] {G : S.Know} {P : S.Know → S.iProp}

theorem acquire_spec_wand (γ : L.name) (lk : Val) (R : S.Code) [R.Means P] {Q : S.iProp} :
    {{ L.isLock γ lk R ∗ □ (P G -∗ Q) }} hl(&L.acquire &lk) @ G ; ⊤
    {{ RET hl_val(#()); L.locked γ ∗ Q }} := by
  wp_start
  iintro %Φ ⟨Hlk, #Hc⟩ HΦ
  wp_apply L.acquire_spec γ lk R $$ Hlk with ⟨Hγ, HR⟩
  iapply HΦ
  iframe Hγ
  iapply Hc $$ HR

theorem release_spec_wand (γ : L.name) (lk : Val) (R : S.Code) [R.Means P] {Q : S.iProp} :
    {{ L.isLock γ lk R ∗ L.locked γ ∗ □ (Q -∗ P G) ∗ Q }} hl(&L.release &lk) @ G ; ⊤
    {{ RET hl_val(#()); True }} := by
  wp_start
  iintro %Φ ⟨Hlk, Hγ, #Hc, HQ⟩ HΦ
  wp_apply L.release_spec γ lk R $$ [Hlk Hγ HQ]
  · iframe Hlk Hγ
    iapply Hc $$ HQ
  iexact HΦ

end Tests.Interface.Lock
end NoStepIndex

end

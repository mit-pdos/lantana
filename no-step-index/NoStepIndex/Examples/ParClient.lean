module

public import NoStepIndex.HeapLang.Lib.Counter
public import NoStepIndex.HeapLang.Lib.Par
public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Sig.Standard

/-! # Two threads in parallel

A client of parallel composition (`HeapLang/Lib/Par.lean`) and of the counter with contributions
(`HeapLang/Lib/Counter.lean`): it makes a counter, adds one to it in each of two threads in
parallel, `incr c ‖ incr c`, and reads exactly `2` (`parClient_spec`). Each thread holds half of
the counter, and gives back half of it that has contributed `1`: the first thread's postcondition
is stored in the invariant of its handle, so it is a code, the native code of that half. The two
halves make the whole counter, which knows its value. The client is closed at the standard
signature with the tokens and the contributions (`parSig`), and is adequate from every state.

## Main statements
`parClient_spec`, `parClient_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.ParClient
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open scoped Sig
open HeapLang.Counter HeapLang.Par

/-- The namespace of the invariant of the counter of the client. -/
abbrev contribN : Namespace := nroot.@"contrib"

/-- Make a counter, add one to it in each of two threads in parallel, and read it. -/
def parClient : Exp := hl(
  let c := v(&newcounter) #();
  (v(&incr) c ‖ v(&incr) c);
  v(&read) c)

section Specs

variable {S : Sig} [Component (GenMap (FracAuth (A := Nat))) S.Base]

/-- The whole counter is two halves that have contributed nothing. -/
theorem ccounter_split (γ : GName) :
    ccounter (S := S) γ 1 0 ⊢ ccounter γ (Qp.half 1) 0 ∗ ccounter γ (Qp.half 1) 0 := by
  have h := (ccounter_op (S := S) γ (Qp.half 1) (Qp.half 1) 0 0).1
  rwa [Qp.half_add_half] at h

/-- Two halves that have contributed `1` each are the whole counter, which has contributed `2`. -/
theorem ccounter_join (γ : GName) :
    ccounter (S := S) γ (Qp.half 1) 1 ∗ ccounter γ (Qp.half 1) 1 ⊢ ccounter γ 1 2 := by
  have h := (ccounter_op (S := S) γ (Qp.half 1) (Qp.half 1) 1 1).2
  rwa [Qp.half_add_half] at h

variable [Component (GenMap TokenR) S.Base]

/-- The client reads `2`, at every knowledge. -/
theorem parClient_spec : {{ emp }} parClient {{ v, RET v; ⌜v = hl_val(#2)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold parClient
  wp_apply newcounter_contrib_spec contribN with %γ %l ⟨#Hctx, Hγ⟩
  · itrivial
  icases ccounter_split γ $$ Hγ with ⟨Hγ₁, Hγ₂⟩
  wp_pures
  wp_apply wp_par (fun _ => ↑(ccounter γ (Qp.half 1) 1)) (fun _ => ccounter γ (Qp.half 1) 1)
    $$ [Hγ₁ Hγ₂] with %v₁ %v₂ ⟨Hγ₁, Hγ₂⟩
  · isplitl [Hγ₁]
    · wp_apply incr_contrib_spec contribN γ l _ 0 $$ [Hγ₁]
      · iframe Hctx Hγ₁
      iintro H
      iexact H
    · wp_apply incr_contrib_spec contribN γ l _ 0 $$ [Hγ₂]
      · iframe Hctx Hγ₂
      iintro H
      iexact H
  ihave Hγ := ccounter_join γ $$ [$Hγ₁ $Hγ₂]
  wp_pures
  wp_apply read_contrib_spec_1 contribN γ l 2 $$ [Hγ] with -
  · iframe Hctx Hγ
  iapply HΦ
  ipureintro; rfl

end Specs

/-! ## Closed -/

/-- The standard signature with the tokens of the threads and the contributions of the counter. -/
abbrev parSig : Sig := heapSig (ExtRes := GenMap TokenR × GenMap (FracAuth (A := Nat)))

/-- The client is safe from every state and reads `2`. -/
theorem parClient_adequate (σ : State) : Adequate parClient σ (fun v => v = hl_val(#2)) :=
  Sig.triple_adequacy (S := parSig) parClient_spec σ

end Examples.ParClient
end NoStepIndex

end

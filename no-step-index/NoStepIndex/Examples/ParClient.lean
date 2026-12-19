module

public import NoStepIndex.HeapLang.Lib.Counter
public import NoStepIndex.HeapLang.Lib.Par
public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Sig.Standard

/-! # Two threads in parallel

A client of parallel composition and of the counter with contributions: `incr c ‖ incr c` on a
counter, then a read of exactly `2`. Each thread holds half of the counter and gives it back with
the contribution `1`; the first thread's postcondition is a code, as it is stored in the invariant
of its handle. Closed at the standard signature with the tokens and the contributions
(`parClient_adequate`). -/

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
  let c := &newcounter #();
  (&incr c ‖ &incr c);
  &read c)

section Specs

variable {S : Sig} [Component (GenMap (FracAuth (A := Nat))) S.Base]

theorem ccounter_split (γ : GName) :
    ccounter (S := S) γ 1 0 ⊢ ccounter γ (Qp.half 1) 0 ∗ ccounter γ (Qp.half 1) 0 := by
  have h := (ccounter_op (S := S) γ (Qp.half 1) (Qp.half 1) 0 0).1
  rwa [Qp.half_add_half] at h

theorem ccounter_join (γ : GName) :
    ccounter (S := S) γ (Qp.half 1) 1 ∗ ccounter γ (Qp.half 1) 1 ⊢ ccounter γ 1 2 := by
  have h := (ccounter_op (S := S) γ (Qp.half 1) (Qp.half 1) 1 1).2
  rwa [Qp.half_add_half] at h

variable [Component (GenMap TokenR) S.Base]

theorem parClient_spec : {{ emp }} parClient {{ v, RET v; ⌜v = hl_val(#2)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold parClient
  wp_apply newcounter_contrib_spec contribN with %γ %l ⟨#Hctx, Hγ⟩
  icases ccounter_split γ $$ Hγ with ⟨Hγ₁, Hγ₂⟩
  wp_smart_apply wp_par (fun _ => ↑(ccounter γ (Qp.half 1) 1)) (fun _ => ccounter γ (Qp.half 1) 1)
    $$ [Hγ₁] [Hγ₂] with %v₁ %v₂ ⟨Hγ₁, Hγ₂⟩
  · wp_apply incr_contrib_spec $$ [$Hctx $Hγ₁] with H
    iexact H
  · wp_apply incr_contrib_spec $$ [$Hctx $Hγ₂] with H
    iexact H
  ihave Hγ := ccounter_join γ $$ [$Hγ₁ $Hγ₂]
  wp_smart_apply read_contrib_spec_1 $$ [$Hctx $Hγ] with -
  iapply HΦ
  ipureintro; rfl

end Specs

/-! ## Closed -/

/-- The standard signature with the tokens of the threads and the contributions of the counter. -/
abbrev parSig : Sig := heapSig (ExtRes := GenMap TokenR × GenMap (FracAuth (A := Nat)))

theorem parClient_adequate (σ : State) : Adequate parClient σ (fun v => v = hl_val(#2)) :=
  Sig.triple_adequacy (S := parSig) parClient_spec σ

end Examples.ParClient
end NoStepIndex

end

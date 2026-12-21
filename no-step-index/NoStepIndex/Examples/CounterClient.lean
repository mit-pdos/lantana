module

public import NoStepIndex.HeapLang.Lib.Counter
public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Sig.Standard

/-! # A client of the monotone counter

A client written against the specifications of the monotone counter alone: it adds one to a
counter in a forked thread and twice in the main thread, and reads at least `2`. Both threads hold
the persistent lower bound `mcounter N l n`; the invariant of the counter stays in the library.
Closed at the standard signature with the monotone numbers (`counterClient_adequate`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.CounterClient
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open scoped Sig
open HeapLang.Counter

/-- The namespace of the invariant of the counter of the client. -/
abbrev counterN : Namespace := nroot.@"counter"

/-- Make a counter, add one to it in a forked thread and twice in this one, and read it. -/
def counterClient : Exp := hl(
  let c := &newcounter #();
  fork(&incr c);
  &incr c;
  &incr c;
  &read c)

variable {S : Sig} [Component (GenMap MonoNat) S.Base]

theorem counterClient_spec :
    {{ emp }} counterClient
    {{ v, RET v; ⌜∃ n : Nat, v = hl_val(#n) ∧ 2 ≤ n⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold counterClient
  wp_apply newcounter_mono_spec counterN with %l #Hc
  wp_pures
  wp_fork
  · -- The forked thread: add one.
    wp_apply incr_mono_spec $$ Hc with -
    itrivial
  · -- The main thread: add one twice, and read.
    wp_smart_apply incr_mono_spec $$ Hc with #Hc
    wp_smart_apply incr_mono_spec $$ Hc with #Hc
    wp_smart_apply read_mono_spec $$ Hc with %i ⟨%hle, -⟩
    iapply HΦ
    ipureintro
    exact ⟨i, rfl, hle⟩

/-! ## Closed -/

/-- The standard signature with the monotone numbers. -/
abbrev counterSig : Sig := heapSig (ExtRes := GenMap MonoNat)

theorem counterClient_adequate (σ : State) :
    Adequate counterClient σ (fun v => ∃ n : Nat, v = hl_val(#n) ∧ 2 ≤ n) :=
  Sig.triple_adequacy (S := counterSig) counterClient_spec σ

end Examples.CounterClient
end NoStepIndex

end

module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics
public import NoStepIndex.Tests.ProgramLogic.Knowledge.Ambient

/-! # Linking at a signature

A library and its client proved against a call specification, by the level's weakest precondition
`S.level.gwpAt G J ⊥ ⊥ E e Φ`, then closed by an implementation into the weakest precondition of
the signature (`client_closed`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Interface.Linking
open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig
open Tests.ProgramLogic.Knowledge.Ambient (twice client incr incr_step)
open Formula

variable {S : Sig}

/-- The specification of the operation `f` at the signature: a call `f #n` returns `#(n + 1)`. -/
abbrev incrSpec (f : Val) : CallSpec S.Base S.GF Exp Val :=
  Tests.ProgramLogic.Knowledge.Ambient.incrSpec f

theorem twice_wp (f : Val) (n : Int) (G : S.Know) (E : NSet Name) :
    ⊢ S.level.gwpAt G (incrSpec f) ⊥ ⊥ E hl(&(twice f) #n)
      fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝) := by
  unfold twice
  wp_pures
  wp_bind
  iapply CallSpec.gwp_call_le (CallSpec.le_refl _)
  iexists n
  isplitr
  · itrivial
  isplitr
  · ipureintro; exact ⟨rfl, empty_subset, rfl⟩
  iintro %v %hv
  subst hv
  iapply CallSpec.gwp_call_le (CallSpec.le_refl _)
  iexists n + 1
  isplitr
  · itrivial
  isplitr
  · ipureintro; exact ⟨rfl, empty_subset, rfl⟩
  iintro %v %hv
  subst hv
  ipureintro
  rw [Int.add_assoc]
  rfl

theorem client_wp (f : Val) (G : S.Know) (E : NSet Name) :
    ⊢ S.level.gwpAt G (incrSpec f) ⊥ ⊥ E (client f) fun v => iprop(⌜v = hl_val(#4)⌝) := by
  unfold client
  wp_bind
  iapply gwp_wand
  isplitl []
  · iapply twice_wp f 0 G E
  iintro %v %hv
  obtain rfl : v = hl_val(#(2 : Int)) := hv
  iapply gwp_wand
  isplitl []
  · iapply twice_wp f 2 G E
  iintro %v %hv
  ipureintro
  exact hv

/-- Closed against no call, the weakest precondition is the signature's, at the knowledge. -/
theorem client_closed (G : S.Know) (E : NSet Name) :
    ⊢ WP (client incr) @ G ; E {{ v, ⌜v = hl_val(#4)⌝ }} :=
  (client_wp incr G E).trans <| (gwp_mono_callSpec CallSpec.le_union_left).trans <|
    (CallSpec.pwp_close incr_step).trans gwp_of_empty

end Tests.Interface.Linking
end NoStepIndex

end

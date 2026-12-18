module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics
public import NoStepIndex.Examples.ProgramLogic.Knowledge.Ambient

/-! # Linking at a signature

A library proved against a call specification, a client of it, and the two closed into the
weakest precondition of the signature, at every signature `S`. The specification `incrSpec f` of
`Examples/ProgramLogic/Knowledge/Ambient.lean` asks that a call `f #n` return `#(n + 1)`; the
library `twice f`, which calls `f` twice, returns `#(n + 2)` against it at every knowledge
(`twice_wp`, in the notation `WP[J] e @ G; E {{ v, … }}`), and so the client, which calls it
twice from `#0`, returns `#4` (`client_wp`). The operation `incr` implements the specification by
a pure step (`Knowledge.Ambient.incr_step`), so the weakest precondition of the client of `incr`
against it is one against no call specification (`CallSpec.pwp_close`), the weakest precondition
at the knowledge (`client_closed`), and the client is adequate at every signature
(`client_adequate`).

## Main statements
`twice_wp`, `client_wp`, `client_closed`, `client_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Interface.Linking
open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig
open Knowledge.Ambient (twice client incr incr_step)

variable {S : Sig}

/-- The specification of the operation `f` at the signature: a call `f #n` returns `#(n + 1)`. -/
abbrev incrSpec (f : Val) : CallSpec S.Base S.GF Exp Val := Knowledge.Ambient.incrSpec f

/-- The library, against the specification: `twice f #n` returns `#(n + 2)`, from the two calls
of `f` that the specification answers. -/
theorem twice_wp (f : Val) (n : Int) (G : S.Know) (E : NSet Name) :
    ⊢ WP[incrSpec f] hl(v(&(twice f)) #n) @ G; E {{ v, ⌜v = hl_val(#((n + 2 : Int)))⌝ }} := by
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

/-- The client, against the specification: it returns `#4`. -/
theorem client_wp (f : Val) (G : S.Know) (E : NSet Name) :
    ⊢ WP[incrSpec f] (client f) @ G; E {{ v, ⌜v = hl_val(#4)⌝ }} := by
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

/-- The client of `incr`, closed: its weakest precondition against the specification is the
weakest precondition at the knowledge. -/
theorem client_closed (G : S.Know) (E : NSet Name) :
    ⊢ WP (client incr) @ G; E {{ v, ⌜v = hl_val(#4)⌝ }} :=
  (client_wp incr G E).trans <| (gwp_mono_callSpec CallSpec.le_union_left).trans <|
    CallSpec.pwp_close incr_step

/-- At every signature, from every state, no thread of the client of `incr` is stuck, and the
client returns `#4`. -/
theorem client_adequate (S : Sig) (σ : State) :
    Adequate (client incr) σ (fun v => v = hl_val(#4)) :=
  Sig.wp_adequacy (client_closed (S := S) S.known ⊤) σ

end Examples.Interface.Linking
end NoStepIndex

end

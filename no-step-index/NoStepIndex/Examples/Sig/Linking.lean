module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics
public import NoStepIndex.Examples.ProgramLogic.Knowledge.Ambient

/-! # Linking at a signature

A library proved against a call specification, a client of it, and the two closed into the
weakest precondition of the signature, at every signature `S`; then the same library and client
as Iris states them, with the specification of the operation a persistent hypothesis.

- Against a call specification: the specification `incrSpec f` of
  `Examples/ProgramLogic/Knowledge/Ambient.lean` asks that a call `f #n` return `#(n + 1)`; the
  library `twice f`, which calls `f` twice, returns `#(n + 2)` against it at every knowledge
  (`twice_wp`), and so the client, which calls it twice from `#0`, returns `#4` (`client_wp`).
  A weakest precondition against a call specification is the level's word,
  `S.level.gwpAt G J ⊥ ⊥ E e Φ`, of the general program logic: the signature's is against the
  calls at its knowledge. The operation `incr` implements the specification by a pure step
  (`Knowledge.Ambient.incr_step`), so the weakest precondition of the client of `incr` against it
  is one against no call specification (`CallSpec.pwp_close`), so against the calls at the
  knowledge, the weakest precondition of the signature (`client_closed`), and the client is
  adequate at every signature (`client_adequate`).
- As Iris states them: the library and the client take the specification of `f`, a weakest
  precondition at every argument, as a persistent precondition (`twice_spec`, `client_spec`),
  with no call specification; `incr` meets it by its pure steps (`incr_spec`), and the client of
  `incr` is adequate (`client_incr_adequate`).

## Main statements
`twice_wp`, `client_wp`, `client_closed`, `client_adequate`, `twice_spec`, `client_spec`,
`client_incr_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Interface.Linking
open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig
open Knowledge.Ambient (twice client incr incr_step)
open Formula

variable {S : Sig}

/-- The specification of the operation `f` at the signature: a call `f #n` returns `#(n + 1)`. -/
abbrev incrSpec (f : Val) : CallSpec S.Base S.GF Exp Val := Knowledge.Ambient.incrSpec f

/-- The library, against the specification: `twice f #n` returns `#(n + 2)`, from the two calls
of `f` that the specification answers. -/
theorem twice_wp (f : Val) (n : Int) (G : S.Know) (E : NSet Name) :
    ⊢ S.level.gwpAt G (incrSpec f) ⊥ ⊥ E hl(v(&(twice f)) #n)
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

/-- The client, against the specification: it returns `#4`. -/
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

/-- The client of `incr`, closed: its weakest precondition against the specification is one
against no call, so the weakest precondition at the knowledge. -/
theorem client_closed (G : S.Know) (E : NSet Name) :
    ⊢ WP (client incr) @ G ; E {{ v, ⌜v = hl_val(#4)⌝ }} :=
  (client_wp incr G E).trans <| (gwp_mono_callSpec CallSpec.le_union_left).trans <|
    (CallSpec.pwp_close incr_step).trans gwp_of_empty

/-- At every signature, from every state, no thread of the client of `incr` is stuck, and the
client returns `#4`. -/
theorem client_adequate (S : Sig) (σ : State) :
    Adequate (client incr) σ (fun v => v = hl_val(#4)) :=
  Sig.wp_adequacy (client_closed (S := S) S.known ⊤) σ

/-! ## As Iris states them -/

/-- The library, from the specification of `f` as Iris states it, a persistent precondition:
`twice f #n` returns `#(n + 2)`, from the two calls of `f`. -/
theorem twice_spec (f : Val) (n : Int) {G : S.Know} {E : NSet Name} :
    {{ □ ∀ (m : Int) (Ψ : Val → S.iProp), (∀ v, ⌜v = hl_val(#((m + 1 : Int)))⌝ -∗ Ψ v) -∗
        WP hl(v(&f) #m) @ G ; E {{ Ψ }} }}
      hl(v(&(twice f)) #n) @ G ; E {{ v, RET v; ⌜v = hl_val(#((n + 2 : Int)))⌝ }} := by
  wp_start
  iintro %Φ #Hf HΦ
  unfold twice
  wp_pures
  wp_apply Hf with %v %hv
  subst hv
  wp_apply Hf with %v %hv
  subst hv
  iapply HΦ
  ipureintro
  rw [Int.add_assoc]
  rfl

/-- The client, from the specification of `f` as Iris states it: it returns `#4`. -/
theorem client_spec (f : Val) {G : S.Know} {E : NSet Name} :
    {{ □ ∀ (m : Int) (Ψ : Val → S.iProp), (∀ v, ⌜v = hl_val(#((m + 1 : Int)))⌝ -∗ Ψ v) -∗
        WP hl(v(&f) #m) @ G ; E {{ Ψ }} }}
      (client f) @ G ; E {{ v, RET v; ⌜v = hl_val(#4)⌝ }} := by
  wp_start
  iintro %Φ #Hf HΦ
  unfold client
  wp_apply twice_spec f 0 $$ Hf with %v %hv
  obtain rfl : v = hl_val(#(2 : Int)) := hv
  wp_apply twice_spec f 2 $$ Hf with %v %hv
  iapply HΦ
  ipureintro
  exact hv

/-- The operation `incr` meets the specification as Iris states it, by its pure steps. -/
theorem incr_spec {G : S.Know} {E : NSet Name} :
    ⊢@{S.iProp} □ ∀ (m : Int) (Ψ : Val → S.iProp), (∀ v, ⌜v = hl_val(#((m + 1 : Int)))⌝ -∗ Ψ v) -∗
      WP hl(v(&incr) #m) @ G ; E {{ Ψ }} := by
  iintro !> %m %Ψ HΨ
  unfold incr
  wp_pures
  iapply HΨ
  ipureintro
  rfl

/-- The client of `incr`: it returns `#4`, from the specification of `incr`. -/
theorem client_incr_spec : {{ emp }} (client incr) {{ v, RET v; ⌜v = hl_val(#4)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  wp_apply client_spec incr $$ [] HΦ
  iapply incr_spec

/-- At every signature, from every state, no thread of the client of `incr` is stuck, and the
client returns `#4`. -/
theorem client_incr_adequate (S : Sig) (σ : State) :
    Adequate (client incr) σ (fun v => v = hl_val(#4)) :=
  Sig.triple_adequacy (client_incr_spec (S := S)) σ

end Examples.Interface.Linking
end NoStepIndex

end

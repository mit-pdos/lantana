import NoStepIndex.Model.Formula.Above
import NoStepIndex.ProgramLogic.Formula.Calls

/-! # Importing the call claims of a lower world

Above a level at a knowledge `K₀` (`Level.Above`), a local call claim of the lower rank is
promoted to a call claim of the rank above with the same mask code and expression, whose
postcondition at each value is the native leaf of its reading at `K₀` (`Level.promoteCall`), so
it reads above as it reads below (`Level.Above.post_eq`). Against a theory above with the calls
installed, at a mask map that reads every code as a larger set (`MaskMap.Le`), a plain weakest
precondition at `K₀` gives the known promoted claim (`Level.Above.import_plain`), and so does a
known claim of a theory below whose ambient calls are calls above or runs of claims known above
(`Level.Above.import_known`). Neither theory need have only the calls. See
`docs/two-foundations.md` §5.

## Main statements

`Level.Above.import_plain`, `Level.Above.import_known`, `Level.Above.run` -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l

variable {I : Type u} [Rank I] {M : Type (max u v)} {Expr Val : Type l}
  {S A : Signature.{max u v l}} {B : Type (max v l)} [UCMRA B]
  {GF : Type (max u v l) → Type (max u v l)} [∀ X, UCMRA (GF X)] {r r' : I}

open Formula.Notation

/-- The local call claim `a` of the rank `r` as a local call claim of the rank `r'`: the same mask
code and expression, and at each value the native leaf of the rank `r'` that represents the
postcondition of `a` read at `K₀`. -/
def Level.promoteCall (L : Level S A B GF r) (K₀ : Know) (r' : I)
    (a : Local (calls M Expr Val)) :
    Args (calls M Expr Val) (Carrier B GF r') (Form S A (Carrier B GF r')) :=
  callClaim (callMask a) (callExpr a) fun w => .native (repr r' (L.eval K₀ (callPost a w)))

section Licence
variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  {L : Level S A B GF r} [FragmentIn (calls M Expr Val) A]

/-- The runs of the call claims known in `T`, with their postconditions read at `G`: the token of
a run is what is known of its claim. -/
abbrev Theory.knownRuns (T : Theory L) (masks : MaskMap r M) (G : Know) :
    CallSpec (IProp I B GF) (IName I) Expr Val :=
  CallSpec.family (fun a => T.known (Claim.inject a))
    ((callsClaims L masks G).runOne fun a => G (Claim.inject a))

end Licence

namespace Level.Above
variable {L : Level S A B GF r} {K₀ : Know} {L' : Level S A B GF r'} (h : L.Above K₀ L')
include h

/-- The postcondition of the promoted claim reads above as that of the claim below at `K₀`. -/
theorem post_eq (G : Claim S A (Carrier B GF r') → IProp I B GF) (a : Local (calls M Expr Val))
    (w : Val) : L'.eval G (callPost (L.promoteCall K₀ r' a) w) = L.eval K₀ (callPost a w) :=
  lift_repr (h.fits_eval (callPost a w))

variable [InvIn GF (Form S A)] {State Obs : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]

/-- The promoted claim runs above with the postcondition of the claim below at `K₀`. -/
theorem run (T' : Theory L') (masks' : MaskMap r' M)
    (J' : CallSpec (IProp I B GF) (IName I) Expr Val) [Calls T' masks' J']
    (a : Local (calls M Expr Val)) :
    T'.known (Claim.inject (L.promoteCall K₀ r' a)) ⊢
      T'.wp masks' J' (callMask a) (callExpr a) fun w => L.eval K₀ (callPost a w) :=
  T'.run_of_eq masks' J' (h.post_eq _ a)

variable {masks : MaskMap r M} {masks' : MaskMap r' M}
  {J J' : CallSpec (IProp I B GF) (IName I) Expr Val}

/-- Import a plain weakest precondition: at `K₀` it gives the known promoted claim in every theory
above with the calls installed against a call specification that contains `J`. -/
theorem import_plain (T' : Theory L') [Calls T' masks' J'] (hm : masks.Le masks') (hJ : J ≤ J')
    (a : Local (calls M Expr Val)) :
    pwp L.domain (L.dec K₀) J ⊥ (masks.read (callMask a)) (callExpr a)
        (fun w => L.eval K₀ (callPost a w)) ⊢
      T'.known (Claim.inject (L.promoteCall K₀ r' a)) :=
  (gwp_mono_iface hJ).trans <|
    T'.known_of_subWorld masks' J'
      (p := fun w => Encoded.native (L.eval K₀ (callPost a w)) (h.fits_eval _))
      (fun G _ => h.subWorld G) (hm _) fun _ _ _ => .rfl

end Level.Above

section Known
variable [InvIn GF (Form S A)] {State Obs : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val] {L : Level S A B GF r} {L' : Level S A B GF r'}
  {masks : MaskMap r M} {masks' : MaskMap r' M}
  {J J' : CallSpec (IProp I B GF) (IName I) Expr Val} [FragmentIn (calls M Expr Val) A]

/-- Import a known claim: a call claim known in a theory `T` below gives the known promoted claim
in a theory `T'` above, if at every global knowledge `G'` above each call of `J` is a call of `J'`
or a run of a claim known in `T'` (`hJ`). The calls are at one slot of the shared ask signature,
installed in both theories. The first step of the claim below stays a step above. -/
theorem Level.Above.import_known (T : Theory L) [JudgmentIn T (callsJudgment L masks J)]
    (h : L.Above T.known L') (T' : Theory L') [JudgmentIn T' (callsJudgment L' masks' J')]
    (hm : masks.Le masks') (hJ : ∀ G', T'.Global G' → J ≤ T'.knownRuns masks' G' ∪ J')
    (a : Local (calls M Expr Val)) :
    T.known (Claim.inject a) ⊢ T'.known (Claim.inject (L.promoteCall T.known r' a)) := by
  letI : Calls T masks J := ⟨inferInstance⟩
  letI : Calls T' masks' J' := ⟨inferInstance⟩
  have hK := T.callsClaims_consistent masks J
  refine T'.known_intro fun G' hG' => (hK a).trans ?_
  rw [T'.valid_call masks' J']
  have hval : ∀ b, T'.known (Claim.inject b) ⊢
      (callsClaims L' masks' G').valid L'.domain J' (fun z => G' (Claim.inject z)) b := fun b =>
    T'.valid_call masks' J' G' b ▸ hG'.known_le_valid (Claim.inject b)
  have hJ₀ := CallSpec.le_trans (hJ G' hG') <| CallSpec.union_le
    (CallSpec.le_trans (CallSpec.family_mono hval) CallSpec.le_union_left)
    CallSpec.le_union_right
  have hJ₁ := CallSpec.le_trans (hJ G' hG') <| CallSpec.union_le
    (CallSpec.le_trans (CallSpec.family_mono fun b => hG'.known_le (Claim.inject b))
      CallSpec.le_union_left) CallSpec.le_union_right
  refine (wpStep_monotone (fun _ => hK.pwp_close) _).trans ?_
  exact (callsClaims L' masks' G').valid_of_subWorld (c := L.promoteCall T.known r' a)
    (h.subWorld G') hJ₀ hJ₁ (hm _) fun w => (BiEntails.of_eq (h.post_eq G' a w)).2

end Known

end Formula
end NoStepIndex

end

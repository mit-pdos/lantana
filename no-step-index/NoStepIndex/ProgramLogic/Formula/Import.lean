module

public import NoStepIndex.Model.Formula.Above
public import NoStepIndex.ProgramLogic.Formula.Calls

/-! # Importing the call claims of a lower level

Above a level at a knowledge `G₀` (`Level.Above`), a local call claim of the lower rank is
promoted to a call claim of the rank above with the same mask code and expression, whose
postcondition at each value is the native leaf of its reading at `G₀` (`Level.promoteCall`). The
runs of the call claims known in a theory are a call specification (`Theory.knownRuns`), whose
calls a known claim answers (`Theory.knownRuns_spec_of_known`). A promoted claim reads above as it
reads below (`Level.Above.eval_callPost_promoteCall`) and runs above (`Level.Above.known_wp`).
Against a theory above with the calls installed, at a mask map that reads every mask code as a
larger set (`MaskMap.Le`), a plain weakest precondition at `G₀` gives the known promoted claim
(`Level.Above.import_plain`), and so does a known claim of a theory below whose ambient calls are
calls above or runs of claims known above (`Level.Above.import_known`). Neither theory need have
only the calls. See `docs/two-foundations.md` §5.

## Main statements

`Level.Above.import_plain`, `Level.Above.import_known`, `Level.Above.known_wp` -/

@[expose] public noncomputable section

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
postcondition of `a` read at `G₀`. -/
def Level.promoteCall (L : Level S A B GF r) (G₀ : Know) (r' : I)
    (a : Local (calls M Expr Val)) :
    Args (calls M Expr Val) (Carrier B GF r') (Form S A (Carrier B GF r')) :=
  callClaim (callMask a) (callExpr a) fun v => .native (repr r' (L.eval G₀ (callPost a v)))

section Licence
variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  [InvIn GF (Form S A)] {L : Level S A B GF r} [FragmentIn (calls M Expr Val) A]

/-- The runs of the call claims known in `T`, with their postconditions read at `G`: the token of
a run is what is known of its claim. -/
abbrev Theory.knownRuns (T : Theory L) {masks : MaskMap r M}
    {J : CallSpec (IProp I B GF) (IName I) Expr Val} [Calls T masks J] (G : Know) :
    CallSpec (IProp I B GF) (IName I) Expr Val :=
  CallSpec.family (fun a => T.known (Claim.inject a))
    ((callsClaims L masks G).runOne fun a => G (Claim.inject a))

variable {T : Theory L} {masks : MaskMap r M} {J : CallSpec (IProp I B GF) (IName I) Expr Val}
  [Calls T masks J] {G : Know}

/-- A known claim of a family of codes, at a mask that contains its mask, answers a call of the
runs of the known claims with every postcondition that the meanings of the codes at `G` give. -/
theorem Theory.knownRuns_spec_of_known {W : NSet (IName I) × Expr × (Val → IProp I B GF) →
    IProp I B GF} {E : M} {E' : NSet (IName I)} {e : Expr} {p : Val → Code L}
    {Q : Val → IProp I B GF} :
    T.known (Claim.inject (Code.callClaim E e p)) ∗
        iprop(⌜NSet.Subset (masks.read E) E' ∧ toVal e = none⌝) ∗ (∀ v, (p v).pred G -∗ Q v) ⊢
      (T.knownRuns G).spec W E' e Q := by
  rw [Claims.family_runOne_spec]
  iintro ⟨Hc, %h, HQ⟩
  iexists Code.callClaim E e p
  isplitl [Hc]
  · iexact Hc
  isplitr
  · ipureintro
    exact ⟨rfl, h⟩
  · iintro %v Hv
    iapply HQ
    iapply (BiEntails.of_eq (Code.eval_callPost_callClaim G E e p v)).1
    iexact Hv

end Licence

namespace Level.Above
variable {L : Level S A B GF r} {G₀ : Know} {L' : Level S A B GF r'} (h : L.Above G₀ L')
include h

theorem eval_callPost_promoteCall (G : Claim S A (Carrier B GF r') → IProp I B GF)
    (a : Local (calls M Expr Val)) (v : Val) :
    L'.eval G (callPost (L.promoteCall G₀ r' a) v) = L.eval G₀ (callPost a v) :=
  lift_repr (h.fits_eval (callPost a v))

variable [InvIn GF (Form S A)] {State Obs : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val] [FragmentIn (calls M Expr Val) A]

/-- The promoted claim of a family of codes runs above with the meanings of the codes at `G₀`. -/
theorem known_wp (T' : Theory L') {masks' : MaskMap r' M}
    {J' : CallSpec (IProp I B GF) (IName I) Expr Val} [Calls T' masks' J'] (E : M) (e : Expr)
    (p : Val → Code L) :
    T'.known (Claim.inject (L.promoteCall G₀ r' (Code.callClaim E e p))) ⊢
      T'.wp E e fun v => (p v).pred G₀ :=
  T'.known_plain_of_eq fun v => (h.eval_callPost_promoteCall _ _ v).trans ((p v).read G₀)

/-- The promoted claim of a family of codes runs above with every postcondition that the meanings
of the codes at `G₀` give. -/
theorem known_wp_wand (T' : Theory L') {masks' : MaskMap r' M}
    {J' : CallSpec (IProp I B GF) (IName I) Expr Val} [Calls T' masks' J'] {E : M} {e : Expr}
    {p : Val → Code L} {Φ : Val → IProp I B GF} :
    T'.known (Claim.inject (L.promoteCall G₀ r' (Code.callClaim E e p))) ∗
        (∀ v, (p v).pred G₀ -∗ Φ v) ⊢
      T'.wp E e Φ :=
  (sep_mono_left (h.known_wp T' E e p)).trans pwp_wand

variable {masks : MaskMap r M} {masks' : MaskMap r' M}
  {J J' : CallSpec (IProp I B GF) (IName I) Expr Val}

/-- Import a plain weakest precondition: at `G₀`, of the claim of a family of codes, it gives the
known promoted claim in every theory above with the calls installed against a call specification
that contains `J`. -/
theorem import_plain (T' : Theory L') [Calls T' masks' J'] (hm : masks.Le masks') (hJ : J ≤ J')
    (E : M) (e : Expr) (p : Val → Code L) :
    pwp L.domain (L.dec G₀) J ⊥ (masks.read E) e (fun v => (p v).pred G₀) ⊢
      T'.known (Claim.inject (L.promoteCall G₀ r' (Code.callClaim E e p))) :=
  (gwp_mono_callSpec hJ).trans <|
    T'.known_of_fupdLe
      (p := fun v => Code.native (L.eval G₀ (p v).form) (h.fits_eval _))
      (fun G _ => h.fupdLe G) (hm _) fun _ _ v => (BiEntails.of_eq ((p v).read G₀)).2

/-- `Level.Above.import_plain` at a theory above whose mask map is the mask map above. -/
theorem import_plain_above (T' : Theory L') [Calls T' (masks.above (Std.le_of_lt h.lt)) J']
    (hJ : J ≤ J') (E : M) (e : Expr) (p : Val → Code L) :
    pwp L.domain (L.dec G₀) J ⊥ (masks.read E) e (fun v => (p v).pred G₀) ⊢
      T'.known (Claim.inject (L.promoteCall G₀ r' (Code.callClaim E e p))) :=
  h.import_plain T' (masks.le_above _) hJ E e p

end Level.Above

section Known
variable [InvIn GF (Form S A)] {State Obs : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val] {L : Level S A B GF r} {L' : Level S A B GF r'}
  {masks : MaskMap r M} {masks' : MaskMap r' M}
  {J J' : CallSpec (IProp I B GF) (IName I) Expr Val} [FragmentIn (calls M Expr Val) A]

/-- Import a known claim: a call claim known in a theory `T` below gives the known promoted claim
in a theory `T'` above, if at every generated knowledge `G'` above each call of `J` is a call of
`J'` or a run of a claim known in `T'` (`hJ`). The calls are at one slot of the shared ask
signature, installed in both theories. The first step of the claim below stays a step above. -/
theorem Level.Above.import_known (T : Theory L) [Calls T masks J] (h : L.Above T.known L')
    (T' : Theory L') [Calls T' masks' J'] (hm : masks.Le masks')
    (hJ : ∀ G', T'.Generated G' → J ≤ T'.knownRuns G' ∪ J')
    (a : Local (calls M Expr Val)) :
    T.known (Claim.inject a) ⊢ T'.known (Claim.inject (L.promoteCall T.known r' a)) :=
  T'.known_inject_intro (callsValidity L' masks' J') fun G' hG' =>
    T.callsClaims_consistent.valid_fupdLe (hG'.known_inject_le_valid (callsValidity L' masks' J'))
      (fun b => hG'.known_le (Claim.inject b)) (h.fupdLe G') (hJ G' hG') rfl (hm _)
      fun v => (BiEntails.of_eq (h.eval_callPost_promoteCall G' a v)).2

theorem Level.Above.import_known_above (T : Theory L) [Calls T masks J] (h : L.Above T.known L')
    (T' : Theory L') [Calls T' (masks.above (Std.le_of_lt h.lt)) J']
    (hJ : ∀ G', T'.Generated G' → J ≤ T'.knownRuns G' ∪ J')
    (a : Local (calls M Expr Val)) :
    T.known (Claim.inject a) ⊢ T'.known (Claim.inject (L.promoteCall T.known r' a)) :=
  h.import_known T T' (masks.le_above _) hJ a

end Known

end Formula
end NoStepIndex

end

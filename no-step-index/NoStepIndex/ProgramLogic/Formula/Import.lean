module

public import NoStepIndex.Model.Formula.Above
public import NoStepIndex.ProgramLogic.Formula.Calls

/-! # Importing the call claims of a lower level

How a library verified at a lower rank is used above. Above a level at a knowledge `G₀`
(`Level.Above`), a local call claim of the lower rank is promoted to one of the rank above with
the same mask and expression, whose postcondition is the native leaf of its reading at `G₀`
(`Level.promoteCall`), so it reads above as below and runs above (`Level.Above.known_wp`). A mask
is a set of names at every rank, so a claim keeps its mask: against a theory above with the calls
installed, a plain weakest precondition under the bound of the level below at `G₀` gives the known
promoted claim (`Level.Above.import_plain`, from `Level.Above.fupdLe`, `Model/Formula/Above.lean`),
and so does a known claim below whose ambient calls are calls above or runs of claims known above
(`Theory.knownRuns`, `Level.Above.import_known`): both are the validity above from a weakest
precondition under the bound and the decoder below (`Theory.Generated.valid_of_fupdLe`). The import
is one-way and needs a higher rank (`Examples/ProgramLogic/Formula/NoSameRankImport.lean`). See
`docs/two-foundations.md` §5. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals (Ordinal)

variable {Expr Val : Type} {S A : Signature.{1}} {B : Type} [UCMRA B] {GF : Type 1 → Type 1}
  [∀ X, UCMRA (GF X)] {r r' : Ordinal.{0}}

open Formula.Notation

/-- The local call claim `a` of the rank `r` as a local call claim of the rank `r'`: the same mask
and expression, and at each value the native leaf of the rank `r'` that represents the
postcondition of `a` read at `G₀`. -/
def Level.promoteCall (L : Level S A B GF r) (G₀ : Cl → iProp B GF) (r' : Ordinal.{0})
    (a : Local (calls Expr Val)) :
    Args (calls Expr Val) (Carrier B GF r') (Form S A (Carrier B GF r')) :=
  callClaim (callMask a) (callExpr a) fun v => .native (repr r' (L.eval G₀ (callPost a v)))

namespace Level.Above
variable {L : Level S A B GF r} {G₀ : Cl → iProp B GF} {L' : Level S A B GF r'} (h : L.Above G₀ L')
include h

theorem eval_callPost_promoteCall (G : Claim S A (Carrier B GF r') → iProp B GF)
    (a : Local (calls Expr Val)) (v : Val) :
    L'.eval G (callPost (L.promoteCall G₀ r' a) v) = L.eval G₀ (callPost a v) :=
  lift_repr (h.fits_eval (callPost a v))

variable [InvIn GF (Form S A)] {State Obs : Type _} [Language Expr State Obs Val]
  [ProgramG B GF State Val] [FragmentIn (calls Expr Val) A]

/-- The promoted claim of a family of codes runs above with the meanings of the codes at `G₀`. -/
theorem known_wp (T' : Theory L') {J' : CallSpec B GF Expr Val} [Calls T' J']
    (E : NSet Name) (e : Expr) (p : Val → Code L) :
    T'.known (Claim.inject (L.promoteCall G₀ r' (Code.callClaim E e p))) ⊢
      T'.wp E e fun v => (p v).pred G₀ :=
  T'.known_plain_of_eq fun v => (h.eval_callPost_promoteCall _ _ v).trans ((p v).read G₀)

/-- The promoted claim of a family of codes runs above with every postcondition that the meanings
of the codes at `G₀` give. -/
theorem known_wp_wand (T' : Theory L') {J' : CallSpec B GF Expr Val}
    [Calls T' J'] {E : NSet Name} {e : Expr} {p : Val → Code L} {Φ : Val → iProp B GF} :
    T'.known (Claim.inject (L.promoteCall G₀ r' (Code.callClaim E e p))) ∗
        (∀ v, (p v).pred G₀ -∗ Φ v) ⊢
      T'.wp E e Φ :=
  (sep_mono_left (h.known_wp T' E e p)).trans pwp_wand

variable {J J' : CallSpec B GF Expr Val}

/-- Import a plain weakest precondition: under the bound of the level below at `G₀`, of the claim
of a family of codes at the mask `E`, it gives the known promoted claim at the mask `E` in every
theory above with the calls installed against a call specification that contains `J`. -/
theorem import_plain (T' : Theory L') [Calls T' J'] (hJ : J ≤ J') (E : NSet Name) (e : Expr)
    (p : Val → Code L) :
    pwp L.bound (L.dec G₀) J ⊥ E e (fun v => (p v).pred G₀) ⊢
      T'.known (Claim.inject (L.promoteCall G₀ r' (Code.callClaim E e p))) :=
  (gwp_mono_callSpec hJ).trans <|
    T'.known_of_fupdLe
      (p := fun v => Code.native (L.eval G₀ (p v).form) (h.fits_eval _))
      (fun G _ => h.fupdLe G) subset_refl fun _ _ v => (BiEntails.of_eq ((p v).read G₀)).2

end Level.Above

section Known
variable [InvIn GF (Form S A)] {State Obs : Type _} [Language Expr State Obs Val]
  [ProgramG B GF State Val] {L : Level S A B GF r} {L' : Level S A B GF r'}
  {J J' : CallSpec B GF Expr Val} [FragmentIn (calls Expr Val) A]

/-- Import a known claim: a call claim known in a theory `T` below gives the known promoted claim,
at the same mask, in a theory `T'` above, if at every generated knowledge `G'` above each call of
`J` is a call of `J'` or a run of a claim known in `T'` (`hJ`). The calls are at one slot of the
shared ask signature, installed in both theories. The first step of the claim below stays a step
above. -/
theorem Level.Above.import_known (T : Theory L) [Calls T J] (h : L.Above T.known L')
    (T' : Theory L') [Calls T' J'] (hJ : ∀ G', T'.Generated G' → J ≤ T'.knownRuns G' ∪ J')
    (a : Local (calls Expr Val)) :
    T.known (Claim.inject a) ⊢ T'.known (Claim.inject (L.promoteCall T.known r' a)) :=
  T'.known_intro fun G' hG' => (T.known_plain a).trans <|
    hG'.valid_of_fupdLe (h.fupdLe G') (hJ G' hG') subset_refl fun v =>
      (BiEntails.of_eq (h.eval_callPost_promoteCall G' a v)).2

end Known

end Formula
end NoStepIndex

end

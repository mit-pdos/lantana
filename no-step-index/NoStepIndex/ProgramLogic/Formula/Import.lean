module

public import NoStepIndex.Model.Formula.Above
public import NoStepIndex.ProgramLogic.Formula.Calls

/-! # Importing the call claims of a lower level

How a library verified at a lower rank is used above. Above a level at a knowledge `G₀`
(`Level.Above`), a local call claim of the lower rank is promoted to one of the rank above with
the same mask and expression, whose precondition and postcondition are the native leaves of their
readings at `G₀` (`Level.promoteCall`), so it reads above as below and runs above
(`Level.Above.known_wp_triple`). A mask is a set of names at every rank, so a claim keeps its
mask: against a theory above with the calls installed, a plain weakest precondition under the
bound of the level below at `G₀` gives the known promoted claim (`Level.Above.import_plain_triple`,
from `Level.Above.fupdLe`, `Model/Formula/Above.lean`), and so does a known claim below whose
ambient calls are calls above or runs of claims known above (`Theory.knownRuns`,
`Level.Above.import_known`): both are the validity above from a weakest precondition under the
bound and the decoder below (`Theory.Generated.valid_of_fupdLe`). The import is one-way and needs a
higher rank (`Examples/ProgramLogic/Formula/NoSameRankImport.lean`). See
`docs/two-foundations.md` §5. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals (Ordinal)

variable {Expr Val : Type} {S A : Signature.{1}} {B : Type} [UCMRA B] {GF : Type 1 → Type 1}
  [∀ X, UCMRA (GF X)] {r r' : Ordinal.{0}}

/-- The local call claim `a` of the rank `r` as a local call claim of the rank `r'`: the same mask
and expression, and as its precondition and its postcondition at each value the native leaves of
the rank `r'` that represent the precondition and the postcondition of `a` read at `G₀`. -/
def Level.promoteCall (L : Level S A B GF r) (G₀ : L.Know) (r' : Ordinal.{0})
    (a : L.Local (calls Expr Val)) :
    Args (calls Expr Val) (Carrier B GF r') (Form S A (Carrier B GF r')) :=
  tripleClaim (callMask a) (callExpr a) (.native (repr r' (L.eval G₀ (callPre a))))
    fun v => .native (repr r' (L.eval G₀ (callPost a v)))

namespace Level.Above
variable {L : Level S A B GF r} {G₀ : L.Know} {L' : Level S A B GF r'} (h : L.Above G₀ L')
include h

theorem eval_callPre_promoteCall (G : L'.Know) (a : L.Local (calls Expr Val)) :
    L'.eval G (callPre (L.promoteCall G₀ r' a)) = L.eval G₀ (callPre a) :=
  lift_repr (h.fits_eval (callPre a))

theorem eval_callPost_promoteCall (G : L'.Know) (a : L.Local (calls Expr Val)) (v : Val) :
    L'.eval G (callPost (L.promoteCall G₀ r' a) v) = L.eval G₀ (callPost a v) :=
  lift_repr (h.fits_eval (callPost a v))

variable [InvIn GF (Form S A)] {State Obs : Type _} [Language Expr State Obs Val]
  [ProgramG B GF State Val] [FragmentIn (calls Expr Val) A]

/-- The promoted triple claim of codes runs above from the meaning of its precondition at `G₀`,
with the meanings of its postcondition at `G₀`. -/
theorem known_wp_triple (T' : Theory L') {J' : CallSpec B GF Expr Val} [Calls T' J']
    (E : NSet Name) (e : Expr) (p : Code L) (q : Val → Code L) :
    T'.known (Claim.inject (L.promoteCall G₀ r' (Code.tripleClaim E e p q))) ⊢
      p.pred G₀ -∗ T'.wp E e fun v => (q v).pred G₀ :=
  T'.known_plain_of_eq ((h.eval_callPre_promoteCall _ _).trans (p.read G₀))
    fun v => (h.eval_callPost_promoteCall _ _ v).trans ((q v).read G₀)

/-- The promoted claim of a family of codes runs above with the meanings of the codes at `G₀`. -/
theorem known_wp (T' : Theory L') {J' : CallSpec B GF Expr Val} [Calls T' J']
    (E : NSet Name) (e : Expr) (p : Val → Code L) :
    T'.known (Claim.inject (L.promoteCall G₀ r' (Code.callClaim E e p))) ⊢
      T'.wp E e fun v => (p v).pred G₀ :=
  sep_true_mpr.trans (wand_elim (h.known_wp_triple T' E e _ p))

/-- The promoted triple claim of codes runs above from the meaning of its precondition at `G₀`
with every postcondition that the meanings of its postcondition at `G₀` give. -/
theorem known_wp_wand_triple (T' : Theory L') {J' : CallSpec B GF Expr Val}
    [Calls T' J'] {E : NSet Name} {e : Expr} {p : Code L} {q : Val → Code L}
    {Φ : Val → iProp B GF} :
    T'.known (Claim.inject (L.promoteCall G₀ r' (Code.tripleClaim E e p q))) ∗ p.pred G₀ ∗
        (∀ v, (q v).pred G₀ -∗ Φ v) ⊢
      T'.wp E e Φ :=
  sep_assoc.2.trans <| (sep_mono_left (wand_elim (h.known_wp_triple T' E e p q))).trans pwp_wand

/-- The promoted claim of a family of codes runs above with every postcondition that the meanings
of the codes at `G₀` give. -/
theorem known_wp_wand (T' : Theory L') {J' : CallSpec B GF Expr Val}
    [Calls T' J'] {E : NSet Name} {e : Expr} {p : Val → Code L} {Φ : Val → iProp B GF} :
    T'.known (Claim.inject (L.promoteCall G₀ r' (Code.callClaim E e p))) ∗
        (∀ v, (p v).pred G₀ -∗ Φ v) ⊢
      T'.wp E e Φ :=
  (sep_mono_right true_sep_mpr).trans (h.known_wp_wand_triple T')

variable {J J' : CallSpec B GF Expr Val}

/-- Import a plain weakest precondition: under the bound of the level below at `G₀`, of the triple
claim of codes at the mask `E`, under the meaning of its precondition at `G₀`, it gives the known
promoted claim at the mask `E` in every theory above with the calls installed against a call
specification that contains `J`. -/
theorem import_plain_triple (T' : Theory L') [Calls T' J'] (hJ : J ≤ J') (E : NSet Name)
    (e : Expr) (p : Code L) (q : Val → Code L) :
    (p.pred G₀ -∗ L.gwpAt G₀ J ⊥ ⊥ E e fun v => (q v).pred G₀) ⊢
      T'.known (Claim.inject (L.promoteCall G₀ r' (Code.tripleClaim E e p q))) :=
  (wand_mono_right (gwp_mono_callSpec hJ)).trans <|
    T'.known_of_fupdLe_triple
      (p := Code.native (L.eval G₀ p.form) (h.fits_eval _))
      (q := fun v => Code.native (L.eval G₀ (q v).form) (h.fits_eval _))
      (fun G _ => h.fupdLe G) subset_refl (fun _ _ => (BiEntails.of_eq (p.read G₀)).1)
      fun _ _ v => (BiEntails.of_eq ((q v).read G₀)).2

/-- Import a plain weakest precondition: under the bound of the level below at `G₀`, of the claim
of a family of codes at the mask `E`, it gives the known promoted claim at the mask `E` in every
theory above with the calls installed against a call specification that contains `J`. -/
theorem import_plain (T' : Theory L') [Calls T' J'] (hJ : J ≤ J') (E : NSet Name) (e : Expr)
    (p : Val → Code L) :
    L.gwpAt G₀ J ⊥ ⊥ E e (fun v => (p v).pred G₀) ⊢
      T'.known (Claim.inject (L.promoteCall G₀ r' (Code.callClaim E e p))) :=
  (wand_intro sep_elim_left).trans (h.import_plain_triple T' hJ E e _ p)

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
    (a : L.Local (calls Expr Val)) :
    T.known (Claim.inject a) ⊢ T'.known (Claim.inject (L.promoteCall T.known r' a)) :=
  T'.known_intro fun G' hG' => (T.known_plain a).trans <|
    (wand_mono_left (BiEntails.of_eq (h.eval_callPre_promoteCall G' a)).1).trans <|
      hG'.valid_of_fupdLe (h.fupdLe G') (hJ G' hG') subset_refl fun v =>
        (BiEntails.of_eq (h.eval_callPost_promoteCall G' a v)).2

end Known

end Formula
end NoStepIndex

end

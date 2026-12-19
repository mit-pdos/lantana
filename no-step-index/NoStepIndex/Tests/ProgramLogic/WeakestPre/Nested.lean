module

public import NoStepIndex.ProgramLogic.WeakestPre.Fits
public import NoStepIndex.ProgramLogic.WeakestPre.Simulation
public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Lib.Token

/-! # A weakest precondition inside an invariant

A test of the rank of a weakest precondition (`HasRank.pwp`), which an invariant stores natively:
ranks on programs (`docs/two-foundations.md` §2), in the proof mode, generic over the language,
with the invariants of the tower for any world that has them and native labels, at any
interpretation that reads the native labels. A weakest precondition stored in a one-shot invariant
is stated under the bound `.rank 3`: what is stored has to fit at a rank, and the rank of the
invariant, `3`, is found by instance search. The invariant is opened, and the weakest precondition
taken out and run, under every bound that contains the rank `3` (`nested`), at the full mask: the
proof writes no rank, and its only side condition is `N ⊆ NSet.univ`. A closed proof runs under the
top, where every rank is contained. The invariants of the model alone, nested and storing a masked
update, are `Tests/Model/Inv/Tower.lean`.

The predicativity limit for programs: the rank found for a weakest precondition under `.rank b` is
at least `b`, so the bound `.rank b` does not contain the rank of an invariant that stores one,
and that invariant is opened only under a larger bound (the last examples). -/

@[expose] public section

namespace NoStepIndex
namespace Tests.ProgramLogic.WeakestPre.Nested
open Iris Iris.BI Iris.ProofMode ORA
open Ordinals (Ordinal)

/-! ## A weakest precondition inside an invariant, generic over the language -/

section WeakestPre
open Iris.ProgramLogic
variable {B : Type} {GF : Type 1 → Type 1}
  [∀ X, UCMRA (GF X)] {U : Type 1 → Type 1} [InvIn GF U] [NativeLabel U] [UCMRA B]
  {D : (r : Ordinal.{0}) → LabelAt B GF U r → iProp B GF} [Stratified D] [ReadsNative D]
variable {Expr State Obs Val : Type} [Language Expr State Obs Val]
  [ProgramG B GF State Val] [ProgramRank B GF State Val Rank.zero]
  [Component (GenMap TokenR) B]

/-- The rank found for the body is `max 3 1`, that is `3`. -/
example (e : Expr) (Φ : Val → iProp B GF) [∀ v, HasRank (Φ v) 1] (γ : GName) :
    HasRank (iprop(pwp (.rank 3) (dec D) ∅ ⊥ NSet.univ e Φ ∨ token γ)) 3 :=
  inferInstance

/-- A weakest precondition under the bound `.rank 3`, stored in a one-shot invariant guarded by a
token of `Lib/Token.lean`, is run under every bound `β` that contains the rank `3`: the invariant
is opened under `β` (`invP_acc`), and the weakest precondition is taken from `.rank 3` to `β`
(`gwp_mono_bound`), both by instance search. -/
theorem nested {β : Bound Ordinal.{0}} [RankIn 3 β] (e : Expr) (Φ : Val → iProp B GF)
    [∀ v, HasRank (Φ v) 1] (N : NSet Name) (γ : GName) :
    invP N (iprop(pwp (.rank 3) (dec D) ∅ ⊥ NSet.univ e Φ ∨ token γ)) ∗ token γ ⊢
      pwp β (dec D) ∅ ⊥ NSet.univ e Φ := by
  iintro ⟨#Hinv, Htok⟩
  iapply fupd_gwp
  imod invP_acc (NSet.subset_univ N) $$ Hinv with ⟨Hbody, Hclose⟩
  icases Hbody with (Hwp | Htok')
  · imod Hclose $$ [Htok]
    · iright
      iexact Htok
    imodintro
    iapply gwp_mono_bound $$ Hwp
  · iexfalso
    iapply token_exclusive
    iframe Htok Htok'

/-- Under the bound `.rank 6`. -/
example (e : Expr) (Φ : Val → iProp B GF) [∀ v, HasRank (Φ v) 1] (N : NSet Name)
    (γ : GName) :
    invP N (iprop(pwp (.rank 3) (dec D) ∅ ⊥ NSet.univ e Φ ∨ token γ)) ∗ token γ ⊢
      pwp (.rank 6) (dec D) ∅ ⊥ NSet.univ e Φ :=
  nested e Φ N γ

/-- Under the top, the bound of a closed proof. -/
example (e : Expr) (Φ : Val → iProp B GF) [∀ v, HasRank (Φ v) 1] (N : NSet Name)
    (γ : GName) :
    invP N (iprop(pwp (.rank 3) (dec D) ∅ ⊥ NSet.univ e Φ ∨ token γ)) ∗ token γ ⊢
      pwp ⊤ (dec D) ∅ ⊥ NSet.univ e Φ :=
  nested e Φ N γ

/-! ### The predicativity limit -/

/-- The rank found for a weakest precondition under the bound `.rank 6` is `6`. -/
example (e : Expr) (Φ : Val → iProp B GF) [∀ v, HasRank (Φ v) 1] :
    HasRank (pwp (.rank 6) (dec D) ∅ ⊥ NSet.univ e Φ) 6 := inferInstance

/-- The limit: an invariant storing a weakest precondition under `.rank 6` has the rank `6`, which
the bound `.rank 6` does not contain, so the invariant is not opened under it. -/
example : ¬RankIn (6 : Ordinal.{0}) (.rank 6) :=
  fun h => Std.lt_irrefl (RankIn.lt (h := h))

/-- In general the rank found for a weakest precondition under `.rank b` is at least `b`
(`HasRank.pwp`), so the bound `.rank b` never contains the rank of an invariant storing it. -/
example {b r : Ordinal.{0}} : ¬RankIn (max b r) (.rank b) :=
  fun h => Std.lt_irrefl (Std.lt_of_le_of_lt Std.left_le_max (RankIn.lt (h := h)))

/-- Under `.rank 7`, which contains the rank `6`, that invariant opens, and the weakest
precondition taken out runs there. -/
example (e : Expr) (Φ : Val → iProp B GF) [∀ v, HasRank (Φ v) 1] (N : NSet Name) :
    invP N iprop(□ pwp (.rank 6) (dec D) ∅ ⊥ NSet.univ e Φ) ⊢
      pwp (.rank 7) (dec D) ∅ ⊥ NSet.univ e Φ := by
  iintro #Hinv
  iapply fupd_gwp
  imod invP_acc (NSet.subset_univ N) $$ Hinv with ⟨#Hwp, Hclose⟩
  imod Hclose $$ Hwp
  imodintro
  iapply gwp_mono_bound $$ Hwp

end WeakestPre

end Tests.ProgramLogic.WeakestPre.Nested
end NoStepIndex

end

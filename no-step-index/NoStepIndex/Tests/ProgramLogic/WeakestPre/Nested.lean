module

public import NoStepIndex.ProgramLogic.WeakestPre.Fits
public import NoStepIndex.ProgramLogic.WeakestPre.Simulation
public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Lib.Token

/-! # A weakest precondition inside an invariant

The rank of a weakest precondition (`HasRank.pwp`), which an invariant stores natively: one under
`.rank 3` in a one-shot invariant runs under every bound that contains `3` (`nested`). The limit:
an invariant that stores one under `.rank b` is opened only under a larger bound. -/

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
    HasRank (iprop(pwp (.rank 3) (dec D) ∅ ⊥ ⊤ e Φ ∨ token γ)) 3 :=
  inferInstance

theorem nested {β : Bound Ordinal.{0}} [RankIn 3 β] (e : Expr) (Φ : Val → iProp B GF)
    [∀ v, HasRank (Φ v) 1] (N : NSet Name) (γ : GName) :
    invP N (iprop(pwp (.rank 3) (dec D) ∅ ⊥ ⊤ e Φ ∨ token γ)) ∗ token γ ⊢
      pwp β (dec D) ∅ ⊥ ⊤ e Φ := by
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
    invP N (iprop(pwp (.rank 3) (dec D) ∅ ⊥ ⊤ e Φ ∨ token γ)) ∗ token γ ⊢
      pwp (.rank 6) (dec D) ∅ ⊥ ⊤ e Φ :=
  nested e Φ N γ

/-- Under the top, the bound of a closed proof. -/
example (e : Expr) (Φ : Val → iProp B GF) [∀ v, HasRank (Φ v) 1] (N : NSet Name)
    (γ : GName) :
    invP N (iprop(pwp (.rank 3) (dec D) ∅ ⊥ ⊤ e Φ ∨ token γ)) ∗ token γ ⊢
      pwp ⊤ (dec D) ∅ ⊥ ⊤ e Φ :=
  nested e Φ N γ

/-! ### The predicativity limit -/

example (e : Expr) (Φ : Val → iProp B GF) [∀ v, HasRank (Φ v) 1] :
    HasRank (pwp (.rank 6) (dec D) ∅ ⊥ ⊤ e Φ) 6 := inferInstance

/-- An invariant storing a weakest precondition under `.rank 6` is not opened under `.rank 6`. -/
example : ¬RankIn (6 : Ordinal.{0}) (.rank 6) :=
  fun h => Std.lt_irrefl (RankIn.lt (h := h))

/-- In general, the rank of an invariant storing one under `.rank b` is not in `.rank b`. -/
example {b r : Ordinal.{0}} : ¬RankIn (max b r) (.rank b) :=
  fun h => Std.lt_irrefl (Std.lt_of_le_of_lt Std.left_le_max (RankIn.lt (h := h)))

/-- Under `.rank 7` that invariant opens, and the weakest precondition taken out runs. -/
example (e : Expr) (Φ : Val → iProp B GF) [∀ v, HasRank (Φ v) 1] (N : NSet Name) :
    invP N iprop(□ pwp (.rank 6) (dec D) ∅ ⊥ ⊤ e Φ) ⊢
      pwp (.rank 7) (dec D) ∅ ⊥ ⊤ e Φ := by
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

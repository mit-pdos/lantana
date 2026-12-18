module

public import NoStepIndex.ProgramLogic.Ranks.WeakestPre
public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Examples.Model.Ranks.Naturals
public import NoStepIndex.Examples.Model.Ghost.BaseNames

/-! # A weakest precondition inside an invariant

Ranks on programs (`docs/two-foundations.md` §2), in the proof mode, generic over the language,
with the invariants of the tower for any world that has them and native labels, at any
interpretation that reads the native labels. A weakest precondition stored in a one-shot invariant
is stated under the bound `.rank 3`: what is stored has to fit at a rank, and the rank of the
invariant, `3`, is found by instance search. The invariant is opened, and the weakest precondition
taken out and run, under every bound that contains the rank `3` (`nested`), at the full mask: the
proof writes no rank, and its only side condition is `N ⊆ NSet.univ`. A closed proof runs under the
top, where every rank is contained. The invariants of the model alone, nested and storing a masked
update, are `Examples/Model/Inv/Tower.lean`.

The predicativity limit for programs: the rank found for a weakest precondition under `.rank b` is
at least `b`, so the bound `.rank b` does not contain the rank of an invariant that stores one,
and that invariant is opened only under a larger bound (the last examples). -/

@[expose] public section

namespace NoStepIndex
namespace Basics.Nested
open Iris Iris.BI Iris.ProofMode ORA
open Ghost.BaseNames (Tok tok tok_exclusive)

/-! ## A weakest precondition inside an invariant, generic over the language -/

section WeakestPre
open Iris.ProgramLogic
variable {B : Type} {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U] [NativeLabel U] [UCMRA B]
  {D : (r : Nat) → LabelAt B GF U r → IProp Nat B GF} [Stratified D] [ReadsNative D]
variable {Expr State Obs Val : Type} [Language Expr State Obs Val]
  [ProgramG (IProp Nat B GF) State Val] [ProgramRank Nat B GF State Val Rank.zero]
  [Component (GenMap (Tok Unit)) B]

/-- The rank found for the body is `max 3 1`, that is `3`. -/
example (e : Expr) (Φ : Val → IProp Nat B GF) [∀ v, HasRank (Φ v) 1] (γ : GName) :
    HasRank (iprop(pwp (below (.rank 3)) (dec D) ∅ ⊥ NSet.univ e Φ ∨ tok γ ())) 3 :=
  inferInstance

/-- A weakest precondition under the bound `.rank 3`, stored in a one-shot invariant guarded by an
exclusive token (`Ghost.BaseNames.tok`), is run under every bound `β` that contains the rank `3`:
the invariant is opened under `β` (`invP_acc`), and the weakest precondition is taken from
`.rank 3` to `β` (`gwp_mono_bound`), both by instance search. -/
theorem nested {β : Bound Nat} [RankIn 3 β] (e : Expr) (Φ : Val → IProp Nat B GF)
    [∀ v, HasRank (Φ v) 1] (N : NSet Name) (γ : GName) :
    invP N (iprop(pwp (below (.rank 3)) (dec D) ∅ ⊥ NSet.univ e Φ ∨ tok γ ())) ∗ tok γ () ⊢
      pwp (below β) (dec D) ∅ ⊥ NSet.univ e Φ := by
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
    iapply tok_exclusive
    iframe Htok Htok'

/-- Under the bound `.rank 6`. -/
example (e : Expr) (Φ : Val → IProp Nat B GF) [∀ v, HasRank (Φ v) 1] (N : NSet Name)
    (γ : GName) :
    invP N (iprop(pwp (below (.rank 3)) (dec D) ∅ ⊥ NSet.univ e Φ ∨ tok γ ())) ∗ tok γ () ⊢
      pwp (below (.rank 6)) (dec D) ∅ ⊥ NSet.univ e Φ :=
  nested e Φ N γ

/-- Under the top, the bound of a closed proof. -/
example (e : Expr) (Φ : Val → IProp Nat B GF) [∀ v, HasRank (Φ v) 1] (N : NSet Name)
    (γ : GName) :
    invP N (iprop(pwp (below (.rank 3)) (dec D) ∅ ⊥ NSet.univ e Φ ∨ tok γ ())) ∗ tok γ () ⊢
      pwp (below ⊤) (dec D) ∅ ⊥ NSet.univ e Φ :=
  nested e Φ N γ

/-! ### The predicativity limit -/

/-- The rank found for a weakest precondition under the bound `.rank 6` is `6`. -/
example (e : Expr) (Φ : Val → IProp Nat B GF) [∀ v, HasRank (Φ v) 1] :
    HasRank (pwp (below (.rank 6)) (dec D) ∅ ⊥ NSet.univ e Φ) (max 6 1) := inferInstance

/-- The limit: an invariant storing a weakest precondition under `.rank 6` has the rank `6`, which
the bound `.rank 6` does not contain, so the invariant is not opened under it. -/
example : ¬RankIn (max 6 1 : Nat) (.rank 6) :=
  fun h => Std.lt_irrefl (RankIn.lt (h := h))

/-- In general the rank found for a weakest precondition under `.rank b` is at least `b`
(`HasRank.pwp`), so the bound `.rank b` never contains the rank of an invariant storing it. -/
example {I : Type} [Rank I] {b r : I} : ¬RankIn (max b r) (.rank b) :=
  fun h => Std.lt_irrefl (Std.lt_of_le_of_lt Std.left_le_max (RankIn.lt (h := h)))

/-- Under `.rank 7`, which contains the rank `6`, that invariant opens, and the weakest
precondition taken out runs there. -/
example (e : Expr) (Φ : Val → IProp Nat B GF) [∀ v, HasRank (Φ v) 1] (N : NSet Name) :
    invP N iprop(□ pwp (below (.rank 6)) (dec D) ∅ ⊥ NSet.univ e Φ) ⊢
      pwp (below (.rank 7)) (dec D) ∅ ⊥ NSet.univ e Φ := by
  iintro #Hinv
  iapply fupd_gwp
  imod invP_acc (NSet.subset_univ N) $$ Hinv with ⟨#Hwp, Hclose⟩
  imod Hclose $$ Hwp
  imodintro
  iapply gwp_mono_bound $$ Hwp

end WeakestPre

end Basics.Nested
end NoStepIndex

end

module

public import NoStepIndex.Model.Tower.Fits

/-! # Rank inference

`HasRank P r`: `r` is a rank at which `P` fits, found by instance search on the syntax of `P`
(`docs/two-foundations.md` §2, "Rank inference"); the rank found is an upper bound, not the least
one. It spares a client the proofs of fitting: each atom has its instance beside it
(`HasRank.ownIn`, `HasRank.invAt`), and the masked update and the weakest precondition under the
bound of a rank are ranked through it (`HasRank.fupd`, `ProgramLogic/WeakestPre/Fits.lean`).
A computed rank goes through `RankEq`: under a binder `∀ a, Ψ a`, a rank `max (?r a) (?s a)`
in the conclusion of an instance could not be the rank of the quantifier, so an instance concludes
at a fresh rank `t` and computes it in a last subgoal `RankEq (max r s) t`: the greater rank where
`RankLe` orders the two, the successor of the maximum for two successors. `RankLe r s` proves
`r ≤ s` by instance search; each premise makes an argument smaller, so the search terminates. The
tests are `Examples/Model/Ranks/RankInference.lean`, at the ordinals and at the naturals. The
numerals are compared by instances of each rank type: `Model/Inv/Ordinals.lean` at the ordinals,
`Examples/Model/Ranks/Naturals.lean` at the naturals. -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- Rank inference: `r` is a rank at which `P` fits, found by instance search. -/
class HasRank (P : IProp I B GF) (r : outParam I) : Prop where
  /-- `P` fits at the rank found. -/
  fits : Fits r P

/-! ## Comparing ranks -/

/-- The comparison `r ≤ s` of two ranks, proved by instance search. -/
class RankLe (r s : I) : Prop where
  /-- The comparison. -/
  le : r ≤ s

namespace RankLe

instance refl (r : I) : RankLe r r := ⟨Std.le_refl r⟩

instance zero (r : I) : RankLe Rank.zero r := ⟨Rank.zero_le r⟩

instance succ_right {r s : I} [h : RankLe r s] : RankLe r (Rank.succ s) :=
  ⟨Std.le_trans h.le (Rank.le_succ s)⟩

instance succ_succ {r s : I} [h : RankLe r s] : RankLe (Rank.succ r) (Rank.succ s) :=
  ⟨Rank.succ_le_succ_iff.mpr h.le⟩

instance max_left {r s t : I} [h₁ : RankLe r t] [h₂ : RankLe s t] : RankLe (max r s) t :=
  ⟨Std.max_le_iff.2 ⟨h₁.le, h₂.le⟩⟩

instance (priority := low) le_max_left {r s t : I} [h : RankLe r s] :
    RankLe r (max s t) :=
  ⟨Std.le_trans h.le Std.left_le_max⟩

instance (priority := low) le_max_right {r s t : I} [h : RankLe r t] :
    RankLe r (max s t) :=
  ⟨Std.le_trans h.le Std.right_le_max⟩

end RankLe

/-! ## Computing a rank -/

/-- The rank `r`, computed by instance search as an equal rank `s`, which simplifies a maximum.
The instances of `HasRank` route their ranks through it, so that the body of a binder is ranked. -/
class RankEq (r : I) (s : outParam I) : Prop where
  /-- The rank computed is the rank given. -/
  eq : r = s

namespace RankEq

instance (priority := low) refl (r : I) : RankEq r r := ⟨rfl⟩

instance max_eq_right {r s : I} [h : RankLe r s] : RankEq (max r s) s :=
  ⟨Std.le_antisymm (Std.max_le_iff.2 ⟨h.le, Std.le_refl s⟩) Std.right_le_max⟩

/-- Declared after `max_eq_right`, so that it is tried first: of two ranks each below the other,
the left one is found, as `max` leans left. -/
instance max_eq_left {r s : I} [h : RankLe s r] : RankEq (max r s) r :=
  ⟨Std.LawfulOrderLeftLeaningMax.max_eq_left _ _ h.le⟩

instance max_succ_succ {r s t : I} [h : RankEq (max r s) t] :
    RankEq (max (Rank.succ r) (Rank.succ s)) (Rank.succ t) :=
  ⟨h.eq ▸ Rank.max_succ_succ r s⟩

end RankEq

namespace HasRank

variable {P Q : IProp I B GF} {r s t r' : I}

theorem fits_of_le [HasRank P r] (h : r ≤ r') : Fits r' P := (fits (P := P)).mono h

theorem mono [HasRank P r] (h : r ≤ r') : HasRank P r' := ⟨fits_of_le h⟩

theorem of_eq [HasRank P r] (h : r = r') : HasRank P r' := ⟨h ▸ fits⟩

theorem lift_repr_of_le [HasRank P r] (h : r ≤ r') : lift r' (repr r' P) = P :=
  NoStepIndex.lift_repr (fits_of_le h)

theorem fits_max (P Q : IProp I B GF) [HasRank P r] [HasRank Q s] [e : RankEq (max r s) t] :
    Fits t P ∧ Fits t Q :=
  e.eq ▸ ⟨fits_of_le Std.left_le_max, fits_of_le Std.right_le_max⟩

/-! ## Instances: rank-free atoms -/

instance pure (φ : Prop) : HasRank (iprop(⌜φ⌝) : IProp I B GF) Rank.zero := ⟨fits_pure _ φ⟩

instance emp : HasRank (iprop(emp) : IProp I B GF) Rank.zero := ⟨fits_emp _⟩

instance later (P : IProp I B GF) : HasRank iprop(▷ P) Rank.zero := ⟨fits_later _ P⟩

instance ownM_base (b : B) : HasRank (Pred.ownM (World.base b : World I B GF)) Rank.zero :=
  ⟨fits_ownM (livesBelow_base _ b)⟩

/-! ## Instances: binary connectives, at the maximum -/

instance and [HasRank P r] [HasRank Q s] [RankEq (max r s) t] :
    HasRank iprop(P ∧ Q) t :=
  ⟨(fits_max P Q).1.and (fits_max P Q).2⟩

instance or [HasRank P r] [HasRank Q s] [RankEq (max r s) t] :
    HasRank iprop(P ∨ Q) t :=
  ⟨(fits_max P Q).1.or (fits_max P Q).2⟩

instance imp [HasRank P r] [HasRank Q s] [RankEq (max r s) t] :
    HasRank iprop(P → Q) t :=
  ⟨(fits_max P Q).1.imp (fits_max P Q).2⟩

instance iff [HasRank P r] [HasRank Q s] [RankEq (max r s) t] :
    HasRank iprop(P ↔ Q) t :=
  ⟨(fits_max P Q).1.iff (fits_max P Q).2⟩

instance sep [HasRank P r] [HasRank Q s] [RankEq (max r s) t] :
    HasRank iprop(P ∗ Q) t :=
  ⟨(fits_max P Q).1.sep (fits_max P Q).2⟩

instance wand [HasRank P r] [HasRank Q s] [RankEq (max r s) t] :
    HasRank iprop(P -∗ Q) t :=
  ⟨(fits_max P Q).1.wand (fits_max P Q).2⟩

instance wandIff [HasRank P r] [HasRank Q s] [RankEq (max r s) t] :
    HasRank iprop(P ∗-∗ Q) t :=
  ⟨(fits_max P Q).1.wandIff (fits_max P Q).2⟩

/-! ## Instances: quantifiers, at the common rank of the body -/

instance «forall» {α : Sort _} {Ψ : α → IProp I B GF} [∀ a, HasRank (Ψ a) r] :
    HasRank iprop(∀ a, Ψ a) r :=
  ⟨Fits.forall fun _ => fits⟩

instance «exists» {α : Sort _} {Ψ : α → IProp I B GF} [∀ a, HasRank (Ψ a) r] :
    HasRank iprop(∃ a, Ψ a) r :=
  ⟨Fits.exists fun _ => fits⟩

instance bigSepL {A : Type _} {Φ : Nat → A → IProp I B GF} {l : List A}
    [∀ k x, HasRank (Φ k x) r] : HasRank ([∗list] k ↦ x ∈ l, Φ k x) r :=
  ⟨Fits.bigSepL fun _ _ => fits⟩

instance bigSepM {K V : Type _} {M : Type _ → Type _} [Std.LawfulFiniteMap M K]
    {Φ : K → V → IProp I B GF} {m : M V} [∀ k x, HasRank (Φ k x) r] :
    HasRank ([∗map] k ↦ x ∈ m, Φ k x) r :=
  ⟨Fits.bigSepM fun _ _ => fits⟩

instance bigSepS {A S : Type _} [Std.FiniteSet S A] {Φ : A → IProp I B GF} {X : S}
    [∀ x, HasRank (Φ x) r] : HasRank ([∗set] x ∈ X, Φ x) r :=
  ⟨Fits.bigSepS fun _ => fits⟩

/-! ## Instances: modalities, at the rank of the argument -/

instance persistently [HasRank P r] : HasRank iprop(<pers> P) r := ⟨fits.persistently⟩

instance affinely [HasRank P r] : HasRank iprop(<affine> P) r := ⟨fits.affinely⟩

instance intuitionistically [HasRank P r] : HasRank iprop(□ P) r := ⟨fits.intuitionistically⟩

instance bupd [HasRank P r] : HasRank iprop(|==> P) r := ⟨fits.bupd⟩

/-! ## Instances: ownership of ghost state, lifts, propositions of a given rank -/

instance ownM_point (s : I) (a : GF (Carrier B GF s))
    [e : RankEq (Rank.succ s) t] : HasRank (Pred.ownM (World.point s a)) t :=
  ⟨e.eq ▸ fits_ownM (livesBelow_point (Rank.lt_succ s) a)⟩

instance lift (r : I) (p : Carrier B GF r) : HasRank (NoStepIndex.lift r p) r :=
  ⟨fits_lift r p⟩

/-- For a quantifier over the propositions of rank `r`, packed with their proof of fitting. -/
instance val (P : {P : IProp I B GF // Fits r P}) : HasRank P.1 r := ⟨P.2⟩

end HasRank

end NoStepIndex

end

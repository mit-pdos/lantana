module

public import NoStepIndex.Model.Tower.Fits

/-! # Rank inference

`HasRank P r`: `r` is a rank at which `P` fits, found by instance search on the syntax of `P`
(`docs/two-foundations.md` §2, "Rank inference"); the rank found is an upper bound, not the least
one. A computed rank goes through `RankEq`: under a binder `∀ a, Ψ a`, a rank `max (?r a) (?s a)`
in the conclusion of an instance could not be the rank of the quantifier, so an instance concludes
at a fresh rank `t` and computes it in a last subgoal `RankEq (max r s) t`. `RankLe a b` proves
`a ≤ b` by instance search; each premise makes an argument smaller, so the search terminates, and
on `Nat`, where `decide` does not reduce at the transparency of instances, two instances compare
the numerals. The tests are `Examples/Model/Ranks/RankInference.lean`. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- Rank inference: `r` is a rank at which `P` fits, found by instance search. -/
class HasRank (P : IProp I B GF) (r : outParam I) : Prop where
  /-- `P` fits at the rank found. -/
  fits : Fits r P

/-- The rank `a`, computed by instance search as an equal rank `b`, which simplifies a maximum.
The instances of `HasRank` route their ranks through it, so that the body of a binder is ranked. -/
class RankEq (a : I) (b : outParam I) : Prop where
  /-- The rank computed is the rank given. -/
  eq : a = b

instance RankEq.refl (a : I) : RankEq a a := ⟨rfl⟩

instance (priority := high) RankEq.max_zero_left (a : I) : RankEq (max Rank.zero a) a :=
  ⟨Rank.max_zero_left a⟩

instance (priority := high) RankEq.max_zero_right (a : I) : RankEq (max a Rank.zero) a :=
  ⟨Rank.max_zero_right a⟩

instance (priority := high) RankEq.max_self (a : I) : RankEq (max a a) a := ⟨Std.max_self⟩

instance (priority := high) RankEq.max_succ_left (a : I) :
    RankEq (max (Rank.succ a) a) (Rank.succ a) :=
  ⟨Std.LawfulOrderLeftLeaningMax.max_eq_left _ _ (Rank.le_succ a)⟩

instance (priority := high) RankEq.max_succ_right (a : I) :
    RankEq (max a (Rank.succ a)) (Rank.succ a) :=
  ⟨Std.LawfulOrderLeftLeaningMax.max_eq_right _ _ (Std.not_le.2 (Rank.lt_succ a))⟩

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

/-! ## Comparing ranks -/

/-- The comparison `a ≤ b` of two ranks, proved by instance search. -/
class RankLe (a b : I) : Prop where
  /-- The comparison. -/
  le : a ≤ b

namespace RankLe

instance refl (a : I) : RankLe a a := ⟨Std.le_refl a⟩

instance zero (b : I) : RankLe Rank.zero b := ⟨Rank.zero_le b⟩

instance succ_right {a b : I} [h : RankLe a b] : RankLe a (Rank.succ b) :=
  ⟨Std.le_trans h.le (Rank.le_succ b)⟩

instance succ_succ {a b : I} [h : RankLe a b] : RankLe (Rank.succ a) (Rank.succ b) :=
  ⟨Rank.succ_le_succ_iff.mpr h.le⟩

instance max_left {a b c : I} [h₁ : RankLe a c] [h₂ : RankLe b c] : RankLe (max a b) c :=
  ⟨Std.max_le_iff.2 ⟨h₁.le, h₂.le⟩⟩

instance (priority := low) le_max_left {a b c : I} [h : RankLe a b] :
    RankLe a (max b c) :=
  ⟨Std.le_trans h.le Std.left_le_max⟩

instance (priority := low) le_max_right {a b c : I} [h : RankLe a c] :
    RankLe a (max b c) :=
  ⟨Std.le_trans h.le Std.right_le_max⟩

/-! ### On `Nat`: the numerals -/

instance nat_zero (b : Nat) : RankLe (0 : Nat) b := ⟨Nat.zero_le b⟩

instance nat_succ {a b : Nat} [h : RankLe a b] : RankLe (a + 1) (b + 1) :=
  ⟨Nat.succ_le_succ h.le⟩

end RankLe

end NoStepIndex

end

end

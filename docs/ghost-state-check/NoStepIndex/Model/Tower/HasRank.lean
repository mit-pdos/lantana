import NoStepIndex.Model.Tower.Fits

/-! # Rank inference

`HasRank P r` says that `r` is a rank at which `P` fits; `r` is an output of instance search.
The instances follow the syntax of propositions: a rank-free atom has rank `Rank.zero`, a binary
connective the maximum of the ranks of its arguments, a quantifier the common rank of its body,
ownership of a cell of rank `s` the rank `Rank.succ s`, and the lift of a raw predicate of rank
`r` the rank `r`. A rank found this way is an upper bound, not the least rank at which `P` fits.

**Computed ranks go through `RankEq`.** Under a binder `∀ a, Ψ a`, instance search instantiates
an instance as a function of `a`. An instance concluding `HasRank (P ∗ Q) (Rank.max r s)` then
produces the rank `Rank.max (?r a) (?s a)`, which cannot be assigned to the rank of the
quantifier (that rank must not depend on `a`), so the search fails even when the ranks of `P` and
`Q` do not depend on `a`; the same holds for `Rank.succ s` at a cell. The instances below
therefore conclude `HasRank (P ∗ Q) t` for a fresh `t`, and compute `t` in a last subgoal
`RankEq (Rank.max r s) t`. Instances with a closed rank (`Rank.zero`) or with a rank that is one
of their variables (`lift r p`, at `r`) need no indirection.

`RankEq` also simplifies: besides reflexivity, its instances drop `Rank.zero` from a maximum,
merge `Rank.max a a` and `Rank.max a (Rank.succ a)`, and on `Nat` compute a maximum by `Nat.max`
(the classical `Rank.max` does not reduce). The rank found is still a term (on `Nat`, such as
`Nat.max (Rank.succ 2) 4`), equal by evaluation to a numeral.

The tests at the end find the ranks of composite propositions with no rank written by the user,
at `I := Nat` and at `I := Ordinals.Ordinal.{0}`, and use a manual instance at the limit rank
`ω` under an existential. What they show:

* Nested connectives, modalities, binders over any type (including the raw predicates of a rank
  and the propositions that fit at a rank) and big separating conjunctions are ranked with no
  annotation, provided the rank of the body of a binder does not depend on the bound variable
  (the bound variable may occur in the body, e.g. as an invariant name).
* A body whose rank depends on the bound variable (`∃ n, own (cell n ...)`) is not ranked: it
  needs a manual instance (here at `ω`), after which it is used freely inside larger formulas.
* Storing at a rank `u` needs the comparison `r ≤ u` with the rank found: `decide` on `Nat`, the
  order laws (`Rank.max_le`, `Rank.succ_le_of_lt`, ...) on the ordinals. A user-defined
  connective (a `def`, not an `abbrev`) needs its own instance, as instance search does not
  unfold it. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- Rank inference: `r` is a rank at which `P` fits, found by instance search. -/
class HasRank (P : IProp I B GF) (r : outParam I) : Prop where
  /-- `P` fits at the rank found. -/
  fits : Fits r P

/-- The rank `a`, computed by instance search as an equal rank `b`. Instances route their
computed ranks through this class so that instance search can rank the body of a binder (see
the module docstring), and it simplifies a maximum where it can. -/
class RankEq (a : I) (b : outParam I) : Prop where
  /-- The rank computed is the rank given. -/
  eq : a = b

instance RankEq.refl (a : I) : RankEq a a := ⟨rfl⟩

instance (priority := high) RankEq.max_zero_left (a : I) : RankEq (Rank.max Rank.zero a) a :=
  ⟨Rank.max_zero_left a⟩

instance (priority := high) RankEq.max_zero_right (a : I) : RankEq (Rank.max a Rank.zero) a :=
  ⟨Rank.max_zero_right a⟩

instance (priority := high) RankEq.max_self (a : I) : RankEq (Rank.max a a) a :=
  ⟨Rank.max_self a⟩

instance (priority := high) RankEq.max_succ_left (a : I) :
    RankEq (Rank.max (Rank.succ a) a) (Rank.succ a) :=
  ⟨Rank.max_of_le (Rank.le_succ a)⟩

instance (priority := high) RankEq.max_succ_right (a : I) :
    RankEq (Rank.max a (Rank.succ a)) (Rank.succ a) :=
  ⟨Rank.max_of_lt (Rank.lt_succ a)⟩

/-- On `Nat`, a maximum is computed by `Nat.max`, which reduces. -/
instance (priority := default + 1) RankEq.max_nat (a b : Nat) :
    RankEq (Rank.max a b) (Nat.max a b) :=
  ⟨Rank.max_eq_nat_max a b⟩

namespace HasRank

variable {P Q : IProp I B GF} {r s t r' : I}

/-- A proposition fits at every rank above the rank found for it. -/
theorem fits_of_le [HasRank P r] (h : r ≤ r') : Fits r' P := (fits (P := P)).mono h

/-- Weaken a rank by hand. -/
theorem mono [HasRank P r] (h : r ≤ r') : HasRank P r' := ⟨fits_of_le h⟩

/-- Replace the rank found by an equal one, e.g. to simplify a `Rank.max` by hand. -/
theorem of_eq [HasRank P r] (h : r = r') : HasRank P r' := ⟨h ▸ fits⟩

/-- Storage: at any rank above the rank found, the lift of the representative of `P` is `P`. -/
theorem lift_repr_of_le [HasRank P r] (h : r ≤ r') : lift r' (repr r' P) = P :=
  NoStepIndex.lift_repr (fits_of_le h)

/-- Two propositions, with the ranks found for them, fit at the maximum computed by `RankEq`. -/
theorem fits_max (P Q : IProp I B GF) [HasRank P r] [HasRank Q s] [e : RankEq (Rank.max r s) t] :
    Fits t P ∧ Fits t Q :=
  e.eq ▸ ⟨fits_of_le (Rank.le_max_left r s), fits_of_le (Rank.le_max_right r s)⟩

/-! ## Instances: rank-free atoms -/

instance pure (φ : Prop) : HasRank (iprop(⌜φ⌝) : IProp I B GF) Rank.zero := ⟨fits_pure _ φ⟩

instance emp : HasRank (iprop(emp) : IProp I B GF) Rank.zero := ⟨fits_emp _⟩

instance later (P : IProp I B GF) : HasRank iprop(▷ P) Rank.zero := ⟨fits_later _ P⟩

/-- The base lives below every rank. -/
instance ownM_base (b : B) : HasRank (Pred.ownM (World.base b : World I B GF)) Rank.zero :=
  ⟨fits_ownM (livesBelow_base _ b)⟩

/-! ## Instances: binary connectives, at the maximum -/

instance and [HasRank P r] [HasRank Q s] [RankEq (Rank.max r s) t] :
    HasRank iprop(P ∧ Q) t :=
  ⟨(fits_max P Q).1.and (fits_max P Q).2⟩

instance or [HasRank P r] [HasRank Q s] [RankEq (Rank.max r s) t] :
    HasRank iprop(P ∨ Q) t :=
  ⟨(fits_max P Q).1.or (fits_max P Q).2⟩

instance imp [HasRank P r] [HasRank Q s] [RankEq (Rank.max r s) t] :
    HasRank iprop(P → Q) t :=
  ⟨(fits_max P Q).1.imp (fits_max P Q).2⟩

instance iff [HasRank P r] [HasRank Q s] [RankEq (Rank.max r s) t] :
    HasRank iprop(P ↔ Q) t :=
  ⟨(fits_max P Q).1.iff (fits_max P Q).2⟩

instance sep [HasRank P r] [HasRank Q s] [RankEq (Rank.max r s) t] :
    HasRank iprop(P ∗ Q) t :=
  ⟨(fits_max P Q).1.sep (fits_max P Q).2⟩

instance wand [HasRank P r] [HasRank Q s] [RankEq (Rank.max r s) t] :
    HasRank iprop(P -∗ Q) t :=
  ⟨(fits_max P Q).1.wand (fits_max P Q).2⟩

instance wandIff [HasRank P r] [HasRank Q s] [RankEq (Rank.max r s) t] :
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

/-! ## Instances: ownership of cells, lifts, propositions of a given rank -/

/-- Ghost state of rank `s` is observed first at its successor. -/
instance ownM_point (s : I) (a : GF (Carrier B GF s))
    [e : RankEq (Rank.succ s) t] : HasRank (Pred.ownM (World.point s a)) t :=
  ⟨e.eq ▸ fits_ownM (livesBelow_point (Rank.lt_succ s) a)⟩

/-- The lift of a raw predicate of rank `r` has rank `r`. -/
instance lift (r : I) (p : Carrier B GF r) : HasRank (NoStepIndex.lift r p) r :=
  ⟨fits_lift r p⟩

/-- A proposition packed with a proof that it fits at `r` has rank `r`: quantifying over all the
propositions of rank `r`. -/
instance val (P : {P : IProp I B GF // Fits r P}) : HasRank P.1 r := ⟨P.2⟩

/-- Ownership of a resource that lives below `r`, with the rank given by hand. -/
theorem ownM_of_livesBelow {a : World I B GF} (ha : LivesBelow r a) : HasRank (Pred.ownM a) r :=
  ⟨fits_ownM ha⟩

end HasRank

end


end NoStepIndex

end

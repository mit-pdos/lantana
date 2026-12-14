import Iris.BI

/-! # Complete lattices and their fixed points

A minimal class of complete lattices (there is no Mathlib here) and the fixed points that the
model and the program logic use.

* `CompleteLattice`: a partial order (core's `Std.IsPartialOrder`) with arbitrary meets `sInf`
  and joins `sSup` of sets `L → Prop`, with the derived `⊥`, `⊤`, binary join `⊔` and binary
  meet `⊓`. The laws of a partial order are `le_refl`, `le_trans` and `le_antisymm`.
  Instances: `Prop` ordered by implication, pointwise functions `A → L` (hence sets `α → Prop`
  and families of propositions `A → PROP`), and every separation logic `PROP` ordered by
  entailment (antisymmetry is `BI.equiv_iff`, as the OFEs of Iris-Lean are Leibniz).
* Knaster–Tarski: `lfp F` is the meet of the pre-fixed points and `gfp F` the join of the
  post-fixed points; for monotone `F` both unfold exactly (`lfp_unfold`, `gfp_unfold`). The
  closure form: the greatest fixed point lies in every set closed under meets that `F`
  preserves (`gfp_mem_of_sInf_closed`, dually `lfp_mem_of_sSup_closed`).
* Galois connections (`GaloisConnection`; a left adjoint is monotone, `monotone_of_galois`, and
  bounds binary joins, `galois_sup_le`).
* The monotone envelope: `env S x`, the meet of the `S y` for `y ≥ x`, for an arbitrary `S`. It
  is the greatest monotone operator below `S` (`env_monotone`, `env_le`, `le_env_of_monotone`),
  and its greatest fixed point need not be a fixed point of `S` (`exists_gfp_env_ne`).
* Parameterized coinduction (after *The Power of Parameterization in Coinductive Proof*):
  `pgfp F r = gfp (fun y => F (r ⊔ y))` and the accumulation theorem `le_pgfp_iff`.
* On families of propositions the lattice operations are pointwise (`pi_bot_eq`, `pi_top_eq`,
  `pi_sup_eq`, `pi_inf_eq` give `False`, `True`, `∨` and `∧`).

`Model/Order/BIFix.lean` states the fixed points of operators on families `A → PROP` directly in
the logic, as quantifiers; they are the lattice fixed points of this file (`gfp_eq_lattice_gfp`,
`lfp_eq_lattice_lfp`), and their laws are derived from the ones here. -/

namespace NoStepIndex
namespace Lattice

/-- A complete lattice: a partial order in which every set has a meet and a join. -/
class CompleteLattice (L : Type _) extends LE L, Std.IsPartialOrder L where
  /-- The meet (greatest lower bound) of a set. -/
  sInf : (L → Prop) → L
  /-- The meet is a lower bound. -/
  sInf_le {s : L → Prop} {x : L} : s x → sInf s ≤ x
  /-- The meet is the greatest lower bound. -/
  le_sInf {s : L → Prop} {x : L} : (∀ y, s y → x ≤ y) → x ≤ sInf s
  /-- The join (least upper bound) of a set. -/
  sSup : (L → Prop) → L
  /-- The join is an upper bound. -/
  le_sSup {s : L → Prop} {x : L} : s x → x ≤ sSup s
  /-- The join is the least upper bound. -/
  sSup_le {s : L → Prop} {x : L} : (∀ y, s y → y ≤ x) → sSup s ≤ x

export CompleteLattice (sInf sInf_le le_sInf sSup le_sSup sSup_le)

/-- A monotone function. -/
def Monotone {α β : Type _} [LE α] [LE β] (f : α → β) : Prop :=
  ∀ ⦃x y⦄, x ≤ y → f x ≤ f y

section Order
variable {L : Type _} [LE L] [Std.IsPartialOrder L]

/-- The order of a partial order is reflexive. -/
theorem le_refl (x : L) : x ≤ x := Std.IsPreorder.le_refl x

/-- The order of a partial order is transitive. -/
theorem le_trans {x y z : L} (h₁ : x ≤ y) (h₂ : y ≤ z) : x ≤ z :=
  Std.IsPreorder.le_trans x y z h₁ h₂

/-- The order of a partial order is antisymmetric. -/
theorem le_antisymm {x y : L} (h₁ : x ≤ y) (h₂ : y ≤ x) : x = y :=
  Std.IsPartialOrder.le_antisymm x y h₁ h₂

theorem le_of_eq {x y : L} (h : x = y) : x ≤ y := h ▸ le_refl x

theorem ge_of_eq {x y : L} (h : x = y) : y ≤ x := h ▸ le_refl x

end Order

section Basic
variable {L : Type _} [CompleteLattice L]

/-- The least element: the join of the empty set. -/
def bot : L := sSup fun _ => False

/-- The greatest element: the meet of the empty set. It is written `⊤` (Iris-Lean's notation
for `Iris.Std.Top`). -/
instance instTop : Iris.Std.Top L := ⟨sInf fun _ => False⟩

/-- The binary join. -/
def sup (x y : L) : L := sSup fun z => z = x ∨ z = y

/-- The binary meet. -/
def inf (x y : L) : L := sInf fun z => z = x ∨ z = y

@[inherit_doc] scoped notation "⊥" => bot
@[inherit_doc] scoped infixl:68 " ⊔ " => sup
@[inherit_doc] scoped infixl:69 " ⊓ " => inf

theorem bot_le (x : L) : ⊥ ≤ x := sSup_le fun _ h => h.elim

theorem le_top (x : L) : x ≤ ⊤ := le_sInf fun _ h => h.elim

theorem le_sup_left {x y : L} : x ≤ x ⊔ y := le_sSup (.inl rfl)

theorem le_sup_right {x y : L} : y ≤ x ⊔ y := le_sSup (.inr rfl)

theorem sup_le {x y z : L} (hx : x ≤ z) (hy : y ≤ z) : x ⊔ y ≤ z :=
  sSup_le fun _ h => h.elim (· ▸ hx) (· ▸ hy)

theorem sup_le_sup {x x' y y' : L} (hx : x ≤ x') (hy : y ≤ y') : x ⊔ y ≤ x' ⊔ y' :=
  sup_le (le_trans hx le_sup_left) (le_trans hy le_sup_right)

theorem sup_le_sup_left {x y z : L} (h : y ≤ z) : x ⊔ y ≤ x ⊔ z := sup_le_sup (le_refl x) h

theorem sup_le_sup_right {x y z : L} (h : x ≤ y) : x ⊔ z ≤ y ⊔ z := sup_le_sup h (le_refl z)

theorem bot_sup_eq (x : L) : ⊥ ⊔ x = x :=
  le_antisymm (sup_le (bot_le x) (le_refl x)) le_sup_right

theorem sup_eq_left {x y : L} (h : y ≤ x) : x ⊔ y = x :=
  le_antisymm (sup_le (le_refl x) h) le_sup_left

theorem sup_idem (x : L) : x ⊔ x = x := sup_eq_left (le_refl x)

theorem inf_le_left {x y : L} : x ⊓ y ≤ x := sInf_le (.inl rfl)

theorem inf_le_right {x y : L} : x ⊓ y ≤ y := sInf_le (.inr rfl)

theorem le_inf {x y z : L} (hy : x ≤ y) (hz : x ≤ z) : x ≤ y ⊓ z :=
  le_sInf fun _ h => h.elim (· ▸ hy) (· ▸ hz)

theorem inf_eq_left' {a b : L} (h : a ≤ b) : a ⊓ b = a :=
  le_antisymm inf_le_left (le_inf (le_refl a) h)

theorem inf_eq_right' {a b : L} (h : b ≤ a) : a ⊓ b = b :=
  le_antisymm inf_le_right (le_inf h (le_refl b))

end Basic

/-! ## Instances -/

/-- Propositions, ordered by implication: the two-element lattice `{False, True}`. -/
instance instProp : CompleteLattice Prop where
  le p q := p → q
  le_refl _ := id
  le_trans _ _ _ h1 h2 := h2 ∘ h1
  le_antisymm _ _ h1 h2 := propext ⟨h1, h2⟩
  sInf s := ∀ p, s p → p
  sInf_le hs h := h _ hs
  le_sInf h hx p hp := h p hp hx
  sSup s := ∃ p, s p ∧ p
  le_sSup hs hx := ⟨_, hs, hx⟩
  sSup_le h := fun ⟨p, hp, hpx⟩ => h p hp hpx

theorem prop_sInf_iff {s : Prop → Prop} : sInf s ↔ ∀ p, s p → p := .rfl

/-- Functions into a complete lattice, ordered pointwise. In particular sets `α → Prop`, ordered
by inclusion. -/
instance instPi {A L : Type _} [CompleteLattice L] : CompleteLattice (A → L) where
  le f g := ∀ a, f a ≤ g a
  le_refl _ _ := le_refl _
  le_trans _ _ _ h1 h2 a := le_trans (h1 a) (h2 a)
  le_antisymm _ _ h1 h2 := funext fun a => le_antisymm (h1 a) (h2 a)
  sInf s a := sInf fun x => ∃ f, s f ∧ f a = x
  sInf_le hs _ := sInf_le ⟨_, hs, rfl⟩
  le_sInf h a := le_sInf fun _ ⟨f, hf, he⟩ => he ▸ h f hf a
  sSup s a := sSup fun x => ∃ f, s f ∧ f a = x
  le_sSup hs _ := le_sSup ⟨_, hs, rfl⟩
  sSup_le h a := sSup_le fun _ ⟨f, hf, he⟩ => he ▸ h f hf a

/-- Inclusion of sets. -/
theorem set_le_iff {α : Type _} {X Y : α → Prop} : X ≤ Y ↔ ∀ a, X a → Y a := .rfl

/-- A separation logic, ordered by entailment. Meets and joins are the quantifiers `sForall` and
`sExists`; antisymmetry is `BI.equiv_iff` (the OFE equality of Iris-Lean is Leibniz). -/
instance (priority := low) instBI {PROP : Type _} [Iris.BI PROP] : CompleteLattice PROP where
  le P Q := Iris.BI.BIBase.Entails P Q
  le_refl _ := Iris.BI.entails_refl
  le_trans _ _ _ := Iris.BI.entails_trans
  le_antisymm _ _ h1 h2 := Iris.BI.equiv_iff.2 ⟨h1, h2⟩
  sInf := Iris.BI.BIBase.sForall
  sInf_le := Iris.BI.sForall_elim
  le_sInf := Iris.BI.sForall_intro
  sSup := Iris.BI.BIBase.sExists
  le_sSup := Iris.BI.sExists_intro
  sSup_le := Iris.BI.sExists_elim

/-! ## Knaster–Tarski -/

section FixedPoints
variable {L : Type _} [CompleteLattice L] {F G : L → L}

/-- The least fixed point: the meet of the pre-fixed points. -/
def lfp (F : L → L) : L := sInf fun x => F x ≤ x

/-- The greatest fixed point: the join of the post-fixed points. -/
def gfp (F : L → L) : L := sSup fun x => x ≤ F x

/-- Induction: the least fixed point is below every pre-fixed point. -/
theorem lfp_ind {x : L} (h : F x ≤ x) : lfp F ≤ x := sInf_le h

/-- Coinduction: every post-fixed point is below the greatest fixed point. -/
theorem gfp_coind {x : L} (h : x ≤ F x) : x ≤ gfp F := le_sSup h

theorem lfp_fold (hF : Monotone F) : F (lfp F) ≤ lfp F :=
  le_sInf fun _ hx => le_trans (hF (lfp_ind hx)) hx

theorem gfp_unfold_le (hF : Monotone F) : gfp F ≤ F (gfp F) :=
  sSup_le fun _ hx => le_trans hx (hF (gfp_coind hx))

/-- The least fixed point is a fixed point. -/
theorem lfp_unfold (hF : Monotone F) : lfp F = F (lfp F) :=
  le_antisymm (lfp_ind (hF (lfp_fold hF))) (lfp_fold hF)

/-- The greatest fixed point is a fixed point. -/
theorem gfp_unfold (hF : Monotone F) : gfp F = F (gfp F) :=
  le_antisymm (gfp_unfold_le hF) (gfp_coind (hF (gfp_unfold_le hF)))

/-- Strong induction: the induction hypothesis comes together with the fixed point itself. -/
theorem lfp_ind_strong (hF : Monotone F) {x : L} (h : F (x ⊓ lfp F) ≤ x) : lfp F ≤ x :=
  le_trans (lfp_ind (x := x ⊓ lfp F)
    (le_inf h (le_trans (hF inf_le_right) (lfp_fold hF)))) inf_le_left

/-- Strong coinduction: the candidate may fall back on the fixed point itself. -/
theorem gfp_coind_strong (hF : Monotone F) {x : L} (h : x ≤ F (x ⊔ gfp F)) : x ≤ gfp F :=
  le_trans le_sup_left (gfp_coind (x := x ⊔ gfp F)
    (sup_le h (le_trans (gfp_unfold_le hF) (hF le_sup_right))))

/-- The least fixed point is monotone in the operator (no monotonicity is needed: every
pre-fixed point of `G` is one of `F`). -/
theorem lfp_mono (h : ∀ x, F x ≤ G x) : lfp F ≤ lfp G :=
  le_sInf fun _ hy => lfp_ind (le_trans (h _) hy)

/-- The greatest fixed point is monotone in the operator (no monotonicity is needed: every
post-fixed point of `F` is one of `G`). -/
theorem gfp_mono (h : ∀ x, F x ≤ G x) : gfp F ≤ gfp G :=
  sSup_le fun _ hx => gfp_coind (le_trans hx (h _))

theorem gfp_const (x : L) : gfp (fun _ => x) = x :=
  le_antisymm (sSup_le fun _ h => h) (gfp_coind (le_refl x))

end FixedPoints

/-! ## Knaster–Tarski: the closure form

The greatest fixed point of a monotone operator lies in every set closed under arbitrary meets
that the operator preserves, and dually the least one. -/

section Closure
variable {L : Type _} [CompleteLattice L] {F : L → L}

/-- The closure form: the greatest fixed point of a monotone operator lies in every set
closed under arbitrary meets that the operator preserves. The meet of the members of the set
above `gfp F` is in the set and is a post-fixed point, hence is `gfp F`. -/
theorem gfp_mem_of_sInf_closed {S : L → Prop} (hF : Monotone F)
    (hS : ∀ s : L → Prop, (∀ x, s x → S x) → S (sInf s)) (hFS : ∀ x, S x → S (F x)) :
    S (gfp F) := by
  have hc : S (sInf fun y => S y ∧ gfp F ≤ y) := hS _ fun _ h => h.1
  have hle : gfp F ≤ sInf fun y => S y ∧ gfp F ≤ y := le_sInf fun _ h => h.2
  have hpost : (sInf fun y => S y ∧ gfp F ≤ y) ≤ F (sInf fun y => S y ∧ gfp F ≤ y) :=
    sInf_le ⟨hFS _ hc, le_trans (gfp_unfold_le hF) (hF hle)⟩
  exact le_antisymm (gfp_coind hpost) hle ▸ hc

/-- The closure form, dually: the least fixed point of a monotone operator lies in every set
closed under arbitrary joins that the operator preserves. -/
theorem lfp_mem_of_sSup_closed {S : L → Prop} (hF : Monotone F)
    (hS : ∀ s : L → Prop, (∀ x, s x → S x) → S (sSup s)) (hFS : ∀ x, S x → S (F x)) :
    S (lfp F) := by
  have hc : S (sSup fun y => S y ∧ y ≤ lfp F) := hS _ fun _ h => h.1
  have hle : (sSup fun y => S y ∧ y ≤ lfp F) ≤ lfp F := sSup_le fun _ h => h.2
  have hpre : F (sSup fun y => S y ∧ y ≤ lfp F) ≤ sSup fun y => S y ∧ y ≤ lfp F :=
    le_sSup ⟨hFS _ hc, le_trans (hF hle) (lfp_fold hF)⟩
  exact le_antisymm hle (lfp_ind hpre) ▸ hc

end Closure

/-! ## Galois connections -/

section Galois
variable {L M : Type _} [LE L] [Std.IsPartialOrder L] [LE M] [Std.IsPartialOrder M]

/-- A Galois connection: `l x ≤ y ↔ x ≤ u y`; `l` is the left adjoint, `u` the right one. -/
def GaloisConnection (l : L → M) (u : M → L) : Prop := ∀ x y, l x ≤ y ↔ x ≤ u y

/-- A left adjoint is monotone. -/
theorem monotone_of_galois {l : L → M} {u : M → L} (h : GaloisConnection l u) : Monotone l :=
  fun x y hxy => (h x (l y)).2 (le_trans hxy ((h y (l y)).1 (le_refl _)))

end Galois

section GaloisLattice
variable {L M : Type _} [CompleteLattice L] [CompleteLattice M]

/-- A left adjoint preserves binary joins, as an upper bound. -/
theorem galois_sup_le {l : L → M} {u : M → L} (h : GaloisConnection l u) {x y : L} {z : M}
    (hx : l x ≤ z) (hy : l y ≤ z) : l (x ⊔ y) ≤ z :=
  (h _ z).2 (sup_le ((h x z).1 hx) ((h y z).1 hy))

end GaloisLattice

/-! ## The monotone envelope

For an arbitrary (not necessarily monotone) `S`, the envelope `env S x = ⋀_{y ≥ x} S y` is the
greatest monotone operator below `S` (`docs/consistent-knowledge.md`, §1.4). -/

section Envelope
variable {L K : Type _} [CompleteLattice L] [CompleteLattice K]

/-- The monotone envelope of an arbitrary `S`: the meet of the `S y` for `y ≥ x`. -/
def env (S : L → K) (x : L) : K := sInf fun z => ∃ y, x ≤ y ∧ S y = z

theorem env_le_apply (S : L → K) {x y : L} (h : x ≤ y) : env S x ≤ S y := sInf_le ⟨y, h, rfl⟩

theorem le_env {S : L → K} {x : L} {z : K} (h : ∀ y, x ≤ y → z ≤ S y) : z ≤ env S x :=
  le_sInf fun _ ⟨y, hy, he⟩ => he ▸ h y hy

/-- The envelope is monotone, whatever `S` is. -/
theorem env_monotone (S : L → K) : Monotone (env S) :=
  fun _ _ hx => le_env fun _ hy => env_le_apply S (le_trans hx hy)

/-- The envelope is below `S`. -/
theorem env_le (S : L → K) (x : L) : env S x ≤ S x := env_le_apply S (le_refl x)

/-- The envelope is above every monotone operator below `S`: it is the greatest monotone
operator below `S`. -/
theorem le_env_of_monotone {S T : L → K} (hT : Monotone T) (h : ∀ x, T x ≤ S x) (x : L) :
    T x ≤ env S x :=
  le_env fun y hy => le_trans (hT hy) (h y)

/-- The envelope of Boolean negation (on `Prop`, the two-element lattice) is constantly
`False`. -/
theorem env_not : env Not = fun _ => False :=
  funext fun _ => le_antisymm (le_trans (env_le_apply Not (y := True) fun _ => trivial)
    fun h => h trivial) False.elim

/-- The greatest fixed point of the envelope of negation is `False`. -/
theorem gfp_env_not : gfp (env Not) = False := by
  rw [env_not]; exact gfp_const False

/-- Two-element counterexample: the greatest fixed point of the envelope need not be a fixed
point of `S`. For Boolean negation it is `False`, while `¬ False` is `True`. -/
theorem exists_gfp_env_ne : ∃ S : Prop → Prop, gfp (env S) ≠ S (gfp (env S)) :=
  ⟨Not, fun h => by rw [gfp_env_not] at h; exact h.mpr id⟩

end Envelope

/-! ## Parameterized coinduction

For a monotone generator `F`, `pgfp F r = ν y. F (r ⊔ y)` is the parameterized greatest fixed
point `G_F(r)` of *The Power of Parameterization in Coinductive Proof* (Def. 1, Thm. 4). -/

section Paco
variable {L : Type _} [CompleteLattice L] {F : L → L}

/-- The parameterized greatest fixed point: `pgfp F r = gfp (fun y => F (r ⊔ y))`. -/
def pgfp (F : L → L) (r : L) : L := gfp fun y => F (r ⊔ y)

theorem monotone_apply_sup (hF : Monotone F) (r : L) : Monotone fun y => F (r ⊔ y) :=
  fun _ _ h => hF (sup_le_sup_left h)

/-- Coinduction into the parameterized fixed point. -/
theorem pgfp_coind {r y : L} (h : y ≤ F (r ⊔ y)) : y ≤ pgfp F r := gfp_coind h

/-- At the bottom parameter, the parameterized fixed point is the greatest fixed point. -/
theorem pgfp_bot : pgfp F ⊥ = gfp F := by
  unfold pgfp
  simp only [bot_sup_eq]

/-- Unfolding: `pgfp F r = F (r ⊔ pgfp F r)`. -/
theorem pgfp_unfold (hF : Monotone F) (r : L) : pgfp F r = F (r ⊔ pgfp F r) :=
  gfp_unfold (monotone_apply_sup hF r)

/-- The parameterized fixed point is monotone in the parameter. -/
theorem pgfp_monotone (hF : Monotone F) : Monotone (pgfp F) :=
  fun _ _ h => gfp_mono fun _ => hF (sup_le_sup_right h)

/-- The parameterized fixed point is monotone in the generator. -/
theorem pgfp_mono {G : L → L} {r : L} (h : ∀ x, F x ≤ G x) : pgfp F r ≤ pgfp G r :=
  sSup_le fun _ hx => le_sSup (le_trans hx (h _))

/-- Accumulation: a candidate `y` may be added to the parameter while proving `y` itself. -/
theorem le_pgfp_iff (hF : Monotone F) {r y : L} : y ≤ pgfp F r ↔ y ≤ pgfp F (r ⊔ y) := by
  refine ⟨fun h => le_trans h (pgfp_monotone hF le_sup_left), fun h => le_trans h ?_⟩
  refine pgfp_coind (le_trans (le_of_eq (pgfp_unfold hF (r ⊔ y))) (hF ?_))
  exact sup_le (sup_le le_sup_left (le_trans h le_sup_right)) le_sup_right

end Paco

/-! ## The lattice operations on families of propositions, pointwise -/

section Families
open Iris BI
variable {A PROP : Type _} [BI PROP]

/-- The order on families of propositions is pointwise entailment. -/
theorem pi_le_iff_entails {f g : A → PROP} : f ≤ g ↔ ∀ a, f a ⊢ g a := .rfl

/-- The least family of propositions is the constant `False`. -/
theorem pi_bot_eq : (⊥ : A → PROP) = fun _ => iprop(False) :=
  le_antisymm (bot_le _) fun _ => false_elim

/-- The greatest family of propositions is the constant `True`. -/
theorem pi_top_eq : (⊤ : A → PROP) = fun _ => iprop(True) :=
  le_antisymm (fun _ => true_intro) (le_top _)

/-- The join of two families of propositions is their disjunction at every argument. -/
theorem pi_sup_apply (f g : A → PROP) (a : A) : (f ⊔ g) a ⊣⊢ iprop(f a ∨ g a) :=
  ⟨sExists_elim fun _ ⟨_, e, he⟩ => he ▸ e.elim (· ▸ or_intro_l) (· ▸ or_intro_r),
    or_elim (sExists_intro ⟨f, .inl rfl, rfl⟩) (sExists_intro ⟨g, .inr rfl, rfl⟩)⟩

/-- The join of two families of propositions is their pointwise disjunction. -/
theorem pi_sup_eq (f g : A → PROP) : f ⊔ g = fun a => iprop(f a ∨ g a) :=
  funext fun a => (pi_sup_apply f g a).to_eq

/-- The meet of two families of propositions is their pointwise conjunction. -/
theorem pi_inf_eq (f g : A → PROP) : f ⊓ g = fun a => iprop(f a ∧ g a) :=
  le_antisymm (fun a => and_intro (inf_le_left (x := f) (y := g) a)
      (inf_le_right (x := f) (y := g) a))
    (le_inf (fun _ => and_elim_l) fun _ => and_elim_r)

end Families

end Lattice
end NoStepIndex

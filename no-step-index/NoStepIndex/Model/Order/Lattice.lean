module

public import Iris.BI

/-! # Complete lattices and their fixed points

The order-theoretic content of `docs/positive-recursion-and-wp-inside-invariants.md` ("note 2"),
on a minimal class of complete lattices (there is no Mathlib here).

* `CompleteLattice`: a partial order (core's `Std.IsPartialOrder`) with arbitrary meets `sInf`
  and joins `sSup` of sets `L → Prop`, with the derived `⊥`, `⊤`, binary join `⊔` and binary
  meet `⊓`. The laws of a partial order are `le_refl`, `le_trans` and `le_antisymm`.
  Instances: `Prop` ordered by implication, pointwise functions `A → L` (hence sets `α → Prop`
  and families of propositions `A → PROP`), and every separation logic `PROP` ordered by
  entailment (antisymmetry is `BI.equiv_iff`, as the OFEs of Iris-Lean are Leibniz).
* Products of partial orders and of complete lattices, componentwise (`instLEProd`,
  `instIsPartialOrderProd`, `instCompleteLatticeProd`).
* Knaster–Tarski (§1): `lfp F` is the meet of the pre-fixed points and `gfp F` the join of the
  post-fixed points; for monotone `F` both unfold exactly (`lfp_unfold`, `gfp_unfold`). The
  closure form: the greatest fixed point lies in every set closed under meets that `F`
  preserves (`gfp_mem_of_sInf_closed`, dually `lfp_mem_of_sSup_closed`). The map form: a map
  that preserves meets (`PreservesSInf`) and commutes with the generators transfers the greatest
  fixed point (`gfp_eq_map`, dually `lfp_eq_map` with `PreservesSSup`).
* Galois connections (`GaloisConnection`; a left adjoint is monotone, `monotone_of_galois`, and
  bounds binary joins, `galois_sup_le`), antitone Galois connections (`GaloisAnti`), closure and
  interior operators (`IsClosureOperator`, `IsInteriorOperator`), and maps that send joins to
  meets (`MapsSSupToSInf`).
* The sharp simplification (§1): for monotone `G` the meet of the values of `G` is `G ⊥` and the
  join is `G ⊤` (`Monotone.iInf_eq_apply_bot`, `Monotone.iSup_eq_apply_top`); in a separation
  logic, `(∀ X, G X) ⊣⊢ G False` and `(∃ X, G X) ⊣⊢ G True`.
* The monotone envelope (§5): `env S x`, the meet of the `S y` for `y ≥ x`, for an arbitrary
  `S`. It is the greatest monotone operator below `S`; `gfp (env S) ≤ S (gfp (env S))`, but
  equality fails for Boolean negation (`exists_gfp_env_ne`).
* Parameterized coinduction (§6, after *The Power of Parameterization in Coinductive Proof*):
  `pgfp F r = gfp (fun y => F (r ⊔ y))` and the accumulation theorem `le_pgfp_iff`.
* On sets and on families of propositions the lattice operations are pointwise
  (`set_sup_iff`, …; `pi_bot_apply`, `pi_top_eq`, `pi_sup_apply`, `pi_sup_eq`, `pi_inf_eq` give
  `False`, `True`, `∨` and `∧`).
* The runs of a transition relation from a start state (`Runs`, its reflexive–transitive
  closure; `Runs.single`, `Runs.trans`).

`NoStepIndex/Model/Order/BIFix.lean` states the fixed points of operators on families `A → PROP`
directly in the logic, as quantifiers; they are the lattice fixed points of this file
(`gfp_eq_lattice_gfp`, `lfp_eq_lattice_lfp`), and their laws are derived from the ones here. -/

@[expose] public noncomputable section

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

/-- An antitone function. -/
def Antitone {α β : Type _} [LE α] [LE β] (f : α → β) : Prop :=
  ∀ ⦃x y⦄, x ≤ y → f y ≤ f x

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

theorem sup_le_iff {x y z : L} : x ⊔ y ≤ z ↔ x ≤ z ∧ y ≤ z :=
  ⟨fun h => ⟨le_trans le_sup_left h, le_trans le_sup_right h⟩, fun h => sup_le h.1 h.2⟩

theorem sup_le_sup {x x' y y' : L} (hx : x ≤ x') (hy : y ≤ y') : x ⊔ y ≤ x' ⊔ y' :=
  sup_le (le_trans hx le_sup_left) (le_trans hy le_sup_right)

theorem sup_le_sup_left {x y z : L} (h : y ≤ z) : x ⊔ y ≤ x ⊔ z := sup_le_sup (le_refl x) h

theorem sup_le_sup_right {x y z : L} (h : x ≤ y) : x ⊔ z ≤ y ⊔ z := sup_le_sup h (le_refl z)

theorem bot_sup_eq (x : L) : ⊥ ⊔ x = x :=
  le_antisymm (sup_le (bot_le x) (le_refl x)) le_sup_right

theorem sup_eq_left {x y : L} (h : y ≤ x) : x ⊔ y = x :=
  le_antisymm (sup_le (le_refl x) h) le_sup_left

theorem sup_idem (x : L) : x ⊔ x = x := sup_eq_left (le_refl x)

theorem sup_comm (x y : L) : x ⊔ y = y ⊔ x :=
  le_antisymm (sup_le le_sup_right le_sup_left) (sup_le le_sup_right le_sup_left)

theorem inf_le_left {x y : L} : x ⊓ y ≤ x := sInf_le (.inl rfl)

theorem inf_le_right {x y : L} : x ⊓ y ≤ y := sInf_le (.inr rfl)

theorem le_inf {x y z : L} (hy : x ≤ y) (hz : x ≤ z) : x ≤ y ⊓ z :=
  le_sInf fun _ h => h.elim (· ▸ hy) (· ▸ hz)

/-- The meet of the values of a family. -/
def iInf {ι : Type _} (f : ι → L) : L := sInf fun z => ∃ i, f i = z

/-- The join of the values of a family. -/
def iSup {ι : Type _} (f : ι → L) : L := sSup fun z => ∃ i, f i = z

theorem iInf_le {ι : Type _} (f : ι → L) (i : ι) : iInf f ≤ f i := sInf_le ⟨i, rfl⟩

theorem le_iInf {ι : Type _} {f : ι → L} {x : L} (h : ∀ i, x ≤ f i) : x ≤ iInf f :=
  le_sInf fun _ ⟨i, hi⟩ => hi ▸ h i

theorem le_iSup {ι : Type _} (f : ι → L) (i : ι) : f i ≤ iSup f := le_sSup ⟨i, rfl⟩

theorem iSup_le {ι : Type _} {f : ι → L} {x : L} (h : ∀ i, f i ≤ x) : iSup f ≤ x :=
  sSup_le fun _ ⟨i, hi⟩ => hi ▸ h i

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

theorem prop_le_iff {p q : Prop} : p ≤ q ↔ (p → q) := .rfl

theorem prop_sInf_iff {s : Prop → Prop} : sInf s ↔ ∀ p, s p → p := .rfl

theorem prop_sSup_iff {s : Prop → Prop} : sSup s ↔ ∃ p, s p ∧ p := .rfl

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

theorem pi_le_iff {A L : Type _} [CompleteLattice L] {f g : A → L} :
    f ≤ g ↔ ∀ a, f a ≤ g a := .rfl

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

section Prod
variable {L M : Type _}

/-- The product of two orders, ordered componentwise. -/
instance instLEProd [LE L] [LE M] : LE (L × M) := ⟨fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2⟩

/-- The product of two partial orders is a partial order. -/
instance instIsPartialOrderProd [LE L] [Std.IsPartialOrder L] [LE M] [Std.IsPartialOrder M] :
    Std.IsPartialOrder (L × M) where
  le_refl p := ⟨le_refl p.1, le_refl p.2⟩
  le_trans _ _ _ h₁ h₂ := ⟨le_trans h₁.1 h₂.1, le_trans h₁.2 h₂.2⟩
  le_antisymm _ _ h₁ h₂ := Prod.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)

theorem prod_le_iff [LE L] [LE M] {p q : L × M} : p ≤ q ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2 := .rfl

/-- The product of two complete lattices. -/
instance instCompleteLatticeProd [CompleteLattice L] [CompleteLattice M] :
    CompleteLattice (L × M) where
  toIsPartialOrder := instIsPartialOrderProd
  sInf s := (sInf fun x => ∃ p, s p ∧ p.1 = x, sInf fun y => ∃ p, s p ∧ p.2 = y)
  sInf_le hs := ⟨sInf_le ⟨_, hs, rfl⟩, sInf_le ⟨_, hs, rfl⟩⟩
  le_sInf h := ⟨le_sInf fun _ ⟨p, hp, e⟩ => e ▸ (h p hp).1,
    le_sInf fun _ ⟨p, hp, e⟩ => e ▸ (h p hp).2⟩
  sSup s := (sSup fun x => ∃ p, s p ∧ p.1 = x, sSup fun y => ∃ p, s p ∧ p.2 = y)
  le_sSup hs := ⟨le_sSup ⟨_, hs, rfl⟩, le_sSup ⟨_, hs, rfl⟩⟩
  sSup_le h := ⟨sSup_le fun _ ⟨p, hp, e⟩ => e ▸ (h p hp).1,
    sSup_le fun _ ⟨p, hp, e⟩ => e ▸ (h p hp).2⟩

end Prod

/-! ## Knaster–Tarski (§1) -/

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

/-- The least fixed point is below every fixed point. -/
theorem lfp_le_of_eq {x : L} (h : F x = x) : lfp F ≤ x := lfp_ind (le_of_eq h)

/-- Every fixed point is below the greatest fixed point. -/
theorem le_gfp_of_eq {x : L} (h : F x = x) : x ≤ gfp F := gfp_coind (ge_of_eq h)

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

/-- The least fixed point is below the greatest. -/
theorem lfp_le_gfp (hF : Monotone F) : lfp F ≤ gfp F :=
  lfp_ind (ge_of_eq (gfp_unfold hF))

/-- A constant operator has its value as its least and greatest fixed point. -/
theorem lfp_const (x : L) : lfp (fun _ => x) = x :=
  le_antisymm (lfp_ind (le_refl x)) (le_sInf fun _ h => h)

theorem gfp_const (x : L) : gfp (fun _ => x) = x :=
  le_antisymm (sSup_le fun _ h => h) (gfp_coind (le_refl x))

end FixedPoints

/-! ## Knaster–Tarski: the closure form and the map form

(a) The closure form: the greatest fixed point of a monotone operator lies in every set closed
under arbitrary meets that the operator preserves, and dually the least one. (b) The map form: a
map that preserves arbitrary meets and commutes with the generators transfers the greatest fixed
point, and dually the least one. -/

section Transfer
variable {L L₀ : Type _} [CompleteLattice L] [CompleteLattice L₀] {F : L → L} {F₀ : L₀ → L₀}

/-- (a) The closure form: the greatest fixed point of a monotone operator lies in every set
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

/-- (a) The closure form, dually: the least fixed point of a monotone operator lies in every set
closed under arbitrary joins that the operator preserves. -/
theorem lfp_mem_of_sSup_closed {S : L → Prop} (hF : Monotone F)
    (hS : ∀ s : L → Prop, (∀ x, s x → S x) → S (sSup s)) (hFS : ∀ x, S x → S (F x)) :
    S (lfp F) := by
  have hc : S (sSup fun y => S y ∧ y ≤ lfp F) := hS _ fun _ h => h.1
  have hle : (sSup fun y => S y ∧ y ≤ lfp F) ≤ lfp F := sSup_le fun _ h => h.2
  have hpre : F (sSup fun y => S y ∧ y ≤ lfp F) ≤ sSup fun y => S y ∧ y ≤ lfp F :=
    le_sSup ⟨hFS _ hc, le_trans (hF hle) (lfp_fold hF)⟩
  exact le_antisymm hle (lfp_ind hpre) ▸ hc

/-- `j` preserves arbitrary meets. -/
def PreservesSInf (j : L₀ → L) : Prop :=
  ∀ s : L₀ → Prop, j (sInf s) = sInf fun y => ∃ x, s x ∧ j x = y

/-- `j` preserves arbitrary joins. -/
def PreservesSSup (j : L₀ → L) : Prop :=
  ∀ s : L₀ → Prop, j (sSup s) = sSup fun y => ∃ x, s x ∧ j x = y

/-- A map that preserves meets is monotone. -/
theorem PreservesSInf.monotone {j : L₀ → L} (hj : PreservesSInf j) : Monotone j := by
  intro x y h
  have e : x ⊓ y = x := le_antisymm inf_le_left (le_inf (le_refl x) h)
  calc j x = j (x ⊓ y) := by rw [e]
    _ = _ := hj _
    _ ≤ j y := sInf_le ⟨y, .inr rfl, rfl⟩

/-- A map that preserves joins is monotone. -/
theorem PreservesSSup.monotone {j : L₀ → L} (hj : PreservesSSup j) : Monotone j := by
  intro x y h
  have e : x ⊔ y = y := le_antisymm (sup_le h (le_refl y)) le_sup_right
  calc j x ≤ _ := le_sSup ⟨x, .inl rfl, rfl⟩
    _ = j (x ⊔ y) := (hj _).symm
    _ = j y := by rw [e]

/-- (b) The map form: if `j` preserves arbitrary meets and `F (j x) = j (F₀ x)` for all `x`, then
`gfp F = j (gfp F₀)`. The meet of the `y` with `gfp F ≤ j y` is a post-fixed point of `F₀`. -/
theorem gfp_eq_map {j : L₀ → L} (hj : PreservesSInf j) (hF : Monotone F) (hF₀ : Monotone F₀)
    (h : ∀ x, F (j x) = j (F₀ x)) : gfp F = j (gfp F₀) := by
  refine le_antisymm ?_ (gfp_coind ?_)
  · have hl : gfp F ≤ j (sInf fun y => gfp F ≤ j y) := by
      rw [hj]; exact le_sInf fun _ ⟨_, hy, e⟩ => e ▸ hy
    have hpost : (sInf fun y => gfp F ≤ j y) ≤ F₀ (sInf fun y => gfp F ≤ j y) := by
      refine sInf_le ?_
      show gfp F ≤ j (F₀ _)
      rw [← h]
      exact le_trans (gfp_unfold_le hF) (hF hl)
    exact le_trans hl (hj.monotone (gfp_coind hpost))
  · rw [h, ← gfp_unfold hF₀]
    exact le_refl _

/-- (b) The map form, dually: if `j` preserves arbitrary joins and `F (j x) = j (F₀ x)` for all
`x`, then `lfp F = j (lfp F₀)`. -/
theorem lfp_eq_map {j : L₀ → L} (hj : PreservesSSup j) (hF : Monotone F) (hF₀ : Monotone F₀)
    (h : ∀ x, F (j x) = j (F₀ x)) : lfp F = j (lfp F₀) := by
  refine le_antisymm (lfp_ind ?_) ?_
  · rw [h, ← lfp_unfold hF₀]
    exact le_refl _
  · have hl : j (sSup fun y => j y ≤ lfp F) ≤ lfp F := by
      rw [hj]; exact sSup_le fun _ ⟨_, hy, e⟩ => e ▸ hy
    have hpre : F₀ (sSup fun y => j y ≤ lfp F) ≤ sSup fun y => j y ≤ lfp F := by
      refine le_sSup ?_
      show j (F₀ _) ≤ lfp F
      rw [← h]
      exact le_trans (hF hl) (lfp_fold hF)
    exact le_trans (hj.monotone (lfp_ind hpre)) hl

end Transfer

/-! ## Galois connections and closure operators -/

section Galois
variable {L M : Type _} [LE L] [Std.IsPartialOrder L] [LE M] [Std.IsPartialOrder M]

/-- A Galois connection: `l x ≤ y ↔ x ≤ u y`; `l` is the left adjoint, `u` the right one. -/
def GaloisConnection (l : L → M) (u : M → L) : Prop := ∀ x y, l x ≤ y ↔ x ≤ u y

/-- A left adjoint is monotone. -/
theorem monotone_of_galois {l : L → M} {u : M → L} (h : GaloisConnection l u) : Monotone l :=
  fun x y hxy => (h x (l y)).2 (le_trans hxy ((h y (l y)).1 (le_refl _)))

/-- An antitone Galois connection: `x ≤ A y ↔ y ≤ B x`. -/
def GaloisAnti (A : M → L) (B : L → M) : Prop := ∀ x y, x ≤ A y ↔ y ≤ B x

/-- A closure operator: monotone, extensive and idempotent. -/
structure IsClosureOperator (c : L → L) : Prop where
  /-- A closure operator is monotone. -/
  monotone : Monotone c
  /-- A closure operator is extensive. -/
  le_apply : ∀ x, x ≤ c x
  /-- A closure operator is idempotent. -/
  apply_apply : ∀ x, c (c x) = c x

/-- An interior operator: monotone, deflationary and idempotent (the order dual of a closure
operator). -/
structure IsInteriorOperator (c : L → L) : Prop where
  /-- An interior operator is monotone. -/
  monotone : Monotone c
  /-- An interior operator is deflationary. -/
  apply_le : ∀ x, c x ≤ x
  /-- An interior operator is idempotent. -/
  apply_apply : ∀ x, c (c x) = c x

namespace GaloisAnti

variable {A : M → L} {B : L → M}

omit [Std.IsPartialOrder L] [Std.IsPartialOrder M] in
/-- An antitone Galois connection is symmetric. -/
theorem symm (h : GaloisAnti A B) : GaloisAnti B A := fun y x => (h x y).symm

omit [Std.IsPartialOrder L] in
/-- The double application `A ∘ B` is extensive. -/
theorem le_left_right (h : GaloisAnti A B) (x : L) : x ≤ A (B x) := (h x (B x)).2 (le_refl _)

omit [Std.IsPartialOrder M] in
/-- The double application `B ∘ A` is extensive. -/
theorem le_right_left (h : GaloisAnti A B) (y : M) : y ≤ B (A y) := (h (A y) y).1 (le_refl _)

/-- The first map of an antitone Galois connection is antitone. -/
theorem antitone_left (h : GaloisAnti A B) : Antitone A :=
  fun y _ hy => (h _ y).2 (le_trans hy (h.le_right_left _))

/-- The second map of an antitone Galois connection is antitone. -/
theorem antitone_right (h : GaloisAnti A B) : Antitone B := h.symm.antitone_left

/-- `A (B (A y)) = A y`. -/
theorem left_right_left (h : GaloisAnti A B) (y : M) : A (B (A y)) = A y :=
  le_antisymm (h.antitone_left (h.le_right_left y)) (h.le_left_right (A y))

/-- `B (A (B x)) = B x`. -/
theorem right_left_right (h : GaloisAnti A B) (x : L) : B (A (B x)) = B x :=
  h.symm.left_right_left x

/-- The double application `A ∘ B` is a closure operator. -/
theorem isClosureOperator_left (h : GaloisAnti A B) : IsClosureOperator fun x => A (B x) :=
  ⟨fun _ _ hxy => h.antitone_left (h.antitone_right hxy), h.le_left_right,
    fun x => congrArg A (h.right_left_right x)⟩

/-- The double application `B ∘ A` is a closure operator. -/
theorem isClosureOperator_right (h : GaloisAnti A B) : IsClosureOperator fun y => B (A y) :=
  h.symm.isClosureOperator_left

/-- The closed elements of `A ∘ B` are the images of `A`. -/
theorem eq_left_right_iff (h : GaloisAnti A B) {x : L} : x = A (B x) ↔ ∃ y, x = A y :=
  ⟨fun hx => ⟨_, hx⟩, fun ⟨y, hy⟩ => by subst hy; exact (h.left_right_left y).symm⟩

end GaloisAnti

end Galois

section GaloisLattice
variable {L M : Type _} [CompleteLattice L] [CompleteLattice M]

/-- A left adjoint preserves binary joins, as an upper bound. -/
theorem galois_sup_le {l : L → M} {u : M → L} (h : GaloisConnection l u) {x y : L} {z : M}
    (hx : l x ≤ z) (hy : l y ≤ z) : l (x ⊔ y) ≤ z :=
  (h _ z).2 (sup_le ((h x z).1 hx) ((h y z).1 hy))

/-- A closure operator on a complete lattice has `⊤` as its greatest fixed point. -/
theorem IsClosureOperator.gfp_eq_top {c : L → L} (hc : IsClosureOperator c) : gfp c = ⊤ :=
  le_antisymm (le_top _) (gfp_coind (hc.le_apply ⊤))

/-- A closure operator on a complete lattice has `c ⊥` as its least fixed point. -/
theorem IsClosureOperator.lfp_eq_apply_bot {c : L → L} (hc : IsClosureOperator c) :
    lfp c = c ⊥ :=
  le_antisymm (lfp_ind (le_of_eq (hc.apply_apply ⊥)))
    (le_trans (hc.monotone (bot_le _)) (lfp_fold hc.monotone))

/-- `C` sends arbitrary joins to meets; the empty join included, so `C ⊥ = ⊤`. -/
def MapsSSupToSInf (C : L → M) : Prop :=
  ∀ s : L → Prop, C (sSup s) = sInf fun y => ∃ x, s x ∧ C x = y

end GaloisLattice

/-! ## The sharp simplification (§1)

A quantifier over a complete lattice whose bound variable occurs only positively is the
substitution of an endpoint: `⋀ₓ G x = G ⊥` and `⋁ₓ G x = G ⊤`, as the range contains both
endpoints and `G ⊥ ≤ G x ≤ G ⊤`. -/

section Sharp
variable {L K : Type _} [CompleteLattice L] [CompleteLattice K] {G : L → K}

/-- For monotone `G`, the meet of the values of `G` is `G ⊥`. -/
theorem Monotone.iInf_eq_apply_bot (hG : Monotone G) : iInf G = G ⊥ :=
  le_antisymm (iInf_le G ⊥) (le_iInf fun x => hG (bot_le x))

/-- For monotone `G`, the join of the values of `G` is `G ⊤`. -/
theorem Monotone.iSup_eq_apply_top (hG : Monotone G) : iSup G = G ⊤ :=
  le_antisymm (iSup_le fun x => hG (le_top x)) (le_iSup G ⊤)

end Sharp

section SharpBI
open Iris BI
variable {PROP : Type _} [BI PROP] {G : PROP → PROP}

/-- The sharp simplification in a separation logic: a universal quantifier over propositions
whose bound variable occurs only positively is the substitution of `False`. -/
theorem forall_bientails_apply_false (hG : ∀ ⦃P Q : PROP⦄, (P ⊢ Q) → G P ⊢ G Q) :
    iprop(∀ X, G X) ⊣⊢ G iprop(False) :=
  ⟨forall_elim _, forall_intro fun _ => hG false_elim⟩

/-- The sharp simplification in a separation logic: an existential quantifier over propositions
whose bound variable occurs only positively is the substitution of `True`. -/
theorem exists_bientails_apply_true (hG : ∀ ⦃P Q : PROP⦄, (P ⊢ Q) → G P ⊢ G Q) :
    iprop(∃ X, G X) ⊣⊢ G iprop(True) :=
  ⟨exists_elim fun _ => hG true_intro, exists_intro _⟩

end SharpBI

/-! ## The monotone envelope (§5)

For an arbitrary (not necessarily monotone) `S`, the envelope `env S x = ⋀_{y ≥ x} S y` is the
stronger, uniform specification `S_∀` of the note. -/

section Envelope
variable {L K : Type _} [CompleteLattice L] [CompleteLattice K]

/-- The monotone envelope of an arbitrary `S`: the meet of the `S y` for `y ≥ x`. -/
def env (S : L → K) (x : L) : K := sInf fun z => ∃ y, x ≤ y ∧ S y = z

theorem env_le_apply (S : L → K) {x y : L} (h : x ≤ y) : env S x ≤ S y := sInf_le ⟨y, h, rfl⟩

theorem le_env {S : L → K} {x : L} {z : K} (h : ∀ y, x ≤ y → z ≤ S y) : z ≤ env S x :=
  le_sInf fun _ ⟨y, hy, he⟩ => he ▸ h y hy

/-- A `Prop`-valued envelope is the universal quantification over the larger candidates. -/
theorem env_prop_iff {S : L → Prop} {x : L} : env S x ↔ ∀ y, x ≤ y → S y :=
  ⟨fun h _ hy => env_le_apply S hy h, fun h => le_env (z := True) (fun y hy _ => h y hy) trivial⟩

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

/-- The envelope of a monotone operator is the operator itself. -/
theorem env_eq_of_monotone {S : L → K} (hS : Monotone S) : env S = S :=
  funext fun x => le_antisymm (env_le S x) (le_env_of_monotone hS (fun x => le_refl (S x)) x)

/-- The greatest fixed point of the envelope unfolds exactly, through the envelope. -/
theorem gfp_env_eq (S : L → L) : gfp (env S) = env S (gfp (env S)) :=
  gfp_unfold (env_monotone S)

/-- The greatest fixed point `D` of the envelope satisfies `D ≤ S D`: opening yields a
certificate at the actual decoder. -/
theorem gfp_env_le (S : L → L) : gfp (env S) ≤ S (gfp (env S)) :=
  le_trans (gfp_unfold_le (env_monotone S)) (env_le S _)

/-- Robust post-fixed points: `x ≤ env S x` iff `x ≤ S y` for every `y ≥ x`. -/
theorem le_env_iff {S : L → L} {x : L} : x ≤ env S x ↔ ∀ y, x ≤ y → x ≤ S y :=
  ⟨fun h _ hy => le_trans h (env_le_apply S hy), le_env⟩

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

/-! ## Parameterized coinduction (§6)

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

/-! ## The lattice operations on sets, pointwise

On sets `α → Prop` the lattice operations of `instPi` over `instProp` are the set operations. -/

section Sets
variable {α : Type _}

/-- The meet of a family of sets is their intersection. -/
theorem set_sInf_iff {s : (α → Prop) → Prop} {a : α} : sInf s a ↔ ∀ X, s X → X a :=
  ⟨fun h X hX => h _ ⟨X, hX, rfl⟩, fun h _ ⟨X, hX, e⟩ => e ▸ h X hX⟩

/-- The join of a family of sets is their union. -/
theorem set_sSup_iff {s : (α → Prop) → Prop} {a : α} : sSup s a ↔ ∃ X, s X ∧ X a :=
  ⟨fun ⟨_, ⟨X, hX, e⟩, h⟩ => ⟨X, hX, e ▸ h⟩, fun ⟨X, hX, h⟩ => ⟨_, ⟨X, hX, rfl⟩, h⟩⟩

/-- The meet of an indexed family of sets is their intersection. -/
theorem set_iInf_iff {ι : Type _} {f : ι → α → Prop} {a : α} : iInf f a ↔ ∀ i, f i a :=
  set_sInf_iff.trans ⟨fun h i => h _ ⟨i, rfl⟩, fun h _ ⟨i, e⟩ => e ▸ h i⟩

/-- The join of an indexed family of sets is their union. -/
theorem set_iSup_iff {ι : Type _} {f : ι → α → Prop} {a : α} : iSup f a ↔ ∃ i, f i a :=
  set_sSup_iff.trans ⟨fun ⟨_, ⟨i, e⟩, h⟩ => ⟨i, e ▸ h⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩

/-- The binary meet of sets is their intersection. -/
theorem set_inf_iff {X Y : α → Prop} {a : α} : (X ⊓ Y) a ↔ X a ∧ Y a :=
  set_sInf_iff.trans ⟨fun h => ⟨h X (.inl rfl), h Y (.inr rfl)⟩,
    fun h _ e => e.elim (· ▸ h.1) (· ▸ h.2)⟩

/-- The binary join of sets is their union. -/
theorem set_sup_iff {X Y : α → Prop} {a : α} : (X ⊔ Y) a ↔ X a ∨ Y a :=
  set_sSup_iff.trans ⟨fun ⟨_, e, h⟩ => e.elim (fun e => .inl (e ▸ h)) (fun e => .inr (e ▸ h)),
    fun h => h.elim (fun h => ⟨X, .inl rfl, h⟩) (fun h => ⟨Y, .inr rfl, h⟩)⟩

/-- The least set is empty. -/
theorem set_bot_iff {a : α} : (⊥ : α → Prop) a ↔ False :=
  set_sSup_iff.trans ⟨fun ⟨_, h, _⟩ => h, False.elim⟩

/-- The greatest set is everything. -/
theorem set_top_iff {a : α} : (⊤ : α → Prop) a ↔ True :=
  ⟨fun _ => trivial, fun _ => set_sInf_iff.2 fun _ h => h.elim⟩

end Sets

/-! ## Runs of a transition relation -/

section Runs

/-- The states that a transition relation reaches from `start` in finitely many steps: the
reflexive–transitive closure of `step`, from `start`. -/
inductive Runs {S : Type _} (step : S → S → Prop) (start : S) : S → Prop
  | /-- The start is reached. -/
    refl : Runs step start start
  | /-- A step from a reached state reaches its target. -/
    tail {a b : S} : Runs step start a → step a b → Runs step start b

variable {S : Type _} {step : S → S → Prop} {a b c : S}

/-- One step is a run. -/
theorem Runs.single (h : step a b) : Runs step a b := .tail .refl h

/-- Runs compose. -/
theorem Runs.trans (h₁ : Runs step a b) (h₂ : Runs step b c) : Runs step a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ h ih => exact .tail ih h

end Runs

/-! ## The lattice operations on families of propositions, pointwise -/

section Families
open Iris BI
variable {A PROP : Type _} [BI PROP]

/-- The order on families of propositions is pointwise entailment. -/
theorem pi_le_iff_entails {f g : A → PROP} : f ≤ g ↔ ∀ a, f a ⊢ g a := .rfl

/-- The least family of propositions is `False` at every argument. -/
theorem pi_bot_apply (a : A) : (⊥ : A → PROP) a ⊣⊢ iprop(False) :=
  ⟨sExists_elim fun _ ⟨_, h, _⟩ => h.elim, false_elim⟩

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

end

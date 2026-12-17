module

public import Iris.BI
public import Iris.ProofMode.Classes

/-! # Complete lattices and their fixed points

A minimal class of complete lattices (there is no Mathlib here): a partial order with the meet
`sInf` and the join `sSup` of every set `L → Prop`. The instances are `Prop`, functions ordered
pointwise (sets, families of propositions) and every separation logic ordered by entailment. A
family has an image along a map of its index, the least family above it at the indices the map
reaches (`image_le_iff`). Knaster–Tarski in two forms: the fixed points unfold (`lfp_unfold`,
`gfp_unfold`), and a fixed point lies in every set closed under the meets, or joins, that the
operator preserves (`gfp_mem_of_sInf_closed`, `lfp_mem_of_sSup_closed`). -/

@[expose] public section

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

theorem le_refl (x : L) : x ≤ x := Std.IsPreorder.le_refl x

theorem le_trans {x y z : L} (h₁ : x ≤ y) (h₂ : y ≤ z) : x ≤ z :=
  Std.IsPreorder.le_trans x y z h₁ h₂

theorem le_antisymm {x y : L} (h₁ : x ≤ y) (h₂ : y ≤ x) : x = y :=
  Std.IsPartialOrder.le_antisymm x y h₁ h₂

theorem le_of_eq {x y : L} (h : x = y) : x ≤ y := h ▸ le_refl x

theorem ge_of_eq {x y : L} (h : x = y) : y ≤ x := h ▸ le_refl x

end Order

section Basic
variable {L : Type _} [CompleteLattice L]

/-- The least element: the join of the empty set. -/
def bot : L := sSup fun _ => False

/-- The greatest element, the meet of the empty set, written `⊤` (Iris-Lean's `Iris.Std.Top`). -/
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

theorem sup_of_le_left {x y : L} (h : y ≤ x) : x ⊔ y = x :=
  le_antisymm (sup_le (le_refl x) h) le_sup_left

theorem sup_idem (x : L) : x ⊔ x = x := sup_of_le_left (le_refl x)

theorem inf_le_left {x y : L} : x ⊓ y ≤ x := sInf_le (.inl rfl)

theorem inf_le_right {x y : L} : x ⊓ y ≤ y := sInf_le (.inr rfl)

theorem le_inf {x y z : L} (hy : x ≤ y) (hz : x ≤ z) : x ≤ y ⊓ z :=
  le_sInf fun _ h => h.elim (· ▸ hy) (· ▸ hz)

theorem inf_of_le_left {x y : L} (h : x ≤ y) : x ⊓ y = x :=
  le_antisymm inf_le_left (le_inf (le_refl x) h)

theorem inf_of_le_right {x y : L} (h : y ≤ x) : x ⊓ y = y :=
  le_antisymm inf_le_right (le_inf h (le_refl y))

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

/-- Functions into a complete lattice, ordered pointwise; sets `α → Prop` by inclusion. -/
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

theorem set_le_iff {α : Type _} {X Y : α → Prop} : X ≤ Y ↔ ∀ a, X a → Y a := .rfl

/-- The meet of a set of families, along a map of the index, is the meet of the families along the
map. -/
theorem sInf_comp {A A' L : Type _} [CompleteLattice L] (ι : A' → A) (s : (A → L) → Prop) :
    (fun a => sInf s (ι a)) = sInf fun g => ∃ f, s f ∧ (fun a => f (ι a)) = g := by
  refine le_antisymm (le_sInf ?_) fun a => le_sInf ?_
  · rintro _ ⟨f, hf, rfl⟩ a
    exact sInf_le hf (ι a)
  · rintro _ ⟨f, hf, rfl⟩
    exact sInf_le (s := fun g => ∃ f, s f ∧ (fun a => f (ι a)) = g) ⟨f, hf, rfl⟩ a

section Image
variable {A A' L : Type _} [CompleteLattice L]

/-- The image of the family `P` along the map `ι` of its index: the least family `Q` with
`P a' ≤ Q (ι a')` for every `a'` (`image_le_iff`). -/
def image (ι : A' → A) (P : A' → L) : A → L := fun a => sSup fun x => ∃ a', ι a' = a ∧ P a' = x

variable {ι : A' → A} {P : A' → L}

theorem le_image (a' : A') : P a' ≤ image ι P (ι a') := le_sSup ⟨a', rfl, rfl⟩

theorem image_le_iff {Q : A → L} : image ι P ≤ Q ↔ ∀ a', P a' ≤ Q (ι a') :=
  ⟨fun h a' => le_trans (le_image a') (h (ι a')),
    fun h _ => sSup_le fun _ ⟨a', ha, hx⟩ => ha ▸ hx ▸ h a'⟩

end Image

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

theorem lfp_ind {x : L} (h : F x ≤ x) : lfp F ≤ x := sInf_le h

theorem gfp_coind {x : L} (h : x ≤ F x) : x ≤ gfp F := le_sSup h

theorem lfp_fold (hF : Monotone F) : F (lfp F) ≤ lfp F :=
  le_sInf fun _ hx => le_trans (hF (lfp_ind hx)) hx

theorem gfp_unfold_le (hF : Monotone F) : gfp F ≤ F (gfp F) :=
  sSup_le fun _ hx => le_trans hx (hF (gfp_coind hx))

theorem lfp_unfold (hF : Monotone F) : lfp F = F (lfp F) :=
  le_antisymm (lfp_ind (hF (lfp_fold hF))) (lfp_fold hF)

theorem gfp_unfold (hF : Monotone F) : gfp F = F (gfp F) :=
  le_antisymm (gfp_unfold_le hF) (gfp_coind (hF (gfp_unfold_le hF)))

theorem lfp_ind_strong (hF : Monotone F) {x : L} (h : F (x ⊓ lfp F) ≤ x) : lfp F ≤ x :=
  le_trans (lfp_ind (x := x ⊓ lfp F)
    (le_inf h (le_trans (hF inf_le_right) (lfp_fold hF)))) inf_le_left

theorem gfp_coind_strong (hF : Monotone F) {x : L} (h : x ≤ F (x ⊔ gfp F)) : x ≤ gfp F :=
  le_trans le_sup_left (gfp_coind (x := x ⊔ gfp F)
    (sup_le h (le_trans (gfp_unfold_le hF) (hF le_sup_right))))

theorem lfp_mono (h : ∀ x, F x ≤ G x) : lfp F ≤ lfp G :=
  le_sInf fun _ hy => lfp_ind (le_trans (h _) hy)

theorem gfp_mono (h : ∀ x, F x ≤ G x) : gfp F ≤ gfp G :=
  sSup_le fun _ hx => gfp_coind (le_trans hx (h _))

theorem gfp_const (x : L) : gfp (fun _ => x) = x :=
  le_antisymm (sSup_le fun _ h => h) (gfp_coind (le_refl x))

end FixedPoints

/-! ## Knaster–Tarski: the closure form -/

section Closure
variable {L : Type _} [CompleteLattice L] {F : L → L}

theorem gfp_mem_of_sInf_closed {S : L → Prop} (hF : Monotone F)
    (hS : ∀ s : L → Prop, (∀ x, s x → S x) → S (sInf s)) (hFS : ∀ x, S x → S (F x)) :
    S (gfp F) := by
  have hc : S (sInf fun y => S y ∧ gfp F ≤ y) := hS _ fun _ h => h.1
  have hle : gfp F ≤ sInf fun y => S y ∧ gfp F ≤ y := le_sInf fun _ h => h.2
  have hpost : (sInf fun y => S y ∧ gfp F ≤ y) ≤ F (sInf fun y => S y ∧ gfp F ≤ y) :=
    sInf_le ⟨hFS _ hc, le_trans (gfp_unfold_le hF) (hF hle)⟩
  exact le_antisymm (gfp_coind hpost) hle ▸ hc

theorem lfp_mem_of_sSup_closed {S : L → Prop} (hF : Monotone F)
    (hS : ∀ s : L → Prop, (∀ x, s x → S x) → S (sSup s)) (hFS : ∀ x, S x → S (F x)) :
    S (lfp F) := by
  have hc : S (sSup fun y => S y ∧ y ≤ lfp F) := hS _ fun _ h => h.1
  have hle : (sSup fun y => S y ∧ y ≤ lfp F) ≤ lfp F := sSup_le fun _ h => h.2
  have hpre : F (sSup fun y => S y ∧ y ≤ lfp F) ≤ sSup fun y => S y ∧ y ≤ lfp F :=
    le_sSup ⟨hFS _ hc, le_trans (hF hle) (lfp_fold hF)⟩
  exact le_antisymm hle (lfp_ind hpre) ▸ hc

end Closure

/-! ## The lattice operations on families of propositions, pointwise -/

section Families
open Iris BI
variable {A PROP : Type _} [BI PROP]

theorem pi_le_iff_entails {f g : A → PROP} : f ≤ g ↔ ∀ a, f a ⊢ g a := .rfl

/-- The proof mode reads `P ≤ Q` in a separation logic as `P ⊢ Q`. -/
instance asEmpValid_le d io ioP (P Q : PROP) :
    ProofMode.AsEmpValid0 d (P ≤ Q) io PROP inferInstance ioP iprop(P -∗ Q) where
  as_emp_valid_0 := ⟨fun _ => entails_wand, fun _ => wand_entails⟩

theorem pi_bot_eq : (⊥ : A → PROP) = fun _ => iprop(False) :=
  le_antisymm (bot_le _) fun _ => false_elim

theorem pi_top_eq : (⊤ : A → PROP) = fun _ => iprop(True) :=
  le_antisymm (fun _ => true_intro) (le_top _)

theorem pi_sup_eq (f g : A → PROP) : f ⊔ g = fun a => iprop(f a ∨ g a) :=
  le_antisymm (sup_le (fun _ => or_intro_l) fun _ => or_intro_r)
    fun a => or_elim (le_sup_left (x := f) (y := g) a) (le_sup_right (x := f) (y := g) a)

theorem pi_inf_eq (f g : A → PROP) : f ⊓ g = fun a => iprop(f a ∧ g a) :=
  le_antisymm (fun a => and_intro (inf_le_left (x := f) (y := g) a)
      (inf_le_right (x := f) (y := g) a))
    (le_inf (fun _ => and_elim_l) fun _ => and_elim_r)

end Families

end Lattice
end NoStepIndex

end

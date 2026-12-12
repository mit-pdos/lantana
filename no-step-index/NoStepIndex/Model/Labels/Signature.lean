module

/-! # Signatures of names: decoders à la carte

The names of a development form one signature, a functor `U` on `Type (max u v)`, and the
decoder `dec D` reads them by one interpretation `D` (`NoStepIndex/Model/Ghost/Labels.lean`),
which a recursive block defines at each rank (`NoStepIndex/Model/Labels/Block.lean`). Both are
global: a library that fixes its own `U` and `D` cannot be used next to another one. This file
and `NoStepIndex/Model/Labels/OpenBlock.lean` make a library parametric in the ambient `U` and
`D`, in the style of "data types à la carte" (Swierstra, JFP 2008), so that the names and the
blocks of several libraries combine by a sum. This file holds the signatures and their
containment; the blocks of the libraries combine in `NoStepIndex/Model/Labels/OpenBlock.lean`.

* **Signatures.** A *signature* is a functor `V : Type w → Type w`; at rank `r` its names
  carry data of type `Carrier B GF r` (the raw predicates of rank `r` of the *ambient* signature
  `U`). Signatures combine by a sum, `LabelSum V W X = V X ⊕ W X`, with the empty signature
  `LabelEmpty` as its unit.
* **Containment.** `LabelIn V U` says that the signature `V` is contained in the ambient signature
  `U`: an injection `V X → U X`, uniform in the data type `X`. Instance search finds it in any
  tree of sums: every signature is contained in itself (`LabelIn.refl`), and a signature contained
  in one summand is contained in the sum (`LabelIn.left`, `LabelIn.right`); the empty signature is
  contained everywhere (`LabelIn.ofEmpty`). So `LabelIn V₂ (LabelSum V₁ (LabelSum V₂ V₃))` is found,
  and so is containment in a left-nested sum. (The usual arrangement of "à la carte" recurses on
  the right only; here both summands are searched, by backtracking. A signature that occurs twice
  in a sum is found at one of its occurrences.) -/

@[expose] public noncomputable section

namespace NoStepIndex

universe u

/-! ## Signatures and containment -/

/-- The sum of two signatures: a name of `LabelSum V W` is a name of `V` or a name of `W`,
carrying data of the same type. -/
def LabelSum (V W : Type u → Type u) : Type u → Type u := fun X => V X ⊕ W X

/-- The empty signature: no names. -/
def LabelEmpty : Type u → Type u := fun _ => PEmpty.{u + 1}

/-- The signature `V` is contained in the ambient signature `U`: an injection of the names of `V`
into the names of `U`, uniform in the type of the data the names carry. -/
class LabelIn (V U : Type u → Type u) where
  /-- The injection of the names of `V` into the names of `U`. -/
  inj : {X : Type u} → V X → U X
  /-- The injection is injective. -/
  inj_injective : ∀ {X : Type u}, Function.Injective (@inj X)

namespace LabelIn

variable {V W W' U : Type u → Type u}

/-- Every signature is contained in itself. -/
instance refl (V : Type u → Type u) : LabelIn V V where
  inj v := v
  inj_injective h := h

/-- A signature contained in the left summand is contained in the sum. -/
instance left [h : LabelIn V W] : LabelIn V (LabelSum W W') where
  inj v := Sum.inl (h.inj v)
  inj_injective e := h.inj_injective (Sum.inl.inj e)

/-- A signature contained in the right summand is contained in the sum. -/
instance right [h : LabelIn V W'] : LabelIn V (LabelSum W W') where
  inj v := Sum.inr (h.inj v)
  inj_injective e := h.inj_injective (Sum.inr.inj e)

/-- The empty signature is contained in every signature. -/
instance (priority := low) ofEmpty (U : Type u → Type u) : LabelIn LabelEmpty U where
  inj v := PEmpty.elim v
  inj_injective {_} v := PEmpty.elim v

/-- Containment is transitive. (Not an instance: instance search finds containment by the shape
of the ambient sum.) -/
@[instance_reducible] def trans (h₁ : LabelIn V W) (h₂ : LabelIn W U) : LabelIn V U where
  inj v := h₂.inj (h₁.inj v)
  inj_injective e := h₁.inj_injective (h₂.inj_injective e)

/-- The injection of the left summand into a sum. -/
abbrev inl (V W : Type u → Type u) : LabelIn V (LabelSum V W) := @left V V W (refl V)

/-- The injection of the right summand into a sum. -/
abbrev inr (V W : Type u → Type u) : LabelIn W (LabelSum V W) := @right W V W (refl W)

end LabelIn

end NoStepIndex

end

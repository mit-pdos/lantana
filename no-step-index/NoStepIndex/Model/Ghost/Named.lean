module

public import NoStepIndex.Model.Ghost.Names
public import NoStepIndex.Model.Ghost.In

/-! # Ghost state with names

`GNamed F` is the constructor of finite maps from ghost names to elements of `F` (Iris-Lean's
`GenMap`). `own r γ a` owns the element `a` of `F` under the name `γ`, at rank `r`. A fresh name
is allocated for any valid element (`own_alloc`, from `GenMap.alloc_updV` of
`NoStepIndex/Model/Ghost/Names.lean`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred
open ORA (core pcore unit)

universe w u v

/-- Ghost state with names: finite maps from names to elements of `F`. -/
abbrev GNamed (F : Type w → Type w) (X : Type w) : Type w := GenMap (F X)

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {F : Type (max u v) → Type (max u v)} [∀ X, CMRA (F X)]
  [GhostIn (GNamed F) GF]

/-- Ownership of the element `a` of `F` under the ghost name `γ`, at rank `r`. -/
def own (r : I) (γ : GName) (a : F (Carrier B GF r)) : IProp I B GF :=
  ownIn (F := GNamed F) r (GenMap.singleton γ a)

variable {r s t : I} {γ : GName} {a a' : F (Carrier B GF r)}

theorem own_op : (own r γ (a • a') : IProp I B GF) ⊣⊢ own r γ a ∗ own r γ a' := by
  unfold own
  rw [← GenMap.singleton_map_op]
  exact ownIn_op

theorem own_valid : (own r γ a : IProp I B GF) ⊢ ⌜✓ a⌝ :=
  ownIn_valid.trans (pure_mono GenMap.singleton_valid_iff.1)

/-- A fresh name for any valid element. -/
theorem own_alloc (ha : ✓ a) : ⊢ (|==> ∃ γ, own r γ a : IProp I B GF) := by
  refine (ownIn_unit (F := GNamed F) r).trans ?_
  refine (ownIn_updV (GenMap.alloc_updV ha)).trans (BIUpdate.mono ?_)
  refine exists_elim fun m => pure_elim_left fun ⟨γ, e⟩ => ?_
  subst e
  exact exists_intro_trans γ .rfl

/-- An update of the element of a name. -/
theorem own_update (h : a ~~> a') : (own r γ a : IProp I B GF) ⊢ |==> own r γ a' :=
  ownIn_updV_eq (F := GNamed F) (GenMap.singleton_updV h)

instance own_persistent [CoreId a] : Persistent (own r γ a : IProp I B GF) :=
  inferInstanceAs (Persistent (ownIn (F := GNamed F) r (GenMap.singleton γ a)))

/-- Named ghost state of rank `s` fits at every rank above `s`. -/
theorem fits_own (hs : s < r) (γ : GName) (a : F (Carrier B GF s)) :
    Fits r (own s γ a : IProp I B GF) :=
  fits_ownIn hs _

/-- Named ghost state of rank `r` does not fit at `r`. -/
theorem not_fits_own (ha : ✓ a) : ¬Fits r (own r γ a : IProp I B GF) :=
  not_fits_ownIn (F := GNamed F) (GenMap.singleton_valid_iff.2 ha)
    (GenMap.not_singleton_ord_unit γ a)

/-- Named ghost state of rank `s` is observed first at its successor. -/
instance HasRank.own (s : I) (γ : GName) (a : F (Carrier B GF s))
    [e : RankEq (Rank.succ s) t] : HasRank (own s γ a : IProp I B GF) t :=
  HasRank.ownIn (F := GNamed F) s _

end

end NoStepIndex

end

end

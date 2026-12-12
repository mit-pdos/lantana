module

public import NoStepIndex.Model.Tokens.TokensTower

/-! # No table of propositions is universal

A static library indexes its instances by first-order data: a token `tok γ x` names an instance
by a key `x : H`, and what the instance is specified with (the resource of a lock, the
specification of a closure) is the entry `Res x` of a table `Res : H → IProp` fixed by the
development (`Examples/ProgramLogic/Static/LockStatic.lean`, `Examples/ProgramLogic/Tokens/Closures.lean`). This file shows
that the table cannot be dispensed with by choosing it large enough: **no table contains every
proposition**, not even every proposition of rank zero.

The argument is Cantor's. For a table `Res` let

    diagProp Res  :=  ∃ x, ⌜¬ (tok 0 x ⊢ Res x)⌝ ∗ tok 0 x

"some key whose token does not entail its own entry is registered". It is a proposition of rank
zero (`hasRank_diagProp`), and it is equivalent to no entry of the table
(`not_entry_diagProp`): were it `Res x₀`, the token of `x₀` would entail its entry exactly when
it does not. The one fact about the model that the argument uses is that a token entails the
registration of its own key only: from `tok 0 x₀ ⊢ ∃ x, ⌜φ x⌝ ∗ tok 0 x` follows `φ x₀`
(`pure_of_tok_entails`, by the authority of a registry that holds `x₀` alone and the soundness
of the basic update).

So the propositions that index the instances of a static library are those of a table chosen
by the development, and a proposition outside every table can be attached to an instance only
through a parameter of the judgment (the interface of one instance, fixed when the program is
linked). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred

universe u v

variable {I : Type u} [Rank I] {Loc Val H : Type v} {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- The diagonal proposition of a table: some key whose token does not entail its own entry is
registered (in the registry `0`). -/
def diagProp (Res : H → IProp I (HeapCam Loc Val × RegCam H) GF) :
    IProp I (HeapCam Loc Val × RegCam H) GF :=
  iprop(∃ x, ⌜¬ (tok 0 x ⊢ Res x)⌝ ∗ tok 0 x)

/-- The diagonal proposition has rank zero: it fits at every rank. -/
instance hasRank_diagProp (Res : H → IProp I (HeapCam Loc Val × RegCam H) GF) :
    HasRank (diagProp Res) Rank.zero := by
  unfold diagProp
  infer_instance

/-- A token entails the registration of its own key only: if the token of `x₀` entails that some
key that satisfies `φ` is registered, then `x₀` satisfies `φ`. (Take the registry `0` with the
authority of the one key `x₀`: a registered key is `x₀`. The basic update is sound.) -/
theorem pure_of_tok_entails {φ : H → Prop} {x₀ : H}
    (h : (tok 0 x₀ : IProp I (HeapCam Loc Val × RegCam H) GF) ⊢ iprop(∃ x, ⌜φ x⌝ ∗ tok 0 x)) :
    φ x₀ := by
  have key : (tokFree [] : IProp I (HeapCam Loc Val × RegCam H) GF) ⊢ |==> ⌜φ x₀⌝ := by
    iintro Hfree
    icases TokenG.tokFree_take (γ := 0) (γs := []) (by simp) $$ Hfree with ⟨-, Hauth⟩
    imod TokenG.tokAuth_alloc x₀ $$ Hauth with ⟨Hauth, #Htok⟩
    icases h $$ Htok with ⟨%x, %hx, Htok'⟩
    icases TokenG.tokAuth_tok $$ [Hauth Htok'] with %hm
    · isplitl [Hauth]
      · iexact Hauth
      · iexact Htok'
    imodintro
    ipureintro
    obtain rfl : x = x₀ := by simpa using hm
    exact hx
  have hv : ✓ (World.base ((unit, RegCam.free []) : HeapCam Loc Val × RegCam H) :
      World I (HeapCam Loc Val × RegCam H) GF) :=
    World.base_valid_iff.2 ⟨unit_valid, RegCam.free_valid []⟩
  obtain ⟨_, hP⟩ := key _ ⟨hv, ord_refl _⟩
  obtain ⟨y, _, hy⟩ := hP unit (by rw [unit_right_id]; exact hv)
  exact hy.1

/-- **No table is universal.** The diagonal proposition of a table is equivalent to none of its
entries. -/
theorem not_entry_diagProp (Res : H → IProp I (HeapCam Loc Val × RegCam H) GF) (x₀ : H) :
    ¬ (Res x₀ ⊣⊢ diagProp Res) := by
  intro h
  by_cases hA : (tok 0 x₀ : IProp I (HeapCam Loc Val × RegCam H) GF) ⊢ Res x₀
  · exact pure_of_tok_entails (φ := fun x => ¬ (tok 0 x ⊢ Res x)) (hA.trans h.1) hA
  · refine hA (Entails.trans ?_ h.2)
    unfold diagProp
    iintro #Htok
    iexists x₀
    isplitr
    · ipureintro; exact hA
    · iexact Htok

/-- No table contains every proposition, not even every proposition of rank zero: for every
table there is a proposition of rank zero that is equivalent to none of its entries. -/
theorem exists_not_entry (Res : H → IProp I (HeapCam Loc Val × RegCam H) GF) :
    ∃ P : IProp I (HeapCam Loc Val × RegCam H) GF, HasRank P Rank.zero ∧ ∀ x, ¬ (Res x ⊣⊢ P) :=
  ⟨diagProp Res, inferInstance, not_entry_diagProp Res⟩

end NoStepIndex

end

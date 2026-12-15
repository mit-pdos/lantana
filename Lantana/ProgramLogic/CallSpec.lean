/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Language
public import Lantana.Prelude.Ids
public import Iris.BI
public import Iris.ProofMode
public import Iris.Std.CoPset
public import NoStepIndex.Model.Order.Lattice

/-! # Call specifications

`lwp.CallSpec_gen Expr Val PROP` specifies the operations that a thread calls without implementing
them: `C.spec W i E e Q` says that thread `i` calls `e` at the mask `E` and continues at the
returned values with `Q`, the family `W` giving the weakest preconditions it mentions. Its laws
(`mono`, `wand`, `not_value`, `mask_mono`) make the step of `lWP` compatible with its closure
against every specification. Specifications are ordered (`≤`, `∅`, `∪`, `Sub`); `triples` and
`family` build them; `C.call W` is a call under an evaluation context (`call_bind`). -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (ToVal toVal Language EvContext EvContextOps)
open Iris.ProgramLogic.EvContext (fill)

namespace lwp.Internal

/-- The arguments of `lWP`, uncurried. -/
abbrev Args {Expr Val : Type} {PROP : Type _} := ThreadId × CoPset × Expr × (Val → PROP)

end lwp.Internal

namespace lwp

/-- Coinduction hypotheses: families of propositions on the arguments of `lWP`. -/
abbrev Hyp_gen (Expr Val : Type) (PROP : Type _) :=
  Internal.Args (Expr := Expr) (Val := Val) (PROP := PROP) → PROP

/-- A call specification: `spec W i E e Q` says that thread `i` calls `e` at the mask `E`, that
the precondition of the call holds, and that it continues at the returned values with `Q`; the
family `W` gives the weakest preconditions that it mentions (callbacks). -/
structure CallSpec_gen (Expr Val : Type) (PROP : Type _) [BI PROP] [ToVal Expr Val] where
  /-- The specification. -/
  spec : Hyp_gen Expr Val PROP → ThreadId → CoPset → Expr → (Val → PROP) → PROP
  /-- A specification is monotone in the family of weakest preconditions. -/
  mono : ∀ ⦃W W' : Hyp_gen Expr Val PROP⦄, (∀ a, W a ⊢ W' a) →
    ∀ i E e Q, spec W i E e Q ⊢ spec W' i E e Q
  /-- The continuation of a call may be weakened by a wand. -/
  wand : ∀ W i E e (Q Q' : Val → PROP), spec W i E e Q ∗ (∀ v, Q v -∗ Q' v) ⊢ spec W i E e Q'
  /-- A call is not a value. -/
  not_value : ∀ W i E e Q, spec W i E e Q ⊢ ⌜toVal e = none⌝
  /-- A call at a mask is a call at any larger mask. -/
  mask_mono : ∀ W i E E' e Q, E ⊆ E' → spec W i E e Q ⊢ spec W i E' e Q

namespace CallSpec_gen

section order

variable {Expr Val : Type} {PROP : Type _} [BI PROP] [ToVal Expr Val]

/-- The specification with no call. A program verified against it is closed. -/
instance : EmptyCollection (CallSpec_gen Expr Val PROP) :=
  ⟨{ spec := fun _ _ _ _ _ => iprop(False)
     mono := fun _ _ _ _ _ _ _ => .rfl
     wand := fun _ _ _ _ _ _ => wand_elim false_elim
     not_value := fun _ _ _ _ _ => false_elim
     mask_mono := fun _ _ _ _ _ _ _ => .rfl }⟩

/-- The union of two specifications: the calls of both. -/
instance : Union (CallSpec_gen Expr Val PROP) :=
  ⟨fun C C' =>
    { spec W i E e Q := iprop(C.spec W i E e Q ∨ C'.spec W i E e Q)
      mono _ _ hW i E e Q := or_mono (C.mono hW i E e Q) (C'.mono hW i E e Q)
      wand W i E e Q Q' :=
        sep_or_right.1.trans (or_mono (C.wand W i E e Q Q') (C'.wand W i E e Q Q'))
      not_value W i E e Q := or_elim (C.not_value W i E e Q) (C'.not_value W i E e Q)
      mask_mono W i E E' e Q hE :=
        or_mono (C.mask_mono W i E E' e Q hE) (C'.mask_mono W i E E' e Q hE) }⟩

/-- `C ≤ C'`: every call of `C` is one of `C'`. -/
instance : LE (CallSpec_gen Expr Val PROP) :=
  ⟨fun C C' => ∀ W i E e Q, C.spec W i E e Q ⊢ C'.spec W i E e Q⟩

variable {C C' C₁ C₂ J : CallSpec_gen Expr Val PROP}

theorem le_refl (C : CallSpec_gen Expr Val PROP) : C ≤ C :=
  fun _ _ _ _ _ => .rfl

theorem le_trans (h : C ≤ C') (h' : C' ≤ J) : C ≤ J :=
  fun W i E e Q => (h W i E e Q).trans (h' W i E e Q)

theorem empty_le (C : CallSpec_gen Expr Val PROP) : ∅ ≤ C :=
  fun _ _ _ _ _ => false_elim

theorem le_union_left : C ≤ C ∪ C' :=
  fun _ _ _ _ _ => or_intro_l

theorem le_union_right : C' ≤ C ∪ C' :=
  fun _ _ _ _ _ => or_intro_r

theorem union_le (h : C ≤ J) (h' : C' ≤ J) : C ∪ C' ≤ J :=
  fun W i E e Q => or_elim (h W i E e Q) (h' W i E e Q)

theorem union_mono (h₁ : C₁ ≤ C) (h₂ : C₂ ≤ C') : C₁ ∪ C₂ ≤ C ∪ C' :=
  union_le (le_trans h₁ le_union_left) (le_trans h₂ le_union_right)

/-- `C` is contained in `J`, found by instance search in a tree of unions: reflexivity, either
side of a union, a union of contained specifications, and the empty specification. -/
class Sub (C J : CallSpec_gen Expr Val PROP) : Prop where
  /-- The containment. -/
  le : C ≤ J

namespace Sub

instance refl (C : CallSpec_gen Expr Val PROP) : Sub C C := ⟨le_refl C⟩

instance left [h : Sub C C₁] : Sub C (C₁ ∪ C₂) := ⟨le_trans h.le le_union_left⟩

instance right [h : Sub C C₂] : Sub C (C₁ ∪ C₂) := ⟨le_trans h.le le_union_right⟩

instance union [h₁ : Sub C₁ J] [h₂ : Sub C₂ J] : Sub (C₁ ∪ C₂) J := ⟨union_le h₁.le h₂.le⟩

instance (priority := low) ofEmpty (C : CallSpec_gen Expr Val PROP) : Sub ∅ C := ⟨empty_le C⟩

end Sub

theorem mono_post (C : CallSpec_gen Expr Val PROP) {W : Hyp_gen Expr Val PROP} {i : ThreadId}
    {E : CoPset} {e : Expr} {Q Q' : Val → PROP} (h : ∀ v, Q v ⊢ Q' v) :
    C.spec W i E e Q ⊢ C.spec W i E e Q' :=
  (sep_emp.2.trans (sep_mono_right
    (forall_intro fun v => wand_intro (emp_sep.1.trans (h v))))).trans (C.wand W i E e Q Q')

/-! ## Specifications given by triples -/

/-- The specification given by triples: for an index `a`, thread `i` calls `call a`, which is not a
value, at a mask that contains `M a`, from the precondition `pre W a i`, and continues at the values
that satisfy `post a i`. The precondition may read the family `W`, monotonically (`hpre`, by
reflexivity when it does not). An `abbrev`, so that the proof mode sees through `spec`. -/
abbrev triples {A : Type _} (pre : Hyp_gen Expr Val PROP → A → ThreadId → PROP) (call : A → Expr)
    (M : A → CoPset) (post : A → ThreadId → Val → PROP)
    (hpre : ∀ ⦃W W' : Hyp_gen Expr Val PROP⦄, (∀ a, W a ⊢ W' a) → ∀ a i, pre W a i ⊢ pre W' a i :=
      by intros; exact .rfl) :
    CallSpec_gen Expr Val PROP where
  spec W i E e' Q := iprop(∃ a, pre W a i ∗ ⌜call a = e' ∧ M a ⊆ E ∧ toVal e' = none⌝ ∗
    ∀ v, post a i v -∗ Q v)
  mono _ _ hW _ _ _ _ := exists_mono fun a => sep_mono_left (hpre hW a _)
  wand _ _ _ _ _ _ := by
    iintro ⟨⟨%a, Hpre, Hh, Hpost⟩, HQ⟩
    iexists a
    isplitl [Hpre]
    · iexact Hpre
    isplitl [Hh]
    · iexact Hh
    · iintro %v Hv
      iapply HQ
      iapply Hpost
      iexact Hv
  not_value _ _ _ _ _ := exists_elim fun _ =>
    sep_elim_right.trans (sep_elim_left.trans (pure_mono fun h => h.2.2))
  mask_mono _ _ _ _ _ _ hE := exists_mono fun _ => sep_mono_right (sep_mono_left
    (pure_mono fun h => ⟨h.1, Iris.Std.LawfulSet.subset_trans h.2.1 hE, h.2.2⟩))

/-! ## Families over tokens -/

section family

variable {H : Type _}

/-- The specification of a family over tokens: a call of `C h` for an instance `h` whose token
`tok h` is given. The instances are first-order data. -/
def family (tok : H → PROP) (C : H → CallSpec_gen Expr Val PROP) : CallSpec_gen Expr Val PROP where
  spec W i E e Q := iprop(∃ h, tok h ∗ (C h).spec W i E e Q)
  mono _ _ hW i E e Q := exists_mono fun h => sep_mono_right ((C h).mono hW i E e Q)
  wand W i E e Q Q' := sep_exists_right.1.trans <| exists_mono fun h =>
    sep_assoc.1.trans (sep_mono_right ((C h).wand W i E e Q Q'))
  not_value W i E e Q := exists_elim fun h =>
    (sep_mono_right ((C h).not_value W i E e Q)).trans sep_elim_right
  mask_mono W i E E' e Q hE :=
    exists_mono fun h => sep_mono_right ((C h).mask_mono W i E E' e Q hE)

theorem family_mono {tok tok' : H → PROP} {C : H → CallSpec_gen Expr Val PROP}
    (h : ∀ x, tok x ⊢ tok' x) : family tok C ≤ family tok' C :=
  fun _ _ _ _ _ => exists_mono fun x => sep_mono_left (h x)

/-- A call of the instance `h`, with its token, is a call of the family. -/
theorem family_intro {tok : H → PROP} {C : H → CallSpec_gen Expr Val PROP} (h : H)
    {W : Hyp_gen Expr Val PROP} {i : ThreadId} {E : CoPset} {e : Expr} {Q : Val → PROP} :
    tok h ∗ (C h).spec W i E e Q ⊢ (family tok C).spec W i E e Q :=
  exists_intro (Ψ := fun h => iprop(tok h ∗ (C h).spec W i E e Q)) h

/-- The family is contained in a specification that contains every instance under its token. -/
theorem family_le {tok : H → PROP} {C : H → CallSpec_gen Expr Val PROP}
    (h : ∀ x W i E e Q, tok x ∗ (C x).spec W i E e Q ⊢ J.spec W i E e Q) : family tok C ≤ J :=
  fun W i E e Q => exists_elim fun x => h x W i E e Q

end family

end order

/-! ## Calls -/

section call

variable {Expr State Event Val Ectx : Type} {PROP : Type _} [BI PROP]
  [Language Expr State Event Val] [EvContext Expr Ectx]

/-- A call of `C`: the configuration is a call in an evaluation context, which continues with the
returned value in that context, in the family `W`. -/
def call (C : CallSpec_gen Expr Val PROP) (W : Hyp_gen Expr Val PROP) : Hyp_gen Expr Val PROP
  | (i, E, e, Φ) => iprop(∃ (K : Ectx) (e' : Expr),
      ⌜Language.Context (fill (Expr := Expr) K) ∧ e = fill K e'⌝ ∗
        C.spec W i E e' (fun v => W (i, E, fill K ((v : Val) : Expr), Φ)))

variable {C C' : CallSpec_gen Expr Val PROP} {W W' : Hyp_gen Expr Val PROP} {i : ThreadId}
  {E E' : CoPset} {e : Expr} {Φ Ψ : Val → PROP}

theorem call_eq :
    C.call W (i, E, e, Φ) = iprop(∃ (K : Ectx) (e' : Expr),
      ⌜Language.Context (fill (Expr := Expr) K) ∧ e = fill K e'⌝ ∗
        C.spec W i E e' (fun v => W (i, E, fill K ((v : Val) : Expr), Φ))) :=
  rfl

theorem call_mono (h : ∀ a, W a ⊢ W' a) (a : Internal.Args) : C.call W a ⊢ C.call W' a := by
  obtain ⟨i, E, e, Φ⟩ := a
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right
    ((C.mono h _ _ _ _).trans (C.mono_post fun _ => h _))

theorem call_monotone (C : CallSpec_gen Expr Val PROP) : Lattice.Monotone (C.call (Ectx := Ectx)) :=
  fun _ _ h => Lattice.pi_le_iff_entails.2 (call_mono (Lattice.pi_le_iff_entails.1 h))

theorem call_le (h : C ≤ C') (a : Internal.Args) : C.call W a ⊢ C'.call (Ectx := Ectx) W a := by
  obtain ⟨i, E, e, Φ⟩ := a
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right (h _ _ _ _ _)

theorem empty_call [BIAffine PROP] (a : Internal.Args) :
    (∅ : CallSpec_gen Expr Val PROP).call (Ectx := Ectx) W a ⊢ False := by
  obtain ⟨i, E, e, Φ⟩ := a
  exact exists_elim fun _ => exists_elim fun _ => sep_elim_right

theorem union_call [BIAffine PROP] (a : Internal.Args) :
    (C ∪ C').call (Ectx := Ectx) W a ⊣⊢ iprop(C.call W a ∨ C'.call W a) := by
  obtain ⟨i, E, e, Φ⟩ := a
  refine ⟨?_, or_elim (call_le le_union_left _) (call_le le_union_right _)⟩
  rw [call_eq, call_eq, call_eq]
  refine exists_elim fun K => exists_elim fun e' => sep_or_left.1.trans (or_mono ?_ ?_) <;>
  · iintro H
    iexists K, e'
    iexact H

/-- A call in the empty context. -/
theorem call_intro [BIAffine PROP] :
    C.spec W i E e (fun v => W (i, E, ((v : Val) : Expr), Φ)) ⊢
      C.call (Ectx := Ectx) W (i, E, e, Φ) := by
  rw [call_eq]
  have hW : (fun v : Val => W (i, E, fill (EvContextOps.empty : Ectx) ((v : Val) : Expr), Φ)) =
      fun v => W (i, E, ((v : Val) : Expr), Φ) :=
    funext fun v => by rw [EvContext.fill_empty]
  iintro H
  iexists EvContextOps.empty, e
  isplitr
  · ipureintro
    exact ⟨Language.Context.fillEmpty, (EvContext.fill_empty e).symm⟩
  · rw [hW]
    iexact H

theorem call_not_value [BIAffine PROP] (he : toVal e ≠ none) :
    C.call (Ectx := Ectx) W (i, E, e, Φ) ⊢ False := by
  rw [call_eq]
  iintro ⟨%K, %e', %h, H⟩
  obtain ⟨hK, rfl⟩ := h
  icases C.not_value _ _ _ _ _ $$ H with %hnv
  exact absurd (hK.toVal_eq_none_fill hnv) he

/-- A call under an evaluation context `K`, at a larger mask, with a frame `F`, into a larger
family (`hmono`), when each continuation with the frame is carried to the continuation in the
context (`hW`). -/
theorem call_bind [BIAffine PROP] (K : Ectx) [hK : Language.Context (fill (Expr := Expr) K)]
    {F : PROP}
    (hE : E' ⊆ E) (hW : ∀ e₂, W (i, E', e₂, Ψ) ∗ F ⊢ W' (i, E, fill K e₂, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    C.call W (i, E', e, Ψ) ∗ F ⊢ C.call W' (i, E, fill K e, Φ) := by
  rw [call_eq, call_eq]
  iintro ⟨⟨%K₁, %e₁, %h, H⟩, HF⟩
  obtain ⟨hK₁, rfl⟩ := h
  iexists EvContextOps.comp K K₁, e₁
  isplitr
  · ipureintro
    exact ⟨Language.Context.fillComp K K₁, (EvContext.fill_comp K K₁ e₁)⟩
  iapply C.wand
  isplitl [H]
  · iapply C.mono hmono
    iapply C.mask_mono _ _ _ _ _ _ hE
    iexact H
  · iintro %v Hv
    rw [← EvContext.fill_comp]
    iapply hW
    isplitl [Hv]
    · iexact Hv
    · iexact HF

end call

end CallSpec_gen

end lwp

end Lantana

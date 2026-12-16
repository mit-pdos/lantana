module

public import NoStepIndex.ProgramLogic.Judgment.Core

/-! # Call specifications

A call specification (`CallSpec`) specifies the operations that a program uses without implementing
them, in the usual form of a specification of calls; it may mention weakest preconditions
(callbacks) through a family `W`. A step of the weakest precondition
(`ProgramLogic/Judgment/Judgment.lean`) is a step of the program or a call of its call specification
(`CallSpec.call`): a call in an evaluation context, which continues at the returned value in that
context. Call specifications are ordered by inclusion of their calls, with a least one `∅` and
unions; a family over tokens (`CallSpec.family`) is the form of the licence of a knowledge
(`Claims.runSpec`). The rule of a call is in `ProgramLogic/Judgment/Call.lean`. See
`docs/consistent-knowledge.md` §2.2. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open ToVal (ofVal)

/-! ## Call specifications -/

/-- A call specification: `spec W E e Q` says that `e` is a call of an operation at the mask `E`,
that its precondition holds, and that it returns values that satisfy `Q`. The family `W` gives the
weakest preconditions that it mentions (a callback is `W` at the configuration of the callback). -/
structure CallSpec (PROP : Type _) [BI PROP] (Nm Expr Val : Type _)
    {State Obs : Type _} [Language Expr State Obs Val] where
  /-- The specification. -/
  spec : (NSet Nm × Expr × (Val → PROP) → PROP) → NSet Nm → Expr → (Val → PROP) → PROP
  /-- A call specification is monotone in the family of weakest preconditions. -/
  mono : ∀ ⦃W W' : NSet Nm × Expr × (Val → PROP) → PROP⦄, (∀ a, W a ⊢ W' a) →
    ∀ E e Q, spec W E e Q ⊢ spec W' E e Q
  /-- The postcondition of a call may be weakened by a wand. -/
  wand : ∀ W E e (Q Q' : Val → PROP), spec W E e Q ∗ (∀ v, Q v -∗ Q' v) ⊢ spec W E e Q'
  /-- A call is not a value. -/
  not_value : ∀ W E e Q, spec W E e Q ⊢ ⌜toVal e = none⌝
  /-- A call at a mask is a call at any larger mask. -/
  mask_mono : ∀ W E E' e Q, NSet.Subset E E' → spec W E e Q ⊢ spec W E' e Q

namespace CallSpec

variable {PROP : Type _} [BI PROP] {Nm Expr State Obs Val : Type _} [Language Expr State Obs Val]

/-- The call specification with no call. A program verified against it is closed. -/
instance : EmptyCollection (CallSpec PROP Nm Expr Val) :=
  ⟨{ spec := fun _ _ _ _ => iprop(False)
     mono := fun _ _ _ _ _ _ => .rfl
     wand := fun _ _ _ _ _ => wand_elim false_elim
     not_value := fun _ _ _ _ => false_elim
     mask_mono := fun _ _ _ _ _ _ => .rfl }⟩

/-- The union of two call specifications: the calls of both. A program that uses two components
is verified against the union of their specifications. -/
instance : Union (CallSpec PROP Nm Expr Val) :=
  ⟨fun C C' =>
    { spec W E e Q := iprop(C.spec W E e Q ∨ C'.spec W E e Q)
      mono _ _ hW E e Q := or_mono (C.mono hW E e Q) (C'.mono hW E e Q)
      wand W E e Q Q' := sep_or_right.1.trans (or_mono (C.wand W E e Q Q') (C'.wand W E e Q Q'))
      not_value W E e Q := or_elim (C.not_value W E e Q) (C'.not_value W E e Q)
      mask_mono W E E' e Q hE := or_mono (C.mask_mono W E E' e Q hE) (C'.mask_mono W E E' e Q hE) }⟩

/-- The order on call specifications: `C ≤ C'` when every call of `C` is one of `C'`. -/
instance : LE (CallSpec PROP Nm Expr Val) :=
  ⟨fun C C' => ∀ W E e Q, C.spec W E e Q ⊢ C'.spec W E e Q⟩

section order

variable {C C' J : CallSpec PROP Nm Expr Val}

theorem le_refl (C : CallSpec PROP Nm Expr Val) : C ≤ C :=
  fun _ _ _ _ => .rfl

theorem le_trans (h : C ≤ C') (h' : C' ≤ J) : C ≤ J :=
  fun W E e Q => (h W E e Q).trans (h' W E e Q)

theorem empty_le (C : CallSpec PROP Nm Expr Val) : ∅ ≤ C :=
  fun _ _ _ _ => false_elim

theorem le_union_left : C ≤ C ∪ C' :=
  fun _ _ _ _ => or_intro_l

theorem le_union_right : C' ≤ C ∪ C' :=
  fun _ _ _ _ => or_intro_r

theorem union_le (h : C ≤ J) (h' : C' ≤ J) : C ∪ C' ≤ J :=
  fun W E e Q => or_elim (h W E e Q) (h' W E e Q)

end order

theorem mono_post (C : CallSpec PROP Nm Expr Val)
    {W : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {Q Q' : Val → PROP}
    (h : ∀ v, Q v ⊢ Q' v) : C.spec W E e Q ⊢ C.spec W E e Q' :=
  (sep_emp.2.trans (sep_mono_right
    (forall_intro fun v => wand_intro (emp_sep.1.trans (h v))))).trans (C.wand W E e Q Q')

/-! ## Call specifications given by triples -/

/-- The call specification given by a family of triples: for an index `a`, a call of `e a`, which
is not a value, at a mask that contains `M a`, from the precondition `P a`, returns values that
satisfy `Φ a`. An `abbrev`, so that the proof mode sees through `spec`. -/
abbrev triples {A : Type _} (P : A → PROP) (e : A → Expr) (M : A → NSet Nm) (Φ : A → Val → PROP) :
    CallSpec PROP Nm Expr Val where
  spec _ E e' Q := iprop(∃ a, P a ∗ ⌜e a = e' ∧ NSet.Subset (M a) E ∧ toVal e' = none⌝ ∗
    ∀ v, Φ a v -∗ Q v)
  mono _ _ _ _ _ _ := .rfl
  wand _ _ _ _ _ := by
    iintro ⟨⟨%a, HP, Hh, HΦ⟩, HQ⟩
    iexists a
    isplitl [HP]
    · iexact HP
    isplitl [Hh]
    · iexact Hh
    · iintro %v Hv
      iapply HQ
      iapply HΦ
      iexact Hv
  not_value _ _ _ _ := exists_elim fun _ =>
    sep_elim_right.trans (sep_elim_left.trans (pure_mono fun h => h.2.2))
  mask_mono _ _ _ _ _ hE := exists_mono fun _ =>
    sep_mono_right (sep_mono_left (pure_mono fun h => ⟨h.1, h.2.1.trans hE, h.2.2⟩))

/-! ## Calls -/

/-- A call of `C`: the configuration is a call in an evaluation context, which continues with the
returned value in that context, in the family `W`. -/
def call (C : CallSpec PROP Nm Expr Val) (W : NSet Nm × Expr × (Val → PROP) → PROP) :
    NSet Nm × Expr × (Val → PROP) → PROP
  | (E, e, Φ) => iprop(∃ (ctx : Expr → Expr) (e' : Expr), ⌜Context ctx ∧ e = ctx e'⌝ ∗
      C.spec W E e' (fun v => W (E, ctx (ofVal v), Φ)))

section call

variable {C : CallSpec PROP Nm Expr Val} {W : NSet Nm × Expr × (Val → PROP) → PROP}
  {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

theorem call_eq :
    C.call W (E, e, Φ) = iprop(∃ (ctx : Expr → Expr) (e' : Expr), ⌜Context ctx ∧ e = ctx e'⌝ ∗
      C.spec W E e' (fun v => W (E, ctx (ofVal v), Φ))) :=
  rfl

theorem call_monotone (C : CallSpec PROP Nm Expr Val) : Lattice.Monotone C.call := by
  rintro W W' h ⟨E, e, Φ⟩
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right
    ((C.mono h _ _ _).trans (C.mono_post fun _ => h _))

theorem call_le {C' : CallSpec PROP Nm Expr Val} (h : C ≤ C')
    (a : NSet Nm × Expr × (Val → PROP)) : C.call W a ⊢ C'.call W a := by
  obtain ⟨E, e, Φ⟩ := a
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right (h _ _ _ _)

theorem empty_call (a : NSet Nm × Expr × (Val → PROP)) :
    (∅ : CallSpec PROP Nm Expr Val).call W a ⊢ False := by
  obtain ⟨E, e, Φ⟩ := a
  exact exists_elim fun _ => exists_elim fun _ => sep_comm.1.trans (wand_elim false_elim)

theorem union_call {C' : CallSpec PROP Nm Expr Val} (a : NSet Nm × Expr × (Val → PROP)) :
    (C ∪ C').call W a ⊣⊢ iprop(C.call W a ∨ C'.call W a) := by
  obtain ⟨E, e, Φ⟩ := a
  refine ⟨?_, or_elim (call_le le_union_left _) (call_le le_union_right _)⟩
  rw [call_eq, call_eq, call_eq]
  refine exists_elim fun ctx => exists_elim fun e' => sep_or_left.1.trans (or_mono ?_ ?_) <;>
  · iintro H
    iexists ctx, e'
    iexact H

theorem call_intro : C.spec W E e (fun v => W (E, ofVal v, Φ)) ⊢ C.call W (E, e, Φ) := by
  rw [call_eq]
  iintro H
  iexists (fun x => x), e
  isplitr
  · ipureintro; exact ⟨context_id, rfl⟩
  · iexact H

theorem call_not_value [BIAffine PROP] {v : Val} : C.call W (E, ofVal v, Φ) ⊢ False := by
  rw [call_eq]
  iintro ⟨%ctx, %e, %h, H⟩
  obtain ⟨hctx, he⟩ := h
  icases C.not_value _ _ _ _ $$ H with %hnv
  have := hctx.toVal_eq_none_fill hnv
  rw [← he, toVal_coe] at this
  exact nomatch this

/-- A call under an evaluation context, at a larger mask, with a frame `F`, into a larger family
(`hmono`), when each continuation with the frame is carried to the continuation in the context
(`hW`): the case of a call in bind and weakening, as `wpPre_bind` is that of a step of the program.
-/
theorem call_bind [BIAffine PROP] (ctx : Expr → Expr) [hctx : Context ctx] {E' : NSet Nm}
    {W' : NSet Nm × Expr × (Val → PROP) → PROP} {Ψ : Val → PROP} {F : PROP}
    (hE : NSet.Subset E E') (hW : ∀ e₂, W (E, e₂, Ψ) ∗ F ⊢ W' (E', ctx e₂, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    C.call W (E, e, Ψ) ∗ F ⊢ C.call W' (E', ctx e, Φ) := by
  rw [call_eq, call_eq]
  iintro ⟨⟨%ctx₁, %e₁, %h, H⟩, HF⟩
  obtain ⟨hctx₁, rfl⟩ := h
  iexists (fun x => ctx (ctx₁ x)), e₁
  isplitr
  · ipureintro; exact ⟨context_comp hctx hctx₁, rfl⟩
  iapply C.wand
  isplitl [H]
  · iapply C.mono hmono
    iapply C.mask_mono _ _ _ _ _ hE
    iexact H
  · iintro %v Hv
    iapply hW
    isplitl [Hv]
    · iexact Hv
    · iexact HF

end call

/-! ## Families of call specifications over tokens -/

section family

variable {H : Type _}

/-- The call specification of a family over tokens: a call of `C h` for some `h` whose token `tok h`
is given. The instances `h : H` are first-order data. -/
def family (tok : H → PROP) (C : H → CallSpec PROP Nm Expr Val) : CallSpec PROP Nm Expr Val where
  spec W E e Q := iprop(∃ h, tok h ∗ (C h).spec W E e Q)
  mono _ _ hW E e Q := exists_mono fun h => sep_mono_right ((C h).mono hW E e Q)
  wand W E e Q Q' := sep_exists_right.1.trans <| exists_mono fun h =>
    sep_assoc.1.trans (sep_mono_right ((C h).wand W E e Q Q'))
  not_value W E e Q := exists_elim fun h =>
    (sep_mono_right ((C h).not_value W E e Q)).trans sep_elim_right
  mask_mono W E E' e Q hE := exists_mono fun h => sep_mono_right ((C h).mask_mono W E E' e Q hE)

theorem family_mono {tok tok' : H → PROP} {C : H → CallSpec PROP Nm Expr Val}
    (h : ∀ i, tok i ⊢ tok' i) : family tok C ≤ family tok' C :=
  fun _ _ _ _ => exists_mono fun i => sep_mono_left (h i)

end family

end CallSpec

end NoStepIndex

end

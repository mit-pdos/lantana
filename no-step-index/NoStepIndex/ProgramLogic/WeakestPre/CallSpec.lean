module

public import NoStepIndex.ProgramLogic.WeakestPre.Core

/-! # Call specifications

A call specification (`CallSpec`) specifies the operations that a program uses without implementing
them, in the usual form of a specification of calls; it may mention weakest preconditions
(callbacks) through a family `W`. A step of the weakest precondition
(`ProgramLogic/WeakestPre/WeakestPre.lean`) is a step of the program or a call of its call
specification (`CallSpec.call`): a call in an evaluation context, which continues at the returned
value in that context. Call specifications are ordered by inclusion of their calls, with a least one
`∅` and unions; a family over tokens (`CallSpec.family`) is the form of the licence of a knowledge
(`Claims.licence`). The rule of a call is in `ProgramLogic/WeakestPre/Call.lean`. See
`docs/consistent-knowledge.md` §2.2. -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open ToVal (ofVal)

/-! ## Call specifications -/

/-- A call specification: `spec W E e Q` says that `e` is a call of an operation at the mask `E`,
that its precondition holds, and that it returns values that satisfy `Q`. The family `W` gives the
weakest preconditions that it mentions (a callback is `W` at the configuration of the callback). -/
structure CallSpec (B : Type) [UCMRA B] (GF : Type 1 → Type 1) [∀ X, UCMRA (GF X)]
    (Expr Val : Type _) {State Obs : Type _} [Language Expr State Obs Val] where
  /-- The specification. -/
  spec : (Conf B GF Expr Val → iProp B GF) → NSet Name → Expr → (Val → iProp B GF) → iProp B GF
  /-- A call specification is monotone in the family of weakest preconditions. -/
  mono : ∀ ⦃W W' : Conf B GF Expr Val → iProp B GF⦄, (∀ a, W a ⊢ W' a) →
    ∀ E e Q, spec W E e Q ⊢ spec W' E e Q
  /-- The postcondition of a call may be weakened by a wand. -/
  wand : ∀ W E e (Q Q' : Val → iProp B GF), spec W E e Q ∗ (∀ v, Q v -∗ Q' v) ⊢ spec W E e Q'
  /-- A call is not a value. -/
  not_value : ∀ W E e Q, spec W E e Q ⊢ ⌜toVal e = none⌝
  /-- A call at a mask is a call at any larger mask. -/
  mask_mono : ∀ W E E' e Q, E ⊆ E' → spec W E e Q ⊢ spec W E' e Q

namespace CallSpec

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {Expr State Obs Val : Type _} [Language Expr State Obs Val]

/-- The call specification with no call. A program verified against it is closed. -/
instance : EmptyCollection (CallSpec B GF Expr Val) :=
  ⟨{ spec := fun _ _ _ _ => iprop(False)
     mono := fun _ _ _ _ _ _ => .rfl
     wand := fun _ _ _ _ _ => wand_elim false_elim
     not_value := fun _ _ _ _ => false_elim
     mask_mono := fun _ _ _ _ _ _ => .rfl }⟩

/-- The union of two call specifications: the calls of both. A program that uses two components
is verified against the union of their specifications. -/
instance : Union (CallSpec B GF Expr Val) :=
  ⟨fun J J' =>
    { spec W E e Q := iprop(J.spec W E e Q ∨ J'.spec W E e Q)
      mono _ _ hW E e Q := or_mono (J.mono hW E e Q) (J'.mono hW E e Q)
      wand W E e Q Q' := sep_or_right.1.trans (or_mono (J.wand W E e Q Q') (J'.wand W E e Q Q'))
      not_value W E e Q := or_elim (J.not_value W E e Q) (J'.not_value W E e Q)
      mask_mono W E E' e Q hE := or_mono (J.mask_mono W E E' e Q hE) (J'.mask_mono W E E' e Q hE) }⟩

section spec

variable {J J' : CallSpec B GF Expr Val} {W : Conf B GF Expr Val → iProp B GF} {E : NSet Name}
  {e : Expr} {Q : Val → iProp B GF}

theorem empty_spec : (∅ : CallSpec B GF Expr Val).spec W E e Q = iprop(False) :=
  rfl

theorem union_spec : (J ∪ J').spec W E e Q = iprop(J.spec W E e Q ∨ J'.spec W E e Q) :=
  rfl

end spec

/-- The order on call specifications: `J ≤ J'` when every call of `J` is one of `J'`. -/
instance : LE (CallSpec B GF Expr Val) :=
  ⟨fun J J' => ∀ W E e Q, J.spec W E e Q ⊢ J'.spec W E e Q⟩

section order

variable {J J' J'' : CallSpec B GF Expr Val}

theorem le_refl (J : CallSpec B GF Expr Val) : J ≤ J :=
  fun _ _ _ _ => .rfl

theorem le_trans (h : J ≤ J') (h' : J' ≤ J'') : J ≤ J'' :=
  fun W E e Q => (h W E e Q).trans (h' W E e Q)

theorem empty_le (J : CallSpec B GF Expr Val) : ∅ ≤ J :=
  fun _ _ _ _ => false_elim

theorem le_union_left : J ≤ J ∪ J' :=
  fun _ _ _ _ => or_intro_l

theorem le_union_right : J' ≤ J ∪ J' :=
  fun _ _ _ _ => or_intro_r

theorem union_le (h : J ≤ J'') (h' : J' ≤ J'') : J ∪ J' ≤ J'' :=
  fun W E e Q => or_elim (h W E e Q) (h' W E e Q)

end order

theorem mono_post (J : CallSpec B GF Expr Val)
    {W : Conf B GF Expr Val → iProp B GF} {E : NSet Name} {e : Expr} {Q Q' : Val → iProp B GF}
    (h : ∀ v, Q v ⊢ Q' v) : J.spec W E e Q ⊢ J.spec W E e Q' :=
  (sep_emp.2.trans (sep_mono_right
    (forall_intro fun v => wand_intro (emp_sep.1.trans (h v))))).trans (J.wand W E e Q Q')

/-! ## Call specifications given by triples -/

/-- The call specification given by a family of triples: for an index `i`, a call of `e i`, which
is not a value, at a mask that contains `E i`, from the precondition `P i`, returns values that
satisfy `Φ i`. An `abbrev`, so that the proof mode sees through `spec`. -/
abbrev triples {α : Type _} (P : α → iProp B GF) (e : α → Expr) (E : α → NSet Name)
    (Φ : α → Val → iProp B GF) :
    CallSpec B GF Expr Val where
  spec _ E' e' Q := iprop(∃ i, P i ∗ ⌜e i = e' ∧ E i ⊆ E' ∧ toVal e' = none⌝ ∗
    ∀ v, Φ i v -∗ Q v)
  mono _ _ _ _ _ _ := .rfl
  wand _ _ _ _ _ := by
    iintro ⟨⟨%i, HP, Hh, HΦ⟩, HQ⟩
    iexists i
    iframe HP
    isplitl [Hh]
    · iexact Hh
    · iintro %v Hv
      iapply HQ
      iapply HΦ $$ Hv
  not_value _ _ _ _ := exists_elim fun _ =>
    sep_elim_right.trans (sep_elim_left.trans (pure_mono fun h => h.2.2))
  mask_mono _ _ _ _ _ hE := exists_mono fun _ =>
    sep_mono_right (sep_mono_left (pure_mono fun h => ⟨h.1, subset_trans h.2.1 hE, h.2.2⟩))

/-! ## Calls -/

/-- A call of `J`: the configuration is a call in an evaluation context, which continues with the
returned value in that context, in the family `W`. -/
def call (J : CallSpec B GF Expr Val) (W : Conf B GF Expr Val → iProp B GF) :
    Conf B GF Expr Val → iProp B GF
  | (E, e, Φ) => iprop(∃ (ctx : Expr → Expr) (e' : Expr), ⌜Context ctx ∧ e = ctx e'⌝ ∗
      J.spec W E e' (fun v => W (E, ctx (ofVal v), Φ)))

section call

variable {J : CallSpec B GF Expr Val} {W : Conf B GF Expr Val → iProp B GF}
  {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF}

theorem call_eq :
    J.call W (E, e, Φ) = iprop(∃ (ctx : Expr → Expr) (e' : Expr), ⌜Context ctx ∧ e = ctx e'⌝ ∗
      J.spec W E e' (fun v => W (E, ctx (ofVal v), Φ))) :=
  rfl

theorem call_monotone (J : CallSpec B GF Expr Val) : Lattice.Monotone J.call := by
  rintro W W' h ⟨E, e, Φ⟩
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right
    ((J.mono h _ _ _).trans (J.mono_post fun _ => h _))

theorem call_le {J' : CallSpec B GF Expr Val} (h : J ≤ J')
    (a : Conf B GF Expr Val) : J.call W a ⊢ J'.call W a := by
  obtain ⟨E, e, Φ⟩ := a
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right (h _ _ _ _)

theorem call_empty (a : Conf B GF Expr Val) :
    (∅ : CallSpec B GF Expr Val).call W a ⊢ False := by
  obtain ⟨E, e, Φ⟩ := a
  exact exists_elim fun _ => exists_elim fun _ => sep_comm.1.trans (wand_elim false_elim)

theorem call_union {J' : CallSpec B GF Expr Val} (a : Conf B GF Expr Val) :
    (J ∪ J').call W a ⊣⊢ iprop(J.call W a ∨ J'.call W a) := by
  obtain ⟨E, e, Φ⟩ := a
  refine ⟨?_, or_elim (call_le le_union_left _) (call_le le_union_right _)⟩
  rw [call_eq, call_eq, call_eq]
  refine exists_elim fun ctx => exists_elim fun e' => sep_or_left.1.trans (or_mono ?_ ?_) <;>
  · iintro H
    iexists ctx, e'
    iexact H

theorem call_intro : J.spec W E e (fun v => W (E, ofVal v, Φ)) ⊢ J.call W (E, e, Φ) := by
  rw [call_eq]
  iintro H
  iexists (fun x => x), e
  iframe H
  ipureintro; exact ⟨context_id, rfl⟩

theorem call_not_value {v : Val} : J.call W (E, ofVal v, Φ) ⊢ False := by
  rw [call_eq]
  iintro ⟨%ctx, %e, %h, H⟩
  obtain ⟨hctx, he⟩ := h
  icases J.not_value _ _ _ _ $$ H with %hnv
  have := hctx.toVal_eq_none_fill hnv
  rw [← he, toVal_coe] at this
  exact nomatch this

/-- A call under an evaluation context, at a larger mask, with a frame `R`, into a larger family
(`hmono`), when each continuation with the frame is carried to the continuation in the context
(`hW`): the case of a call in bind and weakening, as `wpPre_bind` is that of a step of the program.
-/
theorem call_bind (ctx : Expr → Expr) [hctx : Context ctx] {E' : NSet Name}
    {W' : Conf B GF Expr Val → iProp B GF} {Ψ : Val → iProp B GF} {R : iProp B GF}
    (hE : E ⊆ E') (hW : ∀ e₂, W (E, e₂, Ψ) ∗ R ⊢ W' (E', ctx e₂, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    J.call W (E, e, Ψ) ∗ R ⊢ J.call W' (E', ctx e, Φ) := by
  rw [call_eq, call_eq]
  iintro ⟨⟨%ctx₁, %e₁, %h, H⟩, HR⟩
  obtain ⟨hctx₁, rfl⟩ := h
  iexists (fun x => ctx (ctx₁ x)), e₁
  isplitr
  · ipureintro; exact ⟨context_comp hctx hctx₁, rfl⟩
  iapply J.wand
  isplitl [H]
  · iapply J.mono hmono
    iapply J.mask_mono _ _ _ _ _ hE $$ H
  · iintro %v Hv
    iapply hW
    iframe Hv HR

end call

/-! ## Families of call specifications over tokens -/

section family

variable {α : Type _}

/-- The call specification of a family over tokens: a call of `J i` for some `i` whose token `tok i`
is given. The indices `i : α` are first-order data. -/
def family (tok : α → iProp B GF) (J : α → CallSpec B GF Expr Val) : CallSpec B GF Expr Val where
  spec W E e Q := iprop(∃ i, tok i ∗ (J i).spec W E e Q)
  mono _ _ hW E e Q := exists_mono fun i => sep_mono_right ((J i).mono hW E e Q)
  wand W E e Q Q' := sep_exists_right.1.trans <| exists_mono fun i =>
    sep_assoc.1.trans (sep_mono_right ((J i).wand W E e Q Q'))
  not_value W E e Q := exists_elim fun i =>
    (sep_mono_right ((J i).not_value W E e Q)).trans sep_elim_right
  mask_mono W E E' e Q hE := exists_mono fun i => sep_mono_right ((J i).mask_mono W E E' e Q hE)

theorem family_mono {tok tok' : α → iProp B GF} {J : α → CallSpec B GF Expr Val}
    (h : ∀ i, tok i ⊢ tok' i) : family tok J ≤ family tok' J :=
  fun _ _ _ _ => exists_mono fun i => sep_mono_left (h i)

end family

end CallSpec

end NoStepIndex

end

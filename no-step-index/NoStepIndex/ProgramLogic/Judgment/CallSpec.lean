import NoStepIndex.ProgramLogic.Judgment.Iface

/-! # Call specifications

A *call specification* (`CallSpec`) is the specification of the operations of a component in the
usual form of a specification of calls: a predicate on the call and its postcondition, which may
mention weakest preconditions (callbacks) through a family `W`. Its interface `C.iface` closes it
under evaluation contexts (`CallSpec.iface`, `CallSpec.iface_eq`, `CallSpec.iface_intro`); that
interface is composable (`CallSpec.composable_iface`) and has no operation at a value
(`CallSpec.notValue_iface`).

The family over tokens `CallSpec.family tok C` is a call of `C h` for some instance `h` whose
token `tok h` is given (`CallSpec.family_spec`, `CallSpec.family_intro`); the licence of a
knowledge is one (`Claims.runSpec`, `ProgramLogic/Knowledge/Claims.lean`). The rule of a call
is in `ProgramLogic/Judgment/Call.lean`. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

section

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

/-! ## Call specifications -/

/-- A *call specification*: the specification of the operations of a component in the usual
form of a specification of calls. `C W E e Q` says that the expression `e` is a call of an
operation at the mask `E`, that its precondition holds, and that it returns values that satisfy
`Q`. The family `W` gives the weakest preconditions that the specification mentions (a callback
handed to the component is `W` at the configuration of the callback). -/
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

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The postcondition of a call may be weakened. -/
theorem mono_post (C : CallSpec PROP Nm Expr Val)
    {W : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {Q Q' : Val → PROP}
    (h : ∀ v, Q v ⊢ Q' v) : C.spec W E e Q ⊢ C.spec W E e Q' :=
  (sep_emp.2.trans (sep_mono_right
    (forall_intro fun v => wand_intro (emp_sep.1.trans (h v))))).trans (C.wand W E e Q Q')

/-- The interface of a call specification: an operation is a call in an evaluation context,
which continues with the returned value in that context. -/
def iface (C : CallSpec PROP Nm Expr Val) : Iface PROP Nm Expr Val where
  op W a := iprop(∃ (ctx : Expr → Expr) (e : Expr), ⌜Context ctx ∧ a.2.1 = ctx e⌝ ∗
    C.spec W a.1 e (fun v => W (a.1, ctx (ofVal v), a.2.2)))
  mono := by
    intro W W' h a
    refine exists_mono fun ctx => exists_mono fun e => sep_mono_right ?_
    exact (C.mono h _ _ _).trans (C.mono_post fun v => h _)

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The interface of a call specification, at a configuration. -/
theorem iface_eq (C : CallSpec PROP Nm Expr Val) {W : NSet Nm × Expr × (Val → PROP) → PROP}
    {E : NSet Nm} {e : Expr} {Φ : Val → PROP} :
    C.iface W (E, e, Φ) = iprop(∃ (ctx : Expr → Expr) (e' : Expr), ⌜Context ctx ∧ e = ctx e'⌝ ∗
      C.spec W E e' (fun v => W (E, ctx (ofVal v), Φ))) :=
  rfl

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The interface of a call specification has no operation at a value: a call is not a
value. -/
instance notValue_iface (C : CallSpec PROP Nm Expr Val) : C.iface.NotValue where
  not_value W E v Φ := by
    rw [iface_eq]
    iintro ⟨%ctx, %e, %h, H⟩
    obtain ⟨hctx, he⟩ := h
    icases C.not_value _ _ _ _ $$ H with %hnv
    have := hctx.toVal_eq_none_fill hnv
    rw [← he, toVal_coe] at this
    exact nomatch this

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The interface of a call specification is composable. -/
instance composable_iface (C : CallSpec PROP Nm Expr Val) : C.iface.Composable where
  ctx_frame ctx hctx F W E e Ψ Φ := by
    rw [iface_eq, iface_eq]
    iintro ⟨⟨%ctx₁, %e₁, %h, H⟩, HF⟩
    obtain ⟨hctx₁, rfl⟩ := h
    iexists (fun x => ctx (ctx₁ x)), e₁
    isplitr
    · ipureintro; exact ⟨context_comp hctx hctx₁, rfl⟩
    iapply C.mono (W := W) (fun _ => or_intro_r)
    iapply C.wand
    isplitl [H]
    · iexact H
    · iintro %v Hv
      ileft
      iexists ctx₁ (ofVal v)
      isplitr
      · ipureintro; rfl
      isplitl [Hv]
      · iexact Hv
      · iexact HF
  mask_mono W hW E E' e Φ hE := by
    rw [iface_eq, iface_eq]
    exact exists_mono fun _ => exists_mono fun e' => sep_mono_right
      ((C.mask_mono W E E' e' _ hE).trans (C.mono_post fun _ => hW _ _ _ _ hE))

variable {C : CallSpec PROP Nm Expr Val} {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

omit [BIAffine PROP] [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- A call at the top of the expression, continuing at the returned value, is an operation of
the interface of the call specification. -/
theorem iface_intro {W : NSet Nm × Expr × (Val → PROP) → PROP} :
    C.spec W E e (fun v => W (E, ofVal v, Φ)) ⊢ C.iface W (E, e, Φ) := by
  rw [iface_eq]
  iintro H
  iexists (fun x => x), e
  isplitr
  · ipureintro; exact ⟨instContext_id, rfl⟩
  · iexact H

end CallSpec

end

/-! ## Families of call specifications over tokens -/

namespace CallSpec

section family

variable {PROP : Type _} [BI PROP] {Nm Expr State Obs Val : Type _}
  [Language Expr State Obs Val]

variable {W : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm} {e : Expr} {Q : Val → PROP}

variable {H : Type _} {tok : H → PROP}

/-- The call specification of a family over tokens: a call of `C h` for some instance `h` whose
token `tok h` is given. The instances `h : H` are first-order data. -/
def family (tok : H → PROP) (C : H → CallSpec PROP Nm Expr Val) : CallSpec PROP Nm Expr Val where
  spec W E e Q := iprop(∃ h, tok h ∗ (C h).spec W E e Q)
  mono _ _ hW E e Q := exists_mono fun h => sep_mono_right ((C h).mono hW E e Q)
  wand W E e Q Q' := sep_exists_right.1.trans <| exists_mono fun h =>
    sep_assoc.1.trans (sep_mono_right ((C h).wand W E e Q Q'))
  not_value W E e Q := exists_elim fun h =>
    (sep_mono_right ((C h).not_value W E e Q)).trans sep_elim_right
  mask_mono W E E' e Q hE := exists_mono fun h => sep_mono_right ((C h).mask_mono W E E' e Q hE)

/-- A call of the family satisfies the call specification of some instance whose token is
given. -/
theorem family_spec {C : H → CallSpec PROP Nm Expr Val} :
    (family tok C).spec W E e Q = iprop(∃ h, tok h ∗ (C h).spec W E e Q) :=
  rfl

/-- A call of the instance `h`, with its token, is a call of the family. -/
theorem family_intro {C : H → CallSpec PROP Nm Expr Val} {h : H} :
    tok h ∗ (C h).spec W E e Q ⊢ (family tok C).spec W E e Q :=
  exists_intro (Ψ := fun h => iprop(tok h ∗ (C h).spec W E e Q)) h

end family

end CallSpec

end NoStepIndex

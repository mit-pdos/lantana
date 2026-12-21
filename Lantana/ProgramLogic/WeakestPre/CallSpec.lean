/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.ProofMode
public import Lantana.ProgramLogic.Language
public import Lantana.ProgramLogic.WeakestPre.Program
public import NoStepIndex.Model.Order.Lattice

/-! # Call specifications

A call specification (`LCallSpec`) specifies the operations that a thread uses without
implementing them; through a family `W` it may mention weakest preconditions (callbacks). A step
of the weakest precondition is a step of the thread or a call of its call specification in an
evaluation context `K` (`LCallSpec.call`). Call specifications are ordered by inclusion, with the
least one `∅` and unions; `triples` and `family` build them. See `docs/program-logic.md`, §2.4.

## Main statements
`LCallSpec`, `LCallSpec.triples`, `LCallSpec.call`, `LCallSpec.call_bind`, `LCallSpec.family` -/

@[expose] public section

namespace Lantana
open Iris BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex
open Iris.ProgramLogic (Language EvContext EvContextOps)
open Iris.ProgramLogic.EvContext (fill)
open Iris.ProgramLogic.ToVal (toVal ofVal toVal_coe)

/-! ## Call specifications -/

/-- A call specification: `spec W i E e Q` says that thread `i` calls `e`, an operation, at the
mask `E`, that its precondition holds, and that it returns values that satisfy `Q`. The family `W`
gives the weakest preconditions that it mentions (a callback is `W` at the configuration of the
callback). -/
structure LCallSpec (B : Type 2) [UCMRA B] (GF : Type 3 → Type 3) [∀ X, UCMRA (GF X)]
    (Expr Val : Type) {State Event : Type} [Language Expr State Event Val] where
  /-- The specification. -/
  spec : (LConf B GF Expr Val → iProp B GF) → ThreadId → NSet Name → Expr →
    (Val → iProp B GF) → iProp B GF
  /-- Monotone in the family of weakest preconditions. -/
  mono : ∀ ⦃W W' : LConf B GF Expr Val → iProp B GF⦄, (∀ a, W a ⊢ W' a) →
    ∀ i E e Q, spec W i E e Q ⊢ spec W' i E e Q
  /-- The postcondition of a call may be weakened by a wand. -/
  wand : ∀ W i E e (Q Q' : Val → iProp B GF),
    spec W i E e Q ∗ (∀ v, Q v -∗ Q' v) ⊢ spec W i E e Q'
  /-- A call is not a value. -/
  not_value : ∀ W i E e Q, spec W i E e Q ⊢ ⌜toVal e = none⌝
  /-- A call at a mask is a call at any larger mask. -/
  mask_mono : ∀ W i E E' e Q, E ⊆ E' → spec W i E e Q ⊢ spec W i E' e Q

namespace LCallSpec

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {Expr State Event Val : Type} [Language Expr State Event Val]

/-- The call specification with no call, that of a closed program. -/
instance : EmptyCollection (LCallSpec B GF Expr Val) :=
  ⟨{ spec := fun _ _ _ _ _ => iprop(False)
     mono := fun _ _ _ _ _ _ _ => .rfl
     wand := fun _ _ _ _ _ _ => wand_elim false_elim
     not_value := fun _ _ _ _ _ => false_elim
     mask_mono := fun _ _ _ _ _ _ _ => .rfl }⟩

/-- The union of two call specifications: the calls of both. -/
instance : Union (LCallSpec B GF Expr Val) :=
  ⟨fun J J' =>
    { spec W i E e Q := iprop(J.spec W i E e Q ∨ J'.spec W i E e Q)
      mono _ _ hW i E e Q := or_mono (J.mono hW i E e Q) (J'.mono hW i E e Q)
      wand W i E e Q Q' :=
        sep_or_right.1.trans (or_mono (J.wand W i E e Q Q') (J'.wand W i E e Q Q'))
      not_value W i E e Q := or_elim (J.not_value W i E e Q) (J'.not_value W i E e Q)
      mask_mono W i E E' e Q hE :=
        or_mono (J.mask_mono W i E E' e Q hE) (J'.mask_mono W i E E' e Q hE) }⟩

section spec

variable {J J' : LCallSpec B GF Expr Val} {W : LConf B GF Expr Val → iProp B GF} {i : ThreadId}
  {E : NSet Name} {e : Expr} {Q : Val → iProp B GF}

theorem empty_spec : (∅ : LCallSpec B GF Expr Val).spec W i E e Q = iprop(False) :=
  rfl

theorem union_spec : (J ∪ J').spec W i E e Q = iprop(J.spec W i E e Q ∨ J'.spec W i E e Q) :=
  rfl

end spec

/-- The order on call specifications: `J ≤ J'` when every call of `J` is one of `J'`. -/
instance : LE (LCallSpec B GF Expr Val) :=
  ⟨fun J J' => ∀ W i E e Q, J.spec W i E e Q ⊢ J'.spec W i E e Q⟩

section order

variable {J J' J'' J₁ J₂ : LCallSpec B GF Expr Val}

theorem le_refl (J : LCallSpec B GF Expr Val) : J ≤ J :=
  fun _ _ _ _ _ => .rfl

theorem le_trans (h : J ≤ J') (h' : J' ≤ J'') : J ≤ J'' :=
  fun W i E e Q => (h W i E e Q).trans (h' W i E e Q)

theorem empty_le (J : LCallSpec B GF Expr Val) : ∅ ≤ J :=
  fun _ _ _ _ _ => false_elim

theorem le_union_left : J ≤ J ∪ J' :=
  fun _ _ _ _ _ => or_intro_l

theorem le_union_right : J' ≤ J ∪ J' :=
  fun _ _ _ _ _ => or_intro_r

theorem union_le (h : J ≤ J'') (h' : J' ≤ J'') : J ∪ J' ≤ J'' :=
  fun W i E e Q => or_elim (h W i E e Q) (h' W i E e Q)

/-- Unions are monotone on both sides. -/
theorem union_mono (h₁ : J₁ ≤ J) (h₂ : J₂ ≤ J') : J₁ ∪ J₂ ≤ J ∪ J' :=
  union_le (le_trans h₁ le_union_left) (le_trans h₂ le_union_right)

end order

/-- The postcondition of a call may be weakened by an entailment. -/
theorem mono_post (J : LCallSpec B GF Expr Val)
    {W : LConf B GF Expr Val → iProp B GF} {i : ThreadId} {E : NSet Name} {e : Expr}
    {Q Q' : Val → iProp B GF} (h : ∀ v, Q v ⊢ Q' v) : J.spec W i E e Q ⊢ J.spec W i E e Q' :=
  (sep_emp.2.trans (sep_mono_right
    (forall_intro fun v => wand_intro (emp_sep.1.trans (h v))))).trans (J.wand W i E e Q Q')

/-! ## Call specifications given by triples -/

/-- The call specification of a family of triples: a call of `e a` by thread `i` from `P a i`
returns values that satisfy `Φ a i`. An `abbrev`, so that the proof mode sees through `spec`. -/
abbrev triples {α : Type _} (P : α → ThreadId → iProp B GF) (e : α → Expr) (E : α → NSet Name)
    (Φ : α → ThreadId → Val → iProp B GF) :
    LCallSpec B GF Expr Val where
  spec _ i E' e' Q := iprop(∃ a, P a i ∗ ⌜e a = e' ∧ E a ⊆ E' ∧ toVal e' = none⌝ ∗
    ∀ v, Φ a i v -∗ Q v)
  mono _ _ _ _ _ _ _ := .rfl
  wand _ _ _ _ _ _ := by
    iintro ⟨⟨%a, HP, Hh, HΦ⟩, HQ⟩
    iexists a
    iframe HP
    isplitl [Hh]
    · iexact Hh
    · iintro %v Hv
      iapply HQ
      iapply HΦ $$ Hv
  not_value _ _ _ _ _ := exists_elim fun _ =>
    sep_elim_right.trans (sep_elim_left.trans (pure_mono fun h => h.2.2))
  mask_mono _ _ _ _ _ _ hE := exists_mono fun _ =>
    sep_mono_right (sep_mono_left (pure_mono fun h => ⟨h.1, subset_trans h.2.1 hE, h.2.2⟩))

/-! ## Calls -/

section call

variable {Ectx : Type} [EvContext Expr Ectx]

/-- A call of `J`: the configuration is a call in an evaluation context `K`, which continues
with the returned value in that context, in the family `W`. -/
def call (J : LCallSpec B GF Expr Val) (W : LConf B GF Expr Val → iProp B GF) :
    LConf B GF Expr Val → iProp B GF
  | (i, E, e, Φ) => iprop(∃ (K : Ectx) (e' : Expr),
      ⌜Language.Context (fill (Expr := Expr) K) ∧ e = fill K e'⌝ ∗
        J.spec W i E e' (fun v => W (i, E, fill K (ofVal v), Φ)))

variable {J : LCallSpec B GF Expr Val} {W : LConf B GF Expr Val → iProp B GF} {i : ThreadId}
  {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF}

theorem call_eq :
    J.call W (i, E, e, Φ) = iprop(∃ (K : Ectx) (e' : Expr),
      ⌜Language.Context (fill (Expr := Expr) K) ∧ e = fill K e'⌝ ∗
        J.spec W i E e' (fun v => W (i, E, fill K (ofVal v), Φ))) :=
  rfl

/-- A call is monotone in the family of weakest preconditions. -/
theorem call_monotone (J : LCallSpec B GF Expr Val) : Lattice.Monotone J.call := by
  rintro W W' h ⟨i, E, e, Φ⟩
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right
    ((J.mono h _ _ _ _).trans (J.mono_post fun _ => h _))

/-- A call of `J` is one of every larger specification. -/
theorem call_le {J' : LCallSpec B GF Expr Val} (h : J ≤ J')
    (a : LConf B GF Expr Val) : J.call W a ⊢ J'.call W a := by
  obtain ⟨i, E, e, Φ⟩ := a
  exact exists_mono fun _ => exists_mono fun _ => sep_mono_right (h _ _ _ _ _)

/-- There is no call of `∅`. -/
theorem call_empty (a : LConf B GF Expr Val) :
    (∅ : LCallSpec B GF Expr Val).call W a ⊢ False := by
  obtain ⟨i, E, e, Φ⟩ := a
  exact exists_elim fun _ => exists_elim fun _ => sep_comm.1.trans (wand_elim false_elim)

/-- A call of a union is a call of one side. -/
theorem call_union {J' : LCallSpec B GF Expr Val} (a : LConf B GF Expr Val) :
    (J ∪ J').call W a ⊣⊢ iprop(J.call W a ∨ J'.call W a) := by
  obtain ⟨i, E, e, Φ⟩ := a
  refine ⟨?_, or_elim (call_le le_union_left _) (call_le le_union_right _)⟩
  rw [call_eq, call_eq, call_eq]
  refine exists_elim fun K => exists_elim fun e' => sep_or_left.1.trans (or_mono ?_ ?_) <;>
  · iintro H
    iexists K, e'
    iexact H

/-- A call at the top of the expression: in the empty evaluation context. -/
theorem call_intro :
    J.spec W i E e (fun v => W (i, E, ofVal v, Φ)) ⊢ J.call W (i, E, e, Φ) := by
  rw [call_eq]
  have hW : (fun v : Val => W (i, E, fill (EvContextOps.empty : Ectx) (ofVal v), Φ)) =
      fun v => W (i, E, ofVal v, Φ) :=
    funext fun v => by rw [EvContext.fill_empty]
  iintro H
  iexists EvContextOps.empty, e
  rw [hW]
  iframe H
  ipureintro
  exact ⟨Language.Context.fillEmpty, (EvContext.fill_empty e).symm⟩

/-- A value is no call. -/
theorem call_not_value {v : Val} : J.call W (i, E, ofVal v, Φ) ⊢ False := by
  rw [call_eq]
  iintro ⟨%K, %e, %h, H⟩
  obtain ⟨hK, he⟩ := h
  icases J.not_value _ _ _ _ _ $$ H with %hnv
  have := hK.toVal_eq_none_fill hnv
  rw [← he, toVal_coe] at this
  exact nomatch this

/-- Bind and weakening of a call: a call under the evaluation context `K`, at a larger mask, with
a frame `R`, into a larger family (`hmono`), when each continuation with the frame is carried to
the continuation in the context (`hW`). -/
theorem call_bind (K : Ectx) [Language.Context (fill (Expr := Expr) K)] {E' : NSet Name}
    {W' : LConf B GF Expr Val → iProp B GF} {Ψ : Val → iProp B GF} {R : iProp B GF}
    (hE : E ⊆ E') (hW : ∀ e₂, W (i, E, e₂, Ψ) ∗ R ⊢ W' (i, E', fill K e₂, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    J.call W (i, E, e, Ψ) ∗ R ⊢ J.call W' (i, E', fill K e, Φ) := by
  rw [call_eq, call_eq]
  iintro ⟨⟨%K₁, %e₁, %h, H⟩, HR⟩
  obtain ⟨hK₁, rfl⟩ := h
  iexists EvContextOps.comp K K₁, e₁
  isplitr
  · ipureintro
    exact ⟨Language.Context.fillComp K K₁, EvContext.fill_comp K K₁ e₁⟩
  iapply J.wand
  isplitl [H]
  · iapply J.mono hmono
    iapply J.mask_mono _ _ _ _ _ _ hE $$ H
  · iintro %v Hv
    rw [← EvContext.fill_comp]
    iapply hW
    iframe Hv HR

end call

/-! ## Families of call specifications over tokens -/

section family

variable {α : Type _}

/-- A call of `J a` for some `a` whose token `tok a` is given: the form of the licence of a
knowledge. The instances `a` are first-order data. -/
def family (tok : α → iProp B GF) (J : α → LCallSpec B GF Expr Val) :
    LCallSpec B GF Expr Val where
  spec W i E e Q := iprop(∃ a, tok a ∗ (J a).spec W i E e Q)
  mono _ _ hW i E e Q := exists_mono fun a => sep_mono_right ((J a).mono hW i E e Q)
  wand W i E e Q Q' := sep_exists_right.1.trans <| exists_mono fun a =>
    sep_assoc.1.trans (sep_mono_right ((J a).wand W i E e Q Q'))
  not_value W i E e Q := exists_elim fun a =>
    (sep_mono_right ((J a).not_value W i E e Q)).trans sep_elim_right
  mask_mono W i E E' e Q hE :=
    exists_mono fun a => sep_mono_right ((J a).mask_mono W i E E' e Q hE)

variable {tok : α → iProp B GF} {J : α → LCallSpec B GF Expr Val}

/-- A family is monotone in its tokens. -/
theorem family_mono {tok' : α → iProp B GF} (h : ∀ a, tok a ⊢ tok' a) :
    family tok J ≤ family tok' J :=
  fun _ _ _ _ _ => exists_mono fun a => sep_mono_left (h a)

/-- A call of a member, with its token, is a call of the family. -/
theorem family_intro (a : α) {W : LConf B GF Expr Val → iProp B GF} {i : ThreadId}
    {E : NSet Name} {e : Expr} {Q : Val → iProp B GF} :
    tok a ∗ (J a).spec W i E e Q ⊢ (family tok J).spec W i E e Q :=
  exists_intro (Ψ := fun a => iprop(tok a ∗ (J a).spec W i E e Q)) a

/-- A family is in `J'` when each member, with its token, is. -/
theorem family_le {J' : LCallSpec B GF Expr Val}
    (h : ∀ a W i E e Q, tok a ∗ (J a).spec W i E e Q ⊢ J'.spec W i E e Q) : family tok J ≤ J' :=
  fun W i E e Q => exists_elim fun a => h a W i E e Q

end family

end LCallSpec

end Lantana

end

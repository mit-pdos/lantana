/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.CallSpec

/-! # Tests of the parameters of a program and of call specifications

Over an arbitrary language and base: the state interpretation and the postcondition of forked
threads as a program gives them; the order of call specifications in a tree of unions; a
higher-order operation, whose precondition holds client code of the family; a call of an
operation given by triples, in an evaluation context, through `call_intro` and `call_bind`; a
value is no call; unions and the empty specification at calls; and a family over tokens. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.WeakestPre.CallSpec
open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex Lantana
open Iris.ProgramLogic (Language EvContext)
open Iris.ProgramLogic.EvContext (fill)
open Iris.ProgramLogic.ToVal (toVal ofVal)
open LCallSpec (triples)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val] [EvContext Expr Ectx]

/-! ## The parameters of a program -/

section Program

variable [L : LProgramG B GF Expr State Event Val]

/-- The state interpretation is given the state, the events so far and the pool. -/
example (σ : State) (es : List Event) (tp : ThreadPool Expr) : iProp B GF :=
  stateInterp σ es tp

/-- The postcondition of forked threads mentions neither expressions nor states: it is reached
through the instance, or with the language written. -/
example (i : ThreadId) (v : Val) : L.forkPost i v = forkPost Expr State i v :=
  rfl

/-- A configuration: a thread, a mask, an expression and a postcondition. -/
example (i : ThreadId) (E : NSet Name) (e : Expr) (Φ : Val → iProp B GF) :
    LConf B GF Expr Val :=
  (i, E, e, Φ)

end Program

/-! ## The order -/

section Order

variable {J₁ J₂ J₃ : LCallSpec B GF Expr Val}

/-- In a tree of unions: a leaf, a union of leaves in another order, and the empty
specification. -/
example : J₂ ≤ J₁ ∪ (J₂ ∪ J₃) ∧ J₃ ∪ J₁ ≤ (J₁ ∪ J₂) ∪ J₃ ∧ (∅ : LCallSpec B GF Expr Val) ≤ J₁ :=
  ⟨LCallSpec.le_trans LCallSpec.le_union_left LCallSpec.le_union_right,
    LCallSpec.union_le LCallSpec.le_union_right
      (LCallSpec.le_trans LCallSpec.le_union_left LCallSpec.le_union_left),
    LCallSpec.empty_le J₁⟩

/-- Unions are monotone on both sides. -/
example (h : J₁ ≤ J₂) : J₁ ∪ J₃ ≤ J₂ ∪ J₃ :=
  LCallSpec.union_mono h (LCallSpec.le_refl J₃)

/-- The specification of a union is the disjunction of the two, by definition. -/
example {W : LConf B GF Expr Val → iProp B GF} {i : ThreadId} {E : NSet Name} {e : Expr}
    {Q : Val → iProp B GF} :
    (J₁ ∪ (∅ : LCallSpec B GF Expr Val)).spec W i E e Q = iprop(J₁.spec W i E e Q ∨ False) := by
  rw [LCallSpec.union_spec, LCallSpec.empty_spec]

end Order

/-! ## A higher-order operation -/

/-- A higher-order operation `op`: the caller hands over the callback `f` with its postcondition
`Φ` as client code, the family `W` at the configuration of the callback, in the precondition. Its
specification is a structure, not `triples`, whose preconditions do not read the family; it is
monotone in the family as the precondition is. -/
example (op : Expr → Expr) : LCallSpec B GF Expr Val where
  spec W i _ e Q := iprop(∃ (f : Expr) (Φ : Val → iProp B GF), W (i, ⊤, f, Φ) ∗
    ⌜op f = e ∧ toVal e = none⌝ ∗ ∀ v, Q v)
  mono _ _ h i _ _ _ := exists_mono fun f => exists_mono fun Φ => sep_mono_left (h (i, ⊤, f, Φ))
  wand _ _ _ _ _ _ := by
    iintro ⟨⟨%f, %Φ, Hf, Hh, HQ⟩, HQ'⟩
    iexists f, Φ
    iframe Hf Hh
    iintro %v
    iapply HQ'
    iapply HQ
  not_value _ _ _ _ _ := exists_elim fun _ => exists_elim fun _ =>
    sep_elim_right.trans (sep_elim_left.trans (pure_mono fun h => h.2))
  mask_mono _ _ _ _ _ _ _ := .rfl

/-! ## An operation given by triples, and its calls -/

section Triples

variable {α : Type} {op : α → Expr} {P : α → ThreadId → iProp B GF}
  {Φ : α → ThreadId → Val → iProp B GF} {W : LConf B GF Expr Val → iProp B GF} {i : ThreadId}
  {E : NSet Name} {Ψ : Val → iProp B GF}

/-- The specification of the operation `op`: from `P a i`, thread `i` gets `v` with `Φ a i v`,
at every mask. -/
abbrev opSpec (op : α → Expr) (P : α → ThreadId → iProp B GF)
    (Φ : α → ThreadId → Val → iProp B GF) : LCallSpec B GF Expr Val :=
  triples P op (fun _ => ∅) Φ

/-- Thread `i` calls `op a` at the top of its expression: the precondition and the continuation
at each returned value make a call (`call_intro`). -/
example (a : α) (hv : toVal (op a) = none) :
    P a i ∗ (∀ v, Φ a i v -∗ W (i, E, ofVal v, Ψ)) ⊢ (opSpec op P Φ).call W (i, E, op a, Ψ) := by
  iintro ⟨HP, HΦ⟩
  iapply LCallSpec.call_intro
  iexists a
  iframe HP HΦ
  ipureintro
  exact ⟨rfl, empty_subset, hv⟩

/-- A call in the evaluation context `K`, at a larger mask, keeping a frame `R` for the
continuation, into a larger specification (`call_bind`, `call_le`). -/
example {J : LCallSpec B GF Expr Val} (K : Ectx) [Language.Context (fill (Expr := Expr) K)]
    {e : Expr} {E' : NSet Name} {R : iProp B GF} {Ψ' : Val → iProp B GF} (hE : E ⊆ E')
    (hW : ∀ e₂, W (i, E, e₂, Ψ) ∗ R ⊢ W (i, E', fill K e₂, Ψ')) :
    (opSpec op P Φ).call W (i, E, e, Ψ) ∗ R ⊢ (opSpec op P Φ ∪ J).call W (i, E', fill K e, Ψ') :=
  (LCallSpec.call_bind K hE hW fun _ => .rfl).trans (LCallSpec.call_le LCallSpec.le_union_left _)

/-- A value is no call. -/
example (v : Val) : (opSpec op P Φ).call W (i, E, ofVal v, Ψ) ⊢ False :=
  LCallSpec.call_not_value

/-- A call of a union is a call of one side; there is no call of `∅`. -/
example {J : LCallSpec B GF Expr Val} (e : Expr) :
    (opSpec op P Φ ∪ (J ∪ ∅)).call W (i, E, e, Ψ) ⊢
      iprop((opSpec op P Φ).call W (i, E, e, Ψ) ∨ J.call W (i, E, e, Ψ)) := by
  refine (LCallSpec.call_union _).1.trans (or_mono .rfl ?_)
  exact (LCallSpec.call_union _).1.trans (or_elim .rfl ((LCallSpec.call_empty _).trans false_elim))

end Triples

/-! ## A family over tokens -/

section Family

variable {α : Type} {tok tok' : α → iProp B GF} {J : α → LCallSpec B GF Expr Val}
  {J' : LCallSpec B GF Expr Val}

/-- A call of a member, with its token, is a call of the family. -/
example (a : α) {W : LConf B GF Expr Val → iProp B GF} {i : ThreadId} {E : NSet Name} {e : Expr}
    {Q : Val → iProp B GF} :
    tok a ∗ (J a).spec W i E e Q ⊢ (LCallSpec.family tok J).spec W i E e Q :=
  LCallSpec.family_intro a

/-- A family whose every member is in `J'` is in `J'`, with a weaker token. -/
example (h : ∀ a, tok a ⊢ tok' a) (hJ : ∀ a, J a ≤ J') : LCallSpec.family tok J ≤ J' :=
  LCallSpec.le_trans (LCallSpec.family_mono h)
    (LCallSpec.family_le fun a _ _ _ _ _ => sep_elim_right.trans (hJ a _ _ _ _ _))

end Family

end LantanaTest.ProgramLogic.WeakestPre.CallSpec

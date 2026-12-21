/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProofMode.Cofix
public import NoStepIndex.ProofMode.Invariants

/-! # Tests of coinduction

Over any language, with the step of a loop as a hypothesis: loops by the laws `glwp_cofix` and
`glwp_cofix_map`, and by the tactic `lwp_cofix` with one generalized variable, none, a generalized
postcondition and a recursive call in a context, a hypothesis that depends on the generalized
variable (`generalizing!`), a mask that changes along the loop, a nested loop (`with g₂ hg`),
a loop with an invariant opened inside, and a loop against a call specification; the errors of
the tactic.
See `Lantana/ProofMode/Cofix.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProofMode.Cofix

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model
open Iris.ProgramLogic (Language EvContext)
open Iris.ProgramLogic.EvContext (fill)
open Iris.ProgramLogic.ToVal (ofVal)
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val} {r g : LConf B GF Expr Val → iProp B GF} {i : ThreadId}
  {E : NSet Name} {Φ : Val → iProp B GF}
variable {A : Type} {I : A → iProp B GF} {f : A → A}

/-! ## Loops by the laws -/

/-- A configuration that steps to itself under `P`, by `glwp_cofix` at the family that holds `P`
at it. -/
example {e : Expr} {P : iProp B GF}
    (hstep : ∀ W : LConf B GF Expr Val → iProp B GF,
      P ∗ (P -∗ W (i, E, e, Φ)) ⊢ lwpPre β d W (i, E, e, Φ)) :
    P ⊢ glwp (Ectx := Ectx) β d J r g i E e Φ := by
  refine Entails.trans (and_intro (pure_intro rfl) .rfl)
    (glwp_cofix (l := fun a => iprop(⌜a = (i, E, e, Φ)⌝ ∧ P)) fun g' _ hl a => ?_)
  iintro ⟨%ha, HP⟩
  subst ha
  iapply lwpPre_glwp
  iapply hstep
  iframe HP
  iintro HP
  iapply glwp_base
  iapply hl (i, E, e, Φ)
  isplit
  · ipureintro
    rfl
  · iexact HP

/-- A loop: one step of `e x` under `I x` reaches `e (f x)` under `I (f x)`, by `glwp_cofix_map`:
the hypothesis of the loop is the entailment `hI`. -/
example {e : A → Expr}
    (hstep : ∀ (W : LConf B GF Expr Val → iProp B GF) x,
      I x ∗ (I (f x) -∗ W (i, E, e (f x), Φ)) ⊢ lwpPre β d W (i, E, e x, Φ)) (x : A) :
    I x ⊢ glwp (Ectx := Ectx) β d J r g i E (e x) Φ := by
  refine glwp_cofix_map (i := fun _ => i) (E := fun _ => E) (Φ := fun _ => Φ)
    (fun g' _ hI x => ?_) x
  iintro HI
  iapply lwpPre_glwp
  iapply hstep
  iframe HI
  iintro HI
  iapply glwp_base
  iapply hI $$ HI

/-! ## Loops by the tactic -/

/-- One generalized variable: the goal is at a new guarded hypothesis `g'`, and `IH` at `g' g'`. -/
example {e : A → Expr}
    (hstep : ∀ (W : LConf B GF Expr Val → iProp B GF) x,
      I x ∗ (I (f x) -∗ W (i, E, e (f x), Φ)) ⊢ lwpPre β d W (i, E, e x, Φ)) (x : A) :
    I x ⊢ plwp (Ectx := Ectx) β d J g i E (e x) Φ := by
  iintro HI
  lwp_cofix as IH generalizing %x
  guard_hyp hg : ∀ a, g a ⊢ g' a
  iapply lwpPre_glwp
  iapply hstep
  iframe HI
  iintro HI
  iapply IH $$ %(f x) HI

/-- No generalized variable, with an intuitionistic hypothesis that stays. -/
example {e : Expr} {P : iProp B GF} (x : A)
    (hstep : ∀ W : LConf B GF Expr Val → iProp B GF,
      □ P ∗ I x ∗ (I x -∗ W (i, E, e, Φ)) ⊢ lwpPre β d W (i, E, e, Φ)) :
    □ P ∗ I x ⊢ glwp (Ectx := Ectx) β d J r g i E e Φ := by
  iintro ⟨#HP, HI⟩
  lwp_cofix as IH
  iapply lwpPre_glwp
  iapply hstep
  iframe HP HI
  iintro HI
  iapply IH $$ HI

/-- A recursive call in the context `K`: the postcondition is generalized, and `IH` is used at
the postcondition that `glwp_bind` gives. -/
example {Φ Q : Val → iProp B GF} {e : A → Expr} (K : Ectx)
    [Language.Context (fill (Expr := Expr) K)]
    (hstep : ∀ (W : LConf B GF Expr Val → iProp B GF) Φ x,
      I x ∗ (I (f x) -∗ W (i, E, fill K (e (f x)), Φ)) ⊢ lwpPre β d W (i, E, e x, Φ))
    (hK : ∀ v, Q v ⊢ plwp β d J ⊥ i E (fill K (ofVal v)) Q) (x : A) :
    I x ∗ (∀ v, Q v -∗ Φ v) ⊢ plwp β d J ⊥ i E (e x) Φ := by
  iintro ⟨HI, HΦ⟩
  lwp_cofix as IH generalizing %Φ %x
  iapply lwpPre_glwp
  iapply hstep
  iframe HI
  iintro HI
  iapply glwp_bind K
  iapply IH $$ %_ %(f x) HI
  iintro %v HQ
  iapply glwp_wand
  isplitl [HQ]
  · iapply glwp_of_plwp_bot
    iapply hK $$ HQ
  · iexact HΦ

/-- A hypothesis that depends on the generalized variable: `generalizing!` reverts it too, and
`IH` takes it. -/
example {p : A → Prop} {e : A → Expr}
    (hstep : ∀ (W : LConf B GF Expr Val → iProp B GF) x, p x →
      I x ∗ (I (f x) -∗ W (i, E, e (f x), Φ)) ⊢ lwpPre β d W (i, E, e x, Φ))
    (hf : ∀ x, p x → p (f x)) (x : A) (hx : p x) :
    I x ⊢ plwp (Ectx := Ectx) β d J ⊥ i E (e x) Φ := by
  iintro HI
  lwp_cofix as IH generalizing! %x
  iapply lwpPre_glwp
  iapply hstep _ x hx
  iframe HI
  iintro HI
  iapply IH $$ %(f x) %(hf x hx) HI

/-- The mask changes along the loop: the configuration is any. -/
example {e : A → Expr} {M : A → NSet Name}
    (hstep : ∀ (W : LConf B GF Expr Val → iProp B GF) x,
      I x ∗ (I (f x) -∗ W (i, M (f x), e (f x), Φ)) ⊢ lwpPre β d W (i, M x, e x, Φ)) (x : A) :
    I x ⊢ plwp (Ectx := Ectx) β d J ⊥ i (M x) (e x) Φ := by
  iintro HI
  lwp_cofix as IH generalizing %x
  iapply lwpPre_glwp
  iapply hstep
  iframe HI
  iintro HI
  iapply IH $$ %(f x) HI

/-- A loop nested in a loop: the inner loop's exit restarts the outer one, whose `IH₁` is at the
guarded hypothesis of the outer loop and is restated at the inner one by `glwp_hyp_mono hg hg`. -/
example {Jx : A → iProp B GF} {eo ei : A → Expr}
    (hout : ∀ (W : LConf B GF Expr Val → iProp B GF) x,
      I x ∗ (Jx x -∗ W (i, E, ei x, Φ)) ⊢ lwpPre β d W (i, E, eo x, Φ))
    (hin : ∀ (W : LConf B GF Expr Val → iProp B GF) x,
      Jx x ∗ ((Jx x -∗ W (i, E, ei x, Φ)) ∧ (I (f x) -∗ W (i, E, eo (f x), Φ))) ⊢
        lwpPre β d W (i, E, ei x, Φ)) (x : A) :
    I x ⊢ plwp (Ectx := Ectx) β d J g i E (eo x) Φ := by
  iintro HI
  lwp_cofix as IH₁ generalizing %x
  iapply lwpPre_glwp
  iapply hout
  iframe HI
  iintro HJ
  lwp_cofix as IH₂ with g₂ hg
  guard_hyp hg : ∀ a, g' a ⊢ g₂ a
  iapply lwpPre_glwp
  iapply hin
  iframe HJ
  isplit
  · iintro HJ
    iapply IH₂ $$ HJ
  · iintro HI
    iapply glwp_hyp_mono hg hg
    iapply IH₁ $$ %(f x) HI

/-! ## A loop with an invariant opened inside -/

section Invariant

variable [NativeLabel U] {D : (r : Ordinal.{2}) → LabelAt B GF U r → iProp B GF} [ReadsNative D]

/-- The body runs the atomic `a x` inside the invariant `invP ↑N P`, in the context `K`: the goal
at the inner mask is against `∅` with no hypothesis, and its postcondition keeps the guarded
hypothesis of the loop. -/
example {Q : A → Val → iProp B GF} {a : A → Expr} (K : Ectx)
    [Language.Context (fill (Expr := Expr) K)]
    [∀ x, Language.Atomic (State := State) .WeaklyAtomic (a x)]
    (N : Namespace) (hN : ↑N ⊆ E) (P : iProp B GF) {t : Ordinal.{2}} [HasRank P t] [RankIn t β]
    (hatom : ∀ x (Ψ : Val → iProp B GF),
      P ∗ I x ⊢ (∀ v, P -∗ Q x v -∗ Ψ v) -∗ plwp β (dec D) ∅ ⊥ i (E \ ↑N) (a x) Ψ)
    (hstep : ∀ (W : LConf B GF Expr Val → iProp B GF) x v,
      Q x v ∗ (I (f x) -∗ W (i, E, fill K (a (f x)), Φ)) ⊢
        lwpPre β (dec D) W (i, E, fill K (ofVal v), Φ)) :
    invP ↑N P ⊢ ∀ x, I x -∗ plwp β (dec D) J ⊥ i E (fill K (a x)) Φ := by
  iintro #Hinv
  lwp_cofix as IH
  iintro %x HI
  iapply glwp_bind K
  iinv Hinv with HP
  iapply hatom $$ [HP HI]
  · iframe
  iintro %v HP HQ
  imodintro
  iframe HP
  iapply lwpPre_glwp
  iapply hstep
  iframe HQ
  iintro HI
  iapply IH $$ %(f x) HI

end Invariant

/-! ## A loop against a call specification -/

/-- A step of the loop is a call of `J` whose continuation is the loop again. -/
example {e : A → Expr}
    (hcall : ∀ (W : LConf B GF Expr Val → iProp B GF) x,
      I x ∗ (I (f x) -∗ W (i, E, e (f x), Φ)) ⊢ J.call W (i, E, e x, Φ)) (x : A) :
    I x ⊢ plwp (Ectx := Ectx) β d J ⊥ i E (e x) Φ := by
  iintro HI
  lwp_cofix as IH generalizing %x
  iapply call_glwp
  iapply hcall
  iframe HI
  iintro HI
  iapply IH $$ %(f x) HI

/-! ## Errors -/

/-- error: lwp_cofix: iprop(True) is not a telescope of universal quantifiers and wands that ends
in a weakest precondition whose hypotheses are those of every configuration -/
#guard_msgs in
example : ⊢@{iProp B GF} iprop(True) := by
  lwp_cofix as IH

end LantanaTest.ProofMode.Cofix

end

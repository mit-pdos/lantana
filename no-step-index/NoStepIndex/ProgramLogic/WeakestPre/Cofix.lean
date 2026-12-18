module

public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre

/-! # Coinduction in the proof mode

The coinduction of the weakest precondition (`gwp_cofix`) in the form of Iris's Löb induction, for
the tactic `wp_cofix` of `HeapLang/Tactics.lean`. A goal `Δ ⊢ Q` whose context `Δ` is
intuitionistic and whose conclusion `Q` is a telescope `∀ x, H x -∗ gwp β d J r g (E x) (e x)
(Φ x)` of universal quantifiers and wands that ends in a weakest precondition (`IntoCofix`; the
hypotheses `r g` are those of every configuration of the telescope) holds if, at every guarded
hypothesis `g'` that contains `g`, the telescope at the hypotheses `r g'` follows from `Δ` and the
coinduction hypothesis, the telescope at `g' g'` (`tac_gwp_cofix`). The coinduction hypothesis
proves the weakest preconditions at `g' g'`, the hypotheses that a step leaves: as Iris's Löb
hypothesis `▷ Q`, it is usable after a step.

## Main statements
`IntoCofix`, `tac_gwp_cofix` -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode
open Iris.ProgramLogic
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]

/-- `Q` is a telescope of universal quantifiers and wands that ends in the weakest precondition
`gwp β d J r g E e Φ` of the language `Λ`: `W r' g'` is the telescope at the hypotheses `r' g'`,
and `P a` the premises of the telescope at the configuration `a`. -/
class IntoCofix {U : outParam (Type 1 → Type 1)} [IU : InvIn GF U]
    {Expr : outParam (Type _)} {State : outParam (Type _)} {Obs : outParam (Type _)}
    {Val : outParam (Type _)}
    [Λ : Language Expr State Obs Val] [PG : ProgramG B GF State Val]
    (Q : iProp B GF) (β : outParam (Bound Ordinal.{0}))
    (d : outParam (Label Ordinal.{0} B GF U → iProp B GF))
    (J : outParam (CallSpec B GF Expr Val)) (r g : outParam (Conf B GF Expr Val → iProp B GF))
    (P : outParam (Conf B GF Expr Val → iProp B GF))
    (W : outParam ((Conf B GF Expr Val → iProp B GF) → (Conf B GF Expr Val → iProp B GF) →
      iProp B GF)) : Prop where
  /-- `Q` is the telescope at its hypotheses. -/
  into_cofix_self : Q ⊣⊢ W r g
  /-- The telescope at `r' g'` is the weakest precondition at `r' g'` of the configurations of its
  premises. -/
  into_cofix : ∀ r' g', W r' g' ⊣⊢
    ∀ a, P a -∗ @gwpConf B _ GF _ U IU Expr State Obs Val Λ PG β d J r' g' a

variable {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr : Type _} {State : Type _} {Obs : Type _} {Val : Type _}
  [Language Expr State Obs Val] [ProgramG B GF State Val]
  {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J : CallSpec B GF Expr Val} {r g : Conf B GF Expr Val → iProp B GF}
  {P : Conf B GF Expr Val → iProp B GF}
  {W : (Conf B GF Expr Val → iProp B GF) → (Conf B GF Expr Val → iProp B GF) → iProp B GF}

/-- The weakest precondition is the telescope with no premise but its configuration. -/
instance intoCofix_gwp (E : NSet Name) (e : Expr) (Φ : Val → iProp B GF) :
    IntoCofix (gwp β d J r g E e Φ) β d J r g (fun a => iprop(⌜a = (E, e, Φ)⌝))
      (fun r' g' => gwp β d J r' g' E e Φ) where
  into_cofix_self := .rfl
  into_cofix r' g' := by
    constructor
    · iintro H %a %ha
      subst ha
      iexact H
    · iintro H
      iapply H $$ %(E, e, Φ)
      ipureintro
      rfl

/-- A wand adds its premise. -/
instance intoCofix_wand {H Q : iProp B GF} [h : IntoCofix Q β d J r g P W] :
    IntoCofix iprop(H -∗ Q) β d J r g (fun a => iprop(H ∗ P a))
      (fun r' g' => iprop(H -∗ W r' g')) where
  into_cofix_self := wand_congr .rfl h.into_cofix_self
  into_cofix r' g' := by
    constructor
    · iintro H' %a ⟨HH, HP⟩
      iapply (h.into_cofix r' g').1 $$ [H' HH] HP
      iapply H' $$ HH
    · iintro H' HH
      iapply (h.into_cofix r' g').2
      iintro %a HP
      iapply H' $$ %a [HH HP]
      iframe

/-- A universal quantifier adds its variable. -/
instance intoCofix_forall {X : Sort _} {Q : X → iProp B GF}
    {P : X → Conf B GF Expr Val → iProp B GF}
    {W : X → (Conf B GF Expr Val → iProp B GF) → (Conf B GF Expr Val → iProp B GF) → iProp B GF}
    [h : ∀ x, IntoCofix (Q x) β d J r g (P x) (W x)] :
    IntoCofix iprop(∀ x, Q x) β d J r g (fun a => iprop(∃ x, P x a))
      (fun r' g' => iprop(∀ x, W x r' g')) where
  into_cofix_self := forall_congr fun x => (h x).into_cofix_self
  into_cofix r' g' := by
    constructor
    · iintro H %a ⟨%x, HP⟩
      iapply ((h x).into_cofix r' g').1 $$ [H] HP
      iapply H
    · iintro H %x
      iapply ((h x).into_cofix r' g').2
      iintro %a HP
      iapply H $$ %a
      iexists x
      iexact HP

/-- Coinduction in the form of Löb induction: an intuitionistic context `Δ` proves the telescope
`Q` if, at every guarded hypothesis `g'` that contains `g`, it proves the telescope at `r g'`
from the coinduction hypothesis, the telescope at `g' g'`. -/
theorem tac_gwp_cofix {Q Δ : iProp B GF} [h : IntoCofix Q β d J r g P W]
    (hΔ : Δ ⊢ □ Δ)
    (hstep : ∀ g' : Conf B GF Expr Val → iProp B GF, (∀ a, g a ⊢ g' a) →
      Δ ⊢ □ W g' g' -∗ W r g') :
    Δ ⊢ Q := by
  have hcofix : ∀ a, iprop(□ Δ ∗ P a) ⊢ gwpConf β d J r g a := fun a =>
    gwp_cofix (l := fun a => iprop(□ Δ ∗ P a)) (E := a.1) (e := a.2.1) (Φ := a.2.2)
      (fun g' hg hl a => by
        have hIH : iprop(□ Δ) ⊢ iprop(□ W g' g') := by
          refine intuitionistically_intro_intuitionistically ?_
          refine Entails.trans ?_ (h.into_cofix g' g').2
          iintro #HΔ %a HP
          iapply gwp_base
          iapply hl a
          iframe HΔ HP
        have hW : iprop(□ Δ) ⊢ W r g' := by
          iintro #HΔ
          iapply (hstep g' hg)
          · iexact HΔ
          · iapply hIH
            iexact HΔ
        iintro ⟨#HΔ, HP⟩
        iapply (h.into_cofix r g').1 $$ [] HP
        iapply hW
        iexact HΔ)
  refine hΔ.trans (Entails.trans ?_ h.into_cofix_self.2)
  refine Entails.trans ?_ (h.into_cofix r g).2
  iintro #HΔ %a HP
  iapply hcofix a
  iframe HΔ HP

end NoStepIndex

end

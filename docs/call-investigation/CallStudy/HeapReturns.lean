import CallStudy.Returns
import NoStepIndex.HeapLang.Basic

/-! Abstract calls in HeapLang return only finitely often in a row. -/

noncomputable section
namespace NoStepIndex.CallStudy.HeapReturns
open Iris BI Iris.ProgramLogic Iris.ProgramLogic.Language Iris.HeapLang
open Iris.ProgramLogic.EctxItemLanguage
open ToVal (ofVal)
open Ordinals (Ordinal)

section General
variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1}
  {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  {C : Type _} {A : Claims B GF U Expr Val C}

theorem wf_of_measure (μ : Expr → Nat) (h : ∀ next now, Returns A next now → μ next < μ now) :
    WellFounded (Returns A) :=
  Subrelation.wf (h _ _) (measure μ).wf

/-- `Returns` through the contexts in the class `P` only. -/
def ReturnsIn (P : (Expr → Expr) → Prop) (A : Claims B GF U Expr Val C) (next now : Expr) : Prop :=
  ∃ (c : C) (K : Expr → Expr) (w : Val), P K ∧ Context K ∧ toVal (A.expr c) = none ∧
    now = K (A.expr c) ∧ next = K (ofVal w)

theorem returnsIn_true : ReturnsIn (fun _ => True) A = Returns A := by
  funext next now
  simp only [ReturnsIn, Returns, true_and]

theorem ReturnsIn.mono {P Q : (Expr → Expr) → Prop} (h : ∀ K, Context K → P K → Q K)
    {next now : Expr} : ReturnsIn P A next now → ReturnsIn Q A next now :=
  fun ⟨c, K, w, hP, hK, hr⟩ => ⟨c, K, w, h K hK hP, hK, hr⟩

end General

/-- The number of expression constructors outside values. -/
def nodes : Exp → Nat
  | .val _ => 0
  | .var _ | .newProph => 1
  | .rec_ _ _ e | .unop _ e | .fst e | .snd e | .injL e | .injR e | .free e | .load e
  | .fork e => 1 + nodes e
  | .app e₁ e₂ | .binop _ e₁ e₂ | .pair e₁ e₂ | .allocN e₁ e₂ | .store e₁ e₂ | .xchg e₁ e₂
  | .faa e₁ e₂ => 1 + nodes e₁ + nodes e₂
  | .if e₀ e₁ e₂ | .case e₀ e₁ e₂ | .cmpXchg e₀ e₁ e₂ | .resolve e₀ e₁ e₂ =>
    1 + nodes e₀ + nodes e₁ + nodes e₂

theorem nodes_pos {e : Exp} (h : toVal e = none) : 0 < nodes e := by
  cases e <;> first | contradiction | (simp only [nodes]; omega)

theorem nodes_fillItem (Ki : ECtxItem) (e : Exp) (w : Val) :
    nodes (Ki.fill e) = nodes (Ki.fill (.ofVal w)) + nodes e := by
  induction Ki <;> simp only [ECtxItem.fill, nodes, Exp.ofVal] at * <;> omega

theorem nodes_fill (Ks : List ECtxItem) (e : Exp) (w : Val) :
    nodes (fill Ks e) = nodes (fill Ks (ofVal w : Exp)) + nodes e := by
  induction Ks generalizing e with
  | nil => exact (Nat.zero_add _).symm
  | cons Ki Ks ih =>
    have := nodes_fillItem Ki e w
    have h₁ := ih (Ki.fill e)
    have h₂ := ih (Ki.fill (.ofVal w))
    change nodes (fill Ks (Ki.fill e)) = nodes (fill Ks (Ki.fill (.ofVal w))) + _
    omega

section HeapLang
variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} {C : Type _} {A : Claims B GF U Exp Val C}

theorem wf_fill : WellFounded (ReturnsIn (fun K => ∃ Ks : List ECtxItem, K = fill Ks) A) := by
  refine Subrelation.wf ?_ (measure nodes).wf
  rintro _ _ ⟨c, _, w, ⟨Ks, rfl⟩, -, hn, rfl, rfl⟩
  have := nodes_fill Ks (A.expr c) w
  have := nodes_pos hn
  change nodes _ < nodes _
  omega

theorem wf_of_contexts_fill (h : ∀ K : Exp → Exp, Context K → ∃ Ks : List ECtxItem, K = fill Ks) :
    WellFounded (Returns A) := by
  rw [← returnsIn_true]
  exact Subrelation.wf (ReturnsIn.mono fun K hK _ => h K hK) wf_fill

theorem direct_eq_valid_of_contexts_fill [InvIn GF U] [ProgramG B GF State Val] {β : Bound Ordinal.{0}}
    (h : ∀ K : Exp → Exp, Context K → ∃ Ks : List ECtxItem, K = fill Ks) :
    direct A β = valid A β :=
  direct_eq_valid (wf_of_contexts_fill h)

end HeapLang
end NoStepIndex.CallStudy.HeapReturns

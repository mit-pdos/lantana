/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Formula.TemporalRules
public import Lantana.ProofMode.CodeBinders
public import Lantana.ProofMode.Guarantee
public import Lantana.ProofMode.Temporal
public import Lantana.Lib.Token
public import Lantana.Prelude.Ordinal

/-! # Tests of the rules of the temporal formulas over codes

At a level of Lantana's universes with handles and the standard connectives, given as a variable,
over any language, with no guarantee and no equation of the decoder written: an always over a code
with a binder over data allocated and its guarantee read; an always registered with a chosen
property, allocated and registered with the guarantee of that property, opened by `iinv`, its
guarantee read and inferred, inside the code of another always, and an always as its instance at the
canonical property; an until allocated with a new obligation and discharged; a finally allocated and
stored in an always, and discharged; the invariant of an obligation allocated and opened; and the
guarantee of the shape of the flag, an always of an until or a discharge, by the guarantee rules. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.Formula.TemporalRules
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex Formula Lantana
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  [Connectives L (Ty.El (Ops := TyOps.none.{2}))] [Component (GenMap TokenR) B]
  {Idx : Type} [ModelIn Idx B] {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  {s s' t : Ordinal.{0}} (N N' : Namespace) (G : L.Know)

/-! ## An always over a code with a binder -/

section Always
variable (γ : GName)

/-- A token and a number under a binder. -/
abbrev cell : Code L := code(∃ n : Nat, ⌜n = 0⌝ ∗ token γ)

/-- The always is allocated from the meaning of its code. -/
example : token γ ⊢ L.mupdAt G ⊤ ⊤ (L.alwaysI s N (cell γ)) := by
  iintro Ht
  iapply Level.alwaysI_alloc
  iexists 0
  iframe Ht
  ipureintro
  rfl

/-- Its guarantee at a higher level: the canonical property of its code at every position. -/
example (hst : s < t) :
    ⊢ L.guarAt G t (L.alwaysI s N (cell (L := L) γ)) (□ₜ L.canon s (cell γ)) :=
  Level.guar_alwaysI hst

/-- An always registered from the handle of its code. -/
example : (cell (L := L) γ).handle ↑N ⊢ L.mupdAt G ⊤ ⊤ (L.alwaysI s N (cell γ)) :=
  Level.alwaysI_register

end Always

/-! ## An always registered with a chosen property

The content is the obligation `k` still assigned or the state fact `PA`. Once `k` is discharged,
the content guarantees the state atom of `PA`, and the always is registered with it in place of
the canonical property of its code. -/

section AlwaysAs
variable [FragmentIn handles.{3} S] [Handles L] {φ : State → ThreadPool Expr → Prop}
  (PA : iProp B GF) [HasRank PA Rank.zero] [StateFact PA φ] (k : OblId)

/-- The obligation `k` still assigned, or the state fact `PA`. -/
abbrev pending : Code L := code(Obl.assigned k 1 ∨ PA)

/-- Allocated from the fact, registered with its state atom: with `k` discharged, the content
guarantees it. -/
example : Obl.discharged k ⊢ PA -∗
    L.mupdAt G ⊤ ⊤ (L.alwaysIAs s N (pending (L := L) PA k) (.state φ)) := by
  iintro #D HA
  iapply Level.alwaysIAs_alloc $$ [] [HA]
  · iapply guarAt_or_excl _ _ _ ?_ $$ D
    · iintro ⟨#D, Oa⟩
      iapply Obl.assigned_discharged_false k 1 $$ Oa D
    · iapply guarAt_stateFact
  · iright
    iexact HA

/-- Registered from the handle of its code. -/
example : (pending (L := L) PA k).handle ↑N ⊢ Obl.discharged k -∗
    L.mupdAt G ⊤ ⊤ (L.alwaysIAs s N (pending PA k) (.state φ)) := by
  iintro #H #D
  iapply Level.alwaysIAs_register $$ H
  iapply guarAt_or_excl _ _ _ ?_ $$ D
  · iintro ⟨#D, Oa⟩
    iapply Obl.assigned_discharged_false k 1 $$ Oa D
  · iapply guarAt_stateFact

/-- `iinv` opens it at the meaning of its code, whatever the property it is registered with. -/
example (T : TrProp (EventCfg Expr State Event)) :
    L.alwaysIAs s N (pending (L := L) PA k) T ⊢ Obl.discharged k -∗ L.fupdAt G ⊤ ⊤ iprop(True) := by
  iintro #H #D
  iinv H with (Oa | HA) Hclose
  · iexfalso
    iapply Obl.assigned_discharged_false k 1 $$ Oa D
  · imod Hclose $$ [HA]
    · iright
      iexact HA
    imodintro
    ipureintro
    trivial

/-- Its guarantee, by the rule and by inference: the always of its property. -/
example (hst : s < t) :
    ⊢ L.guarAt G t (L.alwaysIAs s N (pending (L := L) PA k) (.state φ)) (□ₜ .state φ) :=
  Level.guar_alwaysIAs hst

example :
    TrProp.inferredAt L.bound (L.dec G) 2 (L.alwaysIAs 1 N (pending (L := L) PA k) (.state φ)) =
      □ₜ TrProp.state φ :=
  rfl

/-- It has a code, and stands in the code of an always, whose guarantee is inferred through it. -/
example (T : TrProp (EventCfg Expr State Event)) :
    HasCode L (L.alwaysIAs s N (pending (L := L) PA k) T) :=
  inferInstance

example : ⊢ L.guarAt G 3 (L.alwaysI 2 N' code(L.alwaysIAs 1 N (pending PA k) (.state φ)))
    (□ₜ □ₜ TrProp.state φ) :=
  GuarOfAt.guar_of

/-- An always is the always registered with the canonical property of its code. -/
example (p : Code L) : L.alwaysI s N p = L.alwaysIAs s N p (L.canon s p) :=
  L.alwaysI_eq s N p

end AlwaysAs

/-! ## An until registered with chosen trace properties -/

section UntilAs
variable [FragmentIn handles.{3} S] [Handles L] (k : OblId) (q : Qp) (p p' : Code L)
  (T₁ T₂ : TrProp (EventCfg Expr State Event))

/-- An until is the until of its left code registered with the canonical properties of its
codes. -/
example : L.untilI s N k q p p' = L.untilIAs s N k q p (L.canon s p) (L.canon s p') :=
  L.untilI_eq s N k q p p'

/-- Allocated from the whole assignment of `k`, the meaning of the left code and the guarantee of
the left property by it. -/
example {P : L.PredK} [p.Means P] : Obl.assigned k 1 ⊢ L.guarAt G s (P G) T₁ -∗ P G -∗
    L.mupdAt G ⊤ ⊤ iprop(Obl.assigned k (Qp.half 1) ∗ L.untilIPersAs s N k p T₁ T₂) :=
  Level.untilIPersAs_init s N p T₁ T₂

/-- Its guarantee: the until of the two properties it is registered with. -/
example (hst : s < t) : ⊢ L.guarAt G t (L.untilIAs s N k q p T₁ T₂) (T₁ Uₜ T₂) :=
  Level.guar_untilIAs hst

/-- It has a code, and so does its persistent part. -/
example : HasCode L (L.untilIAs s N k q p T₁ T₂) :=
  inferInstance

example : HasCode L (L.untilIPersAs s N k p T₁ T₂) :=
  inferInstance

end UntilAs

/-! ## An until, allocated and discharged -/

/-- A new obligation below `par` becomes an until of the codes `a` and `b`, which is discharged
with the meaning of `b`; the meaning of `a` comes back. -/
example (par : Parent) (K D : OblIds) (ℓ : Layer) (μ : Measure) (a b : Code L) :
    Par.le par ℓ ⊢ Par.kids par K -∗ Par.bill par D -∗ a.pred G -∗ b.pred G -∗
      L.mupdAt G ⊤ ⊤ iprop(∃ k, Obl.discharged k ∗ a.pred G ∗ b.pred G) := by
  iintro Hl Kp HD Ha Hb
  imod Level.untilI_alloc par K D ℓ μ $$ Hl Kp HD with ⟨%k, %-, Kp, -, Kk, -, -, U⟩
  imod U $$ %⊤ %s %N %a %b Ha with U
  imod Level.untilI_discharge_mupd (E := ⊤) (P := a.pred) (Q := b.pred) par (K.insert k)
    Std.ExtTreeSet.mem_insert_self $$ Kp Kk U Hb with ⟨Ha, Hb, -, #D⟩
  imodintro
  iexists k
  iframe D Ha Hb

/-- The until's left meaning, read and put back. -/
example (k : OblId) (q : Qp) (a b : Code L) :
    L.untilI s N k q a b ⊢ L.fupdAt G ⊤ ⊤ (L.untilI s N k q a b) := by
  iintro U
  imod Level.untilI_acc (E := ⊤) (P := a.pred) $$ U with ⟨Ha, Hclose⟩
  iapply Hclose $$ Ha

/-! ## A finally stored in an always -/

section Finally
variable [FragmentIn handles.{3} S] [Handles L] (k : OblId) (b : Code L)

/-- A promise: a finally on `k`, or the discharge of `k`. -/
abbrev promise : Code L := code(L.finallyI s' N' k 1 b ∨ Obl.discharged k)

/-- The finally is made from the whole assignment of `k` and stored in an always. -/
example : Obl.assigned k 1 ⊢ L.mupdAt G ⊤ ⊤ (L.alwaysI s N (promise (s' := s') N' k b)) := by
  iintro Oa
  imod Level.finallyI_init s' N' b (E := ⊤) $$ Oa with F
  iapply Level.alwaysI_alloc
  ileft
  iexact F

/-- The finally on `k`, discharged with its right meaning: `k` leaves the children of its parent,
discharged. -/
example (par : Parent) (K : OblIds) (hk : k ∈ K) (Q : L.PredK) [b.Means Q] :
    L.finallyI s' N' k 1 b ∗ Par.kids par K ∗ oblKids k ∅ ∗ Q G ⊢
      L.mupdAt G ⊤ ⊤ iprop(Par.kids par (K.erase k) ∗ Obl.discharged k) := by
  iintro ⟨U, Kp, Kk, HQ⟩
  imod Level.finallyI_discharge (G := G) (E := ⊤) $$ U with H
  imod H $$ %par %K %hk Kp Kk HQ %(⊤ \ ↑N') with H
  imod H with ⟨-, Kp, D⟩
  imodintro
  iframe Kp D

/-- An always over a finally of some obligation guarantees "infinitely often" the canonical
property of the finally's code; the guarantee is inferred. -/
example (q : Qp) (p : Code L) :
    ⊢ L.guarAt G (Rank.succ (Rank.succ s))
      (L.alwaysI (Rank.succ s) N code(∃ k : OblId, L.finallyI s N' k q p))
      (□ₜ ◇ₜ L.canon s p) :=
  IntoGuarAt.into_guar

end Finally

/-! ## The invariant of an obligation -/

section OblInv
variable (k : OblId) (γ : GName) (b : Code L)

/-- Allocated from half of the assignment and the left meaning, then opened with the other half,
which pins the assigned branch, and closed again. -/
example : Obl.assigned k 1 ∗ token γ ⊢
    L.fupdAt G ⊤ ⊤ iprop(L.oblInv N k (cell γ) b ∗ Obl.assigned k (Qp.half 1)) := by
  iintro ⟨Oa, Ht⟩
  icases (Obl.assigned_halves k).mp $$ Oa with ⟨Oa, Oa'⟩
  imod Level.oblInv_alloc_assigned (E := ⊤) N k (cell γ) b $$ Oa [Ht] with #I
  · iexists 0
    iframe Ht
    ipureintro
    rfl
  imod Level.oblInv_acc_assigned (E := ⊤) (Q := b.pred) $$ I with H
  icases H $$ %(Qp.half 1) Oa' with ⟨⟨Oa', Oa, Hc⟩, Hclose⟩
  imod Hclose $$ [Oa Hc] with -
  · iapply (Obl.variant_unfold k _ _).2
    ileft
    iframe Oa Hc
  imodintro
  iframe I Oa'

end OblInv

/-! ## The guarantee of the flag

An always at the level `s'` of an until at the level `s` of `PA` and `PB`, or the discharge with
`PB`, where `PA` and `PB` determine state predicates. -/

section Flag
variable [FragmentIn handles.{3} S] [Handles L] {φ ψ : State → ThreadPool Expr → Prop}
  (PA PB : iProp B GF) [HasRank PA Rank.zero] [HasRank PB Rank.zero] [StateFact PA φ]
  [StateFact PB ψ] (k : OblId) (q : Qp)

/-- The content of the flag. -/
abbrev flag : Code L := code(L.untilI s N' k q PA PB ∨ Obl.discharged k ∗ PB)

/-- The flag's guarantee by the rules: the until's from the state facts at every knowledge, the
discharge's from `True` and the state fact. -/
example (hs : s < s') (ht : s' < t) :
    ⊢ L.guarAt G t (L.alwaysI s' N (flag (L := L) (s := s) N' PA PB k q))
      (□ₜ ((TrProp.state φ Uₜ TrProp.state ψ) ∨ₜ (⌜True⌝ₜ ∧ₜ TrProp.state ψ))) := by
  refine Level.guar_alwaysI_valid ht fun G => ?_
  iapply guarAt_or $$ [] []
  · iapply Level.guar_untilI_valid hs (fun _ => guarAt_stateFact PA φ)
      (fun _ => guarAt_stateFact PB ψ)
  · iapply guarAt_sep $$ [] []
    · iapply guarAt_true
    · iapply guarAt_stateFact

end Flag

end LantanaTest.ProgramLogic.Formula.TemporalRules

end

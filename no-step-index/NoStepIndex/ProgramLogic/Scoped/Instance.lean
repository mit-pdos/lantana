module

public import NoStepIndex.ProgramLogic.Judgment.WeakestPre
public import NoStepIndex.Model.Scoped.Instance

/-! # The program logic over monotone predicates

The judgment `pwp S d J X E e Φ` is generic in its logic `PROP`. This file instantiates it at the
logic of *monotone predicates* `MonPred I PROP` over a preorder `I` of indices, whose ghost state,
decoder `liftDec`, world satisfaction and masked updates are lifted in
`NoStepIndex/Model/Scoped/Instance.lean`. No index is added to the judgment: it is the same `pwp`, at
another logic.

* **The lifted program interface.** `programGMonPred` (low priority): the state interpretation
  and the postcondition of forked threads are embedded. The lemmas below take any instance on
  `MonPred I PROP` together with the class `LiftsProgramG`, which says that it is the embedded
  one. For HeapLang the instance found is `heapLangProgramG` at the lifted heap, which is the
  embedded one (`liftsProgramG_heapLang`, by `rfl`, in `NoStepIndex/HeapLang/Scoped.lean`).
* **The step functional at an index.** For embedded postconditions, it is the base step
  functional at the family of the continuations taken at that index, with a persistent base
  resource carried along (`monPred_at_wpPre_liftDec_elim_frame`, the step case of an
  interpretation of a lifted judgment at an index; with no resource,
  `monPred_at_wpPre_liftDec_elim`), and conversely at every larger index
  (`monPred_at_wpPre_liftDec_intro`).
* **Sanity: closed judgments agree.** A closed base judgment embeds into a closed lifted one
  (`pwp_embed_closed`), and a closed lifted judgment with an embedded postcondition is, at every
  index, a closed base one (`monPred_at_pwp_closed`). Both are direct coinductions (`pwp_coind`).
  Neither direction needs composability or framing: against the empty interface a step of one
  side is a step of the other at the same index. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

/-! ## The lifted program interface -/

section programG

variable {I : BiIndex} {PROP : Type _} [BI PROP] {State Val : Type _}

/-- The program interface of the logic of monotone predicates: the state interpretation and the
postcondition of forked threads are embedded. Low priority: for HeapLang, the instance derived
from the lifted heap (`heapLangProgramG`) is found first; it is the same
(`liftsProgramG_heapLang`). -/
instance (priority := low) programGMonPred [ProgramG PROP State Val] :
    ProgramG (MonPred I PROP) State Val where
  stateInterp σ := iprop(⎡stateInterp (PROP := PROP) σ⎤)
  forkPost v := iprop(⎡forkPost (PROP := PROP) v⎤)

/-- The program interface of `MonPred I PROP` is the embedding of that of `PROP`. -/
class LiftsProgramG (I : BiIndex) (PROP : Type _) [BI PROP] (State Val : Type _)
    [ProgramG PROP State Val] [ProgramG (MonPred I PROP) State Val] : Prop where
  /-- The state interpretation is embedded. -/
  stateInterp_eq : ∀ σ : State,
    stateInterp (PROP := MonPred I PROP) σ = iprop(⎡stateInterp (PROP := PROP) σ⎤)
  /-- The postcondition of forked threads is embedded. -/
  forkPost_eq : (forkPost : Val → MonPred I PROP) = fun v => iprop(⎡forkPost (PROP := PROP) v⎤)

/-- The generic lifted program interface is the embedded one. -/
instance liftsProgramG_monPred [ProgramG PROP State Val] :
    @LiftsProgramG I PROP _ State Val _ programGMonPred :=
  @LiftsProgramG.mk I PROP _ State Val _ programGMonPred (fun _ => rfl) rfl

end programG

/-! ## The step functional at an index -/

section wpPre

variable {I : BiIndex} {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
  [ProgramG (MonPred I PROP) State Val] [LiftsProgramG I PROP State Val]
variable {S : NSet Nm} {d : K → PROP}

/-- The step functional at the lifted decoder, at the index `i`, for an embedded postcondition,
with a persistent frame `R` of the base logic, gives the base step functional at any family `W₀`
that contains the continuations of the lifted one taken at `i` with the frame (with embedded
postconditions; forked threads have the embedded `forkPost`), at the two masks at which the
continuations of a step are: the mask `E` of the reduct and the domain `S` of the forked threads.
This is the step case of a proof by coinduction that interprets a lifted judgment at an index
with resources (`R`) that hold at that index. -/
theorem monPred_at_wpPre_liftDec_elim_frame {R : PROP} [Persistent R]
    {W : NSet Nm × Expr × (Val → MonPred I PROP) → MonPred I PROP}
    {W₀ : NSet Nm × Expr × (Val → PROP) → PROP} {i : I.car} {E : NSet Nm} {e : Expr}
    {Φ : Val → PROP}
    (hWE : ∀ e' (Φ' : Val → PROP),
      R ∗ (W (E, e', fun v => iprop(⎡Φ' v⎤))).monPred_at i ⊢ W₀ (E, e', Φ'))
    (hWS : ∀ e' (Φ' : Val → PROP),
      R ∗ (W (S, e', fun v => iprop(⎡Φ' v⎤))).monPred_at i ⊢ W₀ (S, e', Φ')) :
    R ∗ (wpPre S (liftDec d) W (E, e, fun v => iprop(⎡Φ v⎤))).monPred_at i ⊢
      wpPre S d W₀ (E, e, Φ) := by
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
    exact sep_elim_right.trans (monPred_at_fupd_liftDec i).1
  | none =>
    rw [wpPre_of_toVal_none h, wpPre_of_toVal_none h, LiftsProgramG.forkPost_eq (I := I)]
    simp only [LiftsProgramG.stateInterp_eq (I := I) (PROP := PROP)]
    iintro ⟨#HR, H⟩ %σ HSI
    ispecialize H $$ %σ
    ihave H := MonPred.monPred_wand_force i _ _ $$ H
    ispecialize H $$ HSI
    ihave H := (monPred_at_fupd_liftDec i).1 $$ H
    imod H with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %hstep
    ispecialize H $$ %obs %e₂ %σ₂ %efs %hstep
    ihave H := (monPred_at_fupd_liftDec i).1 $$ H
    imod H with ⟨HSI, H, Hefs⟩
    imodintro
    isplitl [HSI]
    · iexact HSI
    isplitl [H]
    · iapply hWE
      isplitr
      · iexact HR
      · iexact H
    · ihave Hefs := (MonPred.monPred_at_big_sepL i _ efs).1 $$ Hefs
      iapply bigSepL_impl $$ Hefs
      imodintro
      iintro %k %x %_ Hx
      iapply hWS
      isplitr
      · iexact HR
      · iexact Hx

/-- `monPred_at_wpPre_liftDec_elim_frame` with no frame: the step functional at the lifted
decoder, at the index `i`, for an embedded postcondition, gives the base step functional at any
family `W₀` that contains the continuations of the lifted one taken at `i`. -/
theorem monPred_at_wpPre_liftDec_elim
    {W : NSet Nm × Expr × (Val → MonPred I PROP) → MonPred I PROP}
    {W₀ : NSet Nm × Expr × (Val → PROP) → PROP} {i : I.car} {E : NSet Nm} {e : Expr}
    {Φ : Val → PROP}
    (hW : ∀ E' e' (Φ' : Val → PROP),
      (W (E', e', fun v => iprop(⎡Φ' v⎤))).monPred_at i ⊢ W₀ (E', e', Φ')) :
    (wpPre S (liftDec d) W (E, e, fun v => iprop(⎡Φ v⎤))).monPred_at i ⊢
      wpPre S d W₀ (E, e, Φ) :=
  emp_sep.2.trans <| monPred_at_wpPre_liftDec_elim_frame (R := (emp : PROP))
    (fun _ _ => emp_sep.1.trans (hW _ _ _)) (fun _ _ => emp_sep.1.trans (hW _ _ _))

/-- The base step functional at a family `W₀` whose configurations give those of the lifted
family at every index above `i` (with embedded postconditions) gives the step functional at the
lifted decoder, at the index `i`, for the embedded postcondition. -/
theorem monPred_at_wpPre_liftDec_intro
    {W : NSet Nm × Expr × (Val → MonPred I PROP) → MonPred I PROP}
    {W₀ : NSet Nm × Expr × (Val → PROP) → PROP} {i : I.car} {E : NSet Nm} {e : Expr}
    {Φ : Val → PROP}
    (hW : ∀ j, I.rel.le i j → ∀ E' e' (Φ' : Val → PROP),
      W₀ (E', e', Φ') ⊢ (W (E', e', fun v => iprop(⎡Φ' v⎤))).monPred_at j) :
    wpPre S d W₀ (E, e, Φ) ⊢
      (wpPre S (liftDec d) W (E, e, fun v => iprop(⎡Φ v⎤))).monPred_at i := by
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
    exact (monPred_at_fupd_liftDec (S := S) (d := d) (P := iprop(⎡Φ v⎤)) i).2
  | none =>
    rw [wpPre_of_toVal_none h, wpPre_of_toVal_none h, LiftsProgramG.forkPost_eq (I := I)]
    simp only [LiftsProgramG.stateInterp_eq (I := I) (PROP := PROP)]
    iintro H %σ %j %hij HSI
    ihave H := H $$ %σ HSI
    iapply (monPred_at_fupd_liftDec (S := S) (d := d) j).2
    imod H with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %k %hjk %hstep
    ihave H := H $$ %obs %e₂ %σ₂ %efs %hstep
    iapply (monPred_at_fupd_liftDec (S := S) (d := d) k).2
    imod H with ⟨HSI, H, Hefs⟩
    imodintro
    isplitl [HSI]
    · iexact HSI
    have hik : I.rel.le i k := Trans.trans hij hjk
    isplitl [H]
    · iapply hW k hik
      iexact H
    · iapply (MonPred.monPred_at_big_sepL k _ efs).2
      iapply bigSepL_mono fun _ => hW k hik _ _ _
      iexact Hefs

end wpPre

/-! ## Sanity: closed judgments agree -/

section closed

variable {I : BiIndex} {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
  [ProgramG (MonPred I PROP) State Val] [LiftsProgramG I PROP State Val]
variable {S : NSet Nm} {d : K → PROP}

/-- **A closed lifted judgment is, at every index, a closed base judgment**, for an embedded
postcondition: a step of the lifted judgment at the index `i` is a base step whose continuations
are lifted judgments at `i` again (coinduction, at a fixed index). -/
theorem monPred_at_pwp_closed {i : I.car} {E : NSet Nm} {e : Expr} {Φ : Val → PROP} :
    (pwp S (liftDec d) (∅ : Iface (MonPred I PROP) Nm Expr Val) ⊥ E e
      (fun v => iprop(⎡Φ v⎤))).monPred_at i ⊢ pwp S d (∅ : Iface PROP Nm Expr Val) ⊥ E e Φ := by
  refine pwp_coind_bot (X := fun a => (pwp S (liftDec d) (∅ : Iface (MonPred I PROP) Nm Expr Val)
    ⊥ a.1 a.2.1 (fun v => iprop(⎡a.2.2 v⎤))).monPred_at i) ?_
  rintro ⟨E, e, Φ⟩
  refine (entails_at.mp pwp_unfold_bot.1 i).trans ?_
  rw [wpStep_eq, wpStep_eq]
  refine (monPred_at_fupd_liftDec i).1.trans (fupd_mono (or_elim ?_ ?_))
  · exact (monPred_at_wpPre_liftDec_elim fun _ _ _ => .rfl).trans or_intro_l
  · exact false_elim

/-- **A closed base judgment embeds into a closed lifted judgment**, with the embedded
postcondition: a base step is a step of the lifted judgment at every index, whose continuations
are embedded base judgments (coinduction over the configurations with an embedded
postcondition). -/
theorem pwp_embed_closed {E : NSet Nm} {e : Expr} {Φ : Val → PROP} :
    iprop(⎡pwp S d (∅ : Iface PROP Nm Expr Val) ⊥ E e Φ⎤) ⊢
      pwp S (liftDec (I := I) d) (∅ : Iface (MonPred I PROP) Nm Expr Val) ⊥ E e
        (fun v => iprop(⎡Φ v⎤)) := by
  refine Entails.trans ?_ (pwp_coind_bot (X := fun a => iprop(∃ Φ₀ : Val → PROP,
    ⌜a.2.2 = fun v => iprop(⎡Φ₀ v⎤)⌝ ∗ ⎡pwp S d (∅ : Iface PROP Nm Expr Val) ⊥ a.1 a.2.1 Φ₀⎤)) ?_)
  · iintro H
    iexists Φ
    isplitr
    · ipureintro; rfl
    · iexact H
  rintro ⟨E, e, Ψ⟩
  refine entails_at.mpr fun i => ?_
  have key : ∀ Φ₀ : Val → PROP, pwp S d (∅ : Iface PROP Nm Expr Val) ⊥ E e Φ₀ ⊢
      (wpStep S (liftDec d) (∅ : Iface (MonPred I PROP) Nm Expr Val) (fun a => iprop(
        ∃ Φ₀ : Val → PROP, ⌜a.2.2 = fun v => iprop(⎡Φ₀ v⎤)⌝ ∗
          ⎡pwp S d (∅ : Iface PROP Nm Expr Val) ⊥ a.1 a.2.1 Φ₀⎤))
        (E, e, fun v => iprop(⎡Φ₀ v⎤))).monPred_at i := by
    intro Φ₀
    refine pwp_unfold_bot.1.trans ?_
    rw [wpStep_eq, wpStep_eq]
    refine (fupd_mono (or_elim ?_ false_elim)).trans (monPred_at_fupd_liftDec i).2
    refine (monPred_at_wpPre_liftDec_intro fun j _ E' e' Φ' => ?_).trans or_intro_l
    iintro H
    iexists Φ'
    isplitr
    · ipureintro; rfl
    · iexact H
  iintro ⟨%Φ₀, %hΨ, H⟩
  subst hΨ
  iapply key
  iexact H

end closed

end NoStepIndex

end

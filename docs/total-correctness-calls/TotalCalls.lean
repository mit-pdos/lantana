import NoStepIndex.ProgramLogic.WeakestPre.TotalAdequacy
import NoStepIndex.ProgramLogic.Knowledge.TotalClaims
import NoStepIndex.HeapLang.Tactics
import NoStepIndex.HeapLang.Adequacy

/-! # The total weakest precondition against a call specification: the proofs of the design

The proofs behind `docs/total-correctness-calls.md`. Not part of the library: step 8 of
`scripts/check-all.sh` elaborates it against the built package, by
`lake env lean ../docs/total-correctness-calls/TotalCalls.lean` from `no-step-index/`.
The proposed weakest precondition is `twpJ β d J`, beside the package's `twp β d`, at the tower:
the logic is `iProp B GF`, the masked updates are under the bound `β` at the decoder `d`. Its
rules are in the section `basic`, the closings in the section `close`, the total claims against
`J` in the namespace `Claims`, and the test of the design, with the reason the closing cannot be
guarded, in the namespace `Test`.

## Main statements
`TotalCalls.twpJ_empty_eq`, `TotalCalls.CallSpec.twpJ_close`, `TotalCalls.CallSpec.twpJ_close_wf`,
`Claims.TConsistentJ.twp_close`, `Claims.tknownJ_intro_run`, `TotalCalls.Test.fact_total`,
`TotalCalls.Test.no_guarded_total_close` -/

namespace NoStepIndex
namespace TotalCalls
open Iris BI Iris.ProofMode BigSepL Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG B GF State Val]

variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}

/-- Proposed: the total weakest precondition against the call specification `J`, under the bound
`β` at the decoder `d`, the least fixed point of the step of `gwp`. -/
noncomputable def twpJ (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (J : CallSpec B GF Expr Val) (E : NSet Name) (e : Expr) (Φ : Val → iProp B GF) :
    iProp B GF :=
  Lattice.lfp (wpStep β d J) (E, e, Φ)

/-- `twpJ` as a family of configurations. -/
noncomputable abbrev twpJConf (β : Bound Ordinal.{0})
    (d : Label Ordinal.{0} B GF U → iProp B GF) (J : CallSpec B GF Expr Val) :
    Conf B GF Expr Val → iProp B GF :=
  fun a => twpJ β d J a.1 a.2.1 a.2.2

section basic

variable {J J' : CallSpec B GF Expr Val} {E E₁ E₂ : NSet Name} {e : Expr} {v : Val}
  {Φ Ψ : Val → iProp B GF}

theorem twpJ_unfold (a : Conf B GF Expr Val) :
    twpJConf β d J a ⊣⊢ wpStep β d J (twpJConf β d J) a :=
  .of_eq (congrFun (Lattice.lfp_unfold wpStep_monotone) a)

theorem twpJ_ind {X : Conf B GF Expr Val → iProp B GF}
    (h : ∀ a, wpStep β d J X a ⊢ X a) : twpJ β d J E e Φ ⊢ X (E, e, Φ) :=
  Lattice.lfp_ind (F := wpStep β d J) h _

theorem twpJ_ind_strong {X : Conf B GF Expr Val → iProp B GF}
    (h : ∀ a, wpStep β d J (fun a => iprop(X a ∧ twpJConf β d J a)) a ⊢ X a) :
    twpJ β d J E e Φ ⊢ X (E, e, Φ) :=
  Lattice.lfp_ind_strong (x := X) wpStep_monotone (by rw [Lattice.pi_inf_eq]; exact h) _

theorem wpStep_twpJ_fold (a : Conf B GF Expr Val) :
    wpStep β d J (twpJConf β d J) a ⊢ twpJConf β d J a :=
  (twpJ_unfold a).2

/-- A step of the program. -/
theorem wpPre_twpJ_fold (a : Conf B GF Expr Val) :
    wpPre β d (twpJConf β d J) a ⊢ twpJConf β d J a := by
  obtain ⟨E, e, Φ⟩ := a
  exact wpPre_wpStep.trans (wpStep_twpJ_fold _)

/-- A call of the call specification, whose continuation is in the weakest precondition. -/
theorem call_twpJ :
    J.call (twpJConf β d J) (E, e, Φ) ⊢ twpJ β d J E e Φ :=
  call_wpStep.trans (wpStep_twpJ_fold _)

theorem twpJ_value_fupd : fupd β d E E (Φ v) ⊢ twpJ β d J E (ofVal v : Expr) Φ :=
  wpPre_fold_some wpPre_twpJ_fold (toVal_coe v)

theorem twpJ_value : Φ v ⊢ twpJ β d J E (ofVal v : Expr) Φ :=
  fupd_intro.trans twpJ_value_fupd

/-- The rule of a call. -/
theorem CallSpec.twpJ_call_le (h : J' ≤ J) :
    J'.spec (twpJConf β d J) E e Φ ⊢ twpJ β d J E e Φ :=
  (J'.mono_post fun _ => twpJ_value).trans <|
    CallSpec.call_intro.trans <| (CallSpec.call_le h _).trans call_twpJ

theorem fupd_twpJ : fupd β d E E (twpJ β d J E e Φ) ⊢ twpJ β d J E e Φ :=
  (fupd_mono (twpJ_unfold (E, e, Φ)).1).trans (fupd_trans.trans (twpJ_unfold (E, e, Φ)).2)

instance (priority := high) elimModal_fupd_twpJ (p : Bool) (io : InOut) (P : iProp B GF) :
    ElimModal True p io false (fupd β d E E P) P (twpJ β d J E e Φ) (twpJ β d J E e Φ) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_twpJ

/-- Monotonicity in the call specification. -/
theorem twpJ_mono_callSpec (h : J ≤ J') : twpJ β d J E e Φ ⊢ twpJ β d J' E e Φ :=
  Lattice.lfp_mono (F := wpStep β d J) (G := wpStep β d J')
    (fun _ a => wpStep_mono_callSpec h a) (E, e, Φ)

/-- At the empty call specification the proposed weakest precondition is the package's `twp`. -/
theorem twpJ_empty_eq :
    (twpJConf β d ∅ : Conf B GF Expr Val → iProp B GF) = twpConf β d := by
  show Lattice.lfp (wpStep β d ∅) = Lattice.lfp (wpPre β d)
  refine Std.le_antisymm (Lattice.lfp_mono fun W a => ?_) (Lattice.lfp_mono fun W a => ?_)
  · obtain ⟨E, e, Φ⟩ := a
    exact wpStep_empty.1.trans fupd_wpPre
  · obtain ⟨E, e, Φ⟩ := a
    exact wpPre_wpStep

/-- A total weakest precondition gives `gwp`, at all hypotheses. -/
theorem twpJ_gwp {r g : Conf B GF Expr Val → iProp B GF} :
    twpJ β d J E e Φ ⊢ gwp β d J r g E e Φ :=
  twpJ_ind (X := gwpConf β d J r g) wpStep_gwp_fold

/-- Bind. -/
theorem twpJ_bind (ctx : Expr → Expr) [Context ctx] :
    twpJ β d J E e (fun v => twpJ β d J E (ctx (ofVal v)) Φ) ⊢ twpJ β d J E (ctx e) Φ := by
  have key : ∀ {Ψ : Val → iProp B GF}, twpJ β d J E e Ψ ⊢ iprop(∀ Φ,
      (∀ v, Ψ v -∗ twpJ β d J E (ctx (ofVal v)) Φ) -∗ twpJ β d J E (ctx e) Φ) := by
    intro Ψ
    refine twpJ_ind_strong (X := fun (a : Conf B GF Expr Val) =>
      iprop(∀ (Φ : Val → iProp B GF),
        (∀ v, a.2.2 v -∗ twpJ β d J a.1 (ctx (ofVal v)) Φ) -∗ twpJ β d J a.1 (ctx a.2.1) Φ)) ?_
    rintro ⟨E, e, Ψ⟩
    cases h : toVal e with
    | some v =>
      obtain rfl := coe_of_toVal_eq_some h
      rw [wpStep_eq, wpPre_of_toVal_some h]
      iintro H %Φ HK
      imod H
      icases H with (H | H)
      · imod H
        iapply HK
        iexact H
      · iexfalso
        iapply CallSpec.call_not_value
        iexact H
    | none =>
      refine forall_intro fun Φ => wand_intro <| Entails.trans ?_ (twpJ_unfold (E, ctx e, Φ)).2
      refine wpStep_bind ctx h subset_refl (fun _ => ?_) fun _ => and_elim_r
      iintro ⟨⟨H, -⟩, HK⟩
      iapply H $$ %Φ HK
  iintro H
  ihave H := key $$ H
  iapply H
  iintro %v H'
  iexact H'

/-- Weakening at a smaller mask (the form of `gwp_weaken`). -/
theorem twpJ_weaken (hE : E₁ ⊆ E₂) :
    twpJ β d J E₁ e Φ ∗ (∀ v, Φ v -∗ fupd β d E₁ E₁ (Ψ v)) ⊢ twpJ β d J E₂ e Ψ := by
  have key : twpJ β d J E₁ e Φ ⊢ iprop(∀ E₂ Ψ (_ : E₁ ⊆ E₂),
      (∀ v, Φ v -∗ fupd β d E₁ E₁ (Ψ v)) -∗ twpJ β d J E₂ e Ψ) := by
    refine twpJ_ind_strong (X := fun (a : Conf B GF Expr Val) =>
      iprop(∀ E₂ (Ψ : Val → iProp B GF) (_ : a.1 ⊆ E₂),
        (∀ v, a.2.2 v -∗ fupd β d a.1 a.1 (Ψ v)) -∗ twpJ β d J E₂ a.2.1 Ψ)) ?_
    rintro ⟨E₁, e, Φ⟩
    refine forall_intro fun E₂ => forall_intro fun Ψ => forall_intro fun hE => wand_intro ?_
    refine Entails.trans ?_ (wpStep_twpJ_fold (E₂, e, Ψ))
    refine wpStep_weaken hE (fun e₂ => ?_) (fun _ => and_elim_r)
    iintro ⟨⟨H, -⟩, HΦ⟩
    iapply H $$ %E₂ %Ψ %hE HΦ
  iintro ⟨H, HΦ⟩
  ihave H := key $$ H
  iapply H $$ %E₂ %Ψ %hE HΦ

/-- Strong monotonicity, Iris's form (the wand at the larger mask), as `twp_strong_mono`. -/
theorem twpJ_strong_mono (hE : E₁ ⊆ E₂) :
    twpJ β d J E₁ e Φ ∗ (∀ v, Φ v -∗ fupd β d E₂ E₂ (Ψ v)) ⊢ twpJ β d J E₂ e Ψ := by
  have key : twpJ β d J E₁ e Φ ⊢ iprop(∀ E₂ Ψ (_ : E₁ ⊆ E₂),
      (∀ v, Φ v -∗ fupd β d E₂ E₂ (Ψ v)) -∗ twpJ β d J E₂ e Ψ) := by
    refine twpJ_ind_strong (X := fun (a : Conf B GF Expr Val) =>
      iprop(∀ E₂ (Ψ : Val → iProp B GF) (_ : a.1 ⊆ E₂),
        (∀ v, a.2.2 v -∗ fupd β d E₂ E₂ (Ψ v)) -∗ twpJ β d J E₂ a.2.1 Ψ)) ?_
    rintro ⟨E₁, e, Φ⟩
    cases h : toVal e with
    | some v =>
      obtain rfl := coe_of_toVal_eq_some h
      rw [wpStep_eq, wpPre_of_toVal_some h]
      iintro H %E₂ %Ψ %hE HΦ
      iapply twpJ_value_fupd
      imod fupd_mask_mono hE $$ H with H
      icases H with (H | H)
      · imod fupd_mask_mono hE $$ H with H
        iapply HΦ
        iexact H
      · iexfalso
        iapply CallSpec.call_not_value
        iexact H
    | none =>
      refine forall_intro fun E₂ => forall_intro fun Ψ => forall_intro fun hE => wand_intro <|
        Entails.trans ?_ (twpJ_unfold (E₂, e, Ψ)).2
      refine wpStep_bind (fun e => e) h hE (fun _ => ?_) fun _ => and_elim_r
      iintro ⟨⟨H, -⟩, HΦ⟩
      iapply H $$ %E₂ %Ψ %hE HΦ
  iintro ⟨H, HΦ⟩
  ihave H := key $$ H
  iapply H $$ %E₂ %Ψ %hE HΦ

/-- At the empty call specification `twpJ` is a fixed point of the step functional of the
program. -/
theorem twpJ_empty_fp (a : Conf B GF Expr Val) :
    twpJConf β d ∅ a ⊣⊢ wpPre β d (twpJConf β d ∅) a := by
  obtain ⟨E, e, Φ⟩ := a
  exact ⟨(twpJ_unfold (E, e, Φ)).1.trans (wpStep_empty.1.trans fupd_wpPre),
    wpPre_twpJ_fold (E, e, Φ)⟩

/-- The atomic rule: the inner weakest precondition is against the empty call specification (as
`gwp_atomic`). -/
theorem twpJ_atomic {E₁ E₂ : NSet Name} [Atomic (State := State) .WeaklyAtomic e] :
    fupd β d E₁ E₂ (twpJ β d ∅ E₂ e fun v => fupd β d E₂ E₁ (Φ v)) ⊢ twpJ β d J E₁ e Φ :=
  (wpPre_fp_atomic (W := twpJConf β d ∅) twpJ_empty_fp).trans
    (twpJ_mono_callSpec (CallSpec.empty_le J))

end basic

/-! ## Closing -/

section close

variable {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF}

/-- Proposed `CallSpec.twp_close`: a call specification whose calls are admissible in the total
weakest precondition against `J` (callbacks taken there too) is removed. No guard, no measure:
one induction (`twpJ_ind`) and bind. -/
theorem CallSpec.twpJ_close {J' J : CallSpec B GF Expr Val}
    (hJ' : ∀ E e Q, J'.spec (twpJConf β d J) E e Q ⊢ twpJ β d J E e Q) :
    twpJ β d (J' ∪ J) E e Φ ⊢ twpJ β d J E e Φ := by
  refine twpJ_ind (X := twpJConf β d J) fun a => ?_
  obtain ⟨E, e, Φ⟩ := a
  refine wpStep_elim.trans ((fupd_mono ?_).trans fupd_twpJ)
  refine or_elim (wpPre_twpJ_fold _) ((CallSpec.call_union _).1.trans (or_elim ?_ call_twpJ))
  rw [CallSpec.call_eq]
  refine exists_elim fun ctx => exists_elim fun e' => pure_elim _ sep_elim_left fun h =>
    sep_elim_right.trans ?_
  obtain ⟨hctx, rfl⟩ := h
  haveI := hctx
  exact (hJ' _ _ _).trans (twpJ_bind ctx)

/-- The converse: if `J'` is removed from every total weakest precondition against `J' ∪ J`, its
calls are admissible against `J` (so the hypothesis of `CallSpec.twpJ_close` is exact). -/
theorem CallSpec.twpJ_close_iff {J' J : CallSpec B GF Expr Val} :
    (∀ E e Q, J'.spec (twpJConf β d J) E e Q ⊢ twpJ β d J E e Q) ↔
      ∀ E e Φ, twpJ β d (J' ∪ J) E e Φ ⊢ twpJ β d J E e Φ :=
  ⟨fun hJ' _ _ _ => CallSpec.twpJ_close hJ', fun h E e Q =>
    (J'.mono (fun _ => twpJ_mono_callSpec CallSpec.le_union_right) E e Q).trans <|
      (CallSpec.twpJ_call_le CallSpec.le_union_left).trans (h E e Q)⟩

/-- The members of a family over tokens below `i` in the order `lt`. -/
noncomputable def CallSpec.below {α : Type _} (tok : α → iProp B GF) (lt : α → α → Prop)
    (J' : α → CallSpec B GF Expr Val) (i : α) : CallSpec B GF Expr Val :=
  CallSpec.family (fun i' => iprop(⌜lt i' i⌝ ∗ tok i')) J'

omit [ProgramG B GF State Val] in
/-- A member below `i` is a call of the members below `i` (tokens `emp`), joined with any `J`. -/
theorem CallSpec.le_below_union {α : Type _} {lt : α → α → Prop}
    {J' : α → CallSpec B GF Expr Val} {i i' : α} (hlt : lt i' i)
    {J : CallSpec B GF Expr Val} :
    J' i' ≤ CallSpec.below (fun _ => iprop(emp)) lt J' i ∪ J :=
  CallSpec.le_trans (J' := CallSpec.below (fun _ => iprop(emp)) lt J' i)
    (fun W E e Q => (sep_emp.2.trans (sep_comm.1.trans
      (sep_mono_left (emp_sep.2.trans (sep_mono_left (pure_intro hlt)))))).trans
      (exists_intro (Ψ := fun i'' => iprop((⌜lt i'' i⌝ ∗ emp) ∗ (J' i'').spec W E e Q)) i'))
    CallSpec.le_union_left

/-- Proposed `CallSpec.twp_close_wf`: a family over tokens, each member implemented against the
members below it and `J` (callbacks taken against `J`), is removed, by well-founded induction
on the members and `CallSpec.twpJ_close` at each. A call need not take a step. -/
theorem CallSpec.twpJ_close_wf {α : Type _} {tok : α → iProp B GF} {lt : α → α → Prop}
    (hwf : WellFounded lt) {J' : α → CallSpec B GF Expr Val}
    {J : CallSpec B GF Expr Val}
    (hJ' : ∀ i E e Q, tok i ∗ (J' i).spec (twpJConf β d J) E e Q ⊢
      twpJ β d (CallSpec.below tok lt J' i ∪ J) E e Q) :
    twpJ β d (CallSpec.family tok J' ∪ J) E e Φ ⊢ twpJ β d J E e Φ := by
  have hb : ∀ i E e Φ, twpJ β d (CallSpec.below tok lt J' i ∪ J) E e Φ ⊢ twpJ β d J E e Φ := by
    intro i
    induction i using hwf.induction with
    | _ i ih =>
      intro E e Φ
      refine CallSpec.twpJ_close fun E e Q => ?_
      show iprop(∃ i', (⌜lt i' i⌝ ∗ tok i') ∗ (J' i').spec _ E e Q) ⊢ _
      refine exists_elim fun i' => ?_
      iintro ⟨⟨%hlt, Htok⟩, H⟩
      iapply ih i' hlt
      iapply hJ' i'
      isplitl [Htok]
      · iexact Htok
      · iexact H
  refine CallSpec.twpJ_close fun E e Q => ?_
  show iprop(∃ i, tok i ∗ (J' i).spec _ E e Q) ⊢ _
  exact exists_elim fun i => (hJ' i E e Q).trans (hb i E e Q)

end close

end TotalCalls

/-! ## Total claims against an ambient call specification -/

namespace Claims
open TotalCalls
open Iris BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG B GF State Val]
variable {β : Bound Ordinal.{0}}

variable {C : Type _} (A : Claims B GF U Expr Val C)

/-- The total weakest precondition of a claim at the knowledge `G`, against `J`, under its
precondition. -/
noncomputable abbrev totalJ (β : Bound Ordinal.{0}) (J : CallSpec B GF Expr Val)
    (G : C → iProp B GF) (c : C) : iProp B GF :=
  iprop(A.pre G c -∗ twpJ β (A.dec G) J (A.mask c) (A.expr c) (A.post G c))

/-- Proposed `Claims.tvalid lt β J`: the measured validity of the total weakest precondition
against `J`. -/
noncomputable def tvalidJ (lt : C → C → Prop) (β : Bound Ordinal.{0})
    (J : CallSpec B GF Expr Val) (G : C → iProp B GF) (c : C) : iProp B GF :=
  Lattice.measured lt (A.totalJ β J) G c

def TConsistentJ (lt : C → C → Prop) (β : Bound Ordinal.{0}) (J : CallSpec B GF Expr Val)
    (G : C → iProp B GF) : Prop :=
  ∀ c, G c ⊢ A.tvalidJ lt β J G c

noncomputable def tknownJ (lt : C → C → Prop) (β : Bound Ordinal.{0})
    (J : CallSpec B GF Expr Val) : C → iProp B GF :=
  Lattice.known (A.tvalidJ lt β J)

/-- The licence below `c`: runs of the claims of `G` below `c`. -/
noncomputable def runBelow (lt : C → C → Prop) (G : C → iProp B GF) (c : C) :
    CallSpec B GF Expr Val :=
  CallSpec.family (fun c' => iprop(⌜lt c' c⌝ ∗ G c')) (A.runOne G)

variable {A} {lt : C → C → Prop} {J : CallSpec B GF Expr Val} {G : C → iProp B GF}
  {c : C}

/-- Theorem 5 against `J`, unchanged. -/
theorem TConsistentJ.total (hwf : WellFounded lt) (hG : A.TConsistentJ lt β J G) (c : C) :
    G c ⊢ A.pre G c -∗ twpJ β (A.dec G) J (A.mask c) (A.expr c) (A.post G c) :=
  Lattice.le_of_le_measured hwf (V := A.totalJ β J) (G := G) hG c

theorem tknownJ_total (hwf : WellFounded lt) (c : C) :
    A.tknownJ lt β J c ⊢ A.pre (A.tknownJ lt β J) c -∗
      twpJ β (A.dec (A.tknownJ lt β J)) J (A.mask c) (A.expr c) (A.post (A.tknownJ lt β J) c) :=
  TConsistentJ.total hwf (Lattice.known_consistent (V := A.tvalidJ lt β J)) c

/-- A run of a claim from a token that gives its total weakest precondition against `J` under its
precondition is admissible in that weakest precondition. -/
theorem family_runOne_twpJ {tok : C → iProp B GF}
    (htok : ∀ c, tok c ⊢ A.pre G c -∗ twpJ β (A.dec G) J (A.mask c) (A.expr c) (A.post G c))
    (E : NSet Name) (e : Expr) (Q : Val → iProp B GF) :
    (CallSpec.family tok (A.runOne G)).spec
        (twpJConf β (A.dec G) J) E e Q ⊢
      twpJ β (A.dec G) J E e Q := by
  rw [A.family_runOne_spec]
  iintro ⟨%c, HT, %hc, Hpre, HQ⟩
  obtain ⟨rfl, hE, -⟩ := hc
  iapply twpJ_weaken hE
  isplitl [HT Hpre]
  · iapply htok c $$ HT Hpre
  · iintro %v Hv
    imodintro
    iapply HQ
    iexact Hv

/-- Proposed `Claims.TConsistent.twp_close`: a totally consistent knowledge closes its licence
(the total `Consistent.pwp_close`), from Theorem 5 and `CallSpec.twpJ_close`. -/
theorem TConsistentJ.twp_close (hwf : WellFounded lt) (hG : A.TConsistentJ lt β J G)
    {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF} :
    twpJ β (A.dec G) (A.relative J G) E e Φ ⊢ twpJ β (A.dec G) J E e Φ :=
  CallSpec.twpJ_close (family_runOne_twpJ (TConsistentJ.total hwf hG))

/-- Proposed usability rule: a claim is known of total correctness if, at every generated
knowledge, under its precondition, its expression satisfies the total weakest precondition against
the runs of the claims below it and `J` (the claims below are called by the rule of a call, as
`Claims.gwp_run`). -/
theorem tknownJ_intro_run {P : iProp B GF}
    (h : ∀ G, Lattice.Generated (A.tvalidJ lt β J) G →
      P ⊢ A.pre G c -∗
        twpJ β (A.dec G) (A.runBelow lt G c ∪ J) (A.mask c) (A.expr c) (A.post G c)) :
    P ⊢ A.tknownJ lt β J c :=
  Lattice.known_intro fun G hG => Lattice.le_pureImp (L := iProp B GF) fun hrun =>
    (h G hG).trans <| wand_mono_right <|
      CallSpec.twpJ_close <| family_runOne_twpJ (tok := fun c' => iprop(⌜lt c' c⌝ ∗ G c'))
        (fun c' => pure_elim _ sep_elim_left fun hlt => sep_elim_right.trans (hrun c' hlt))

end Claims

end NoStepIndex

#print axioms NoStepIndex.TotalCalls.CallSpec.twpJ_close_wf
#print axioms NoStepIndex.Claims.tknownJ_intro_run
#print axioms NoStepIndex.TotalCalls.twpJ_empty_eq

/-! ## The test of the design: the factorial as a measured family of operations -/

namespace NoStepIndex
namespace TotalCalls
open Iris BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State ECtxItem BinOp UnOp BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals (Ordinal)

section heap

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapLangIn B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J : CallSpec B GF Exp Val} {E : NSet Name} {Φ : Val → iProp B GF}
variable {e e' : Exp} {φ : Prop} {n : Nat}

/-- Bind at the evaluation context `K`. -/
theorem twpJ_bind_fill (K : List ECtxItem) :
    twpJ β d J E e (fun v => twpJ β d J E (fill K (ofVal v : Exp)) Φ) ⊢
      twpJ β d J E (fill K e) Φ :=
  haveI := EctxLanguage.instContextFill (Expr := Exp) K
  twpJ_bind (fill K)

/-- A pure step at the evaluation context `K`. -/
theorem twpJ_pure_fill (K : List ECtxItem) [hp : PureExec φ n e e'] (hφ : φ) :
    twpJ β d J E (fill K e') Φ ⊢ twpJ β d J E (fill K e) Φ :=
  wpPre_fold_pure_steps (W := twpJConf β d J) wpPre_twpJ_fold
    ((EctxLanguage.pureExec_fill (Expr := Exp) (K := K) φ n hp).pureExec hφ)

/-- The β-step of a call `fv v` at the evaluation context `K`. -/
theorem twpJ_rec_fill (K : List ECtxItem) {fv v : Val} {f x : Binder} {body : Exp}
    (hf : fv = .rec_ f x body) :
    twpJ β d J E (fill K ((body.subst f fv).subst x v)) Φ ⊢
      twpJ β d J E (fill K (Exp.app (ofVal fv) (ofVal v))) Φ := by
  subst hf
  exact twpJ_pure_fill K (hp := HeapLang.instPureExecBeta) trivial

end heap

/-! ## Tactics at `twpJ`

The tactics of `HeapLang/Tactics.lean` at a goal `Δ ⊢ twpJ β d J E e Φ` of HeapLang, with the
redex found as they find it (Iris-Lean's `findECtx`): `hlJ_pure` takes the first pure step, or the
β-step of a call of a named function, at the first evaluation context, from the outside, that has
one (`twpJ_pure_fill`); `hlJ_bind` binds at the head redex, the whole call of a curried function
(`twpJ_bind_fill`). -/

section tactics
open Lean Elab Tactic Meta Qq HeapLangTactics

/-- The proof of the goal `Δ ⊢ twpJ β d J E e Φ` of HeapLang from `k` at its components, with
`add`, which adds a goal at the context `Δ`. -/
def hlJRun (tacName : Lean.Name)
    (k : {B : Q(Type)} → {_iB : Q(UCMRA $B)} → {GF : Q(Type 1 → Type 1)} →
      {_iGF : Q(∀ X, UCMRA ($GF X))} → {U : Q(Type 1 → Type 1)} → (IU : Q(InvIn $GF $U)) →
      (HI : Q(HeapLangIn $B)) → (Δ : Q(iProp $B $GF)) →
      (add : (P : Q(iProp $B $GF)) → ProofModeM Q($Δ ⊢ $P)) → (β : Q(Bound Ordinal.{0})) →
      (d : Q(Label Ordinal.{0} $B $GF $U → iProp $B $GF)) → (J : Q(CallSpec $B $GF Exp Val)) →
      (E : Q(NSet Name)) → (e : Q(Exp)) → (Φ : Q(Val → iProp $B $GF)) → ProofModeM Expr) :
    TacticM Unit :=
  ProofModeM.runTactic tacName fun mvar { u, prop, bi, e := Δ, hyps, goal, .. } => do
    let notTwpJ : ProofModeM Unit :=
      throwIPMError "the goal {goal} is not a `twpJ` of HeapLang"
    let .defEq _ ← isLevelDefEqQ u 1 | notTwpJ
    let ~q(@iProp $B $iB $GF $iGF) := prop | notTwpJ
    let ~q(Pred.instBI) := bi | notTwpJ
    let ~q(@twpJ _ _ _ _ $U $IU Exp Iris.HeapLang.State _ Val _ (@heapLangProgramG _ _ _ _ $HI)
        $β $d $J $E $e $Φ) := goal | notTwpJ
    let add (P : Q(iProp $B $GF)) : ProofModeM Q($Δ ⊢ $P) := addBIGoal hyps P
    mvar.assign (← k IU HI Δ add β d J E e Φ)

/-- The pure step that `find` gives at the first evaluation context that has one
(`twpJ_pure_fill`), its side condition solved; then the expression is simplified. -/
def hlJPure (tacName : Lean.Name) (find : (e₁ : Q(Exp)) → ProofModeM (PureStep e₁)) :
    TacticM Unit := do
  hlJRun tacName fun _ _ Δ add β d J E e Φ => do
    let some { result := (φ, n, e₂, inst), K, e' := e₁, .. } ←
        Iris.HeapLang.findECtx (α := Q(Prop) × Q(Nat) × Q(Exp) × Expr) e fun _ e₁ => do
          let ⟨φ, n, e₂, inst⟩ ← find e₁
          return (φ, n, e₂, inst)
      | throwIPMError "no pure step in {e}"
    have inst : Q(PureExec $φ $n $e₁ $e₂) := inst
    let hφ ← iSolveSidecondition φ
    let ⟨inner, _⟩ ← Iris.HeapLang.fillQ K e₂
    have pf : Q($Δ ⊢ twpJ $β $d $J $E (fill $K $e₂) $Φ) := ← add q(twpJ $β $d $J $E $inner $Φ)
    return q(($pf).trans (twpJ_pure_fill $K (hp := $inst) $hφ))
  evalTactic (← `(tactic| try isimp only [wp_expr_simp]))

/-- The first pure step, at the first evaluation context that has one, its side condition
solved; then the expression is simplified. -/
elab "hlJ_pure" : tactic => hlJPure `hlJ_pure findAnyPureExec

/-- The β-step of the first call of a named function (`recStep`); then the expression is
simplified. -/
elab "hlJ_rec" : tactic => hlJPure `hlJ_rec recStep

/-- Bind at the head redex, extended to the whole call of a curried function
(`twpJ_bind_fill`). -/
elab "hlJ_bind" : tactic =>
  hlJRun `hlJ_bind fun {B _ GF _ _} _ _ _ add β d J E e Φ => do
    let some (K, e₁) ← headRedex? e | throwIPMError "there is no redex left in {e}"
    let Ψ : Q(Val → iProp $B $GF) ← withLocalDeclDQ `v q(Val) fun v => do
      let ⟨inner, _⟩ ← Iris.HeapLang.fillQ K q((ofVal $v : Exp))
      mkLambdaFVars #[v] q(twpJ $β $d $J $E $inner $Φ)
    have : $Ψ =Q fun v => twpJ $β $d $J $E (fill $K (ofVal v : Exp)) $Φ := ⟨⟩
    let pf ← add q(twpJ $β $d $J $E $e₁ $Ψ)
    return q(($pf).trans (twpJ_bind_fill $K))

end tactics

namespace Test

open Ordinals

/-- The factorial. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

theorem factorial_succ (n : Nat) : factorial (n + 1) = (n + 1) * factorial n := rfl

/-- The world of the closed theorems, in the core: the tower at the ordinals over the heap, with
native labels only. -/
abbrev WProp : Type 1 := iProp (HeapBase Unit) (Over NativeOnly RegF)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapLangIn B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF} {E : NSet Name}

/-- The recursive factorial. -/
def factV : Val := hl_val(rec f n := if n = #0 then #1 else n * f (n - #1))

/-- The operation "`factV` at `n`": the members of the family, indexed by the argument. -/
def factSpec (n : Nat) : CallSpec B GF Exp Val where
  spec _ _ e Q := iprop(⌜e = hl(v(&factV) #(n))⌝ ∗ Q hl_val(#(factorial n)))
  mono _ _ _ _ _ _ := .rfl
  wand _ _ _ _ _ := by
    iintro ⟨⟨%h, HQ⟩, HQ'⟩
    isplitr
    · ipureintro; exact h
    · iapply HQ'
      iexact HQ
  not_value _ _ _ _ := by
    iintro ⟨%h, -⟩
    ipureintro
    subst h
    rfl
  mask_mono _ _ _ _ _ _ := .rfl

omit [HeapLangIn B] in
theorem factSpec_intro {k : Nat} {W : Conf B GF Exp Val → iProp B GF}
    {E : NSet Name} {Q : Val → iProp B GF} :
    Q hl_val(#(factorial k)) ⊢ (factSpec k).spec W E hl(v(&factV) #(k)) Q :=
  emp_sep.2.trans (sep_mono_left (pure_intro rfl))

/-- Each member is implemented against the members below it: the recursive call at `k` is a
call of the member `k < k + 1`. No induction on `n` in the proof. -/
theorem factSpec_impl (n : Nat) (E : NSet Name) (e : Exp) (Q : Val → iProp B GF) :
    iprop(emp) ∗ (factSpec n).spec (twpJConf β d ∅) E e Q ⊢
      twpJ β d (CallSpec.below (fun _ => iprop(emp)) (· < ·) factSpec n ∪ ∅) E e Q := by
  show iprop(emp) ∗ iprop(⌜e = hl(v(&factV) #(n))⌝ ∗ Q hl_val(#(factorial n))) ⊢ _
  iintro ⟨-, %he, HQ⟩
  subst he
  hlJ_rec
  cases n with
  | zero =>
    repeat hlJ_pure
    iapply twpJ_value
    rw [show (hl_val(#1) : Val) = hl_val(#((factorial 0 : Nat))) from rfl]
    iexact HQ
  | succ k =>
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
    repeat hlJ_pure
    isimp only [hdec]
    hlJ_bind
    iapply CallSpec.twpJ_call_le (J' := factSpec k)
      (CallSpec.le_below_union (Nat.lt_succ_self k))
    iapply factSpec_intro
    repeat hlJ_pure
    iapply twpJ_value
    rw [show ((k + 1 : Nat) : Int) * (factorial k : Int) = ((factorial (k + 1) : Nat) : Int) by
      rw [factorial_succ, Int.natCast_mul]]
    iexact HQ

/-- The family of all members. -/
noncomputable abbrev factFamily : CallSpec B GF Exp Val :=
  CallSpec.family (fun _ => iprop(emp)) factSpec

/-- A client against the family: one call. -/
theorem client_twp :
    ⊢ twpJ β d (factFamily ∪ ∅) E hl(v(&factV) #((5 : Nat)))
      (fun v => iprop(⌜v = hl_val(#120)⌝)) := by
  refine Entails.trans ?_ (CallSpec.twpJ_call_le CallSpec.le_union_left)
  show _ ⊢ iprop(∃ h, emp ∗ (⌜_⌝ ∗ _))
  iintro -
  iexists 5
  isplitl []
  · iempintro
  isplitr
  · ipureintro; rfl
  ipureintro
  rfl

/-- The client, with the family closed by well-founded induction on the argument. -/
theorem fact_closed :
    ⊢ twpJ β d ∅ E hl(v(&factV) #((5 : Nat))) (fun v => iprop(⌜v = hl_val(#120)⌝)) :=
  client_twp.trans (CallSpec.twpJ_close_wf (tok := fun _ => iprop(emp)) (lt := (· < ·))
    Nat.lt_wfRel.wf factSpec_impl)

/-- The closed theorem: the run terminates from every state (`twp_total_heap`, through
`twpJ_empty_eq`), under the top and at the full mask. -/
theorem fact_total (σ : State) :
    Relation.StronglyNormalizing ErasedStep ([hl(v(&factV) #((5 : Nat)))], σ) := by
  have h : ⊢ (twpJ ⊤ (dec nativeOnlyInterp) ∅ ⊤ hl(v(&factV) #((5 : Nat)))
      (fun v => iprop(⌜v = hl_val(#120)⌝)) : WProp) := fact_closed
  rw [show twpJ _ _ ∅ _ _ _ = twp _ _ _ _ _ from congrFun twpJ_empty_eq (_, _, _)] at h
  exact twp_total_heap h

/-! ## Why the closing of the total weakest precondition cannot be guarded -/

/-- The function that calls itself forever. -/
def loop : Val := hl_val(rec f x := f x)

/-- The diverging program: it steps to itself. -/
def loopProg : Exp := hl(v(&loop) #())

theorem loopProg_step : loopProg -ᵖ-> loopProg :=
  purePrimStep_beta

/-- The operation "`loopProg` returns, with any postcondition". -/
def loopSpec : CallSpec B GF Exp Val where
  spec _ _ e _ := iprop(⌜e = loopProg⌝)
  mono _ _ _ _ _ _ := .rfl
  wand _ _ _ _ _ := sep_elim_left
  not_value _ _ _ _ := pure_mono fun h => h ▸ rfl
  mask_mono _ _ _ _ _ _ := .rfl

/-- The hypothesis of the guarded closing (`CallSpec.pwp_close`'s, at `twpJ`) holds for
`loopSpec`: its call takes one program step (the β-step to itself) into the weakest precondition
against `loopSpec`, where the call rule proves it again. -/
theorem loopSpec_guarded (E : NSet Name) (e : Exp) (Q : Val → iProp B GF) :
    loopSpec.spec (twpJConf β d (loopSpec ∪ ∅)) E e Q ⊢
      wpStep β d ∅ (twpJConf β d (loopSpec ∪ ∅)) (E, e, Q) := by
  refine pure_elim _ .rfl fun h => ?_
  subst h
  refine Entails.trans ?_ (wpPre_wpStep.trans .rfl)
  refine Entails.trans ?_ (wpPre_pure_step loopProg_step)
  exact (pure_intro rfl).trans (CallSpec.twpJ_call_le (J' := loopSpec) CallSpec.le_union_left)

/-- A run that steps to itself is not strongly normalizing. -/
theorem not_sn_loop (σ : State) :
    ¬ Relation.StronglyNormalizing ErasedStep ([loopProg], σ) := by
  obtain ⟨e₂, σ₂, efs, hstep⟩ := loopProg_step.safe σ
  obtain ⟨-, rfl, rfl, rfl⟩ := loopProg_step.deterministic hstep
  have hself : ErasedStep ([loopProg], σ) ([loopProg], σ) :=
    ⟨[], by simpa using Language.Step.atomic hstep [] []⟩
  intro hacc
  have key : ∀ x, Acc (flip ErasedStep) x → x = ([loopProg], σ) → False := by
    intro x hx
    induction hx with
    | intro x _ ih => intro hx; subst hx; exact ih _ hself rfl
  exact key _ hacc rfl

/-- **No guarded closing for the total weakest precondition.** At the instance of `fact_total`,
the statement of `CallSpec.pwp_close` with `twpJ` in place of `pwp` is false: at `loopSpec` its
hypothesis holds (`loopSpec_guarded`) and its conclusion would make `loopProg` terminate. -/
theorem no_guarded_total_close :
    ¬ ∀ (J' J : CallSpec (HeapBase Unit) (Over NativeOnly RegF) Exp Val),
      (∀ E e Q, J'.spec (twpJConf ⊤ (dec nativeOnlyInterp) (J' ∪ J)) E e Q ⊢
        wpStep ⊤ (dec nativeOnlyInterp) J
          (twpJConf ⊤ (dec nativeOnlyInterp) (J' ∪ J)) (E, e, Q)) →
      ∀ E e (Φ : Val → WProp),
        twpJ ⊤ (dec nativeOnlyInterp) (J' ∪ J) E e Φ ⊢
          twpJ ⊤ (dec nativeOnlyInterp) J E e Φ := by
  intro hclose
  have h := (CallSpec.twpJ_call_le (B := HeapBase Unit)
    (GF := Over NativeOnly RegF) (β := ⊤) (d := dec nativeOnlyInterp)
    (E := ⊤) (e := loopProg) (Φ := fun _ => iprop(True))
    (J' := loopSpec) (J := loopSpec ∪ ∅) CallSpec.le_union_left)
  have h' := (pure_intro (PROP := WProp) (P := iprop(emp))
    (rfl : loopProg = loopProg)).trans
    (h.trans (hclose loopSpec ∅ loopSpec_guarded _ _ _))
  rw [show twpJ _ _ ∅ _ _ _ = twp _ _ _ _ _ from congrFun twpJ_empty_eq (_, _, _)] at h'
  exact not_sn_loop default (twp_total_heap h')

end Test
end TotalCalls
end NoStepIndex

#print axioms NoStepIndex.TotalCalls.Test.fact_total
#print axioms NoStepIndex.TotalCalls.Test.no_guarded_total_close

/-! ## Fitting: `fits_twp` at `twpJ` -/

namespace NoStepIndex
namespace TotalCalls
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals (Ordinal)
variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG B GF State Val]
variable {b m : Ordinal.{0}} {E : NSet Name} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {e : Expr} {Φ : Val → iProp B GF} {J : CallSpec B GF Expr Val}

theorem fits_twpJ [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : ProgramRank B GF State Val m) (hJ : J.PreservesFits m) (hΦ : PostFits m (E, e, Φ)) :
    Fits m (twpJ (.rank b) d J E e Φ) :=
  fits_lfp_on (PostFits m) wpStep_monotone (fits_wpStep hbm hm hP hJ) hΦ

end TotalCalls
end NoStepIndex

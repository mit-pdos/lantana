import NoStepIndex.ProgramLogic.Judgment.Total.Adequacy
import NoStepIndex.ProgramLogic.Knowledge.ClaimsTotal
import NoStepIndex.HeapLang.Tactics
import NoStepIndex.HeapLang.Adequacy
import NoStepIndex.Examples.ProgramLogic.Knowledge.KnotFactorial
import NoStepIndex.Examples.ProgramLogic.Basics.HeapLangBasic

/-! # The total judgment against a call specification: the proofs of the report

The proofs behind `docs/total-correctness-calls.md`. Not part of the build; it checks against the
package with `cd no-step-index && lake env lean ../docs/total-correctness-calls/TotalCalls.lean`.
The proposed judgment is `twpJ S d J`, beside the package's `twp S d`. -/

namespace NoStepIndex
namespace TotalCalls
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

variable {S : NSet Nm} {d : K → PROP}

/-- Proposed: the total judgment against the call specification `J`, the least fixed point of
the step of the partial judgment. -/
def twpJ (S : NSet Nm) (d : K → PROP) (J : CallSpec PROP Nm Expr Val) (E : NSet Nm) (e : Expr)
    (Φ : Val → PROP) : PROP :=
  Lattice.lfp (wpStep S d J) (E, e, Φ)

section basic

variable {J J' : CallSpec PROP Nm Expr Val} {E E₁ E₂ : NSet Nm} {e : Expr} {v : Val}
  {Φ Ψ : Val → PROP}

omit [BIAffine PROP] in
theorem twpJ_unfold (a : NSet Nm × Expr × (Val → PROP)) :
    twpJ S d J a.1 a.2.1 a.2.2 ⊣⊢ wpStep S d J (fun a => twpJ S d J a.1 a.2.1 a.2.2) a :=
  .of_eq (congrFun (Lattice.lfp_unfold wpStep_monotone) a)

omit [BIAffine PROP] in
theorem twpJ_ind {X : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ a, wpStep S d J X a ⊢ X a) : twpJ S d J E e Φ ⊢ X (E, e, Φ) :=
  Lattice.lfp_ind (F := wpStep S d J) h _

omit [BIAffine PROP] in
theorem twpJ_ind_strong {X : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : ∀ a, wpStep S d J (fun a => iprop(X a ∧ twpJ S d J a.1 a.2.1 a.2.2)) a ⊢ X a) :
    twpJ S d J E e Φ ⊢ X (E, e, Φ) :=
  Lattice.lfp_ind_strong (x := X) wpStep_monotone (by rw [Lattice.pi_inf_eq]; exact h) _

omit [BIAffine PROP] in
theorem wpStep_twpJ_fold (a : NSet Nm × Expr × (Val → PROP)) :
    wpStep S d J (fun a => twpJ S d J a.1 a.2.1 a.2.2) a ⊢ twpJ S d J a.1 a.2.1 a.2.2 :=
  (twpJ_unfold a).2

omit [BIAffine PROP] in
/-- A step of the program. -/
theorem wpPre_twpJ_fold (a : NSet Nm × Expr × (Val → PROP)) :
    wpPre S d (fun a => twpJ S d J a.1 a.2.1 a.2.2) a ⊢ twpJ S d J a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  exact wpPre_wpStep.trans (wpStep_twpJ_fold _)

omit [BIAffine PROP] in
/-- A call of the interface, whose continuation is in the judgment. -/
theorem call_twpJ :
    J.call (fun a => twpJ S d J a.1 a.2.1 a.2.2) (E, e, Φ) ⊢ twpJ S d J E e Φ :=
  call_wpStep.trans (wpStep_twpJ_fold _)

omit [BIAffine PROP] in
theorem twpJ_value_fupd : fupd S d E E (Φ v) ⊢ twpJ S d J E (ofVal v : Expr) Φ :=
  wpPre_fp_fold_some wpPre_twpJ_fold (toVal_coe v)

omit [BIAffine PROP] in
theorem twpJ_value : Φ v ⊢ twpJ S d J E (ofVal v : Expr) Φ :=
  fupd_intro.trans twpJ_value_fupd

omit [BIAffine PROP] in
/-- The rule of a call. -/
theorem CallSpec.twpJ_call_le {C : CallSpec PROP Nm Expr Val} (h : C ≤ J) :
    C.spec (fun a => twpJ S d J a.1 a.2.1 a.2.2) E e Φ ⊢ twpJ S d J E e Φ :=
  (C.mono_post fun _ => twpJ_value).trans <|
    CallSpec.call_intro.trans <| (CallSpec.call_le h _).trans call_twpJ

omit [BIAffine PROP] in
theorem fupd_twpJ : fupd S d E E (twpJ S d J E e Φ) ⊢ twpJ S d J E e Φ :=
  (fupd_mono (twpJ_unfold (E, e, Φ)).1).trans (fupd_trans.trans (twpJ_unfold (E, e, Φ)).2)

instance (priority := high) elimModal_fupd_twpJ (p : Bool) (io : InOut) (P : PROP) :
    ElimModal True p io false (fupd S d E E P) P (twpJ S d J E e Φ) (twpJ S d J E e Φ) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_twpJ

omit [BIAffine PROP] in
/-- Monotonicity in the interface. -/
theorem twpJ_mono_iface (h : J ≤ J') : twpJ S d J E e Φ ⊢ twpJ S d J' E e Φ :=
  Lattice.lfp_mono (F := wpStep S d J) (G := wpStep S d J')
    (fun _ a => wpStep_mono_iface h a) (E, e, Φ)

/-- At the empty interface the proposed judgment is today's `twp`. -/
theorem twpJ_empty_eq :
    (fun a : NSet Nm × Expr × (Val → PROP) => twpJ S d ∅ a.1 a.2.1 a.2.2) =
      fun a => twp S d a.1 a.2.1 a.2.2 := by
  show Lattice.lfp (wpStep S d ∅) = Lattice.lfp (wpPre S d)
  refine Lattice.le_antisymm (Lattice.lfp_mono fun W a => ?_) (Lattice.lfp_mono fun W a => ?_)
  · obtain ⟨E, e, Φ⟩ := a
    exact wpStep_empty.1.trans fupd_wpPre
  · obtain ⟨E, e, Φ⟩ := a
    exact wpPre_wpStep

omit [BIAffine PROP] in
/-- A total judgment gives the partial one, at all hypotheses. -/
theorem twpJ_gwp {r g : NSet Nm × Expr × (Val → PROP) → PROP} :
    twpJ S d J E e Φ ⊢ gwp S d J r g E e Φ :=
  twpJ_ind (X := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpStep_gwp_fold

/-- Bind. -/
theorem twpJ_bind (ctx : Expr → Expr) [Context ctx] :
    twpJ S d J E e (fun v => twpJ S d J E (ctx (ofVal v)) Φ) ⊢ twpJ S d J E (ctx e) Φ := by
  have key : ∀ {Ψ : Val → PROP}, twpJ S d J E e Ψ ⊢ iprop(∀ Φ,
      (∀ v, Ψ v -∗ twpJ S d J E (ctx (ofVal v)) Φ) -∗ twpJ S d J E (ctx e) Φ) := by
    intro Ψ
    refine twpJ_ind_strong (X := fun (a : NSet Nm × Expr × (Val → PROP)) =>
      iprop(∀ (Φ : Val → PROP),
        (∀ v, a.2.2 v -∗ twpJ S d J a.1 (ctx (ofVal v)) Φ) -∗ twpJ S d J a.1 (ctx a.2.1) Φ)) ?_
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
      refine wpStep_bind ctx h (NSet.Subset.refl E) (fun _ => ?_) fun _ => and_elim_r
      iintro ⟨⟨H, -⟩, HK⟩
      iapply H $$ %Φ HK
  iintro H
  ihave H := key $$ H
  iapply H
  iintro %v H'
  iexact H'

/-- Weakening at a smaller mask (the form of `gwp_weaken`). -/
theorem twpJ_weaken (hE : NSet.Subset E₁ E₂) :
    twpJ S d J E₁ e Φ ∗ (∀ v, Φ v -∗ fupd S d E₁ E₁ (Ψ v)) ⊢ twpJ S d J E₂ e Ψ := by
  have key : twpJ S d J E₁ e Φ ⊢ iprop(∀ E₂ Ψ (_ : NSet.Subset E₁ E₂),
      (∀ v, Φ v -∗ fupd S d E₁ E₁ (Ψ v)) -∗ twpJ S d J E₂ e Ψ) := by
    refine twpJ_ind_strong (X := fun (a : NSet Nm × Expr × (Val → PROP)) =>
      iprop(∀ E₂ (Ψ : Val → PROP) (_ : NSet.Subset a.1 E₂),
        (∀ v, a.2.2 v -∗ fupd S d a.1 a.1 (Ψ v)) -∗ twpJ S d J E₂ a.2.1 Ψ)) ?_
    rintro ⟨E₁, e, Φ⟩
    refine forall_intro fun E₂ => forall_intro fun Ψ => forall_intro fun hE => wand_intro ?_
    refine Entails.trans ?_ (wpStep_twpJ_fold (E₂, e, Ψ))
    refine wpStep_weaken hE (fun e₂ => ?_) (fun _ => and_elim_r)
    iintro ⟨⟨H, -⟩, HΦ⟩
    iapply H $$ %E₂ %Ψ %hE HΦ
  iintro ⟨H, HΦ⟩
  ihave H := key $$ H
  iapply H $$ %E₂ %Ψ %hE HΦ

/-- Strong monotonicity, Iris's form (the wand at the larger mask), as today's `twp_strong_mono`. -/
theorem twpJ_strong_mono (hE : NSet.Subset E₁ E₂) :
    twpJ S d J E₁ e Φ ∗ (∀ v, Φ v -∗ fupd S d E₂ E₂ (Ψ v)) ⊢ twpJ S d J E₂ e Ψ := by
  have key : twpJ S d J E₁ e Φ ⊢ iprop(∀ E₂ Ψ (_ : NSet.Subset E₁ E₂),
      (∀ v, Φ v -∗ fupd S d E₂ E₂ (Ψ v)) -∗ twpJ S d J E₂ e Ψ) := by
    refine twpJ_ind_strong (X := fun (a : NSet Nm × Expr × (Val → PROP)) =>
      iprop(∀ E₂ (Ψ : Val → PROP) (_ : NSet.Subset a.1 E₂),
        (∀ v, a.2.2 v -∗ fupd S d E₂ E₂ (Ψ v)) -∗ twpJ S d J E₂ a.2.1 Ψ)) ?_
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

/-- At the empty interface the judgment is a fixed point of the step functional of the program. -/
theorem twpJ_empty_fp (a : NSet Nm × Expr × (Val → PROP)) :
    twpJ S d ∅ a.1 a.2.1 a.2.2 ⊣⊢ wpPre S d (fun a => twpJ S d ∅ a.1 a.2.1 a.2.2) a := by
  obtain ⟨E, e, Φ⟩ := a
  exact ⟨(twpJ_unfold (E, e, Φ)).1.trans (wpStep_empty.1.trans fupd_wpPre),
    wpPre_twpJ_fold (E, e, Φ)⟩

/-- The atomic rule: the inner judgment is against the empty interface (as `gwp_atomic`). -/
theorem twpJ_atomic {E₁ E₂ : NSet Nm} [Atomic (State := State) .WeaklyAtomic e] :
    fupd S d E₁ E₂ (twpJ S d ∅ E₂ e fun v => fupd S d E₂ E₁ (Φ v)) ⊢ twpJ S d J E₁ e Φ :=
  (wpPre_fp_atomic (W := fun a => twpJ S d ∅ a.1 a.2.1 a.2.2) twpJ_empty_fp).trans
    (twpJ_mono_iface (CallSpec.empty_le J))

end basic

/-! ## Closing -/

section close

variable {E : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- Proposed `CallSpec.twp_close`: a call specification whose calls are admissible in the total
judgment against `J` (callbacks judged there too) is removed. No guard, no measure: one
induction (`twpJ_ind`) and bind. -/
theorem CallSpec.twpJ_close {C J : CallSpec PROP Nm Expr Val}
    (hC : ∀ E e Q, C.spec (fun a => twpJ S d J a.1 a.2.1 a.2.2) E e Q ⊢ twpJ S d J E e Q) :
    twpJ S d (C ∪ J) E e Φ ⊢ twpJ S d J E e Φ := by
  refine twpJ_ind (X := fun a => twpJ S d J a.1 a.2.1 a.2.2) fun a => ?_
  obtain ⟨E, e, Φ⟩ := a
  refine wpStep_elim.trans ((fupd_mono ?_).trans fupd_twpJ)
  refine or_elim (wpPre_twpJ_fold _) ((CallSpec.union_call _).1.trans (or_elim ?_ call_twpJ))
  rw [CallSpec.call_eq]
  refine exists_elim fun ctx => exists_elim fun e' => pure_elim _ sep_elim_left fun h =>
    sep_elim_right.trans ?_
  obtain ⟨hctx, rfl⟩ := h
  haveI := hctx
  exact (hC _ _ _).trans (twpJ_bind ctx)

/-- The converse: if `C` is removed from every total judgment against `C ∪ J`, its calls are
admissible against `J` (so the hypothesis of `CallSpec.twpJ_close` is exact). -/
theorem CallSpec.twpJ_close_iff {C J : CallSpec PROP Nm Expr Val} :
    (∀ E e Q, C.spec (fun a => twpJ S d J a.1 a.2.1 a.2.2) E e Q ⊢ twpJ S d J E e Q) ↔
      ∀ E e Φ, twpJ S d (C ∪ J) E e Φ ⊢ twpJ S d J E e Φ :=
  ⟨fun hC _ _ _ => CallSpec.twpJ_close hC, fun h E e Q =>
    (C.mono (fun _ => twpJ_mono_iface CallSpec.le_union_right) E e Q).trans <|
      (CallSpec.twpJ_call_le CallSpec.le_union_left).trans (h E e Q)⟩

/-- The members of a family over tokens below `h` in the order `lt`. -/
def CallSpec.below {H : Type _} (tok : H → PROP) (lt : H → H → Prop)
    (C : H → CallSpec PROP Nm Expr Val) (h : H) : CallSpec PROP Nm Expr Val :=
  CallSpec.family (fun h' => iprop(⌜lt h' h⌝ ∗ tok h')) C

/-- A member below `h` is a call of the members below `h` (tokens `emp`), joined with any `J`. -/
theorem CallSpec.le_below_union {H : Type _} {lt : H → H → Prop}
    {C : H → CallSpec PROP Nm Expr Val} {h h' : H} (hlt : lt h' h) {J : CallSpec PROP Nm Expr Val} :
    C h' ≤ CallSpec.below (fun _ => iprop(emp)) lt C h ∪ J :=
  CallSpec.le_trans (C' := CallSpec.below (fun _ => iprop(emp)) lt C h)
    (fun W E e Q => (sep_emp.2.trans (sep_comm.1.trans
      (sep_mono_left (emp_sep.2.trans (sep_mono_left (pure_intro hlt)))))).trans
      (exists_intro (Ψ := fun h'' => iprop((⌜lt h'' h⌝ ∗ emp) ∗ (C h'').spec W E e Q)) h'))
    CallSpec.le_union_left

/-- Proposed `CallSpec.twp_close_wf`: a family over tokens, each member implemented against the
members below it and `J` (callbacks judged against `J`), is removed, by well-founded induction
on the members and `CallSpec.twpJ_close` at each. A call need not take a step. -/
theorem CallSpec.twpJ_close_wf {H : Type _} {tok : H → PROP} {lt : H → H → Prop}
    (hwf : WellFounded lt) {C : H → CallSpec PROP Nm Expr Val} {J : CallSpec PROP Nm Expr Val}
    (hC : ∀ h E e Q, tok h ∗ (C h).spec (fun a => twpJ S d J a.1 a.2.1 a.2.2) E e Q ⊢
      twpJ S d (CallSpec.below tok lt C h ∪ J) E e Q) :
    twpJ S d (CallSpec.family tok C ∪ J) E e Φ ⊢ twpJ S d J E e Φ := by
  have hb : ∀ h E e Φ, twpJ S d (CallSpec.below tok lt C h ∪ J) E e Φ ⊢ twpJ S d J E e Φ := by
    intro h
    induction h using hwf.induction with
    | _ h ih =>
      intro E e Φ
      refine CallSpec.twpJ_close fun E e Q => ?_
      show iprop(∃ h', (⌜lt h' h⌝ ∗ tok h') ∗ (C h').spec _ E e Q) ⊢ _
      refine exists_elim fun h' => ?_
      iintro ⟨⟨%hlt, Htok⟩, H⟩
      iapply ih h' hlt
      iapply hC h'
      isplitl [Htok]
      · iexact Htok
      · iexact H
  refine CallSpec.twpJ_close fun E e Q => ?_
  show iprop(∃ h, tok h ∗ (C h).spec _ E e Q) ⊢ _
  exact exists_elim fun h => (hC h E e Q).trans (hb h E e Q)

end close

end TotalCalls

/-! ## Total claims against an ambient call specification -/

namespace Claims
open TotalCalls
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {S : NSet Nm}

variable {C : Type _} (A : Claims PROP Nm K Expr Val C)

/-- The total judgment of a claim at the knowledge `G`, against `J`. -/
abbrev totalJ (S : NSet Nm) (J : CallSpec PROP Nm Expr Val) (G : C → PROP) (c : C) : PROP :=
  twpJ S (A.dec G) J (A.mask c) (A.expr c) (A.post G c)

/-- Proposed `Claims.tvalid lt S J`: the measured validity of the total judgment against `J`. -/
def tvalidJ (lt : C → C → Prop) (S : NSet Nm) (J : CallSpec PROP Nm Expr Val) (G : C → PROP)
    (c : C) : PROP :=
  Lattice.measured lt (A.totalJ S J) G c

def TConsistentJ (lt : C → C → Prop) (S : NSet Nm) (J : CallSpec PROP Nm Expr Val)
    (G : C → PROP) : Prop :=
  ∀ c, G c ⊢ A.tvalidJ lt S J G c

def tknownJ (lt : C → C → Prop) (S : NSet Nm) (J : CallSpec PROP Nm Expr Val) : C → PROP :=
  Lattice.known (A.tvalidJ lt S J)

/-- The licence below `c`: runs of the claims of `G` below `c`. -/
def runBelow (lt : C → C → Prop) (G : C → PROP) (c : C) : CallSpec PROP Nm Expr Val :=
  CallSpec.family (fun c' => iprop(⌜lt c' c⌝ ∗ G c')) (A.runOne G)

variable {A} {lt : C → C → Prop} {J : CallSpec PROP Nm Expr Val} {G : C → PROP} {c : C}

omit [BIAffine PROP] in
/-- Theorem 5 against `J`, unchanged. -/
theorem TConsistentJ.twp (hwf : WellFounded lt) (hG : A.TConsistentJ lt S J G) (c : C) :
    G c ⊢ twpJ S (A.dec G) J (A.mask c) (A.expr c) (A.post G c) :=
  Lattice.le_of_le_measured hwf (T := A.totalJ S J) (y := G) hG c

omit [BIAffine PROP] in
theorem tknownJ_twp (hwf : WellFounded lt) (c : C) :
    A.tknownJ lt S J c ⊢ twpJ S (A.dec (A.tknownJ lt S J)) J (A.mask c) (A.expr c)
      (A.post (A.tknownJ lt S J) c) :=
  TConsistentJ.twp hwf (Lattice.known_consistent (V := A.tvalidJ lt S J)) c

/-- A run of a claim from a token that gives its total judgment against `J` is admissible in
that judgment. -/
theorem family_runOne_twpJ {Tk : C → PROP}
    (hT : ∀ c, Tk c ⊢ twpJ S (A.dec G) J (A.mask c) (A.expr c) (A.post G c))
    (E : NSet Nm) (e : Expr) (Q : Val → PROP) :
    (CallSpec.family Tk (A.runOne G)).spec
        (fun a => twpJ S (A.dec G) J a.1 a.2.1 a.2.2) E e Q ⊢
      twpJ S (A.dec G) J E e Q := by
  rw [A.family_runOne_spec]
  iintro ⟨%c, HT, %hc, HQ⟩
  obtain ⟨rfl, hE, -⟩ := hc
  iapply twpJ_weaken hE
  isplitl [HT]
  · iapply hT c
    iexact HT
  · iintro %v Hv
    imodintro
    iapply HQ
    iexact Hv

/-- Proposed `Claims.TConsistent.twp_close`: a totally consistent knowledge closes its licence
(the total `Consistent.pwp_close`), from Theorem 5 and `CallSpec.twpJ_close`. -/
theorem TConsistentJ.twp_close (hwf : WellFounded lt) (hG : A.TConsistentJ lt S J G)
    {E : NSet Nm} {e : Expr} {Φ : Val → PROP} :
    twpJ S (A.dec G) (A.iface J G) E e Φ ⊢ twpJ S (A.dec G) J E e Φ :=
  CallSpec.twpJ_close (family_runOne_twpJ (TConsistentJ.twp hwf hG))

/-- Proposed usability rule: a claim is known of total correctness if, at every global
knowledge, its expression satisfies the total judgment against the runs of the claims below it
and `J` (the claims below are called by the rule of a call, as `Claims.gwp_run`). -/
theorem tknownJ_intro_run {P : PROP}
    (h : ∀ G, Generated (A.tvalidJ lt S J) G →
      P ⊢ twpJ S (A.dec G) (A.runBelow lt G c ∪ J) (A.mask c) (A.expr c) (A.post G c)) :
    P ⊢ A.tknownJ lt S J c :=
  NoStepIndex.known_intro fun G hG => Lattice.le_guard (M := PROP) fun hrun => (h G hG).trans <|
    CallSpec.twpJ_close <| family_runOne_twpJ (Tk := fun c' => iprop(⌜lt c' c⌝ ∗ G c'))
      (fun c' => pure_elim _ sep_elim_left fun hlt => sep_elim_right.trans (hrun c' hlt))

end Claims

end NoStepIndex

#print axioms NoStepIndex.TotalCalls.CallSpec.twpJ_close_wf
#print axioms NoStepIndex.Claims.tknownJ_intro_run
#print axioms NoStepIndex.TotalCalls.twpJ_empty_eq

/-! ## A smallest closed example: the factorial as a measured family of operations -/

namespace NoStepIndex
namespace TotalCalls
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State ECtxItem BinOp UnOp BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation

section heap

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]
variable {S : NSet Nm} {d : K → PROP} {J : CallSpec PROP Nm Exp Val} {E : NSet Nm}
  {Φ : Val → PROP}
variable {e r r' : Exp} {ctx : Exp → Exp} {φ : Prop} {n : Nat}

theorem twpJ_bind_reshape [h : Reshape e ctx r] :
    twpJ S d J E r (fun v => twpJ S d J E (ctx (ofVal v)) Φ) ⊢ twpJ S d J E e Φ := by
  have := h.context
  rw [← h.fill_eq]
  exact twpJ_bind ctx

theorem twpJ_pure_reshape [h : Reshape e ctx r] [hp : PureExec φ n r r'] (hφ : φ) :
    twpJ S d J E (ctx r') Φ ⊢ twpJ S d J E e Φ :=
  wpPre_fp_pure_reshape (W := fun a => twpJ S d J a.1 a.2.1 a.2.2) wpPre_twpJ_fold hφ

theorem twpJ_rec_reshape {fv v : Val} {f x : Binder} {body : Exp}
    [h : Reshape e ctx (Exp.app (ofVal fv) (ofVal v))] (hf : fv = .rec_ f x body) :
    twpJ S d J E (ctx ((body.subst f fv).subst x v)) Φ ⊢ twpJ S d J E e Φ := by
  subst hf
  exact twpJ_pure_reshape (hp := HeapLang.instPureExecBeta) trivial

end heap

macro "hlJ_pure" : tactic => `(tactic| ((first
  | hl_strict iapply twpJ_pure_reshape trivial
  | hl_strict iapply twpJ_pure_reshape rfl); try hl_norm))
macro "hlJ_pures" : tactic => `(tactic| repeat hlJ_pure)
macro "hlJ_rec" : tactic =>
  `(tactic| ((hl_strict iapply twpJ_rec_reshape (by rfl)); try hl_norm))
macro "hlJ_bind" : tactic => `(tactic| hl_strict iapply twpJ_bind_reshape)
macro "hlJ_value" : tactic => `(tactic| hl_strict iapply twpJ_value)

namespace Example

open Knowledge.KnotFactorial (factorial factorial_succ)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]
variable {S : NSet Nm} {d : K → PROP} {E : NSet Nm}

/-- The recursive factorial. -/
def factV : Val := hl_val(rec f n := if n = #0 then #1 else n * f (n - #1))

/-- The operation "`factV` at `n`": the members of the family, indexed by the argument. -/
def factSpec (n : Nat) : CallSpec PROP Nm Exp Val where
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

theorem factSpec_intro {k : Nat} {W : NSet Nm × Exp × (Val → PROP) → PROP} {E : NSet Nm}
    {Q : Val → PROP} :
    Q hl_val(#(factorial k)) ⊢ (factSpec k).spec W E hl(v(&factV) #(k)) Q :=
  emp_sep.2.trans (sep_mono_left (pure_intro rfl))

/-- Each member is implemented against the members below it: the recursive call at `k` is a
call of the member `k < k + 1`. No induction on `n` in the proof. -/
theorem factSpec_impl (n : Nat) (E : NSet Nm) (e : Exp) (Q : Val → PROP) :
    iprop(emp) ∗ (factSpec n).spec (fun a => twpJ S d ∅ a.1 a.2.1 a.2.2) E e Q ⊢
      twpJ S d (CallSpec.below (fun _ => iprop(emp)) (· < ·) factSpec n ∪ ∅) E e Q := by
  show iprop(emp) ∗ iprop(⌜e = hl(v(&factV) #(n))⌝ ∗ Q hl_val(#(factorial n))) ⊢ _
  iintro ⟨-, %he, HQ⟩
  subst he
  hlJ_rec
  cases n with
  | zero =>
    hlJ_pures
    hlJ_value
    rw [show (hl_val(#1) : Val) = hl_val(#((factorial 0 : Nat))) from rfl]
    iexact HQ
  | succ k =>
    hlJ_pure
    isimp only [show decide (((k + 1 : Nat) : Int) = 0) = false from decide_eq_false (by omega)]
    hlJ_pures
    isimp only [show ((k + 1 : Nat) : Int) - 1 = (k : Int) by omega]
    hlJ_bind
    iapply CallSpec.twpJ_call_le (C := factSpec k) (CallSpec.le_below_union (Nat.lt_succ_self k))
    iapply factSpec_intro
    hlJ_pures
    hlJ_value
    rw [show ((k + 1 : Nat) : Int) * (factorial k : Int) = ((factorial (k + 1) : Nat) : Int) by
      rw [factorial_succ, Int.natCast_mul]]
    iexact HQ

/-- The family of all members. -/
abbrev factFamily : CallSpec PROP Nm Exp Val := CallSpec.family (fun _ => iprop(emp)) factSpec

/-- A client against the family: one call. -/
theorem client_twp :
    ⊢ twpJ S d (factFamily ∪ ∅) E hl(v(&factV) #((5 : Nat)))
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
    ⊢ twpJ S d ∅ E hl(v(&factV) #((5 : Nat))) (fun v => iprop(⌜v = hl_val(#120)⌝)) :=
  client_twp.trans (CallSpec.twpJ_close_wf (tok := fun _ => iprop(emp)) (lt := (· < ·))
    Nat.lt_wfRel.wf factSpec_impl)

open Knowledge.StoredTask (TBase TProp) in
/-- The closed theorem: the run terminates from the empty heap (today's `twp_total_heap`, through
`twpJ_empty_eq`). -/
theorem fact_total :
    Relation.StronglyNormalizing ErasedStep ([hl(v(&factV) #((5 : Nat)))], (default : State)) := by
  have h := fact_closed (PROP := TProp Nat TBase) (S := below (Rank.succ (0 : Nat)))
    (d := Knowledge.KnotFactorial.factDecT (I := Nat) (B := TBase) 0)
    (E := below (Rank.succ (0 : Nat)))
  rw [show twpJ _ _ ∅ _ _ _ = twp _ _ _ _ _ from congrFun twpJ_empty_eq (_, _, _)] at h
  exact twp_total_heap h

/-! ## Why the closing of the total judgment cannot be guarded -/

open Basics.HeapLangBasic (loopProg loopProg_step)

/-- The operation "`loopProg` returns, with any postcondition". -/
def loopSpec : CallSpec PROP Nm Exp Val where
  spec _ _ e _ := iprop(⌜e = loopProg⌝)
  mono _ _ _ _ _ _ := .rfl
  wand _ _ _ _ _ := sep_elim_left
  not_value _ _ _ _ := pure_mono fun h => h ▸ rfl
  mask_mono _ _ _ _ _ _ := .rfl

/-- The hypothesis of the guarded closing (`CallSpec.pwp_close`'s, at `twpJ`) holds for
`loopSpec`: its call takes one program step (the β-step to itself) into the judgment against
`loopSpec`, where the call rule proves it again. -/
theorem loopSpec_guarded (E : NSet Nm) (e : Exp) (Q : Val → PROP) :
    loopSpec.spec (fun a => twpJ S d (loopSpec ∪ ∅) a.1 a.2.1 a.2.2) E e Q ⊢
      wpStep S d ∅ (fun a => twpJ S d (loopSpec ∪ ∅) a.1 a.2.1 a.2.2) (E, e, Q) := by
  refine pure_elim _ .rfl fun h => ?_
  subst h
  refine Entails.trans ?_ (wpPre_wpStep.trans .rfl)
  refine Entails.trans ?_ (wpPre_pure_step loopProg_step)
  exact (pure_intro rfl).trans (CallSpec.twpJ_call_le (C := loopSpec) CallSpec.le_union_left)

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

open Knowledge.StoredTask (TBase TProp) in
/-- **No guarded closing for the total judgment.** At the instance of `fact_total`, the statement
of `CallSpec.pwp_close` with `twpJ` in place of `pwp` is false: at `loopSpec` its hypothesis
holds (`loopSpec_guarded`) and its conclusion would make `loopProg` terminate. -/
theorem no_guarded_total_close :
    ¬ ∀ (C J : CallSpec (TProp Nat TBase) (IName Nat) Exp Val),
      (∀ E e Q, C.spec (fun a => twpJ (below (Rank.succ (0 : Nat)))
          (Knowledge.KnotFactorial.factDecT (I := Nat) (B := TBase) 0) (C ∪ J) a.1 a.2.1 a.2.2)
          E e Q ⊢
        wpStep (below (Rank.succ (0 : Nat)))
          (Knowledge.KnotFactorial.factDecT (I := Nat) (B := TBase) 0) J
          (fun a => twpJ (below (Rank.succ (0 : Nat)))
            (Knowledge.KnotFactorial.factDecT (I := Nat) (B := TBase) 0) (C ∪ J)
            a.1 a.2.1 a.2.2) (E, e, Q)) →
      ∀ E e (Φ : Val → TProp Nat TBase),
        twpJ (below (Rank.succ (0 : Nat)))
            (Knowledge.KnotFactorial.factDecT (I := Nat) (B := TBase) 0) (C ∪ J) E e Φ ⊢
          twpJ (below (Rank.succ (0 : Nat)))
            (Knowledge.KnotFactorial.factDecT (I := Nat) (B := TBase) 0) J E e Φ := by
  intro hclose
  have h := (CallSpec.twpJ_call_le (S := below (Rank.succ (0 : Nat)))
    (d := Knowledge.KnotFactorial.factDecT (I := Nat) (B := TBase) 0)
    (E := below (Rank.succ (0 : Nat))) (e := loopProg) (Φ := fun _ => iprop(True))
    (C := loopSpec) (J := loopSpec ∪ ∅) CallSpec.le_union_left)
  have h' := (pure_intro (PROP := TProp Nat TBase) (P := iprop(emp)) (rfl : loopProg = loopProg)).trans
    (h.trans (hclose loopSpec ∅ loopSpec_guarded _ _ _))
  rw [show twpJ _ _ ∅ _ _ _ = twp _ _ _ _ _ from congrFun twpJ_empty_eq (_, _, _)] at h'
  exact not_sn_loop _ (twp_total_heap h')

end Example
end TotalCalls
end NoStepIndex

#print axioms NoStepIndex.TotalCalls.Example.fact_total
#print axioms NoStepIndex.TotalCalls.Example.no_guarded_total_close

/-! ## Fitting (the port of `fits_twp_of`) -/

namespace NoStepIndex
namespace TotalCalls
open Iris Iris.BI ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language
universe u v
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]
variable {b : I} {S E : NSet (IName I)} {d : Label I B GF U → IProp I B GF} {e : Expr}
  {Φ : Val → IProp I B GF} {J : CallSpec (IProp I B GF) (IName I) Expr Val}

theorem fits_twpJ_of (hw : Fits b (wsat S d)) (hS : NSet.Subset S (below b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v)) (hJ : J.FitsAt b)
    (hE : NSet.Subset E (below b)) (hΦ : ∀ v, Fits b (Φ v)) : Fits b (twpJ S d J E e Φ) :=
  fits_lfp_of (ConfBelow b) wpStep_monotone (fits_wpStep hw hS hσ hfork hJ) (a := (E, e, Φ))
    ⟨hE, hΦ⟩

end TotalCalls
end NoStepIndex

module

public import NoStepIndex.ProgramLogic.WeakestPre.Call
public import NoStepIndex.ProgramLogic.WeakestPre.Simulation

/-! # Linking with a hidden library

A client verified over the names `S` against `J' ∪ J` does not see the library that implements
`J'`: neither its persistent handles `R` nor its invariants, named in `T`. Linking gives the
program over `S ∪ T` against `J`, every mask enlarged by `T` (`CallSpec.pwp_link`), when each
call of `J'` at a mask that contains `T`, with `R`, takes one step against `J` into the weakest
precondition that still has `J'`, as in `CallSpec.pwp_close`. The proof is simulation along
`linkMap T R`: the handles, at the masks that contain `T`, closed upward in the mask. The calls of
`J` must keep `R` and `T` for the weakest preconditions they mention (`CallSpec.Frames`), as every
specification that mentions none does. See `docs/two-foundations.md` §3. -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation
open ToVal (ofVal)

/-! ## Specifications that keep a frame -/

namespace CallSpec

section frames

variable {PROP : Type _} [BI PROP] {Nm Expr State Obs Val : Type _}
  [Language Expr State Obs Val] {R : PROP} {T : NSet Nm}

/-- `J` keeps `R` above `T`: at a mask that contains `T`, `R` and a call that satisfies `J` give a
call that satisfies `J` whose weakest preconditions are at masks that contain `T` and hold `R`. -/
def Frames (R : PROP) (T : NSet Nm) (J : CallSpec PROP Nm Expr Val) : Prop :=
  ∀ W E e Q, NSet.Subset T E →
    R ∗ J.spec W E e Q ⊢ J.spec (fun a => iprop(⌜NSet.Subset T a.1⌝ ∗ R ∗ W a)) E e Q

/-- A specification that does not use the weakest preconditions it is given keeps every
frame. -/
theorem Frames.of_const [BIAffine PROP] {J : CallSpec PROP Nm Expr Val}
    (h : ∀ W W' E e Q, J.spec W E e Q ⊢ J.spec W' E e Q) : J.Frames R T :=
  fun _ E e Q _ => sep_elim_right.trans (h _ _ E e Q)

theorem Frames.empty [BIAffine PROP] : (∅ : CallSpec PROP Nm Expr Val).Frames R T :=
  Frames.of_const fun _ _ _ _ _ => .rfl

theorem Frames.union {J J' : CallSpec PROP Nm Expr Val} (hJ : J.Frames R T)
    (hJ' : J'.Frames R T) : (J ∪ J').Frames R T :=
  fun W E e Q hT => sep_or_left.1.trans (or_mono (hJ W E e Q hT) (hJ' W E e Q hT))

theorem Frames.family {α : Type _} {tok : α → PROP} {J : α → CallSpec PROP Nm Expr Val}
    (h : ∀ i, (J i).Frames R T) : (family tok J).Frames R T :=
  fun W E e Q hT => sep_exists_left.1.trans <| exists_mono fun i =>
    sep_left_comm.1.trans (sep_mono_right (h i W E e Q hT))

/-- The hypothesis of `gwp_mono_callSpec_persistent` from a specification `J` that keeps `R` and a
containment of `J` in `J'` under `R`. -/
theorem Frames.sep_spec [BIAffine PROP] {R : PROP} [Persistent R] {J J' : CallSpec PROP Nm Expr Val}
    (hJ : J.Frames R NSet.empty) (h : ∀ W E e Q, R ∗ J.spec W E e Q ⊢ J'.spec W E e Q)
    (W : NSet Nm × Expr × (Val → PROP) → PROP) (E : NSet Nm) (e : Expr) (Q : Val → PROP) :
    R ∗ J.spec W E e Q ⊢ J'.spec (fun a => iprop(R ∗ W a)) E e Q :=
  (persistent_entails_right sep_elim_left).trans <| (sep_mono_right (hJ W E e Q
    (NSet.empty_subset E))).trans <| (h _ E e Q).trans (J'.mono (fun _ => sep_elim_right) E e Q)

end frames

end CallSpec

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

/-! ## The link map -/

section linkMap

variable {S : NSet Nm} {d : K → PROP} {J : CallSpec PROP Nm Expr Val} {T : NSet Nm} {R : PROP}
  {W W' : NSet Nm × Expr × (Val → PROP) → PROP} {E E' : NSet Nm} {e : Expr} {Φ : Val → PROP}

/-- The link map: a family `W` with the handles `R`, at the masks that contain `T`, closed upward
in the mask. -/
def linkMap (T : NSet Nm) (R : PROP) (W : NSet Nm × Expr × (Val → PROP) → PROP) :
    NSet Nm × Expr × (Val → PROP) → PROP := fun a =>
  iprop(⌜NSet.Subset T a.1⌝ ∗ R ∗ ∃ E', ⌜NSet.Subset E' a.1⌝ ∗ W (E', a.2.1, a.2.2))

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
theorem linkMap_intro (hT : NSet.Subset T E) (hE : NSet.Subset E' E) :
    R ∗ W (E', e, Φ) ⊢ linkMap T R W (E, e, Φ) := by
  dsimp only [linkMap]
  iintro ⟨HR, HW⟩
  isplitr
  · ipureintro; exact hT
  isplitl [HR]
  · iexact HR
  iexists E'
  isplitr
  · ipureintro; exact hE
  · iexact HW

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
theorem linkMap_galois :
    linkMap T R W ≤ W' ↔ W ≤ fun a => iprop(∀ E, ⌜NSet.Subset a.1 E⌝ -∗ ⌜NSet.Subset T E⌝ -∗
      R -∗ W' (E, a.2.1, a.2.2)) := by
  rw [Lattice.pi_le_iff_entails, Lattice.pi_le_iff_entails]
  constructor
  · rintro h ⟨E₁, e₁, Φ₁⟩
    iintro HW %E₂ %hE %hT HR
    iapply h (E₂, e₁, Φ₁)
    iapply linkMap_intro hT hE
    isplitl [HR]
    · iexact HR
    · iexact HW
  · rintro h ⟨E₂, e₂, Φ₂⟩
    dsimp only [linkMap]
    iintro ⟨%hT, HR, %E₁, %hE, HW⟩
    iapply (h (E₁, e₂, Φ₂)) $$ HW %E₂ %hE %hT HR

omit [ProgramG PROP State Val] in
/-- The link map carries the closure into the closure: bind and the masked update move to the
larger mask, and the smaller mask of a weakening is absorbed by the map. -/
theorem linkMap_wpClo [Persistent R] (a : NSet Nm × Expr × (Val → PROP)) :
    linkMap T R (wpClo S d W) a ⊢ wpClo S d (linkMap T R W) a := by
  obtain ⟨E, e, Φ⟩ := a
  change iprop(⌜NSet.Subset T E⌝ ∗ R ∗ ∃ E₁, ⌜NSet.Subset E₁ E⌝ ∗
      (bindClo W (E₁, e, Φ) ∨ weakenClo S d W (E₁, e, Φ) ∨ fupdClo S d W (E₁, e, Φ))) ⊢
    iprop(bindClo (linkMap T R W) (E, e, Φ) ∨ weakenClo S d (linkMap T R W) (E, e, Φ) ∨
      fupdClo S d (linkMap T R W) (E, e, Φ))
  iintro ⟨%hT, #HR, %E₁, %hE, (H | H | H)⟩
  · ileft
    dsimp only [bindClo]
    icases H with ⟨%ctx, %e₀, %Ψ, %h, H, HK⟩
    iexists ctx, e₀, Ψ
    isplitr
    · ipureintro; exact h
    isplitl [H]
    · iapply linkMap_intro hT hE
      isplitr
      · iexact HR
      · iexact H
    · iintro %v HΨ
      iapply linkMap_intro hT hE
      isplitr
      · iexact HR
      · iapply HK
        iexact HΨ
  · iright
    ileft
    dsimp only [weakenClo]
    icases H with ⟨%E₂, %Ψ, %h, H, HK⟩
    iexists E, Ψ
    isplitr
    · ipureintro; exact NSet.Subset.refl E
    isplitl [H]
    · iapply linkMap_intro hT (h.trans hE)
      isplitr
      · iexact HR
      · iexact H
    · iintro %v HΨ
      iapply fupd_mask_mono (h.trans hE)
      iapply HK
      iexact HΨ
  · iright
    iright
    dsimp only [fupdClo]
    iapply fupd_mask_mono hE
    iapply fupd_mono (linkMap_intro hT hE)
    iapply fupd_frame_left
    isplitr
    · iexact HR
    · iexact H

/-- One step against `J` at a smaller mask, with `R`, is one step against `J` into the link map at
a mask that contains `T`: the reduct and the forked threads receive `R` (`wpPre_sep_persistent`),
and a call of `J` keeps it (`hJ`). -/
theorem wpStep_linkMap [Persistent R] (hTS : NSet.Subset T S) (hJ : J.Frames R T)
    (hT : NSet.Subset T E) (hE : NSet.Subset E' E) :
    R ∗ wpStep S d J W (E', e, Φ) ⊢ wpStep S d J (linkMap T R W) (E, e, Φ) := by
  refine (sep_mono_right (wpStep_elim.trans (fupd_mask_mono hE))).trans
    (fupd_frame_left.trans (fupd_mono (sep_or_left.1.trans (or_mono ?_ ?_))))
  · exact wpPre_sep_persistent.trans (wpPre_mono_fupdLe (fun _ _ _ => .rfl) hE
      (fun _ _ => linkMap_intro hT hE) fun _ _ => linkMap_intro hTS (NSet.Subset.refl S))
  · have hW : ∀ a, iprop(⌜NSet.Subset T a.1⌝ ∗ R ∗ W a) ⊢ linkMap T R W a := fun ⟨_, _, _⟩ =>
      pure_elim _ sep_elim_left fun h =>
        sep_elim_right.trans (linkMap_intro h (NSet.Subset.refl _))
    rw [CallSpec.call_eq, CallSpec.call_eq]
    iintro ⟨#HR, %ctx, %e', %hctx, H⟩
    iexists ctx, e'
    isplitr
    · ipureintro; exact hctx
    iapply J.mono hW
    iapply J.wand _ E e' (fun v => W (E', ctx (ofVal v), Φ))
    isplitl [H]
    · iapply hJ _ E e' _ hT
      isplitr
      · iexact HR
      · iapply J.mask_mono _ E' E e' _ hE
        iexact H
    · iintro %v Hv
      iapply linkMap_intro hT hE
      isplitr
      · iexact HR
      · iexact Hv

end linkMap

/-! ## Linking -/

namespace CallSpec

section link

variable {S : NSet Nm} {d : K → PROP} {J' J : CallSpec PROP Nm Expr Val} {T : NSet Nm} {R : PROP}
  [Persistent R]

/-- One step against `J' ∪ J` of the weakest precondition that has `J'`, with `R`, at a mask below
one that contains `T`, is one step against `J` into the link map of that weakest precondition: a
call of `J'` takes the step of its implementation (`hJ'`) in its evaluation context
(`wpStep_bind`). -/
theorem wpStep_link (hTS : NSet.Subset T S) (hJ : J.Frames R T)
    (hJ' : ∀ E e Q, NSet.Subset T E →
      R ∗ J'.spec (fun a => pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
        wpStep S d J (fun a => pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Q))
    {E E' : NSet Nm} {e : Expr} {Φ : Val → PROP} (hT : NSet.Subset T E)
    (hE : NSet.Subset E' E) :
    R ∗ wpStep S d (J' ∪ J) (fun a => pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2) (E', e, Φ) ⊢
      wpStep S d J (linkMap T R fun a => pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) := by
  have hcall : R ∗ J'.call (fun a => pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2) (E', e, Φ) ⊢
      wpStep S d J (fun a => pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) := by
    rw [call_eq]
    iintro ⟨#HR, %ctx, %e', %h, H⟩
    obtain ⟨hctx, rfl⟩ := h
    haveI := hctx
    icases persistent_entails_right (J'.not_value _ _ _ _) $$ H with ⟨%hnv, H⟩
    iapply wpStep_bind ctx hnv (NSet.Subset.refl E) (R := emp)
      (Ψ := fun v => pwp S d (J' ∪ J) ⊥ E (ctx (ofVal v)) Φ)
      (W := fun a => pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2)
      (W' := fun a => pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2)
      (fun _ => sep_emp.1.trans (gwp_bind ctx)) fun _ => .rfl
    isplitl [H]
    · iapply hJ' _ e' _ hT
      isplitr
      · iexact HR
      · iapply J'.mask_mono _ E' E _ _ hE
        iapply J'.mono_post fun _ => gwp_mask_mono hE
        iexact H
    · iempintro
  refine (sep_mono_right (wpStep_elim.trans (fupd_mask_mono hE))).trans
    (fupd_frame_left.trans ((fupd_mono (Entails.trans ?_ wpStep_elim)).trans fupd_trans))
  iintro ⟨#HR, H | H⟩
  · iapply wpStep_linkMap hTS hJ hT hE
    isplitr
    · iexact HR
    · iapply wpPre_wpStep
      iexact H
  ihave H := (call_union _).1 $$ H
  icases H with (H | H)
  · iapply wpStep_linkMap hTS hJ hT (NSet.Subset.refl E)
    isplitr
    · iexact HR
    · iapply hcall
      isplitr
      · iexact HR
      · iexact H
  · iapply wpStep_linkMap hTS hJ hT hE
    isplitr
    · iexact HR
    · iapply call_wpStep
      iexact H

/-- Closing a call specification whose implementation holds the persistent `R`: at a mask that
contains `T ⊆ S`, `R` and the weakest precondition against `J' ∪ J` give one against `J` if each
call of `J'` at a mask that contains `T`, with `R`, takes one step against `J` into the weakest
precondition that still has `J'` (`hJ'`), and the calls of `J` keep `R` above `T` (`hJ`). -/
theorem pwp_close_frame (hTS : NSet.Subset T S) (hJ : J.Frames R T)
    (hJ' : ∀ E e Q, NSet.Subset T E →
      R ∗ J'.spec (fun a => pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
        wpStep S d J (fun a => pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Q))
    {E : NSet Nm} {e : Expr} {Φ : Val → PROP} (hE : NSet.Subset T E) :
    R ∗ pwp S d (J' ∪ J) ⊥ E e Φ ⊢ pwp S d J ⊥ E e Φ := by
  have h := Lattice.gpaco_bot_sim (F₁ := wpStep S d (J' ∪ J)) (clo₁ := wpClo S d)
    (F₂ := wpStep S d J) (clo₂ := wpClo S d) (ρ := linkMap T R) (r₂ := Lattice.bot)
    (g₂ := Lattice.bot) wpStep_monotone wpStep_monotone wpClo_monotone
    (fun _ _ => linkMap_galois) (fun _ => Lattice.pi_le_iff_entails.2 linkMap_wpClo)
    fun g _ hg => by
      rw [← pwp_bot_eq_gpaco] at hg ⊢
      rw [← noHyp_eq_bot]
      refine Lattice.pi_le_iff_entails.2 fun ⟨E', e', Φ'⟩ => ?_
      have hm : ∀ a, linkMap T R (fun a => pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2) a ⊢
          gwp S d J g g a.1 a.2.1 a.2.2 := fun ⟨_, _, _⟩ =>
        (Lattice.pi_le_iff_entails.1 hg _).trans (gwp_base (r := g))
      change iprop(⌜NSet.Subset T E'⌝ ∗ R ∗ ∃ E₁, ⌜NSet.Subset E₁ E'⌝ ∗
          wpStep S d (J' ∪ J) (fun a => pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2) (E₁, e', Φ')) ⊢
        gwp S d J ⊥ g E' e' Φ'
      iintro ⟨%hT, #HR, %E₁, %hE₁, H⟩
      iapply gwp_step
      iapply wpStep_monotone hm (E', e', Φ')
      iapply wpStep_link hTS hJ hJ' hT hE₁
      isplitr
      · iexact HR
      · iexact H
  rw [← pwp_bot_eq_gpaco, ← pwp_bot_eq_gpaco] at h
  exact (linkMap_intro hE (NSet.Subset.refl E)).trans (h (E, e, Φ))

/-- Linking with a hidden library: a client verified over `S` against `J' ∪ J`, with the
persistent handles `R` of a library whose invariants are named in `T`, is a weakest precondition
over `S ∪ T` against `J` at its mask enlarged by `T`, if each call of `J'` at a mask that contains
`T` takes one step against `J` into the weakest precondition over `S ∪ T` that still has `J'`
(`hJ'`), and the calls of `J` keep `R` above `T` (`hJ`). No condition relates `S` and `T`. -/
theorem pwp_link (hJ : J.Frames R T)
    (hJ' : ∀ E e Q, NSet.Subset T E →
      R ∗ J'.spec (fun a => pwp (NSet.union S T) d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
        wpStep (NSet.union S T) d J
          (fun a => pwp (NSet.union S T) d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Q))
    {E : NSet Nm} {e : Expr} {Φ : Val → PROP} :
    R ∗ pwp S d (J' ∪ J) ⊥ E e Φ ⊢ pwp (NSet.union S T) d J ⊥ (NSet.union E T) e Φ :=
  (sep_mono_right ((gwp_mono_domain (NSet.subset_union_left S T)).trans
    (gwp_mask_mono (NSet.subset_union_left E T)))).trans
    (pwp_close_frame (fun _ => Or.inr) hJ hJ' fun _ => Or.inr)

end link

end CallSpec

end NoStepIndex

end

module

public import NoStepIndex.ProgramLogic.WeakestPre.Call
public import NoStepIndex.ProgramLogic.WeakestPre.Simulation

/-! # Linking with a hidden library

Linking is the closing of a call specification (`ProgramLogic/WeakestPre/Call.lean`) under a frame
of handles and at larger masks; `CallSpec.pwp_close` is its case with no frame. Linking hides a set
of names. A client verified against `J' ∪ J` does not see the library that implements `J'`:
neither its persistent handles `R` nor the names `T` of its invariants. Linking gives the program
against `J` under the same bound, at its mask enlarged by `T` (`CallSpec.pwp_link`), when each call
of `J'` at a mask that contains `T`, with `R`, takes one step against `J` into the weakest
precondition that still has `J'`. Forked threads run at the full mask, which contains `T`, so no
condition relates `T` and the bound. The proof is simulation along `linkMap T R`: the handles, at
the masks that contain `T`, closed upward in the mask. The calls of `J` must keep `R` and `T` for
the weakest preconditions they mention (`CallSpec.Frames`), as every specification that mentions
none does. See `docs/two-foundations.md` §3. -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation
open ToVal (ofVal)

/-! ## Specifications that keep a frame -/

namespace CallSpec

section frames

variable {PROP : Type _} [BI PROP] {Expr State Obs Val : Type _}
  [Language Expr State Obs Val] {R : PROP} {T : NSet Name}

/-- `J` keeps `R` above `T`: at a mask that contains `T`, `R` and a call that satisfies `J` give a
call that satisfies `J` whose weakest preconditions are at masks that contain `T` and hold `R`. -/
def Frames (R : PROP) (T : NSet Name) (J : CallSpec PROP Expr Val) : Prop :=
  ∀ W E e Q, T ⊆ E →
    R ∗ J.spec W E e Q ⊢ J.spec (fun a => iprop(⌜T ⊆ a.1⌝ ∗ R ∗ W a)) E e Q

/-- A specification that does not use the weakest preconditions it is given keeps every
frame. -/
theorem Frames.of_const [BIAffine PROP] {J : CallSpec PROP Expr Val}
    (h : ∀ W W' E e Q, J.spec W E e Q ⊢ J.spec W' E e Q) : J.Frames R T :=
  fun _ E e Q _ => sep_elim_right.trans (h _ _ E e Q)

theorem Frames.empty [BIAffine PROP] : (∅ : CallSpec PROP Expr Val).Frames R T :=
  Frames.of_const fun _ _ _ _ _ => .rfl

theorem Frames.union {J J' : CallSpec PROP Expr Val} (hJ : J.Frames R T)
    (hJ' : J'.Frames R T) : (J ∪ J').Frames R T :=
  fun W E e Q hT => sep_or_left.1.trans (or_mono (hJ W E e Q hT) (hJ' W E e Q hT))

theorem Frames.family {α : Type _} {tok : α → PROP} {J : α → CallSpec PROP Expr Val}
    (h : ∀ i, (J i).Frames R T) : (family tok J).Frames R T :=
  fun W E e Q hT => sep_exists_left.1.trans <| exists_mono fun i =>
    sep_left_comm.1.trans (sep_mono_right (h i W E e Q hT))

/-- The hypothesis of `gwp_mono_callSpec_persistent` from a specification `J` that keeps `R` and a
containment of `J` in `J'` under `R`. -/
theorem Frames.sep_spec [BIAffine PROP] {R : PROP} [Persistent R] {J J' : CallSpec PROP Expr Val}
    (hJ : J.Frames R ∅) (h : ∀ W E e Q, R ∗ J.spec W E e Q ⊢ J'.spec W E e Q)
    (W : Conf PROP Expr Val → PROP) (E : NSet Name) (e : Expr) (Q : Val → PROP) :
    R ∗ J.spec W E e Q ⊢ J'.spec (fun a => iprop(R ∗ W a)) E e Q :=
  (persistent_entails_right sep_elim_left).trans <| (sep_mono_right (hJ W E e Q
    empty_subset)).trans <| (h _ E e Q).trans (J'.mono (fun _ => sep_elim_right) E e Q)

end frames

end CallSpec

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]

/-! ## The link map -/

section linkMap

variable {β : Bound I} {d : Label I B GF U → IProp I B GF} {J : CallSpec (IProp I B GF) Expr Val}
  {T : NSet Name} {R : IProp I B GF} {W W' : Conf (IProp I B GF) Expr Val → IProp I B GF}
  {E E' : NSet Name} {e : Expr} {Φ : Val → IProp I B GF}

/-- The link map: a family `W` with the handles `R`, at the masks that contain `T`, closed upward
in the mask. -/
def linkMap (T : NSet Name) (R : IProp I B GF) (W : Conf (IProp I B GF) Expr Val → IProp I B GF) :
    Conf (IProp I B GF) Expr Val → IProp I B GF := fun a =>
  iprop(⌜T ⊆ a.1⌝ ∗ R ∗ ∃ E', ⌜E' ⊆ a.1⌝ ∗ W (E', a.2.1, a.2.2))

omit [ProgramG (IProp I B GF) State Val] in
theorem linkMap_intro (hT : T ⊆ E) (hE : E' ⊆ E) :
    R ∗ W (E', e, Φ) ⊢ linkMap T R W (E, e, Φ) := by
  dsimp only [linkMap]
  iintro ⟨HR, HW⟩
  iframe HR HW %hT %hE

omit [ProgramG (IProp I B GF) State Val] in
theorem linkMap_galois :
    linkMap T R W ≤ W' ↔ W ≤ fun a => iprop(∀ E, ⌜a.1 ⊆ E⌝ -∗ ⌜T ⊆ E⌝ -∗
      R -∗ W' (E, a.2.1, a.2.2)) := by
  rw [Lattice.pi_le_iff_entails, Lattice.pi_le_iff_entails]
  constructor
  · rintro h ⟨E₁, e₁, Φ₁⟩
    iintro HW %E₂ %hE %hT HR
    iapply h (E₂, e₁, Φ₁)
    iapply linkMap_intro hT hE
    iframe HR HW
  · rintro h ⟨E₂, e₂, Φ₂⟩
    dsimp only [linkMap]
    iintro ⟨%hT, HR, %E₁, %hE, HW⟩
    iapply (h (E₁, e₂, Φ₂)) $$ HW %E₂ %hE %hT HR

omit [ProgramG (IProp I B GF) State Val] in
/-- The link map carries the closure into the closure: bind and the masked update move to the
larger mask, and the smaller mask of a weakening is absorbed by the map. -/
theorem linkMap_wpClo [Persistent R] (a : Conf (IProp I B GF) Expr Val) :
    linkMap T R (wpClo β d W) a ⊢ wpClo β d (linkMap T R W) a := by
  obtain ⟨E, e, Φ⟩ := a
  dsimp only [linkMap]
  simp only [wpClo_eq, bindClo_eq, weakenClo_eq, fupdClo_eq]
  iintro ⟨%hT, #HR, %E₁, %hE, (⟨%ctx, %e₀, %Ψ, %h, H, HK⟩ | ⟨%E₂, %Ψ, %h, H, HK⟩ | H)⟩
  · ileft
    iexists ctx, e₀, Ψ
    iframe %h
    isplitl [H]
    · iapply linkMap_intro hT hE
      iframe HR H
    · iintro %v HΨ
      iapply linkMap_intro hT hE
      iframe HR
      iapply HK $$ HΨ
  · iright
    ileft
    iexists E, Ψ
    isplitr
    · ipureintro; exact subset_refl
    isplitl [H]
    · iapply linkMap_intro hT (subset_trans h hE)
      iframe HR H
    · iintro %v HΨ
      iapply fupd_mask_mono (subset_trans h hE) $$ (HK $$ HΨ)
  · iright
    iright
    iapply fupd_mask_mono hE
    iapply fupd_mono (linkMap_intro hT hE)
    iapply fupd_frame_left
    iframe HR H

/-- One step against `J` at a smaller mask, with `R`, is one step against `J` into the link map at
a mask that contains `T`: the reduct and the forked threads, at the full mask, receive `R`
(`wpPre_sep_persistent`), and a call of `J` keeps it (`hJ`). -/
theorem wpStep_linkMap [Persistent R] (hJ : J.Frames R T) (hT : T ⊆ E) (hE : E' ⊆ E) :
    R ∗ wpStep β d J W (E', e, Φ) ⊢ wpStep β d J (linkMap T R W) (E, e, Φ) := by
  refine (sep_mono_right (wpStep_elim.trans (fupd_mask_mono hE))).trans
    (fupd_frame_left.trans (fupd_mono (sep_or_left.1.trans (or_mono ?_ ?_))))
  · exact wpPre_sep_persistent.trans (wpPre_mono_fupdLe (fun _ _ _ => .rfl) hE
      (fun _ _ => linkMap_intro hT hE) fun _ _ => linkMap_intro (NSet.subset_univ T) subset_refl)
  · have hW : ∀ a, iprop(⌜T ⊆ a.1⌝ ∗ R ∗ W a) ⊢ linkMap T R W a := fun ⟨_, _, _⟩ =>
      pure_elim _ sep_elim_left fun h =>
        sep_elim_right.trans (linkMap_intro h subset_refl)
    rw [CallSpec.call_eq, CallSpec.call_eq]
    iintro ⟨#HR, %ctx, %e', %hctx, H⟩
    iexists ctx, e'
    iframe %hctx
    iapply J.mono hW
    iapply J.wand _ E e' (fun v => W (E', ctx (ofVal v), Φ))
    isplitl [H]
    · iapply hJ _ E e' _ hT
      iframe HR
      iapply J.mask_mono _ E' E e' _ hE $$ H
    · iintro %v Hv
      iapply linkMap_intro hT hE
      iframe HR Hv

end linkMap

/-! ## Linking -/

namespace CallSpec

section link

variable {β : Bound I} {d : Label I B GF U → IProp I B GF} {J' J : CallSpec (IProp I B GF) Expr Val}
  {T : NSet Name} {R : IProp I B GF}
  [Persistent R]

/-- One step against `J' ∪ J` of the weakest precondition that has `J'`, with `R`, at a mask below
one that contains `T`, is one step against `J` into the link map of that weakest precondition: a
call of `J'` takes the step of its implementation (`hJ'`) in its evaluation context
(`wpStep_bind`). -/
theorem wpStep_link (hJ : J.Frames R T)
    (hJ' : ∀ E e Q, T ⊆ E →
      R ∗ J'.spec (pwpConf β d (J' ∪ J) ⊥) E e Q ⊢
        wpStep β d J (pwpConf β d (J' ∪ J) ⊥) (E, e, Q))
    {E E' : NSet Name} {e : Expr} {Φ : Val → IProp I B GF} (hT : T ⊆ E)
    (hE : E' ⊆ E) :
    R ∗ wpStep β d (J' ∪ J) (pwpConf β d (J' ∪ J) ⊥) (E', e, Φ) ⊢
      wpStep β d J (linkMap T R (pwpConf β d (J' ∪ J) ⊥)) (E, e, Φ) := by
  have hcall : R ∗ J'.call (pwpConf β d (J' ∪ J) ⊥) (E', e, Φ) ⊢
      wpStep β d J (pwpConf β d (J' ∪ J) ⊥) (E, e, Φ) := by
    rw [call_eq]
    iintro ⟨#HR, %ctx, %e', %h, H⟩
    obtain ⟨hctx, rfl⟩ := h
    haveI := hctx
    icases persistent_entails_right (J'.not_value _ _ _ _) $$ H with ⟨%hnv, H⟩
    iapply wpStep_bind ctx hnv subset_refl (R := emp)
      (Ψ := fun v => pwp β d (J' ∪ J) ⊥ E (ctx (ofVal v)) Φ)
      (W := pwpConf β d (J' ∪ J) ⊥)
      (W' := pwpConf β d (J' ∪ J) ⊥)
      (fun _ => sep_emp.1.trans (gwp_bind ctx)) fun _ => .rfl
    isplitl [H]
    · iapply hJ' _ e' _ hT
      iframe HR
      iapply J'.mask_mono _ E' E _ _ hE
      iapply J'.mono_post (fun _ => gwp_mask_mono hE) $$ H
    · iempintro
  refine (sep_mono_right (wpStep_elim.trans (fupd_mask_mono hE))).trans
    (fupd_frame_left.trans ((fupd_mono (Entails.trans ?_ wpStep_elim)).trans fupd_trans))
  iintro ⟨#HR, H | H⟩
  · iapply wpStep_linkMap hJ hT hE
    iframe HR
    iapply wpPre_wpStep $$ H
  icases (call_union _).1 $$ H with (H | H)
  · iapply wpStep_linkMap hJ hT subset_refl
    iframe HR
    iapply hcall
    iframe HR H
  · iapply wpStep_linkMap hJ hT hE
    iframe HR
    iapply call_wpStep $$ H

/-- Closing a call specification whose implementation holds the persistent `R`: at a mask that
contains the names `T`, `R` and the weakest precondition against `J' ∪ J` give one against `J` if
each call of `J'` at a mask that contains `T`, with `R`, takes one step against `J` into the weakest
precondition that still has `J'` (`hJ'`), and the calls of `J` keep `R` above `T` (`hJ`). -/
theorem pwp_close_frame (hJ : J.Frames R T)
    (hJ' : ∀ E e Q, T ⊆ E →
      R ∗ J'.spec (pwpConf β d (J' ∪ J) ⊥) E e Q ⊢
        wpStep β d J (pwpConf β d (J' ∪ J) ⊥) (E, e, Q))
    {E : NSet Name} {e : Expr} {Φ : Val → IProp I B GF} (hE : T ⊆ E) :
    R ∗ pwp β d (J' ∪ J) ⊥ E e Φ ⊢ pwp β d J ⊥ E e Φ := by
  have h := Lattice.gpaco_bot_sim (F₁ := wpStep β d (J' ∪ J)) (clo₁ := wpClo β d)
    (F₂ := wpStep β d J) (clo₂ := wpClo β d) (ρ := linkMap T R) (r₂ := Lattice.bot)
    (g₂ := Lattice.bot) wpStep_monotone wpStep_monotone wpClo_monotone
    (fun _ _ => linkMap_galois) (fun _ => Lattice.pi_le_iff_entails.2 linkMap_wpClo)
    fun g _ hg => by
      rw [← pwp_bot_eq_gpaco] at hg ⊢
      rw [← noHyp_eq_bot]
      refine Lattice.pi_le_iff_entails.2 fun ⟨E', e', Φ'⟩ => ?_
      have hm : ∀ a, linkMap T R (pwpConf β d (J' ∪ J) ⊥) a ⊢
          gwpConf β d J g g a := fun ⟨_, _, _⟩ =>
        (Lattice.pi_le_iff_entails.1 hg _).trans (gwp_base (r := g))
      dsimp only [linkMap]
      refine Entails.trans ?_ gwp_step
      iintro ⟨%hT, #HR, %E₁, %hE₁, H⟩
      iapply wpStep_monotone hm (E', e', Φ')
      iapply wpStep_link hJ hJ' hT hE₁
      iframe HR H
  rw [← pwp_bot_eq_gpaco, ← pwp_bot_eq_gpaco] at h
  exact (linkMap_intro hE subset_refl).trans (h (E, e, Φ))

/-- Linking with a hidden library: a client verified against `J' ∪ J`, with the persistent handles
`R` of a library whose invariants are named in `T`, is a weakest precondition against `J` under the
same bound at its mask enlarged by `T`, if each call of `J'` at a mask that contains `T` takes one
step against `J` into the weakest precondition that still has `J'` (`hJ'`), and the calls of `J`
keep `R` above `T` (`hJ`). -/
theorem pwp_link (hJ : J.Frames R T)
    (hJ' : ∀ E e Q, T ⊆ E →
      R ∗ J'.spec (pwpConf β d (J' ∪ J) ⊥) E e Q ⊢
        wpStep β d J (pwpConf β d (J' ∪ J) ⊥) (E, e, Q))
    {E : NSet Name} {e : Expr} {Φ : Val → IProp I B GF} :
    R ∗ pwp β d (J' ∪ J) ⊥ E e Φ ⊢ pwp β d J ⊥ (E ∪ T) e Φ :=
  (sep_mono_right (gwp_mask_mono union_subset_left)).trans
    (pwp_close_frame hJ hJ' union_subset_right)

end link

end CallSpec

end NoStepIndex

end

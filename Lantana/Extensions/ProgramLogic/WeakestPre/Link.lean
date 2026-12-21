/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.Call
public import Lantana.ProgramLogic.WeakestPre.Simulation

/-! # Linking with a hidden library

Linking is the closing of a call specification under a frame of handles and at larger masks: a
client verified against `J' ∪ J`, which sees neither the persistent handles `R` of the library that
implements `J'` nor the names `T` of its invariants, is a weakest precondition against `J` under
the same bound at its mask enlarged by `T` (`LCallSpec.plwp_link`). The proof is simulation along
`linkMap T R`. Forked threads run at the full mask, which contains `T`, so no condition relates `T`
and the bound; the calls of `J` must keep `R` above `T` (`LCallSpec.Frames`). A specification
given by triples is closed by implementations that are weakest preconditions against `J`
(`LCallSpec.plwp_close_triples`), also under a frame (`LCallSpec.plwp_close_triples_frame`). See
`docs/program-logic.md`, §2.4.

## Main statements
`LCallSpec.Frames`, `linkMap`, `LCallSpec.plwp_close_frame`, `LCallSpec.plwp_link`,
`LCallSpec.plwp_close_triples`, `LCallSpec.plwp_close_triples_frame` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext)
open Iris.ProgramLogic.EvContext (fill)
open Iris.ProgramLogic.ToVal (ofVal)
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-! ## Specifications that keep a frame -/

namespace LCallSpec

section frames

variable {Expr State Event Val : Type} [Language Expr State Event Val] {R : iProp B GF}
  {T : NSet Name}

/-- `J` keeps `R` above `T`: at a mask that contains `T`, `R` and a call that satisfies `J` give a
call that satisfies `J` whose weakest preconditions are at masks that contain `T` and hold `R`. -/
def Frames (R : iProp B GF) (T : NSet Name) (J : LCallSpec B GF Expr Val) : Prop :=
  ∀ W i E e Q, T ⊆ E →
    R ∗ J.spec W i E e Q ⊢ J.spec (fun a => iprop(⌜T ⊆ a.2.1⌝ ∗ R ∗ W a)) i E e Q

/-- A specification that does not read its family keeps every frame. -/
theorem Frames.of_const {J : LCallSpec B GF Expr Val}
    (h : ∀ W W' i E e Q, J.spec W i E e Q ⊢ J.spec W' i E e Q) : J.Frames R T :=
  fun _ i E e Q _ => sep_elim_right.trans (h _ _ i E e Q)

/-- The empty specification keeps every frame. -/
theorem Frames.empty : (∅ : LCallSpec B GF Expr Val).Frames R T :=
  Frames.of_const fun _ _ _ _ _ _ => .rfl

/-- A union keeps the frames of both sides. -/
theorem Frames.union {J J' : LCallSpec B GF Expr Val} (hJ : J.Frames R T)
    (hJ' : J'.Frames R T) : (J ∪ J').Frames R T :=
  fun W i E e Q hT => sep_or_left.1.trans (or_mono (hJ W i E e Q hT) (hJ' W i E e Q hT))

/-- A family over tokens keeps the frames of its members. -/
theorem Frames.family {α : Type _} {tok : α → iProp B GF} {J : α → LCallSpec B GF Expr Val}
    (h : ∀ a, (J a).Frames R T) : (family tok J).Frames R T :=
  fun W i E e Q hT => sep_exists_left.1.trans <| exists_mono fun a =>
    sep_left_comm.1.trans (sep_mono_right (h a W i E e Q hT))

/-- A specification given by triples does not read its family, so it keeps every frame. -/
theorem Frames.triples {α : Type _} {P : α → ThreadId → iProp B GF} {op : α → Expr}
    {M : α → NSet Name} {Q : α → ThreadId → Val → iProp B GF} :
    (triples P op M Q).Frames R T :=
  Frames.of_const fun _ _ _ _ _ _ => .rfl

/-- The hypothesis of `glwp_mono_callSpec_persistent`, from a specification that keeps `R`. -/
theorem Frames.sep_spec [Persistent R] {J J' : LCallSpec B GF Expr Val}
    (hJ : J.Frames R ∅) (h : ∀ W i E e Q, R ∗ J.spec W i E e Q ⊢ J'.spec W i E e Q)
    (W : LConf B GF Expr Val → iProp B GF) (i : ThreadId) (E : NSet Name) (e : Expr)
    (Q : Val → iProp B GF) :
    R ∗ J.spec W i E e Q ⊢ J'.spec (fun a => iprop(R ∗ W a)) i E e Q :=
  (persistent_entails_right sep_elim_left).trans <| (sep_mono_right (hJ W i E e Q
    empty_subset)).trans <| (h _ i E e Q).trans (J'.mono (fun _ => sep_elim_right) i E e Q)

end frames

end LCallSpec

variable {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-! ## The link map -/

/-- The link map: a family `W` with the handles `R`, at the masks that contain `T`, closed upward
in the mask. -/
def linkMap (T : NSet Name) (R : iProp B GF) (W : LConf B GF Expr Val → iProp B GF) :
    LConf B GF Expr Val → iProp B GF := fun a =>
  iprop(⌜T ⊆ a.2.1⌝ ∗ R ∗ ∃ E', ⌜E' ⊆ a.2.1⌝ ∗ W (a.1, E', a.2.2.1, a.2.2.2))

section linkMap

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val} {T : NSet Name} {R : iProp B GF}
  {W W' : LConf B GF Expr Val → iProp B GF} {i : ThreadId} {E E' : NSet Name} {e : Expr}
  {Φ : Val → iProp B GF}

/-- A family with the handles, at a mask that contains `T`, enlarged. -/
theorem linkMap_intro (hT : T ⊆ E) (hE : E' ⊆ E) :
    R ∗ W (i, E', e, Φ) ⊢ linkMap T R W (i, E, e, Φ) := by
  dsimp only [linkMap]
  iintro ⟨HR, HW⟩
  iframe HR HW %hT %hE

/-- The right adjoint of the link map: at every larger mask that contains `T`, from `R`. -/
theorem linkMap_galois :
    linkMap T R W ≤ W' ↔ W ≤ fun a => iprop(∀ E, ⌜a.2.1 ⊆ E⌝ -∗ ⌜T ⊆ E⌝ -∗
      R -∗ W' (a.1, E, a.2.2.1, a.2.2.2)) := by
  rw [Lattice.pi_le_iff_entails, Lattice.pi_le_iff_entails]
  constructor
  · rintro h ⟨i₁, E₁, e₁, Φ₁⟩
    iintro HW %E₂ %hE %hT HR
    iapply h (i₁, E₂, e₁, Φ₁)
    iapply linkMap_intro hT hE
    iframe HR HW
  · rintro h ⟨i₂, E₂, e₂, Φ₂⟩
    dsimp only [linkMap]
    iintro ⟨%hT, HR, %E₁, %hE, HW⟩
    iapply (h (i₂, E₁, e₂, Φ₂)) $$ HW %E₂ %hE %hT HR

/-- The link map carries the closure into the closure. -/
theorem linkMap_lwpClo [Persistent R] (a : LConf B GF Expr Val) :
    linkMap T R (lwpClo (Ectx := Ectx) β d W) a ⊢ lwpClo β d (linkMap T R W) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  dsimp only [linkMap]
  dsimp only [lwpClo, lwp.bindClo, lwp.weakenClo, lwp.mupdClo, lwp.stateInterpClo]
  iintro ⟨%hT, #HR, %E₁, %hE,
    (⟨%K, %E₂, %e₀, %Ψ, %h, H, HK⟩ | ⟨%E₂, %Ψ, %h, H, HK⟩ | H | ⟨%he, %E₂, H⟩)⟩
  · ileft
    iexists K, E, e₀, Ψ
    isplitr
    · ipureintro
      exact ⟨h.1, h.2.1, subset_refl⟩
    isplitl [H]
    · iapply linkMap_intro hT (subset_trans h.2.2 hE)
      iframe HR H
    · iintro %v HΨ
      iapply linkMap_intro hT hE
      iframe HR
      iapply HK $$ HΨ
  · iright
    ileft
    iexists E, Ψ
    isplitr
    · ipureintro
      exact subset_refl
    isplitl [H]
    · iapply linkMap_intro hT (subset_trans h hE)
      iframe HR H
    · iintro %v HΨ
      iapply mupd_mask_mono hE $$ (HK $$ HΨ)
  · iright
    iright
    ileft
    iapply mupd_mask_mono hE
    iapply mupd_mono (linkMap_intro hT hE)
    iapply mupd_frame_left
    iframe HR H
  · iright
    iright
    iright
    iframe %he
    iexists E₂
    iintro %K %n %σ %es %tp %hK %hi Hs
    imod fupd_mask_subset (β := β) (d := d) hE with Hclose
    imod H $$ %K %n %σ %es %tp %hK %hi Hs with H
    imodintro
    iapply mupdBase_wand $$ [Hclose] H
    iintro H
    imod H with ⟨Hs, H⟩
    imodintro
    iframe Hs
    iapply mupd_trans
    iapply mupd_wand $$ [Hclose] H
    iintro H
    iapply fupd_mupd
    imod Hclose
    imodintro
    iapply linkMap_intro hT hE
    iframe HR H

/-- One step against `J`, with the handles, at a larger mask that contains `T`, is one step into
the link map, when the calls of `J` keep `R` above `T`. -/
theorem lwpStep_linkMap [Persistent R] (hJ : J.Frames R T) (hT : T ⊆ E) (hE : E' ⊆ E) :
    R ∗ lwpStep β d J W (i, E', e, Φ) ⊢ lwpStep β d J (linkMap T R W) (i, E, e, Φ) := by
  cases he : toVal e with
  | some v =>
    rw [lwpStep_of_toVal_some he, lwpStep_of_toVal_some he]
    exact sep_elim_right.trans (mupd_mask_mono hE)
  | none =>
    rw [lwpStep_of_toVal_none he, lwpStep_of_toVal_none he]
    refine (sep_mono_right (lwp.mupdAt_mask_mono hE)).trans <| sep_comm.1.trans <|
      lwp.mupdAt_frame_right.trans (lwp.mupdAt_mono ?_)
    refine sep_comm.1.trans (sep_or_left.1.trans (or_mono ?_ ?_))
    · refine lwpPre_sep_persistent.trans ?_
      rw [lwpPre_of_toVal_none he, lwpPre_of_toVal_none he]
      exact (lwp.step_mask_mono hE).trans <| lwp.step_mono fun _ _ _ => sep_mono
        (linkMap_intro hT hE)
        (BigSepL.bigSepL_mono_of_forall (linkMap_intro (NSet.subset_univ T) subset_refl))
    · have hW : ∀ a, iprop(⌜T ⊆ a.2.1⌝ ∗ R ∗ W a) ⊢ linkMap T R W a := fun ⟨_, _, _, _⟩ =>
        pure_elim _ sep_elim_left fun h => sep_elim_right.trans (linkMap_intro h subset_refl)
      rw [LCallSpec.call_eq, LCallSpec.call_eq]
      iintro ⟨#HR, %K, %e', %hK, H⟩
      iexists K, e'
      iframe %hK
      iapply J.mono hW
      iapply J.wand _ i E e' (fun v => W (i, E', fill K (ofVal v), Φ))
      isplitl [H]
      · iapply hJ _ i E e' _ hT
        iframe HR
        iapply J.mask_mono _ i E' E e' _ hE $$ H
      · iintro %v Hv
        iapply linkMap_intro hT hE
        iframe HR Hv

end linkMap

/-! ## Linking -/

namespace LCallSpec

section link

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J' J : LCallSpec B GF Expr Val} {T : NSet Name} {R : iProp B GF} [Persistent R]

/-- One step against `J' ∪ J` of the client, with the handles, at a larger mask that contains `T`,
is one step against `J` into the link map: a call of `J'` is the step of its implementation. -/
theorem lwpStep_link (hJ : J.Frames R T)
    (hJ' : ∀ i E e Q, T ⊆ E →
      R ∗ J'.spec (plwpConf β d (J' ∪ J) ⊥) i E e Q ⊢
        lwpStep β d J (plwpConf β d (J' ∪ J) ⊥) (i, E, e, Q))
    {i : ThreadId} {E E' : NSet Name} {e : Expr} {Φ : Val → iProp B GF} (hT : T ⊆ E)
    (hE : E' ⊆ E) :
    R ∗ lwpStep β d (J' ∪ J) (plwpConf β d (J' ∪ J) ⊥) (i, E', e, Φ) ⊢
      lwpStep β d J (linkMap T R (plwpConf β d (J' ∪ J) ⊥)) (i, E, e, Φ) := by
  cases he : toVal e with
  | some v =>
    rw [lwpStep_of_toVal_some he, lwpStep_of_toVal_some he]
    exact sep_elim_right.trans (mupd_mask_mono hE)
  | none =>
    have hcall : R ∗ J'.call (plwpConf β d (J' ∪ J) ⊥) (i, E', e, Φ) ⊢
        lwpStep β d J (plwpConf β d (J' ∪ J) ⊥) (i, E, e, Φ) := by
      rw [call_eq]
      iintro ⟨#HR, %K, %e', %h, H⟩
      obtain ⟨hK, rfl⟩ := h
      icases persistent_entails_right (J'.not_value _ _ _ _ _) $$ H with ⟨%hnv, H⟩
      iapply lwpStep_bind K hnv subset_refl (R := iprop(emp))
        (Ψ := fun v => plwp β d (J' ∪ J) ⊥ i E (fill K (ofVal v)) Φ)
        (W := plwpConf β d (J' ∪ J) ⊥) (W' := plwpConf β d (J' ∪ J) ⊥)
        (fun _ => sep_emp.1.trans (glwp_bind K)) fun _ => .rfl
      isplitl [H]
      · iapply hJ' _ E e' _ hT
        iframe HR
        iapply J'.mask_mono _ _ E' E _ _ hE
        iapply J'.mono_post (fun _ => glwp_mask_mono hE) $$ H
      · iempintro
    rw [lwpStep_of_toVal_none he]
    refine (sep_mono_right (lwp.mupdAt_mask_mono hE)).trans <| sep_comm.1.trans <|
      lwp.mupdAt_frame_right.trans ((lwp.mupdAt_mono ?_).trans (mupdAt_lwpStep he))
    iintro ⟨H, #HR⟩
    icases H with (H | H)
    · iapply lwpStep_linkMap hJ hT hE
      iframe HR
      iapply lwpPre_lwpStep $$ H
    icases (call_union _).1 $$ H with (H | H)
    · iapply lwpStep_linkMap hJ hT subset_refl
      iframe HR
      iapply hcall
      iframe HR H
    · iapply lwpStep_linkMap hJ hT hE
      iframe HR
      iapply call_lwpStep $$ H

/-- Closing a call specification whose implementation holds the persistent `R` and runs at masks
that contain `T`, when the calls of `J` keep `R` above `T`. -/
theorem plwp_close_frame (hJ : J.Frames R T)
    (hJ' : ∀ i E e Q, T ⊆ E →
      R ∗ J'.spec (plwpConf β d (J' ∪ J) ⊥) i E e Q ⊢
        lwpStep β d J (plwpConf β d (J' ∪ J) ⊥) (i, E, e, Q))
    {i : ThreadId} {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF} (hE : T ⊆ E) :
    R ∗ plwp β d (J' ∪ J) ⊥ i E e Φ ⊢ plwp β d J ⊥ i E e Φ := by
  have h := Lattice.gpaco_bot_sim (F₁ := lwpStep β d (J' ∪ J))
    (clo₁ := lwpClo (Ectx := Ectx) β d) (F₂ := lwpStep β d J) (clo₂ := lwpClo β d)
    (ρ := linkMap T R) (r₂ := Lattice.bot) (g₂ := Lattice.bot) lwpStep_monotone
    lwpStep_monotone lwpClo_monotone (fun _ _ => linkMap_galois)
    (fun _ => Lattice.pi_le_iff_entails.2 linkMap_lwpClo) fun g _ hg => by
      rw [← plwp_bot_eq_gpaco] at hg ⊢
      rw [← noHyp_eq_bot]
      refine Lattice.pi_le_iff_entails.2 fun ⟨i', E', e', Φ'⟩ => ?_
      have hm : ∀ a, linkMap T R (plwpConf β d (J' ∪ J) ⊥) a ⊢ glwpConf β d J g g a := fun a =>
        (Lattice.pi_le_iff_entails.1 hg a).trans (glwp_base (r := g))
      dsimp only [linkMap]
      refine Entails.trans ?_ glwp_step
      iintro ⟨%hT, #HR, %E₁, %hE₁, H⟩
      iapply lwpStep_monotone hm (i', E', e', Φ')
      iapply lwpStep_link hJ hJ' hT hE₁
      iframe HR H
  rw [← plwp_bot_eq_gpaco, ← plwp_bot_eq_gpaco] at h
  exact (linkMap_intro hE subset_refl).trans (h (i, E, e, Φ))

/-- Linking: a client against `J' ∪ J` with the handles `R` of the library that implements `J'`
is a weakest precondition against `J` at its mask enlarged by the names `T` of the library. -/
theorem plwp_link (hJ : J.Frames R T)
    (hJ' : ∀ i E e Q, T ⊆ E →
      R ∗ J'.spec (plwpConf β d (J' ∪ J) ⊥) i E e Q ⊢
        lwpStep β d J (plwpConf β d (J' ∪ J) ⊥) (i, E, e, Q))
    {i : ThreadId} {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF} :
    R ∗ plwp β d (J' ∪ J) ⊥ i E e Φ ⊢ plwp β d J ⊥ i (E ∪ T) e Φ :=
  (sep_mono_right (glwp_mask_mono union_subset_left)).trans
    (plwp_close_frame hJ hJ' union_subset_right)

end link

/-! ## Closing a specification given by triples -/

section triples

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J' J : LCallSpec B GF Expr Val}

/-- A weakest precondition against `J` whose guarded hypothesis is the weakest precondition
against `J' ∪ J` takes one step against `J` into it. -/
private theorem lwpStep_of_plwp_union {i : ThreadId} {E : NSet Name} {e : Expr}
    {Q : Val → iProp B GF} :
    plwp β d J (plwpConf β d (J' ∪ J) ⊥) i E e Q ⊢
      lwpStep β d J (plwpConf β d (J' ∪ J) ⊥) (i, E, e, Q) :=
  plwp_unfold.1.trans <| lwpStep_monotone (fun _ =>
    (glwp_mono_callSpec le_union_right).trans glwp_hyp_self) _

variable {α : Type _} {P : α → ThreadId → iProp B GF} {op : α → Expr} {M : α → NSet Name}
  {Q : α → ThreadId → Val → iProp B GF}

/-- Closing a specification given by triples: each call of `op a` by thread `i` from `P a i` is a
weakest precondition against `J` at the mask `M a` into `Q a i`. -/
theorem plwp_close_triples (himpl : ∀ a i, P a i ⊢ plwp β d J ⊥ i (M a) (op a) (Q a i))
    {i : ThreadId} {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF} :
    plwp β d (triples P op M Q ∪ J) ⊥ i E e Φ ⊢ plwp β d J ⊥ i E e Φ :=
  plwp_close fun i E e' Ψ => by
    iintro ⟨%a, HP, %h, HΨ⟩
    obtain ⟨rfl, hE, -⟩ := h
    iapply lwpStep_of_plwp_union
    iapply plwp_wand
    isplitl [HP]
    · iapply glwp_mask_mono hE
      iapply himpl $$ HP
    · iexact HΨ

/-- Closing a specification given by triples whose implementation holds the persistent `R` and
runs at the masks `M a ∪ T`, when the calls of `J` keep `R` above `T`. -/
theorem plwp_close_triples_frame {T : NSet Name} {R : iProp B GF} [Persistent R]
    (hJ : J.Frames R T) (himpl : ∀ a i, R ∗ P a i ⊢ plwp β d J ⊥ i (M a ∪ T) (op a) (Q a i))
    {i : ThreadId} {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF} (hT : T ⊆ E) :
    R ∗ plwp β d (triples P op M Q ∪ J) ⊥ i E e Φ ⊢ plwp β d J ⊥ i E e Φ :=
  plwp_close_frame hJ (fun i E e' Ψ hT' => by
    iintro ⟨#HR, %a, HP, %h, HΨ⟩
    obtain ⟨rfl, hE, -⟩ := h
    iapply lwpStep_of_plwp_union
    iapply plwp_wand
    isplitl [HP]
    · iapply glwp_mask_mono fun x hx => (mem_union.1 hx).elim (hE x) (hT' x)
      iapply himpl
      iframe HR HP
    · iexact HΨ) hT

end triples

end LCallSpec

end Lantana

end

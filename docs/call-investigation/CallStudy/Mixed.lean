import CallStudy.Tail
import NoStepIndex.Limits.ProgramLogic.PlainNotKnown
import NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask

/-! A cell with a mixed contract. The same task occurs as the output of a wand
and as the argument of a transformer. The task opens this very cell. -/

noncomputable section
namespace NoStepIndex.CallStudy.Mixed
open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation Ordinals
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask
  (CellU Base CellGF WProp cellInv cellInv_acc)

abbrev pass : Val := hl_val(λ f, f #())
abbrev reader (l : Loc) : Val := hl_val(λ _, &pass (!#l))
abbrev entry (l : Loc) : Exp := hl(&(reader l) #())
abbrev relay (l : Loc) : Exp := hl(&pass &(reader l))

abbrev contract {PROP : Type _} [BI PROP] (U X V : PROP) : PROP :=
  iprop(□ (U -∗ X) ∗ □ (X -∗ V))

/-- The first wand requires the external handle. The second consumes its result. -/
abbrev body (X : Exp → WProp) (r : Ordinal.{0}) (l : Loc) : WProp :=
  iprop(l ↦ reader l ∗ contract (cellInv ⊤ r l) (X (entry l)) (X (relay l)))

abbrev interp (X : Exp → WProp) : (s : Ordinal.{0}) → LabelAt Base CellGF CellU s → WProp
  | s, .cell l => body X s l

abbrev jobs : Claims Base CellGF CellU Exp Val Exp where
  dec G := dec (interp G)
  expr e := e
  mask _ := ⊤
  pre _ _ := iprop(True)
  post _ _ _ := iprop(True)

theorem fits_body {s b : Ordinal.{0}} (hs : s < b) {G : Exp → WProp}
    (hg : FitsAll b G) (l : Loc) : Fits b (body G s l) :=
  (fits_pointsTo _ _ _).sep (((fits_invAt hs).wand (hg _)).intuitionistically.sep
    ((hg _).wand (hg _)).intuitionistically)

theorem ranked (b : Ordinal.{0}) : jobs.AtRank b where
  decBelow G h := DecBelow.dec_of_fits (D := interp G) fun _ x hs => by
    cases x with
    | cell l => exact fits_body hs h l
  fits_pre _ _ _ := fits_true b
  fits_post _ _ _ _ := fits_true b
  fits_stateInterp σ := fits_heapInterp (H := HeapLang.HeapF) b σ.heap
  fits_forkPost _ := fits_true b

abbrev bound (r : Ordinal.{0}) : Bound Ordinal.{0} := .rank (Rank.succ r)
abbrev token (r : Ordinal.{0}) := jobs.known (bound r) ∅
abbrev plain (r : Ordinal.{0}) (e : Exp) : WProp :=
  pwp (bound r) (dec (interp (token r))) ∅ ⊥ ⊤ e (fun _ => iprop(True))

variable {r : Ordinal.{0}} {l : Loc} {G : Exp → WProp}

theorem entry_step : entry l -ᵖ-> hl(&pass (!#l)) := purePrimStep_beta
theorem relay_step : relay l -ᵖ-> entry l := purePrimStep_beta

/-- Common physical proof, independent of how the continuation is invoked. -/
theorem load_and_apply {J : CallSpec Base CellGF Exp Val}
    {X Y : Conf Base CellGF Exp Val → WProp}
    (use : G (relay l) ⊢ gwp (bound r) (dec (interp G)) J X Y ⊤
      (relay l) (fun _ => iprop(True))) :
    cellInv ⊤ r l ⊢ gwp (bound r) (dec (interp G)) J X Y ⊤
      hl(&pass (!#l)) (fun _ => iprop(True)) := by
  iintro #I
  wp_bind
  imod cellInv_acc (D := interp G) subset_refl $$ I with
    ⟨⟨Hl, #He, #Hf⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · isplitl [Hl]
    · iexact Hl
    · unfold contract
      iframe He Hf
  imodintro
  iapply use
  iapply Hf
  iapply He $$ I

theorem via_hypotheses : cellInv ⊤ r l ⊢ token r (entry l) := by
  unfold token
  rw [← known_eq]
  exact cofix_step jobs entry_step fun G _ => wand_intro <| sep_elim_left.trans <|
    load_and_apply <| sep_true_mpr.trans (resume jobs (G := G) (c := relay l) rfl)

theorem via_licence : cellInv ⊤ r l ⊢ token r (entry l) :=
  jobs.known_intro_pure_step entry_step fun G _ => wand_intro <| sep_elim_left.trans <|
    load_and_apply <| sep_true_mpr.trans
      (jobs.gwp_run_post (G := G) (c := relay l) CallSpec.le_union_left subset_refl rfl)

theorem transform_direct : token r (entry l) ⊢ token r (relay l) := by
  unfold token
  rw [← known_eq]
  refine establish jobs fun G gen _ => ?_
  have h : known jobs (bound r) (entry l) ⊢ G (entry l) := gen.known_le _
  exact (sep_mono_left h).trans <| (resume jobs (c := entry l) rfl).trans
    (gwp_pure_step relay_step)

theorem transform_licence : token r (entry l) ⊢ token r (relay l) :=
  jobs.known_intro_pure_step relay_step fun _ gen => wand_intro <|
    (sep_mono_left (gen.known_le _)).trans
      (jobs.gwp_run_post (c := entry l) CallSpec.le_union_left subset_refl rfl)

theorem execute {e : Exp} : token r e ⊢ plain r e :=
  Claims.known_plain.trans <| sep_true_mpr.trans wand_elim_left

/-- The two transformations are justified separately by the same real β-step.
The reverse direction rebuilds both fields. No coercion of an opaque WP. -/
theorem body_eq_of (proof : cellInv ⊤ r l ⊢ token r (entry l))
    (map : token r (entry l) ⊢ token r (relay l)) :
    body (token r) r l = body (plain r) r l := by
  apply Std.le_antisymm
  · iintro ⟨Hl, #He, -⟩
    isplitl [Hl]
    · iexact Hl
    isplit
    · imodintro
      iintro #I
      iapply execute
      iapply He $$ I
    · imodintro
      iintro Hwp
      iapply gwp_pure_step relay_step
      iexact Hwp
  · iintro ⟨Hl, -, -⟩
    isplitl [Hl]
    · iexact Hl
    isplit
    · imodintro
      iintro #I
      iapply proof $$ I
    · imodintro
      iintro H
      iapply map $$ H

theorem body_eq : body (token r) r l = body (plain r) r l :=
  body_eq_of via_hypotheses transform_direct

theorem literal :
    Storable (interp (token r)) r (body (plain r) r l) ∧
      Fits (Rank.succ r) (body (plain r) r l) := by
  rw [← body_eq]
  exact ⟨⟨.cell l, rfl⟩, fits_body (Rank.lt_succ _) ((ranked _).fits_known) l⟩

/-- An accessor whose client sees the same literal WP in both polarities. -/
theorem access :
    cellInv ⊤ r l ⊢ fupd (bound r) (dec (interp (token r))) ⊤ (⊤ \ ⊤)
      iprop(body (plain r) r l ∗ (body (plain r) r l -∗
        fupd (bound r) (dec (interp (token r))) (⊤ \ ⊤) ⊤ emp)) := by
  rw [← body_eq]
  exact cellInv_acc (D := interp (token r)) subset_refl

theorem allocate (proof : cellInv ⊤ r l ⊢ token r (entry l))
    (map : token r (entry l) ⊢ token r (relay l)) :
    l ↦ reader l ⊢ fupd (bound r) (dec (interp (token r))) ⊤ ⊤ (cellInv ⊤ r l) := by
  iintro Hl
  iapply invAt_alloc (CellU.cell l) ⊤
  isplitl [Hl]
  · iexact Hl
  · isplit
    · imodintro
      iintro #I
      iapply proof $$ I
    · imodintro
      iintro H
      iapply map $$ H

/-- Read the literal WP out of the cell, close it, and run the relay. -/
theorem relay_from_cell : cellInv ⊤ r l ⊢ plain r (relay l) := by
  iintro #I
  iapply fupd_gwp
  imod access $$ I with ⟨⟨Hl, #He, #Hf⟩, Hclose⟩
  imod Hclose $$ [Hl]
  · isplitl [Hl]
    · iexact Hl
    · unfold contract
      iframe He Hf
  imodintro
  iapply Hf
  iapply He $$ I

theorem from_points_to :
    l ↦ reader l ⊢ plain r (relay l) :=
  (allocate via_hypotheses transform_direct).trans <|
    (fupd_mono relay_from_cell).trans fupd_gwp

theorem from_points_to_library :
    l ↦ reader l ⊢ plain r (relay l) :=
  (allocate via_licence transform_licence).trans <|
    (fupd_mono relay_from_cell).trans fupd_gwp

theorem not_free (r : Ordinal.{0}) (l : Loc) : ¬ (⊢ plain r (entry l)) := by
  intro h
  obtain ⟨e, σ, es, s⟩ := (entry_step (l := l)).safe default
  obtain ⟨_, rfl, rfl, rfl⟩ := entry_step.deterministic s
  rcases (pwp_adequacy_heap (φ := fun _ => True) h).not_stuck
    (.single ⟨[], Language.Step.atomic s [] []⟩) _ List.mem_cons_self with hv | hr
  · cases hv
  · obtain ⟨obs, e', σ', ts, step⟩ := hr
    obtain ⟨x, _, hx⟩ := Context.primStep_fill_inv
      (K := fill (Expr := Exp) [Iris.HeapLang.ECtxItem.appR hl(&pass)])
      (e := hl(!#l)) rfl step
    exact NoStepIndex.Limits.ProgramLogic.PlainNotKnown.load_stuck l ⟨obs, x, σ', ts, hx⟩

theorem allocated_safe (σ : State) (l : Loc) (h : σ.get? l = some (some (reader l))) :
    Adequate (relay l) σ (fun _ => True) :=
  pwp_adequacy_heap_pointsTo (d := dec (interp (token Rank.zero))) (β := bound Rank.zero)
    (ls := [l]) (List.nodup_cons.2 ⟨List.not_mem_nil, .nil⟩)
    (fun _ hl => by rw [List.mem_singleton.1 hl, h]; exact Option.some_ne_none _) <| by
      iintro H
      icases BigSepL.bigSepL_singleton.1 $$ H with ⟨%v, %hv, Hl⟩
      rw [h] at hv
      cases hv
      iapply from_points_to $$ Hl

end NoStepIndex.CallStudy.Mixed

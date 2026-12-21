import CallStudy.Machine

/-! Allocate real disjoint heap fragments to rule out vacuous preconditions. -/
noncomputable section
namespace NoStepIndex.CallStudy.Boot
open Iris Iris.Algebra ORA BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc)
open HeapLangNotation Ordinals Switch Machine Machine.Party Machine.Code
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask
  (CellU Base CellGF WProp cellInv cellInv_acc)

abbrev addresses (b h : Bool) : List Loc :=
  [key (!b), key b, ⟨0⟩, loc proc 1, loc proc 2, loc proc 3, loc proc 4,
    loc (sched h) 1, loc (sched h) 2, loc (sched h) 3, loc (sched h) 4]

abbrev heap := Iris.HeapLang.allocCells ⟨0⟩ 15 (some hl_val(#()))

theorem present (b h : Bool) (l : Loc) (hl : l ∈ addresses b h) :
    Std.PartialMap.get? (M := Iris.HeapLang.HeapF) heap l = some (some hl_val(#())) := by
  unfold heap
  rw [Iris.HeapLang.get?_allocCells, ite_eq_left]
  refine ⟨l.n.toNat, ?_⟩
  cases b <;> cases h <;> simp [addresses] at hl <;>
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem split (b h : Bool) : ([∗list] l ∈ addresses b h, ownAt l) ⊢ active (!b) ∗ boot b h := by
  change active (!b) ∗ active b ∗ free ∗ cells proc ∗ stack proc ∗ auth proc ∗ saved proc ∗
    cells (sched h) ∗ stack (sched h) ∗ auth (sched h) ∗ saved (sched h) ∗ emp ⊢ _
  iintro ⟨Hi, Hz, He, Hc, Ht, Ha, Hs, Hc', Ht', Ha', Hs', -⟩
  unfold boot bundle
  iframe Hi Hz He Hc Ht Ha Hs Hc' Ht' Ha' Hs'

theorem inhabited (b h : Bool) :
    ∃ u : Base, ✓ u ∧ ((ownBase u : WProp) ⊢ active (!b) ∗ boot b h) := by
  obtain ⟨u, hb, init⟩ := exists_heap_init (GF := CellGF) (b' := (unit : Unit))
    (H := Iris.HeapLang.HeapF) heap (ls := addresses b h) (by cases b <;> cases h <;> decide)
    (fun l hl => by rw [present b h l hl]; exact Option.some_ne_none _) unit_valid
  refine ⟨u, hb, init.trans (sep_elim_right.trans (sep_elim_left.trans
    (Entails.trans ?_ (split b h))))⟩
  refine BigSepL.bigSepL_mono fun {k l} hk => ?_
  iintro ⟨%w, %hw, Hl⟩
  rw [present b h l (List.mem_of_getElem? hk)] at hw
  cases hw
  iexact Hl

theorem safe {b h : Bool} {e : Code} (wp : boot b h ⊢ hartWP e) :
    Adequate e b (fun _ => True) := by
  obtain ⟨u, hu, init⟩ := inhabited b h
  refine pwp_adequacy (β := bound) (initial_ownBase hu)
    (bupd_exists_intro_trans (decode K) (Entails.trans ?_ fupd_intro))
  exact init.trans (sep_mono_right (wp.trans (gwp_mono fun v => nomatch v)))

theorem paths (h : Bool) (proof : evidence ≤ K) :
    Adequate (start (proc, h, true)) h (fun _ => True) ∧
    Adequate (retire h) h (fun _ => True) ∧
    Adequate (migrate h) (!h) (fun _ => True) := by
  refine ⟨safe (dispatch proof h), safe (h := h) ?_, safe (migrate_process proof h)⟩
  exact (sep_mono_right (sep_mono_right (sep_mono_left sep_elim_left))).trans (zombie proof h)

theorem wrong_hart (h : Bool) : ¬ (boot (!h) h ⊢ hartWP (start (proc, h, true))) := by
  intro wp
  rcases (safe wp).not_stuck .refl _ List.mem_cons_self with hv | hr
  · cases hv
  · obtain ⟨_, _, _, _, s⟩ := hr
    change Step _ _ _ at s
    cases h <;> cases s

end NoStepIndex.CallStudy.Boot

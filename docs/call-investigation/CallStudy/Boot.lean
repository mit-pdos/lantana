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

abbrev addresses (h : Bool) : List Loc :=
  [⟨0⟩, loc proc 1, loc proc 2, loc proc 3, loc proc 4,
    loc (sched h) 1, loc (sched h) 2, loc (sched h) 3, loc (sched h) 4]

abbrev heap := Iris.HeapLang.allocCells ⟨0⟩ 13 (some hl_val(#()))

theorem present (h : Bool) (l : Loc) (hl : l ∈ addresses h) :
    Std.PartialMap.get? (M := Iris.HeapLang.HeapF) heap l = some (some hl_val(#())) := by
  unfold heap
  rw [Iris.HeapLang.get?_allocCells, ite_eq_left]
  refine ⟨l.n.toNat, ?_⟩
  cases h <;> simp [addresses] at hl <;>
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem split (h : Bool) : ([∗list] l ∈ addresses h, ownAt l) ⊢ boot h := by
  change free ∗ cells proc ∗ stack proc ∗ auth proc ∗ saved proc ∗ cells (sched h) ∗
    stack (sched h) ∗ auth (sched h) ∗ saved (sched h) ∗ emp ⊢ _
  iintro ⟨He, Hc, Ht, Ha, Hs, Hc', Ht', Ha', Hs', -⟩
  unfold boot bundle
  iframe He Hc Ht Ha Hs Hc' Ht' Ha' Hs'

theorem inhabited (h : Bool) : ∃ b : Base, ✓ b ∧ ((ownBase b : WProp) ⊢ boot h) := by
  obtain ⟨b, hb, init⟩ := exists_heap_init (GF := CellGF) (b' := (unit : Unit))
    (H := Iris.HeapLang.HeapF) heap (ls := addresses h) (by cases h <;> decide)
    (fun l hl => by rw [present h l hl]; exact Option.some_ne_none _) unit_valid
  refine ⟨b, hb, init.trans (sep_elim_right.trans (sep_elim_left.trans
    (Entails.trans ?_ (split h))))⟩
  refine BigSepL.bigSepL_mono fun {k l} hk => ?_
  iintro ⟨%w, %hw, Hl⟩
  rw [present h l (List.mem_of_getElem? hk)] at hw
  cases hw
  iexact Hl

theorem safe {h : Bool} {e : Code} (wp : boot h ⊢ hartWP e) :
    Adequate e () (fun _ => True) := by
  obtain ⟨b, hb, init⟩ := inhabited h
  refine pwp_adequacy (β := bound) (initial_ownBase hb)
    (bupd_exists_intro_trans (decode K) (Entails.trans ?_ fupd_intro))
  exact emp_sep.2.trans (sep_mono true_intro (init.trans (wp.trans
    (gwp_mono fun v => nomatch v))))

theorem both (h : Bool) (proof : evidence ≤ K) :
    Adequate (start (proc, h, true)) () (fun _ => True) ∧
    Adequate (retire h) () (fun _ => True) := by
  refine ⟨safe (dispatch proof h), safe (h := h) ?_⟩
  exact (sep_mono_right (sep_mono_left sep_elim_left)).trans (zombie proof h)

end NoStepIndex.CallStudy.Boot

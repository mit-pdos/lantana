import CallStudy.Suspension

/-! Exercise every finite nesting depth, and remove exactly one resource.
The negative test reaches a fault after a round trip at each outer level. -/

noncomputable section
namespace NoStepIndex.CallStudy.Nesting
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc)
open HeapLangNotation Ordinals
open Iris.Algebra ORA
open Suspension Suspension.PC
open Machine (bound post rank ownAt exclusive)
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask
  (CellU Base CellGF WProp cellInv cellInv_acc)

abbrev entry (n : Nat) :=
  iprop(marker (proc n) ∗ marker (sched n) ∗ privateCell (sched n))

def rest : Nat → WProp
  | 0 => entry 0
  | n+1 => iprop(privateCell (proc (n+1)) ∗ entry (n+1) ∗ rest n)

abbrev bottom := privateCell (proc 0)
abbrev pool (n : Nat) := iprop(bottom ∗ rest n)
abbrev ready (n : Nat) := iprop(E (proc n) ∗ held (proc n))
abbrev update (P : WProp) := fupd bound (world E) ⊤ ⊤ P

theorem install (n : Nat) : entry n ⊢ update (held (proc n)) := by
  refine Entails.trans ?_ (store (G := E))
  iintro ⟨Hp, Hs, Hk⟩
  isplitl [Hp]
  · iexact Hp
  iright
  isplitl [Hs]
  · exact .rfl
  · exact pinned n

theorem prepare (n : Nat) : pool n ⊢ update (ready n) := by
  induction n with
  | zero => exact (sep_mono base (install 0)).trans fupd_frame_left
  | succ n ih =>
    unfold pool
    rw [rest]
    iintro ⟨H0, Hk, Hpair, Htail⟩
    imod ih $$ [H0 Htail] with ⟨Hprev, Hret⟩
    · isplitl [H0]
      · iexact H0
      · iexact Htail
    imod install (n+1) $$ Hpair with Hhere
    imodintro
    isplitl [Hk Hprev Hret]
    · iapply push
      isplitl [Hk Hret]
      · unfold layer
        iframe Hk Hret
      · iexact Hprev
    · iexact Hhere

theorem run (n : Nat) : pool n ⊢ wp (proc n) :=
  (prepare n).trans ((fupd_mono ((sep_mono_right deliver).trans (execute _))).trans fupd_gwp)

def locations : Nat → List Loc
  | 0 => [addr 0 0, addr 0 2, addr 0 3, addr 0 1]
  | n+1 => addr (n+1) 0 :: addr (n+1) 2 :: addr (n+1) 3 :: addr (n+1) 1 :: locations n

theorem range {l : Loc} {n} (h : l ∈ locations n) : 0 ≤ l.n ∧ l.n < ↑(4*(n+1)) := by
  induction n with
  | zero =>
    simp only [locations, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  | succ n ih =>
    rw [locations] at h
    simp only [List.mem_cons] at h
    rcases h with rfl | rfl | rfl | rfl | h
    · unfold addr; simp; omega
    · unfold addr; simp; omega
    · unfold addr; simp; omega
    · unfold addr; simp; omega
    · have := ih h
      omega

theorem distinct (n) : (locations n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    have out (k) : addr (n+1) k ∉ locations n := by
      intro h
      have := range h
      unfold addr at this
      simp at this
      omega
    rw [locations]
    simp only [List.nodup_cons, List.mem_cons, out, ih]
    simp [addr]
    omega


theorem divide (n) : ([∗list] l ∈ locations n, ownAt l) ⊢ pool n := by
  induction n with
  | zero =>
    change bottom ∗ marker (proc 0) ∗ marker (sched 0) ∗ privateCell (sched 0) ∗ emp ⊢ _
    exact sep_mono_right (sep_mono_right (sep_mono_right sep_elim_left))
  | succ n ih =>
    change privateCell (proc (n+1)) ∗ marker (proc (n+1)) ∗ marker (sched (n+1)) ∗
      privateCell (sched (n+1)) ∗ ([∗list] l ∈ locations n, ownAt l) ⊢ _
    iintro ⟨Hk, Hp, Hs, Hsk, Htail⟩
    icases ih $$ Htail with ⟨H0, H⟩
    unfold pool
    rw [rest]
    unfold entry
    iframe H0 Hk Hp Hs Hsk H

abbrev heap (n : Nat) := Iris.HeapLang.allocCells ⟨0⟩ (4*(n+1)) (some hl_val(#()))

theorem present (n) (l : Loc) (h : l ∈ locations n) :
    Std.PartialMap.get? (M := Iris.HeapLang.HeapF) (heap n) l = some (some hl_val(#())) := by
  have := range h
  unfold heap
  rw [Iris.HeapLang.get?_allocCells, ite_eq_left]
  refine ⟨l.n.toNat, by omega, ?_⟩
  cases l with
  | mk k =>
    change (⟨k⟩ : Loc) = ⟨0 + (↑k.toNat : Int)⟩
    congr 1
    change 0 ≤ k ∧ _ at this
    omega

theorem resources (n) : ∃ b : Base, ✓ b ∧ ((ownBase b : WProp) ⊢ pool n) := by
  obtain ⟨b, hb, init⟩ := exists_heap_init (GF := CellGF) (b' := (unit : Unit))
    (H := Iris.HeapLang.HeapF) (heap n) (ls := locations n) (distinct n)
    (fun l hl => by rw [present n l hl]; exact Option.some_ne_none _) unit_valid
  refine ⟨b, hb, init.trans (sep_elim_right.trans (sep_elim_left.trans
    (Entails.trans ?_ (divide n))))⟩
  refine BigSepL.bigSepL_mono fun {k l} hk => ?_
  iintro ⟨%w, %hw, Hl⟩
  rw [present n l (List.mem_of_getElem? hk)] at hw
  cases hw
  iexact Hl

theorem safe (n) : Adequate (proc n) none (fun _ => True) := by
  obtain ⟨b, hb, init⟩ := resources n
  refine pwp_adequacy (β := bound) (initial_ownBase hb)
    (bupd_exists_intro_trans (world E) (Entails.trans ?_ fupd_intro))
  have ok : ⊢ (stateInterp (B := Base) (GF := CellGF) (Val := Empty) none) := true_intro
  exact emp_sep.2.trans (sep_mono ok (init.trans ((run n).trans
    (gwp_mono fun w => nomatch w))))


abbrev fault := some (proc 0)

theorem advance {i j : PC} (ne : i ≠ proc 0) (edge : Next i j) :
    ([i], fault) -·->ₜₚ ([j], fault) :=
  ⟨[], Language.Step.atomic (e := i) (e' := j) (σ := fault) (σ' := fault) (eₜ := [])
    (Suspension.Step.move (fun h => ne (Option.some.inj h.symm)) edge) [] []⟩

/-- Every outer frame hands control to its scheduler and gets it back,
then returns. Failure is observable only after exposing the bottom. -/
theorem path (n) : ([proc n], fault) -·->ₜₚ* ([proc 0], fault) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    exact .head (advance (by simp) (.switch (proc (n+1))))
      (.head (advance (by simp [other]) (.switch (sched (n+1))))
        (.head (advance (by simp [other]) (.pop n)) ih))

theorem reachable_fault (n) : ¬ Adequate (proc n) fault (fun _ => True) := by
  intro h
  rcases h.not_stuck (path n) _ List.mem_cons_self with hv | hr
  · cases hv
  · obtain ⟨_, _, _, _, s⟩ := hr
    change Suspension.Step _ _ _ at s
    cases s with
    | move ne _ => exact ne rfl

theorem necessary (n) (d : Label Ordinal.{0} Base CellGF CellU → WProp) :
    ¬ (rest n ⊢ pwp bound d ∅ ⊥ ⊤ (proc n) post) := by
  intro h
  obtain ⟨b, hb, init⟩ := resources n
  refine reachable_fault n (pwp_adequacy (β := bound) (initial_ownBase hb)
    (bupd_exists_intro_trans d (Entails.trans ?_ fupd_intro)))
  exact init.trans (sep_mono_right (h.trans (gwp_mono fun w => nomatch w)))

theorem no_rest (n) : ¬ (rest n ⊢ update (ready n)) := by
  intro h
  exact necessary n (world E) (h.trans
    ((fupd_mono ((sep_mono_right deliver).trans (execute _))).trans fupd_gwp))

end NoStepIndex.CallStudy.Nesting

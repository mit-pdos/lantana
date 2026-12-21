/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Instances
public import Lantana.ProgramLogic.Obligations.ForestRules
public import LantanaTest.ProgramLogic.TraceCells

/-! # Tests of the derived rules of the obligation forest

At the base of `LantanaTest/ProgramLogic/TraceCells.lean` for HeapLang, under any bound at any
decoder: the proof mode on the masked model update `mupd β d E₁ E₂ P`, and a few derived rules in
use. Last, an obligation with an invariant over it, at an interpretation that reads native
labels: what a user supplies to allocate the invariant, to open it, and to discharge the
obligation through it. See `Lantana/ProgramLogic/Obligations/ForestRules.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.Obligations.ForestRules

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.HeapLang
open Ordinals (Ordinal)
open scoped Lantana.Measure
open LantanaTest.ProgramLogic.TraceCells (Base)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  [LProgramG Base GF Exp State Empty Val] [Fairness.Assumptions Nat Exp State]

section

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}
variable {E E₁ E₂ : NSet Name} {P Q R : iProp Base GF}

/-! ## Eliminating basic, masked and model updates into a model update (`ElimModal`) -/

example : (|==> P) ∗ (P -∗ mupd β d E E Q) ⊢ mupd β d E E Q := by
  iintro ⟨HP, H⟩
  imod HP
  iapply H $$ HP

example : fupd β d E₁ E₂ P ∗ (P -∗ mupd β d E₂ E₁ Q) ⊢ mupd β d E₁ E₁ Q := by
  iintro ⟨HP, H⟩
  imod HP
  iapply H $$ HP

example : mupd β d E₁ E₂ P ∗ (P -∗ mupd β d E₂ E₁ Q) ⊢ mupd β d E₁ E₁ Q := by
  iintro ⟨HP, H⟩
  imod HP
  iapply H $$ HP

/-! ## Introduction, framing, pure goals, assumptions, `∗`, `∨` and `∃` under a model update -/

example : P ∗ Q ⊢ mupd β d E E iprop(Q ∗ P) := by
  iintro ⟨HP, HQ⟩
  imodintro
  iframe HP HQ

example : mupd β d E₁ E₂ R ∗ P ∗ Q ⊢ mupd β d E₁ E₂ iprop(Q ∗ P ∗ R) := by
  iintro ⟨H, HP, HQ⟩
  iframe HP HQ
  iexact H

example : ⊢@{iProp Base GF} mupd β d E E iprop(⌜1 + 1 = 2⌝) := by
  ipureintro
  rfl

example : fupd β d E E P ⊢ mupd β d E E P := by
  iintro HP
  iexact HP

example : mupd β d E E P ∗ mupd β d E E Q ⊢ mupd β d E E iprop(P ∗ Q) := by
  iintro ⟨HP, HQ⟩
  isplitl [HP]
  · iexact HP
  · iexact HQ

example : P ⊢ mupd β d E E iprop(Q ∨ P) := by
  iintro HP
  iright
  iexact HP

example (Φ : Nat → iProp Base GF) : Φ 3 ⊢ mupd β d E E iprop(∃ n, Φ n) := by
  iintro H
  iexists 3
  iexact H

/-! ## A wand under a model update (`IntoWand`) and an update added by `ihave` (`AddModal`) -/

example : mupd β d E E iprop(P -∗ Q) ∗ mupd β d E E P ⊢ mupd β d E E Q := by
  iintro ⟨H, HP⟩
  iapply H $$ HP

example : (P -∗ mupd β d E E Q) ∗ P ⊢ mupd β d E E Q := by
  iintro ⟨H, HP⟩
  imod H $$ HP with HQ
  iexact HQ

end

/-! ## Derived rules of the interface in use -/

section

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}

/-- Allocating an obligation below a thread and into its bill, and checking its witness. -/
example (E : NSet Name) (i : ThreadId) (K G : OblIds) (ℓ : Layer) (μ : Measure)
    [NativeLabel U] {D : (r : Ordinal.{2}) → LabelAt Base GF U r → iProp Base GF}
    [ReadsNative D] :
    (thKids i K ∗ thCarriers i G : iProp Base GF) ⊢ mupd β (dec D) E E iprop(∃ k : OblId,
      thKids i (K.insert k) ∗ thCarriers i (G.insert k) ∗ Obl.assigned k (Qp.half 1) ∗
      (Wit.cred k 0 ∨ Obl.discharged k)) := by
  iintro ⟨T, HG⟩
  ihave Hl := Par.le_thread (B := Base) (GF := GF) i ℓ
  imod Obl.alloc_assigned E (.thread i) K G ℓ μ $$ Hl T HG with ⟨%k, %_, T, HG, -, A, -, #W, -⟩
  imod Obl.check_witness E k ℓ $$ W with C
  imodintro
  iexists k
  iframe T HG A C

/-- Witness-layer induction with an empty set of fuels. -/
example (k : OblId) (ℓ l : Layer) (hl : ℓ < l) (P : iProp Base GF)
    (IND : ⊢ (Wit.cred k 1 ==∗ ([∗set] g ∈ (∅ : OblIds), Obl.fuel g l 1) ∗ P) ==∗ P) :
    Wit.layer k ℓ ⊢ |==> P := by
  iintro #W
  iapply Wit.layer_ind k ℓ ∅ l 1 P hl
  isplitl []
  · imodintro
    iapply IND
  isplitl []
  · iexact W
  · iapply BigSepS.bigSepS_empty.2
    iempintro

open Iris.Std LawfulSet in
/-- Discharging the whole forest below thread `i` in one model update: a chain of two
obligations (`b` a child of `a`, a child of `i`) and a second child `c` of `i`. -/
example (E : NSet Name) (i : ThreadId) (a b c : OblId) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    (thKids i ({a} ∪ {c}) ∗ oblKids a {b} ∗ oblKids b ∅ ∗ oblKids c ∅ ∗ Obl.assigned a 1 ∗
      Obl.assigned b 1 ∗ Obl.assigned c 1 : iProp Base GF) ⊢
      mupd β d E E iprop(thKids i ∅ ∗ Obl.discharged a ∗ Obl.discharged b ∗
        Obl.discharged c) := by
  let S : OblIds := {a} ∪ ({b} ∪ {c})
  let kids : OblId → OblIds := fun k => if k = a then {b} else ∅
  have hka : kids a = {b} := by simp [kids]
  have hkb : kids b = ∅ := by simp [kids, Ne.symm hab]
  have hkc : kids c = ∅ := by simp [kids, Ne.symm hac]
  have hS : ∀ x, x ∈ S ↔ x = a ∨ x = b ∨ x = c := fun x => by
    simp only [S, mem_union, mem_singleton]
  have h₁ : ({a} : OblIds) ## ({b} ∪ {c}) := fun x ⟨hx, hx'⟩ => by
    rw [mem_singleton] at hx
    rw [mem_union, mem_singleton, mem_singleton] at hx'
    grind
  have h₂ : ({b} : OblIds) ## {c} := fun x ⟨hx, hx'⟩ => by
    rw [mem_singleton] at hx hx'
    exact hbc (hx.symm.trans hx')
  have hK : ∀ j, j ∈ [i] → ({a} ∪ {c} : OblIds) ⊆ S := fun _ _ x hx => by
    rw [mem_union, mem_singleton, mem_singleton] at hx
    rw [hS]
    grind
  have hclosed : ∀ k, k ∈ S → kids k ⊆ S := fun k _ x hx => by
    by_cases hk : k = a
    · rw [hk, hka, mem_singleton] at hx
      rw [hS]
      exact .inr (.inl hx)
    · simp only [kids, hk, ite_false] at hx
      exact (mem_empty hx).elim
  have hcovered : ∀ x, x ∈ S → (∃ j, j ∈ [i] ∧ x ∈ ({a} ∪ {c} : OblIds)) ∨
      ∃ k, k ∈ S ∧ x ∈ kids k := fun x hx => by
    rcases (hS x).1 hx with rfl | rfl | rfl
    · exact .inl ⟨_, List.mem_singleton_self _, mem_union.2 (.inl (mem_singleton.2 rfl))⟩
    · exact .inr ⟨a, (hS a).2 (.inl rfl), by rw [hka]; exact mem_singleton.2 rfl⟩
    · exact .inl ⟨_, List.mem_singleton_self _, mem_union.2 (.inr (mem_singleton.2 rfl))⟩
  iintro ⟨T, Ka, Kb, Kc, Aa, Ab, Ac⟩
  imod Obl.discharge_forest_threads E [i] (fun _ => {a} ∪ {c}) S kids hK hclosed hcovered
    $$ [T] [Ka Kb Kc Aa Ab Ac] with ⟨T, Hd⟩
  · iapply BigSepL.bigSepL_singleton.2
    iexact T
  · iapply (BigSepS.bigSepS_union h₁).2
    isplitl [Ka Aa]
    · iapply BigSepS.bigSepS_singleton.2
      rw [hka]
      iframe Ka Aa
    · iapply (BigSepS.bigSepS_union h₂).2
      isplitl [Kb Ab]
      · iapply BigSepS.bigSepS_singleton.2
        rw [hkb]
        iframe Kb Ab
      · iapply BigSepS.bigSepS_singleton.2
        rw [hkc]
        iframe Kc Ac
  icases BigSepL.bigSepL_singleton.1 $$ T with T
  icases (BigSepS.bigSepS_union h₁).1 $$ Hd with ⟨Da, Hd⟩
  icases (BigSepS.bigSepS_union h₂).1 $$ Hd with ⟨Db, Dc⟩
  icases BigSepS.bigSepS_singleton.1 $$ Da with Da
  icases BigSepS.bigSepS_singleton.1 $$ Db with Db
  icases BigSepS.bigSepS_singleton.1 $$ Dc with Dc
  imodintro
  iframe T Da Db Dc

/-- `Th.nodes` of the threads below `3` that satisfy a predicate is the list of their nodes. -/
example : ([∗list] j ∈ [0, 2], (thActive j ∗ thKids j ∅ : iProp Base GF)) ⊣⊢
    Th.nodes 3 (fun j => j = 0 ∨ j = 2) :=
  Th.nodes_list 3 (by decide) fun j => by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    grind

end

/-! ## An obligation with an invariant over it

To allocate `Obl.inv N k P R` the user supplies an infinite namespace `N` (`InfiniteNames N`), a
rank of the content found by instance search from ranks of `P` and `R`, that this rank is in the
bound (`RankIn`), and an interpretation `D` of labels that reads native labels (`ReadsNative D`).
To open it at a mask `E`, `N ⊆ E`. -/

section Inv

variable [NativeLabel U] {D : (r : Ordinal.{2}) → LabelAt Base GF U r → iProp Base GF}
  [ReadsNative D] {β : Bound Ordinal.{2}}
variable (P R : iProp Base GF) [HasRank P Rank.zero] [HasRank R Rank.zero]
  [RankIn Rank.zero β]

/-- An obligation below thread `i` with an invariant over it: the half of the assignment and `P`
go into the invariant, the user keeps the other half. -/
example (E N : NSet Name) [InfiniteNames N] (i : ThreadId) (K G : OblIds) (ℓ : Layer)
    (μ : Measure) :
    thKids i K ∗ thCarriers i G ∗ P ⊢ mupd β (dec D) E E iprop(∃ k : OblId,
      thKids i (K.insert k) ∗ thCarriers i (G.insert k) ∗ Obl.assigned k (Qp.half 1) ∗
      Obl.inv N k P R) := by
  iintro ⟨T, HG, HP⟩
  ihave Hl := Par.le_thread (B := Base) (GF := GF) i ℓ
  imod Obl.alloc_assigned E (.thread i) K G ℓ μ $$ Hl T HG
    with ⟨%k, %_, T, HG, -, A, -, -, Hinv⟩
  imod Hinv $$ %E %N %inferInstance %P %R %Rank.zero %inferInstance %inferInstance HP with #I
  imodintro
  iexists k
  iframe T HG A I

/-- Opened at a mask that contains `N`, the invariant gives what it holds, and is closed with
it. -/
example (E N : NSet Name) (hN : N ⊆ E) (k : OblId) :
    Obl.inv N k P R ⊢ fupd β (dec D) E E emp := by
  iintro #I
  imod Obl.inv_acc E N k P R hN $$ I with ⟨HV, Hclose⟩
  iapply Hclose $$ HV

/-- Discharging through the invariant: with the user's half of the assignment, `P` comes out,
and once `R` is put in, `k` leaves the children of thread `i`, discharged. -/
example (E N : NSet Name) (hN : N ⊆ E) (i : ThreadId) (K : OblIds) (k : OblId) (hk : k ∈ K) :
    Obl.inv N k P R ∗ thKids i K ∗ oblKids k ∅ ∗ Obl.assigned k (Qp.half 1) ∗ R ⊢
      mupd β (dec D) E E iprop(thKids i (K.erase k) ∗ Obl.discharged k ∗ P) := by
  iintro ⟨#I, T, Kk, A, HR⟩
  imod Obl.discharge_inv E N k P R hN $$ I with H
  icases H $$ %(Qp.half 1) A with ⟨⟨A₁, A₂, HP⟩, Hdis⟩
  ihave A := (Obl.assigned_halves (B := Base) (GF := GF) k).2 $$ [$A₁ $A₂]
  imod Hdis $$ %(.thread i) %K %hk T Kk A HR %(E \ N) with H
  imod H with ⟨T, #Hd⟩
  imodintro
  iframe T Hd HP

end Inv

end LantanaTest.ProgramLogic.Obligations.ForestRules

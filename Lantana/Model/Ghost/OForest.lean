/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Obligations.ForestMaps
public import Lantana.Model.Ghost.OForestGhost
public import Lantana.Model.Ghost.OForestNodes

/-! # The obligation forest and the threads

The forest invariant `oforest Ω tc crashed`: the live obligations of `Ω` form a forest below the
threads `< tc`, with the authoritative maps of the children, the thread statuses and the bills,
an entry for every thread of the pool, the nodes of the crashed threads, and a node for every
live obligation. It has the rank zero. The file holds its rules for lookups, threads (allocation,
termination, crashes) and bills; the rules for obligations are in
`Lantana/Model/Ghost/OForestSteps.lean`. The initial authorities of the cells of the model give
`oforest ∅ 0 crashed` (`oforest_init`). See `docs/model.md`, §1, §2 and §4.

## Main statements
`oforest_kids_lookup`, `oforest_alloc_thread`, `oforest_alloc_threads`, `oforest_exec_to_done`,
`oforest_crashed_change`, `oforest_hand_in`, `oforest_hand_out`, `oforest_bill_resync`,
`oforest_init` -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals Ordinal

/-! ## The entries of the threads -/

namespace OForest

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B]

/-- The entry of thread `i` in the invariant: half of its running status, or its terminated
status with its empty children fragment and no node. -/
@[reducible] def threadInv (Ω : Obligations) (Par : OblMap Parent) (i : ThreadId) : iProp B GF :=
  iprop(exec i (Qp.half 1) ∨ (done i ∗ kids (.thread i) ∅ ∗ ⌜Forest.owned Ω Par i = ∅⌝))

instance threadInv_hasRank (Ω : Obligations) (Par : OblMap Parent) (i : ThreadId) :
    HasRank (threadInv Ω Par i : iProp B GF) Rank.zero := by
  unfold threadInv; infer_instance

/-- The entry of a thread stays when a thread that owned nothing still owns nothing. -/
theorem threadInv_mono {Ω Ω' : Obligations} {Par Par' : OblMap Parent} {i : ThreadId}
    (h : Forest.owned Ω Par i = ∅ → Forest.owned Ω' Par' i = ∅) :
    threadInv Ω Par i ⊢@{iProp B GF} threadInv Ω' Par' i := by
  unfold threadInv
  iintro (He | ⟨#Hd, Hk, %hown⟩)
  · ileft
    iexact He
  · iright
    iframe Hd Hk
    ipureintro
    exact h hown

private theorem getElem?_range {n k x : Nat} (h : (List.range n)[k]? = some x) : x = k ∧ k < n := by
  by_cases hk : k < n
  · rw [List.getElem?_range hk] at h
    cases h
    exact ⟨rfl, hk⟩
  · rw [List.getElem?_eq_none (by simpa using hk)] at h
    cases h

/-- `threadInv_mono` over the pool. -/
theorem threads_mono {Ω Ω' : Obligations} {Par Par' : OblMap Parent} {tc : Nat}
    (h : ∀ j, j < tc → Forest.owned Ω Par j = ∅ → Forest.owned Ω' Par' j = ∅) :
    ([∗list] j ∈ List.range tc, threadInv Ω Par j) ⊢@{iProp B GF}
      [∗list] j ∈ List.range tc, threadInv Ω' Par' j :=
  BigSepL.bigSepL_mono fun hx => by
    obtain ⟨rfl, hk⟩ := getElem?_range hx
    exact threadInv_mono (h _ hk)

/-- Access to the entry of thread `i`, to be put back in a new forest where the other threads
that owned nothing still own nothing. -/
theorem threads_acc {Ω : Obligations} {Par : OblMap Parent} {tc i : Nat} (hi : i < tc) :
    ([∗list] j ∈ List.range tc, threadInv Ω Par j) ⊢@{iProp B GF}
      threadInv Ω Par i ∗ ∀ (Ω' : Obligations) (Par' : OblMap Parent),
        ⌜∀ j, j < tc → j ≠ i → Forest.owned Ω Par j = ∅ → Forest.owned Ω' Par' j = ∅⌝ -∗
        threadInv Ω' Par' i -∗ [∗list] j ∈ List.range tc, threadInv Ω' Par' j := by
  iintro Hl
  icases BigSepL.bigSepL_lookup_acc_impl (List.getElem?_range hi) $$ Hl with ⟨Hi, Hclose⟩
  iframe Hi
  iintro %Ω' %Par' %h Hi'
  iapply Hclose $$ %(fun _ y => threadInv Ω' Par' y) [] Hi'
  imodintro
  iintro %k %y %hky %hk Hy
  obtain ⟨rfl, hk'⟩ := getElem?_range hky
  iapply threadInv_mono (h _ hk' hk) $$ Hy

/-- The node of thread `i`: the user's half of its running status and its empty children
fragment. -/
@[reducible] def node (i : ThreadId) : iProp B GF :=
  iprop(exec i (Qp.half 1) ∗ kids (.thread i) ∅)

instance node_hasRank (i : ThreadId) : HasRank (node i : iProp B GF) Rank.zero := by
  unfold node; infer_instance

/-- What the invariant holds for thread `i` besides its entry: its node if it is crashed. -/
@[reducible] def crashedInv (crashed : ThreadId → Prop) (i : ThreadId) : iProp B GF :=
  iprop(⌜crashed i⌝ -∗ node i)

instance crashedInv_hasRank (crashed : ThreadId → Prop) (i : ThreadId) :
    HasRank (crashedInv crashed i : iProp B GF) Rank.zero := by
  unfold crashedInv; infer_instance

/-- The node of thread `i` goes in if `i` becomes crashed and comes out if it recovers. -/
theorem crashedInv_change (crashed₁ crashed₂ : ThreadId → Prop) (i : ThreadId) :
    crashedInv crashed₁ i ∗ (⌜¬crashed₁ i ∧ crashed₂ i⌝ -∗ node i) ⊢@{iProp B GF}
      crashedInv crashed₂ i ∗ (⌜crashed₁ i ∧ ¬crashed₂ i⌝ -∗ node i) := by
  unfold crashedInv
  by_cases h₁ : crashed₁ i <;> by_cases h₂ : crashed₂ i
  · iintro ⟨H, -⟩
    isplitl [H]
    · iintro -
      iapply H
      ipureintro
      exact h₁
    · iintro %h
      exact (h.2 h₂).elim
  · iintro ⟨H, -⟩
    isplitr [H]
    · iintro %h
      exact (h₂ h).elim
    · iintro -
      iapply H
      ipureintro
      exact h₁
  · iintro ⟨-, H⟩
    isplitl [H]
    · iintro -
      iapply H
      ipureintro
      exact ⟨h₁, h₂⟩
    · iintro %h
      exact (h₁ h.1).elim
  · iintro -
    isplitl
    · iintro %h
      exact (h₂ h).elim
    · iintro %h
      exact (h₁ h.1).elim

/-- The node of thread `i` goes to the invariant if `i` is crashed, and to the user if not. -/
theorem node_split (crashed : ThreadId → Prop) (i : ThreadId) :
    node i ⊢@{iProp B GF} crashedInv crashed i ∗ (⌜¬crashed i⌝ -∗ node i) := by
  unfold crashedInv
  by_cases h : crashed i
  · iintro H
    isplitl [H]
    · iintro -
      iexact H
    · iintro %h'
      exact (h' h).elim
  · iintro H
    isplitr [H]
    · iintro %h'
      exact (h h').elim
    · iintro -
      iexact H

/-- `crashedInv_change` over a list of threads. -/
theorem crashedInvs_change (crashed₁ crashed₂ : ThreadId → Prop) (l : List ThreadId) :
    ([∗list] i ∈ l, crashedInv crashed₁ i) ∗
      ([∗list] i ∈ l, ⌜¬crashed₁ i ∧ crashed₂ i⌝ -∗ node i) ⊢@{iProp B GF}
      ([∗list] i ∈ l, crashedInv crashed₂ i) ∗
        [∗list] i ∈ l, ⌜crashed₁ i ∧ ¬crashed₂ i⌝ -∗ node i :=
  BigSepL.bigSepL_sep_eqv.2.trans <|
    (BigSepL.bigSepL_mono_of_forall fun {_ i} => crashedInv_change crashed₁ crashed₂ i).trans
      BigSepL.bigSepL_sep_eqv.1

end OForest

/-! ## The invariant -/

section Oforest

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B] {crashed : ThreadId → Prop}

/-- The forest invariant of the obligations `Ω` at the view `tc`, `crashed`: the thread count
and the crash map, which says which threads the model takes to be crashed. -/
def oforest (Ω : Obligations) (tc : Nat) (crashed : ThreadId → Prop) : iProp B GF :=
  iprop(∃ (Par : OblMap Parent) (M : ParentMap OblIds) (T : ThreadMap ThreadStatus)
      (C : ThreadMap OblIds),
    ⌜ForestWf Ω tc Par ∧ KidsMap tc Par M ∧ StatusMap tc T ∧ BillMap tc Par C⌝ ∗
    OForest.kidsAuth M ∗ OForest.statusAuth T ∗ OForest.billAuth C ∗
    ([∗list] i ∈ List.range tc, OForest.threadInv Ω Par i) ∗
    ([∗list] i ∈ List.range tc, OForest.crashedInv crashed i) ∗
    [∗map] x ↦ p ∈ Par, OForest.oblNode Ω x p)

instance oforest_hasRank (Ω : Obligations) (tc : Nat) (crashed : ThreadId → Prop) :
    HasRank (oforest Ω tc crashed : iProp B GF) Rank.zero := by
  unfold oforest; infer_instance

/-! ### Lookups -/

/-- The forest invariant has a well-formed parent map. -/
theorem oforest_wf (Ω : Obligations) (tc : Nat) :
    oforest Ω tc crashed ⊢@{iProp B GF} ⌜∃ Par, ForestWf Ω tc Par⌝ := by
  unfold oforest
  iintro ⟨%Par, %M, %T, %C, %⟨wf, -, -, -⟩, -⟩
  ipureintro
  exact ⟨Par, wf⟩

/-- The owners of the live obligations are in the pool. -/
theorem oforest_owner_lt (Ω : Obligations) (tc : Nat) :
    oforest Ω tc crashed ⊢@{iProp B GF} ⌜∀ x i, Ω.ownerOf x = some i → i < tc⌝ := by
  iintro H
  icases oforest_wf Ω tc $$ H with %⟨Par, wf⟩
  ipureintro
  exact wf.owner

/-- The children of `p` are its children in the parent map, and `p` has an entry. -/
theorem oforest_kids_lookup (Ω : Obligations) (tc : Nat) (p : Parent) (K : OblIds) :
    oforest Ω tc crashed ∗ OForest.kids p K ⊢@{iProp B GF}
      ⌜∃ Par, ForestWf Ω tc Par ∧ Forest.keyed tc Par p = true ∧ Forest.kids Par p = K⌝ := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %⟨wf, hM, -, -⟩, HM, -⟩, Hk⟩
  icases OForest.kidsAuth_lookup M p K $$ [$HM $Hk] with %h
  ipureintro
  exact ⟨Par, wf, hM.lookup h⟩

/-- The children of `p` are live, and so is `p` if it is an obligation. -/
theorem oforest_kids_live (Ω : Obligations) (tc : Nat) (p : Parent) (K : OblIds) :
    oforest Ω tc crashed ∗ OForest.kids p K ⊢@{iProp B GF}
      ⌜(∀ x, x ∈ K → Ω.Live x) ∧ (∀ q, p = .obl q → Ω.Live q)⌝ := by
  iintro H
  icases oforest_kids_lookup Ω tc p K $$ H with %⟨Par, wf, hkey, hkids⟩
  ipureintro
  refine ⟨fun x hx => wf.kids_live (hkids ▸ hx), ?_⟩
  rintro q rfl
  exact wf.live_of_isSome (by simpa using hkey)

/-- A thread with children is in the pool and owns them. -/
theorem oforest_kids_thread (Ω : Obligations) (tc : Nat) (i : ThreadId) (K : OblIds) :
    oforest Ω tc crashed ∗ OForest.kids (.thread i) K ⊢@{iProp B GF}
      ⌜i < tc ∧ ∀ x, x ∈ K → Ω.ownerOf x = some i⌝ := by
  iintro H
  icases oforest_kids_lookup Ω tc _ K $$ H with %⟨Par, wf, hkey, hkids⟩
  ipureintro
  refine ⟨by simpa using hkey, fun x hx => ?_⟩
  rw [← hkids, Forest.mem_kids] at hx
  exact wf.thread x i hx

/-- An obligation with children is live, and its children have its owner and more fuel. -/
theorem oforest_kids_obl (Ω : Obligations) (tc : Nat) (q : OblId) (K : OblIds) :
    oforest Ω tc crashed ∗ OForest.kids (.obl q) K ⊢@{iProp B GF}
      ⌜Ω.Live q ∧ ∀ x, x ∈ K → Ω.ownerOf x = Ω.ownerOf q ∧ Ω.fuelOf q < Ω.fuelOf x⌝ := by
  iintro H
  icases oforest_kids_lookup Ω tc _ K $$ H with %⟨Par, wf, hkey, hkids⟩
  ipureintro
  refine ⟨wf.live_of_isSome (by simpa using hkey), fun x hx => ?_⟩
  rw [← hkids, Forest.mem_kids] at hx
  exact ⟨(wf.obl x q hx).1.symm, (wf.obl x q hx).2⟩

/-- An obligation with children is live, with its fuel below its bound. -/
theorem oforest_obl_fuel_bound (Ω : Obligations) (tc : Nat) (q : OblId) (K : OblIds) (β : Fuel) :
    oforest Ω tc crashed ∗ OForest.kids (.obl q) K ∗ OSat.bound q β ⊢@{iProp B GF}
      ⌜Ω.fuelOf q ≤ β ∧ Ω.Live q⌝ := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %⟨wf, hM, -, -⟩, HM, -, -, -, -, Hn⟩, Hk, #Hb⟩
  icases OForest.kidsAuth_lookup M _ K $$ [$HM $Hk] with %h
  have hq := hM.obl_isSome h
  obtain ⟨pq, hpq⟩ := Option.isSome_iff_exists.mp hq
  icases BigSepM.bigSepM_lookup hpq $$ Hn with ⟨-, ⟨%β', #Hb', %hβ'⟩, -⟩
  icases OSat.bound_agree q β β' $$ [$Hb $Hb'] with %hββ
  subst hββ
  ipureintro
  exact ⟨hβ', wf.live_of_isSome hq⟩

/-- A running thread is in the pool. -/
theorem oforest_exec_lt (Ω : Obligations) (tc : Nat) (i : ThreadId) (q : Qp) :
    oforest Ω tc crashed ∗ OForest.exec i q ⊢@{iProp B GF} ⌜i < tc⌝ := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %⟨-, -, hT, -⟩, -, HT, -⟩, He⟩
  icases OForest.statusAuth_lookup_exec T i q $$ [$HT $He] with %h
  ipureintro
  exact hT.lt h

/-- A terminated thread is in the pool. -/
theorem oforest_done_lt (Ω : Obligations) (tc : Nat) (i : ThreadId) :
    oforest Ω tc crashed ∗ OForest.done i ⊢@{iProp B GF} ⌜i < tc⌝ := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %⟨-, -, hT, -⟩, -, HT, -⟩, Hd⟩
  icases OForest.statusAuth_lookup_done T i $$ [$HT $Hd] with %h
  ipureintro
  exact hT.lt h

/-- A terminated thread owns no obligation. -/
theorem oforest_done_owned (Ω : Obligations) (tc : Nat) (i : ThreadId) :
    oforest Ω tc crashed ∗ OForest.done i ⊢@{iProp B GF} ⌜∀ x, Ω.ownerOf x ≠ some i⌝ := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %⟨wf, -, hT, -⟩, -, HT, -, Hth, -⟩, #Hd⟩
  icases OForest.statusAuth_lookup_done T i $$ [$HT $Hd] with %h
  icases BigSepL.bigSepL_mem (List.mem_range.2 (hT.lt h)) $$ Hth with (He | ⟨-, -, %hown⟩)
  · iexfalso
    iapply OForest.exec_done_false $$ [$He $Hd]
  · ipureintro
    intro x hx
    have hmem : x ∈ Forest.owned Ω Par i := wf.mem_owned_iff.2 hx
    rw [hown] at hmem
    exact LawfulSet.mem_empty hmem

/-- A terminated thread is the owner of no assigned obligation. -/
theorem oforest_assigned_done_false {Ω : Obligations} {tc : Nat} {k : OblId} {a : Fuel}
    {i : ThreadId} (hk : get? Ω k = some (.assigned a i)) :
    oforest Ω tc crashed ∗ OForest.done i ⊢@{iProp B GF} False := by
  iintro H
  icases oforest_done_owned Ω tc i $$ H with %h
  exact (h k (Obligations.ownerOf_eq hk)).elim

/-- A terminated thread has given up its children. -/
theorem oforest_done_kids_false (Ω : Obligations) (tc : Nat) (i : ThreadId) (K : OblIds) :
    oforest Ω tc crashed ∗ OForest.done i ∗ OForest.kids (.thread i) K ⊢@{iProp B GF} False := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %⟨wf, -, hT, -⟩, -, HT, -, Hth, -⟩, #Hd, Hk⟩
  icases OForest.statusAuth_lookup_done T i $$ [$HT $Hd] with %h
  icases BigSepL.bigSepL_mem (List.mem_range.2 (hT.lt h)) $$ Hth with (He | ⟨-, Hk', -⟩)
  · iapply OForest.exec_done_false $$ [$He $Hd]
  · iapply OForest.kids_excl $$ [$Hk $Hk']

/-! ### Threads: allocation and termination -/

/-- A new thread `tc` enters the pool, with its node (if it is not crashed) and an empty
bill. -/
theorem oforest_alloc_thread (Ω : Obligations) (tc : Nat) :
    oforest Ω tc crashed ⊢@{iProp B GF} |==> (oforest Ω (tc + 1) crashed ∗
      (⌜¬crashed tc⌝ -∗ OForest.node tc) ∗ OForest.bill tc ∅) := by
  unfold oforest
  iintro ⟨%Par, %M, %T, %C, %⟨wf, hM, hT, hC⟩, HM, HT, HC, Hth, Hx, Hn⟩
  imod OForest.kidsAuth_insert hM.none_thread ∅ $$ HM with ⟨HM, Hk⟩
  imod OForest.statusAuth_insert hT.none $$ HT with ⟨HT, He⟩
  imod OForest.billAuth_insert hC.none ∅ $$ HC with ⟨HC, Hb⟩
  icases (OForest.exec_half tc).mp $$ He with ⟨He₁, He₂⟩
  icases OForest.node_split crashed tc $$ [He₂ Hk] with ⟨Hc, Hu⟩
  · isplitl [He₂]
    · iexact He₂
    · iexact Hk
  imodintro
  iframe Hu Hb
  iexists Par, insert M (.thread tc) ∅, insert T tc .running, insert C tc ∅
  isplitr
  · ipureintro
    exact ⟨wf.alloc_thread, hM.alloc_thread wf, hT.alloc _, hC.alloc_thread wf⟩
  iframe HM HT HC Hn
  rw [List.range_succ]
  isplitl [Hth He₁]
  · iapply BigSepL.bigSepL_snoc.mpr
    iframe Hth
    ileft
    iexact He₁
  · iapply BigSepL.bigSepL_snoc.mpr
    iframe Hx Hc

/-- `oforest_alloc_thread` for `n` new threads. -/
theorem oforest_alloc_threads (Ω : Obligations) (tc n : Nat) :
    oforest Ω tc crashed ⊢@{iProp B GF} |==> (oforest Ω (tc + n) crashed ∗
      [∗list] i ∈ List.range' tc n, (⌜¬crashed i⌝ -∗ OForest.node i) ∗ OForest.bill i ∅) := by
  induction n generalizing tc with
  | zero =>
    simp only [Nat.add_zero, List.range'_zero]
    iintro H
    imodintro
    iframe H
    iapply BigSepL.bigSepL_nil.mpr
    iempintro
  | succ n ih =>
    rw [List.range'_succ, show tc + (n + 1) = tc + 1 + n by omega]
    iintro H
    imod oforest_alloc_thread Ω tc $$ H with ⟨H, Hu, Hb⟩
    imod ih (tc + 1) $$ H with ⟨H, Hs⟩
    imodintro
    iframe H
    iapply BigSepL.bigSepL_cons.mpr
    iframe Hu Hb Hs

/-- A thread with no children terminates, given the user's half of its running status and its
empty children. -/
theorem oforest_exec_to_done (Ω : Obligations) (tc : Nat) (i : ThreadId) :
    oforest Ω tc crashed ∗ OForest.exec i (Qp.half 1) ∗ OForest.kids (.thread i) ∅ ⊢@{iProp B GF}
      |==> (oforest Ω tc crashed ∗ OForest.done i) := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %⟨wf, hM, hT, hC⟩, HM, HT, HC, Hth, Hx, Hn⟩, He, Hk⟩
  icases OForest.kidsAuth_lookup M _ _ $$ [$HM $Hk] with %hk
  have hi := hM.thread_lt hk
  have hkids := (hM.lookup hk).2
  icases BigSepL.bigSepL_mem_acc (List.mem_range.2 hi) $$ Hth with ⟨Hi, Hclose⟩
  icases Hi with (He' | ⟨-, Hk', -⟩)
  · icases (OForest.exec_half i).mpr $$ [$He $He'] with He
    imod OForest.exec_to_done T i $$ [$HT $He] with ⟨HT, #Hd⟩
    imodintro
    iframe Hd
    iexists Par, M, insert T i .done, C
    isplitr
    · ipureintro
      exact ⟨wf, hM, hT.update _ hi, hC⟩
    iframe HM HT HC Hx Hn
    iapply Hclose
    iright
    iframe Hd Hk
    ipureintro
    exact wf.owned_empty hkids
  · iexfalso
    iapply OForest.kids_excl $$ [$Hk $Hk']

/-! ### Crashed threads -/

/-- The crash map changes from `crashed₁` to `crashed₂`: the nodes of the newly crashed threads
go in, the nodes of the recovered ones come out. -/
theorem oforest_crashed_change (Ω : Obligations) (tc : Nat) (crashed₁ crashed₂ : ThreadId → Prop) :
    oforest Ω tc crashed₁ ∗
      ([∗list] j ∈ List.range tc, ⌜¬crashed₁ j ∧ crashed₂ j⌝ -∗ OForest.node j)
      ⊢@{iProp B GF} oforest Ω tc crashed₂ ∗
        [∗list] j ∈ List.range tc, ⌜crashed₁ j ∧ ¬crashed₂ j⌝ -∗ OForest.node j := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %hwf, HM, HT, HC, Hth, Hx, Hn⟩, Hin⟩
  icases OForest.crashedInvs_change crashed₁ crashed₂ _ $$ [$Hx $Hin] with ⟨Hx, Hout⟩
  iframe Hout
  iexists Par, M, T, C
  isplitr
  · ipureintro
    exact hwf
  iframe HM HT HC Hth Hx Hn

/-- The node of thread `j` goes in: `j` becomes crashed. -/
theorem oforest_hand_in (Ω : Obligations) (tc : Nat) (j : ThreadId) :
    oforest Ω tc crashed ∗ OForest.node j ⊢@{iProp B GF}
      oforest Ω tc (fun k => k = j ∨ crashed k) := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %⟨wf, hM, hT, hC⟩, HM, HT, HC, Hth, Hx, Hn⟩, He, Hk⟩
  icases OForest.kidsAuth_lookup M _ _ $$ [$HM $Hk] with %hk
  icases BigSepL.bigSepL_lookup_acc_impl (List.getElem?_range (hM.thread_lt hk)) $$ Hx
    with ⟨-, Hclose⟩
  iexists Par, M, T, C
  isplitr
  · ipureintro
    exact ⟨wf, hM, hT, hC⟩
  iframe HM HT HC Hth Hn
  iapply Hclose $$ %(fun _ k => OForest.crashedInv (fun k => k = j ∨ crashed k) k) [] [He Hk]
  · imodintro
    iintro %k %y %hky %hkj Hy %hy
    obtain ⟨rfl, -⟩ := OForest.getElem?_range hky
    iapply Hy
    ipureintro
    exact hy.resolve_left hkj
  · iintro -
    isplitl [He]
    · iexact He
    · iexact Hk

/-- The node of a crashed thread `j` of the pool comes out: `j` recovers. -/
theorem oforest_hand_out (Ω : Obligations) (tc : Nat) {j : ThreadId} (hcr : crashed j)
    (hj : j < tc) :
    oforest Ω tc crashed ⊢@{iProp B GF}
      oforest Ω tc (fun k => k ≠ j ∧ crashed k) ∗ OForest.node j := by
  unfold oforest
  iintro ⟨%Par, %M, %T, %C, %hwf, HM, HT, HC, Hth, Hx, Hn⟩
  icases BigSepL.bigSepL_lookup_acc_impl (List.getElem?_range hj) $$ Hx with ⟨Hj, Hclose⟩
  isplitr [Hj]
  · iexists Par, M, T, C
    isplitr
    · ipureintro
      exact hwf
    iframe HM HT HC Hth Hn
    iapply Hclose $$ %(fun _ k => OForest.crashedInv (fun k => k ≠ j ∧ crashed k) k) [] []
    · imodintro
      iintro %k %y %hky %hkj Hy %hy
      obtain ⟨rfl, -⟩ := OForest.getElem?_range hky
      iapply Hy
      ipureintro
      exact hy.2
    · iintro %h
      exact (h.1 rfl).elim
  · iapply Hj
    ipureintro
    exact hcr

/-- A crashed thread of the pool owns no obligation. -/
theorem oforest_crashed_owned (Ω : Obligations) (tc : Nat) :
    oforest Ω tc crashed ⊢@{iProp B GF} ⌜∀ i, crashed i → i < tc → ∀ x, Ω.ownerOf x ≠ some i⌝ := by
  refine (BI.forall_intro fun i => ?_).trans BI.pure_forall.2
  by_cases hi : crashed i ∧ i < tc
  · refine (?_ : _ ⊢ ⌜∀ x, Ω.ownerOf x ≠ some i⌝).trans (BI.pure_mono fun h _ _ => h)
    unfold oforest
    iintro ⟨%Par, %M, %T, %C, %⟨wf, hM, -, -⟩, HM, -, -, -, Hx, -⟩
    icases BigSepL.bigSepL_mem (List.mem_range.2 hi.2) $$ Hx with Hi
    icases Hi $$ %hi.1 with ⟨-, Hk⟩
    icases OForest.kidsAuth_lookup M _ _ $$ [$HM $Hk] with %hk
    ipureintro
    intro x hx
    have hmem : x ∈ Forest.owned Ω Par i := wf.mem_owned_iff.2 hx
    rw [wf.owned_empty (hM.lookup hk).2] at hmem
    exact LawfulSet.mem_empty hmem
  · exact BI.pure_intro fun h₁ h₂ => (hi ⟨h₁, h₂⟩).elim

/-- The bill of a crashed thread empties. -/
theorem oforest_bill_crashed (Ω : Obligations) (tc : Nat) {i : ThreadId} (hcr : crashed i)
    (D : OblIds) :
    oforest Ω tc crashed ∗
      OForest.bill i D ⊢@{iProp B GF} |==> (oforest Ω tc crashed ∗ OForest.bill i ∅) := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %⟨wf, hM, hT, hC⟩, HM, HT, HC, Hth, Hx, Hn⟩, Hb⟩
  icases OForest.billAuth_lookup C i D $$ [$HC $Hb] with %hi
  have hit : i < tc := (hC.1 i).1 (by simp [hi])
  icases BigSepL.bigSepL_mem_acc (List.mem_range.2 hit) $$ Hx with ⟨Hi, Hxc⟩
  icases Hi $$ %hcr with ⟨He, Hk⟩
  icases OForest.kidsAuth_lookup M _ _ $$ [$HM $Hk] with %hk
  imod OForest.billAuth_update C i D ∅ $$ [$HC $Hb] with ⟨HC, Hb⟩
  imodintro
  iframe Hb
  iexists Par, M, T, insert C i ∅
  isplitr
  · ipureintro
    refine ⟨wf, hM, hT, hC.update hi ?_⟩
    rw [(hM.lookup hk).2]
  iframe HM HT HC Hth Hn
  iapply Hxc
  iintro -
  isplitl [He]
  · iexact He
  · iexact Hk

/-! ### Bills -/

/-- A new node `k` below `p` enters the bill of `p`, if it is a thread. -/
theorem OForest.billAuth_insert_kid {tc : Nat} {Par : OblMap Parent} {C : ThreadMap OblIds}
    (hC : BillMap tc Par C) (k : OblId) (p : Parent) (D : OblIds) :
    OForest.billAuth C ∗ OForest.parBill p D ⊢@{iProp B GF}
      |==> ∃ C', ⌜BillMap tc (insert Par k p) C'⌝ ∗ OForest.billAuth C' ∗
        OForest.parBill p ({k} ∪ D) := by
  cases p with
  | thread i =>
    iintro ⟨HC, Hb⟩
    icases OForest.billAuth_lookup C i D $$ [$HC $Hb] with %hi
    imod OForest.billAuth_update C i D ({k} ∪ D) $$ [$HC $Hb] with ⟨HC, Hb⟩
    imodintro
    iexists insert C i ({k} ∪ D)
    iframe HC Hb
    ipureintro
    exact hC.insert_kid_thread hi
  | obl q =>
    iintro ⟨HC, -⟩
    imodintro
    iexists C
    iframe HC
    ipureintro
    exact hC.insert_kid fun j => Parent.noConfusion

/-- The bill of thread `i` holds its children. -/
theorem oforest_bill_kids (Ω : Obligations) (tc : Nat) (i : ThreadId) (D K : OblIds) :
    oforest Ω tc crashed ∗ OForest.bill i D ∗ OForest.kids (.thread i) K ⊢@{iProp B GF}
      ⌜K ⊆ D⌝ := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %⟨-, hM, -, hC⟩, HM, -, HC, -⟩, Hb, Hk⟩
  icases OForest.kidsAuth_lookup M _ K $$ [$HM $Hk] with %hk
  icases OForest.billAuth_lookup C i D $$ [$HC $Hb] with %hi
  ipureintro
  rw [← (hM.lookup hk).2]
  exact hC.lookup hi

/-- The bill of thread `i` becomes its children. -/
theorem oforest_bill_resync (Ω : Obligations) (tc : Nat) (i : ThreadId) (D K : OblIds) :
    oforest Ω tc crashed ∗ OForest.bill i D ∗ OForest.kids (.thread i) K ⊢@{iProp B GF}
      |==> (oforest Ω tc crashed ∗ OForest.bill i K ∗ OForest.kids (.thread i) K) := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %⟨wf, hM, hT, hC⟩, HM, HT, HC, Hth, Hx, Hn⟩, Hb, Hk⟩
  icases OForest.kidsAuth_lookup M _ K $$ [$HM $Hk] with %hk
  icases OForest.billAuth_lookup C i D $$ [$HC $Hb] with %hi
  imod OForest.billAuth_update C i D K $$ [$HC $Hb] with ⟨HC, Hb⟩
  imodintro
  iframe Hb Hk
  iexists Par, M, T, insert C i K
  isplitr
  · ipureintro
    refine ⟨wf, hM, hT, hC.update hi ?_⟩
    rw [(hM.lookup hk).2]
  iframe HM HT HC Hth Hx Hn

/-- An obligation that is not live leaves a bill. -/
theorem oforest_bill_erase {Ω : Obligations} {tc : Nat} {k : OblId} (hk : ¬Ω.Live k) (i : ThreadId)
    (D : OblIds) :
    oforest Ω tc crashed ∗ OForest.bill i D ⊢@{iProp B GF}
      |==> (oforest Ω tc crashed ∗ OForest.bill i (D \ {k})) := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %⟨wf, hM, hT, hC⟩, HM, HT, HC, Hth, Hx, Hn⟩, Hb⟩
  icases OForest.billAuth_lookup C i D $$ [$HC $Hb] with %hi
  imod OForest.billAuth_update C i D (D \ {k}) $$ [$HC $Hb] with ⟨HC, Hb⟩
  imodintro
  iframe Hb
  iexists Par, M, T, insert C i (D \ {k})
  isplitr
  · ipureintro
    refine ⟨wf, hM, hT, hC.update hi fun x hx => ?_⟩
    refine LawfulSet.mem_diff.mpr ⟨hC.lookup hi x hx, fun e => hk ?_⟩
    rw [LawfulSet.mem_singleton] at e
    subst e
    exact wf.kids_live hx
  iframe HM HT HC Hth Hx Hn

/-! ### The initial state -/

/-- The empty authoritative maps are the forest of no obligation and no thread. -/
theorem oforest_init (crashed : ThreadId → Prop) :
    OForest.kidsAuth ∅ ∗ OForest.statusAuth ∅ ∗ OForest.billAuth ∅ ⊢@{iProp B GF}
      oforest ∅ 0 crashed := by
  unfold oforest
  iintro ⟨HK, HS, HB⟩
  iexists ∅, ∅, ∅, ∅
  iframe HK HS HB
  isplitr
  · ipureintro
    exact ⟨ForestWf.empty 0, KidsMap.empty, StatusMap.empty, BillMap.empty⟩
  rw [List.range_zero]
  isplitr
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro
  isplitr
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro
  · iapply BigSepM.bigSepM_empty.mpr
    iempintro

end Oforest

end Lantana.Model

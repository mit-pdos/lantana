/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Obligations.OForest

/-! # The obligation forest: rules for obligations

The rules of the forest invariant `oforest` for obligations: their allocation and discharge,
their moves with and without a change of owner, and the step of a thread (`oforest_step`,
`oforest_osat_step`), which takes the nodes of the thread through the round of the step.
See `docs/model.md`, §1 and §4. -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals Ordinal

section Oforest

variable {PROP : Type _} {G : GSig} [GhostG PROP G] [OSatGS_gen G] [OForestGS_gen G]
  {crashed : ThreadId → Prop}

/-! ## Obligations: allocation and discharge -/

/-- A discharged obligation is outside the forest. -/
theorem oforest_alloc_discharged {Ω : Obligations} {tc : Nat} {k : OblId} (hk : get? Ω k = none) :
    oforest Ω tc crashed ⊢@{PROP} oforest (insert Ω k .discharged) tc crashed := by
  unfold oforest
  iintro ⟨%Par, %M, %T, %C, %⟨wf, hM, hT, hC⟩, HM, HT, HC, Hth, Hx, Hn⟩
  have hkPar := wf.none_of_none hk
  have hne : ∀ x, (get? Par x).isSome → k ≠ x := fun x hx e => by
    subst e
    simp [hkPar] at hx
  have hown : ∀ j, j < tc → Forest.owned Ω Par j = ∅ →
      Forest.owned (insert Ω k .discharged) Par j = ∅ := fun j _ h => by
    rw [Forest.owned_ext fun x hx => Obligations.ownerOf_insert_ne (hne x hx)]
    exact h
  iexists Par, M, T, C
  isplitr
  · ipureintro
    exact ⟨wf.alloc_discharged hk, hM, hT, hC⟩
  iframe HM HT HC Hx
  isplitl [Hth]
  · iapply OForest.threads_mono hown $$ Hth
  · iapply OForest.oblNodes_congr wf (fun x hx => Obligations.fuelOf_insert_ne (hne x hx)) $$ Hn

/-- A new obligation `k` of `i`, allocated in the model, becomes a leaf below `p` and enters its
bill; below an obligation, it brings its piece. -/
theorem oforest_alloc_obl {Ω : Obligations} {tc : Nat} {p : Parent} {K : OblIds} {k : OblId}
    {a β : Fuel} {i : ThreadId} (hk : get? Ω k = none)
    (hp : match p with
      | .thread j => j = i
      | .obl q => Ω.ownerOf q = some i ∧ Ω.fuelOf q < a)
    (hab : a ≤ β) (B : OblIds) :
    oforest Ω tc crashed ∗ OForest.kids p K ∗ OForest.parBill p B ∗ OSat.bound k β
        ∗ OForest.oblPiece Ω k p
      ⊢@{PROP} |==> (oforest (insert Ω k (.assigned a i)) tc crashed ∗ ⌜k ∉ K⌝ ∗
        OForest.kids p ({k} ∪ K) ∗ OForest.parBill p ({k} ∪ B) ∗ OForest.kids (.obl k) ∅) := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %⟨wf, hM, hT, hC⟩, HM, HT, HC, Hth, Hx, Hn⟩, Hp, HB, #Hb, Hpc⟩
  icases OForest.kidsAuth_lookup M p K $$ [$HM $Hp] with %hpK
  obtain ⟨hkey, hkids⟩ := hM.lookup hpK
  have hkPar : get? Par k = none := wf.none_of_none hk
  have hne : ∀ x, (get? Par x).isSome → k ≠ x := fun x hx e => by
    subst e
    simp [hkPar] at hx
  have hpk : p ≠ .obl k := by
    rintro rfl
    simp [hkPar] at hkey
  have hi : i < tc := by
    cases p with
    | thread j =>
      cases hp
      simpa using hkey
    | obl q => exact wf.owner q i hp.1
  have hkK : k ∉ K := by
    rw [← hkids, Forest.mem_kids, hkPar]
    simp
  have hwf' : ForestWf (insert Ω k (.assigned a i)) tc (insert Par k p) := by
    refine wf.alloc_obl hk ?_
    cases p with
    | thread j => exact ⟨hp, hi⟩
    | obl q => exact hp
  have hMk : get? (insert M p ({k} ∪ K)) (.obl k) = none := by
    rw [get?_insert_ne hpk, hM]
    simp [hkPar]
  have hown : ∀ j, j < tc → j ≠ i → Forest.owned Ω Par j = ∅ →
      Forest.owned (insert Ω k (.assigned a i)) (insert Par k p) j = ∅ := fun j _ hji h => by
    rw [Forest.owned_insert_other hkPar hji]
    exact h
  have hpc : ∀ c, p = .obl c → Obligations.fuelOf (insert Ω k (.assigned a i)) c ≤ Ω.fuelOf c := by
    rintro c rfl
    exact Ordinal.le_of_eq (Obligations.fuelOf_insert_ne (hne c (by simpa using hkey)))
  icases OForest.threads_acc hi $$ Hth with ⟨Hi, Hclose⟩
  icases Hi with (Hei | ⟨-, Hkd, %hownd⟩)
  · imod OForest.kidsAuth_update M p K ({k} ∪ K) $$ [$HM $Hp] with ⟨HM, Hp⟩
    imod OForest.kidsAuth_insert hMk ∅ $$ HM with ⟨HM, Hk⟩
    imod OForest.billAuth_insert_kid hC k p B $$ [$HC $HB] with ⟨%C', %hC', HC, HB⟩
    imodintro
    iframe Hp Hk HB
    isplitl
    · iexists insert Par k p, insert (insert M p ({k} ∪ K)) (.obl k) ∅, T, C'
      isplitr
      · ipureintro
        exact ⟨hwf', hM.alloc_obl wf hkPar hpK, hT, hC'⟩
      iframe HM HT HC Hx
      isplitl [Hclose Hei]
      · iapply Hclose $$ %_ %_ %hown
        ileft
        iexact Hei
      · iapply (BigSepM.bigSepM_insert hkPar).mpr
        isplitl [Hpc]
        · isplitr
          · iapply OSat.bound_elem $$ Hb
          isplitr
          · iexists β
            iframe Hb
            ipureintro
            rw [Obligations.fuelOf_insert_assigned]
            exact hab
          · iapply OForest.oblPiece_mono hpc $$ Hpc
        · iapply OForest.oblNodes_congr wf (fun x hx => Obligations.fuelOf_insert_ne (hne x hx))
              $$ Hn
    · ipureintro
      exact hkK
  · cases p with
    | thread j =>
      cases hp
      iexfalso
      iapply OForest.kids_excl $$ [$Hp $Hkd]
    | obl q =>
      have hmem : q ∈ Forest.owned Ω Par i := wf.mem_owned_iff.2 hp.1
      rw [hownd] at hmem
      exact (LawfulSet.mem_empty hmem).elim

/-- A childless obligation `k` leaves the forest, to be discharged. -/
theorem oforest_discharge_obl {Ω : Obligations} {tc : Nat} {p : Parent} {K : OblIds} {k : OblId}
    (hk : k ∈ K) :
    oforest Ω tc crashed ∗ OForest.kids p K ∗ OForest.kids (.obl k) ∅ ⊢@{PROP}
      |==> (oforest (insert Ω k .discharged) tc crashed ∗ OForest.kids p (K \ {k})) := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %⟨wf, hM, hT, hC⟩, HM, HT, HC, Hth, Hx, Hn⟩, Hp, Hk⟩
  icases OForest.kidsAuth_lookup M p K $$ [$HM $Hp] with %hpK
  icases OForest.kidsAuth_lookup M (.obl k) ∅ $$ [$HM $Hk] with %hkK
  obtain ⟨-, hkids⟩ := hM.lookup hpK
  have hkkids : Forest.kids Par (.obl k) = ∅ := (hM.lookup hkK).2
  have hPk : get? Par k = some p := Forest.mem_kids.1 (hkids ▸ hk)
  have hnok : ∀ x c, get? Par x = some (.obl c) → c ≠ k := by
    rintro x c hx rfl
    have hmem : x ∈ Forest.kids Par (.obl c) := Forest.mem_kids.2 hx
    rw [hkkids] at hmem
    exact LawfulSet.mem_empty hmem
  have hown : ∀ j, j < tc → Forest.owned Ω Par j = ∅ →
      Forest.owned (insert Ω k .discharged) (delete Par k) j = ∅ := fun j _ h => by
    rw [Forest.owned_insert_delete, h]
    exact Forest.diff_singleton_of_not_mem LawfulSet.mem_empty
  imod OForest.kidsAuth_delete M (.obl k) ∅ $$ [$HM $Hk] with HM
  imod OForest.kidsAuth_update (delete M (.obl k)) p K (K \ {k}) $$ [$HM $Hp] with ⟨HM, Hp⟩
  imodintro
  iframe Hp
  iexists delete Par k, insert (delete M (.obl k)) p (K \ {k}), T, C
  isplitr
  · ipureintro
    refine ⟨wf.discharge hkkids, hM.discharge hPk hkkids hpK, hT, hC.mono fun j => ?_⟩
    rw [Forest.kids_delete]
    exact LawfulSet.diff_subset_left
  iframe HM HT HC Hx
  isplitl [Hth]
  · iapply OForest.threads_mono hown $$ Hth
  · icases (BigSepM.bigSepM_delete hPk).mp $$ Hn with ⟨-, Hn⟩
    iapply OForest.oblNodes_mono ?_ $$ Hn
    intro x p' hx
    have hxk : k ≠ x := fun e => by
      subst e
      simp [get?_delete_eq] at hx
    rw [get?_delete_ne hxk] at hx
    refine ⟨Ordinal.le_of_eq (Obligations.fuelOf_insert_ne hxk), ?_⟩
    rintro c rfl
    exact Ordinal.le_of_eq (Obligations.fuelOf_insert_ne (hnok x c hx).symm)

/-! ## Moves without owner change -/

/-- The node `k` moves from `p₁` to a parent `p₂` of the same owner and less fuel, entering its
bill, with a new piece below an obligation. -/
theorem oforest_move_same {Ω : Obligations} {tc : Nat} {p₁ p₂ : Parent} {K₁ K₂ : OblIds} {k : OblId}
    (hk : k ∈ K₁)
    (hp₂ : match p₂ with
      | .thread j => Ω.ownerOf k = some j
      | .obl q => Ω.ownerOf q = Ω.ownerOf k ∧ Ω.fuelOf q < Ω.fuelOf k) (B₂ : OblIds) :
    oforest Ω tc crashed ∗ OForest.kids p₁ K₁ ∗ OForest.kids p₂ K₂ ∗ OForest.parBill p₂ B₂ ∗
        OForest.oblPiece Ω k p₂
      ⊢@{PROP} |==> (⌜k ∉ K₂⌝ ∗ oforest Ω tc crashed ∗ OForest.kids p₁ (K₁ \ {k}) ∗
        OForest.kids p₂ ({k} ∪ K₂) ∗ OForest.parBill p₂ ({k} ∪ B₂)) := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %⟨wf, hM, hT, hC⟩, HM, HT, HC, Hth, Hx, Hn⟩, H₁, H₂, HB, Hpc⟩
  by_cases hp : p₁ = p₂
  · subst hp
    iexfalso
    iapply OForest.kids_excl $$ [$H₁ $H₂]
  icases OForest.kidsAuth_lookup M p₁ K₁ $$ [$HM $H₁] with %hp₁K
  icases OForest.kidsAuth_lookup M p₂ K₂ $$ [$HM $H₂] with %hp₂K
  obtain ⟨-, hkids₁⟩ := hM.lookup hp₁K
  obtain ⟨-, hkids₂⟩ := hM.lookup hp₂K
  have hPk : get? Par k = some p₁ := Forest.mem_kids.1 (hkids₁ ▸ hk)
  have hkK₂ : k ∉ K₂ := fun h => by
    rw [← hkids₂, Forest.mem_kids, hPk] at h
    cases h
    exact hp rfl
  have hown : ∀ j, j < tc → Forest.owned Ω Par j = ∅ →
      Forest.owned Ω (insert Par k p₂) j = ∅ := fun j _ h => by
    rw [Forest.owned_insert_of_isSome (by simp [hPk])]
    exact h
  imod OForest.kidsAuth_update M p₁ K₁ (K₁ \ {k}) $$ [$HM $H₁] with ⟨HM, H₁⟩
  imod OForest.kidsAuth_update _ p₂ K₂ ({k} ∪ K₂) $$ [$HM $H₂] with ⟨HM, H₂⟩
  imod OForest.billAuth_insert_kid hC k p₂ B₂ $$ [$HC $HB] with ⟨%C', %hC', HC, HB⟩
  imodintro
  iframe H₁ H₂ HB
  isplitr
  · ipureintro
    exact hkK₂
  iexists insert Par k p₂, insert (insert M p₁ (K₁ \ {k})) p₂ ({k} ∪ K₂), T, C'
  isplitr
  · ipureintro
    exact ⟨wf.move_same (by simp [hPk]) hp₂, hM.move hPk hp₁K hp₂K, hT, hC'⟩
  iframe HM HT HC Hx
  isplitl [Hth]
  · iapply OForest.threads_mono hown $$ Hth
  · icases (BigSepM.bigSepM_delete hPk).mp $$ Hn with ⟨⟨#He, Hbnd, -⟩, Hn⟩
    iapply BigSepM.bigSepM_insert_delete.mpr
    iframe Hn
    isplitr
    · iexact He
    isplitl [Hbnd]
    · iexact Hbnd
    · iexact Hpc

/-- A grandchild `x`, child of `k`, moves up to the parent `p` of `k` and enters its bill, for
free: its piece above the fuel of `k` is above the fuel of `p`. -/
theorem oforest_move_up {Ω : Obligations} {tc : Nat} {p : Parent} {K : OblIds} {k : OblId}
    {Kk : OblIds} {x : OblId} (hk : k ∈ K) (hx : x ∈ Kk) (B : OblIds) :
    oforest Ω tc crashed ∗ OForest.kids p K ∗ OForest.parBill p B ∗ OForest.kids (.obl k) Kk
      ⊢@{PROP} |==> (⌜x ∉ K⌝ ∗ oforest Ω tc crashed ∗ OForest.kids p ({x} ∪ K) ∗
        OForest.parBill p ({x} ∪ B) ∗ OForest.kids (.obl k) (Kk \ {x})) := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %⟨wf, hM, hT, hC⟩, HM, HT, HC, Hth, Hx, Hn⟩, Hp, HB, Hk⟩
  by_cases hp : p = .obl k
  · subst hp
    iexfalso
    iapply OForest.kids_excl $$ [$Hp $Hk]
  icases OForest.kidsAuth_lookup M p K $$ [$HM $Hp] with %hpK
  icases OForest.kidsAuth_lookup M (.obl k) Kk $$ [$HM $Hk] with %hkK
  obtain ⟨-, hkids⟩ := hM.lookup hpK
  obtain ⟨-, hkkids⟩ := hM.lookup hkK
  have hPk : get? Par k = some p := Forest.mem_kids.1 (hkids ▸ hk)
  have hPx : get? Par x = some (.obl k) := Forest.mem_kids.1 (hkkids ▸ hx)
  have hxK : x ∉ K := fun h => by
    rw [← hkids, Forest.mem_kids, hPx] at h
    cases h
    exact hp rfl
  have hown : ∀ j, j < tc → Forest.owned Ω Par j = ∅ →
      Forest.owned Ω (insert Par x p) j = ∅ := fun j _ h => by
    rw [Forest.owned_insert_of_isSome (by simp [hPx])]
    exact h
  have hpc : ∀ c', p = .obl c' → ∃ c, Parent.obl k = .obl c ∧ Ω.fuelOf c' ≤ Ω.fuelOf c := by
    rintro c' rfl
    exact ⟨k, rfl, Ordinal.le_of_lt (wf.obl k c' hPk).2⟩
  imod OForest.kidsAuth_update M (.obl k) Kk (Kk \ {x}) $$ [$HM $Hk] with ⟨HM, Hk⟩
  imod OForest.kidsAuth_update _ p K ({x} ∪ K) $$ [$HM $Hp] with ⟨HM, Hp⟩
  imod OForest.billAuth_insert_kid hC x p B $$ [$HC $HB] with ⟨%C', %hC', HC, HB⟩
  imodintro
  iframe Hp Hk HB
  isplitr
  · ipureintro
    exact hxK
  iexists insert Par x p, insert (insert M (.obl k) (Kk \ {x})) p ({x} ∪ K), T, C'
  isplitr
  · ipureintro
    exact ⟨wf.move_up hPk hPx, hM.move hPx hkK hpK, hT, hC'⟩
  iframe HM HT HC Hx
  isplitl [Hth]
  · iapply OForest.threads_mono hown $$ Hth
  · icases (BigSepM.bigSepM_delete hPx).mp $$ Hn with ⟨⟨#He, Hbnd, Hpc⟩, Hn⟩
    iapply BigSepM.bigSepM_insert_delete.mpr
    iframe Hn
    isplitr
    · iexact He
    isplitl [Hbnd]
    · iexact Hbnd
    · iapply OForest.oblPiece_reparent hpc $$ Hpc

/-! ## Steps of a thread -/

/-- A step of thread `i`: the obligations `G` of `i` get a unit each (the children of `i` from the
bill, the others from their pieces), and the invariant comes back after a progress round of `i`
that keeps the owners. -/
theorem oforest_step (Ω : Obligations) (tc : Nat) (i : ThreadId) (B : OblIds) :
    oforest Ω tc crashed ∗ OForest.bill i B ∗ ([∗set] k ∈ B, ∃ c, ⌜0 < c⌝ ∗ OSat.fuel k c)
      ⊢@{PROP} |==> ∃ G : OblIds, ⌜∀ x, x ∈ G ↔ Ω.ownerOf x = some i⌝ ∗
        OForest.bill i B ∗ ([∗set] k ∈ G, OSat.elem k ∗ ∃ c, ⌜0 < c⌝ ∗ OSat.fuel k c) ∗
        ∀ Ω' : Obligations, ⌜Obligations.CondProgress (Obligation.CondOwner i) Ω Ω'⌝ -∗
          ⌜∀ x, Ω'.ownerOf x = Ω.ownerOf x⌝ -∗ osat Ω' -∗ (osat Ω' ∗ oforest Ω' tc crashed) := by
  unfold oforest
  iintro ⟨⟨%Par, %M, %T, %C, %⟨wf, hM, hT, hC⟩, HM, HT, HC, Hth, Hx, Hn⟩, Hk, Hu⟩
  icases OForest.billAuth_lookup C i B $$ [$HC $Hk] with %hB
  ihave Hu := BigSepS.bigSepS_subseteq (hC.lookup hB) $$ Hu
  icases (Forest.bigSepS_kids Par _ _).mp $$ Hu with Hu
  imod OForest.oblNodes_step wf i $$ [$Hn $Hu] with ⟨Hn, Hg⟩
  icases (Forest.bigSepS_owned Ω Par i _).mpr $$ Hg with Hg
  imodintro
  iexists Forest.owned Ω Par i
  isplitr
  · ipureintro
    intro x
    exact wf.mem_owned_iff
  iframe Hk Hg
  iintro %Ω' %hp %hown Hs
  icases OForest.oblNodes_stepped_pieces wf hp $$ [$Hs $Hn] with %hpiece
  have howned : ∀ j, j < tc → Forest.owned Ω Par j = ∅ → Forest.owned Ω' Par j = ∅ :=
    fun j _ h => by
      rw [Forest.owned_ext fun x _ => hown x]
      exact h
  iframe Hs
  iexists Par, M, T, C
  isplitr
  · ipureintro
    exact ⟨wf.prog_piece hp (fun x _ => hown x) hpiece, hM, hT, hC⟩
  iframe HM HT HC Hx
  isplitl [Hth]
  · iapply OForest.threads_mono howned $$ Hth
  · iapply BigSepM.bigSepM_mono (fun hx => OForest.oblNode_unstep wf hp hx) $$ Hn

/-- `oforest_step` with its progress round (`osat_progress_owner`). -/
theorem oforest_osat_step (Ω : Obligations) (tc : Nat) (i : ThreadId) (B : OblIds) :
    osat Ω ∗ oforest Ω tc crashed ∗ OForest.bill i B ∗ ([∗set] k ∈ B, ∃ c, ⌜0 < c⌝ ∗ OSat.fuel k c)
      ⊢@{PROP} |==> ∃ Ω', ⌜Obligations.CondProgress (Obligation.CondOwner i) Ω Ω' ∧
        ∀ x, Ω'.ownerOf x = Ω.ownerOf x⌝ ∗ osat Ω' ∗ oforest Ω' tc crashed ∗ OForest.bill i B := by
  iintro ⟨Hs, H⟩
  imod oforest_step Ω tc i B $$ H with ⟨%G, %hG, Hk, Hg, Hclose⟩
  ihave Hg := BigSepS.bigSepS_mono_of_forall (fun _ => BI.sep_elim_right) $$ Hg
  imod osat_progress_owner i G hG $$ [$Hs $Hg] with ⟨%Ω', Hs, %⟨hp, hown⟩⟩
  icases Hclose $$ %Ω' %hp %hown Hs with ⟨Hs, H⟩
  imodintro
  iexists Ω'
  iframe Hs H Hk
  ipureintro
  exact ⟨hp, hown⟩

/-! ## Moves with owner change -/

/-- The node `k`, owned by `t`, moves from `p₁` to a parent `p₂` of another owner `j`, entering
its bill: its whole subtree passes to `j`, `k` burning `u` and the other nodes a unit of their
pieces; below an obligation, `k` brings its new piece. -/
theorem oforest_move_cross {Ω : Obligations} {tc : Nat} {p₁ p₂ : Parent} {K₁ K₂ : OblIds}
    {k : OblId} {t j : ThreadId} {u : Fuel} (hk : k ∈ K₁) (ht : Ω.ownerOf k = some t)
    (htj : t ≠ j) (hu : 0 < u)
    (hp₂ : match p₂ with
      | .thread j' => j' = j
      | .obl q => Ω.ownerOf q = some j) (B₂ : OblIds) :
    osat Ω ∗ oforest Ω tc crashed ∗ OForest.kids p₁ K₁ ∗ OForest.kids p₂ K₂ ∗
      OForest.parBill p₂ B₂ ∗
        OSat.fuel k u ∗ OForest.oblPiece Ω k p₂
      ⊢@{PROP} |==> ∃ Ω', ⌜Obligations.NoDischarge Ω Ω' ∧
        (∀ x, (get? Ω' x).isSome ↔ (get? Ω x).isSome) ∧
        k ∉ K₂⌝ ∗ osat Ω' ∗ oforest Ω' tc crashed ∗ OForest.kids p₁ (K₁ \ {k}) ∗
        OForest.kids p₂ ({k} ∪ K₂) ∗ OForest.parBill p₂ ({k} ∪ B₂) := by
  unfold oforest
  iintro ⟨Hs, ⟨%Par, %M, %T, %C, %⟨wf, hM, hT, hC⟩, HM, HT, HC, Hth, Hx, Hn⟩, H₁, H₂, HB, Hu, Hpc⟩
  by_cases hp : p₁ = p₂
  · subst hp
    iexfalso
    iapply OForest.kids_excl $$ [$H₁ $H₂]
  icases OForest.kidsAuth_lookup M p₁ K₁ $$ [$HM $H₁] with %hp₁K
  icases OForest.kidsAuth_lookup M p₂ K₂ $$ [$HM $H₂] with %hp₂K
  obtain ⟨-, hkids₁⟩ := hM.lookup hp₁K
  obtain ⟨hkey₂, hkids₂⟩ := hM.lookup hp₂K
  have hPk : get? Par k = some p₁ := Forest.mem_kids.1 (hkids₁ ▸ hk)
  have hkD : (get? Par k).isSome := by simp [hPk]
  have hkK₂ : k ∉ K₂ := fun h => by
    rw [← hkids₂, Forest.mem_kids, hPk] at h
    cases h
    exact hp rfl
  have hkS : k ∈ Forest.subtree Par k := Forest.subtree_root Par k
  have hSown : ∀ x, x ∈ Forest.subtree Par k → Ω.ownerOf x = some t := fun x hx =>
    (wf.subtree_owner hkD hx).2.trans ht
  have hSD : ∀ x, x ∈ Forest.subtree Par k → (get? Par x).isSome := fun x hx =>
    (wf.subtree_owner hkD hx).1
  have hSobl : ∀ x, x ∈ Forest.subtree Par k → x ≠ k → ∃ c, get? Par x = some (.obl c) :=
    fun x hx hxk => by
      rcases Forest.subtree_inv hx with e | ⟨c, hc, -⟩
      · exact (hxk e).elim
      · exact ⟨c, hc⟩
  have hj : j < tc := by
    cases p₂ with
    | thread j' =>
      cases hp₂
      simpa using hkey₂
    | obl q => exact wf.owner q j hp₂
  have hq : ∀ q, p₂ = .obl q → q ∉ Forest.subtree Par k := by
    rintro q rfl hqS
    have h := (hSown q hqS).symm.trans hp₂
    cases h
    exact htj rfl
  icases OForest.threads_acc hj $$ Hth with ⟨Hj, Hclose⟩
  icases Hj with (Hej | ⟨-, Hkd, %hownd⟩)
  rotate_left
  · cases p₂ with
    | thread j' =>
      cases hp₂
      iexfalso
      iapply OForest.kids_excl $$ [$H₂ $Hkd]
    | obl q =>
      have hmem : q ∈ Forest.owned Ω Par j := wf.mem_owned_iff.2 hp₂
      rw [hownd] at hmem
      exact (LawfulSet.mem_empty hmem).elim
  icases (BigSepM.bigSepM_delete hPk).mp $$ Hn with ⟨⟨#Hek, ⟨%βk, #Hbk, %hβk⟩, -⟩, Hn⟩
  ihave Hn := (BigSepM.bigSepM_mono fun hx => OForest.oblNode_cross_split (Ω := Ω) hSobl hx) $$ Hn
  imod BigSepM.bigSepM_bupd _ $$ Hn with Hn
  rw [BigSepM.bigSepM_sep_eq]
  icases Hn with ⟨Hus, Hn⟩
  icases (bigSepS_diff_delete Par _ k hSD _).mpr $$ Hus with Hus
  ihave Hus := (BigSepS.bigSepS_delete hkS).mpr $$ [Hu Hus]
  · iframe Hus
    iexists u
    iframe Hu
    ipureintro
    exact hu
  imod osat_chown_set (Forest.subtree Par k) j hSown $$ [$Hs $Hus] with ⟨%Ω', Hs, %hrel⟩
  have hkΩ' : Ω'.Live k := (hrel.live k).1 (wf.live_of_isSome hkD)
  icases OForest.oblPiece_lt_of_osat hkΩ' $$ [$Hs $Hpc] with %hpk
  icases OForest.oblNodes_moved_pieces hrel $$ [$Hs $Hn] with %hpx
  have hwf' : ForestWf Ω' tc (insert Par k p₂) := by
    refine wf.move_cross hkD ht htj ?_ hrel hpk hpx
    cases p₂ with
    | thread j' => exact ⟨hp₂, hj⟩
    | obl q => exact hp₂
  have howned : ∀ j', j' < tc → j' ≠ j → Forest.owned Ω Par j' = ∅ →
      Forest.owned Ω' (insert Par k p₂) j' = ∅ := fun j' _ hj' h => by
    rw [Forest.owned_insert_of_isSome hkD, Forest.owned_chown hrel hSD j']
    simp only [hj', ↓reduceIte]
    split
    · rw [h]
      exact Forest.empty_diff _
    · exact h
  imod OForest.kidsAuth_update M p₁ K₁ (K₁ \ {k}) $$ [$HM $H₁] with ⟨HM, H₁⟩
  imod OForest.kidsAuth_update _ p₂ K₂ ({k} ∪ K₂) $$ [$HM $H₂] with ⟨HM, H₂⟩
  imod OForest.billAuth_insert_kid hC k p₂ B₂ $$ [$HC $HB] with ⟨%C', %hC', HC, HB⟩
  imodintro
  iexists Ω'
  iframe Hs H₁ H₂ HB
  isplitr
  · ipureintro
    exact ⟨hrel.noDischarge, hrel.isSome_iff, hkK₂⟩
  iexists insert Par k p₂, insert (insert M p₁ (K₁ \ {k})) p₂ ({k} ∪ K₂), T, C'
  isplitr
  · ipureintro
    exact ⟨hwf', hM.move hPk hp₁K hp₂K, hT, hC'⟩
  iframe HM HT HC Hx
  isplitl [Hclose Hej]
  · iapply Hclose $$ %_ %_ %howned
    ileft
    iexact Hej
  · iapply BigSepM.bigSepM_insert_delete.mpr
    isplitl [Hpc]
    · isplitr
      · iexact Hek
      isplitr
      · iexists βk
        iframe Hbk
        ipureintro
        exact Ordinal.le_trans (Ordinal.le_of_lt (hrel.fuel_in hkS).2) hβk
      · iapply OForest.oblPiece_mono ?_ $$ Hpc
        rintro q rfl
        exact Ordinal.le_of_eq (hrel.fuel_out (hq q rfl))
    · iapply BigSepM.bigSepM_mono (fun hx => OForest.oblNode_cross_join hrel hx) $$ Hn

end Oforest

end Lantana.Model

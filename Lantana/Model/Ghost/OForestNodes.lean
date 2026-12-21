/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Ghost.OSat

/-! # The nodes of the obligation forest

A live obligation `x` below the parent `p` is a node of the forest invariant: it exists, its fuel
is below its bound, and below an obligation `c` it stores a piece of fuel strictly above the
fuel of `c` (`OForest.oblNode`). The lemmas follow a node through the step of a thread, where a
node owned by the thread splits off a unit (`OForest.oblNodeStepped`), and through the change of
owner of a subtree (`OForest.oblNodeMoved`). The nodes have the rank zero. See `docs/model.md`,
§1 and §4.

## Main statements
`OForest.oblNodes_step`, `OForest.oblNodes_stepped_pieces`, `OForest.oblNode_unstep`,
`OForest.oblNode_cross_split`, `OForest.oblNode_cross_join`, `OForest.oblNodes_moved_pieces` -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals Ordinal

private theorem ite_decide_pos {α : Type _} {P : Prop} [Decidable P] (h : P) {a b : α} :
    (if decide P = true then a else b) = a := by
  simp [h]

private theorem ite_decide_neg {α : Type _} {P : Prop} [Decidable P] (h : ¬P) {a b : α} :
    (if decide P = true then a else b) = b := by
  simp [h]

private theorem entails_pure_forall₂ {PROP : Type _} [BI PROP] {P : PROP} {α β : Sort _}
    {φ : α → β → Prop} (h : ∀ a b, P ⊢ ⌜φ a b⌝) : P ⊢ ⌜∀ a b, φ a b⌝ :=
  (BI.forall_intro fun a => (BI.forall_intro fun b => h a b).trans BI.pure_forall.2).trans
    BI.pure_forall.2

/-! ## Nodes and their pieces -/

namespace OForest

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B]

/-- The piece of fuel that a node `x` below an obligation `c` stores: strictly above the fuel of
`c`. -/
@[reducible] def oblPiece (Ω : Obligations) (x : OblId) : Parent → iProp B GF
  | .obl c => iprop(∃ π, ⌜Ω.fuelOf c < π⌝ ∗ OSat.fuel x π)
  | .thread _ => iprop(True)

instance oblPiece_hasRank (Ω : Obligations) (x : OblId) (p : Parent) :
    HasRank (oblPiece Ω x p : iProp B GF) Rank.zero := by
  cases p <;> unfold oblPiece <;> infer_instance

/-- What the invariant holds for the node `x` below `p`: it exists, its fuel is below its bound,
and its piece. -/
@[reducible]
def oblNode (Ω : Obligations) (x : OblId) (p : Parent) : iProp B GF :=
  iprop(OSat.elem x ∗ (∃ β, OSat.bound x β ∗ ⌜Ω.fuelOf x ≤ β⌝) ∗ OForest.oblPiece Ω x p)

instance oblNode_hasRank (Ω : Obligations) (x : OblId) (p : Parent) :
    HasRank (oblNode Ω x p : iProp B GF) Rank.zero := by
  unfold oblNode; infer_instance

/-- The piece of a node right after a step of thread `i`: exactly the fuel of the parent if the
node is owned by `i` (it split off a unit), unchanged otherwise. -/
@[reducible] def oblPieceStepped (Ω : Obligations) (i : ThreadId)
    (x : OblId) : Parent → iProp B GF
  | .obl c => iprop(∃ π, ⌜(Ω.ownerOf x = some i → π = Ω.fuelOf c) ∧
      (Ω.ownerOf x ≠ some i → Ω.fuelOf c < π)⌝ ∗ OSat.fuel x π)
  | .thread _ => iprop(True)

instance oblPieceStepped_hasRank (Ω : Obligations) (i : ThreadId) (x : OblId) (p : Parent) :
    HasRank (oblPieceStepped Ω i x p : iProp B GF) Rank.zero := by
  cases p <;> unfold oblPieceStepped <;> infer_instance

/-- A node of the forest right after a step of thread `i`, before the model round. -/
@[reducible]
def oblNodeStepped (Ω : Obligations) (i : ThreadId) (x : OblId) (p : Parent) : iProp B GF :=
  iprop(OSat.elem x ∗ (∃ β, OSat.bound x β ∗ ⌜Ω.fuelOf x ≤ β⌝) ∗ OForest.oblPieceStepped Ω i x p)

instance oblNodeStepped_hasRank (Ω : Obligations) (i : ThreadId) (x : OblId) (p : Parent) :
    HasRank (oblNodeStepped Ω i x p : iProp B GF) Rank.zero := by
  unfold oblNodeStepped; infer_instance

/-- A piece stays a piece below a new parent with less fuel than the old one. -/
theorem oblPiece_reparent {Ω Ω' : Obligations} {x : OblId} {p p' : Parent}
    (h : ∀ c', p' = .obl c' → ∃ c, p = .obl c ∧ Ω'.fuelOf c' ≤ Ω.fuelOf c) :
    OForest.oblPiece Ω x p ⊢@{iProp B GF} OForest.oblPiece Ω' x p' := by
  cases p' with
  | thread j =>
    iintro -
    ipureintro
    trivial
  | obl c' =>
    obtain ⟨c, rfl, hc⟩ := h c' rfl
    iintro ⟨%π, %hπ, Hf⟩
    iexists π
    iframe Hf
    ipureintro
    exact Ordinal.lt_of_le_of_lt hc hπ

/-- Fuel above the fuel of the parent is a piece. -/
theorem oblPiece_of_fuel {Ω : Obligations} {k : OblId} {p : Parent}
    {π : Fuel}
    (h : ∀ q, p = .obl q → Ω.fuelOf q < π) :
    OSat.fuel k π ⊢@{iProp B GF} OForest.oblPiece Ω k p := by
  cases p with
  | thread j =>
    iintro -
    ipureintro
    trivial
  | obl q =>
    iintro Hf
    iexists π
    iframe Hf
    ipureintro
    exact h q rfl

/-- A piece stays a piece when the fuel of its parent decreases. -/
theorem oblPiece_mono {Ω Ω' : Obligations} {x : OblId} {p : Parent}
    (h : ∀ c, p = .obl c → Ω'.fuelOf c ≤ Ω.fuelOf c) :
    OForest.oblPiece Ω x p ⊢@{iProp B GF} OForest.oblPiece Ω' x p :=
  OForest.oblPiece_reparent fun c hc => ⟨c, hc, h c hc⟩

/-- A node stays a node when its fuel and the fuel of its parent decrease. -/
theorem oblNode_mono {Ω Ω' : Obligations} {x : OblId} {p : Parent}
    (hx : Ω'.fuelOf x ≤ Ω.fuelOf x)
    (hp : ∀ c, p = .obl c → Ω'.fuelOf c ≤ Ω.fuelOf c) :
    OForest.oblNode Ω x p ⊢@{iProp B GF} OForest.oblNode Ω' x p := by
  unfold OForest.oblNode
  iintro ⟨#He, ⟨%β, #Hb, %hβ⟩, Hp⟩
  iframe He
  isplitr
  · iexists β
    iframe Hb
    ipureintro
    exact Ordinal.le_trans hx hβ
  · iapply OForest.oblPiece_mono hp $$ Hp

/-- `oblNode_mono` over the parent map. -/
theorem oblNodes_mono {Ω Ω' : Obligations} {Par : OblMap Parent}
    (h : ∀ x p, get? Par x = some p →
      Ω'.fuelOf x ≤ Ω.fuelOf x ∧ ∀ c, p = .obl c → Ω'.fuelOf c ≤ Ω.fuelOf c) :
    ([∗map] x ↦ p ∈ Par, OForest.oblNode Ω x p) ⊢@{iProp B GF}
      [∗map] x ↦ p ∈ Par, OForest.oblNode Ω' x p :=
  BigSepM.bigSepM_mono fun hx => OForest.oblNode_mono (h _ _ hx).1 (h _ _ hx).2

/-- The nodes stay when the fuel of every node is unchanged. -/
theorem oblNodes_congr {Ω Ω' : Obligations} {tc : Nat} {Par : OblMap Parent}
    (wf : ForestWf Ω tc Par)
    (h : ∀ x, (get? Par x).isSome → Ω'.fuelOf x = Ω.fuelOf x) :
    ([∗map] x ↦ p ∈ Par, OForest.oblNode Ω x p) ⊢@{iProp B GF}
      [∗map] x ↦ p ∈ Par, OForest.oblNode Ω' x p :=
  OForest.oblNodes_mono fun x p hx =>
    ⟨Ordinal.le_of_eq (h x (by simp [hx])), fun c hc => by
      subst hc
      exact Ordinal.le_of_eq (h c (wf.par_obl hx))⟩

/-! ## Steps of a thread -/

/-- A node at a step of thread `i`: a child of `i` takes the unit given by the user, any other
node of `i` splits a unit off its piece, keeping exactly the fuel of its parent. -/
theorem oblNode_step {Ω : Obligations} {tc : Nat} {Par : OblMap Parent}
    (wf : ForestWf Ω tc Par)
    (i : ThreadId) {x : OblId} {p : Parent} (hx : get? Par x = some p) :
    OForest.oblNode Ω x p ∗
        (if decide (p = .thread i) then OSat.fuelPos x else emp)
      ⊢@{iProp B GF} |==> (OForest.oblNodeStepped Ω i x p ∗
        if decide (Ω.ownerOf x = some i) then iprop(OSat.elem x ∗ OSat.fuelPos x)
        else emp) := by
  cases p with
  | thread j =>
    have hj := wf.thread x j hx
    by_cases hji : j = i
    · subst hji
      rw [ite_decide_pos rfl, ite_decide_pos hj]
      iintro ⟨⟨#He, Hb, -⟩, Hu⟩
      imodintro
      isplitl [Hb]
      · isplitr
        · iexact He
        isplitl [Hb]
        · iexact Hb
        · ipureintro
          trivial
      · iframe He Hu
    · rw [ite_decide_neg (fun h => hji (Parent.thread.inj h)),
        ite_decide_neg (fun h => hji (Option.some.inj (hj.symm.trans h)))]
      iintro ⟨⟨#He, Hb, -⟩, -⟩
      imodintro
      isplitl [Hb]
      · isplitr
        · iexact He
        isplitl [Hb]
        · iexact Hb
        · ipureintro
          trivial
      · iempintro
  | obl c =>
    rw [ite_decide_neg (fun h => Parent.noConfusion h)]
    by_cases ho : Ω.ownerOf x = some i
    · rw [ite_decide_pos ho]
      iintro ⟨⟨#He, Hb, %π, %hπ, Hf⟩, -⟩
      imod OSat.fuel_lt hπ $$ Hf with ⟨Hf, Hu⟩
      imodintro
      isplitl [Hb Hf]
      · isplitr
        · iexact He
        isplitl [Hb]
        · iexact Hb
        · iexists Ω.fuelOf c
          iframe Hf
          ipureintro
          exact ⟨fun _ => rfl, fun h => (h ho).elim⟩
      · iframe He Hu
    · rw [ite_decide_neg ho]
      iintro ⟨⟨#He, Hb, %π, %hπ, Hf⟩, -⟩
      imodintro
      isplitl [Hb Hf]
      · isplitr
        · iexact He
        isplitl [Hb]
        · iexact Hb
        · iexists π
          iframe Hf
          ipureintro
          exact ⟨fun h => (ho h).elim, fun _ => hπ⟩
      · iempintro

/-- `oblNode_step` over the parent map: the units of the children of `i` in, the units of
the nodes of `i` out. -/
theorem oblNodes_step {Ω : Obligations} {tc : Nat} {Par : OblMap Parent}
    (wf : ForestWf Ω tc Par)
    (i : ThreadId) :
    ([∗map] x ↦ p ∈ Par, OForest.oblNode Ω x p) ∗
        ([∗map] x ↦ p ∈ Par,
          if decide (p = .thread i) then OSat.fuelPos x else emp)
      ⊢@{iProp B GF} |==> (([∗map] x ↦ p ∈ Par, OForest.oblNodeStepped Ω i x p) ∗
        [∗map] x ↦ _p ∈ Par, if decide (Ω.ownerOf x = some i) then
          iprop(OSat.elem x ∗ OSat.fuelPos x) else emp) := by
  rw [← BigSepM.bigSepM_sep_eq, ← BigSepM.bigSepM_sep_eq]
  exact (BigSepM.bigSepM_mono fun hx => OForest.oblNode_step wf i hx).trans (BigSepM.bigSepM_bupd _)

/-- After a progress round of `i`, the fuel of a node of `i` below an obligation `c` is at
least the fuel of `c` before the round. -/
theorem oblNodes_stepped_pieces {Ω Ω' : Obligations} {tc : Nat} {Par : OblMap Parent}
    {i : ThreadId}
    (wf : ForestWf Ω tc Par) (hp : Obligations.CondProgress (Obligation.CondOwner i) Ω Ω') :
    osat Ω' ∗ ([∗map] x ↦ p ∈ Par, OForest.oblNodeStepped Ω i x p) ⊢@{iProp B GF}
      ⌜∀ x c, get? Par x = some (.obl c) → Ω.ownerOf x = some i →
        Ω.fuelOf c ≤ Ω'.fuelOf x⌝ := by
  refine entails_pure_forall₂ fun x c => ?_
  by_cases hx : get? Par x = some (.obl c)
  · by_cases ho : Ω.ownerOf x = some i
    · refine (?_ : _ ⊢ ⌜Ω.fuelOf c ≤ Ω'.fuelOf x⌝).trans (BI.pure_mono fun h _ _ => h)
      iintro ⟨Hs, Hn⟩
      icases BigSepM.bigSepM_lookup hx $$ Hn with ⟨-, -, %π, %hπ, Hf⟩
      icases osat_fuel_le Ω' x π $$ [$Hs $Hf] with %hle
      ipureintro
      obtain ⟨a', t', hx'⟩ := (hp.live_iff x).1 (wf.live_of_isSome (by simp [hx]))
      rw [← hπ.1 ho, Obligations.fuelOf_eq hx']
      exact hle a' t' hx'
    · exact BI.pure_intro fun _ h => (ho h).elim
  · exact BI.pure_intro fun h => (hx h).elim

/-- A stepped node is a node after the progress round of `i`. -/
theorem oblNode_unstep {Ω Ω' : Obligations} {tc : Nat} {Par : OblMap Parent} {i : ThreadId}
    (wf : ForestWf Ω tc Par) (hp : Obligations.CondProgress (Obligation.CondOwner i) Ω Ω')
    {x : OblId} {p : Parent} (hx : get? Par x = some p) :
    OForest.oblNodeStepped Ω i x p ⊢@{iProp B GF} OForest.oblNode Ω' x p := by
  cases p with
  | thread j =>
    iintro ⟨#He, ⟨%β, #Hb, %hβ⟩, Hp⟩
    isplitr
    · iexact He
    isplitr
    · iexists β
      iframe Hb
      ipureintro
      exact Ordinal.le_trans (hp.fuelOf_le x) hβ
    · iexact Hp
  | obl c =>
    have hoc := (wf.obl x c hx).1
    iintro ⟨#He, ⟨%β, #Hb, %hβ⟩, %π, %hπ, Hf⟩
    isplitr
    · iexact He
    isplitr
    · iexists β
      iframe Hb
      ipureintro
      exact Ordinal.le_trans (hp.fuelOf_le x) hβ
    · iexists π
      iframe Hf
      ipureintro
      by_cases ho : Ω.ownerOf x = some i
      · rw [hπ.1 ho]
        exact hp.fuelOf_lt (hoc.trans ho)
      · rw [hp.fuelOf_of_ne (fun h => ho (hoc.symm.trans h))]
        exact hπ.2 ho

/-! ## Owner changes of a subtree -/

/-- A node `x` during an owner change of the subtree `S`: a node of `S` has split off a unit,
keeping exactly the fuel of its parent; the other nodes are unchanged. -/
@[reducible] def oblNodeMoved (Ω : Obligations) (S : OblIds) (x : OblId)
    (p : Parent) : iProp B GF :=
  if decide (x ∈ S) then
    iprop(OSat.elem x ∗ (∃ β, OSat.bound x β ∗ ⌜Ω.fuelOf x ≤ β⌝) ∗
      ∃ c, ⌜p = .obl c⌝ ∗ OSat.fuel x (Ω.fuelOf c))
  else OForest.oblNode Ω x p

instance oblNodeMoved_hasRank (Ω : Obligations) (S : OblIds) (x : OblId) (p : Parent) :
    HasRank (oblNodeMoved Ω S x p : iProp B GF) Rank.zero := by
  unfold oblNodeMoved; split <;> infer_instance

/-- A node other than `k` before an owner change of `S`: in `S`, it splits a unit off its piece
and keeps exactly the fuel of its parent; outside `S`, it is unchanged. -/
theorem oblNode_cross_split {Ω : Obligations} {Par : OblMap Parent} {S : OblIds} {k : OblId}
    (hS : ∀ x, x ∈ S → x ≠ k → ∃ c, get? Par x = some (.obl c)) {x : OblId} {p : Parent}
    (hx : get? (delete Par k) x = some p) :
    OForest.oblNode Ω x p ⊢@{iProp B GF}
      |==> ((if decide (x ∈ S) then OSat.fuelPos x else emp) ∗
        OForest.oblNodeMoved Ω S x p) := by
  unfold OForest.oblNodeMoved
  by_cases hxS : x ∈ S
  · rw [ite_decide_pos hxS, ite_decide_pos hxS]
    have hkx : k ≠ x := fun e => by
      subst e
      simp [get?_delete_eq] at hx
    rw [get?_delete_ne hkx] at hx
    obtain ⟨c, hc⟩ := hS x hxS (fun e => hkx e.symm)
    rw [hx] at hc
    cases hc
    iintro ⟨#He, Hb, %π, %hπ, Hf⟩
    imod OSat.fuel_lt hπ $$ Hf with ⟨Hf, Hu⟩
    imodintro
    iframe Hu He Hb
    iexists c
    iframe Hf
    ipureintro
    rfl
  · rw [ite_decide_neg hxS, ite_decide_neg hxS]
    iintro H
    imodintro
    iframe H

/-- A moved node is a node after the owner change of the subtree of `k`. -/
theorem oblNode_cross_join {Ω Ω' : Obligations} {Par : OblMap Parent} {k : OblId}
    {t j : ThreadId} (hrel : ChownRel (Forest.subtree Par k) t j Ω Ω') {x : OblId} {p : Parent}
    (hx : get? (delete Par k) x = some p) :
    OForest.oblNodeMoved Ω (Forest.subtree Par k) x p ⊢@{iProp B GF} OForest.oblNode Ω' x p := by
  have hkx : k ≠ x := fun e => by
    subst e
    simp [get?_delete_eq] at hx
  rw [get?_delete_ne hkx] at hx
  unfold OForest.oblNodeMoved
  by_cases hxS : x ∈ Forest.subtree Par k
  · rw [ite_decide_pos hxS]
    have hcS : ∀ c, p = .obl c → c ∈ Forest.subtree Par k := by
      rintro c rfl
      rcases Forest.subtree_inv hxS with e | ⟨c', hc', hc'S⟩
      · exact (hkx e.symm).elim
      · rw [hx] at hc'
        cases hc'
        exact hc'S
    iintro ⟨#He, ⟨%β, #Hb, %hβ⟩, %c, %hc, Hf⟩
    isplitr
    · iexact He
    isplitr
    · iexists β
      iframe Hb
      ipureintro
      exact Ordinal.le_trans (Ordinal.le_of_lt (hrel.fuel_in hxS).2) hβ
    · subst hc
      iexists Ω.fuelOf c
      iframe Hf
      ipureintro
      exact (hrel.fuel_in (hcS c rfl)).2
  · rw [ite_decide_neg hxS]
    refine OForest.oblNode_mono (Ordinal.le_of_eq (hrel.fuel_out hxS)) fun c hc => ?_
    subst hc
    exact Ordinal.le_of_eq (hrel.fuel_out fun hcS => hxS (Forest.subtree_closed hx hcS))

/-- After the owner change of the subtree of `k`, the fuel of each of its nodes below an
obligation `c` is at least the fuel of `c` before the change. -/
theorem oblNodes_moved_pieces {Ω Ω' : Obligations} {Par : OblMap Parent} {k : OblId}
    {t j : ThreadId}
    (hrel : ChownRel (Forest.subtree Par k) t j Ω Ω') :
    osat Ω' ∗ ([∗map] x ↦ p ∈ delete Par k, OForest.oblNodeMoved Ω (Forest.subtree Par k) x p)
      ⊢@{iProp B GF} ⌜∀ x c, x ∈ Forest.subtree Par k → x ≠ k → get? Par x = some (.obl c) →
        Ω.fuelOf c ≤ Ω'.fuelOf x⌝ := by
  refine entails_pure_forall₂ fun x c => ?_
  by_cases hxS : x ∈ Forest.subtree Par k
  · by_cases hxk : x ≠ k
    · by_cases hx : get? Par x = some (.obl c)
      · refine (?_ : _ ⊢ ⌜Ω.fuelOf c ≤ Ω'.fuelOf x⌝).trans (BI.pure_mono fun h _ _ _ => h)
        have hx' : get? (delete Par k) x = some (.obl c) := by
          rw [get?_delete_ne (fun e => hxk e.symm)]
          exact hx
        iintro ⟨Hs, Hn⟩
        icases BigSepM.bigSepM_lookup hx' $$ Hn with Hx
        unfold OForest.oblNodeMoved
        rw [ite_decide_pos hxS]
        icases Hx with ⟨-, -, %c', %hc', Hf⟩
        cases hc'
        icases osat_fuel_le Ω' x _ $$ [$Hs $Hf] with %hle
        ipureintro
        obtain ⟨a, a', -, hx'', -⟩ := hrel.2 x hxS
        rw [Obligations.fuelOf_eq hx'']
        exact hle a' j hx''
      · exact BI.pure_intro fun _ _ h => (hx h).elim
    · exact BI.pure_intro fun _ h => (h (Classical.not_not.1 hxk)).elim
  · exact BI.pure_intro fun h => (hxS h).elim

/-- The fuel of a live obligation `k` of `osat Ω'` is above the fuel of its parent `q` in `Ω`,
which its piece bounds. -/
theorem oblPiece_lt_of_osat {Ω Ω' : Obligations} {k : OblId} {p : Parent} (hk : Ω'.Live k) :
    osat Ω' ∗ OForest.oblPiece Ω k p ⊢@{iProp B GF}
      ⌜∀ q, p = .obl q → Ω.fuelOf q < Ω'.fuelOf k⌝ := by
  cases p with
  | thread j =>
    exact BI.pure_intro fun q h => Parent.noConfusion h
  | obl q =>
    iintro ⟨Hs, %π, %hπ, Hf⟩
    icases osat_fuel_le Ω' k π $$ [$Hs $Hf] with %hle
    ipureintro
    rintro q' hq
    cases hq
    obtain ⟨a, t, hka⟩ := hk
    rw [Obligations.fuelOf_eq hka]
    exact Ordinal.lt_of_lt_of_le hπ (hle a t hka)

end OForest

end Lantana.Model

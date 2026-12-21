/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Algebra.BCred
public import Lantana.Model.Obligations.Witness
public import Lantana.Model.Obligations.ModelRel
public import Lantana.Model.Ghost.OSat
public import Lantana.Prelude.BigOp

/-! # The ghost state of witnesses

Every obligation has a witness with a persistent bound and credits, in the bounded-credit algebra
`BCred Fuel` (`Algebra/BCred.lean`) under a ghost name of its own, recorded in a persistent map of
names. Both are the cells of a copy `c : Component OWitR B` of the cells of the witnesses
(`Lantana/Model/Ghost/Cells.lean`), an argument of every definition: the model has two copies,
`ModelIn.wit` for the witnesses of obligations and `ModelIn.fairWit` for those of fairness. The
invariant `owit c W` holds, for every assigned witness with bound `b`, credits `α ≥ b`, so that
credits can be split off whenever a witness makes progress; for a discharged witness it holds the
persistent `OSat.discharged k`. The initial authority of the map of names gives `owit c ∅`
(`owit_init`). They have the rank zero. See `docs/model.md`, §8.

## Main statements
`OWit.names_alloc`, `OWit.cred_split`, `OWit.cred_spend`, `owit_alloc_witness_assigned`,
`owit_progress`, `owit_discharge`, `owit_init` -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals Ordinal

namespace OWit

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  (c : Component OWitR B)

/-- The ghost name of the credits of the witness of obligation `k` is `γ` (persistent). -/
def names (k : OblId) (γ : GName) : iProp B GF :=
  ghostMapElemAt (c.comp OWitR.names) .discard k γ

instance names_hasRank (k : OblId) (γ : GName) :
    HasRank (names c k γ : iProp B GF) Rank.zero := by
  unfold names; infer_instance

/-- The authoritative map of the names of the credits. -/
def namesAuth (Ns : OblMap GName) : iProp B GF :=
  ghostMapAuthAt (c.comp OWitR.names) (.own 1) Ns

instance namesAuth_hasRank (Ns : OblMap GName) :
    HasRank (namesAuth c Ns : iProp B GF) Rank.zero := by
  unfold namesAuth; infer_instance

/-- Ownership of the credits named `γ`. -/
def credOwn (γ : GName) (x : BCred Fuel) : iProp B GF :=
  ownNamed (Component.base.comp (c.comp OWitR.credits)) γ x

instance credOwn_hasRank (γ : GName) (x : BCred Fuel) :
    HasRank (credOwn c γ x : iProp B GF) Rank.zero :=
  HasRank.ownM_base _

/-- The witness bound of obligation `k` is `ℵ` (persistent). -/
def bound (k : OblId) (ℵ : Fuel) : iProp B GF :=
  iprop(∃ γ, names c k γ ∗ credOwn c γ (BCred.creditBound ℵ))

instance bound_hasRank (k : OblId) (ℵ : Fuel) :
    HasRank (bound c k ℵ : iProp B GF) Rank.zero := by
  unfold bound; infer_instance

/-- `a` credits of the witness of obligation `k`. -/
def cred (k : OblId) (a : Fuel) : iProp B GF :=
  iprop(∃ γ, names c k γ ∗ credOwn c γ (BCred.credit a))

instance cred_hasRank (k : OblId) (a : Fuel) : HasRank (cred c k a : iProp B GF) Rank.zero := by
  unfold cred; infer_instance

/-- A positive credit of the witness of `k`. Reducible, so that the proof mode sees the
existential. -/
abbrev credPos (k : OblId) : iProp B GF :=
  iprop(∃ a, ⌜0 < a⌝ ∗ cred c k a)

variable {c}

instance names_persistent (k : OblId) (γ : GName) : Persistent (names c k γ : iProp B GF) := by
  unfold names; infer_instance

instance credOwn_bound_persistent (γ : GName) (ℵ : Fuel) :
    Persistent (credOwn c γ (BCred.creditBound ℵ) : iProp B GF) := by
  unfold credOwn; infer_instance

instance bound_persistent (k : OblId) (ℵ : Fuel) : Persistent (bound c k ℵ : iProp B GF) := by
  unfold bound; infer_instance

/-! ### Ownership -/

theorem credOwn_op (γ : GName) (x y : BCred Fuel) :
    credOwn c γ (x • y) ⊣⊢@{iProp B GF} credOwn c γ x ∗ credOwn c γ y := by
  unfold credOwn; exact ownNamed_op

theorem credOwn_valid (γ : GName) (x : BCred Fuel) : credOwn c γ x ⊢@{iProp B GF} ⌜✓ x⌝ := by
  unfold credOwn; exact ownNamed_valid

theorem credOwn_mono {γ : GName} {x y : BCred Fuel} (h : y ≼ x) :
    credOwn c γ x ⊢@{iProp B GF} credOwn c γ y := by
  unfold credOwn; exact ownNamed_mono (IncOrd.inc_ord h)

theorem credOwn_update {γ : GName} {x y : BCred Fuel} (h : x ~~> y) :
    credOwn c γ x ⊢@{iProp B GF} |==> credOwn c γ y := by
  unfold credOwn; exact ownNamed_update h

theorem credOwn_updateP {γ : GName} {x : BCred Fuel} {P : BCred Fuel → Prop} (h : x ~~>: P) :
    credOwn c γ x ⊢@{iProp B GF} |==> ∃ y, ⌜P y⌝ ∗ credOwn c γ y := by
  unfold credOwn
  iintro H
  imod ownNamed_updateP h $$ H with ⟨%y, %hy, H⟩
  imodintro
  iexists y
  iframe H
  ipureintro
  exact hy

/-! ### Names -/

theorem names_agree (k : OblId) (γ₁ γ₂ : GName) :
    names c k γ₁ ∗ names c k γ₂ ⊢@{iProp B GF} ⌜γ₁ = γ₂⌝ :=
  ghostMapElemAt_agree

theorem names_lookup (Ns : OblMap GName) (k : OblId) (γ : GName) :
    namesAuth c Ns ∗ names c k γ ⊢@{iProp B GF} ⌜get? Ns k = some γ⌝ := by
  unfold namesAuth names
  exact ghostMapAt_lookup

theorem names_insert {Ns : OblMap GName} {k : OblId} (hk : get? Ns k = none) (γ : GName) :
    namesAuth c Ns ⊢@{iProp B GF} |==> (namesAuth c (insert Ns k γ) ∗ names c k γ) := by
  unfold namesAuth names
  iintro Ha
  iapply ghostMapAt_insert_persist k γ hk $$ Ha

theorem names_alloc {Ns : OblMap GName} {k : OblId} (hk : get? Ns k = none) (a : Fuel) :
    namesAuth c Ns ⊢@{iProp B GF}
      |==> ∃ γ, namesAuth c (insert Ns k γ) ∗ bound c k a ∗ cred c k a := by
  iintro Ha
  imod ownNamed_alloc (c := Component.base.comp (c.comp OWitR.credits))
    (f := fun _ => BCred.creditBound a • BCred.credit a)
    (fun _ => BCred.creditBound_credit_valid_eq a) with ⟨%γ, H⟩
  imod names_insert hk γ $$ Ha with ⟨Ha, #Hn⟩
  icases ownNamed_op $$ H with ⟨Hb, Hc⟩
  imodintro
  iexists γ
  iframe Ha
  unfold bound cred credOwn
  isplitl [Hb]
  · iexists γ
    iframe Hn
    iexact Hb
  · iexists γ
    iframe Hn
    iexact Hc

/-! ### Credits -/

private theorem cred_combine (k : OblId) (x y : BCred Fuel) :
    (∃ γ, names c k γ ∗ credOwn c γ x) ∗ (∃ γ, names c k γ ∗ credOwn c γ y) ⊢@{iProp B GF}
      ∃ γ, names c k γ ∗ credOwn c γ (x • y) := by
  iintro ⟨⟨%γ₁, #Hn₁, H₁⟩, ⟨%γ₂, #Hn₂, H₂⟩⟩
  icases names_agree k γ₁ γ₂ $$ [$Hn₁ $Hn₂] with %h
  subst h
  iexists γ₁
  iframe Hn₁
  iapply (credOwn_op _ x y).mpr
  isplitl [H₁]
  · iexact H₁
  · iexact H₂

private theorem cred_split' (k : OblId) (x y : BCred Fuel) :
    (∃ γ, names c k γ ∗ credOwn c γ (x • y)) ⊢@{iProp B GF}
      (∃ γ, names c k γ ∗ credOwn c γ x) ∗ (∃ γ, names c k γ ∗ credOwn c γ y) := by
  iintro ⟨%γ, #Hn, H⟩
  icases credOwn_op _ x y $$ H with ⟨H₁, H₂⟩
  isplitl [H₁]
  · iexists γ
    iframe Hn
    iexact H₁
  · iexists γ
    iframe Hn
    iexact H₂

private theorem cred_update' {k : OblId} {x y : BCred Fuel} (h : x ~~> y) :
    (∃ γ, names c k γ ∗ credOwn c γ x) ⊢@{iProp B GF} |==> ∃ γ, names c k γ ∗ credOwn c γ y := by
  iintro ⟨%γ, #Hn, H⟩
  imod credOwn_update h $$ H with H
  imodintro
  iexists γ
  iframe Hn
  iexact H

theorem cred_mono {k : OblId} {a₀ a₁ : Fuel} (h : a₀ ≤ a₁) :
    cred c k a₁ ⊢@{iProp B GF} |==> cred c k a₀ :=
  cred_update' (BCred.credit_update h)

theorem cred_split (k : OblId) (a₀ a₁ : Fuel) :
    cred c k (a₀ +ₕ a₁) ⊣⊢@{iProp B GF} cred c k a₀ ∗ cred c k a₁ :=
  ⟨cred_split' k (BCred.credit a₀) (BCred.credit a₁),
    cred_combine k (BCred.credit a₀) (BCred.credit a₁)⟩

theorem cred_mono_split {k : OblId} {a₀ a₁ a₂ : Fuel} (h : a₀ +ₕ a₁ ≤ a₂) :
    cred c k a₂ ⊢@{iProp B GF} |==> (cred c k a₀ ∗ cred c k a₁) :=
  (cred_mono h).trans (BIUpdate.mono (cred_split k a₀ a₁).mp)

theorem cred_lt {k : OblId} {a₀ a₁ : Fuel} (h : a₀ < a₁) :
    cred c k a₁ ⊢@{iProp B GF} |==> (cred c k a₀ ∗ credPos c k) := by
  obtain ⟨c, hc, hle⟩ := Ordinal.lt_exists_left.mpr h
  iintro H
  imod cred_mono_split hle $$ H with ⟨H₀, Hc⟩
  imodintro
  iframe H₀
  iexists c
  iframe Hc
  ipureintro
  exact hc

instance cred_intoSep (k : OblId) (a₀ a₁ : Fuel) :
    IntoSep (cred c k (a₀ +ₕ a₁) : iProp B GF) (cred c k a₀) (cred c k a₁) where
  into_sep := (cred_split k a₀ a₁).mp

instance cred_fromSep (k : OblId) (a₀ a₁ : Fuel) :
    FromSep (cred c k (a₀ +ₕ a₁) : iProp B GF) (cred c k a₀) (cred c k a₁) where
  from_sep := (cred_split k a₀ a₁).mpr

theorem cred_zero (k : OblId) (a : Fuel) : cred c k a ⊢@{iProp B GF} cred c k a ∗ cred c k 0 := by
  have h := (cred_split (c := c) (B := B) (GF := GF) k a 0).mp
  rwa [Ordinal.nadd_zero] at h

/-! ### Bounds -/

theorem bound_mono {k : OblId} {a₀ a₁ : Fuel} (h : a₀ ≤ a₁) :
    bound c k a₀ ⊢@{iProp B GF} bound c k a₁ := by
  unfold bound
  iintro ⟨%γ, #Hn, H⟩
  iexists γ
  iframe Hn
  iapply credOwn_mono (BCred.creditBound_inc h) $$ H

theorem cred_le_bound (k : OblId) (a₀ a₁ : Fuel) :
    bound c k a₀ ∗ cred c k a₁ ⊢@{iProp B GF} ⌜a₁ ≤ a₀⌝ := by
  unfold bound cred
  iintro H
  icases cred_combine k (BCred.creditBound a₀) (BCred.credit a₁) $$ H with ⟨%γ, -, H⟩
  icases credOwn_valid _ _ $$ H with %hv
  ipureintro
  exact BCred.creditBound_credit_valid_iff.mp hv

theorem cred_spend (k : OblId) (a₀ a₁ : Fuel) :
    bound c k a₀ ∗ cred c k a₁ ⊢@{iProp B GF} |==> ∃ a₂, ⌜a₁ +ₕ a₂ ≤ a₀⌝ ∗ bound c k a₂ := by
  unfold bound cred
  iintro H
  icases cred_combine k (BCred.creditBound a₀) (BCred.credit a₁) $$ H with ⟨%γ, #Hn, H⟩
  imod credOwn_updateP (BCred.credit_spend a₀ a₁) $$ H with ⟨%y, %⟨a₂, rfl, hle⟩, H⟩
  imodintro
  iexists a₂
  isplitr
  · ipureintro
    exact hle
  · iexists γ
    iframe Hn
    iexact H

theorem cred_spend_of_pos {k : OblId} {a₀ a₁ : Fuel} (h : 0 < a₁) :
    bound c k a₀ ∗ cred c k a₁ ⊢@{iProp B GF} |==> ∃ a₂, ⌜a₂ < a₀⌝ ∗ bound c k a₂ := by
  iintro H
  imod cred_spend k a₀ a₁ $$ H with ⟨%a₂, %hle, Hb⟩
  imodintro
  iexists a₂
  iframe Hb
  ipureintro
  refine Ordinal.lt_of_lt_of_le ?_ hle
  rw [Ordinal.nadd_comm]
  exact Ordinal.lt_nadd_of_pos_right a₂ h

section Witness
variable {Idx : Type} [ModelIn Idx B]

variable (c) in
/-- The content of the invariant for one witness. -/
@[reducible] def witInv (k : OblId) : Witness → iProp B GF
  | .assigned b => iprop(∃ α, ⌜b ≤ α⌝ ∗ cred c k α)
  | .discharged => OSat.discharged k

instance witInv_hasRank (k : OblId) (w : Witness) :
    HasRank (witInv c k w : iProp B GF) Rank.zero := by
  cases w <;> infer_instance

variable (c) in
/-- A positive credit of an assigned witness (what a progress round yields). -/
@[reducible] def witCredit (k : OblId) : Witness → iProp B GF
  | .assigned _ => credPos c k
  | .discharged => OSat.discharged k

variable (c) in
/-- Zero credits of an assigned witness. -/
@[reducible] def witCreditZero (k : OblId) : Witness → iProp B GF
  | .assigned _ => cred c k 0
  | .discharged => OSat.discharged k

end Witness

end OWit

/-! ## The invariant `owit` -/

section Owit

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B] (c : Component OWitR B)

/-- The invariant of the ghost state of witnesses: the map of names has the domain of `W`, every
assigned witness has credits above its bound, and every discharged witness is a discharged
obligation. -/
def owit (W : Witnesses) : iProp B GF :=
  iprop(∃ Ns : OblMap GName, ⌜∀ k, (get? W k).isSome ↔ (get? Ns k).isSome⌝ ∗
    OWit.namesAuth c Ns ∗ [∗map] k ↦ w ∈ W, OWit.witInv c k w)

instance owit_hasRank (W : Witnesses) : HasRank (owit c W : iProp B GF) Rank.zero := by
  unfold owit; infer_instance

variable {c}

/-! ### Allocation of witnesses -/

theorem owit_alloc_witness_assigned {W : Witnesses} {k : OblId} (hk : get? W k = none)
    (a : Fuel) :
    owit c W ⊢@{iProp B GF} |==> (owit c (insert W k (.assigned a)) ∗ OWit.bound c k a) := by
  unfold owit
  iintro ⟨%Ns, %hdom, HN, HM⟩
  have hNs : get? Ns k = none := by
    have := hdom k
    rw [hk] at this
    simpa using this.symm
  imod OWit.names_alloc hNs a $$ HN with ⟨%γ, HN, #Hb, Hc⟩
  imodintro
  iframe Hb
  iexists insert Ns k γ
  iframe HN
  isplitr
  · ipureintro
    intro k'
    by_cases hkk : k = k'
    · subst hkk
      simp [get?_insert_eq rfl]
    · rw [get?_insert_ne hkk, get?_insert_ne hkk]
      exact hdom k'
  · iapply (BigSepM.bigSepM_insert hk).mpr
    iframe HM
    iexists a
    iframe Hc
    ipureintro
    exact Ordinal.le_rfl

theorem owit_alloc_witness_discharged {W : Witnesses} {k : OblId} (hk : get? W k = none)
    (a : Fuel) :
    owit c W ∗ OSat.discharged k ⊢@{iProp B GF}
      |==> (owit c (insert W k .discharged) ∗ OWit.bound c k a) := by
  unfold owit
  iintro ⟨⟨%Ns, %hdom, HN, HM⟩, #Hd⟩
  have hNs : get? Ns k = none := by
    have := hdom k
    rw [hk] at this
    simpa using this.symm
  imod OWit.names_alloc hNs a $$ HN with ⟨%γ, HN, #Hb, -⟩
  imodintro
  iframe Hb
  iexists insert Ns k γ
  iframe HN
  isplitr
  · ipureintro
    intro k'
    by_cases hkk : k = k'
    · subst hkk
      simp [get?_insert_eq rfl]
    · rw [get?_insert_ne hkk, get?_insert_ne hkk]
      exact hdom k'
  · iapply (BigSepM.bigSepM_insert hk).mpr
    iframe HM
    iexact Hd

/-! ### Rounds -/

theorem owit_mono {W₁ W₂ : Witnesses} (h : Witnesses.Mono W₁ W₂) :
    owit c W₁ ⊢@{iProp B GF} owit c W₂ := by
  unfold owit
  iintro ⟨%Ns, %hdom, HN, HM⟩
  iexists Ns
  iframe HN
  isplitr
  · ipureintro
    intro k
    rw [← h.isSome_iff k]
    exact hdom k
  · have hpt : ∀ k w₁ w₂, Witness.NoDischargeLe w₁ w₂ →
        (OWit.witInv c k w₁ : iProp B GF) ⊢ OWit.witInv c k w₂ := by
      intro k w₁ w₂ hw
      cases w₁ <;> cases w₂ <;> simp only [Witness.NoDischargeLe] at hw
      · iintro ⟨%α, %hα, Hc⟩
        iexists α
        iframe Hc
        ipureintro
        exact Ordinal.le_trans hw hα
      · exact .rfl
    iapply bigSepM_mapForall2 h hpt $$ HM

theorem owit_progress {W₁ W₂ : Witnesses}
    (h : Witnesses.CondProgress Witness.CondAssigned W₁ W₂) :
    owit c W₁ ⊢@{iProp B GF} |==> (owit c W₂ ∗ [∗map] k ↦ w ∈ W₁, OWit.witCredit c k w) := by
  unfold owit
  have hR : MapForall2 (fun k w₁ w₂ =>
      ((Witness.CondAssigned k w₁ ∧ Witness.Step w₁ w₂) ∨
        (¬Witness.CondAssigned k w₁ ∧ w₁ = w₂)) ∧ Witness.Keep w₁ w₂) W₁ W₂ :=
    h.1.and h.2
  have hpt : ∀ k w₁ w₂, (((Witness.CondAssigned k w₁ ∧ Witness.Step w₁ w₂) ∨
        (¬Witness.CondAssigned k w₁ ∧ w₁ = w₂)) ∧ Witness.Keep w₁ w₂) →
      (OWit.witInv c k w₁ : iProp B GF) ⊢
        |==> (OWit.witInv c k w₂ ∗ OWit.witCredit c k w₁) := by
    intro k w₁ w₂ ⟨hw, hkeep⟩
    rcases hw with ⟨hC, hs | hs⟩ | ⟨hC, rfl⟩
    · cases w₁ with
      | discharged => exact hC.elim
      | assigned b₁ =>
        cases w₂ with
        | discharged => exact hs.elim
        | assigned b₂ =>
          change b₂ < b₁ at hs
          iintro ⟨%α, %hα, Hc⟩
          obtain ⟨c, hc, hle⟩ := Ordinal.lt_exists_left.mpr (Ordinal.lt_of_lt_of_le hs hα)
          imod OWit.cred_mono_split hle $$ Hc with ⟨Hα, Hc⟩
          imodintro
          isplitl [Hα]
          · iexists b₂
            iframe Hα
            ipureintro
            exact Ordinal.le_rfl
          · iexists c
            iframe Hc
            ipureintro
            exact hc
    · exact (by cases w₁ <;> cases w₂ <;> first | exact hs.elim | exact hkeep.elim : False).elim
    · cases w₁ with
      | assigned b => exact (hC trivial).elim
      | discharged =>
        iintro #Hd
        imodintro
        iframe Hd
  iintro ⟨%Ns, %hdom, HN, HM⟩
  imod bigSepM_mapForall2_bupd hR hpt $$ HM with ⟨HM, HC⟩
  imodintro
  iframe HC
  iexists Ns
  iframe HN HM
  ipureintro
  intro k
  rw [← h.1.isSome_iff k]
  exact hdom k

theorem owit_progress_any {C : OblId → Witness → Prop} {W₁ W₂ : Witnesses}
    (h : Witnesses.CondProgress C W₁ W₂) : owit c W₁ ⊢@{iProp B GF} owit c W₂ :=
  owit_mono (Witnesses.condProgress_mono h)

theorem owit_discharge {W : Witnesses} {k : OblId} {a : Fuel} (hk : get? W k = some (.assigned a)) :
    owit c W ∗ OSat.discharged k ⊢@{iProp B GF} owit c (insert W k .discharged) := by
  unfold owit
  iintro ⟨⟨%Ns, %hdom, HN, HM⟩, #Hd⟩
  iexists Ns
  iframe HN
  isplitr
  · ipureintro
    intro k'
    by_cases hkk : k = k'
    · subst hkk
      rw [get?_insert_eq rfl]
      have := hdom k
      rw [hk] at this
      simpa using this
    · rw [get?_insert_ne hkk]
      exact hdom k'
  · icases (BigSepM.bigSepM_delete hk).1 $$ HM with ⟨-, HM⟩
    iapply BigSepM.bigSepM_insert_delete.2
    iframe HM
    iexact Hd

theorem owit_get_credit_zero (W : Witnesses) :
    owit c W ⊢@{iProp B GF} owit c W ∗ [∗map] k ↦ w ∈ W, OWit.witCreditZero c k w := by
  unfold owit
  iintro ⟨%Ns, %hdom, HN, HM⟩
  have hsplit : ([∗map] k ↦ w ∈ W, (OWit.witInv c k w : iProp B GF)) ⊢
      [∗map] k ↦ w ∈ W, iprop(OWit.witInv c k w ∗ OWit.witCreditZero c k w) := by
    refine BigSepM.bigSepM_mono fun {k w} _ => ?_
    cases w with
    | assigned b =>
      iintro ⟨%α, %hα, Hc⟩
      icases OWit.cred_zero k α $$ Hc with ⟨Hc, H0⟩
      iframe H0
      iexists α
      iframe Hc
      ipureintro
      exact hα
    | discharged =>
      iintro #Hd
      iframe Hd
  icases hsplit $$ HM with HM
  icases (BiEntails.of_eq BigSepM.bigSepM_sep_eq).1 $$ HM with ⟨HM, HZ⟩
  iframe HZ
  iexists Ns
  iframe HN HM
  ipureintro
  exact hdom

/-! ### The initial state -/

/-- The whole authority of the empty map of names, which the initial element of the model gives
(`ownBaseIn_modelInit`), is the invariant of no witness. -/
theorem owit_init : OWit.namesAuth c ∅ ⊢@{iProp B GF} owit c ∅ := by
  unfold owit
  iintro HN
  iexists ∅
  iframe HN
  isplitr
  · ipureintro
    intro k
    simp [get?_empty]
  · iapply BigSepM.bigSepM_empty.mpr
    iempintro

end Owit

end Lantana.Model

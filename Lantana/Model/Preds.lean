/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Algebra.Measure
public import Lantana.Model.Ghost.OFair
public import Lantana.Prelude.BigOp
public import Lantana.Prelude.Qp

/-! # The predicates of obligations and witnesses

The predicates of obligations and witnesses that the program logic shows to the user, and their
pure and ghost rules, but those of the forest: the fuel encoding `modelFuel`, in which each unit
of user fuel carries an extra `▽`; the assignment of an obligation, of which the user holds half
and the children predicates the two other quarters (`OPreds.oblShare`); fuel, the bound, credits
and layer of the witness of an obligation, whose cells are those of the copy `ModelIn.wit`; the
layers below which a new obligation may hang (`OPreds.parLe`, `OPreds.parBelow`); the content of
an invariant over an obligation (`OPreds.oblVariant`); and the induction packages of a witness
(`OPreds.witFuels`) and of a fairness witness (`OFair.fuels`). They have the rank zero, but the
content of an invariant, which has the rank of its bodies. The invariants over obligations are in
`Lantana/Model/Inv.lean`. See `docs/model.md`, §3.

## Main statements
`OPreds.oblFuel_add`, `OPreds.oblAssigned_shares`, `OPreds.collectFuels_decr`,
`OPreds.witFuels_decr`, `OFair.fuels_decr` -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals Ordinal
open scoped Lantana.Measure

/-! ## The fuel encoding -/

/-- The model fuel of a user fuel `μ` at layer `ℓ`: each unit carries an extra `▽`. -/
def modelFuel (ℓ : Layer) (μ : Measure) : Fuel := Measure.rep ℓ ((1 + ▽) * μ)

theorem modelFuel_add (ℓ : Layer) (μ₁ μ₂ : Measure) :
    modelFuel ℓ (μ₁ + μ₂) = modelFuel ℓ μ₁ +ₕ modelFuel ℓ μ₂ := by
  unfold modelFuel
  rw [Measure.rep_mul, Measure.rep_mul, Measure.rep_mul, Measure.rep_add ℓ μ₁ μ₂, jmul_nadd]

theorem modelFuel_mono {ℓ₁ ℓ₂ : Layer} {μ₁ μ₂ : Measure} (hℓ : ℓ₁ ≤ ℓ₂)
    (h : Measure.rep ℓ₁ μ₁ ≤ Measure.rep ℓ₂ μ₂) :
    modelFuel ℓ₁ μ₁ ≤ modelFuel ℓ₂ μ₂ := by
  unfold modelFuel
  rw [Measure.rep_mul, Measure.rep_mul]
  exact jmul_le_jmul (Measure.rep_layer_le hℓ _) h

theorem modelFuel_one (ℓ : Layer) : modelFuel ℓ 1 = 1 +ₕ Measure.rep ℓ ▽ := by
  unfold modelFuel
  rw [Measure.rep_mul, Measure.rep_ofNat, jmul_one, Measure.rep_add, Measure.rep_ofNat]

theorem modelFuel_le_extend {ℓ₁ ℓ₂ : Layer} (h : ℓ₁ < ℓ₂) (μ : Measure) :
    modelFuel ℓ₁ μ ≤ modelFuel ℓ₂ 1 := by
  rw [modelFuel_one]
  refine Ordinal.le_trans (le_fairMeasureUb _)
    (Ordinal.le_trans (Measure.fairMeasureUb_rep_le_rep_extend h _) ?_)
  exact le_nadd_self _ _

theorem modelFuel_mul_extend (ℓ : Layer) (μ : Measure) :
    modelFuel ℓ (μ * ▽) = modelFuel ℓ μ ×ⱼ Measure.rep ℓ ▽ := by
  unfold modelFuel
  rw [Measure.rep_mul, Measure.rep_mul, Measure.rep_mul, jmul_assoc]

namespace OPreds

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B]

/-! ## Definitions -/

/-- A fraction `q` of the assignment of `k`, as the user sees it: half of the ghost fraction
(the two other quarters are the shares of the children predicates). -/
def oblAssigned (k : OblId) (q : Qp) : iProp B GF :=
  iprop(OSat.elem k ∗ OSat.assigned k q.half)

instance oblAssigned_hasRank (k : OblId) (q : Qp) :
    HasRank (oblAssigned k q : iProp B GF) Rank.zero := by
  unfold oblAssigned; infer_instance

/-- The obligation `k` is discharged, as the user sees it (persistent). -/
def oblDischarged (k : OblId) : iProp B GF :=
  iprop(OSat.elem k ∗ OSat.discharged k)

instance oblDischarged_hasRank (k : OblId) :
    HasRank (oblDischarged k : iProp B GF) Rank.zero := by
  unfold oblDischarged; infer_instance

/-- Fuel of `k` as a model fuel. -/
def oblFuelVal (k : OblId) (α : Fuel) : iProp B GF :=
  iprop(OSat.elem k ∗ OSat.fuel k α)

instance oblFuelVal_hasRank (k : OblId) (α : Fuel) :
    HasRank (oblFuelVal k α : iProp B GF) Rank.zero := by
  unfold oblFuelVal; infer_instance

/-- Fuel `μ` of `k` at layer `ℓ`, as the user sees it: the model fuel `modelFuel ℓ μ`, in which
each unit of `μ` carries an extra `▽`. -/
def oblFuel (k : OblId) (ℓ : Layer) (μ : Measure) : iProp B GF :=
  oblFuelVal k (modelFuel ℓ μ)

instance oblFuel_hasRank (k : OblId) (ℓ : Layer) (μ : Measure) :
    HasRank (oblFuel k ℓ μ : iProp B GF) Rank.zero := by
  unfold oblFuel; infer_instance

/-- The children-share of the assignment of `k` (a quarter). -/
def oblShare (k : OblId) : iProp B GF :=
  iprop(OSat.elem k ∗ OSat.assigned k (Qp.half (Qp.half 1)))

instance oblShare_hasRank (k : OblId) : HasRank (oblShare k : iProp B GF) Rank.zero := by
  unfold oblShare; infer_instance

/-- The bound of the witness of `k` is the model fuel `α` (persistent). -/
def witBoundVal (k : OblId) (α : Fuel) : iProp B GF :=
  iprop(OSat.elem k ∗ OWit.bound ModelIn.wit k α)

instance witBoundVal_hasRank (k : OblId) (α : Fuel) :
    HasRank (witBoundVal k α : iProp B GF) Rank.zero := by
  unfold witBoundVal; infer_instance

/-- `a` credits of the witness of `k`, as model fuel. -/
def witCred (k : OblId) (a : Fuel) : iProp B GF :=
  iprop(OSat.elem k ∗ OWit.cred ModelIn.wit k a)

instance witCred_hasRank (k : OblId) (a : Fuel) :
    HasRank (witCred k a : iProp B GF) Rank.zero := by
  unfold witCred; infer_instance

/-- The witness of `k` is at layer `ℓ`: its bound and its fuel bound are measures at `ℓ`. -/
def witLayer (k : OblId) (ℓ : Layer) : iProp B GF :=
  iprop((∃ μ : Measure, witBoundVal k (fairMeasureUb (Measure.rep ℓ μ))) ∗
    ∃ μ : Measure, OSat.bound k (Measure.rep ℓ μ))

instance witLayer_hasRank (k : OblId) (ℓ : Layer) :
    HasRank (witLayer k ℓ : iProp B GF) Rank.zero := by
  unfold witLayer; infer_instance

/-- Fuels of other obligations scaled by `α`. -/
def collectFuels (α : Fuel) (F : OblMap (Layer × Measure)) : iProp B GF :=
  iprop([∗map] s ↦ lm ∈ F, oblFuelVal s (modelFuel lm.1 lm.2 ×ⱼ α))

instance collectFuels_hasRank (α : Fuel) (F : OblMap (Layer × Measure)) :
    HasRank (collectFuels α F : iProp B GF) Rank.zero := by
  unfold collectFuels; infer_instance

/-- The witness-induction package. -/
def witFuels (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure)) : iProp B GF :=
  iprop(∃ μ : Measure, ⌜α ≤ fairMeasureUb (Measure.rep ℓ μ)⌝ ∗ witBoundVal k α ∗
    collectFuels α F ∗ ∃ μ : Measure, OSat.bound k (Measure.rep ℓ μ))

instance witFuels_hasRank (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure)) :
    HasRank (witFuels k ℓ α F : iProp B GF) Rank.zero := by
  unfold witFuels; infer_instance

/-- The content of an invariant over the obligation `k`, as the user sees it: `P` while `k` is
assigned, with half of the user's assignment, and `R` once it is discharged. -/
def oblVariant (k : OblId) (P R : iProp B GF) : iProp B GF :=
  iprop((oblAssigned k (Qp.half 1) ∗ P) ∨ (oblDischarged k ∗ R))

/-- The content has the larger rank of its two bodies. -/
instance oblVariant_hasRank (k : OblId) (P R : iProp B GF) {r₁ r₂ t : Ordinal.{2}}
    [HasRank P r₁] [HasRank R r₂] [RankEq (max r₁ r₂) t] :
    HasRank (oblVariant k P R) t := by
  unfold oblVariant; infer_instance

/-- A new obligation at layer `ℓ` may be created below `p`: below a thread always, below an
obligation if its witness is at a layer up to `ℓ`. -/
@[reducible] def parLe : Parent → Layer → iProp B GF
  | .thread _, _ => iprop(True)
  | .obl q, ℓ => iprop(∃ ℓq : Layer, ⌜ℓq ≤ ℓ⌝ ∗ witLayer q ℓq)

instance parLe_hasRank (p : Parent) (ℓ : Layer) : HasRank (parLe p ℓ : iProp B GF) Rank.zero := by
  cases p <;> infer_instance

/-- One unit of fuel at layer `ℓ` is enough to hang below `p`: below a thread always, below an
obligation if its witness is at a layer below `ℓ`. -/
@[reducible] def parBelow : Parent → Layer → iProp B GF
  | .thread _, _ => iprop(True)
  | .obl q, ℓ => iprop(∃ ℓq : Layer, ⌜ℓq < ℓ⌝ ∗ witLayer q ℓq)

instance parBelow_hasRank (p : Parent) (ℓ : Layer) :
    HasRank (parBelow p ℓ : iProp B GF) Rank.zero := by
  cases p <;> infer_instance

/-! ## Instances -/

instance oblDischarged_persistent (k : OblId) : Persistent (oblDischarged k : iProp B GF) := by
  unfold oblDischarged; infer_instance

instance witBoundVal_persistent (k : OblId) (α : Fuel) :
    Persistent (witBoundVal k α : iProp B GF) := by
  unfold witBoundVal; infer_instance

instance witLayer_persistent (k : OblId) (ℓ : Layer) : Persistent (witLayer k ℓ : iProp B GF) := by
  unfold witLayer; infer_instance

instance collectFuels_empty_persistent (α : Fuel) :
    Persistent (collectFuels α ∅ : iProp B GF) := by
  unfold collectFuels
  rw [BigSepM.bigSepM_empty.to_eq]
  infer_instance

instance witFuels_empty_persistent (k : OblId) (ℓ : Layer) (α : Fuel) :
    Persistent (witFuels k ℓ α ∅ : iProp B GF) := by
  unfold witFuels; infer_instance

instance oblAssigned_fractional (k : OblId) : Fractional (oblAssigned k : Qp → iProp B GF) where
  fractional p q := by
    unfold oblAssigned
    rw [Qp.half_add, ((OSat.assigned_fractional k).fractional p.half q.half).to_eq]
    constructor
    · iintro ⟨#He, Hp, Hq⟩
      isplitl [Hp]
      · iframe Hp
        iexact He
      · iframe Hq
        iexact He
    · iintro ⟨⟨#He, Hp⟩, ⟨-, Hq⟩⟩
      iframe Hp Hq
      iexact He

instance oblAssigned_asFractional (k : OblId) (q : Qp) {ioΦ ioq : InOut} :
    AsFractional (oblAssigned k q : iProp B GF) ioΦ (oblAssigned k) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := oblAssigned_fractional k

/-! ## Pure and ghost rules -/

theorem oblAssigned_discharged_false (k : OblId) (q : Qp) :
    oblAssigned k q ⊢@{iProp B GF} oblDischarged k -∗ False := by
  unfold oblAssigned oblDischarged
  iintro ⟨-, Ha⟩ ⟨-, Hd⟩
  iapply OSat.assigned_discharged_false k q.half $$ [$Ha $Hd]

/-- The whole assignment of `k` is the user's half and the two shares of the children
predicates. -/
theorem oblAssigned_shares (k : OblId) :
    OSat.elem k ∗ OSat.assigned k 1 ⊣⊢@{iProp B GF} oblAssigned k 1 ∗ oblShare k ∗ oblShare k := by
  have e : (OSat.assigned k 1 : iProp B GF) =
      OSat.assigned k (Qp.half 1 + (Qp.half (Qp.half 1) + Qp.half (Qp.half 1))) := by
    rw [Qp.half_add_half, Qp.half_add_half]
  unfold oblAssigned oblShare
  rw [e, ((OSat.assigned_fractional k).fractional (Qp.half 1) _).to_eq,
    ((OSat.assigned_fractional k).fractional (Qp.half (Qp.half 1)) _).to_eq]
  constructor
  · iintro ⟨#He, Ha, Hb, Hc⟩
    isplitl [Ha]
    · iframe Ha
      iexact He
    isplitl [Hb]
    · iframe Hb
      iexact He
    · iframe Hc
      iexact He
  · iintro ⟨⟨#He, Ha⟩, ⟨-, Hb⟩, ⟨-, Hc⟩⟩
    iframe Ha Hb Hc
    iexact He

theorem oblShare_discharged_false (k : OblId) :
    oblShare k ∗ oblDischarged k ⊢@{iProp B GF} False := by
  unfold oblShare oblDischarged
  iintro ⟨⟨-, Ha⟩, ⟨-, Hd⟩⟩
  iapply OSat.assigned_discharged_false k _ $$ [$Ha $Hd]

theorem oblFuel_mono (k : OblId) {ℓ₁ ℓ₂ : Layer} {μ₁ μ₂ : Measure}
    (hℓ : ℓ₁ ≤ ℓ₂)
    (h : Measure.rep ℓ₁ μ₁ ≤ Measure.rep ℓ₂ μ₂) :
    oblFuel k ℓ₂ μ₂ ⊢@{iProp B GF} |==> oblFuel k ℓ₁ μ₁ := by
  unfold oblFuel oblFuelVal
  iintro ⟨#He, Hf⟩
  imod OSat.fuel_mono (modelFuel_mono hℓ h) $$ Hf with Hf
  imodintro
  iframe Hf
  iexact He

theorem oblFuel_add (k : OblId) (ℓ : Layer) (μ₁ μ₂ : Measure) :
    oblFuel k ℓ (μ₁ + μ₂) ⊣⊢@{iProp B GF} oblFuel k ℓ μ₁ ∗ oblFuel k ℓ μ₂ := by
  unfold oblFuel oblFuelVal
  rw [modelFuel_add, (OSat.fuel_split k _ _).to_eq]
  constructor
  · iintro ⟨#He, H₁, H₂⟩
    isplitl [H₁]
    · iframe H₁
      iexact He
    · iframe H₂
      iexact He
  · iintro ⟨⟨#He, H₁⟩, ⟨-, H₂⟩⟩
    iframe H₁ H₂
    iexact He

theorem oblFuel_extend (k : OblId) {ℓ₁ ℓ₂ : Layer} (h : ℓ₁ < ℓ₂) (μ : Measure) :
    oblFuel k ℓ₂ 1 ⊢@{iProp B GF} |==> oblFuel k ℓ₁ μ := by
  unfold oblFuel oblFuelVal
  iintro ⟨#He, Hf⟩
  imod OSat.fuel_mono (modelFuel_le_extend h μ) $$ Hf with Hf
  imodintro
  iframe Hf
  iexact He

theorem oblFuel_eq_of_rep (k : OblId) (ℓ : Layer) {μ₁ μ₂ : Measure}
    (h : Measure.rep ℓ μ₁ = Measure.rep ℓ μ₂) :
    oblFuel k ℓ μ₁ ⊣⊢@{iProp B GF} oblFuel k ℓ μ₂ := by
  unfold oblFuel modelFuel
  rw [Measure.rep_mul, Measure.rep_mul, h]
  exact .rfl

theorem oblFuel_pos (k : OblId) :
    (∃ ℓ, oblFuel k ℓ 1) ⊢@{iProp B GF} OSat.fuelPos k := by
  unfold oblFuel oblFuelVal
  iintro ⟨%ℓ, -, Hf⟩
  iexists modelFuel ℓ 1
  iframe Hf
  ipureintro
  rw [modelFuel_one, nadd_comm]
  exact Ordinal.lt_of_lt_of_le zero_lt_one (le_nadd_self _ _)

theorem witCred_mono (k : OblId) {a₀ a₁ : Fuel} (h : a₀ ≤ a₁) :
    witCred k a₁ ⊢@{iProp B GF} |==> witCred k a₀ := by
  unfold witCred
  iintro ⟨#He, Hc⟩
  imod OWit.cred_mono h $$ Hc with Hc
  imodintro
  iframe Hc
  iexact He

theorem witCred_split (k : OblId) (a₀ a₁ : Fuel) :
    witCred k (a₀ +ₕ a₁) ⊣⊢@{iProp B GF} witCred k a₀ ∗ witCred k a₁ := by
  unfold witCred
  rw [(OWit.cred_split k a₀ a₁).to_eq]
  constructor
  · iintro ⟨#He, H₁, H₂⟩
    isplitl [H₁]
    · iframe H₁
      iexact He
    · iframe H₂
      iexact He
  · iintro ⟨⟨#He, H₁⟩, ⟨-, H₂⟩⟩
    iframe H₁ H₂
    iexact He

theorem witLayer_bound (k : OblId) (ℓ : Layer) :
    witLayer k ℓ ⊢@{iProp B GF} ∃ μ : Measure, OSat.bound k (Measure.rep ℓ μ) := by
  unfold witLayer
  iintro ⟨-, H⟩
  iexact H

theorem witLayer_elem (k : OblId) (ℓ : Layer) : witLayer k ℓ ⊢@{iProp B GF} OSat.elem k := by
  unfold witLayer witBoundVal
  iintro ⟨⟨%μ, He, -⟩, -⟩
  iexact He

/-- The obligations whose witnesses are at a layer exist. -/
theorem osat_elems (Ω : Obligations) (R : OblIds) :
    osat Ω ∗ ([∗set] r ∈ R, ∃ ℓ, witLayer r ℓ) ⊢@{iProp B GF}
      ⌜∀ r, r ∈ R → (get? Ω r).isSome⌝ := by
  refine (BI.forall_intro fun r => ?_).trans BI.pure_forall.2
  by_cases hr : r ∈ R
  · refine (?_ : _ ⊢ ⌜(get? Ω r).isSome⌝).trans (BI.pure_mono fun h _ => h)
    iintro ⟨Hs, HR⟩
    icases BigSepS.bigSepS_elem_of_acc hr $$ HR with ⟨⟨%ℓ, Hw⟩, -⟩
    ihave He := witLayer_elem r ℓ $$ Hw
    iapply osat_elem Ω r $$ [$Hs $He]
  · exact BI.pure_intro fun h => (hr h).elim

/-! ### Witness induction -/

/-- Collect the fuel of an obligation whose `▽` is above the scale; an earlier entry for `g` is
dropped. -/
theorem collectFuels_insert {α : Fuel} (F : OblMap (Layer × Measure)) (g : OblId) {ℓ : Layer}
    (μ : Measure) (h : α ≤ Measure.rep ℓ ▽) :
    collectFuels α F ⊢@{iProp B GF}
      oblFuel g ℓ (μ * ▽) ==∗ collectFuels α (insert F g (ℓ, μ)) := by
  unfold collectFuels oblFuel oblFuelVal
  iintro HF ⟨#He, Hf⟩
  have hle : modelFuel ℓ μ ×ⱼ α ≤ modelFuel ℓ (μ * ▽) := by
    rw [modelFuel_mul_extend]
    exact jmul_le_jmul Ordinal.le_rfl h
  imod OSat.fuel_mono hle $$ Hf with Hf
  imodintro
  iapply BigSepM.bigSepM_insert_delete.2
  isplitl [Hf]
  · iframe Hf
    iexact He
  · iapply BigSepM.bigSepM_subseteq delete_subset_self $$ HF

/-- Lowering the scale releases one copy of every collected fuel. -/
theorem collectFuels_decr {α₀ α : Fuel} (F : OblMap (Layer × Measure)) (h : α₀ < α) :
    collectFuels α F ⊢@{iProp B GF}
      |==> (collectFuels α₀ F ∗ [∗map] g ↦ lm ∈ F, oblFuel g lm.1 lm.2) := by
  unfold collectFuels oblFuel
  have hpt : ∀ (s : OblId) (lm lm' : Layer × Measure), lm = lm' →
      oblFuelVal s (modelFuel lm.1 lm.2 ×ⱼ α) ⊢@{iProp B GF}
        |==> (oblFuelVal s (modelFuel lm'.1 lm'.2 ×ⱼ α₀) ∗
          oblFuelVal s (modelFuel lm.1 lm.2)) := by
    intro s lm lm' hlm
    subst hlm
    unfold oblFuelVal
    iintro ⟨#He', Hf⟩
    imod OSat.fuel_mono_split (nadd_jmul_le_jmul h) $$ Hf with ⟨Hf₀, Hf⟩
    imodintro
    isplitl [Hf]
    · iframe Hf
      iexact He'
    · iframe Hf₀
      iexact He'
  exact bigSepM_mapForall2_bupd (MapForall2.refl (fun _ _ => rfl) F) hpt

theorem witFuels_init (k : OblId) (ℓ : Layer) :
    witLayer k ℓ ⊢@{iProp B GF} ∃ α : Fuel, witFuels k ℓ α ∅ := by
  unfold witLayer witFuels collectFuels
  iintro ⟨⟨%μ, #Hb⟩, ⟨%μ', #Hβ⟩⟩
  iexists fairMeasureUb (Measure.rep ℓ μ)
  iexists μ
  isplitr
  · ipureintro
    exact Ordinal.le_rfl
  isplitl []
  · iexact Hb
  isplitl []
  · iapply BigSepM.bigSepM_empty.mpr
    iempintro
  · iexists μ'
    iexact Hβ

theorem witFuels_layer (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure)) :
    witFuels k ℓ α F ⊢@{iProp B GF} witLayer k ℓ := by
  unfold witFuels witLayer witBoundVal
  iintro ⟨%μ, %hα, ⟨#He, #Hb⟩, -, ⟨%μ', #Hβ⟩⟩
  isplitl []
  · iexists μ
    isplitl []
    · iexact He
    · iapply OWit.bound_mono hα $$ Hb
  · iexists μ'
    iexact Hβ

/-- Add the fuel of an obligation at a higher layer to the package; an earlier entry for `f` is
dropped. -/
theorem witFuels_add (k : OblId) {ℓ₁ ℓ₂ : Layer} (α : Fuel) (F : OblMap (Layer × Measure))
    (f : OblId) (μ : Measure) (h : ℓ₁ < ℓ₂) :
    witFuels k ℓ₁ α F ⊢@{iProp B GF}
      oblFuel f ℓ₂ (μ * ▽) ==∗ witFuels k ℓ₁ α (insert F f (ℓ₂, μ)) := by
  unfold witFuels
  iintro ⟨%μ', %hα, Hb, HF, Hβ⟩ Hf
  imod collectFuels_insert F f μ (Ordinal.le_trans hα (Measure.fairMeasureUb_rep_le_rep_extend h _))
    $$ HF Hf with HF
  imodintro
  iexists μ'
  isplitr
  · ipureintro
    exact hα
  iframe Hb Hβ HF

/-- Spending one credit strictly lowers the bound and releases one copy of every collected
fuel. -/
theorem witFuels_decr (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure)) :
    witFuels k ℓ α F ⊢@{iProp B GF} witCred k 1 ==∗
      ∃ α₀ : Fuel, ⌜α₀ < α⌝ ∗ witFuels k ℓ α₀ F ∗
        [∗map] f ↦ lm ∈ F, oblFuel f lm.1 lm.2 := by
  unfold witFuels witBoundVal witCred
  iintro ⟨%μ, %hα, ⟨#He, #Hb⟩, HF, ⟨%μ', #Hβ⟩⟩ ⟨-, Hc⟩
  imod OWit.cred_spend_of_pos zero_lt_one $$ [$Hb $Hc] with ⟨%α₀, %hα₀, #Hb₀⟩
  imod collectFuels_decr F hα₀ $$ HF with ⟨HF, HC⟩
  imodintro
  iexists α₀
  isplitr
  · ipureintro
    exact hα₀
  iframe HC
  iexists μ
  isplitr
  · ipureintro
    exact Ordinal.le_of_lt (Ordinal.lt_of_lt_of_le hα₀ hα)
  isplitl []
  · isplitl []
    · iexact He
    · iexact Hb₀
  iframe HF
  iexists μ'
  iexact Hβ

end OPreds

/-! ## The induction package of a fairness witness -/

namespace OFair

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B]

/-- The induction package of a fairness witness: its bound `α`, below `ω`, and the fuels of `F`
scaled by `α`. -/
def fuels (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) : iProp B GF :=
  iprop(⌜α < ω⌝ ∗ bound k α ∗ OPreds.collectFuels α F)

instance fuels_hasRank (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) :
    HasRank (fuels k α F : iProp B GF) Rank.zero := by
  unfold fuels; infer_instance

theorem fuels_init (k : FairWitId) (f : Idx) (e : Nat) :
    wit k f e ⊢@{iProp B GF} ∃ α, fuels k α ∅ := by
  unfold wit fuels OPreds.collectFuels
  iintro ⟨-, -, %b, #Hb⟩
  iexists (b : Fuel)
  isplitr
  · ipureintro
    rw [natCast_def]
    exact ofNat_lt_omega b
  isplitl
  · iexact Hb
  · iapply BigSepM.bigSepM_empty.mpr
    iempintro

/-- Add the fuel of an obligation at any layer to the package; an earlier entry for `g` is
dropped. -/
theorem fuels_add (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) (g : OblId)
    (ℓ : Layer) (μ : Measure) :
    fuels k α F ⊢@{iProp B GF} OPreds.oblFuel g ℓ (μ * ▽) ==∗ fuels k α (insert F g (ℓ, μ)) := by
  unfold fuels
  iintro ⟨%hα, #Hb, HF⟩ Hf
  have hω : α ≤ Measure.rep ℓ ▽ := by
    rw [Measure.rep_extend_eq]
    exact Ordinal.le_trans (Ordinal.le_of_lt hα) (le_nadd_self _ _)
  imod OPreds.collectFuels_insert F g μ hω $$ HF Hf with HF
  imodintro
  iframe Hb HF
  ipureintro
  exact hα

/-- Spending one credit strictly lowers the bound and releases one copy of every collected
fuel. -/
theorem fuels_decr (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) :
    fuels k α F ⊢@{iProp B GF} cred k 1 ==∗
      ∃ α₀, ⌜α₀ < α⌝ ∗ fuels k α₀ F ∗ [∗map] g ↦ lm ∈ F, OPreds.oblFuel g lm.1 lm.2 := by
  unfold fuels
  iintro ⟨%hα, #Hb, HF⟩ Hc
  imod cred_spend_of_pos zero_lt_one $$ [$Hb $Hc] with ⟨%α₀, %hα₀, #Hb₀⟩
  imod OPreds.collectFuels_decr F hα₀ $$ HF with ⟨HF, HC⟩
  imodintro
  iexists α₀
  isplitr
  · ipureintro
    exact hα₀
  iframe HC HF Hb₀
  ipureintro
  exact Ordinal.lt_trans hα₀ hα

end OFair

end Lantana.Model

/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.OblForestRules
public import Lantana.Budget.Core.WaitLevel
public import Lantana.Budget.Core.Cost

/-! # Units and funds

A spec asks `Budget.unit G w d`: one unit of the depth `d` for each obligation of the bill `G`,
at the wait level `w`.  `Budget.pay` turns the unit into `Budget.paid G w κ` for any cost `κ`
whose calls are of lower depths.  `Budget.fund G w μ` is the measure `μ` in the funds of the
level, and `Budget.seed G v` is what new obligations of the level `v` carry.
See `docs/budget.md`, §5. -/

@[expose] public noncomputable section

namespace Lantana.Budget

open Iris Iris.BI Iris.ProofMode Iris.Std
open scoped Lantana.Measure Ordinals.Ordinal

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]

/-- The measure `μ` for each obligation of `G`, in the funds of the wait level `w`. -/
def fund (G : OblIds) (w : WaitLevel) (μ : Measure) : IProp GF :=
  iprop([∗set] g ∈ G, Obl.fuel g w.fundLayer μ)

/-- One unit of the depth `d` for each obligation of the bill `G`, at the wait level `w`. -/
def unit (G : OblIds) (w : WaitLevel) (d : Depth) : IProp GF := fund G w d.unit

/-- The cost `κ`, paid for each obligation of `G` at the wait level `w`. -/
def paid (G : OblIds) (w : WaitLevel) (κ : Cost) : IProp GF := fund G w κ.measure

/-- What the new obligations `G` of the wait level `v` carry: one unit of fuel at the
obligations' layer of `v`. -/
def seed (G : OblIds) (v : WaitLevel) : IProp GF :=
  iprop([∗set] g ∈ G, Obl.fuel g v.oblLayer 1)

open BigSepS LawfulSet in
private theorem bigSepS_union_2 {Φ : OblId → IProp GF} {X Y : OblIds} :
    ([∗set] x ∈ X, Φ x) ∗ ([∗set] x ∈ Y, Φ x) ⊢ [∗set] x ∈ X ∪ Y, Φ x := by
  have hXY : X ∪ Y = X ∪ (Y \ X) := LawfulSet.ext fun x => by
    simp only [mem_union, mem_diff]; grind
  rw [hXY]
  exact (sep_mono_right (bigSepS_subseteq diff_subset_left)).trans
    (bigSepS_union disjoint_diff_right).2

variable {G : OblIds} {w : WaitLevel}

/-! ## Funds -/

theorem fund_mono {μ' μ : Measure} (h : μ' ≤ μ) : fund (GF := GF) G w μ ⊢ |==> fund G w μ' :=
  Obl.fuel_mono_set G w.fundLayer (h _)

theorem fund_add (μ₁ μ₂ : Measure) :
    fund (GF := GF) G w (μ₁ + μ₂) ⊣⊢ fund G w μ₁ ∗ fund G w μ₂ :=
  Obl.fuel_add_set G w.fundLayer μ₁ μ₂

/-- `s * μ` gives one `s` and stays `s * μ'` for any smaller `μ'`. -/
theorem fund_mul (s : Measure) {μ' μ : Measure} (h : μ' < μ) :
    fund (GF := GF) G w (s * μ) ⊢ |==> (fund G w (s * μ') ∗ fund G w s) :=
  Obl.fuel_mul_set G w.fundLayer s (h _)

/-- The funds pay steps. -/
theorem fund_fuels (μ : Measure) : fund (GF := GF) G w μ ⊢ Obl.fuels G μ :=
  Obl.fuels_init G μ w.fundLayer

theorem fund_subset {A B : OblIds} (μ : Measure) (h : B ⊆ A) :
    fund (GF := GF) A w μ ⊢ fund B w μ :=
  BigSepS.bigSepS_subseteq h

theorem fund_union (A B : OblIds) (μ : Measure) :
    fund (GF := GF) A w μ ⊢ fund B w μ -∗ fund (A ∪ B) w μ :=
  wand_intro bigSepS_union_2

theorem fund_singleton (k : OblId) (μ : Measure) :
    fund (GF := GF) {k} w μ ⊣⊢ Obl.fuel k w.fundLayer μ :=
  BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g w.fundLayer μ)

/-- The funds of a wait level are funds of the levels below. -/
theorem fund_waitLevel_mono {w' : WaitLevel} (h : w' ≤ w) (μ : Measure) :
    fund (GF := GF) G w μ ⊢ |==> fund G w' μ :=
  Obl.fuel_layer_mono_set G μ (WaitLevel.fundLayer_le_fundLayer h)

/-- One unit of fuel in the funds pays any measure at a lower wait level. -/
theorem fund_lower {w' : WaitLevel} (h : w' < w) (μ : Measure) :
    fund (GF := GF) G w 1 ⊢ |==> fund G w' μ :=
  Obl.fuel_extend_set G (WaitLevel.fundLayer_lt_fundLayer h) μ

/-- One unit of fuel in the funds pays any measure at the layer `0`. -/
theorem fund_layer_zero (μ : Measure) :
    fund (GF := GF) G w 1 ⊢ |==> [∗set] g ∈ G, Obl.fuel g 0 μ :=
  Obl.fuel_extend_set G (WaitLevel.fundLayer_pos w) μ

/-- One unit of fuel above the funds pays any measure of the funds, for one obligation. -/
theorem fund_adopt {ℓ : Layer} (h : w.fundLayer < ℓ) (k : OblId) (μ : Measure) :
    Obl.fuel (GF := GF) k ℓ 1 ⊢ |==> fund {k} w μ :=
  (Obl.fuel_extend k h μ).trans (BIUpdate.mono (fund_singleton k μ).2)

/-- A wait for the obligation `k`, which is below the funds: `Q` holds if it holds given `b` and
the right to start again for each credit of `k`. -/
theorem fund_wait_ind (k : OblId) {ℓ : Layer} (h : ℓ < w.fundLayer) (b : Measure) (Q : IProp GF) :
    fund G w (b * ▽ + b) ⊢ Wit.layer k ℓ -∗ □ ((Wit.cred k 1 ==∗ Q) ==∗ fund G w b -∗ Q) -∗
      |==> Q := by
  have hadd := (fund_add (GF := GF) (G := G) (w := w) (b * ▽) b).1
  unfold fund at hadd ⊢
  iintro HF #Wl #IH
  icases hadd $$ HF with ⟨HFw, HF⟩
  imod Wit.layer_ind k ℓ G w.fundLayer b
    iprop(([∗set] g ∈ G, Obl.fuel g w.fundLayer b) -∗ Q) h $$ [HFw] with HP
  · isplitl []
    · imodintro
      iintro H
      iapply IH
      iintro Hc
      imod H $$ Hc with ⟨HF, HP⟩
      imodintro
      iapply HP $$ HF
    · isplitl []
      · iexact Wl
      · iexact HFw
  imodintro
  iapply HP $$ HF

/-- A wait for a grant of the fairness witness `kw`: `Q` holds if it holds given `b` and the
right to start again for each credit of `kw`. -/
theorem fund_fair_ind (kw : FairWitId) (α : Fuel) (b : Measure) (Q : IProp GF) :
    fund G w (b * ▽ + b) ⊢ Fair.fuels kw α ∅ -∗
      □ ((Fair.cred kw 1 ==∗ Q) ==∗ fund G w b -∗ Q) -∗ |==> Q := by
  have hadd := (fund_add (GF := GF) (G := G) (w := w) (b * ▽) b).1
  unfold fund at hadd ⊢
  iintro HF HP #IH
  icases hadd $$ HF with ⟨HFw, HF⟩
  imod Fair.fuels_add_map kw α ∅ G w.fundLayer b $$ HP HFw with HP
  rw [OblMap.empty_union]
  imod Fair.fuels_ind kw α _ iprop(([∗set] g ∈ G, Obl.fuel g w.fundLayer b) -∗ Q) $$ [HP]
    with HP
  · isplitl []
    · imodintro
      iintro H
      iapply IH
      iintro Hc
      imod H $$ Hc with ⟨Fs, HP⟩
      ihave Fs := (BigSepM.bigSepM_ofSet (fun g lm => Obl.fuel g lm.1 lm.2) G
        (w.fundLayer, b)).1 $$ Fs
      imodintro
      iapply HP $$ Fs
    · iexact HP
  imodintro
  iapply HP $$ HF

/-! ## Units -/

/-- The unit pays every cost whose calls are of lower depths. -/
theorem pay {d : Depth} (κ : Cost) (h : κ.Below d) :
    unit (GF := GF) G w d ⊢ |==> paid G w κ :=
  fund_mono (Cost.measure_le_unit κ h)

/-- A unit is a unit of the depths and the wait levels at or below its own. -/
theorem unit_mono {w' : WaitLevel} {d' d : Depth} (hw : w' ≤ w) (hd : d' ≤ d) :
    unit (GF := GF) G w d ⊢ |==> unit G w' d' :=
  (fund_mono (Depth.unit_le_unit hd)).trans
    ((BIUpdate.mono (fund_waitLevel_mono hw _)).trans BIUpdate.trans)

theorem unit_subset {A B : OblIds} (d : Depth) (h : B ⊆ A) :
    unit (GF := GF) A w d ⊢ unit B w d :=
  fund_subset _ h

theorem unit_union (A B : OblIds) (d : Depth) :
    unit (GF := GF) A w d ⊢ unit B w d -∗ unit (A ∪ B) w d :=
  fund_union A B _

/-- One unit pays two units of lower depths. -/
theorem unit_split {d₁ d₂ d : Depth} (h₁ : d₁ < d) (h₂ : d₂ < d) :
    unit (GF := GF) G w d ⊢ |==> (unit G w d₁ ∗ unit G w d₂) :=
  (pay (.seq (.call d₁) (.call d₂)) ⟨h₁, h₂⟩).trans (BIUpdate.mono (fund_add _ _).1)

/-- The unit pays one step. -/
theorem unit_fuels (d : Depth) :
    unit (GF := GF) G w d ⊢ |==> Obl.fuels G ((1 : Nat) : Measure) :=
  (pay (.steps 1) trivial).trans (BIUpdate.mono (fund_fuels _))

/-- A unit pays a unit of any depth at a lower wait level. -/
theorem unit_lower {w' : WaitLevel} (h : w' < w) (d d' : Depth) :
    unit (GF := GF) G w d ⊢ |==> unit G w' d' :=
  (pay (.steps 1) trivial).trans ((BIUpdate.mono (fund_lower h _)).trans BIUpdate.trans)

/-- A unit pays any measure at the layer `0`: a spec that asks fuel at the layer `0` is called
at every depth and wait level. -/
theorem unit_layer_zero (d : Depth) (μ : Measure) :
    unit (GF := GF) G w d ⊢ |==> [∗set] g ∈ G, Obl.fuel g 0 μ :=
  (pay (.steps 1) trivial).trans ((BIUpdate.mono (fund_layer_zero μ)).trans BIUpdate.trans)

/-! ## Paid costs -/

theorem paid_steps (n : Nat) : paid (GF := GF) G w (.steps n) ⊢ Obl.fuels G (n : Measure) :=
  fund_fuels _

theorem paid_call (d : Depth) : paid (GF := GF) G w (.call d) ⊣⊢ unit G w d := .rfl

theorem paid_seq (a b : Cost) : paid (GF := GF) G w (.seq a b) ⊣⊢ paid G w a ∗ paid G w b :=
  fund_add _ _

theorem paid_subset {A B : OblIds} (κ : Cost) (h : B ⊆ A) :
    paid (GF := GF) A w κ ⊢ paid B w κ :=
  fund_subset _ h

/-- A wait for the obligation `k`, which is below the funds: `Q` holds if it holds given one
pass and the right to start again for each credit of `k`. -/
theorem paid_wait_ind (k : OblId) {ℓ : Layer} (h : ℓ < w.fundLayer) (Q : IProp GF) {κ : Cost} :
    paid G w (.wait κ) ⊢ Wit.layer k ℓ -∗ □ ((Wit.cred k 1 ==∗ Q) ==∗ paid G w κ -∗ Q) -∗
      |==> Q :=
  fund_wait_ind k h κ.measure Q

/-- A wait for a grant of the fairness witness `kw`: `Q` holds if it holds given one pass and
the right to start again for each credit of `kw`. -/
theorem paid_fair_ind (kw : FairWitId) (α : Fuel) (Q : IProp GF) {κ : Cost} :
    paid G w (.wait κ) ⊢ Fair.fuels kw α ∅ -∗
      □ ((Fair.cred kw 1 ==∗ Q) ==∗ paid G w κ -∗ Q) -∗ |==> Q :=
  fund_fair_ind kw α κ.measure Q

/-- A fork of a thread with the bill `K`: the unit pays the step and the first step of the new
thread, which what it carries pays further. -/
theorem unit_fork_step {K : OblIds} (h : K ⊆ G) (d : Depth) :
    unit (GF := GF) G w d ⊢ |==> (Obl.fuels G ((1 : Nat) : Measure) ∗ Obl.fuels K 1) :=
  (pay (.seq (.steps 1) (.steps 1)) ⟨trivial, trivial⟩).trans
    (BIUpdate.mono ((paid_seq _ _).1.trans
      (sep_mono (paid_steps 1) ((paid_subset _ h).trans (paid_steps 1)))))

/-- A fork of a thread with the bill `K`: the unit pays the step, the first step of the new
thread and its unit of a lower depth. -/
theorem unit_fork {K : OblIds} (h : K ⊆ G) {d' d : Depth} (hd : d' < d) :
    unit (GF := GF) G w d ⊢
      |==> (Obl.fuels G ((1 : Nat) : Measure) ∗ Obl.fuels K 1 ∗ unit K w d') := by
  have hK : paid (GF := GF) G w (.seq (.steps 1) (.call d')) ⊢ Obl.fuels K 1 ∗ unit K w d' :=
    (paid_seq _ _).1.trans (sep_mono ((paid_subset _ h).trans (paid_steps 1)) (unit_subset d' h))
  exact (pay (.seq (.steps 1) (.seq (.steps 1) (.call d'))) ⟨trivial, trivial, hd⟩).trans
    (BIUpdate.mono ((paid_seq _ _).1.trans (sep_mono (paid_steps 1) hK)))

/-- A fork of a thread with the bill `K` at a lower wait level: the unit pays the step, the first
step of the new thread and its unit of any depth. -/
theorem unit_fork_lower {K : OblIds} (h : K ⊆ G) {w' : WaitLevel} (hw : w' < w) (d d' : Depth) :
    unit (GF := GF) G w d ⊢
      |==> (Obl.fuels G ((1 : Nat) : Measure) ∗ Obl.fuels K 1 ∗ unit K w' d') := by
  have hK : paid (GF := GF) G w (.seq (.steps 1) (.steps 1)) ⊢ Obl.fuels K 1 ∗ fund K w 1 :=
    (paid_seq _ _).1.trans (sep_mono ((paid_subset _ h).trans (paid_steps 1)) (fund_subset _ h))
  have hlow : fund (GF := GF) K w 1 ⊢ |==> unit K w' d' := fund_lower hw _
  refine (pay (.seq (.steps 1) (.seq (.steps 1) (.steps 1))) ⟨trivial, trivial, trivial⟩).trans ?_
  refine (BIUpdate.mono ((paid_seq _ _).1.trans (sep_mono (paid_steps 1) hK))).trans ?_
  iintro H
  imod H with ⟨H1, H2, H3⟩
  imod hlow $$ H3 with H3
  imodintro
  iframe

/-! ## New obligations -/

/-- The seed of the wait level `v` is a unit of any depth, at the wait levels that do not wait
for `v`. -/
theorem seed_unit {v : WaitLevel} (h : w ≤ v) (d : Depth) :
    seed (GF := GF) G v ⊢ |==> unit G w d :=
  Obl.fuel_extend_set G (WaitLevel.fundLayer_lt_oblLayer h) d.unit

theorem seed_singleton (k : OblId) (v : WaitLevel) :
    seed (GF := GF) {k} v ⊣⊢ Obl.fuel k v.oblLayer 1 :=
  BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g v.oblLayer 1)

theorem seed_pair {k₁ k₂ : OblId} (h : k₁ ≠ k₂) (v : WaitLevel) :
    seed (GF := GF) {k₁, k₂} v ⊣⊢ Obl.fuel k₁ v.oblLayer 1 ∗ Obl.fuel k₂ v.oblLayer 1 := by
  unfold seed
  rw [show ({k₁, k₂} : OblIds) = ({k₂} : OblIds).insert k₁ from rfl,
    Iris.Std.insert_eq_singleton_union_extTreeSet]
  refine (BigSepS.bigSepS_union fun x ⟨ha, hb⟩ => h ?_).trans
    (sep_congr BigSepS.bigSepS_singleton BigSepS.bigSepS_singleton)
  rw [Iris.Std.LawfulSet.mem_singleton] at ha hb
  exact ha.symm.trans hb

theorem seed_union (A B : OblIds) (v : WaitLevel) :
    seed (GF := GF) A v ⊢ seed B v -∗ seed (A ∪ B) v :=
  wand_intro bigSepS_union_2

end Lantana.Budget

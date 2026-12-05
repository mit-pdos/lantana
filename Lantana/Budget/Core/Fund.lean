/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.OblForestRules
public import Lantana.Budget.Core.Layer
public import Lantana.Budget.Core.Cost

/-! # Units and funds

A spec asks `Budget.unit G L d`: one unit of the depth `d` for each obligation of the bill `G`,
in fuel of the layer `L`, which is above the obligations that the code waits for.  `Budget.pay`
turns the unit into `Budget.paid G L κ` for any cost `κ` whose calls are of lower depths.
`Budget.fund G L μ` is the measure `μ` at the layer, and `Budget.seed G ℓ` is what new
obligations of the layer `ℓ` carry.
See `docs/budget.md`, §5. -/

@[expose] public noncomputable section

namespace Lantana.Budget

open Iris Iris.BI Iris.ProofMode Iris.Std
open scoped Lantana.Measure Ordinals.Ordinal

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]

/-- The measure `μ` for each obligation of `G`, in fuel of the layer `L`. -/
def fund (G : OblIds) (L : Layer) (μ : Measure) : IProp GF :=
  iprop([∗set] g ∈ G, Obl.fuel g L μ)

/-- One unit of the depth `d` for each obligation of the bill `G`, in fuel of the layer `L`. -/
def unit (G : OblIds) (L : Layer) (d : Depth) : IProp GF := fund G L d.unit

/-- The cost `κ`, paid for each obligation of `G` in fuel of the layer `L`. -/
def paid (G : OblIds) (L : Layer) (κ : Cost) : IProp GF := fund G L κ.measure

/-- What the new obligations `G` of the layer `ℓ` carry: one unit of fuel at the layer. -/
def seed (G : OblIds) (ℓ : Layer) : IProp GF :=
  iprop([∗set] g ∈ G, Obl.fuel g ℓ 1)

open BigSepS LawfulSet in
private theorem bigSepS_union_2 {Φ : OblId → IProp GF} {X Y : OblIds} :
    ([∗set] x ∈ X, Φ x) ∗ ([∗set] x ∈ Y, Φ x) ⊢ [∗set] x ∈ X ∪ Y, Φ x := by
  have hXY : X ∪ Y = X ∪ (Y \ X) := LawfulSet.ext fun x => by
    simp only [mem_union, mem_diff]; grind
  rw [hXY]
  exact (sep_mono_right (bigSepS_subseteq diff_subset_left)).trans
    (bigSepS_union disjoint_diff_right).2

/-- The fuel of a bill with one more obligation. -/
theorem fuels_insert (k : OblId) (S : OblIds) (n : Measure) :
    Obl.fuels (GF := GF) {k} n ⊢ Obl.fuels S n -∗ Obl.fuels (S.insert k) n := by
  rw [insert_eq_singleton_union_extTreeSet]
  exact Obl.fuels_union {k} S n

variable {G : OblIds} {L : Layer}

/-! ## Funds -/

theorem fund_mono {μ' μ : Measure} (h : μ' ≤ μ) : fund (GF := GF) G L μ ⊢ |==> fund G L μ' :=
  Obl.fuel_mono_set G L (h _)

theorem fund_add (μ₁ μ₂ : Measure) :
    fund (GF := GF) G L (μ₁ + μ₂) ⊣⊢ fund G L μ₁ ∗ fund G L μ₂ :=
  Obl.fuel_add_set G L μ₁ μ₂

/-- `s * μ` gives one `s` and stays `s * μ'` for any smaller `μ'`. -/
theorem fund_mul (s : Measure) {μ' μ : Measure} (h : μ' < μ) :
    fund (GF := GF) G L (s * μ) ⊢ |==> (fund G L (s * μ') ∗ fund G L s) :=
  Obl.fuel_mul_set G L s (h _)

/-- The funds pay steps. -/
theorem fund_fuels (μ : Measure) : fund (GF := GF) G L μ ⊢ Obl.fuels G μ :=
  Obl.fuels_init G μ L

theorem fund_subset {A B : OblIds} (μ : Measure) (h : B ⊆ A) :
    fund (GF := GF) A L μ ⊢ fund B L μ :=
  BigSepS.bigSepS_subseteq h

theorem fund_union (A B : OblIds) (μ : Measure) :
    fund (GF := GF) A L μ ⊢ fund B L μ -∗ fund (A ∪ B) L μ :=
  wand_intro bigSepS_union_2

/-- The empty bill needs no funds. -/
theorem fund_empty (L : Layer) (μ : Measure) : ⊢ fund (GF := GF) ∅ L μ :=
  BigSepS.bigSepS_empty.mpr

theorem fund_singleton (k : OblId) (μ : Measure) :
    fund (GF := GF) {k} L μ ⊣⊢ Obl.fuel k L μ :=
  BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g L μ)

theorem fund_insert (k : OblId) (S : OblIds) (μ : Measure) :
    fund (GF := GF) {k} L μ ⊢ fund S L μ -∗ fund (S.insert k) L μ := by
  rw [insert_eq_singleton_union_extTreeSet]
  exact fund_union {k} S μ

/-- The funds of a layer are funds of the layers below. -/
theorem fund_layer_mono {L' : Layer} (h : L' ≤ L) (μ : Measure) :
    fund (GF := GF) G L μ ⊢ |==> fund G L' μ :=
  Obl.fuel_layer_mono_set G μ h

/-- One unit of fuel pays any measure at a lower layer. -/
theorem fund_lower {L' : Layer} (h : L' < L) (μ : Measure) :
    fund (GF := GF) G L 1 ⊢ |==> fund G L' μ :=
  Obl.fuel_extend_set G h μ

/-- One unit of fuel above the funds pays any measure of the funds, for one obligation. -/
theorem fund_adopt {ℓ : Layer} (h : L < ℓ) (k : OblId) (μ : Measure) :
    Obl.fuel (GF := GF) k ℓ 1 ⊢ |==> fund {k} L μ :=
  (Obl.fuel_extend k h μ).trans (BIUpdate.mono (fund_singleton k μ).2)

/-- A wait for the obligation `k`, which is below the funds: `Q` holds if it holds given `b` and
the right to start again for each credit of `k`. -/
theorem fund_wait_ind (k : OblId) {ℓ : Layer} (h : ℓ < L) (b : Measure) (Q : IProp GF) :
    fund G L (b * ▽ + b) ⊢ Wit.layer k ℓ -∗ □ ((Wit.cred k 1 ==∗ Q) ==∗ fund G L b -∗ Q) -∗
      |==> Q := by
  have hadd := (fund_add (GF := GF) (G := G) (L := L) (b * ▽) b).1
  unfold fund at hadd ⊢
  iintro HF #Wl #IH
  icases hadd $$ HF with ⟨HFw, HF⟩
  imod Wit.layer_ind k ℓ G L b
    iprop(([∗set] g ∈ G, Obl.fuel g L b) -∗ Q) h $$ [HFw] with HP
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
    fund G L (b * ▽ + b) ⊢ Fair.fuels kw α ∅ -∗
      □ ((Fair.cred kw 1 ==∗ Q) ==∗ fund G L b -∗ Q) -∗ |==> Q := by
  have hadd := (fund_add (GF := GF) (G := G) (L := L) (b * ▽) b).1
  unfold fund at hadd ⊢
  iintro HF HP #IH
  icases hadd $$ HF with ⟨HFw, HF⟩
  imod Fair.fuels_add_map kw α ∅ G L b $$ HP HFw with HP
  rw [OblMap.empty_union]
  imod Fair.fuels_ind kw α _ iprop(([∗set] g ∈ G, Obl.fuel g L b) -∗ Q) $$ [HP]
    with HP
  · isplitl []
    · imodintro
      iintro H
      iapply IH
      iintro Hc
      imod H $$ Hc with ⟨Fs, HP⟩
      ihave Fs := (BigSepM.bigSepM_ofSet (fun g lm => Obl.fuel g lm.1 lm.2) G
        (L, b)).1 $$ Fs
      imodintro
      iapply HP $$ Fs
    · iexact HP
  imodintro
  iapply HP $$ HF

/-! ## Units -/

/-- The unit pays every cost whose calls are of lower depths. -/
theorem pay {d : Depth} (κ : Cost) (h : κ.Below d) :
    unit (GF := GF) G L d ⊢ |==> paid G L κ :=
  fund_mono (Cost.measure_le_unit κ h)

/-- A unit is a unit of the depths and the layers at or below its own. -/
theorem unit_mono {L' : Layer} {d' d : Depth} (hL : L' ≤ L) (hd : d' ≤ d) :
    unit (GF := GF) G L d ⊢ |==> unit G L' d' :=
  (fund_mono (Depth.unit_le_unit hd)).trans
    ((BIUpdate.mono (fund_layer_mono hL _)).trans BIUpdate.trans)

theorem unit_empty (L : Layer) (d : Depth) : ⊢ unit (GF := GF) ∅ L d :=
  fund_empty L _

/-- An obligation that holds the measure of a unit has the unit at its layer. -/
theorem unit_singleton (k : OblId) (d : Depth) :
    unit (GF := GF) {k} L d ⊣⊢ Obl.fuel k L d.unit :=
  fund_singleton k _

theorem unit_subset {A B : OblIds} (d : Depth) (h : B ⊆ A) :
    unit (GF := GF) A L d ⊢ unit B L d :=
  fund_subset _ h

theorem unit_union (A B : OblIds) (d : Depth) :
    unit (GF := GF) A L d ⊢ unit B L d -∗ unit (A ∪ B) L d :=
  fund_union A B _

theorem unit_erase (k : OblId) (d : Depth) : unit (GF := GF) G L d ⊢ unit (G.erase k) L d :=
  unit_subset d fun _ hx => (Std.ExtTreeSet.mem_erase.mp hx).2

theorem unit_diff (K : OblIds) (d : Depth) : unit (GF := GF) G L d ⊢ unit (G \ K) L d :=
  unit_subset d LawfulSet.diff_subset_left

/-- One unit pays two units of lower depths. -/
theorem unit_split {d₁ d₂ d : Depth} (h₁ : d₁ < d) (h₂ : d₂ < d) :
    unit (GF := GF) G L d ⊢ |==> (unit G L d₁ ∗ unit G L d₂) :=
  (pay (.seq (.call d₁) (.call d₂)) ⟨h₁, h₂⟩).trans (BIUpdate.mono (fund_add _ _).1)

/-- The unit pays one step. -/
theorem unit_fuels (d : Depth) :
    unit (GF := GF) G L d ⊢ |==> Obl.fuels G ((1 : Nat) : Measure) :=
  (pay (.steps 1) trivial).trans (BIUpdate.mono (fund_fuels _))

/-- A unit pays a unit of any depth at a lower layer. -/
theorem unit_lower {L' : Layer} (h : L' < L) (d d' : Depth) :
    unit (GF := GF) G L d ⊢ |==> unit G L' d' :=
  (pay (.steps 1) trivial).trans ((BIUpdate.mono (fund_lower h _)).trans BIUpdate.trans)

theorem unit_insert (k : OblId) (S : OblIds) (d : Depth) :
    unit (GF := GF) {k} L d ⊢ unit S L d -∗ unit (S.insert k) L d :=
  fund_insert k S _

/-! ## Paid costs -/

theorem paid_steps (n : Nat) : paid (GF := GF) G L (.steps n) ⊢ Obl.fuels G (n : Measure) :=
  fund_fuels _

/-- One paid step at a layer is the seed of the layer. -/
theorem paid_steps_one : paid (GF := GF) G L (.steps 1) ⊣⊢ seed G L := .rfl

theorem paid_steps_add (m n : Nat) :
    paid (GF := GF) G L (.steps (m + n)) ⊣⊢ paid G L (.steps m) ∗ paid G L (.steps n) :=
  ⟨(BigSepS.bigSepS_mono fun {g} _ => (Obl.fuel_add_nat g L rfl).mp).trans
      BigSepS.bigSepS_sep.mp,
    BigSepS.bigSepS_sep.mpr.trans
      (BigSepS.bigSepS_mono fun {g} _ => (Obl.fuel_add_nat g L rfl).mpr)⟩

theorem paid_call (d : Depth) : paid (GF := GF) G L (.call d) ⊣⊢ unit G L d := .rfl

theorem paid_seq (a b : Cost) : paid (GF := GF) G L (.seq a b) ⊣⊢ paid G L a ∗ paid G L b :=
  fund_add _ _

/-- An obligation that holds the measure of a cost has the cost paid at its layer. -/
theorem paid_singleton (k : OblId) (κ : Cost) :
    paid (GF := GF) {k} L κ ⊣⊢ Obl.fuel k L κ.measure :=
  fund_singleton k _

theorem paid_subset {A B : OblIds} (κ : Cost) (h : B ⊆ A) :
    paid (GF := GF) A L κ ⊢ paid B L κ :=
  fund_subset _ h

theorem paid_union (A B : OblIds) (κ : Cost) :
    paid (GF := GF) A L κ ⊢ paid B L κ -∗ paid (A ∪ B) L κ :=
  fund_union A B _

theorem paid_insert (k : OblId) (S : OblIds) (κ : Cost) :
    paid (GF := GF) {k} L κ ⊢ paid S L κ -∗ paid (S.insert k) L κ :=
  fund_insert k S _

/-- A paid cost is paid at the layers below. -/
theorem paid_layer_mono {L' : Layer} (h : L' ≤ L) (κ : Cost) :
    paid (GF := GF) G L κ ⊢ |==> paid G L' κ :=
  fund_layer_mono h _

/-- A wait for the obligation `k`, which is below the funds: `Q` holds if it holds given one
pass and the right to start again for each credit of `k`. -/
theorem paid_wait_ind (k : OblId) {ℓ : Layer} (h : ℓ < L) (Q : IProp GF) {κ : Cost} :
    paid G L (.wait κ) ⊢ Wit.layer k ℓ -∗ □ ((Wit.cred k 1 ==∗ Q) ==∗ paid G L κ -∗ Q) -∗
      |==> Q :=
  fund_wait_ind k h κ.measure Q

/-- A wait for a grant of the fairness witness `kw`: `Q` holds if it holds given one pass and
the right to start again for each credit of `kw`. -/
theorem paid_fair_ind (kw : FairWitId) (α : Fuel) (Q : IProp GF) {κ : Cost} :
    paid G L (.wait κ) ⊢ Fair.fuels kw α ∅ -∗
      □ ((Fair.cred kw 1 ==∗ Q) ==∗ paid G L κ -∗ Q) -∗ |==> Q :=
  fund_fair_ind kw α κ.measure Q

/-- A fork of a thread with the bill `K`: the unit pays the step and the first step of the new
thread, which what it carries pays further. -/
theorem unit_fork_step {K : OblIds} (h : K ⊆ G) (d : Depth) :
    unit (GF := GF) G L d ⊢ |==> (Obl.fuels G ((1 : Nat) : Measure) ∗ Obl.fuels K 1) :=
  (pay (.seq (.steps 1) (.steps 1)) ⟨trivial, trivial⟩).trans
    (BIUpdate.mono ((paid_seq _ _).1.trans
      (sep_mono (paid_steps 1) ((paid_subset _ h).trans (paid_steps 1)))))

/-- A fork of a thread with the bill `K`: the unit pays the step, the first step of the new
thread and its unit of a lower depth. -/
theorem unit_fork {K : OblIds} (h : K ⊆ G) {d' d : Depth} (hd : d' < d) :
    unit (GF := GF) G L d ⊢
      |==> (Obl.fuels G ((1 : Nat) : Measure) ∗ Obl.fuels K 1 ∗ unit K L d') := by
  have hK : paid (GF := GF) G L (.seq (.steps 1) (.call d')) ⊢ Obl.fuels K 1 ∗ unit K L d' :=
    (paid_seq _ _).1.trans (sep_mono ((paid_subset _ h).trans (paid_steps 1)) (unit_subset d' h))
  exact (pay (.seq (.steps 1) (.seq (.steps 1) (.call d'))) ⟨trivial, trivial, hd⟩).trans
    (BIUpdate.mono ((paid_seq _ _).1.trans (sep_mono (paid_steps 1) hK)))

/-! ## New obligations -/

/-- The seed of a layer pays any measure at a lower layer. -/
theorem seed_fund {ℓ : Layer} (h : L < ℓ) (μ : Measure) :
    seed (GF := GF) G ℓ ⊢ |==> fund G L μ :=
  Obl.fuel_extend_set G h μ

/-- The seed of a layer is a unit of any depth at a lower layer. -/
theorem seed_unit {ℓ : Layer} (h : L < ℓ) (d : Depth) :
    seed (GF := GF) G ℓ ⊢ |==> unit G L d :=
  seed_fund h _

/-- The seed of a layer is any paid cost at a lower layer. -/
theorem seed_paid {ℓ : Layer} (h : L < ℓ) (κ : Cost) :
    seed (GF := GF) G ℓ ⊢ |==> paid G L κ :=
  seed_fund h _

theorem seed_singleton (k : OblId) (ℓ : Layer) :
    seed (GF := GF) {k} ℓ ⊣⊢ Obl.fuel k ℓ 1 :=
  BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g ℓ 1)

theorem seed_pair {k₁ k₂ : OblId} (h : k₁ ≠ k₂) (ℓ : Layer) :
    seed (GF := GF) {k₁, k₂} ℓ ⊣⊢ Obl.fuel k₁ ℓ 1 ∗ Obl.fuel k₂ ℓ 1 := by
  unfold seed
  rw [show ({k₁, k₂} : OblIds) = ({k₂} : OblIds).insert k₁ from rfl,
    Iris.Std.insert_eq_singleton_union_extTreeSet]
  refine (BigSepS.bigSepS_union fun x ⟨ha, hb⟩ => h ?_).trans
    (sep_congr BigSepS.bigSepS_singleton BigSepS.bigSepS_singleton)
  rw [Iris.Std.LawfulSet.mem_singleton] at ha hb
  exact ha.symm.trans hb

theorem seed_union (A B : OblIds) (ℓ : Layer) :
    seed (GF := GF) A ℓ ⊢ seed B ℓ -∗ seed (A ∪ B) ℓ :=
  wand_intro bigSepS_union_2

/-! ## New obligations -/

section New
variable {Expr State Event : Type} [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [TemporalInterp Expr State Event GF]

/-- A new obligation of the layer `ℓ`: it carries a seed, for the one who gets it, and the cost
`κ` paid at its own layer, for the one who creates it. -/
theorem new_paid (E : CoPset) (p : Parent) (K B : OblIds) (ℓ : Layer) (κ : Cost) :
    Par.le (GF := GF) p ℓ ⊢ Par.kids p K -∗ Par.bill p B -∗
      |={E}=>m ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.assigned k 1 ∗ Obl.fuel k ℓ 1 ∗ paid {k} ℓ κ ∗ Wit.layer k ℓ := by
  iintro Hb Hp HB
  imod Obl.new E p K B ℓ (κ.measure + 1) $$ Hb Hp HB with ⟨%k, %hk, Hp, HB, Kk, Ak, Fk, Wk⟩
  icases (Obl.fuel_add k ℓ _ _).mp $$ Fk with ⟨Fκ, F1⟩
  imodintro
  iexists k
  iframe Hp HB Kk Ak F1 Wk
  isplitr
  · ipureintro
    exact hk
  · iapply (paid_singleton k κ).2 $$ Fκ

end New

end Lantana.Budget

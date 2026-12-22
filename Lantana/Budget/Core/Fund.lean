/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Obligations.Witness
public import Lantana.Budget.Core.Layer
public import Lantana.Budget.Core.Cost

/-! # Units and funds

A spec asks `Budget.unit D L d`: one unit of the depth `d` for each obligation of the bill `D`,
in fuel of the layer `L`, which is above the obligations that the code waits for.  `Budget.pay`
turns the unit into `Budget.paid D L κ` for any cost `κ` whose calls are of lower depths.
`Budget.fund D L μ` is the measure `μ` at the layer, and `Budget.seed D ℓ` is what new
obligations of the layer `ℓ` carry.  All four are fuel of obligations and have the rank zero, so
an invariant holds them.  The proof mode takes one form of a fund for another form of the same
fund, the fuel of each obligation of the bill included, and the fuel of one obligation `k` for a
form of the fund of the bill `{k}` (`Budget.IsFund`).
See `docs/budget.md`, §5.

## Main statements
`Budget.fund`, `Budget.unit`, `Budget.paid`, `Budget.seed`, `Budget.IsFund`, `Budget.pay`,
`Budget.fund_adopt`, `Budget.seed_fund`, `Budget.fund_wait_ind`, `Budget.fund_fair_ind`,
`Budget.unit_fork`, `Budget.new_paid` -/

@[expose] public noncomputable section

namespace Lantana.Budget

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex
open Ordinals (Ordinal)
open scoped Lantana.Measure Ordinals.Ordinal

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [Model.ModelIn Idx B]

/-- The measure `μ` for each obligation of `D`, in fuel of the layer `L`. -/
def fund (D : OblIds) (L : Layer) (μ : Measure) : iProp B GF :=
  iprop([∗set] k ∈ D, Obl.fuel k L μ)

/-- A fund is fuel of obligations, of the rank zero. -/
instance fund_hasRank (D : OblIds) (L : Layer) (μ : Measure) :
    HasRank (fund D L μ : iProp B GF) Rank.zero := by
  unfold fund; infer_instance

/-- One unit of the depth `d` for each obligation of the bill `D`, in fuel of the layer `L`. -/
def unit (D : OblIds) (L : Layer) (d : Depth) : iProp B GF := fund D L d.unit

/-- A unit is a fund, of the rank zero. -/
instance unit_hasRank (D : OblIds) (L : Layer) (d : Depth) :
    HasRank (unit D L d : iProp B GF) Rank.zero := by
  unfold unit; infer_instance

/-- The cost `κ`, paid for each obligation of `D` in fuel of the layer `L`. -/
def paid (D : OblIds) (L : Layer) (κ : Cost) : iProp B GF := fund D L κ.measure

/-- A paid cost is a fund, of the rank zero. -/
instance paid_hasRank (D : OblIds) (L : Layer) (κ : Cost) :
    HasRank (paid D L κ : iProp B GF) Rank.zero := by
  unfold paid; infer_instance

/-- What the new obligations `D` of the layer `ℓ` carry: one unit of fuel at the layer. -/
def seed (D : OblIds) (ℓ : Layer) : iProp B GF := fund D ℓ 1

/-- A seed is a fund, of the rank zero. -/
instance seed_hasRank (D : OblIds) (ℓ : Layer) : HasRank (seed D ℓ : iProp B GF) Rank.zero := by
  unfold seed; infer_instance

/-! ## The forms of a fund in the proof mode -/

/-- `P` is the fund `fund D L μ`, its measure `μ` in the form that the other forms of the fund give
it up to instances (`d.unit` for a unit and a paid call, `1` for a seed, `↑n` for paid steps).
The proof mode takes one form of a fund for another, as it takes a proposition for itself: an
instance of `FromAssumption` and one of `Frame` for each form of the goal (`fromAssumption_unit`,
`frame_unit`, …) ask the hypothesis to be the same fund. The instances of `IsFund` do not index the
measure (`no_index`): they match it up to instances, as `↑1` and `1`. The bill is found from `P`
when a law leaves it open: the fuel of one obligation `k` is the fund of `{k}`. -/
@[ipm_class]
class IsFund (P : iProp B GF) (D : uncheckedInParam OblIds) (L : Layer)
    (μ : uncheckedInParam Measure) :
    Prop where
  /-- `P` is the fund. -/
  fund_iff : P ⊣⊢ fund D L μ

/-- A fund is itself. -/
instance fund_isFund (D : OblIds) (L : Layer) (μ : Measure) :
    IsFund (fund D L μ : iProp B GF) D L μ := ⟨.rfl⟩

/-- The fuel `μ` of each obligation of `D` is the fund that it defines. -/
instance bigSepS_fuel_isFund (D : OblIds) (L : Layer) (μ : Measure) :
    IsFund (iprop([∗set] k ∈ D, Obl.fuel k L μ) : iProp B GF) D L μ := ⟨.rfl⟩

/-- The fuel `μ` of one obligation `k` is the fund of the bill `{k}`. -/
instance fuel_isFund (k : OblId) (L : Layer) (μ : Measure) :
    IsFund (Obl.fuel k L μ : iProp B GF) {k} L μ :=
  ⟨(BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g L μ)).symm⟩

/-- A unit is the fund of its unit measure. -/
instance unit_isFund (D : OblIds) (L : Layer) (d : Depth) :
    IsFund (unit D L d : iProp B GF) D L (no_index d.unit) := ⟨.rfl⟩

/-- A paid cost is the fund of its measure, for a cost whose measure has no other form. -/
instance (priority := low) paid_isFund (D : OblIds) (L : Layer) (κ : Cost) :
    IsFund (paid D L κ : iProp B GF) D L (no_index κ.measure) := ⟨.rfl⟩

/-- Paid steps are the fund of their number. -/
instance paid_steps_isFund (D : OblIds) (L : Layer) (n : Nat) :
    IsFund (paid D L (.steps n) : iProp B GF) D L (no_index (n : Measure)) := ⟨.rfl⟩

/-- A paid `.large` is the fund of the measure `ℵ`. -/
instance paid_large_isFund (D : OblIds) (L : Layer) :
    IsFund (paid D L .large : iProp B GF) D L (no_index ℵ) := ⟨.rfl⟩

/-- A paid call is the unit of its depth. -/
instance paid_call_isFund (D : OblIds) (L : Layer) (d : Depth) :
    IsFund (paid D L (.call d) : iProp B GF) D L (no_index d.unit) := ⟨.rfl⟩

/-- A seed is the fund of one unit of fuel. -/
instance seed_isFund (D : OblIds) (ℓ : Layer) :
    IsFund (seed D ℓ : iProp B GF) D ℓ (no_index 1) := ⟨.rfl⟩

/-- A form of a fund is taken for another form of the same fund. -/
theorem IsFund.fromAssumption {p : Bool} {P Q : iProp B GF} {D : OblIds} {L : Layer}
    {μ : Measure} (hP : IsFund P D L μ) (hQ : IsFund Q D L μ) : FromAssumption p .in P Q :=
  ⟨intuitionisticallyIf_elim.trans (hP.fund_iff.1.trans hQ.fund_iff.2)⟩

/-- A form of a fund frames another form of the same fund. -/
theorem IsFund.frame {p : Bool} {R P : iProp B GF} {D : OblIds} {L : Layer} {μ : Measure}
    (hR : IsFund R D L μ) (hP : IsFund P D L μ) : Frame p R P emp :=
  ⟨sep_emp.1.trans (intuitionisticallyIf_elim.trans (hR.fund_iff.1.trans hP.fund_iff.2))⟩

-- `P` of `FromAssumption p .in P Q` is an input, which the check of the order of synthesis takes
-- for an output; and the measure that the first premise of `fromAssumption_paid` finds is an
-- input of the second, which the check does not see.

set_option synthInstance.checkSynthOrder false in
/-- A fund is another form of it. -/
@[ipm_backtrack]
instance (priority := low) fromAssumption_fund (p : Bool) (P : iProp B GF) (D : OblIds)
    (L : Layer) (μ : Measure) [hP : IsFund P D L μ] : FromAssumption p .in P (fund D L μ) :=
  hP.fromAssumption (fund_isFund D L μ)

set_option synthInstance.checkSynthOrder false in
/-- The fuel of each obligation of a bill is another form of its fund. -/
@[ipm_backtrack]
instance (priority := low) fromAssumption_bigSepS_fuel (p : Bool) (P : iProp B GF)
    (D : OblIds) (L : Layer) (μ : Measure) [hP : IsFund P D L μ] :
    FromAssumption p .in P iprop([∗set] k ∈ D, Obl.fuel k L μ) :=
  hP.fromAssumption (bigSepS_fuel_isFund D L μ)

set_option synthInstance.checkSynthOrder false in
/-- The fuel of one obligation `k` is another form of the fund of the bill `{k}`. -/
@[ipm_backtrack]
instance (priority := low) fromAssumption_fuel (p : Bool) (P : iProp B GF) (k : OblId)
    (L : Layer) (μ : Measure) [hP : IsFund P {k} L μ] :
    FromAssumption p .in P (Obl.fuel k L μ) :=
  hP.fromAssumption (fuel_isFund k L μ)

set_option synthInstance.checkSynthOrder false in
/-- A unit is another form of its fund. -/
@[ipm_backtrack]
instance (priority := low) fromAssumption_unit (p : Bool) (P : iProp B GF) (D : OblIds)
    (L : Layer) (d : Depth) [hP : IsFund P D L d.unit] : FromAssumption p .in P (unit D L d) :=
  hP.fromAssumption (unit_isFund D L d)

set_option synthInstance.checkSynthOrder false in
/-- A paid cost is another form of its fund. -/
@[ipm_backtrack]
instance (priority := low) fromAssumption_paid (p : Bool) (P : iProp B GF) (D : OblIds)
    (L : Layer) (κ : Cost) {μ : Measure} [hQ : IsFund (paid D L κ : iProp B GF) D L μ]
    [hP : IsFund P D L μ] : FromAssumption p .in P (paid D L κ) :=
  hP.fromAssumption hQ

set_option synthInstance.checkSynthOrder false in
/-- A seed is another form of its fund. -/
@[ipm_backtrack]
instance (priority := low) fromAssumption_seed (p : Bool) (P : iProp B GF) (D : OblIds)
    (ℓ : Layer) [hP : IsFund P D ℓ 1] : FromAssumption p .in P (seed D ℓ) :=
  hP.fromAssumption (seed_isFund D ℓ)

/-- A fund is framed by another form of it. -/
@[ipm_backtrack]
instance (priority := low) frame_fund (p : Bool) (R : iProp B GF) (D : OblIds) (L : Layer)
    (μ : Measure) [hR : IsFund R D L μ] : Frame p R (fund D L μ) emp :=
  hR.frame (fund_isFund D L μ)

/-- The fuel of each obligation of a bill is framed by another form of its fund. -/
@[ipm_backtrack]
instance (priority := low) frame_bigSepS_fuel (p : Bool) (R : iProp B GF) (D : OblIds)
    (L : Layer) (μ : Measure) [hR : IsFund R D L μ] :
    Frame p R iprop([∗set] k ∈ D, Obl.fuel k L μ) emp :=
  hR.frame (bigSepS_fuel_isFund D L μ)

/-- The fuel of one obligation `k` is framed by another form of the fund of the bill `{k}`. -/
@[ipm_backtrack]
instance (priority := low) frame_fuel (p : Bool) (R : iProp B GF) (k : OblId) (L : Layer)
    (μ : Measure) [hR : IsFund R {k} L μ] : Frame p R (Obl.fuel k L μ) emp :=
  hR.frame (fuel_isFund k L μ)

/-- A unit is framed by another form of its fund. -/
@[ipm_backtrack]
instance (priority := low) frame_unit (p : Bool) (R : iProp B GF) (D : OblIds) (L : Layer)
    (d : Depth) [hR : IsFund R D L d.unit] : Frame p R (unit D L d) emp :=
  hR.frame (unit_isFund D L d)

-- The measure that the first premise finds is an input of the second, which the check of the
-- order of synthesis does not see.
set_option synthInstance.checkSynthOrder false in
/-- A paid cost is framed by another form of its fund. -/
@[ipm_backtrack]
instance (priority := low) frame_paid (p : Bool) (R : iProp B GF) (D : OblIds) (L : Layer)
    (κ : Cost) {μ : Measure} [hP : IsFund (paid D L κ : iProp B GF) D L μ]
    [hR : IsFund R D L μ] : Frame p R (paid D L κ) emp :=
  hR.frame hP

/-- A seed is framed by another form of its fund. -/
@[ipm_backtrack]
instance (priority := low) frame_seed (p : Bool) (R : iProp B GF) (D : OblIds) (ℓ : Layer)
    [hR : IsFund R D ℓ 1] : Frame p R (seed D ℓ) emp :=
  hR.frame (seed_isFund D ℓ)

variable {D : OblIds} {L : Layer}

/-! ## Funds -/

theorem fund_fuel (μ : Measure) :
    fund D L μ ⊣⊢@{iProp B GF} [∗set] k ∈ D, Obl.fuel k L μ := .rfl

theorem fund_mono {μ' μ : Measure} (h : μ' ≤ μ) :
    fund D L μ ⊢@{iProp B GF} |==> fund D L μ' :=
  Obl.fuel_mono_set D L (h _)

theorem fund_add (μ₁ μ₂ : Measure) :
    fund D L (μ₁ + μ₂) ⊣⊢@{iProp B GF} fund D L μ₁ ∗ fund D L μ₂ :=
  Obl.fuel_add_set D L μ₁ μ₂

theorem fund_mul (s : Measure) {μ' μ : Measure} (h : μ' < μ) :
    fund D L (s * μ) ⊢@{iProp B GF} |==> (fund D L (s * μ') ∗ fund D L s) :=
  Obl.fuel_mul_set D L s (h _)

theorem fund_fuels (μ : Measure) : fund D L μ ⊢@{iProp B GF} Obl.fuels D μ :=
  Obl.fuels_init D μ L

theorem fund_subset {K K' : OblIds} (μ : Measure) (h : K' ⊆ K) :
    fund K L μ ⊢@{iProp B GF} fund K' L μ :=
  BigSepS.bigSepS_subseteq h

theorem fund_union (K₁ K₂ : OblIds) (μ : Measure) :
    fund K₁ L μ ⊢@{iProp B GF} fund K₂ L μ -∗ fund (K₁ ∪ K₂) L μ :=
  wand_intro OblIds.bigSepS_union_2

theorem fund_empty (L : Layer) (μ : Measure) : ⊢@{iProp B GF} fund ∅ L μ :=
  BigSepS.bigSepS_empty.mpr

theorem fund_singleton (k : OblId) (μ : Measure) :
    fund {k} L μ ⊣⊢@{iProp B GF} Obl.fuel k L μ :=
  BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g L μ)

theorem fund_insert (k : OblId) (S : OblIds) (μ : Measure) :
    fund {k} L μ ⊢@{iProp B GF} fund S L μ -∗ fund (S.insert k) L μ := by
  rw [insert_eq_singleton_union_extTreeSet]
  exact fund_union {k} S μ

theorem fund_layer_mono {L' : Layer} (h : L' ≤ L) (μ : Measure) :
    fund D L μ ⊢@{iProp B GF} |==> fund D L' μ :=
  Obl.fuel_layer_mono_set D μ h

theorem fund_adopt {ℓ : Layer} (h : L < ℓ) (k : OblId) (μ : Measure) :
    Obl.fuel k ℓ 1 ⊢@{iProp B GF} |==> fund {k} L μ :=
  (Obl.fuel_extend k h μ).trans (BIUpdate.mono (fund_singleton k μ).2)

/-- A wait for the obligation `k`, which is below the funds: `Q` holds if it holds given `b` and
the right to start again for each credit of `k`. -/
theorem fund_wait_ind (k : OblId) {ℓ : Layer} (h : ℓ < L) (b : Measure) (Q : iProp B GF) :
    fund D L (b * ▽ + b) ⊢ Wit.layer k ℓ -∗ □ ((Wit.cred k 1 ==∗ Q) ==∗ fund D L b -∗ Q) -∗
      |==> Q := by
  have hadd := (fund_add (B := B) (GF := GF) (D := D) (L := L) (b * ▽) b).1
  unfold fund at hadd ⊢
  iintro HF #Wl #IH
  icases hadd $$ HF with ⟨HFw, HF⟩
  imod Wit.layer_ind k ℓ D L b
    iprop(([∗set] g ∈ D, Obl.fuel g L b) -∗ Q) h $$ [HFw] with HP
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
theorem fund_fair_ind (kw : FairWitId) (α : Fuel) (b : Measure) (Q : iProp B GF) :
    fund D L (b * ▽ + b) ⊢ Fair.fuels kw α ∅ -∗
      □ ((Fair.cred kw 1 ==∗ Q) ==∗ fund D L b -∗ Q) -∗ |==> Q := by
  have hadd := (fund_add (B := B) (GF := GF) (D := D) (L := L) (b * ▽) b).1
  unfold fund at hadd ⊢
  iintro HF HP #IH
  icases hadd $$ HF with ⟨HFw, HF⟩
  imod Fair.fuels_add_map kw α ∅ D L b $$ HP HFw with HP
  rw [OblMap.empty_union]
  imod Fair.fuels_ind kw α _ iprop(([∗set] g ∈ D, Obl.fuel g L b) -∗ Q) $$ [HP]
    with HP
  · isplitl []
    · imodintro
      iintro H
      iapply IH
      iintro Hc
      imod H $$ Hc with ⟨Fs, HP⟩
      ihave Fs := (BigSepM.bigSepM_ofSet (fun g lm => Obl.fuel g lm.1 lm.2) D
        (L, b)).1 $$ Fs
      imodintro
      iapply HP $$ Fs
    · iexact HP
  imodintro
  iapply HP $$ HF

/-! ## Units -/

/-- The unit pays every cost whose calls are of lower depths. -/
theorem pay {d : Depth} (κ : Cost) (h : κ.Below d) :
    unit D L d ⊢@{iProp B GF} |==> paid D L κ :=
  fund_mono (Cost.measure_le_unit κ h)

theorem unit_fuel (d : Depth) :
    unit D L d ⊣⊢@{iProp B GF} [∗set] k ∈ D, Obl.fuel k L d.unit := .rfl

theorem unit_mono {L' : Layer} {d' d : Depth} (hL : L' ≤ L) (hd : d' ≤ d) :
    unit D L d ⊢@{iProp B GF} |==> unit D L' d' :=
  (fund_mono (Depth.unit_le_unit hd)).trans
    ((BIUpdate.mono (fund_layer_mono hL _)).trans BIUpdate.trans)

theorem unit_empty (L : Layer) (d : Depth) : ⊢@{iProp B GF} unit ∅ L d :=
  fund_empty L _

theorem unit_singleton (k : OblId) (d : Depth) :
    unit {k} L d ⊣⊢@{iProp B GF} Obl.fuel k L d.unit :=
  fund_singleton k _

theorem unit_subset {K K' : OblIds} (d : Depth) (h : K' ⊆ K) :
    unit K L d ⊢@{iProp B GF} unit K' L d :=
  fund_subset _ h

theorem unit_union (K₁ K₂ : OblIds) (d : Depth) :
    unit K₁ L d ⊢@{iProp B GF} unit K₂ L d -∗ unit (K₁ ∪ K₂) L d :=
  fund_union K₁ K₂ _

theorem unit_erase (k : OblId) (d : Depth) : unit D L d ⊢@{iProp B GF} unit (D.erase k) L d :=
  unit_subset d fun _ hx => (Std.ExtTreeSet.mem_erase.mp hx).2

theorem unit_diff (K : OblIds) (d : Depth) : unit D L d ⊢@{iProp B GF} unit (D \ K) L d :=
  unit_subset d LawfulSet.diff_subset_left

theorem unit_fuels (d : Depth) : unit D L d ⊢@{iProp B GF} |==> Obl.fuels D 1 :=
  (pay (.steps 1) trivial).trans (BIUpdate.mono (fund_fuels _))

theorem unit_insert (k : OblId) (S : OblIds) (d : Depth) :
    unit {k} L d ⊢@{iProp B GF} unit S L d -∗ unit (S.insert k) L d :=
  fund_insert k S _

/-! ## Paid costs -/

theorem paid_steps (n : Nat) : paid D L (.steps n) ⊢@{iProp B GF} Obl.fuels D (n : Measure) :=
  fund_fuels _

theorem paid_steps_one : paid D L (.steps 1) ⊣⊢@{iProp B GF} seed D L := .rfl

theorem unit_seed (d : Depth) : unit D L d ⊢@{iProp B GF} |==> seed D L :=
  pay (.steps 1) trivial

theorem paid_steps_add (m n : Nat) :
    paid D L (.steps (m + n)) ⊣⊢@{iProp B GF} paid D L (.steps m) ∗ paid D L (.steps n) :=
  ⟨(BigSepS.bigSepS_mono fun {g} _ => (Obl.fuel_add_nat g L rfl).mp).trans
      BigSepS.bigSepS_sep.mp,
    BigSepS.bigSepS_sep.mpr.trans
      (BigSepS.bigSepS_mono fun {g} _ => (Obl.fuel_add_nat g L rfl).mpr)⟩

/-- A paid `.large` is the measure `ℵ` of each obligation, for a step rule that asks it. -/
theorem paid_large : paid D L .large ⊢@{iProp B GF} Obl.fuels D ℵ :=
  fund_fuels _

theorem paid_empty (L : Layer) (κ : Cost) : ⊢@{iProp B GF} paid ∅ L κ :=
  fund_empty L _

theorem paid_call (d : Depth) : paid D L (.call d) ⊣⊢@{iProp B GF} unit D L d := .rfl

theorem paid_seq (a b : Cost) :
    paid D L (.seq a b) ⊣⊢@{iProp B GF} paid D L a ∗ paid D L b :=
  fund_add _ _

theorem paid_singleton (k : OblId) (κ : Cost) :
    paid {k} L κ ⊣⊢@{iProp B GF} Obl.fuel k L κ.measure :=
  fund_singleton k _

theorem paid_subset {K K' : OblIds} (κ : Cost) (h : K' ⊆ K) :
    paid K L κ ⊢@{iProp B GF} paid K' L κ :=
  fund_subset _ h

theorem paid_union (K₁ K₂ : OblIds) (κ : Cost) :
    paid K₁ L κ ⊢@{iProp B GF} paid K₂ L κ -∗ paid (K₁ ∪ K₂) L κ :=
  fund_union K₁ K₂ _

theorem paid_insert (k : OblId) (S : OblIds) (κ : Cost) :
    paid {k} L κ ⊢@{iProp B GF} paid S L κ -∗ paid (S.insert k) L κ :=
  fund_insert k S _

theorem paid_layer_mono {L' : Layer} (h : L' ≤ L) (κ : Cost) :
    paid D L κ ⊢@{iProp B GF} |==> paid D L' κ :=
  fund_layer_mono h _

/-- A wait for the obligation `k`, which is below the funds: `Q` holds if it holds given one
pass and the right to start again for each credit of `k`. -/
theorem paid_wait_ind (k : OblId) {ℓ : Layer} (h : ℓ < L) (Q : iProp B GF) {κ : Cost} :
    paid D L (.wait κ) ⊢ Wit.layer k ℓ -∗ □ ((Wit.cred k 1 ==∗ Q) ==∗ paid D L κ -∗ Q) -∗
      |==> Q :=
  fund_wait_ind k h κ.measure Q

/-- A wait for a grant of the fairness witness `kw`: `Q` holds if it holds given one pass and
the right to start again for each credit of `kw`. -/
theorem paid_fair_ind (kw : FairWitId) (α : Fuel) (Q : iProp B GF) {κ : Cost} :
    paid D L (.wait κ) ⊢ Fair.fuels kw α ∅ -∗
      □ ((Fair.cred kw 1 ==∗ Q) ==∗ paid D L κ -∗ Q) -∗ |==> Q :=
  fund_fair_ind kw α κ.measure Q

/-- A fork of a thread with the bill `K`: the unit pays the fork's step and the new thread's first
step; what the new thread carries pays the rest. -/
theorem unit_fork_step {K : OblIds} (h : K ⊆ D) (d : Depth) :
    unit D L d ⊢@{iProp B GF} |==> (Obl.fuels D 1 ∗ Obl.fuels K 1) :=
  (pay (.seq (.steps 1) (.steps 1)) ⟨trivial, trivial⟩).trans
    (BIUpdate.mono ((paid_seq _ _).1.trans
      (sep_mono (paid_steps 1) ((paid_subset _ h).trans (paid_steps 1)))))

/-- A fork of a thread with the bill `K`: the unit pays the step, the first step of the new
thread and its unit of a lower depth. -/
theorem unit_fork {K : OblIds} (h : K ⊆ D) {d' d : Depth} (hd : d' < d) :
    unit D L d ⊢@{iProp B GF}
      |==> (Obl.fuels D 1 ∗ Obl.fuels K 1 ∗ unit K L d') := by
  have hK : paid D L (.seq (.steps 1) (.call d')) ⊢@{iProp B GF}
      Obl.fuels K 1 ∗ unit K L d' :=
    (paid_seq _ _).1.trans (sep_mono ((paid_subset _ h).trans (paid_steps 1)) (unit_subset d' h))
  exact (pay (.seq (.steps 1) (.seq (.steps 1) (.call d'))) ⟨trivial, trivial, hd⟩).trans
    (BIUpdate.mono ((paid_seq _ _).1.trans (sep_mono (paid_steps 1) hK)))

/-! ## Seeds -/

theorem seed_fuel (ℓ : Layer) :
    seed D ℓ ⊣⊢@{iProp B GF} [∗set] k ∈ D, Obl.fuel k ℓ 1 := .rfl

theorem seed_fund {ℓ : Layer} (h : L < ℓ) (μ : Measure) :
    seed D ℓ ⊢@{iProp B GF} |==> fund D L μ :=
  Obl.fuel_extend_set D h μ

theorem seed_unit {ℓ : Layer} (h : L < ℓ) (d : Depth) :
    seed D ℓ ⊢@{iProp B GF} |==> unit D L d :=
  seed_fund h _

theorem seed_paid {ℓ : Layer} (h : L < ℓ) (κ : Cost) :
    seed D ℓ ⊢@{iProp B GF} |==> paid D L κ :=
  seed_fund h _

theorem seed_singleton (k : OblId) (ℓ : Layer) :
    seed {k} ℓ ⊣⊢@{iProp B GF} Obl.fuel k ℓ 1 :=
  fund_singleton k 1

theorem seed_pair {k₁ k₂ : OblId} (h : k₁ ≠ k₂) (ℓ : Layer) :
    seed {k₁, k₂} ℓ ⊣⊢@{iProp B GF} Obl.fuel k₁ ℓ 1 ∗ Obl.fuel k₂ ℓ 1 := by
  unfold seed fund
  rw [show ({k₁, k₂} : OblIds) = ({k₂} : OblIds).insert k₁ from rfl,
    Iris.Std.insert_eq_singleton_union_extTreeSet]
  refine (BigSepS.bigSepS_union fun x ⟨ha, hb⟩ => h ?_).trans
    (sep_congr BigSepS.bigSepS_singleton BigSepS.bigSepS_singleton)
  rw [Iris.Std.LawfulSet.mem_singleton] at ha hb
  exact ha.symm.trans hb

theorem seed_union (K₁ K₂ : OblIds) (ℓ : Layer) :
    seed K₁ ℓ ⊢@{iProp B GF} seed K₂ ℓ -∗ seed (K₁ ∪ K₂) ℓ :=
  fund_union K₁ K₂ 1

/-! ## New obligations -/

section New

variable {U : Type 3 → Type 3} [InvIn GF U] {β : Bound Ordinal.{2}}
  {d : Label Ordinal.{2} B GF U → iProp B GF}
variable {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Iris.ProgramLogic.Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-- A new obligation of the layer `ℓ`: it carries a seed, for the one who gets it, and the cost
`κ` paid at its own layer, for the one who creates it. -/
theorem new_paid (E : NSet Name) (p : Parent) (K D : OblIds) (ℓ : Layer) (κ : Cost) :
    Par.le p ℓ ⊢@{iProp B GF} Par.kids p K -∗ Par.bill p D -∗
      mupd β d E E iprop(∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗
        Par.bill p (D.insert k) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ∗ Obl.fuel k ℓ 1 ∗
        paid {k} ℓ κ ∗ Wit.layer k ℓ) := by
  iintro Hb Hp HD
  imod Obl.new E p K D ℓ (κ.measure + 1) $$ Hb Hp HD with ⟨%k, %hk, Hp, HD, Kk, Ak, Fk, Wk⟩
  icases (Obl.fuel_add k ℓ _ _).mp $$ Fk with ⟨Fκ, F1⟩
  imodintro
  iexists k
  iframe Hp HD Kk Ak F1 Wk Fκ
  ipureintro
  exact hk

end New

end Lantana.Budget

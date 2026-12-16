/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.OblPredicates

/-! # Witness induction and fairness witnesses

The fuels of a witness induction (`Wit.fuels`, `Wit.layer_ind`) and of a fairness witness
(`Fair.fuels`), the witnesses and outcomes of a step, the counts of a part of the family of
fairness assumptions (`Fair.countsOn`), the fuels of an induction on an embedded well-founded
order (`embedFuels`), and the credits a step gives back (`Wit.creds`).
See `docs/model.md`, §7. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex
open Fairness.FairnessAssumption (CounterMove GrantsOnly)
open scoped Lantana.Measure Ordinals.Ordinal

/-! ## Witness induction -/

section Witness

variable {PROP : Type _} {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K] {Idx : Type}
  [ModelGS_gen Idx G]

open BigSepM BigSepS LawfulPartialMap LawfulFiniteMap

/-- Adding the fuels `G` to the witness induction, each `(l, m)` given as fuel `m * ▽` at a
layer `l` above `ℓ`; the entries of `F` at an obligation of `G` are replaced, their fuel
dropped. -/
theorem Wit.fuels_union (k : OblId) (ℓ : Layer) (α : Fuel) (F G : OblMap (Layer × Measure)) :
    Wit.fuels (PROP := PROP) k ℓ α F ⊢
      ([∗map] g ↦ lm ∈ G, ⌜ℓ < lm.1⌝ ∗ Obl.fuel g lm.1 (lm.2 * ▽)) ==∗
        Wit.fuels k ℓ α (F ∪ G) := by
  induction G using LawfulFiniteMap.induction_on with
  | hemp =>
    rw [OblMap.union_empty]
    iintro W -
    imodintro
    iexact W
  | hins f x G hf ih =>
    rw [show F ∪ PartialMap.insert G f x = (F ∪ G).insert f x by
      rw [← OblMap.insert_eq, OblMap.union_insert]]
    iintro W Fs
    icases (bigSepM_insert hf).1 $$ Fs with ⟨⟨%hl, Ff⟩, Fs⟩
    imod ih $$ W Fs with W
    iapply Wit.fuels_add k α (F ∪ G) f x.2 hl $$ W Ff

theorem Wit.fuels_add_map (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure))
    (G : OblIds) (l : Layer) (m : Measure) (hl : ℓ < l) :
    Wit.fuels (PROP := PROP) k ℓ α F ⊢ ([∗set] g ∈ G, Obl.fuel g l (m * ▽)) ==∗
      Wit.fuels k ℓ α (F ∪ (FiniteMap.ofSet (l, m) G : OblMap (Layer × Measure))) := by
  iintro W Fs
  iapply Wit.fuels_union k ℓ α F _ $$ W
  iapply (bigSepM_ofSet _ G (l, m)).2
  iapply bigSepS_impl $$ Fs
  imodintro
  iintro %g %_ F
  isplitr
  · ipureintro
    exact hl
  · iexact F

theorem Wit.fuels_ind (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure))
    (P : PROP) :
    □ ((Wit.cred k 1 ==∗ ([∗map] f ↦ lm ∈ F, Obl.fuel f lm.1 lm.2) ∗ P) ==∗ P) ∗
      Wit.fuels k ℓ α F ⊢ |==> P := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    iintro ⟨#H, WF⟩
    iapply H
    iintro Wc
    imod Wit.fuels_decr k ℓ α F $$ WF Wc with ⟨%α₀, %hlt, WF, Fs⟩
    imod IH α₀ hlt $$ [WF] with HP
    · isplitl []
      · iexact H
      · iexact WF
    imodintro
    isplitl [Fs]
    · iexact Fs
    · iexact HP

/-- Witness-layer induction (WIT-IND): every credit of `k` can be exchanged for fuel `m` of each
`g ∈ G` until `P` holds. -/
theorem Wit.layer_ind (k : OblId) (ℓ : Layer) (G : OblIds) (l : Layer) (m : Measure) (P : PROP)
    (hl : ℓ < l) :
    □ ((Wit.cred k 1 ==∗ ([∗set] g ∈ G, Obl.fuel g l m) ∗ P) ==∗ P) ∗ Wit.layer k ℓ ∗
      ([∗set] g ∈ G, Obl.fuel g l (m * ▽)) ⊢ |==> P := by
  have hmap : ([∗map] f ↦ lm ∈ (∅ ∪ (FiniteMap.ofSet (l, m) G : OblMap (Layer × Measure))),
      Obl.fuel (PROP := PROP) f lm.1 lm.2) ⊣⊢ [∗set] g ∈ G, Obl.fuel g l m := by
    rw [OblMap.empty_union]
    exact bigSepM_ofSet _ G (l, m)
  iintro ⟨#IND, #Wl, FG⟩
  icases Wit.fuels_init k ℓ $$ Wl with ⟨%α, Wf0⟩
  imod Wit.fuels_add_map k ℓ α ∅ G l m hl $$ Wf0 FG with WF
  iapply Wit.fuels_ind k ℓ α _ P
  isplitl []
  · imodintro
    iintro H
    iapply IND
    iintro Wc
    imod H $$ Wc with ⟨Fs, HP⟩
    imodintro
    isplitl [Fs]
    · iapply hmap.1 $$ Fs
    · iexact HP
  · iexact WF

/-! ### Fairness witnesses -/

/-- Collecting the fuels `G` in the package of the fairness witness `k`, each `(l, m)` given as
fuel `m * ▽` at any layer `l`; the entries of `F` at an obligation of `G` are replaced, their
fuel dropped. -/
theorem Fair.fuels_union (k : FairWitId) (α : Fuel) (F G : OblMap (Layer × Measure)) :
    Fair.fuels (PROP := PROP) k α F ⊢
      ([∗map] g ↦ lm ∈ G, Obl.fuel g lm.1 (lm.2 * ▽)) ==∗ Fair.fuels k α (F ∪ G) := by
  induction G using LawfulFiniteMap.induction_on with
  | hemp =>
    rw [OblMap.union_empty]
    iintro W -
    imodintro
    iexact W
  | hins g x G hg ih =>
    rw [show F ∪ PartialMap.insert G g x = (F ∪ G).insert g x by
      rw [← OblMap.insert_eq, OblMap.union_insert]]
    iintro W Fs
    icases (bigSepM_insert hg).1 $$ Fs with ⟨Ff, Fs⟩
    imod ih $$ W Fs with W
    iapply Fair.fuels_add k α (F ∪ G) g x.1 x.2 $$ W Ff

theorem Fair.fuels_add_map (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) (G : OblIds)
    (l : Layer) (m : Measure) :
    Fair.fuels (PROP := PROP) k α F ⊢ ([∗set] g ∈ G, Obl.fuel g l (m * ▽)) ==∗
      Fair.fuels k α (F ∪ (FiniteMap.ofSet (l, m) G : OblMap (Layer × Measure))) := by
  iintro W Fs
  iapply Fair.fuels_union k α F _ $$ W
  iapply (bigSepM_ofSet (fun g lm => Obl.fuel g lm.1 (lm.2 * ▽)) G (l, m)).2 $$ Fs

theorem Fair.fuels_ind (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure))
    (P : PROP) :
    □ ((Fair.cred k 1 ==∗ ([∗map] g ↦ lm ∈ F, Obl.fuel g lm.1 lm.2) ∗ P) ==∗ P) ∗
      Fair.fuels k α F ⊢ |==> P := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    iintro ⟨#H, WF⟩
    iapply H
    iintro Wc
    imod Fair.fuels_decr k α F $$ WF Wc with ⟨%α₀, %hlt, WF, Fs⟩
    imod IH α₀ hlt $$ [WF] with HP
    · isplitl []
      · iexact H
      · iexact WF
    imodintro
    isplitl [Fs]
    · iexact Fs
    · iexact HP

theorem Fair.witnesses_empty : ⊢ Fair.witnesses (PROP := PROP) ∅ := by
  unfold Fair.witnesses
  iapply bigSepS_empty.mpr
  iempintro

theorem Fair.witnesses_singleton (k : FairWitId) (f : Idx) (e : Nat) :
    Fair.wit (PROP := PROP) k f e ⊢ Fair.witnesses {k} := by
  unfold Fair.witnesses
  iintro #Hw
  iapply bigSepS_singleton.mpr
  iexists f, e
  iexact Hw

/-- The outcome of the fairness witness `k ∈ Rf`, out of the outcomes that a step returns. -/
theorem Fair.outcomes_delete {Rf : FairWitIds} {k : FairWitId} (hk : k ∈ Rf)
    (mv : Idx → CounterMove) (f : Idx) (e : Nat) :
    Fair.wit (PROP := PROP) k f e ⊢ Fair.outcomes mv Rf -∗
      Fair.outcome k f e (mv f) ∗ Fair.outcomes mv (Rf \ {k}) := by
  unfold Fair.outcomes
  iintro #Hw HO
  icases (bigSepS_delete hk).1 $$ HO with ⟨⟨%f', %e', #Hw', Hk⟩, HO⟩
  icases Fair.wit_agree k f f' e e' $$ Hw Hw' with %⟨rfl, rfl⟩
  iframe Hk HO

theorem Fair.outcomes_singleton (mv : Idx → CounterMove) (k : FairWitId) (f : Idx) (e : Nat) :
    Fair.wit (PROP := PROP) k f e ⊢ Fair.outcomes mv {k} -∗ Fair.outcome k f e (mv f) := by
  iintro #Hw HO
  icases Fair.outcomes_delete (LawfulSet.mem_singleton.mpr rfl) mv f e $$ Hw HO with ⟨HO, -⟩
  iexact HO

/-- With the counts `c` held, a refused attempt gives the fairness witness of `f` allocated at
the count of `f` a credit. -/
theorem Fair.counts_outcome_drop {c : FunMap Idx Nat} {f : Idx} {e : Nat} (h : c f = some e)
    (k : FairWitId) :
    Fair.counts (PROP := PROP) c ∗ Fair.outcome k f e .drop ⊢ Fair.counts c ∗ Fair.cred k 1 := by
  iintro ⟨Hc, Hcr | #Hg⟩
  · iframe Hc Hcr
  · iexfalso
    iapply Fair.counts_granted_false h (Nat.lt_succ_self e)
    iframe Hc Hg

theorem Fair.count_outcome_drop (f : Idx) (e : Nat) (k : FairWitId) :
    Fair.count (PROP := PROP) f e ∗ Fair.outcome k f e .drop ⊢ Fair.count f e ∗ Fair.cred k 1 := by
  iintro ⟨Hc, Hcr | #Hg⟩
  · iframe Hc Hcr
  · iexfalso
    iapply Fair.count_granted_false (Nat.lt_succ_self e)
    iframe Hc Hg

/-- With at most one assumption, the constant family of counts is the count of any `f`. -/
theorem Fair.counts_const [Subsingleton Idx] (f : Idx) (e : Nat) :
    Fair.counts (PROP := PROP) (fun _ => some e) ⊣⊢ Fair.count f e := by
  classical
  refine (BiEntails.of_eq (congrArg Fair.counts (funext fun g => ?_))).trans
    (Fair.counts_singleton f e)
  simp [Subsingleton.elim g f, FunMap.insert_apply]

/-- The counts that a step returns for the count of `f` alone, handed in as a bundle. -/
theorem Fair.counts_singleton_grants [DecidableEq Idx] (mv : Idx → CounterMove) (f : Idx)
    (e : Nat) :
    Fair.counts (fun g => ((insert ∅ f e : FunMap Idx Nat) g).map (· + (mv g).grants))
      ⊣⊢@{PROP} Fair.count f (e + (mv f).grants) := by
  refine (BiEntails.of_eq (congrArg Fair.counts (funext fun g => ?_))).trans
    (Fair.counts_singleton f _)
  by_cases hg : f = g
  · subst hg
    simp [FunMap.insert_apply]
  · simp [FunMap.insert_apply, hg, FunMap.empty_apply]

/-- The premise of the step rules for the count of `f` alone: the step grants only `f`. -/
theorem Fair.grantsOnly_singleton_iff [DecidableEq Idx] {mv : Idx → CounterMove} {f : Idx}
    {e : Nat} :
    GrantsOnly (fun g => ((insert ∅ f e : FunMap Idx Nat) g).isSome) mv ↔ GrantsOnly (· = f) mv :=
  forall_congr' fun g => imp_congr_right fun _ => by
    by_cases hg : f = g
    · subst hg
      simp [FunMap.insert_apply]
    · simp [FunMap.insert_apply, hg, FunMap.empty_apply, Ne.symm hg]

/-! ### The counts of a part of the family -/

open Classical in
/-- The counts `c` of the assumptions in `S`: every `f` in `S` has been granted exactly `c f`
times. -/
def Fair.countsOn (S : Idx → Prop) (c : Idx → Nat) : PROP :=
  Fair.counts fun f => if S f then some (c f) else none

theorem Fair.countsOn_congr {S S' : Idx → Prop} {c c' : Idx → Nat} (hS : ∀ f, S f ↔ S' f)
    (hc : ∀ f, S f → c f = c' f) : Fair.countsOn (PROP := PROP) S c ⊣⊢ Fair.countsOn S' c' := by
  unfold Fair.countsOn
  refine BiEntails.of_eq (congrArg Fair.counts (funext fun f => ?_))
  by_cases h : S f
  · rw [ite_eq_left h, ite_eq_left ((hS f).1 h), hc f h]
  · rw [ite_eq_right h, ite_eq_right (mt (hS f).2 h)]

/-- The counts of the whole family. -/
theorem Fair.countsOn_true (c : Idx → Nat) :
    Fair.countsOn (PROP := PROP) (fun _ => True) c ⊣⊢ Fair.counts fun f => some (c f) := by
  unfold Fair.countsOn
  exact BiEntails.of_eq (congrArg Fair.counts (funext fun _ => ite_eq_left trivial))

/-- `Fair.countsOn` splits along a partition of its part. -/
theorem Fair.countsOn_union {S S₁ S₂ : Idx → Prop} (c : Idx → Nat)
    (h : ∀ f, S f ↔ S₁ f ∨ S₂ f) (hd : ∀ f, S₁ f → ¬ S₂ f) :
    Fair.countsOn (PROP := PROP) S c ⊣⊢ Fair.countsOn S₁ c ∗ Fair.countsOn S₂ c := by
  unfold Fair.countsOn
  refine (BiEntails.of_eq (congrArg Fair.counts (funext fun f => ?_))).trans
    (Fair.counts_union fun f => ?_)
  · by_cases h₁ : S₁ f
    · rw [ite_eq_left ((h f).2 (.inl h₁)), ite_eq_left h₁]
      rfl
    · by_cases h₂ : S₂ f
      · rw [ite_eq_left ((h f).2 (.inr h₂)), ite_eq_right h₁, ite_eq_left h₂]
        rfl
      · rw [ite_eq_right fun hS => ((h f).1 hS).elim h₁ h₂, ite_eq_right h₁, ite_eq_right h₂]
        rfl
  · by_cases h₁ : S₁ f
    · exact .inr (ite_eq_right (hd f h₁))
    · exact .inl (ite_eq_right h₁)

/-- The counts of the assumptions whose owner is at least `n` split into the counts of owner `n`
and those whose owner is at least `n + 1`: a thread that keeps the counts of the threads not yet
forked hands the next one its share. -/
theorem Fair.countsOn_le_owner (owner : Idx → ThreadId) (n : ThreadId) (c : Idx → Nat) :
    Fair.countsOn (PROP := PROP) (fun f => n ≤ owner f) c ⊣⊢
      Fair.countsOn (fun f => owner f = n) c ∗ Fair.countsOn (fun f => n + 1 ≤ owner f) c :=
  Fair.countsOn_union c (fun f => (Nat.le_iff_lt_or_eq (m := owner f)).trans
      (or_comm.trans (or_congr eq_comm .rfl)))
    fun _ h₁ h₂ => Nat.not_succ_le_self n (h₁ ▸ h₂)

/-- One count out of the counts of a part. -/
theorem Fair.countsOn_take {S : Idx → Prop} {c : Idx → Nat} {f : Idx} (hf : S f) :
    Fair.countsOn (PROP := PROP) S c ⊣⊢
      Fair.count f (c f) ∗ Fair.countsOn (fun g => S g ∧ g ≠ f) c := by
  classical
  unfold Fair.countsOn
  refine (Fair.counts_delete (f := f) (e := c f) (ite_eq_left hf)).trans
    (sep_congr_right (BiEntails.of_eq (congrArg Fair.counts (funext fun g => ?_))))
  rw [FunMap.delete_apply]
  by_cases hg : f = g
  · subst hg
    rw [ite_eq_left rfl, ite_eq_right fun h => h.2 rfl]
  · rw [ite_eq_right hg]
    by_cases hS : S g
    · rw [ite_eq_left hS, ite_eq_left ⟨hS, Ne.symm hg⟩]
    · rw [ite_eq_right hS, ite_eq_right fun h => hS h.1]

/-- A count put back into the counts of a part, at a count `e` of its own. -/
theorem Fair.countsOn_insert {S : Idx → Prop} {c c' : Idx → Nat} {f : Idx} {e : Nat} (hf : S f)
    (he : c' f = e) (hc : ∀ g, g ≠ f → c' g = c g) :
    Fair.count f e ∗ Fair.countsOn (fun g => S g ∧ g ≠ f) c ⊢
      Fair.countsOn (PROP := PROP) S c' := by
  subst he
  exact (sep_mono_right (Fair.countsOn_congr (fun _ => .rfl) fun g hg => (hc g hg.2).symm).1).trans
    (Fair.countsOn_take hf).2

/-- The lower bound of an assumption, read off the counts of a part. -/
theorem Fair.countsOn_granted {S : Idx → Prop} {c : Idx → Nat} {f : Idx} (hf : S f) :
    Fair.countsOn (PROP := PROP) S c ⊢ Fair.granted f (c f) := by
  unfold Fair.countsOn
  exact Fair.counts_granted (ite_eq_left hf)

/-- The counts of the empty part. -/
theorem Fair.countsOn_false (c : Idx → Nat) :
    ⊢@{PROP} |==> Fair.countsOn (fun _ => False) c := by
  unfold Fair.countsOn
  exact Fair.counts_none.trans
    (BIUpdate.mono (Fair.counts_congr fun _ => (ite_eq_right not_false).symm))

/-- With the counts of a part held, a refused attempt of an assumption of the part gives the
fairness witness allocated at its count a credit. -/
theorem Fair.countsOn_outcome_drop {S : Idx → Prop} {c : Idx → Nat} {f : Idx} {e : Nat}
    (hf : S f) (he : c f = e) (k : FairWitId) :
    Fair.countsOn (PROP := PROP) S c ∗ Fair.outcome k f e .drop ⊢
      Fair.countsOn S c ∗ Fair.cred k 1 := by
  classical
  unfold Fair.countsOn
  exact Fair.counts_outcome_drop (by rw [ite_eq_left hf, he]) k

/-! ### Fuels for an induction on an embedded well-founded order -/

/-- Each fuel `(l, m)` of `F`, times the rank of `a`. -/
def embedFuels {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A)
    (F : OblMap (Layer × Measure)) : PROP :=
  iprop([∗map] f ↦ lm ∈ F, Obl.fuel f lm.1 (lm.2 * ⟪hwf, a⟫))

theorem embedFuels_init {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A) :
    ⊢ embedFuels (PROP := PROP) hwf a ∅ := by
  unfold embedFuels
  exact bigSepM_empty.2

/-- Adding fuel `m * ℵ` at `l` for each `g ∈ G`; the entries of `F` at an obligation of `G` are
replaced, their fuel dropped. -/
theorem embedFuels_add_map {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A)
    (F : OblMap (Layer × Measure)) (G : OblIds) (l : Layer) (m : Measure) :
    embedFuels (PROP := PROP) hwf a F ⊢ ([∗set] g ∈ G, Obl.fuel g l (m * ℵ)) ==∗
      embedFuels hwf a (F ∪ (FiniteMap.ofSet (l, m) G : OblMap (Layer × Measure))) := by
  unfold embedFuels
  induction G using FiniteSet.set_ind with
  | hemp =>
    rw [ofSet_empty, OblMap.union_empty]
    iintro E -
    imodintro
    iexact E
  | hadd g G hg ih =>
    rw [ofSet_insert, ← OblMap.insert_eq, OblMap.union_insert, OblMap.insert_eq]
    iintro E Fs
    icases (bigSepS_insert hg).1 $$ Fs with ⟨Fg, Fs⟩
    imod ih $$ E Fs with E
    imod Obl.fuel_mono g l (μ₁ := m * ⟪hwf, a⟫) (by
      rw [Measure.rep_mul, Measure.rep_mul]
      exact Ordinals.Ordinal.jmul_le_jmul Ordinals.Ordinal.le_rfl
        (Ordinals.Ordinal.le_of_lt (Measure.rep_large_lt l hwf a))) $$ Fg with Fg
    imodintro
    iapply bigSepM_insert_delete.2
    isplitl [Fg]
    · iexact Fg
    · iapply bigSepM_subseteq delete_subset_self $$ E

theorem embedFuels_decr {A : Type} {r : A → A → Prop} (hwf : WellFounded r) {a a' : A}
    (F : OblMap (Layer × Measure)) (h : r a' a) :
    embedFuels (PROP := PROP) hwf a F ⊢
      |==> (embedFuels hwf a' F ∗ [∗map] f ↦ lm ∈ F, Obl.fuel f lm.1 lm.2) := by
  unfold embedFuels
  exact (bigSepM_mono_of_forall fun {f} {lm : Layer × Measure} => Obl.fuel_mul f lm.1 lm.2
    (Measure.rep_embed_lt lm.1 hwf h)).trans <|
    (bigSepM_bupd _).trans (BIUpdate.mono (BiEntails.of_eq bigSepM_sep_eq).1)

/-- The credits of `m + 1` steps give those of one step. -/
theorem Wit.creds_of_nat (R : OblIds) (m : Nat) :
    ([∗set] r ∈ R, Wit.cred (PROP := PROP) r ((m + 1 : Nat) : Fuel) ∨ Obl.discharged r) ⊢
      Wit.creds R := by
  unfold Wit.creds
  refine BigSepS.bigSepS_mono fun _ => ?_
  iintro (H | #H)
  · ileft
    rw [show ((m + 1 : Nat) : Fuel) = (m : Fuel) +ₕ 1 from (Ordinals.Ordinal.nadd_ofNat m 1).symm]
    icases (Wit.cred_split _ _ _).mp $$ H with ⟨-, H⟩
    iexact H
  · iright
    iexact H

/-- The credits of `m` steps and of one more step are the credits of `m + 1` steps. -/
theorem Wit.creds_succ (R : OblIds) (m : Nat) :
    ([∗set] r ∈ R, Wit.cred (PROP := PROP) r (m : Fuel) ∨ Obl.discharged r) ∗ Wit.creds R ⊢
      [∗set] r ∈ R, Wit.cred r ((m + 1 : Nat) : Fuel) ∨ Obl.discharged r := by
  unfold Wit.creds
  refine BigSepS.bigSepS_sep.mpr.trans (BigSepS.bigSepS_mono fun _ => ?_)
  iintro ⟨H1 | #H1, H2 | #H2⟩
  · ileft
    rw [show ((m + 1 : Nat) : Fuel) = (m : Fuel) +ₕ 1 from (Ordinals.Ordinal.nadd_ofNat m 1).symm]
    iapply (Wit.cred_split _ _ _).mpr
    iframe
  · iright
    iexact H2
  · iright
    iexact H1
  · iright
    iexact H1

/-- No witnesses. -/
theorem Wit.layers_empty : ⊢ Wit.layers (PROP := PROP) ∅ := by
  unfold Wit.layers
  iapply BigSepS.bigSepS_empty.mpr
  iempintro

/-- The layer of `k`, at any layer, is the layers of `{k}`. -/
theorem Wit.layers_singleton (k : OblId) (ℓ : Layer) :
    Wit.layer (PROP := PROP) k ℓ ⊢ Wit.layers {k} := by
  unfold Wit.layers
  iintro H
  iapply BigSepS.bigSepS_singleton.mpr
  iexists ℓ
  iexact H

/-- What a step that observes the witness `k` gives back: a credit of `k`, or its discharge. -/
theorem Wit.creds_singleton (k : OblId) :
    Wit.creds (PROP := PROP) {k} ⊢ Wit.cred k 1 ∨ Obl.discharged k := by
  unfold Wit.creds
  exact BigSepS.bigSepS_singleton.mp

end Witness

end Lantana

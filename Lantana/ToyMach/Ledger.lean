/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Resources
public import Lantana.ProgramLogic.GuaranteeRules
public import Lantana.ProgramLogic.Obligations.Forest
public import Lantana.ProgramLogic.Obligations.Witness

/-! # ToyMach: the ledger and the state interpretation

The records of the threads' bills and of the halted harts, and the ledger, which has for every
thread its bill and the fuel that pays its steps (for a hart, the fairness part of its entry).
The state interpretation holds the pure facts of the state, a half of each mirror of
`Lantana.ToyMach.Resources`, the ledger and the records of the halted harts; with forked threads
of postcondition `True`, it makes the toy's program parameters (`toyLProgramG`), which live in
the base and so fit at the least rank (`toyLProgramRank`). See `docs/toymach.md`, §6.

## Main statements
`billIs`, `hartHalted`, `hartFair`, `hartFair_refresh`, `ledgerEntry`, `ledger`, `ledger_acc`,
`ledger_append`, `toyLProgramG`, `stateInterp_eq`, `toyLProgramRank`, `guarAt_hartHalted` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana.Model (mupdBase mupdBase_intro)
open Ordinals (Ordinal)
open scoped Lantana.Measure
open Iris.ProgramLogic (toVal Language PrimStep)
open Iris.ProgramLogic.PrimStep (primStep)

/-! ## The records of the bills -/

section Records

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [ToyIn B]

/-- Half of the record of thread `j`'s bill: its obligations are `D`. The ledger holds one half
and the thread's weakest precondition the other. -/
def billIs (j : ThreadId) (D : OblIds) : iProp B GF :=
  ghostMapElemAt ToyIn.bills (.own (1 : Qp).half) j D

/-- The records of the threads' bills, authoritative. -/
def billsAuth (M : ThreadMap OblIds) : iProp B GF := ghostMapAuthAt ToyIn.bills (.own 1) M

/-- The record lives in the base. -/
instance billIs_hasRank (j : ThreadId) (D : OblIds) :
    HasRank (billIs j D : iProp B GF) Rank.zero := by
  unfold billIs; infer_instance

/-- The records live in the base. -/
instance billsAuth_hasRank (M : ThreadMap OblIds) :
    HasRank (billsAuth M : iProp B GF) Rank.zero := by
  unfold billsAuth; infer_instance

private theorem billIs_halves (j : ThreadId) (D : OblIds) :
    ghostMapElemAt ToyIn.bills (.own 1) j D ⊣⊢@{iProp B GF} billIs j D ∗ billIs j D :=
  ⟨ghostMapElemAt_halves, ghostMapElemAt_combine_halves.trans sep_elim_left⟩

/-- Two halves of a thread's record agree. -/
theorem billIs_agree (j : ThreadId) (D₁ D₂ : OblIds) :
    billIs j D₁ ⊢@{iProp B GF} billIs j D₂ -∗ ⌜D₁ = D₂⌝ := by
  unfold billIs
  iintro H₁ H₂
  iapply ghostMapElemAt_agree $$ [$H₁ $H₂]

/-- The authority and the two halves of a thread's record change its bill together. -/
theorem billIs_update (M : ThreadMap OblIds) (j : ThreadId) (D₁ D₂ D : OblIds) :
    billsAuth M ⊢@{iProp B GF} billIs j D₁ -∗ billIs j D₂ ==∗
      billsAuth (Iris.Std.PartialMap.insert M j D) ∗ billIs j D ∗ billIs j D := by
  iintro Ha H₁ H₂
  ihave %h := billIs_agree _ _ _ $$ H₁ H₂
  subst h
  ihave H := (billIs_halves j D₁).2 $$ [H₁ H₂]
  · iframe H₁ H₂
  unfold billsAuth
  imod ghostMapAt_update D $$ [$Ha $H] with ⟨Ha, H⟩
  imodintro
  iframe Ha
  iapply (billIs_halves j D).1 $$ H

/-- A record for a thread that has none, in two halves. -/
theorem billIs_alloc (M : ThreadMap OblIds) (j : ThreadId) (D : OblIds)
    (h : Iris.Std.PartialMap.get? M j = none) :
    billsAuth M ⊢@{iProp B GF} |==>
      (billsAuth (Iris.Std.PartialMap.insert M j D) ∗ billIs j D ∗ billIs j D) := by
  iintro Ha
  unfold billsAuth
  imod ghostMapAt_insert j D h $$ Ha with ⟨Ha, H⟩
  imodintro
  iframe Ha
  iapply (billIs_halves j D).1 $$ H

private theorem billIs_three (j : ThreadId) (D₁ D₂ : OblIds) :
    billIs j D₁ ⊢@{iProp B GF} billIs j D₁ -∗ billIs j D₂ -∗ False := by
  iintro H₁ H₂ H₃
  ihave H := (billIs_halves j D₁).2 $$ [H₁ H₂]
  · iframe H₁ H₂
  unfold billIs
  ihave %h := ghostMapElemAt_ne $$ [$H $H₃]
  exact absurd rfl h

/-! ## The records of the halted harts -/

/-- The records of the halted harts, authoritative: triples of a thread id, a generation and a
hart id. -/
def haltedAuth (l : List (ThreadId × Nat × HartId)) : iProp B GF :=
  monoListAuthAt ToyIn.halted (.own 1) l

/-- Thread `j` runs hart `h` of generation `g` and has halted (persistent). -/
def hartHalted (j : ThreadId) (g : Nat) (h : HartId) : iProp B GF :=
  iprop(∃ n, monoListIdxAt ToyIn.halted n (j, g, h))

/-- The records live in the base. -/
instance haltedAuth_hasRank (l : List (ThreadId × Nat × HartId)) :
    HasRank (haltedAuth l : iProp B GF) Rank.zero := by
  unfold haltedAuth; infer_instance

/-- The record lives in the base. -/
instance hartHalted_hasRank (j : ThreadId) (g : Nat) (h : HartId) :
    HasRank (hartHalted j g h : iProp B GF) Rank.zero := by
  unfold hartHalted; infer_instance

/-- A halted hart stays halted. -/
instance hartHalted_persistent (j : ThreadId) (g : Nat) (h : HartId) :
    Persistent (hartHalted j g h : iProp B GF) := by
  unfold hartHalted
  infer_instance

/-- Every record `(j, g, h)` holds in the pool: position `j` runs hart `h` of generation `g` at
`halt`. -/
def HaltedIn (tp : ThreadPool Expr) (l : List (ThreadId × Nat × HartId)) : Prop :=
  ∀ j g h, (j, g, h) ∈ l → tp[j]? = some (Expr.hart g h .halt)

/-- A step of a thread keeps the records of the halted harts true in the pool: a halted hart does
not step. -/
theorem HaltedIn.step {tp : ThreadPool Expr} {l : List (ThreadId × Nat × HartId)} {i : ThreadId}
    {σ σ₂ : State} {es' : List Event} {e e₂ : Expr} {efs : List Expr} (hH : HaltedIn tp l)
    (hi : tp[i]? = some e) (hs : primStep (e, σ) es' (e₂, σ₂, efs)) :
    HaltedIn (tp.set i e₂ ++ efs) l := by
  intro j g h hx
  have hj := hH j g h hx
  by_cases hji : j = i
  · subst hji
    rw [hi] at hj
    cases hj
    rw [primStep_hart_halt hs]
    exact List.getElem?_set_append hi
  · have hlt : j < tp.length := List.lt_length_of_getElem? hj
    rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_set_ne (Ne.symm hji)]
    exact hj

/-- The mirror of the halted harts in the pool: the records, each of which holds in the pool. -/
def haltedMirror (tp : ThreadPool Expr) : iProp B GF :=
  iprop(∃ l, haltedAuth l ∗ ⌜HaltedIn tp l⌝)

/-- The mirror lives in the base. -/
instance haltedMirror_hasRank (tp : ThreadPool Expr) :
    HasRank (haltedMirror tp : iProp B GF) Rank.zero := by
  unfold haltedMirror; infer_instance

/-- A step of a thread keeps the mirror of the halted harts. -/
theorem haltedMirror_step {tp : ThreadPool Expr} {i : ThreadId} {σ σ₂ : State}
    {es' : List Event} {e e₂ : Expr} {efs : List Expr} (hi : tp[i]? = some e)
    (hs : primStep (e, σ) es' (e₂, σ₂, efs)) :
    haltedMirror tp ⊢@{iProp B GF} haltedMirror (tp.set i e₂ ++ efs) := by
  unfold haltedMirror
  iintro ⟨%l, Hl, %hl⟩
  iexists l
  iframe Hl
  ipureintro
  exact hl.step hi hs

/-- A hart at `halt` records that it has halted. -/
theorem haltedMirror_record {tp : ThreadPool Expr} {i : ThreadId} {g : Nat} {h : HartId}
    (hi : tp[i]? = some (Expr.hart g h .halt)) :
    haltedMirror tp ⊢@{iProp B GF} |==> (haltedMirror tp ∗ hartHalted i g h) := by
  unfold haltedMirror haltedAuth hartHalted
  iintro ⟨%l, Hl, %hl⟩
  imod monoListAt_auth_update_app [(i, g, h)] $$ Hl with ⟨Hl, Hlb⟩
  ihave #Hn := monoListAt_idx_get l.length
    (show (l ++ [(i, g, h)])[l.length]? = some (i, g, h) by simp) $$ Hlb
  imodintro
  isplitl [Hl]
  · iexists l ++ [(i, g, h)]
    iframe Hl
    ipureintro
    intro j g' h' hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hl j g' h' hx
    · obtain ⟨rfl, rfl, rfl⟩ : j = i ∧ g' = g ∧ h' = h := by simpa using hx
      exact hi
  · iexists l.length
    iexact Hn

/-- A record of a halted hart holds in the pool. -/
theorem haltedMirror_lookup {tp : ThreadPool Expr} {j : ThreadId} {g : Nat} {h : HartId} :
    haltedMirror tp ⊢@{iProp B GF} hartHalted j g h -∗ ⌜tp[j]? = some (Expr.hart g h .halt)⌝ := by
  unfold haltedMirror haltedAuth hartHalted
  iintro ⟨%l, Hl, %hl⟩ ⟨%n, Hn⟩
  ihave %hn := monoListAt_auth_idx_lookup $$ [$Hl $Hn]
  ipureintro
  exact hl j g h (List.mem_of_getElem? hn)

end Records

/-! ## The ledger and the state interpretation -/

/-! ### The fairness part of a hart's entry

See `docs/toymach.md`, §6. -/

section HartFair

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [Model.ModelIn Idx B]

/-- The assumptions whose counts a thread's weakest precondition holds: those the thread owns,
but its own progress assumption `progress i`, whose count a hart's entry in the ledger holds. -/
abbrev ThOwns (i : ThreadId) : Idx → Prop := fun f => f.owner = i ∧ f ≠ .progress i

/-- What a hart's step that lands below frees, of each obligation of the bill: one unit that pays
the step, and the fuel of the next package (one unit per credit). -/
abbrev hartUnit : Measure := 1 + 1 * ▽

/-- What a hart's step that the ledger does not pay costs, of each obligation of the bill: the
rank of any program, scaled by `hartUnit`, and a `hartUnit`. -/
abbrev hartLarge : Measure := hartUnit * ℵ + hartUnit

open Iris.Std in
/-- The package `P` releases one unit of each obligation of `D` per credit, at some layer. -/
def Covers (P : OblMap (Layer × Measure)) (D : OblIds) : Prop :=
  ∀ k ∈ D, ∃ ℓ, PartialMap.get? P k = some (ℓ, 1)

/-- A fairness witness of `progress j` at the count `n`, with a package that releases one unit of
each obligation of `D` per credit. -/
def hartWit (j : ThreadId) (n : Nat) (D : OblIds) : iProp B GF :=
  iprop(∃ (kw : FairWitId) (α : Fuel) (P : OblMap (Layer × Measure)),
    Fair.wit kw (.progress j) n ∗ Fair.fuels kw α P ∗ ⌜Covers P D⌝)

/-- The fairness part of hart `j`'s entry at the bill `D`: the count `n` of `progress j`, a reserve
of one unit of each obligation of `D`, and a witness of `progress j` at `n` with its package, or
the fuel of the next package. -/
def hartFair (j : ThreadId) (D : OblIds) : iProp B GF :=
  iprop(∃ n : Nat, Fair.count (.progress j) n ∗ Obl.fuels D 1 ∗
    (hartWit j n D ∨ Obl.fuels D (1 * ▽)))

/-- The fairness part with a witness at the count, as it is in front of a step. -/
def hartFresh (j : ThreadId) (D : OblIds) : iProp B GF :=
  iprop(∃ n : Nat, Fair.count (.progress j) n ∗ Obl.fuels D 1 ∗ hartWit j n D)

/-- The witness lives in the base. -/
instance hartWit_hasRank (j : ThreadId) (n : Nat) (D : OblIds) :
    HasRank (hartWit j n D : iProp B GF) Rank.zero := by
  unfold hartWit; infer_instance

/-- The fairness part lives in the base. -/
instance hartFair_hasRank (j : ThreadId) (D : OblIds) :
    HasRank (hartFair j D : iProp B GF) Rank.zero := by
  unfold hartFair; infer_instance

/-- The fairness part with a witness is a fairness part. -/
theorem hartFresh_fair (j : ThreadId) (D : OblIds) :
    hartFresh j D ⊢@{iProp B GF} hartFair j D := by
  unfold hartFresh hartFair
  iintro ⟨%e, Hc, Hr, Hw⟩
  iexists e
  iframe Hc Hr
  ileft
  iexact Hw

open Iris.Std in
/-- A package that covers a bill and releases a unit of a new obligation covers the bill with it. -/
theorem covers_insert {P : OblMap (Layer × Measure)} {D S : OblIds} (h : Covers P D) (k : OblId)
    (ℓ : Layer) (hS : ∀ k', k' ∈ S → k' = k ∨ k' ∈ D) : Covers (P.insert k (ℓ, 1)) S := by
  intro k' hk'
  rw [OblMap.insert_eq, LawfulPartialMap.get?_insert]
  by_cases hkk : k = k'
  · exact ⟨ℓ, by simp only [hkk, ↓reduceIte]⟩
  · simp only [hkk, ↓reduceIte]
    rcases hS k' hk' with h' | h'
    · exact absurd h'.symm hkk
    · exact h k' h'

/-- A package that covers a bill covers its subsets. -/
theorem covers_subset {P : OblMap (Layer × Measure)} {D D' : OblIds} (h : Covers P D)
    (hD : ∀ k, k ∈ D' → k ∈ D) : Covers P D' :=
  fun k hk => h k (hD k hk)

/-- The fuel of the next package fills a witness's package, which then covers the bill. -/
theorem hartPackage_fill (kw : FairWitId) (α : Fuel) (D : OblIds) :
    ∀ P : OblMap (Layer × Measure), Fair.fuels kw α P ⊢@{iProp B GF} Obl.fuels D (1 * ▽) ==∗
      ∃ P', Fair.fuels kw α P' ∗ ⌜Covers P' D⌝ := by
  induction D using Iris.Std.FiniteSet.set_ind with
  | hemp =>
    intro P
    iintro HF -
    imodintro
    iexists P
    iframe HF
    ipureintro
    intro k hk
    exact absurd hk Iris.Std.LawfulSet.mem_empty
  | hadd k D hk ih =>
    unfold Obl.fuels at ih ⊢
    intro P
    iintro HF Hf
    icases (BigSepS.bigSepS_insert hk).1 $$ Hf with ⟨⟨%ℓ, Hk⟩, Hf⟩
    imod ih P $$ HF Hf with ⟨%P', HF, %hP'⟩
    imod Fair.fuels_add kw α P' k ℓ 1 $$ HF Hk with HF
    imodintro
    iexists _
    iframe HF
    ipureintro
    exact covers_insert hP' k ℓ fun k' hk' => Iris.Std.LawfulSet.mem_insert.1 hk'

open Iris.Std in
/-- A package that covers the bill releases a unit of each of its obligations. -/
theorem hartPackage_release (D : OblIds) :
    ∀ P : OblMap (Layer × Measure), Covers P D →
      ([∗map] g ↦ lm ∈ P, Obl.fuel g lm.1 lm.2) ⊢@{iProp B GF} Obl.fuels D 1 := by
  induction D using FiniteSet.set_ind with
  | hemp =>
    intro P _
    iintro -
    iapply Obl.fuels_empty
  | hadd k D hk ih =>
    unfold Obl.fuels at ih ⊢
    intro P hP
    obtain ⟨ℓ, hl⟩ := hP k (LawfulSet.mem_insert.2 (Or.inl rfl))
    have hP' : Covers (PartialMap.delete P k) D := fun k' hk' => by
      obtain ⟨ℓ', h'⟩ := hP k' (LawfulSet.mem_insert.2 (Or.inr hk'))
      refine ⟨ℓ', ?_⟩
      have hne : k ≠ k' := fun h => hk (h ▸ hk')
      rw [LawfulPartialMap.get?_delete]
      simp only [hne, ↓reduceIte]
      exact h'
    iintro HP
    icases (BigSepM.bigSepM_delete hl).1 $$ HP with ⟨Hk, HP⟩
    ihave HD := ih _ hP' $$ HP
    iapply (BigSepS.bigSepS_insert hk).2
    iframe HD
    iexists ℓ
    iexact Hk

/-- A blocked store's payment comes back: a credit of the witness releases its package, which
refills the reserve. -/
theorem hartPackage_refill (kw : FairWitId) (α : Fuel) (P : OblMap (Layer × Measure))
    (D : OblIds) (hP : Covers P D) :
    Fair.fuels kw α P ⊢@{iProp B GF} Fair.cred kw 1 ==∗ ∃ α₀ : Fuel, Fair.fuels kw α₀ P ∗
      Obl.fuels D 1 := by
  iintro HF Hc
  imod Fair.fuels_decr kw α P $$ HF Hc with ⟨%α₀, -, HF, HP⟩
  imodintro
  iexists α₀
  iframe HF
  iapply hartPackage_release D P hP $$ HP

/-- The refresh in front of a hart's step: the fairness part gets a witness of `progress j` at its
count. -/
theorem hartFair_refresh {U : Type 3 → Type 3} [InvIn GF U] {β : Bound Ordinal.{2}}
    {d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF} (n : Nat) (j : ThreadId) (D : OblIds) :
    hartFair j D ⊢@{iProp B GF} mupdBase β d n iprop(|==> hartFresh j D) := by
  unfold hartFair hartFresh
  iintro ⟨%e, Hc, Hr, (Hw | Hf)⟩
  · iapply mupdBase_intro
    imodintro
    iexists e
    iframe Hc Hr Hw
  · ihave #Hg := Fair.count_granted (.progress j) e $$ Hc
    imod Fair.wit_alloc_mupdBase n (.progress j) e $$ Hg with ⟨%kw, %e', %he, #Hw⟩
    icases Fair.wit_count_le kw (.progress j) e' e $$ [$Hw $Hc] with %hle
    obtain rfl : e = e' := Nat.le_antisymm he hle
    iapply mupdBase_intro
    icases Fair.fuels_init kw (.progress j) e $$ Hw with ⟨%α, HF⟩
    imod hartPackage_fill kw α D ∅ $$ HF Hf with ⟨%P, HF, %hP⟩
    imodintro
    iexists e
    iframe Hc Hr
    unfold hartWit
    iexists kw, α, P
    iframe Hw HF
    ipureintro
    exact hP

/-- A hart's step down its program frees a unit that pays the step and the fuel of the next
package. -/
theorem fuels_hartUnit_mul_of_below (D : OblIds) {m m' : Prog} (hb : Prog.Below m' m) :
    Obl.fuels D (hartUnit * ⟪Prog.wellFounded_below, m⟫) ⊢@{iProp B GF}
      |==> (Obl.fuels D (hartUnit * ⟪Prog.wellFounded_below, m'⟫) ∗ Obl.fuels D 1 ∗
        Obl.fuels D (1 * ▽)) := by
  unfold Obl.fuels
  refine (BigSepS.bigSepS_mono_of_forall fun k => ?_).trans
    ((BigSepS.bigSepS_bupd _ _).trans
      (BIUpdate.mono (BigSepS.bigSepS_sep.1.trans (sep_mono_right BigSepS.bigSepS_sep.1))))
  iintro ⟨%ℓ, H⟩
  imod Obl.fuel_mul k ℓ hartUnit (Measure.rep_embed_lt ℓ Prog.wellFounded_below hb) $$ H
    with ⟨H, H₁⟩
  icases (Obl.fuel_add k ℓ 1 (1 * ▽)).1 $$ H₁ with ⟨H₁, H₂⟩
  imodintro
  isplitl [H]
  · iexists ℓ
    iexact H
  isplitl [H₁]
  · iexists ℓ
    iexact H₁
  · iexists ℓ
    iexact H₂

/-- The large unit, scaled by `hartUnit`, is at least the large unit. -/
theorem rep_large_le_rep_hartUnit_mul_large (ℓ : Layer) :
    Measure.rep ℓ ℵ ≤ Measure.rep ℓ (hartUnit * ℵ) := by
  rw [Measure.rep_mul, Measure.rep_add, Measure.rep_ofNat]
  have h := Ordinals.Ordinal.jmul_le_jmul (Ordinals.Ordinal.le_self_nadd (1 : Fuel)
    (Measure.rep ℓ (1 * ▽))) (Ordinals.Ordinal.le_refl (Measure.rep ℓ ℵ))
  rwa [Ordinals.Ordinal.one_jmul] at h

/-- `hartLarge` pays a hart's step to any program: the rank of the new program, a unit that pays
the step, and the fuel of the next package. -/
theorem fuels_hartUnit_mul_of_hartLarge (D : OblIds) (m' : Prog) :
    Obl.fuels D hartLarge ⊢@{iProp B GF}
      |==> (Obl.fuels D (hartUnit * ⟪Prog.wellFounded_below, m'⟫) ∗ Obl.fuels D 1 ∗
        Obl.fuels D (1 * ▽)) := by
  unfold Obl.fuels
  refine (BigSepS.bigSepS_mono_of_forall fun k => ?_).trans
    ((BigSepS.bigSepS_bupd _ _).trans
      (BIUpdate.mono (BigSepS.bigSepS_sep.1.trans (sep_mono_right BigSepS.bigSepS_sep.1))))
  iintro ⟨%ℓ, H⟩
  icases (Obl.fuel_add k ℓ (hartUnit * ℵ) hartUnit).1 $$ H with ⟨H, H₁⟩
  imod Obl.fuel_mono k ℓ (μ₁ := hartUnit * ⟪Prog.wellFounded_below, m'⟫) (by
    rw [Measure.rep_mul, Measure.rep_mul]
    exact Ordinals.Ordinal.jmul_le_jmul Ordinals.Ordinal.le_rfl
      (Ordinals.Ordinal.le_of_lt (Measure.rep_embed_lt_rep_large ℓ Prog.wellFounded_below m')))
    $$ H with H
  icases (Obl.fuel_add k ℓ 1 (1 * ▽)).1 $$ H₁ with ⟨H₁, H₂⟩
  imodintro
  isplitl [H]
  · iexists ℓ
    iexact H
  isplitl [H₁]
  · iexists ℓ
    iexact H₁
  · iexists ℓ
    iexact H₂

/-- Down its program the rank pays a hart's step; otherwise `hartLarge` of each obligation of the
bill does. -/
theorem fuels_hartUnit_mul_step {D : OblIds} {m m' : Prog} :
    Obl.fuels D (hartUnit * ⟪Prog.wellFounded_below, m⟫) ⊢@{iProp B GF}
      (⌜Prog.Below m' m⌝ ∨ Obl.fuels D hartLarge) ==∗
      Obl.fuels D (hartUnit * ⟪Prog.wellFounded_below, m'⟫) ∗ Obl.fuels D 1 ∗
        Obl.fuels D (1 * ▽) := by
  iintro HF Hp
  icases Hp with (%hb | Hl)
  · iapply fuels_hartUnit_mul_of_below D hb $$ HF
  · iapply fuels_hartUnit_mul_of_hartLarge D m' $$ Hl

/-- A new obligation's `hartUnit` gives a unit to the reserve and the fuel of the package. -/
theorem hartFair_insert (j : ThreadId) (D : OblIds) (k : OblId) (ℓ : Layer) :
    hartFair j D ⊢@{iProp B GF} Obl.fuel k ℓ hartUnit ==∗ hartFair j (D.insert k) := by
  unfold hartFair hartWit
  iintro ⟨%e, Hc, Hr, Hw⟩ Hk
  icases (Obl.fuel_add k ℓ 1 (1 * ▽)).1 $$ Hk with ⟨H₁, H₂⟩
  ihave Hr := Obl.fuels_insert D k ℓ 1 $$ H₁ Hr
  icases Hw with (⟨%kw, %α, %P, #Hw, HF, %hP⟩ | Hf)
  · imod Fair.fuels_add kw α P k ℓ 1 $$ HF H₂ with HF
    imodintro
    iexists e
    iframe Hc Hr
    ileft
    iexists kw, α, _
    iframe Hw HF
    ipureintro
    exact covers_insert hP k ℓ fun _ hk' => OblIds.mem_insert.1 hk'
  · imodintro
    iexists e
    iframe Hc Hr
    iright
    iapply Obl.fuels_insert D k ℓ _ $$ H₂ Hf

/-- The fairness part drops an obligation that leaves the bill. -/
theorem hartFair_erase (j : ThreadId) (D : OblIds) (k : OblId) :
    hartFair j D ⊢@{iProp B GF} hartFair j (D.erase k) := by
  unfold hartFair hartWit
  iintro ⟨%e, Hc, Hr, Hw⟩
  iexists e
  iframe Hc
  isplitl [Hr]
  · iapply Obl.fuels_erase $$ Hr
  icases Hw with (⟨%kw, %α, %P, #Hw, HF, %hP⟩ | Hf)
  · ileft
    iexists kw, α, P
    iframe Hw HF
    ipureintro
    exact covers_subset hP fun k' hk' => (Std.ExtTreeSet.mem_erase.mp hk').2
  · iright
    iapply Obl.fuels_erase $$ Hf

/-- The count of `progress j` is the fairness part at the empty bill. -/
theorem hartFair_empty (j : ThreadId) (n : Nat) :
    Fair.count (.progress j) n ⊢@{iProp B GF} hartFair j ∅ := by
  unfold hartFair
  iintro Hc
  iexists n
  iframe Hc
  isplitr
  · iapply Obl.fuels_empty
  iright
  iapply Obl.fuels_empty

/-- The count of `progress i` comes from the hart's entry, the other counts from its weakest
precondition. -/
theorem countsOn_merge_hart (i : ThreadId) (c : Idx → Nat) (n : Nat) :
    Fair.count (.progress i) n ∗ Fair.countsOn (ThOwns i) c ⊢@{iProp B GF}
      Fair.countsOn (fun f : Idx => f.owner = i)
        (fun f => if f = .progress i then n else c f) :=
  Fair.countsOn_insert (S := fun f : Idx => f.owner = i) rfl (by simp)
    (fun g hg => by simp [hg])

/-- After a step, the count of `progress i` goes back to the hart's entry, the other counts to its
weakest precondition. -/
theorem countsOn_split_hart (i : ThreadId) (c d : Idx → Nat) (n : Nat) :
    Fair.countsOn (fun f : Idx => f.owner = i)
        (fun f => (if f = .progress i then n else c f) + d f) ⊢@{iProp B GF}
      Fair.count (.progress i) (n + d (.progress i)) ∗
        Fair.countsOn (ThOwns i) (fun f => c f + d f) := by
  refine (Fair.countsOn_take (S := fun f : Idx => f.owner = i) (f := .progress i) rfl).1.trans
    (sep_mono (BiEntails.of_eq (by simp)).1 (Fair.countsOn_congr (fun _ => Iff.rfl) ?_).1)
  intro g hg
  simp [hg.2]

/-- A step that grants nothing to `progress i` leaves its count. -/
theorem count_grants_zero {i : ThreadId} {n : Nat} {d : Idx → Nat} (h : d (.progress i) = 0) :
    Fair.count (.progress i) (n + d (.progress i)) ⊢@{iProp B GF}
      Fair.count (.progress i) n := by
  rw [h, Nat.add_zero]

/-- The fairness part holds the count of `progress j`. -/
theorem hartFair_count (j : ThreadId) (D : OblIds) :
    hartFair j D ⊢@{iProp B GF} ∃ n, Fair.count (.progress j) n := by
  unfold hartFair
  iintro ⟨%e, Hc, -, -⟩
  iexists e
  iexact Hc

end HartFair

section Ledger

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [Model.ModelIn Idx B]
  [ToyIn B]

/-- The entry of thread `j`, running `e`, in the ledger, at the bill `D`: the bill, fuel of each
of its obligations at the rank of the program, scaled by `hartUnit` for a hart, and a hart's
fairness part `hartFair`; the power thread's entry holds the other half of its record. -/
def ledgerEntry (j : ThreadId) (e : Expr) (D : OblIds) : iProp B GF :=
  match e with
  | .power => iprop(thCarriers j ∅ ∗ billIs j D)
  | .hart _ _ m => iprop(thCarriers j D ∗ Obl.fuels D (hartUnit * ⟪Prog.wellFounded_below, m⟫) ∗
      hartFair j D)
  | .dev _ m => iprop(thCarriers j D ∗ Obl.fuels D ⟪DevProg.wellFounded_below, m⟫)

/-- An entry lives in the base. -/
instance ledgerEntry_hasRank (j : ThreadId) (e : Expr) (D : OblIds) :
    HasRank (ledgerEntry j e D : iProp B GF) Rank.zero := by
  cases e <;> unfold ledgerEntry <;> infer_instance

/-- The entry of the power thread: its empty bill and the other half of its record. -/
theorem ledgerEntry_power (j : ThreadId) (D : OblIds) :
    ledgerEntry (B := B) (GF := GF) j .power D = iprop(thCarriers j ∅ ∗ billIs j D) := rfl

/-- The entry of a hart: its bill, the fuel at the rank of its program and its fairness part. -/
theorem ledgerEntry_hart (j : ThreadId) (g : Nat) (h : HartId) (m : Prog) (D : OblIds) :
    ledgerEntry (B := B) (GF := GF) j (.hart g h m) D =
      iprop(thCarriers j D ∗ Obl.fuels D (hartUnit * ⟪Prog.wellFounded_below, m⟫) ∗
        hartFair j D) := rfl

/-- The entry of a device thread: its bill and the fuel at the rank of its program. -/
theorem ledgerEntry_dev (j : ThreadId) (g : Nat) (m : DevProg) (D : OblIds) :
    ledgerEntry (B := B) (GF := GF) j (.dev g m) D =
      iprop(thCarriers j D ∗ Obl.fuels D ⟪DevProg.wellFounded_below, m⟫) := rfl

/-- The entry of a thread other than the power thread at the empty bill, from the bill and, for a
hart, the count of its progress. -/
theorem ledgerEntry_empty (j : ThreadId) (e : Expr) (he : e ≠ .power) (n : Nat) :
    thCarriers j ∅ ∗ Fair.count (.progress j) n ⊢@{iProp B GF} ledgerEntry j e ∅ := by
  cases e with
  | power => exact absurd rfl he
  | hart g h m =>
    rw [ledgerEntry_hart]
    iintro ⟨H, Hc⟩
    iframe H
    isplitr
    · iapply Obl.fuels_empty
    iapply hartFair_empty $$ Hc
  | dev g m =>
    rw [ledgerEntry_dev]
    iintro ⟨H, -⟩
    iframe H
    iapply Obl.fuels_empty

/-- The entry of a device thread at the empty bill, from the bill. -/
theorem ledgerEntry_dev_empty (j : ThreadId) (g : Nat) (m : DevProg) :
    thCarriers j ∅ ⊢@{iProp B GF} ledgerEntry j (.dev g m) ∅ := by
  rw [ledgerEntry_dev]
  iintro H
  iframe H
  iapply Obl.fuels_empty

/-- A hart's entry holds its bill and the count of its progress. -/
theorem ledgerEntry_hart_count (j : ThreadId) (g : Nat) (h : HartId) (m : Prog) (D : OblIds) :
    ledgerEntry j (.hart g h m) D ⊢@{iProp B GF}
      thCarriers j D ∗ ∃ n, Fair.count (.progress j) n := by
  rw [ledgerEntry_hart]
  iintro ⟨HD, -, Hf⟩
  iframe HD
  iapply hartFair_count $$ Hf

/-- `hartLarge` of a new obligation gives its fuel at the rank of the thread's program and, for a
hart, its fairness part's share. -/
theorem ledgerEntry_insert {j : ThreadId} {e : Expr} {D : OblIds} (he : e ≠ .power) :
    ledgerEntry j e D ⊢@{iProp B GF} thCarriers j D ∗
      ∀ k ℓ, thCarriers j (D.insert k) -∗ Obl.fuel k ℓ hartLarge ==∗
        ledgerEntry j e (D.insert k) := by
  cases e with
  | power => exact absurd rfl he
  | hart g h m =>
    simp only [ledgerEntry_hart]
    iintro ⟨HD, HF, Hf⟩
    iframe HD
    iintro %k %ℓ HD Hk
    icases (Obl.fuel_add k ℓ (hartUnit * ℵ) hartUnit).1 $$ Hk with ⟨Hk, Hu⟩
    imod Obl.fuel_mono k ℓ (μ₁ := hartUnit * ⟪Prog.wellFounded_below, m⟫) (by
      rw [Measure.rep_mul, Measure.rep_mul]
      exact Ordinals.Ordinal.jmul_le_jmul Ordinals.Ordinal.le_rfl
        (Ordinals.Ordinal.le_of_lt (Measure.rep_embed_lt_rep_large ℓ Prog.wellFounded_below m)))
      $$ Hk with Hk
    imod hartFair_insert j D k ℓ $$ Hf Hu with Hf
    imodintro
    iframe HD Hf
    iapply Obl.fuels_insert D k ℓ $$ Hk HF
  | dev g m =>
    simp only [ledgerEntry_dev]
    iintro ⟨HD, HF⟩
    iframe HD
    iintro %k %ℓ HD Hk
    icases (Obl.fuel_add k ℓ (hartUnit * ℵ) hartUnit).1 $$ Hk with ⟨Hk, -⟩
    imod Obl.fuel_mono k ℓ (μ₁ := ℵ) (rep_large_le_rep_hartUnit_mul_large ℓ) $$ Hk with Hk
    imod Obl.fuel_large k ℓ DevProg.wellFounded_below m $$ Hk with ⟨Hk, -⟩
    imodintro
    iframe HD
    iapply Obl.fuels_insert D k ℓ $$ Hk HF

/-- An entry gives its bill and takes it back without an obligation. -/
theorem ledgerEntry_erase {j : ThreadId} {e : Expr} {D : OblIds} (he : e ≠ .power) (k : OblId) :
    ledgerEntry j e D ⊢@{iProp B GF} thCarriers j D ∗
      (thCarriers j (D.erase k) -∗ ledgerEntry j e (D.erase k)) := by
  cases e with
  | power => exact absurd rfl he
  | hart g h m =>
    simp only [ledgerEntry_hart]
    iintro ⟨HD, HF, Hf⟩
    iframe HD
    iintro HD
    iframe HD
    isplitl [HF]
    · iapply Obl.fuels_erase $$ HF
    · iapply hartFair_erase $$ Hf
  | dev g m =>
    simp only [ledgerEntry_dev]
    iintro ⟨HD, HF⟩
    iframe HD
    iintro HD
    iframe HD
    iapply Obl.fuels_erase $$ HF

/-- A device's step down its program, or one paid by the large unit of each obligation, frees a unit
of each obligation and closes the entry at the new program. -/
theorem ledgerEntry_dev_step {j : ThreadId} {g : Nat} {m m' : DevProg} {D : OblIds} :
    ledgerEntry j (.dev g m) D ⊢@{iProp B GF} (⌜DevProg.Below m' m⌝ ∨ Obl.fuels D ℵ) ==∗
      thCarriers j D ∗ Obl.fuels D 1 ∗ (thCarriers j D -∗ ledgerEntry j (.dev g m') D) := by
  rw [ledgerEntry_dev, ledgerEntry_dev]
  iintro ⟨HD, HF⟩ Hp
  icases Hp with (%hb | Hl)
  · imod Obl.fuels_embed D DevProg.wellFounded_below hb $$ HF with ⟨HF, H₁⟩
    imodintro
    iframe HD H₁
    iintro HD
    iframe HD HF
  · imod Obl.fuels_large D DevProg.wellFounded_below m' $$ Hl with ⟨HF', H₁⟩
    imodintro
    iframe HD H₁
    iintro HD
    iframe HD HF'

/-! ### The ledger -/

/-- The assumptions whose counts the weakest precondition of thread `j`, running `e`, holds:
`ThOwns j` for a hart, whose entry holds the count of `progress j`, and all those `j` owns
otherwise. -/
def WpOwns (j : ThreadId) : Expr → Idx → Prop
  | .hart _ _ _ => ThOwns j
  | _ => fun f => f.owner = j

open Iris.Std in
/-- The ledger of a pool: the records of the bills, none yet for the threads not yet forked; for
every thread, half of the record of its bill and its entry at that bill; and the counts of the
threads not yet forked. -/
def ledger (tp : ThreadPool Expr) : iProp B GF :=
  iprop((∃ M : ThreadMap OblIds, billsAuth M ∗
      ⌜∀ j, tp.length ≤ j → PartialMap.get? M j = none⌝) ∗
    ([∗list] j ↦ e ∈ tp, ∃ D, billIs j D ∗ ledgerEntry j e D) ∗
    Fair.countsOn (fun f : Idx => tp.length ≤ f.owner) fun _ => 0)

/-- The ledger lives in the base. -/
instance ledger_hasRank (tp : ThreadPool Expr) : HasRank (ledger tp : iProp B GF) Rank.zero := by
  unfold ledger; infer_instance

open Iris.Std in
/-- The ledger reads a thread's half of its record: the thread is in the pool, and is not the power
thread. -/
theorem ledger_lookup {tp : ThreadPool Expr} {j : ThreadId} {D : OblIds} :
    ledger tp ⊢@{iProp B GF} billIs j D -∗ ⌜∃ e, tp[j]? = some e ∧ e ≠ .power⌝ := by
  unfold ledger billsAuth
  iintro ⟨⟨%M, Ha, %hM⟩, Hl, -⟩ Hb
  ihave %hj := ghostMapAt_lookup $$ [$Ha Hb]
  · unfold billIs
    iexact Hb
  have hlt : j < tp.length := by
    refine Nat.lt_of_not_le fun hle => ?_
    rw [hM j hle] at hj
    simp at hj
  obtain ⟨e, he⟩ : ∃ e, tp[j]? = some e := ⟨_, List.getElem?_eq_getElem hlt⟩
  icases (BigSepL.bigSepL_lookup_acc he).mp $$ Hl with ⟨⟨%D₀, Hb₀, He⟩, -⟩
  cases e with
  | power =>
    rw [ledgerEntry_power]
    icases He with ⟨-, Hb₁⟩
    iexfalso
    iapply billIs_three j D₀ D $$ Hb₀ Hb₁ Hb
  | hart g h m =>
    ipureintro
    exact ⟨_, he, nofun⟩
  | dev g m =>
    ipureintro
    exact ⟨_, he, nofun⟩

open Iris.Std in
/-- Opens the ledger at a thread's entry, and closes it after a step of the thread that forks
nothing, at any bill. -/
theorem ledger_acc {tp : ThreadPool Expr} {i : ThreadId} {e : Expr} {D : OblIds}
    (hi : tp[i]? = some e) :
    ledger tp ⊢@{iProp B GF} billIs i D -∗ ledgerEntry i e D ∗
      ∀ e' D', ledgerEntry i e' D' ==∗ ledger (tp.set i e') ∗ billIs i D' := by
  have hlt : i < tp.length := (List.getElem?_eq_some_iff.1 hi).1
  unfold ledger
  iintro ⟨⟨%M, Ha, %hM⟩, Hl, Hc⟩ Hb
  icases (BigSepL.bigSepL_lookup_acc hi).mp $$ Hl with ⟨⟨%D₀, Hb₀, He⟩, Hl⟩
  ihave %h := billIs_agree _ _ _ $$ Hb Hb₀
  subst h
  iframe He
  iintro %e' %D' He
  imod billIs_update _ _ _ _ D' $$ Ha Hb Hb₀ with ⟨Ha, Hb, Hb₀⟩
  imodintro
  iframe Hb
  rw [List.length_set]
  iframe Hc
  isplitl [Ha]
  · iexists _
    iframe Ha
    ipureintro
    intro j hj
    rw [get?_insert_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hj))]
    exact hM j hj
  · iapply Hl
    iexists D'
    iframe Hb₀ He

/-- Opens the ledger at the power thread's entry, which holds its empty bill, and closes it. -/
theorem ledger_acc_power {tp : ThreadPool Expr} {i : ThreadId} (hi : tp[i]? = some .power) :
    ledger tp ⊢@{iProp B GF} thCarriers i ∅ ∗ (thCarriers i ∅ -∗ ledger (tp.set i .power)) := by
  unfold ledger
  iintro ⟨HM, Hl, Hc⟩
  icases (BigSepL.bigSepL_lookup_acc hi).mp $$ Hl with ⟨⟨%D₀, Hb₀, He⟩, Hl⟩
  rw [ledgerEntry_power]
  icases He with ⟨He, Hb₁⟩
  iframe He
  iintro He
  rw [List.length_set]
  iframe HM Hc
  iapply Hl
  iexists D₀
  rw [ledgerEntry_power]
  iframe Hb₀ He Hb₁

/-- A hart's entry takes the count of `progress j`; the thread keeps the other counts. -/
theorem ledgerEntry_fork (j : ThreadId) (e : Expr) (he : e ≠ .power) :
    thCarriers j ∅ ∗ Fair.countsOn (fun f : Idx => f.owner = j) (fun _ => 0) ⊢@{iProp B GF}
      ledgerEntry j e ∅ ∗ Fair.countsOn (WpOwns j e) (fun _ => 0) := by
  cases e with
  | power => exact absurd rfl he
  | hart g h m =>
    change _ ⊢ _ ∗ Fair.countsOn (ThOwns j) (fun _ => 0)
    iintro ⟨HG, Hc⟩
    icases (Fair.countsOn_take (S := fun f : Idx => f.owner = j) (f := .progress j) rfl).1 $$ Hc
      with ⟨Hp, Hc⟩
    iframe Hc
    iapply ledgerEntry_empty j (.hart g h m) nofun 0
    iframe HG Hp
  | dev g m =>
    change _ ⊢ _ ∗ Fair.countsOn (fun f : Idx => f.owner = j) (fun _ => 0)
    iintro ⟨HG, Hc⟩
    iframe Hc
    iapply ledgerEntry_dev_empty $$ HG

open Iris.Std in
/-- A forked thread's entry and record, with its counts taken from those of the threads not yet
forked. -/
theorem ledger_snoc (tp : ThreadPool Expr) (e : Expr) (he : e ≠ .power) :
    ledger tp ∗ thCarriers tp.length ∅ ⊢@{iProp B GF} |==>
      (ledger (tp ++ [e]) ∗ Fair.countsOn (WpOwns tp.length e) (fun _ => 0) ∗
        billIs tp.length ∅) := by
  unfold ledger
  iintro ⟨⟨⟨%M, Ha, %hM⟩, Hl, Hc⟩, HG⟩
  imod billIs_alloc M tp.length ∅ (hM _ (Nat.le_refl _)) $$ Ha with ⟨Ha, Hb, Hb'⟩
  icases (Fair.countsOn_le_owner Idx.owner tp.length fun _ => 0).1 $$ Hc with ⟨Hc₀, Hc⟩
  icases ledgerEntry_fork tp.length e he $$ [HG Hc₀] with ⟨He, Hc₀⟩
  · iframe HG Hc₀
  imodintro
  rw [List.length_append, List.length_singleton]
  iframe Hc Hc₀ Hb'
  isplitl [Ha]
  · iexists _
    iframe Ha
    ipureintro
    intro j hj
    rw [get?_insert_ne (show tp.length ≠ j by omega)]
    exact hM j (by omega)
  iapply BigSepL.bigSepL_snoc.mpr
  iframe Hl
  iexists ∅
  iframe Hb He

/-- The forked threads' entries and records, with their counts taken from those of the threads
not yet forked. -/
theorem ledger_append (tp efs : ThreadPool Expr) (he : ∀ e ∈ efs, e ≠ .power) :
    ledger tp ∗ ([∗list] j ∈ List.range efs.length, thCarriers (tp.length + j) ∅) ⊢@{iProp B GF}
      |==> (ledger (tp ++ efs) ∗ [∗list] j ↦ e ∈ efs,
        Fair.countsOn (WpOwns (tp.length + j) e) (fun _ => 0) ∗ billIs (tp.length + j) ∅) := by
  induction efs generalizing tp with
  | nil =>
    rw [List.append_nil, List.length_nil, List.range_zero]
    iintro ⟨Hl, -⟩
    imodintro
    iframe Hl
    iapply BigSepL.bigSepL_nil.mpr
    iempintro
  | cons e efs ih =>
    rw [List.length_cons, List.range_succ_eq_map,
      show tp ++ e :: efs = (tp ++ [e]) ++ efs by simp]
    iintro ⟨Hl, Hs⟩
    icases BigSepL.bigSepL_cons.mp $$ Hs with ⟨HG, Hs⟩
    imod ledger_snoc tp e (he e List.mem_cons_self) $$ [Hl HG] with ⟨Hl, Hc₀, Hb₀⟩
    · iframe Hl
      rw [Nat.add_zero]
      iexact HG
    imod ih _ (fun e' he' => he e' (List.mem_cons_of_mem e he')) $$ [Hl Hs] with ⟨Hl, Hcs⟩
    · iframe Hl
      rw [List.length_append, List.length_singleton]
      iapply BigSepL.bigSepL_mono_of_forall _ $$ [Hs]
      · intro _ j
        rw [Nat.add_assoc, Nat.add_comm 1 j]
      · iapply (BiEntails.of_eq (BigSepL.bigSepL_map Nat.succ)).mp $$ Hs
    imodintro
    iframe Hl
    iapply BigSepL.bigSepL_cons.mpr
    rw [Nat.add_zero]
    iframe Hc₀ Hb₀
    rw [List.length_append, List.length_singleton]
    iapply BigSepL.bigSepL_mono_of_forall _ $$ Hcs
    intro j _
    rw [Nat.add_assoc, Nat.add_comm 1 j]

end Ledger

/-! ## The program parameters -/

section Program

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [Model.ModelIn Idx B]
  [ToyIn B]

/-- The toy's program parameters: the state interpretation holds the pure facts, the mirrors,
the ledger and the mirror of the halted harts; forked threads have the postcondition `True`. -/
instance toyLProgramG : LProgramG B GF Expr State Event Val where
  stateInterp σ es tp := iprop(⌜StateOk σ es tp⌝ ∗ stateMirrors σ es ∗ ledger tp ∗ haltedMirror tp)
  forkPost _ _ := iprop(True)

/-- The state interpretation, unfolded: the proof mode takes it apart after this rewrite. -/
theorem stateInterp_eq (σ : State) (es : List Event) (tp : ThreadPool Expr) :
    stateInterp (B := B) (GF := GF) σ es tp =
      iprop(⌜StateOk σ es tp⌝ ∗ stateMirrors σ es ∗ ledger tp ∗ haltedMirror tp) :=
  rfl

/-- The state interpretation lives in the base. -/
instance stateInterp_hasRank (σ : State) (es : List Event) (tp : ThreadPool Expr) :
    HasRank (stateInterp (B := B) (GF := GF) σ es tp) Rank.zero := by
  rw [stateInterp_eq]; infer_instance

/-- The toy's program parameters fit at the least rank. -/
instance toyLProgramRank : LProgramRank B GF Expr State Event Val Rank.zero where
  fits_stateInterp _ _ _ := HasRank.fits
  fits_forkPost _ _ := fits_true _

/-- The state interpretation reads a record of a halted hart: the pool runs the hart at `halt`. -/
theorem hartHalted_lookup {σ : State} {es : List Event} {tp : ThreadPool Expr} {j : ThreadId}
    {g : Nat} {h : HartId} :
    stateInterp (B := B) (GF := GF) σ es tp ⊢ hartHalted j g h -∗
      ⌜tp[j]? = some (Expr.hart g h .halt)⌝ := by
  rw [stateInterp_eq]
  iintro ⟨-, -, -, Hh⟩ #Hj
  iapply haltedMirror_lookup $$ Hh Hj

/-- A halted hart stays halted: its record guarantees the state atom. -/
theorem guarAt_hartHalted {U : Type 3 → Type 3} [InvIn GF U] [TraceIn Expr State Event B]
    {β : Bound Ordinal.{2}} {d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF}
    {s : Ordinal.{0}} {j : ThreadId} {g : Nat} {h : HartId} :
    ⊢ guarAt β d s (hartHalted j g h : iProp B GF)
      (TrProp.state fun _ tp => tp[j]? = some (Expr.hart g h .halt)) :=
  guarAt_state _ _ fun _ _ _ => by
    iintro ⟨Hs, #Hj⟩
    iapply hartHalted_lookup $$ Hs Hj

end Program

end Lantana.ToyMach

end

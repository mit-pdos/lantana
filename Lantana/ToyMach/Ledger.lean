/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Resources

/-! # ToyMach: the ledger and the state interpretation

The records of the threads' bills and of the halted harts, and the ledger, which has for every
thread its bill and the fuel that pays its steps (for a hart, the fairness part of its entry).
The state interpretation holds the pure facts of the state, a half of each mirror of
`Lantana.ToyMach.Resources`, the ledger and the records of the halted harts; the ranks of these
assertions are in `Lantana.ToyMach.Ranks`.
See `docs/toymach.md`, §6. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode NoStepIndex
open scoped Lantana.Measure
open Iris.ProgramLogic (toVal Language PrimStep)
open Iris.ProgramLogic.PrimStep (primStep)

/-! ## The records of the bills -/

section Bills

variable {Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]
  [ToyGS_gen GS]

/-- Half of the record of thread `j`'s bill: its obligations are `B`.  The ledger holds one half
and the thread's weakest precondition the other. -/
def billIs (j : ThreadId) (B : OblIds) : PROP :=
  ghost_map_elem (ToyGS_gen.billsName GS) (.own (1 : Qp).half) j (⟨B⟩ : BillRecord)

/-- The records of the threads' bills, authoritative. -/
def billsAuth (M : ThreadMap BillRecord) : PROP :=
  ghost_map_auth (ToyGS_gen.billsName GS) (.own 1) M



/-- The whole record of a thread's bill is two halves. -/
private theorem billIs_halves (j : ThreadId) (B : OblIds) :
    ghost_map_elem (ToyGS_gen.billsName GS) (.own 1) j (⟨B⟩ : BillRecord) ⊣⊢@{PROP}
      billIs j B ∗ billIs j B := by
  unfold billIs
  have h := Fractional.fractional (PROP := PROP)
    (Φ := fun q : Qp => ghost_map_elem (ToyGS_gen.billsName GS) (.own q) j (⟨B⟩ : BillRecord))
    (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

theorem billIs_agree (j : ThreadId) (B₁ B₂ : OblIds) :
    billIs (PROP := PROP) j B₁ ⊢ billIs j B₂ -∗ ⌜B₁ = B₂⌝ := by
  unfold billIs
  iintro H₁ H₂
  ihave %h := ghost_map_elem_agree (ToyGS_gen.billsName GS) j _ _ (⟨B₁⟩ : BillRecord) ⟨B₂⟩ $$
    [H₁ H₂]
  · iframe H₁ H₂
  ipureintro
  exact congrArg BillRecord.ids h

/-- The two halves of a thread's record, with the authority, update together. -/
theorem billIs_update (M : ThreadMap BillRecord) (j : ThreadId) (B₁ B₂ B : OblIds) :
    billsAuth (PROP := PROP) M ⊢ billIs j B₁ -∗ billIs j B₂ ==∗
      billsAuth (Iris.Std.PartialMap.insert M j ⟨B⟩) ∗ billIs j B ∗ billIs j B := by
  iintro Ha H₁ H₂
  ihave %h := billIs_agree _ _ _ $$ H₁ H₂
  subst h
  ihave H := (billIs_halves j B₁).2 $$ [H₁ H₂]
  · iframe H₁ H₂
  unfold billsAuth
  imod ghost_map_update (⟨B⟩ : BillRecord) $$ Ha H with ⟨Ha, H⟩
  imodintro
  iframe Ha
  iapply (billIs_halves j B).1 $$ H

/-- A new record, in halves, for a thread that has none. -/
theorem billIs_alloc (M : ThreadMap BillRecord) (j : ThreadId) (B : OblIds)
    (h : Iris.Std.PartialMap.get? M j = none) :
    billsAuth (PROP := PROP) M ⊢ |==>
      (billsAuth (Iris.Std.PartialMap.insert M j ⟨B⟩) ∗ billIs j B ∗ billIs j B) := by
  iintro Ha
  unfold billsAuth
  imod ghost_map_insert j (⟨B⟩ : BillRecord) h $$ Ha with ⟨Ha, H⟩
  imodintro
  iframe Ha
  iapply (billIs_halves j B).1 $$ H

/-- No thread holds a half of a record beside its whole. -/
private theorem billIs_three (j : ThreadId) (B₁ B₂ : OblIds) :
    billIs (PROP := PROP) j B₁ ⊢ billIs j B₁ -∗ billIs j B₂ -∗ False := by
  iintro H₁ H₂ H₃
  ihave H := (billIs_halves j B₁).2 $$ [H₁ H₂]
  · iframe H₁ H₂
  unfold billIs
  ihave %h := ghost_map_elem_ne (ToyGS_gen.billsName GS) j j _ _ _ $$ H H₃
  exact absurd rfl h

end Bills

/-! ## The records of the halted harts -/

section Halted

variable {Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]
  [ToyGS_gen GS]

/-- The records of the halted harts, authoritative: triples of a thread id, a generation and a
hart id. -/
def haltedAuth (l : List (ThreadId × Nat × HartId)) : PROP :=
  MonoList.auth_own (ToyGS_gen.haltedName GS) (.own 1) l

/-- Thread `j` runs hart `h` of generation `g` and has halted (persistent). -/
def hartHalted (j : ThreadId) (g : Nat) (h : HartId) : PROP :=
  iprop(∃ n, MonoList.idx_own (ToyGS_gen.haltedName GS) n (j, g, h))

instance hartHalted_persistent (j : ThreadId) (g : Nat) (h : HartId) :
    Persistent (hartHalted (PROP := PROP) j g h) := by
  unfold hartHalted
  infer_instance


/-- Every record `(j, g, h)` holds in the pool: position `j` runs hart `h` of generation `g` at
`halt`. -/
def HaltedIn (tp : ThreadPool Expr) (l : List (ThreadId × Nat × HartId)) : Prop :=
  ∀ j g h, (j, g, h) ∈ l → tp[j]? = some (Expr.hart g h .halt)

/-- Every step keeps the records: a step of another thread leaves them, a halted hart steps to
itself, and a fork appends to the pool. -/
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
def haltedMirror (tp : ThreadPool Expr) : PROP :=
  iprop(∃ l, haltedAuth l ∗ ⌜HaltedIn tp l⌝)


/-- Every step keeps the mirror of the halted harts. -/
theorem haltedMirror_step {tp : ThreadPool Expr} {i : ThreadId} {σ σ₂ : State}
    {es' : List Event} {e e₂ : Expr} {efs : List Expr} (hi : tp[i]? = some e)
    (hs : primStep (e, σ) es' (e₂, σ₂, efs)) :
    haltedMirror (PROP := PROP) tp ⊢ haltedMirror (tp.set i e₂ ++ efs) := by
  unfold haltedMirror
  iintro ⟨%l, Hl, %hl⟩
  iexists l
  iframe Hl
  ipureintro
  exact hl.step hi hs

/-- A hart at `halt` at position `i` of the pool records that it has halted. -/
theorem haltedMirror_record {tp : ThreadPool Expr} {i : ThreadId} {g : Nat} {h : HartId}
    (hi : tp[i]? = some (Expr.hart g h .halt)) :
    haltedMirror (PROP := PROP) tp ⊢ |==> (haltedMirror tp ∗ hartHalted i g h) := by
  unfold haltedMirror haltedAuth hartHalted
  iintro ⟨%l, Hl, %hl⟩
  imod MonoList.auth_own_update_app _ [(i, g, h)] $$ Hl with ⟨Hl, Hlb⟩
  ihave #Hn := MonoList.idx_own_get _ l.length (i, g, h) (by simp) $$ Hlb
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
    haltedMirror (PROP := PROP) tp ⊢ hartHalted j g h -∗ ⌜tp[j]? = some (Expr.hart g h .halt)⌝ := by
  unfold haltedMirror haltedAuth hartHalted
  iintro ⟨%l, Hl, %hl⟩ ⟨%n, Hn⟩
  ihave %hn := MonoList.auth_idx_lookup _ _ _ _ _ $$ Hl Hn
  ipureintro
  exact hl j g h (List.mem_of_getElem? hn)

end Halted

/-! ## The ledger and the state interpretation -/

/-- The namespace of the toy. -/
def toyN : Namespace := nroot.@"toy"

/-! ### The fairness part of a hart's entry

See `docs/toymach.md`, §6. -/

section HartFair

variable {Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]
  [ModelGS_gen Idx GS]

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
/-- The package `P` releases one unit of each obligation of `B` per credit, at some layer. -/
def Covers (P : OblMap (Layer × Measure)) (B : OblIds) : Prop :=
  ∀ k ∈ B, ∃ ℓ, PartialMap.get? P k = some (ℓ, 1)

/-- A fairness witness of `progress j` at the count `e`, with a package that releases one unit of
each obligation of `B` per credit. -/
def hartWit (j : ThreadId) (e : Nat) (B : OblIds) : PROP :=
  iprop(∃ (kw : FairWitId) (α : Fuel) (P : OblMap (Layer × Measure)),
    Fair.wit kw (.progress j) e ∗ Fair.fuels kw α P ∗ ⌜Covers P B⌝)

/-- The fairness part of hart `j`'s entry at the bill `B`: the count `e` of `progress j`, a reserve
of one unit of each obligation of `B`, and a witness of `progress j` at `e` with its package, or
the fuel of the next package. -/
def hartFair (j : ThreadId) (B : OblIds) : PROP :=
  iprop(∃ e : Nat, Fair.count (.progress j) e ∗ Obl.fuels B 1 ∗
    (hartWit j e B ∨ Obl.fuels B (1 * ▽)))

/-- The fairness part with a witness at the count, as it is in front of a step. -/
def hartFresh (j : ThreadId) (B : OblIds) : PROP :=
  iprop(∃ e : Nat, Fair.count (.progress j) e ∗ Obl.fuels B 1 ∗ hartWit j e B)



/-- The fairness part with a witness at the count is the fairness part. -/
theorem hartFresh_fair (j : ThreadId) (B : OblIds) :
    hartFresh (PROP := PROP) j B ⊢ hartFair j B := by
  unfold hartFresh hartFair
  iintro ⟨%e, Hc, Hr, Hw⟩
  iexists e
  iframe Hc Hr
  ileft
  iexact Hw

open Iris.Std in
/-- A package with `k` added covers a set whose members are `k` or members of `B`. -/
theorem covers_insert {P : OblMap (Layer × Measure)} {B S : OblIds} (h : Covers P B) (k : OblId)
    (ℓ : Layer) (hS : ∀ k', k' ∈ S → k' = k ∨ k' ∈ B) : Covers (P.insert k (ℓ, 1)) S := by
  intro k' hk'
  rw [OblMap.insert_eq, LawfulPartialMap.get?_insert]
  by_cases hkk : k = k'
  · exact ⟨ℓ, by simp only [hkk, ↓reduceIte]⟩
  · simp only [hkk, ↓reduceIte]
    rcases hS k' hk' with h' | h'
    · exact absurd h'.symm hkk
    · exact h k' h'

/-- A package that covers `B` covers each subset of `B`. -/
theorem covers_subset {P : OblMap (Layer × Measure)} {B B' : OblIds} (h : Covers P B)
    (hB : ∀ k, k ∈ B' → k ∈ B) : Covers P B' :=
  fun k hk => h k (hB k hk)

/-- The fuel of the next package fills a witness's package. -/
theorem hartPackage_fill (kw : FairWitId) (α : Fuel) (B : OblIds) :
    ∀ P : OblMap (Layer × Measure), Fair.fuels (PROP := PROP) kw α P ⊢ Obl.fuels B (1 * ▽) ==∗
      ∃ P', Fair.fuels kw α P' ∗ ⌜Covers P' B⌝ := by
  induction B using Iris.Std.FiniteSet.set_ind with
  | hemp =>
    intro P
    iintro HF -
    imodintro
    iexists P
    iframe HF
    ipureintro
    intro k hk
    exact absurd hk Iris.Std.LawfulSet.mem_empty
  | hadd k B hk ih =>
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
/-- A package that covers `B` releases a unit of each obligation of `B`. -/
theorem hartPackage_release (B : OblIds) :
    ∀ P : OblMap (Layer × Measure), Covers P B →
      ([∗map] g ↦ lm ∈ P, Obl.fuel (PROP := PROP) g lm.1 lm.2) ⊢ Obl.fuels B 1 := by
  induction B using FiniteSet.set_ind with
  | hemp =>
    intro P _
    iintro -
    iapply Obl.fuels_empty
  | hadd k B hk ih =>
    unfold Obl.fuels at ih ⊢
    intro P hP
    obtain ⟨ℓ, hl⟩ := hP k (LawfulSet.mem_insert.2 (Or.inl rfl))
    have hP' : Covers (PartialMap.delete P k) B := fun k' hk' => by
      obtain ⟨ℓ', h'⟩ := hP k' (LawfulSet.mem_insert.2 (Or.inr hk'))
      refine ⟨ℓ', ?_⟩
      have hne : k ≠ k' := fun h => hk (h ▸ hk')
      rw [LawfulPartialMap.get?_delete]
      simp only [hne, ↓reduceIte]
      exact h'
    iintro HP
    icases (BigSepM.bigSepM_delete hl).1 $$ HP with ⟨Hk, HP⟩
    ihave HB := ih _ hP' $$ HP
    iapply (BigSepS.bigSepS_insert hk).2
    iframe HB
    iexists ℓ
    iexact Hk

/-- **A blocked store's payment comes back**: a credit of the witness releases its package, which
refills the reserve; the witness's bound goes down. -/
theorem hartPackage_refill (kw : FairWitId) (α : Fuel) (P : OblMap (Layer × Measure))
    (B : OblIds) (hP : Covers P B) :
    Fair.fuels (PROP := PROP) kw α P ⊢ Fair.cred kw 1 ==∗ ∃ α₀ : Fuel, Fair.fuels kw α₀ P ∗
      Obl.fuels B 1 := by
  iintro HF Hc
  imod Fair.fuels_decr kw α P $$ HF Hc with ⟨%α₀, -, HF, HP⟩
  imodintro
  iexists α₀
  iframe HF
  iapply hartPackage_release B P hP $$ HP

/-- **The refresh**, a base model update in front of a hart's step: the fairness part gets a
witness of `progress j` at its count, whose package the fuel of the next package fills. -/
theorem hartFair_refresh [DecGS PROP K] (n : Nat) (j : ThreadId) (B : OblIds) :
    hartFair (PROP := PROP) j B ⊢ |=[n]=>m |==> hartFresh j B := by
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
    imod hartPackage_fill kw α B ∅ $$ HF Hf with ⟨%P, HF, %hP⟩
    imodintro
    iexists e
    iframe Hc Hr
    unfold hartWit
    iexists kw, α, P
    iframe Hw HF
    ipureintro
    exact hP

/-- A hart's step down its program frees, of each obligation of its bill, a unit that pays the
step and the fuel of the next package. -/
theorem hartRank_below (B : OblIds) {m m' : Prog} (hb : Prog.Below m' m) :
    Obl.fuels (PROP := PROP) B (hartUnit * ⟪Prog.wellFounded_below, m⟫) ⊢
      |==> (Obl.fuels B (hartUnit * ⟪Prog.wellFounded_below, m'⟫) ∗ Obl.fuels B 1 ∗
        Obl.fuels B (1 * ▽)) := by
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

/-- `ℵ` is below `hartUnit * ℵ`. -/
theorem rep_large_le_rep_hartUnit_mul_large (ℓ : Layer) :
    Measure.rep ℓ ℵ ≤ Measure.rep ℓ (hartUnit * ℵ) := by
  rw [Measure.rep_mul, Measure.rep_add, Measure.rep_ofNat]
  have h := Ordinals.Ordinal.jmul_le_jmul (Ordinals.Ordinal.le_self_nadd (1 : Fuel)
    (Measure.rep ℓ (1 * ▽))) (Ordinals.Ordinal.le_refl (Measure.rep ℓ ℵ))
  rwa [Ordinals.Ordinal.one_jmul] at h

/-- A hart's step to any program is paid by `hartLarge` of each obligation of its bill: the rank
of the new program, a unit that pays the step, and the fuel of the next package. -/
theorem hartRank_large (B : OblIds) (m' : Prog) :
    Obl.fuels (PROP := PROP) B hartLarge ⊢
      |==> (Obl.fuels B (hartUnit * ⟪Prog.wellFounded_below, m'⟫) ∗ Obl.fuels B 1 ∗
        Obl.fuels B (1 * ▽)) := by
  unfold Obl.fuels
  refine (BigSepS.bigSepS_mono_of_forall fun k => ?_).trans
    ((BigSepS.bigSepS_bupd _ _).trans
      (BIUpdate.mono (BigSepS.bigSepS_sep.1.trans (sep_mono_right BigSepS.bigSepS_sep.1))))
  iintro ⟨%ℓ, H⟩
  icases (Obl.fuel_add k ℓ (hartUnit * ℵ) hartUnit).1 $$ H with ⟨H, H₁⟩
  imod Obl.fuel_mono k ℓ (μ₁ := hartUnit * ⟪Prog.wellFounded_below, m'⟫) (by
    rw [Measure.rep_mul, Measure.rep_mul]
    exact Ordinals.Ordinal.jmul_le_jmul Ordinals.Ordinal.le_rfl
      (Ordinals.Ordinal.le_of_lt (Measure.rep_large_lt ℓ Prog.wellFounded_below m'))) $$ H with H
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

/-- A hart's step from `m` to `m'` at its rank: below `m`, the rank pays it; otherwise
`hartLarge` of each obligation of the bill does.  Either way the step frees a unit of each
obligation, which pays it, and the fuel of the next package. -/
theorem hartRank_step {B : OblIds} {m m' : Prog} :
    Obl.fuels (PROP := PROP) B (hartUnit * ⟪Prog.wellFounded_below, m⟫) ⊢
      (⌜Prog.Below m' m⌝ ∨ Obl.fuels B hartLarge) ==∗
      Obl.fuels B (hartUnit * ⟪Prog.wellFounded_below, m'⟫) ∗ Obl.fuels B 1 ∗
        Obl.fuels B (1 * ▽) := by
  iintro HF Hp
  icases Hp with (%hb | Hl)
  · iapply hartRank_below B hb $$ HF
  · iapply hartRank_large B m' $$ Hl

/-- A new obligation's `hartUnit` joins the fairness part: a unit to the reserve, and the fuel of
one unit per credit to the package, or to the fuel of the next one. -/
theorem hartFair_insert (j : ThreadId) (B : OblIds) (k : OblId) (ℓ : Layer) :
    hartFair (PROP := PROP) j B ⊢ Obl.fuel k ℓ hartUnit ==∗ hartFair j (B.insert k) := by
  unfold hartFair hartWit
  iintro ⟨%e, Hc, Hr, Hw⟩ Hk
  icases (Obl.fuel_add k ℓ 1 (1 * ▽)).1 $$ Hk with ⟨H₁, H₂⟩
  ihave Hr := Obl.fuels_insert B k ℓ 1 $$ H₁ Hr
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
    iapply Obl.fuels_insert B k ℓ _ $$ H₂ Hf

/-- An obligation leaves the fairness part. -/
theorem hartFair_erase (j : ThreadId) (B : OblIds) (k : OblId) :
    hartFair (PROP := PROP) j B ⊢ hartFair j (B.erase k) := by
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

/-- The fairness part at the empty bill, from the count. -/
theorem hartFair_empty (j : ThreadId) (e : Nat) :
    Fair.count (PROP := PROP) (.progress j) e ⊢ hartFair j ∅ := by
  unfold hartFair
  iintro Hc
  iexists e
  iframe Hc
  isplitr
  · iapply Obl.fuels_empty
  iright
  iapply Obl.fuels_empty

/-- A hart's step hands in the counts of every assumption it owns: those of its weakest
precondition, and the count of `progress i` from its entry. -/
theorem countsOn_merge_hart (i : ThreadId) (c : Idx → Nat) (e : Nat) :
    Fair.count (PROP := PROP) (.progress i) e ∗ Fair.countsOn (ThOwns i) c ⊢
      Fair.countsOn (fun f : Idx => f.owner = i)
        (fun f => if f = .progress i then e else c f) :=
  Fair.countsOn_insert (S := fun f : Idx => f.owner = i) rfl (by simp)
    (fun g hg => by simp [hg])

/-- After the step, the counts come back apart, with the grants `d` of the step added. -/
theorem countsOn_split_hart (i : ThreadId) (c d : Idx → Nat) (e : Nat) :
    Fair.countsOn (PROP := PROP) (fun f : Idx => f.owner = i)
        (fun f => (if f = .progress i then e else c f) + d f) ⊢
      Fair.count (.progress i) (e + d (.progress i)) ∗
        Fair.countsOn (ThOwns i) (fun f => c f + d f) := by
  refine (Fair.countsOn_take (S := fun f : Idx => f.owner = i) (f := .progress i) rfl).1.trans
    (sep_mono (BiEntails.of_eq (by simp)).1 (Fair.countsOn_congr (fun _ => Iff.rfl) ?_).1)
  intro g hg
  simp [hg.2]

/-- A step that grants `progress i` nothing leaves its count. -/
theorem count_grants_zero {i : ThreadId} {e : Nat} {d : Idx → Nat} (h : d (.progress i) = 0) :
    Fair.count (PROP := PROP) (.progress i) (e + d (.progress i)) ⊢
      Fair.count (.progress i) e := by
  rw [h, Nat.add_zero]

/-- The count out of the fairness part. -/
theorem hartFair_count (j : ThreadId) (B : OblIds) :
    hartFair (PROP := PROP) j B ⊢ ∃ e, Fair.count (.progress j) e := by
  unfold hartFair
  iintro ⟨%e, Hc, -, -⟩
  iexists e
  iexact Hc

end HartFair

section LedgerEntry

variable {Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]
  [ModelGS_gen Idx GS] [ToyGS_gen GS]

/-- The entry of thread `j`, running `e`, in the ledger, at the bill `B`: the bill, fuel of each
of its obligations at the rank of the program, scaled by `hartUnit` for a hart, and a hart's
fairness part `hartFair`; the power thread's entry holds the other half of its record. -/
def ledgerEntry (j : ThreadId) (e : Expr) (B : OblIds) : PROP :=
  match e with
  | .power => iprop(thCarriers j ∅ ∗ billIs j B)
  | .hart _ _ m => iprop(thCarriers j B ∗ Obl.fuels B (hartUnit * ⟪Prog.wellFounded_below, m⟫) ∗
      hartFair j B)
  | .dev _ d => iprop(thCarriers j B ∗ Obl.fuels B ⟪DevProg.wellFounded_below, d⟫)


theorem ledgerEntry_power (j : ThreadId) (B : OblIds) :
    ledgerEntry (PROP := PROP) j .power B = iprop(thCarriers j ∅ ∗ billIs j B) := rfl

theorem ledgerEntry_hart (j : ThreadId) (g : Nat) (h : HartId) (m : Prog) (B : OblIds) :
    ledgerEntry (PROP := PROP) j (.hart g h m) B =
      iprop(thCarriers j B ∗ Obl.fuels B (hartUnit * ⟪Prog.wellFounded_below, m⟫) ∗
        hartFair j B) := rfl

theorem ledgerEntry_dev (j : ThreadId) (g : Nat) (d : DevProg) (B : OblIds) :
    ledgerEntry (PROP := PROP) j (.dev g d) B =
      iprop(thCarriers j B ∗ Obl.fuels B ⟪DevProg.wellFounded_below, d⟫) := rfl

/-- An entry other than the power thread's at the empty bill is the empty bill and, for a hart,
the count of `progress j`. -/
theorem ledgerEntry_empty (j : ThreadId) (e : Expr) (he : e ≠ .power) (n : Nat) :
    thCarriers j ∅ ∗ Fair.count (.progress j) n ⊢@{PROP} ledgerEntry j e ∅ := by
  cases e with
  | power => exact absurd rfl he
  | hart g h m =>
    rw [ledgerEntry_hart]
    iintro ⟨H, Hc⟩
    iframe H
    isplitr
    · iapply Obl.fuels_empty
    iapply hartFair_empty $$ Hc
  | dev g d =>
    rw [ledgerEntry_dev]
    iintro ⟨H, -⟩
    iframe H
    iapply Obl.fuels_empty

/-- The device's entry at the empty bill is the empty bill. -/
theorem ledgerEntry_dev_empty (j : ThreadId) (g : Nat) (d : DevProg) :
    thCarriers j ∅ ⊢@{PROP} ledgerEntry j (.dev g d) ∅ := by
  rw [ledgerEntry_dev]
  iintro H
  iframe H
  iapply Obl.fuels_empty

/-- A hart's entry gives its bill and the count of `progress j`. -/
theorem ledgerEntry_hart_count (j : ThreadId) (g : Nat) (h : HartId) (m : Prog) (B : OblIds) :
    ledgerEntry (PROP := PROP) j (.hart g h m) B ⊢
      thCarriers j B ∗ ∃ n, Fair.count (.progress j) n := by
  rw [ledgerEntry_hart]
  iintro ⟨HB, -, Hf⟩
  iframe HB
  iapply hartFair_count $$ Hf

/-- The bill of a thread other than the power thread comes out of its entry.  It goes back with a
new obligation `k` and `hartLarge` of `k`, which gives the fuel of `k` at the rank of the thread's
program and, for a hart, its fairness part's share. -/
theorem ledgerEntry_insert {j : ThreadId} {e : Expr} {B : OblIds} (he : e ≠ .power) :
    ledgerEntry (PROP := PROP) j e B ⊢ thCarriers j B ∗
      ∀ k ℓ, thCarriers j (B.insert k) -∗ Obl.fuel k ℓ hartLarge ==∗
        ledgerEntry j e (B.insert k) := by
  cases e with
  | power => exact absurd rfl he
  | hart g h m =>
    simp only [ledgerEntry_hart]
    iintro ⟨HB, HF, Hf⟩
    iframe HB
    iintro %k %ℓ HB Hk
    icases (Obl.fuel_add k ℓ (hartUnit * ℵ) hartUnit).1 $$ Hk with ⟨Hk, Hu⟩
    imod Obl.fuel_mono k ℓ (μ₁ := hartUnit * ⟪Prog.wellFounded_below, m⟫) (by
      rw [Measure.rep_mul, Measure.rep_mul]
      exact Ordinals.Ordinal.jmul_le_jmul Ordinals.Ordinal.le_rfl
        (Ordinals.Ordinal.le_of_lt (Measure.rep_large_lt ℓ Prog.wellFounded_below m))) $$ Hk
      with Hk
    imod hartFair_insert j B k ℓ $$ Hf Hu with Hf
    imodintro
    iframe HB Hf
    iapply Obl.fuels_insert B k ℓ $$ Hk HF
  | dev g d =>
    simp only [ledgerEntry_dev]
    iintro ⟨HB, HF⟩
    iframe HB
    iintro %k %ℓ HB Hk
    icases (Obl.fuel_add k ℓ (hartUnit * ℵ) hartUnit).1 $$ Hk with ⟨Hk, -⟩
    imod Obl.fuel_mono k ℓ (μ₁ := ℵ) (rep_large_le_rep_hartUnit_mul_large ℓ) $$ Hk with Hk
    imod Obl.fuel_large k ℓ DevProg.wellFounded_below d $$ Hk with ⟨Hk, -⟩
    imodintro
    iframe HB
    iapply Obl.fuels_insert B k ℓ $$ Hk HF

/-- The bill of a thread other than the power thread comes out of its entry, and goes back without
the obligation `k`. -/
theorem ledgerEntry_erase {j : ThreadId} {e : Expr} {B : OblIds} (he : e ≠ .power) (k : OblId) :
    ledgerEntry (PROP := PROP) j e B ⊢ thCarriers j B ∗
      (thCarriers j (B.erase k) -∗ ledgerEntry j e (B.erase k)) := by
  cases e with
  | power => exact absurd rfl he
  | hart g h m =>
    simp only [ledgerEntry_hart]
    iintro ⟨HB, HF, Hf⟩
    iframe HB
    iintro HB
    iframe HB
    isplitl [HF]
    · iapply Obl.fuels_erase $$ HF
    · iapply hartFair_erase $$ Hf
  | dev g d =>
    simp only [ledgerEntry_dev]
    iintro ⟨HB, HF⟩
    iframe HB
    iintro HB
    iframe HB
    iapply Obl.fuels_erase $$ HF

/-- A device's step from `d` to `d'` is paid by the entry when `d'` is below `d`, and otherwise
by a large unit of each obligation of the bill. -/
theorem ledgerEntry_dev_step {j : ThreadId} {g : Nat} {d d' : DevProg} {B : OblIds} :
    ledgerEntry (PROP := PROP) j (.dev g d) B ⊢ (⌜DevProg.Below d' d⌝ ∨ Obl.fuels B ℵ) ==∗
      thCarriers j B ∗ Obl.fuels B 1 ∗ (thCarriers j B -∗ ledgerEntry j (.dev g d') B) := by
  rw [ledgerEntry_dev, ledgerEntry_dev]
  iintro ⟨HB, HF⟩ Hp
  icases Hp with (%hb | Hl)
  · imod Obl.fuels_embed B DevProg.wellFounded_below hb $$ HF with ⟨HF, H₁⟩
    imodintro
    iframe HB H₁
    iintro HB
    iframe HB HF
  · imod Obl.fuels_large B DevProg.wellFounded_below d' $$ Hl with ⟨HF', H₁⟩
    imodintro
    iframe HB H₁
    iintro HB
    iframe HB HF'

end LedgerEntry

section Ledger

variable {Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]
  [ModelGS_gen Idx GS] [ToyGS_gen GS]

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
def ledger (tp : ThreadPool Expr) : PROP :=
  iprop((∃ M : ThreadMap BillRecord, billsAuth M ∗
      ⌜∀ j, tp.length ≤ j → PartialMap.get? M j = none⌝) ∗
    ([∗list] j ↦ e ∈ tp, ∃ B, billIs j B ∗ ledgerEntry j e B) ∗
    Fair.countsOn (fun f : Idx => tp.length ≤ f.owner) fun _ => 0)


/-! ### The ledger -/

open Iris.Std in
/-- A thread whose half of the record of its bill is at hand runs in the pool, and is not the power
thread. -/
theorem ledger_lookup {tp : ThreadPool Expr} {j : ThreadId} {B : OblIds} :
    ledger (PROP := PROP) tp ⊢ billIs j B -∗ ⌜∃ e, tp[j]? = some e ∧ e ≠ .power⌝ := by
  unfold ledger billsAuth
  iintro ⟨⟨%M, Ha, %hM⟩, Hl, -⟩ Hb
  ihave %hj := ghost_map_lookup $$ Ha [Hb]
  · unfold billIs
    iexact Hb
  have hlt : j < tp.length := by
    refine Nat.lt_of_not_le fun hle => ?_
    rw [hM j hle] at hj
    simp at hj
  obtain ⟨e, he⟩ : ∃ e, tp[j]? = some e := ⟨_, List.getElem?_eq_getElem hlt⟩
  icases (BigSepL.bigSepL_lookup_acc he).mp $$ Hl with ⟨⟨%B₀, Hb₀, He⟩, -⟩
  cases e with
  | power =>
    rw [ledgerEntry_power]
    icases He with ⟨-, Hb₁⟩
    iexfalso
    iapply billIs_three j B₀ B $$ Hb₀ Hb₁ Hb
  | hart g h m =>
    ipureintro
    exact ⟨_, he, nofun⟩
  | dev g d =>
    ipureintro
    exact ⟨_, he, nofun⟩

open Iris.Std in
/-- With the thread's half of the record of its bill `B`, the entry of a thread of the pool at `B`
comes out of the ledger; it goes back after a step of the thread that forks nothing, at any bill,
and the thread gets the half of the record at that bill. -/
theorem ledger_acc {tp : ThreadPool Expr} {i : ThreadId} {e : Expr} {B : OblIds}
    (hi : tp[i]? = some e) :
    ledger (PROP := PROP) tp ⊢ billIs i B -∗ ledgerEntry i e B ∗
      ∀ e' B', ledgerEntry i e' B' ==∗ ledger (tp.set i e') ∗ billIs i B' := by
  have hlt : i < tp.length := (List.getElem?_eq_some_iff.1 hi).1
  unfold ledger
  iintro ⟨⟨%M, Ha, %hM⟩, Hl, Hc⟩ Hb
  icases (BigSepL.bigSepL_lookup_acc hi).mp $$ Hl with ⟨⟨%B₀, Hb₀, He⟩, Hl⟩
  ihave %h := billIs_agree _ _ _ $$ Hb Hb₀
  subst h
  iframe He
  iintro %e' %B' He
  imod billIs_update _ _ _ _ B' $$ Ha Hb Hb₀ with ⟨Ha, Hb, Hb₀⟩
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
    iexists B'
    iframe Hb₀ He

/-- The power thread's empty bill comes out of the ledger, and goes back after its step. -/
theorem ledger_acc_power {tp : ThreadPool Expr} {i : ThreadId} (hi : tp[i]? = some .power) :
    ledger (PROP := PROP) tp ⊢ thCarriers i ∅ ∗ (thCarriers i ∅ -∗ ledger (tp.set i .power)) := by
  unfold ledger
  iintro ⟨HM, Hl, Hc⟩
  icases (BigSepL.bigSepL_lookup_acc hi).mp $$ Hl with ⟨⟨%B₀, Hb₀, He⟩, Hl⟩
  rw [ledgerEntry_power]
  icases He with ⟨He, Hb₁⟩
  iframe He
  iintro He
  rw [List.length_set]
  iframe HM Hc
  iapply Hl
  iexists B₀
  rw [ledgerEntry_power]
  iframe Hb₀ He Hb₁

/-- A forked thread's entry at the empty bill, from its empty bill and its counts at zero: a
hart's entry takes the count of `progress j`, and the thread keeps the counts of `WpOwns j e`. -/
theorem ledgerEntry_fork (j : ThreadId) (e : Expr) (he : e ≠ .power) :
    thCarriers j ∅ ∗ Fair.countsOn (fun f : Idx => f.owner = j) (fun _ => 0) ⊢@{PROP}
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
  | dev g d =>
    change _ ⊢ _ ∗ Fair.countsOn (fun f : Idx => f.owner = j) (fun _ => 0)
    iintro ⟨HG, Hc⟩
    iframe Hc
    iapply ledgerEntry_dev_empty $$ HG

open Iris.Std in
/-- A forked thread's empty bill makes its entry, with a new record of its bill at the empty bill.
Its counts, at zero, come out of the counts of the threads not yet forked: a hart's entry takes
the count of its `progress`, and the thread, not the power thread, gets the counts of
`WpOwns tp.length e` and the other half of the record. -/
theorem ledger_snoc (tp : ThreadPool Expr) (e : Expr) (he : e ≠ .power) :
    ledger (PROP := PROP) tp ∗ thCarriers tp.length ∅ ⊢ |==>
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

/-- The forked threads' empty bills make their entries, with new records of their bills at the
empty bill.  Their counts, at zero, come out of the counts of the threads not yet forked; each
forked thread, none of them the power thread, gets the counts of `WpOwns` (a hart's entry holds
the count of its `progress`) and the other half of its record. -/
theorem ledger_append (tp efs : ThreadPool Expr) (he : ∀ e ∈ efs, e ≠ .power) :
    ledger (PROP := PROP) tp ∗ ([∗list] j ∈ List.range efs.length, thCarriers (tp.length + j) ∅) ⊢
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

section Interp

variable {Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]
  [ModelGS_gen Idx GS] [ToyGS_gen GS]

/-- The state interpretation: the pure facts, the mirrors, the ledger and the mirror of the halted
harts. -/
instance instStateInterp : StateInterp_gen Expr State Event PROP :=
  ⟨fun σ es tp => iprop(⌜StateOk σ es tp⌝ ∗ stateMirrors σ es ∗ ledger tp ∗ haltedMirror tp)⟩

/-- The program logic of the toy: forked threads have the postcondition `True`. -/
instance instLantanaGS [TemporalGS_gen Expr State Event Lv GS] :
    LantanaGS_gen Expr State Event Val Lv PROP where
  toTemporalGS := inferInstance
  toStateInterp := instStateInterp
  forkPost _ _ := iprop(True)

theorem stateInterp_eq (σ : State) (es : List Event) (tp : ThreadPool Expr) :
    stateInterp (PROP := PROP) σ es tp =
      iprop(⌜StateOk σ es tp⌝ ∗ stateMirrors σ es ∗ ledger tp ∗ haltedMirror tp) :=
  rfl

/-- A record of a halted hart holds in the pool of the state interpretation. -/
theorem hartHalted_lookup {σ : State} {es : List Event} {tp : ThreadPool Expr} {j : ThreadId}
    {g : Nat} {h : HartId} :
    stateInterp (PROP := PROP) σ es tp ⊢ hartHalted j g h -∗
      ⌜tp[j]? = some (Expr.hart g h .halt)⌝ := by
  rw [stateInterp_eq]
  iintro ⟨-, -, -, Hh⟩ #Hj
  iapply haltedMirror_lookup $$ Hh Hj

open scoped Lantana.TrProp in
/-- A record of a halted hart guarantees, at any level, that the pool runs it at `halt`. -/
theorem guarAt_hartHalted [Level Lv] [DecGS PROP K] [TemporalGS_gen Expr State Event Lv GS] {s : Lv}
    {j : ThreadId} {g : Nat} {h : HartId} :
    ⊢@{PROP} hartHalted j g h ⊨ₜ[s]
      TrProp.state fun _ tp => tp[j]? = some (Expr.hart g h .halt) :=
  guarAt_state _ _ fun _ _ _ => by
    iintro ⟨Hs, #Hj⟩
    iapply hartHalted_lookup $$ Hs Hj

end Interp

end Lantana.ToyMach

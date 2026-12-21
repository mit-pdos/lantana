/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.BaseLemmas

/-! # ToyMach: the rules at exact counts and a bill

The rules for the instructions of a hart and the program points of the device, for a proof that
knows the counts of its thread and its bill: each takes the weakest precondition at the
hypotheses `rh gh` to its continuation at `gh gh`, and the step is paid by the ledger or by a
large unit of each obligation of the bill. A step that attempts an assumption allocates a fairness
witness at its count. The fuel of a lap of boundaries comes in a package that a credit refills
(`lapPackage`).
See `docs/toymach.md`, §5 and §6.

## Main statements
`lapFuels`, `lapMeasure`, `lapPackage`, `lapPackage_refill`, `lapPackage_fair_refill`,
`lapPackage_fill`, `lapPackage_fair_fill`, `wpThreadAt_wit_alloc`, `wpThreadAt_fupd`,
`wpThreadAt_mupd`, `wpHartAt_lift`, `wpHartAt_send_acc`, `wpHartAt_reserve_acc`,
`wpHartAt_release_acc`, `wpHartAt_jump`, `wpHartAt_halt`, `wpHartAt_load_wit_acc`,
`wpHartAt_load_obl_acc`, `wpHartAt_store_acc`, `wpDevAt_top_wit_acc`, `wpDevAt_pop_acc`,
`wpDevAt_pop_acc_mupd` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Ordinals (Ordinal)
open scoped Lantana.Measure
open Iris.ProgramLogic (PrimStep)
open Iris.ProgramLogic.PrimStep (primStep)

/-! ## The fuel of a lap -/

section Lap

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [Model.ModelIn Idx B]

open Iris.Std

/-- `n` large units of each obligation of `D`: the boundaries of `n` instructions. -/
def lapFuels (D : OblIds) : Nat → iProp B GF
  | 0 => iprop(emp)
  | n + 1 => iprop(Obl.fuels D hartLarge ∗ lapFuels D n)

/-- The measure of `n` large units. -/
def lapMeasure : Nat → Measure
  | 0 => 0
  | n + 1 => lapMeasure n + hartLarge

/-- The package of a witness that pays a lap of `n` instructions at each credit: `n` large units
of each obligation of `D`, at the layer `ℓ`. -/
def lapPackage (D : OblIds) (ℓ : Layer) (n : Nat) : OblMap (Layer × Measure) :=
  FiniteMap.ofSet (ℓ, lapMeasure n) D

/-- The fuel of a lap of `n + 1` instructions: a large unit and the fuel of `n`. -/
theorem lapFuels_succ (D : OblIds) (n : Nat) :
    lapFuels (B := B) (GF := GF) D (n + 1) ⊣⊢ Obl.fuels D hartLarge ∗ lapFuels D n := .rfl

/-- The empty bill pays any lap. -/
theorem lapFuels_empty : ∀ n : Nat, ⊢ lapFuels (B := B) (GF := GF) ∅ n
  | 0 => by
    unfold lapFuels
    iempintro
  | n + 1 => by
    unfold lapFuels
    isplitr
    · iapply Obl.fuels_empty
    · iapply lapFuels_empty n

/-- The fuel of each obligation of `D` at the measure of `n` large units pays a lap. -/
theorem lapFuels_of_set (D : OblIds) (ℓ : Layer) :
    ∀ n : Nat, ([∗set] f ∈ D, Obl.fuel (B := B) (GF := GF) f ℓ (lapMeasure n)) ⊢ lapFuels D n
  | 0 => by
    iintro -
    unfold lapFuels
    iempintro
  | n + 1 => by
    iintro H
    unfold lapMeasure
    icases (Obl.fuel_add_set D ℓ (lapMeasure n) hartLarge).1 $$ H with ⟨Hn, H₁⟩
    unfold lapFuels
    isplitl [H₁]
    · iapply Obl.fuels_init D hartLarge ℓ $$ H₁
    · iapply lapFuels_of_set D ℓ n $$ Hn

/-- `lapFuels_of_set` at one obligation. -/
theorem lapFuels_singleton (k : OblId) (ℓ : Layer) (n : Nat) :
    Obl.fuel (B := B) (GF := GF) k ℓ (lapMeasure n) ⊢ lapFuels {k} n :=
  (BigSepS.bigSepS_singleton (Φ := fun f => Obl.fuel f ℓ (lapMeasure n))).2.trans
    (lapFuels_of_set {k} ℓ n)

/-- The package of a lap pays the lap. -/
theorem lapPackage_fuels (D : OblIds) (ℓ : Layer) (n : Nat) :
    ([∗map] f ↦ lm ∈ lapPackage D ℓ n, Obl.fuel (B := B) (GF := GF) f lm.1 lm.2) ⊢
      lapFuels D n :=
  (BigSepM.bigSepM_ofSet _ D (ℓ, lapMeasure n)).1.trans (lapFuels_of_set D ℓ n)

/-- A credit pays a lap: a credit of the obligation witness pays out the large units of the lap. -/
theorem lapPackage_refill (k : OblId) (ℓw : Layer) (α : Fuel) (D : OblIds) (ℓ : Layer) (n : Nat) :
    Wit.fuels k ℓw α (lapPackage D ℓ n) ⊢@{iProp B GF} Wit.cred k 1 ==∗
      ∃ α₀ : Fuel, ⌜α₀ < α⌝ ∗ Wit.fuels k ℓw α₀ (lapPackage D ℓ n) ∗ lapFuels D n := by
  iintro Hfu Hcr
  imod Wit.fuels_decr k ℓw α _ $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, HP⟩
  imodintro
  iexists α₀
  iframe Hfu
  isplitr
  · ipureintro
    exact hlt
  iapply lapPackage_fuels D ℓ n $$ HP

/-- A credit of a fairness witness pays a lap, as `lapPackage_refill`. -/
theorem lapPackage_fair_refill (kw : FairWitId) (α : Fuel) (D : OblIds) (ℓ : Layer) (n : Nat) :
    Fair.fuels kw α (lapPackage D ℓ n) ⊢@{iProp B GF} Fair.cred kw 1 ==∗
      ∃ α₀ : Fuel, ⌜α₀ < α⌝ ∗ Fair.fuels kw α₀ (lapPackage D ℓ n) ∗ lapFuels D n := by
  iintro Hfu Hcr
  imod Fair.fuels_decr kw α _ $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, HP⟩
  imodintro
  iexists α₀
  iframe Hfu
  isplitr
  · ipureintro
    exact hlt
  iapply lapPackage_fuels D ℓ n $$ HP

/-- The obligations' fuel fills the package of a lap, at a layer above the witness's. -/
theorem lapPackage_fill (k : OblId) (ℓw : Layer) (α : Fuel) (D : OblIds) (ℓ : Layer) (n : Nat)
    (hl : ℓw < ℓ) :
    Wit.fuels k ℓw α ∅ ⊢@{iProp B GF} ([∗set] f ∈ D, Obl.fuel f ℓ (lapMeasure n * ▽)) ==∗
      Wit.fuels k ℓw α (lapPackage D ℓ n) := by
  have h := Wit.fuels_add_map (B := B) (GF := GF) k ℓw α ∅ D ℓ (lapMeasure n) hl
  rw [OblMap.empty_union] at h
  exact h

/-- The obligations' fuel fills the package of a lap of a fairness witness, at any layer. -/
theorem lapPackage_fair_fill (kw : FairWitId) (α : Fuel) (D : OblIds) (ℓ : Layer) (n : Nat) :
    Fair.fuels kw α ∅ ⊢@{iProp B GF} ([∗set] f ∈ D, Obl.fuel f ℓ (lapMeasure n * ▽)) ==∗
      Fair.fuels kw α (lapPackage D ℓ n) := by
  have h := Fair.fuels_add_map (B := B) (GF := GF) kw α ∅ D ℓ (lapMeasure n)
  rw [OblMap.empty_union] at h
  exact h

end Lap

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [Model.ModelIn Idx B]
  [ToyIn B] [TraceIn Expr State Event B] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val} {rh gh : LConf B GF Expr Val → iProp B GF}

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {c : Idx → Nat} {D : OblIds}

/-! ## Witnesses and updates -/

section Thread

variable {own : Idx → Prop} {e : Expr}

/-- A thread allocates a fairness witness of an assumption it owns at the assumption's count. -/
theorem wpThreadAt_wit_alloc {f : Idx} (hf : own f) :
    (∀ k, Fair.wit k f (c f) -∗ wpThreadAt β d J γs g own i c D e rh gh) ⊢
      wpThreadAt β d J γs g own i c D e rh gh := by
  iintro H #Hera Hc Hb
  iapply mupd_glwp
  imod Fair.wit_alloc_of_countsOn ⊤ (S := own) hf $$ Hc with ⟨%k, Hc, #Hw⟩
  imodintro
  iapply H $$ %k Hw Hera Hc Hb

/-- The weakest precondition gives the names of the era. -/
theorem wpThreadAt_eraName :
    (eraName g γs -∗ wpThreadAt β d J γs g own i c D e rh gh) ⊢
      wpThreadAt β d J γs g own i c D e rh gh := by
  iintro H #Hera Hc Hb
  iapply H $$ Hera Hera Hc Hb

/-- A masked update in front of a thread's weakest precondition. -/
theorem wpThreadAt_fupd :
    fupd β d ⊤ ⊤ (wpThreadAt β d J γs g own i c D e rh gh) ⊢
      wpThreadAt β d J γs g own i c D e rh gh := by
  iintro H #Hera Hc Hb
  iapply fupd_glwp
  imod H with H
  imodintro
  iapply H $$ Hera Hc Hb

/-- A model update in front of a thread's weakest precondition. -/
theorem wpThreadAt_mupd :
    mupd β d ⊤ ⊤ (wpThreadAt β d J γs g own i c D e rh gh) ⊢
      wpThreadAt β d J γs g own i c D e rh gh := by
  iintro H #Hera Hc Hb
  iapply mupd_glwp
  iapply mupd_wand $$ [Hc Hb] H
  iintro H
  iapply H $$ Hera Hc Hb

end Thread

/-- `wpThreadAt_wit_alloc` for a hart. -/
theorem wpHartAt_wit_alloc {m : Prog} {f : Idx} (hf : ThOwns i f) :
    (∀ k, Fair.wit k f (c f) -∗ wpHartAt β d J γs g h i c D m rh gh) ⊢
      wpHartAt β d J γs g h i c D m rh gh :=
  wpThreadAt_wit_alloc hf

/-- `wpThreadAt_wit_alloc` for the device. -/
theorem wpDevAt_wit_alloc {m : DevProg} {f : Idx} (hf : f.owner = i) :
    (∀ k, Fair.wit k f (c f) -∗ wpDevAt β d J γs g i c D m rh gh) ⊢
      wpDevAt β d J γs g i c D m rh gh :=
  wpThreadAt_wit_alloc (own := fun f => f.owner = i) hf

/-! ## Steps that attempt nothing -/

/-- A live hart at an instruction that attempts nothing: the step keeps the counts, and the ledger
pays it if every step of the program lands below, a large unit of each obligation otherwise. -/
theorem wpHartAt_lift {m : Prog} (hl : ∀ k, m ≠ .load k) (hs : ∀ v k, m ≠ .store v k) :
    (⌜∀ μ m' μ', HartStep h m μ m' μ' → Prog.Below m' m⌝ ∨ Obl.fuels D hartLarge) ⊢
      (∀ μ, eraMirror γs μ -∗ fupd β d ⊤ ∅ iprop(
        ∀ m' μ', ⌜HartStep h m μ m' μ'⌝ -∗ fupd β d ∅ ⊤ iprop(
          eraMirror γs μ' ∗ wpHartAt β d J γs g h i c D m' gh gh))) -∗
      wpHartAt β d J γs g h i c D m rh gh := by
  iintro Hpay H
  iapply wpHartAt_lift_moves
  iintro %tp %σ %hi %_ Hμ
  imod H $$ %σ.m Hμ with H
  imodintro
  iintro %m' %μ' %hst
  imodintro
  isplitl [Hpay]
  · icases Hpay with (%hb | Hf)
    · ileft
      ipureintro
      exact .inl (hb _ _ _ hst)
    · iright
      iexact Hf
  iexists ∅, ∅
  isplitr
  · ipureintro
    exact fun _ => rfl
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro %mv %hmv - - Hc
  have hu := ungranted_hart (σ₁ := σ) hi hl hs { σ with m := μ' } (Expr.hart g h m') []
  rw [List.append_nil] at hu
  subst hmv
  rw [counts_eq_of_grantsOnly_false hu c]
  imod H $$ %m' %μ' %hst with ⟨Hμ, Hw⟩
  imodintro
  iframe Hμ Hc Hw

/-- `send b` at exact counts and any bill; the ledger pays. -/
theorem wpHartAt_send_acc {b : Nat} {k : Prog} :
    fupd β d ⊤ ∅ iprop(∃ q, queueVar γs q ∗
      (queueVar γs (q ++ [b]) -∗ fupd β d ∅ ⊤ (wpHartAt β d J γs g h i c D k gh gh)))
      ⊢ wpHartAt β d J γs g h i c D (.send b k) rh gh := by
  iintro H
  iapply wpHartAt_lift (m := .send b k) (fun _ => nofun) (fun _ _ => nofun) $$ []
  · ileft
    ipureintro
    intro _ _ _ hs
    obtain ⟨rfl, -⟩ := HartStep.send_iff.1 hs
    exact .send _ _
  iintro %μ Hμ
  icases Hμ with ⟨Hs, Hr, Hq'⟩
  imod H with H
  imodintro
  icases H with ⟨%q, Hq, K⟩
  iintro %m' %μ' %hs
  obtain ⟨rfl, rfl⟩ := HartStep.send_iff.1 hs
  imod queueVar_update _ _ _ (q ++ [b]) $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
  subst hq
  imod K $$ Hq with Hw
  imodintro
  iframe Hw
  iapply eraMirror_join $$ Hs Hr Hq'

/-- `reserve` at exact counts and any bill; the ledger pays. -/
theorem wpHartAt_reserve_acc {k : Prog} :
    fupd β d ⊤ ∅ iprop(∃ r, resvVar γs r ∗
      (resvVar γs (some h) -∗ fupd β d ∅ ⊤ (wpHartAt β d J γs g h i c D k gh gh)))
      ⊢ wpHartAt β d J γs g h i c D (.reserve k) rh gh := by
  iintro H
  iapply wpHartAt_lift (m := .reserve k) (fun _ => nofun) (fun _ _ => nofun) $$ []
  · ileft
    ipureintro
    intro _ _ _ hs
    obtain ⟨rfl, -⟩ := HartStep.reserve_iff.1 hs
    exact .reserve _
  iintro %μ Hμ
  icases Hμ with ⟨Hs, Hr', Hq⟩
  imod H with H
  imodintro
  icases H with ⟨%r, Hr, K⟩
  iintro %m' %μ' %hs
  obtain ⟨rfl, rfl⟩ := HartStep.reserve_iff.1 hs
  imod resvVar_update _ _ _ (some h) $$ Hr Hr' with ⟨-, Hr, Hr'⟩
  imod K $$ Hr with Hw
  imodintro
  iframe Hw
  iapply eraMirror_join $$ Hs Hr' Hq

/-- `release` at exact counts and any bill; the ledger pays. -/
theorem wpHartAt_release_acc {k : Prog} :
    fupd β d ⊤ ∅ iprop(∃ r, resvVar γs r ∗
      (resvVar γs none -∗ fupd β d ∅ ⊤ (wpHartAt β d J γs g h i c D k gh gh)))
      ⊢ wpHartAt β d J γs g h i c D (.release k) rh gh := by
  iintro H
  iapply wpHartAt_lift (m := .release k) (fun _ => nofun) (fun _ _ => nofun) $$ []
  · ileft
    ipureintro
    intro _ _ _ hs
    obtain ⟨rfl, -⟩ := HartStep.release_iff.1 hs
    exact .release _
  iintro %μ Hμ
  icases Hμ with ⟨Hs, Hr', Hq⟩
  imod H with H
  imodintro
  icases H with ⟨%r, Hr, K⟩
  iintro %m' %μ' %hs
  obtain ⟨rfl, rfl⟩ := HartStep.release_iff.1 hs
  imod resvVar_update _ _ _ none $$ Hr Hr' with ⟨-, Hr, Hr'⟩
  imod K $$ Hr with Hw
  imodintro
  iframe Hw
  iapply eraMirror_join $$ Hs Hr' Hq

/-- `jump l`, paid by a large unit of each obligation of the bill, which also refills the ledger at
the rank of the code jumped to. -/
theorem wpHartAt_jump {l : Label} :
    Obl.fuels D hartLarge ⊢ wpHartAt β d J γs g h i c D (code l) gh gh -∗
      wpHartAt β d J γs g h i c D (.jump l) rh gh := by
  iintro Hf K
  iapply wpHartAt_lift (m := .jump l) (fun _ => nofun) (fun _ _ => nofun) $$ [Hf]
  · iright
    iexact Hf
  iintro %μ Hμ
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose %m' %μ' %hs
  obtain ⟨rfl, rfl⟩ := HartStep.jump_iff.1 hs
  imod Hclose
  imodintro
  iframe Hμ K

/-- `halt`: a halted hart with the empty bill loops in place for ever. -/
theorem wpHartAt_halt : ⊢ wpHartAt β d J γs g h i c ∅ .halt rh gh := by
  iapply (wpHartAt_coind (rh := rh) (gh := gh) (c := fun _ : Unit => c) (D := fun _ => ∅)
    (m := fun _ => .halt) (I := fun _ => iprop(emp))) $$ [] %() []
  · iintro !> %gh' %_ #IH %_ -
    iapply wpHartAt_lift (m := .halt) (fun _ => nofun) (fun _ _ => nofun) $$ []
    · iright
      iapply Obl.fuels_empty
    iintro %μ Hμ
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose %m' %μ' %hs
    obtain ⟨rfl, rfl⟩ := HartStep.halt_iff.1 hs
    imod Hclose
    imodintro
    iframe Hμ
    iapply IH $$ %()
    iempintro
  · iempintro

/-! ## Steps that attempt an assumption -/

/-- A load with a fairness witness of `visible i t`: the load grants it, or it reads an older store
and the witness gets a credit. -/
theorem wpHartAt_load_wit_acc {k : Nat → Prog} {t n : Nat} {l₀ : List Nat} {kw : FairWitId}
    (hc : c (.visible i t) = n) (ht : t < l₀.length) :
    storesSnap γs l₀ ⊢ Fair.wit kw (.visible i t) n -∗
      fupd β d ⊤ ∅ iprop(∀ (l : List Nat) (t' v : Nat), ⌜l[t']? = some v⌝ -∗ storesSnap γs l -∗
        (⌜t ≤ t'⌝ ∨ ⌜t' < t⌝ ∗ Fair.cred kw 1) -∗
          fupd β d ∅ ⊤ (wpHartAt β d J γs g h i (loadCounts i t' c) D (k v) gh gh)) -∗
      wpHartAt β d J γs g h i c D (.load k) rh gh := by
  iintro #Hsn #Hw H
  iapply wpHartAt_lift_moves
  iintro %tp %σ %hi %hl Hμ
  icases Hμ with ⟨Hs, Hr, Hq⟩
  ihave %hpre := storesHalf_snap_prefix _ _ _ $$ Hs Hsn
  ihave #Hsn' := storesHalf_snap $$ Hs
  imod H with H
  imodintro
  iintro %m' %μ' %hst
  have hps : primStep (Expr.hart g h (.load k), σ) [] (Expr.hart g h m', { σ with m := μ' }, []) :=
    (primStep_hart_iff_of_live hl).2 ⟨rfl, rfl, m', μ', hst, rfl, rfl⟩
  obtain ⟨t', v, -, hv, rfl, rfl⟩ := HartStep.load_iff.1 hst
  imodintro
  isplitr
  · ileft
    ipureintro
    exact .inl (.load k v)
  iexists ∅, {kw}
  isplitr
  · ipureintro
    exact fun hm => absurd hm (Prog.Below.load k v).ne
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_singleton $$ Hw
  iintro %mv %hmv - HO Hc
  have hmoves : LoadMoves i t' σ.m.stores.length mv := by
    subst hmv
    simpa using loadMoves_move hi hl hps
  have ht' : t' < σ.m.stores.length := (List.getElem?_eq_some_iff.1 hv).1
  have hn : t < σ.m.stores.length := Nat.lt_of_lt_of_le ht hpre.length_le
  rw [hmoves.counts_eq ht' c]
  by_cases htt : t ≤ t'
  · imod H $$ %σ.m.stores %t' %v %hv Hsn' [] with Hwp
    · ileft
      ipureintro
      exact htt
    imodintro
    iframe Hc Hwp
    iapply eraMirror_join $$ Hs Hr Hq
  · have hlt : t' < t := Nat.lt_of_not_le htt
    have hO := Fair.outcomes_singleton (B := B) (GF := GF) mv kw (.visible i t) n
    rw [hmoves.visible_eq_drop t hn hlt] at hO
    ihave HO := hO $$ Hw HO
    icases Fair.countsOn_outcome_drop (S := ThOwns i) (f := .visible i t) ⟨rfl, nofun⟩
      ((loadCounts_visible_of_lt hlt).trans hc) kw $$ [Hc HO] with ⟨Hc, Hcr⟩
    · iframe Hc HO
    imod H $$ %σ.m.stores %t' %v %hv Hsn' [Hcr] with Hwp
    · iright
      iframe Hcr
      ipureintro
      exact hlt
    imodintro
    iframe Hc Hwp
    iapply eraMirror_join $$ Hs Hr Hq

/-- A load that observes obligation witnesses: each gets a credit or is discharged; the ledger
pays. -/
theorem wpHartAt_load_obl_acc {k : Nat → Prog} {R : OblIds} :
    Wit.layers R ⊢
      fupd β d ⊤ ∅ iprop(∀ (l : List Nat) (t' v : Nat), ⌜l[t']? = some v⌝ -∗ storesSnap γs l -∗
        Wit.creds R -∗ fupd β d ∅ ⊤ (wpHartAt β d J γs g h i (loadCounts i t' c) D (k v) gh gh)) -∗
      wpHartAt β d J γs g h i c D (.load k) rh gh := by
  iintro HR H
  iapply wpHartAt_lift_moves
  iintro %tp %σ %hi %hl Hμ
  icases Hμ with ⟨Hs, Hr, Hq⟩
  ihave #Hsn' := storesHalf_snap $$ Hs
  imod H with H
  imodintro
  iintro %m' %μ' %hst
  have hps : primStep (Expr.hart g h (.load k), σ) [] (Expr.hart g h m', { σ with m := μ' }, []) :=
    (primStep_hart_iff_of_live hl).2 ⟨rfl, rfl, m', μ', hst, rfl, rfl⟩
  obtain ⟨t', v, -, hv, rfl, rfl⟩ := HartStep.load_iff.1 hst
  imodintro
  isplitr
  · ileft
    ipureintro
    exact .inl (.load k v)
  iexists R, ∅
  iframe HR
  isplitr
  · ipureintro
    exact fun _ => rfl
  isplitr
  · iapply Fair.witnesses_empty
  iintro %mv %hmv HW - Hc
  have hmoves : LoadMoves i t' σ.m.stores.length mv := by
    subst hmv
    simpa using loadMoves_move hi hl hps
  have ht' : t' < σ.m.stores.length := (List.getElem?_eq_some_iff.1 hv).1
  rw [hmoves.counts_eq ht' c]
  imod H $$ %σ.m.stores %t' %v %hv Hsn' HW with Hwp
  imodintro
  iframe Hc Hwp
  iapply eraMirror_join $$ Hs Hr Hq

/-- A store appends and the hart moves on, or it is blocked and the hart stays; the ledger pays
either step. -/
theorem wpHartAt_store_acc {v : Nat} {k : Prog} :
    fupd β d ⊤ ∅ iprop(∃ l, storesHalf γs l ∗
      ((storesHalf γs (l ++ [v]) -∗ fupd β d ∅ ⊤ (wpHartAt β d J γs g h i c D k gh gh)) ∧
        (storesHalf γs l -∗ fupd β d ∅ ⊤ (wpHartAt β d J γs g h i c D (.store v k) gh gh)))) ⊢
      wpHartAt β d J γs g h i c D (.store v k) rh gh := by
  iintro H
  iapply wpHartAt_lift_moves
  iintro %tp %σ %hi %hl Hμ
  icases Hμ with ⟨Hs, Hr, Hq⟩
  imod H with H
  imodintro
  iintro %m' %μ' %hst
  have hps : primStep (Expr.hart g h (.store v k), σ) [] (Expr.hart g h m', { σ with m := μ' }, [])
    := (primStep_hart_iff_of_live hl).2 ⟨rfl, rfl, m', μ', hst, rfl, rfl⟩
  have hc (mv) (hmv : mv = Fairness.Assumptions.move (Idx := Idx) (tp, σ)
      (tp.set i (Expr.hart g h m'), { σ with m := μ' })) (f : Idx) (hf : ThOwns i f) :
      c f = c f + (mv f).grants := by
    have hm : StoreMoves i (σ.m.Blocked h) mv := by
      subst hmv
      simpa using storeMoves_move hi hl hps
    rw [Fairness.FairnessAssumption.CounterMove.grants_of_ne_reset
      fun h' => hf.2 (hm.grantsOnly f h'), Nat.add_zero]
  imodintro
  isplitr
  · ileft
    ipureintro
    exact .inr ⟨v, k, rfl⟩
  iexists ∅, ∅
  isplitr
  · ipureintro
    exact fun _ => rfl
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro %mv %hmv - - Hc
  icases H with ⟨%l, Hl, K⟩
  rcases HartStep.store_iff.1 hst with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · icases K with ⟨K, -⟩
    imod storesHalf_update _ _ _ [v] $$ Hl Hs with ⟨%hl', Hl, Hs⟩
    subst hl'
    imod K $$ Hl with Hwp
    ihave Hwp := wpThreadAt_congr (hc mv hmv) $$ Hwp
    imodintro
    iframe Hc Hwp
    iapply eraMirror_join $$ Hs Hr Hq
  · icases K with ⟨-, K⟩
    imod K $$ Hl with Hwp
    ihave Hwp := wpThreadAt_congr (hc mv hmv) $$ Hwp
    imodintro
    iframe Hc Hwp
    iapply eraMirror_join $$ Hs Hr Hq

/-- The device's loop head with a fairness witness of `arm i`, paid by a large unit of each
obligation: the device takes its pop arm and the payment comes back, or it stays, spends the
payment, and the witness gets a credit. -/
theorem wpDevAt_top_wit_acc {n : Nat} {kw : FairWitId} (hc : c (.arm i) = n) :
    Fair.wit kw (.arm i) n ⊢ Obl.fuels D ℵ -∗
      fupd β d ⊤ ∅ iprop(
        (Obl.fuels D ℵ -∗
          fupd β d ∅ ⊤ (wpDevAt β d J γs g i (addGrant (.arm i) c) D .pop gh gh)) ∧
        (Fair.cred kw 1 -∗ fupd β d ∅ ⊤ (wpDevAt β d J γs g i c D .top gh gh))) -∗
      wpDevAt β d J γs g i c D .top rh gh := by
  iintro #Hw Hf H
  iapply wpDevAt_lift_moves
  iintro %tp %σ %es %hi %hl %_ ⟨Hμ, He, Ho⟩
  imod H with H
  imodintro
  iintro %es' %m' %μ' %hst
  have hps : primStep (Expr.dev g .top, σ) es' (Expr.dev g m', { σ with m := μ' }, []) :=
    (primStep_dev_iff_of_live hl).2 ⟨rfl, m', μ', hst, rfl, rfl⟩
  have hmoves (mv) (hmv : mv = Fairness.Assumptions.move (Idx := Idx) (tp, σ)
      (tp.set i (Expr.dev g m'), { σ with m := μ' })) :
      TopMoves i (Expr.dev g m' = .dev g .pop) mv := by
    subst hmv
    have h' := topMoves_move hi hl hps
    rw [List.append_nil] at h'
    exact h'
  obtain ⟨rfl, rfl, hm⟩ := DevStep.top_iff.1 hst
  rcases hm with rfl | rfl
  · imodintro
    isplitl [Hf]
    · iright
      iexact Hf
    iexists ∅, {kw}
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_singleton $$ Hw
    iintro %mv %hmv - HO Hc
    have hm := hmoves mv hmv
    have hp : ¬ (Expr.dev g .top = Expr.dev g .pop) := nofun
    rw [hm.counts_eq_of_not_pop hp c]
    have hO := Fair.outcomes_singleton (B := B) (GF := GF) mv kw (.arm i) n
    rw [hm.arm_eq_drop hp] at hO
    ihave HO := hO $$ Hw HO
    icases Fair.countsOn_outcome_drop (S := fun f : Idx => f.owner = i) (f := .arm i) rfl hc
      kw $$ [Hc HO] with ⟨Hc, Hcr⟩
    · iframe Hc HO
    icases H with ⟨-, K⟩
    imod K $$ Hcr with Hwp
    imodintro
    rw [List.append_nil]
    iframe Hμ He Ho Hc Hwp
  · imodintro
    isplitr
    · ileft
      ipureintro
      exact .pop
    iexists ∅, {kw}
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_singleton $$ Hw
    iintro %mv %hmv - - Hc
    rw [(hmoves mv hmv).counts_eq_addGrant_of_pop rfl c]
    icases H with ⟨K, -⟩
    imod K $$ Hf with Hwp
    imodintro
    rw [List.append_nil]
    iframe Hμ He Ho Hc Hwp

/-- The device's pop arm, paid by a large unit of each obligation of the bill; the step keeps the
counts. -/
theorem wpDevAt_pop_acc :
    Obl.fuels D ℵ ⊢
      fupd β d ⊤ ∅ iprop(∃ q bs es, queueVar γs q ∗ outVar γs bs ∗ eventsVar es ∗
        (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ queueVar γs q.tail -∗
          outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) -∗
            fupd β d ∅ ⊤ (wpDevAt β d J γs g i c D .top gh gh))) -∗
      wpDevAt β d J γs g i c D .pop rh gh := by
  iintro Hf H
  iapply wpDevAt_lift_moves
  iintro %tp %σ %es₀ %hi %hl %heras ⟨Hμ, He', Hb'⟩
  icases Hμ with ⟨Hs, Hr, Hq'⟩
  imod H with H
  imodintro
  iintro %es' %m' %μ' %hst
  imodintro
  isplitl [Hf]
  · iright
    iexact Hf
  iexists ∅, ∅
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro %mv %hmv - - Hc
  have hu := ungranted_dev_pop (σ₁ := σ) hi { σ with m := μ' } (Expr.dev g m') []
  rw [List.append_nil] at hu
  subst hmv
  rw [counts_eq_of_grantsOnly_false hu c]
  icases H with ⟨%q, %bs, %es, Hq, Hb, He, K⟩
  obtain ⟨rfl, hpop⟩ := DevStep.pop_iff.1 hst
  rcases hpop with ⟨b, q₀, hq₀, rfl, rfl⟩ | ⟨hq₀, rfl, rfl⟩
  · imod queueVar_update _ _ _ q₀ $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
    imod eventsVar_update _ _ (es₀ ++ [.byteOut b]) $$ He He' with ⟨%he, He, He'⟩
    imod outVar_update _ _ _ [b] $$ Hb Hb' with ⟨%hb, Hb, Hb'⟩
    subst he hb
    obtain rfl : q = b :: q₀ := hq.trans hq₀
    simp only [popEvents, List.tail_cons, List.take_succ_cons, List.take_zero,
      openBytes_append_byteOut]
    imod K $$ %⟨heras, trivial⟩ Hq Hb He with Hw
    imodintro
    iframe He' Hb' Hc Hw
    iapply eraMirror_join $$ Hs Hr Hq'
  · imod queueVar_update _ _ _ [] $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
    imod eventsVar_update _ _ es₀ $$ He He' with ⟨%he, He, He'⟩
    imod outVar_update _ _ _ [] $$ Hb Hb' with ⟨%hb, Hb, Hb'⟩
    subst he hb
    obtain rfl : q = [] := hq.trans hq₀
    simp only [popEvents, List.tail_nil, List.take_nil, List.append_nil]
    imod K $$ %⟨heras, trivial⟩ Hq Hb He with Hw
    imodintro
    iframe He' Hb' Hc Hw
    iapply eraMirror_join $$ Hs Hr
    rw [hq₀]
    iexact Hq'

/-- The device's pop arm with a model update after the step, in which the caller proves the loop
head at a bill of its choice. -/
theorem wpDevAt_pop_acc_mupd :
    Obl.fuels D ℵ ⊢
      fupd β d ⊤ ∅ iprop(eraOver g ∨ ∃ q bs es, queueVar γs q ∗ outVar γs bs ∗ eventsVar es ∗
        (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ queueVar γs q.tail -∗
          outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) -∗ billIs i D -∗
          mupd β d ∅ ⊤ iprop(∃ D', billIs i D' ∗ wpDevAt β d J γs g i c D' .top gh gh))) -∗
      wpDevAt β d J γs g i c D .pop rh gh := by
  iintro Hf H #Hera Hc Hb
  iapply glwp_lift_step_nodes_si_late_owned rfl
  iintro %K %σ %es₀ %tp %hK %hi Hs
  rw [fill_eq] at hi
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl, Hh⟩
  icases ledger_acc hi $$ Hl Hb with ⟨Hent, Hl⟩
  by_cases hl : σ.Live g
  · imod H with (#Ho | H)
    · icases stateMirrors_eraOver $$ Hm Ho with ⟨%hlt, -⟩
      exact absurd (hl.2 ▸ hlt) (Nat.lt_irrefl g)
    icases stateMirrors_live hl $$ Hera Hm with ⟨Hμ, He', Hb', Hm⟩
    icases Hμ with ⟨Hs, Hr, Hq'⟩
    have heras : Eras es₀ g true := by
      have h := hS.eras
      rw [hl.1, hl.2] at h
      exact h
    imodintro
    isplitr
    · ipureintro
      exact reducible_of_viewOk hS.viewOk _
    iintro %es' %e₂ %σ₂ %efs %hstep
    have hstep' := hstep
    obtain ⟨rfl, m', μ', hst, rfl, rfl⟩ := (primStep_dev_iff_of_live hl).1 hstep
    obtain ⟨rfl, hpop⟩ := DevStep.pop_iff.1 hst
    imod ledgerEntry_dev_step (m' := .top) $$ Hent [Hf] with ⟨HD, HF, Hent⟩
    · iright
      iexact Hf
    imodintro
    iexists D, D
    iframe HD
    isplitl [HF]
    · ileft
      iframe HF
      ipureintro
      rfl
    iexists ∅, ∅, (fun f : Idx => f.owner = i), c
    iframe Hc
    isplitr
    · ipureintro
      exact fun _ h _ => h
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_empty
    iintro HD - Hc - -
    have hu := ungranted_dev_pop (σ₁ := σ) hi { σ with m := μ' } (Expr.dev g .top) []
    simp only [fill_eq] at hu ⊢
    rw [counts_eq_of_grantsOnly_false hu c]
    icases H with ⟨%q, %bs, %es, Hq, Hb, He, K⟩
    ihave HD : ledgerEntry i (Expr.dev g .top) D $$ [Hent HD]
    · iapply Hent $$ HD
    imod Hl $$ %(Expr.dev g .top) %D HD with ⟨Hl, Hb₀⟩
    have hH : haltedMirror (B := B) (GF := GF) tp ⊢ haltedMirror (tp.set i (Expr.dev g .top)) := by
      simpa using haltedMirror_step (B := B) (GF := GF) hi hstep'
    have hok := hS.step hi hstep'
    have hc := keepsCrashed_dev i g .pop K tp _ _ _ _ _ hK hi hstep'
    simp only [fill_eq, List.append_nil] at hok hc ⊢
    rcases hpop with ⟨b, q₀, hq₀, rfl, rfl⟩ | ⟨hq₀, rfl, rfl⟩
    · imod queueVar_update _ _ _ q₀ $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
      imod eventsVar_update _ _ (es₀ ++ [.byteOut b]) $$ He He' with ⟨%he, He, He'⟩
      imod outVar_update _ _ _ [b] $$ Hb Hb' with ⟨%hb, Hb, Hb'⟩
      subst he hb
      obtain rfl : q = b :: q₀ := hq.trans hq₀
      simp only [popEvents, List.tail_cons, List.take_succ_cons, List.take_zero] at K ⊢
      imodintro
      rw [stateInterp_eq]
      isplitl [Hm Hl Hh Hs Hr Hq' He' Hb']
      · iframe Hl
        isplitr
        · ipureintro
          exact hok
        isplitl [Hm Hs Hr Hq' He' Hb']
        · iapply Hm $$ [Hs Hr Hq'] He' [Hb']
          · iapply eraMirror_join $$ Hs Hr Hq'
          · rw [openBytes_append_byteOut]
            iexact Hb'
        · iapply hH $$ Hh
      iapply mupd_intro
      iapply Th.nodes_unchanged _ hc
      imod K $$ %⟨heras, trivial⟩ Hq Hb He Hb₀ with ⟨%D', Hb, Hw⟩
      imodintro
      isplitl [Hw Hc Hb]
      · iapply Hw $$ Hera Hc Hb
      · iapply BigSepL.bigSepL_nil.mpr
        iempintro
    · imod queueVar_update _ _ _ [] $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
      imod eventsVar_update _ _ es₀ $$ He He' with ⟨%he, He, He'⟩
      imod outVar_update _ _ _ [] $$ Hb Hb' with ⟨%hb, Hb, Hb'⟩
      subst he hb
      obtain rfl : q = [] := hq.trans hq₀
      simp only [popEvents, List.tail_nil, List.take_nil, List.append_nil] at K ⊢
      imodintro
      rw [stateInterp_eq]
      isplitl [Hm Hl Hh Hs Hr Hq' He' Hb']
      · iframe Hl
        isplitr
        · ipureintro
          simpa using hok
        isplitl [Hm Hs Hr Hq' He' Hb']
        · iapply Hm $$ [Hs Hr Hq'] He' Hb'
          iapply eraMirror_join $$ Hs Hr
          rw [hq₀]
          iexact Hq'
        · iapply hH $$ Hh
      iapply mupd_intro
      iapply Th.nodes_unchanged _ hc
      imod K $$ %⟨heras, trivial⟩ Hq Hb He Hb₀ with ⟨%D', Hb, Hw⟩
      imodintro
      isplitl [Hw Hc Hb]
      · iapply Hw $$ Hera Hc Hb
      · iapply BigSepL.bigSepL_nil.mpr
        iempintro
  · have hlt := lt_gen_of_not_live (hS.shape.gen_lt_eras_of_dev hi) hl
    icases stateMirrors_eraOver_of_lt hlt $$ Hm with ⟨Hm, #Ho⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    isplitr
    · ipureintro
      exact reducible_of_viewOk hS.viewOk _
    iintro %es' %e₂ %σ₂ %efs %hstep
    have hstep' := hstep
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (primStep_dev_iff_of_not_live hl).1 hstep
    imodintro
    rw [ledgerEntry_dev]
    icases Hent with ⟨HD, -⟩
    iexists D, ∅
    iframe HD
    isplitr
    · iright
      ipureintro
      exact ⟨⟨_, hi, crashed_dev_iff.2 hl⟩, rfl⟩
    iexists ∅, ∅, (fun f : Idx => f.owner = i), c
    iframe Hc
    isplitr
    · ipureintro
      exact fun _ h _ => h
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_empty
    iintro HD - Hc - -
    imod Hl $$ %(Expr.dev g .pop) %∅ [HD] with ⟨Hl, Hb⟩
    · iapply ledgerEntry_dev_empty i g .pop $$ HD
    have hH : haltedMirror (B := B) (GF := GF) tp ⊢ haltedMirror (tp.set i (Expr.dev g .pop)) := by
      simpa using haltedMirror_step (B := B) (GF := GF) hi hstep'
    have hok := hS.step hi hstep'
    have hc := keepsCrashed_dev i g .pop K tp _ _ _ _ _ hK hi hstep'
    simp only [fill_eq, List.append_nil] at hok hc ⊢
    imodintro
    rw [stateInterp_eq]
    isplitl [Hm Hl Hh]
    · iframe Hm Hl
      isplitr
      · ipureintro
        exact hok
      · iapply hH $$ Hh
    iapply mupd_intro
    iapply Th.nodes_unchanged _ hc
    imod Hclose
    imodintro
    isplitl [Hc Hb]
    · ihave Hw := wpDevAt_of_eraOver (β := β) (d := d) (J := J) (rh := gh) (gh := gh) γs g .pop
        $$ Ho
      ispecialize Hw $$ %i %_ %∅
      iapply Hw $$ Hera Hc Hb
    · iapply BigSepL.bigSepL_nil.mpr
      iempintro

end Lantana.ToyMach

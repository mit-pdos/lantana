/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Printing
public import Lantana.HeapLang.TemporalLaws
public import NoStepIndex.ProofMode.Invariants
public import NoStepIndex.ProofMode.Codes

/-! # The flag

A flag is a location that holds `0` until it is set to `1`. Its handle `isFlag l k ℓ` holds the
layer `ℓ` of the witness of the obligation `k` and an always whose content is half of an until on
`k`, `0` until `1`, or the discharge of `k` with the flag at `1`; the setter holds the other half,
the token `flagTk l k`, and discharges `k` when it stores `1`. `wait` spins until the flag is `1`:
its fuel is at the layer above `ℓ`, and each read that sees `0` observes the witness of `k`,
whose credit pays the next round (`Wit.layer_ind`).

The handle guarantees a property of each state, not of the history: the run `flagRun`
(`0, 1, 0, 1, 1, …`) satisfies it and goes back to `0` (`flagRun_satisfies_guarantee`,
`flagRun_goes_back`).

## Main statements
`isFlag_init`, `guar_isFlag`, `guar_flagTk`, `isFlag_response`, `init_spec`, `init_thread_spec`,
`set_body_spec`, `set_spec`, `set_known`, `wait_spec`, `flagRun_goes_back` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Flag
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Ordinals (Ordinal)
open Iris.ProgramLogic.ToVal (ofVal)
open scoped Lantana.HeapLang.Sig Lantana.TrProp Lantana.Measure

/-! ## The programs -/

/-- `λ _, ref 0`. -/
def init : Val := hl_val(λ _, ref(#0))

/-- `λ x, x ← 1`. -/
def set : Val := hl_val(λ x, x ← #1)

/-- `rec wait x := if !x ≠ 1 then wait x else 1`. -/
def wait : Val := hl_val(rec wait x := if ~(!x = #1) then wait x else #1)

/-- The value of a set flag, which `wait` returns. -/
abbrev v1 : Val := hl_val(#1)

/-- The root namespace of the flag. -/
abbrev flagN : Namespace := nroot.@"flag"

/-- The namespace of the flag's always. -/
abbrev alwaysN : Namespace := flagN.@"always"

/-- The namespace of the flag's until. -/
abbrev pointsToN : Namespace := flagN.@"pointsto"

/-! ## The handle -/

section Predicates
variable {S : Sig}

/-- The content of the flag's always: half of the until on `k`, `0` until `1`, or `k` discharged
and the flag `1`. -/
abbrev flagInv (l : Loc) (k : OblId) : S.Code :=
  code(untilI 0 pointsToN k (Qp.half 1) (l ↦ hl_val(#0)) (l ↦ hl_val(#1)) ∨
    (Obl.discharged k ∗ l ↦ hl_val(#1)))

/-- The flag `l` on the obligation `k` of the witness layer `ℓ`. -/
def isFlag (l : Loc) (k : OblId) (ℓ : Layer) : S.iProp :=
  iprop(Wit.layer k ℓ ∗ alwaysI 1 alwaysN (flagInv l k))

/-- The setter's token: the other half of the until. -/
def flagTk (l : Loc) (k : OblId) : S.iProp :=
  untilI 0 pointsToN k (Qp.half 1) (l ↦ hl_val(#0)) (l ↦ hl_val(#1))

instance isFlag_persistent (l : Loc) (k : OblId) (ℓ : Layer) :
    Persistent (isFlag (S := S) l k ℓ) := by
  unfold isFlag; infer_instance

instance isFlag_hasCode (l : Loc) (k : OblId) (ℓ : Layer) :
    HasCode S.level (isFlag (S := S) l k ℓ) := by
  unfold isFlag; infer_instance

instance flagTk_hasCode (l : Loc) (k : OblId) : HasCode S.level (flagTk (S := S) l k) := by
  unfold flagTk; infer_instance

/-- The trace property of the handle: always, `0` until `1`, or `1`. -/
def flagTrSpec (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  ⌜True⌝ₜ ∧ₜ □ₜ ((pointsToTr l hl_val(#0) Uₜ pointsToTr l hl_val(#1)) ∨ₜ
    (⌜True⌝ₜ ∧ₜ pointsToTr l hl_val(#1)))

/-- The trace property of the token: `0` until `1`. -/
def tokenTrSpec (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  pointsToTr l hl_val(#0) Uₜ pointsToTr l hl_val(#1)

/-- The guarantee of the handle as an instance, inferred, for the guarantees of the formulas that
hold a flag. -/
instance guarOfAt_isFlag (G : S.Know) (l : Loc) (k : OblId) (ℓ : Layer) {t : Ordinal.{0}}
    [RankLe (Rank.succ 1) t] :
    GuarOfAt S.bound (S.level.dec G) t (isFlag l k ℓ) (flagTrSpec l) := by
  unfold isFlag flagTrSpec; infer_instance

/-- The guarantee of the token as an instance. -/
instance guarOfAt_flagTk (G : S.Know) (l : Loc) (k : OblId) {t : Ordinal.{0}}
    [RankLe (Rank.succ 0) t] :
    GuarOfAt S.bound (S.level.dec G) t (flagTk l k) (tokenTrSpec l) := by
  unfold flagTk tokenTrSpec; infer_instance

theorem guar_isFlag (l : Loc) (k : OblId) (ℓ : Layer) : ⊢ isFlag l k ℓ ⊨ₜ[2] flagTrSpec l :=
  GuarOfAt.guar_of

theorem guar_flagTk (l : Loc) (k : OblId) : ⊢ flagTk l k ⊨ₜ[1] tokenTrSpec l :=
  GuarOfAt.guar_of

/-- The response property: whenever the flag is `0`, it is eventually `1`. -/
def flagResponse (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ (pointsToTr l hl_val(#0) →ₜ ◇ₜ pointsToTr l hl_val(#1))

/-- The until gives the eventually; in the other branch the flag is `1`, not `0`. -/
theorem flagTrSpec_flagResponse (l : Loc) : flagTrSpec l ⊆ flagResponse l := by
  intro τ ⟨_, h⟩ m hm h₀
  rcases h m hm with hU | ⟨_, h₁⟩
  · exact TrProp.until_eventually _ hU
  · exact absurd (pointsToTr_agree h₀ h₁) (by decide)

theorem isFlag_response (l : Loc) (k : OblId) (ℓ : Layer) :
    ⊢ isFlag l k ℓ ⊨ₜ[2] flagResponse l :=
  (guar_isFlag l k ℓ).trans (guarAt_weaken (flagTrSpec_flagResponse l))

/-- A flag exists: its location is seen on the trace, its obligation and layer are not. -/
theorem guar_exists_isFlag :
    ⊢ iprop(∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag (S := S) x k ℓ) ⊨ₜ[2]
      ∃ₜ x : Loc, flagTrSpec x :=
  IntoGuarAt.into_guar

/-- A flag is allocated with its token from a location that holds `0`, on a new obligation of the
parent `p`, added to its children `K` and its bill `D`. -/
theorem isFlag_init {G : S.Know} {E : NSet Name} (l : Loc) (p : Parent) (K D : OblIds)
    (ℓ : Layer) (μ : Measure) :
    Par.le p ℓ ⊢ l ↦ hl_val(#0) -∗ Par.kids p K -∗ Par.bill p D -∗
      |={E}=>m[G] ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (D.insert k) ∗
        oblKids k ∅ ∗ Obl.fuel k ℓ μ ∗ flagTk l k ∗ isFlag l k ℓ := by
  iintro #Hle Hl HK HD
  imod Level.untilI_alloc (E := E) p K D ℓ μ $$ Hle HK HD with ⟨%k, %hk, HK, HD, Hkk, Hf, #Wk, H⟩
  imod H $$ %E %0 %pointsToN %code(l ↦ hl_val(#0)) %code(l ↦ hl_val(#1)) Hl with H
  icases Level.untilI_frac_split (q₁ := Qp.half 1) (q₂ := Qp.half 1) (Qp.half_add_half 1).symm
    $$ H with ⟨H1, H2⟩
  imod Level.alwaysI_alloc (E := E) (s := 1) (N := alwaysN) (p := flagInv l k) $$ [H1] with #HA
  · ileft
    iexact H1
  imodintro
  iexists k
  unfold flagTk isFlag
  iframe HK HD Hkk Hf H2 Wk HA
  ipureintro
  exact hk

end Predicates

/-! ## The specifications -/

section Specs
variable {S : Sig}

/-- `init` makes a flag on a new obligation `k` of the parent `p`, at the layer `ℓ` with the fuel
`m`, added to its children `K` and its bill `D'`; the steps are paid by the bill `D` of the thread
with the fuel `μ` of each of its obligations. -/
theorem init_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (ℓ : Layer) (m : Measure)
    (p : Parent) (K D' : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.le p ℓ ∗ Par.kids p K ∗
        Par.bill p D' }}
      hl(v(&init) #()) @ i
    l{{ (l : Loc) (k : OblId), RET hl_val(#l); thCarriers i D ∗ ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗
        Par.bill p (D'.insert k) ∗ oblKids k ∅ ∗ Obl.fuel k ℓ m ∗ flagTk l k ∗ isFlag l k ℓ }} := by
  refine ⟨2, fun i D ℓ m p K D' => ?_⟩
  lwp_start
  iintro ⟨HD, HF, #Hle, HK, HD'⟩ HΦ
  ihave HF := Obl.fuels_init D 2 0 $$ HF
  unfold init
  lwp_pures
  lwp_alloc l with Hl
  lwp_value
  imod isFlag_init l p K D' ℓ m $$ Hle Hl HK HD' with ⟨%k, %hk, HK, HD', Hkk, Hf, Htk, #Hflag⟩
  imodintro
  iapply HΦ $$ %l %k
  iframe HT HD HK HD' Hkk Hf Htk Hflag
  ipureintro
  exact hk

/-- `init` when the new obligation is a child of the calling thread: it is added to the thread's
children `K` and to its bill `D`, which pays the steps. -/
theorem init_thread_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (ℓ : Layer)
    (m : Measure) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ thKids i K }}
      hl(v(&init) #()) @ i
    l{{ (l : Loc) (k : OblId), RET hl_val(#l); thCarriers i (D.insert k) ∗ ⌜k ∉ K⌝ ∗
        thKids i (K.insert k) ∗ oblKids k ∅ ∗ Obl.fuel k ℓ m ∗ flagTk l k ∗ isFlag l k ℓ }} := by
  refine ⟨2, fun i D ℓ m K => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK⟩ HΦ
  ihave HF := Obl.fuels_init D 2 0 $$ HF
  unfold init
  lwp_pures
  lwp_alloc l with Hl
  lwp_value
  imod isFlag_init l (.thread i) K D ℓ m $$ [] Hl HK HD with
    ⟨%k, %hk, HK, HD, Hkk, Hf, Htk, #Hflag⟩
  · iapply Par.le_thread
  imodintro
  iapply HΦ $$ %l %k
  iframe HT HD HK Hkk Hf Htk Hflag
  ipureintro
  exact hk

/-- The body of `set`, the store: from the token and a child `k` of the parent `p` with no
children of its own, it stores `1` and discharges `k`; the step is paid by the bill `D` of the
thread with the fuel `μ` of each of its obligations. The triple of `set` and its claim follow
from it. -/
theorem set_body_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId)
    (ℓ : Layer) (p : Parent) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        flagTk l k ∗ isFlag l k ℓ }}
      hl(#l ← #1) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  refine ⟨1, fun i D l k ℓ p K => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  ihave HF := Obl.fuels_init D 1 0 $$ HF
  unfold isFlag flagTk
  icases Hflag with ⟨#Wk, #HA⟩
  iinv HA with (Hinv | ⟨#Hd, -⟩)
  rotate_left
  · iexfalso
    iapply Level.untilI_discharged_false $$ HU Hd
  ihave HU := Level.untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ HU Hinv
  imod Level.untilI_discharge (G := G) (E := ⊤ \ ↑alwaysN) $$ HU with ⟨Hl, Hdis⟩
  lwp_store
  lwp_value
  imod Hdis $$ %p %K %hk HK Hkk Hl %_ with H
  imodintro
  imod H with ⟨Hl, HK, #Hd⟩
  imodintro
  isplitl [Hl]
  · iright
    iframe Hl
    iexact Hd
  iapply HΦ
  iframe HT HD HK Hd

/-- `set` discharges the flag's obligation: its first step, then its body. -/
theorem set_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (p : Parent) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&set) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  obtain ⟨μ, hbody⟩ := set_body_spec (S := S)
  refine ⟨1 + μ, fun i D l k ℓ p K => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, HFb⟩
  ihave HF := Obl.fuels_init D 1 0 $$ HF
  unfold set
  lwp_pures
  lwp_apply hbody i D l k ℓ p K $$ [$HD $HFb $HK $Hkk $HU $Hflag] with ⟨HT, HD, HK, Hd⟩
  · ipureintro
    exact hk
  iapply HΦ
  iframe HT HD HK Hd

/-- `set` may be stored bare: the triple claim of `set_spec`, at every thread, is known, from its
first step and its body. -/
theorem set_known : ∃ μ : Measure, ∀ (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer) (p : Parent)
    (K : OblIds),
    ⊢@{S.iProp} known(l{{ thCarriers j D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗
        ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&set) #l) @ j ; ⊤
    l{{ v, ⌜v = hl_val(#())⌝ ∗ thCarriers j D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }}) := by
  obtain ⟨μ, hbody⟩ := set_body_spec (S := S)
  refine ⟨1 + μ, fun D l k ℓ p K => ?_⟩
  unfold set
  refine Sig.known_intro_pure_step_triple fun G _ C i {r g} => ?_
  iintro %Φ ⟨-, HD, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, HFb⟩
  ihave HF := Obl.fuels_init D 1 0 $$ HF
  iexists D, ∅
  isplitl [HD HF]
  · iapply stepPre_nil $$ HD HF
  iintro ⟨HT, HD, -⟩
  lwp_expr_simp
  lwp_apply hbody i D l k ℓ p K $$ [$HD $HFb $HK $Hkk $HU $Hflag] with ⟨HT, HD, HK, Hd⟩
  · ipureintro
    exact hk
  iapply HΦ
  iframe HT HD HK Hd
  ipureintro
  rfl

/-- `wait` returns `1` with `k` discharged: the fuel `μ` of each obligation of the bill `D` of the
thread is at the layer above `ℓ`, and `wait` terminates because the setter holds `k`. -/
theorem wait_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId)
    (ℓ : Layer),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓ.succ μ) ∗ isFlag l k ℓ }}
      hl(v(&wait) #l) @ i
    l{{ RET hl_val(#1); thCarriers i D ∗ Obl.discharged k }} := by
  refine ⟨5 * ▽ + 5, fun i D l k ℓ => ?_⟩
  lwp_start
  iintro ⟨HD, HF, #Hflag⟩ HΦ
  unfold isFlag
  icases Hflag with ⟨#Wk, #HA⟩
  icases (Obl.fuel_add_set D ℓ.succ (5 * ▽) 5).1 $$ HF with ⟨HFw, HF⟩
  imod Wit.layer_ind k ℓ D ℓ.succ 5
    iprop(threadExpr i C hl(v(&wait) #l) -∗ thCarriers i D -∗
      (threadExpr i C (ofVal hl_val(#1)) ∗ (thCarriers i D ∗ Obl.discharged k) -∗
        Φ hl_val(#1)) -∗
      ([∗set] g ∈ D, Obl.fuel g ℓ.succ 5) -∗ LWP hl(v(&wait) #l) @ G ; i ; ⊤ {{ Φ }})
    (Ordinal.lt_succ ℓ) $$ [HFw] with HP
  · isplitl []
    · iintro !> IH
      imodintro
      iintro HT HD HΦ HF
      ihave HF := Obl.fuels_init D 5 ℓ.succ $$ HF
      unfold wait
      lwp_rec
      lwp_bind hl(!#l)
      iinv HA with (Hinv | ⟨#Hd, Hl⟩) Hclose
      · imod Level.untilI_acc (G := G) (E := ⊤ \ ↑alwaysN) $$ Hinv with ⟨Hl, Hucl⟩
        lwp_load $$ Wk with HW
        lwp_value
        imodintro
        imod Hucl $$ Hl with Hu
        icases HW with (Hc | #Hd)
        rotate_left
        · iexfalso
          iapply Level.untilI_discharged_false $$ Hu Hd
        imodintro
        imod Hclose $$ [Hu]
        · ileft
          iexact Hu
        imodintro
        lwp_pures
        imod IH $$ Hc with ⟨HF, HP⟩
        iapply HP $$ HT HD HΦ HF
      · lwp_load
        lwp_value
        imodintro
        imod Hclose $$ [Hl]
        · iright
          iframe Hl Hd
        imodintro
        lwp_pures
        lwp_value
        imodintro
        iapply HΦ
        iframe HT HD Hd
    iframe Wk HFw
  iapply HP $$ HT HD HΦ HF

end Specs

/-! ## The runs -/

/-- The flag as a property of the runs: always, `0` until `1`, or `1`. It may go back to `0`
(`flagRun_goes_back`). -/
def isFlagTr (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ ((pointsToTr l hl_val(#0) Uₜ pointsToTr l hl_val(#1)) ∨ₜ pointsToTr l hl_val(#1))

theorem flagTrSpec_external_subset (l : Loc) : flagTrSpec l ⊆ isFlagTr l :=
  fun _ ⟨_, h⟩ m hm => (h m hm).imp id And.right

/-- The run `0, 1, 0, 1, 1, …` of the flag, with an empty pool and no events. -/
def flagRun (l : Loc) (n : Nat) : EventCfg Exp State Empty :=
  (([], ⟨(∅ : Std.ExtTreeMap Loc (Option Val) compare).insert l
    (some (if n = 0 ∨ n = 2 then hl_val(#0) else hl_val(#1)))⟩), [])

theorem flagRun_at (l : Loc) (m : Nat) (v : Val) :
    (pointsToTr l v) ⟨m, flagRun l⟩ ↔ v = if m = 0 ∨ m = 2 then hl_val(#0) else hl_val(#1) := by
  simp only [TrProp.state, TrProp.stateEvents, Trace.now, flagRun, PointsToSat]
  rw [Std.ExtTreeMap.getElem?_insert_self]
  simp [eq_comm]

/-- The run satisfies the guarantee of the handle … -/
theorem flagRun_satisfies_guarantee (l : Loc) : flagTrSpec l ⟨0, flagRun l⟩ := by
  refine ⟨trivial, fun m _ => ?_⟩
  by_cases hm : m = 0 ∨ m = 2
  · refine .inl ⟨m + 1, Nat.le_succ m, (flagRun_at l _ _).mpr (ite_eq_right (by omega)).symm,
      fun n (hn : m ≤ n) (hn' : n < m + 1) =>
        (flagRun_at l _ _).mpr (ite_eq_left (by omega)).symm⟩
  · exact .inr ⟨trivial, (flagRun_at l _ _).mpr (ite_eq_right hm).symm⟩

/-- … although the flag goes back to `0`: the guarantee is a property of each state, not of the
history. -/
theorem flagRun_goes_back (l : Loc) :
    ¬ (□ₜ (pointsToTr l hl_val(#1) →ₜ □ₜ pointsToTr l hl_val(#1))) ⟨0, flagRun l⟩ := fun h =>
  absurd ((flagRun_at l 2 hl_val(#1)).mp <|
    h 1 (Nat.zero_le _) ((flagRun_at l 1 hl_val(#1)).mpr (ite_eq_right (by omega)).symm) 2
      (Nat.le_succ 1)) (by decide)

end Lantana.HeapLang.Flag

end

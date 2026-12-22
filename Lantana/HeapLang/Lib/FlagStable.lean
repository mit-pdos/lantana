/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Flag

/-! # The stable flag

The flag of `Lantana.HeapLang.Flag`, with its programs `Flag.init`, `Flag.set` and `Flag.wait`,
whose set flag is an always of its own: the right formula of the until is
`alwaysI 0 valueN (l ↦ 1)`, which `Flag.set` allocates after its store. The until holds an always,
so it is at level `1`, and the always of the handle at level `2`, one above the flag's. The
guarantee then speaks of the history: once the flag is `1`, it stays `1` (`flagTrSpec_stays`), and
the run `Flag.flagRun`, which satisfies the flag's guarantee, violates this one
(`flagRun_violates_guarantee`).

## Main statements
`isFlag_init`, `guar_isFlag`, `guar_flagTk`, `isFlag_response`, `init_spec`, `init_thread_spec`,
`set_body_spec`, `set_spec`, `set_known`, `wait_spec`, `flagTrSpec_stays`,
`flagRun_violates_guarantee` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.FlagStable
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.Flag (flagN alwaysN pointsToN flagRun)
open Ordinals (Ordinal)
open Iris.ProgramLogic.ToVal (ofVal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-- The namespace of the always of the set flag. -/
abbrev valueN : Namespace := flagN.@"value"

/-! ## The handle -/

section Predicates
variable {S : Sig}

/-- The setter's token: half of the until on `k`, `0` until `1` forever. -/
def flagTk (l : Loc) (k : OblId) : S.iProp :=
  untilI 1 pointsToN k (Qp.half 1) (l ↦ hl_val(#0)) (alwaysI 0 valueN (l ↦ hl_val(#1)))

instance flagTk_hasCode (l : Loc) (k : OblId) : HasCode S.level (flagTk (S := S) l k) := by
  unfold flagTk; infer_instance

/-- The content of the stable flag's always: the other half of the until, or `k` discharged and
the flag `1` forever. It names the token: with the until written out, the search for the guarantee
of the handle exceeds `synthInstance.maxSize` and loses the second disjunct. -/
abbrev flagInv (l : Loc) (k : OblId) : S.Code :=
  code(flagTk l k ∨ (Obl.discharged k ∗ alwaysI 0 valueN (l ↦ hl_val(#1))))

/-- The stable flag `l` on the obligation `k` of the witness layer `ℓ`. -/
def isFlag (l : Loc) (k : OblId) (ℓ : Layer) : S.iProp :=
  iprop(Wit.layer k ℓ ∗ alwaysI 2 alwaysN (flagInv l k))

instance isFlag_persistent (l : Loc) (k : OblId) (ℓ : Layer) :
    Persistent (isFlag (S := S) l k ℓ) := by
  unfold isFlag; infer_instance

instance isFlag_hasCode (l : Loc) (k : OblId) (ℓ : Layer) :
    HasCode S.level (isFlag (S := S) l k ℓ) := by
  unfold isFlag; infer_instance

/-- The trace property of the handle: always, `0` until `1` forever, or `1` forever. -/
def flagTrSpec (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  ⌜True⌝ₜ ∧ₜ □ₜ ((pointsToTr l hl_val(#0) Uₜ □ₜ pointsToTr l hl_val(#1)) ∨ₜ
    (⌜True⌝ₜ ∧ₜ □ₜ pointsToTr l hl_val(#1)))

/-- The trace property of the token: `0` until `1` forever. -/
def tokenTrSpec (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  pointsToTr l hl_val(#0) Uₜ □ₜ pointsToTr l hl_val(#1)

/-- The guarantee of the token as an instance. -/
instance guarOfAt_flagTk (G : S.Know) (l : Loc) (k : OblId) {t : Ordinal.{0}}
    [RankLe (Rank.succ 1) t] :
    GuarOfAt S.bound (S.level.dec G) t (flagTk l k) (tokenTrSpec l) := by
  unfold flagTk tokenTrSpec; infer_instance

/-- The guarantee of the handle as an instance, inferred, for the guarantees of the formulas that
hold a stable flag. -/
instance guarOfAt_isFlag (G : S.Know) (l : Loc) (k : OblId) (ℓ : Layer) {t : Ordinal.{0}}
    [RankLe (Rank.succ 2) t] :
    GuarOfAt S.bound (S.level.dec G) t (isFlag l k ℓ) (flagTrSpec l) := by
  unfold isFlag flagTrSpec; infer_instance

theorem guar_isFlag (l : Loc) (k : OblId) (ℓ : Layer) : ⊢ isFlag l k ℓ ⊨ₜ[3] flagTrSpec l :=
  GuarOfAt.guar_of

theorem guar_flagTk (l : Loc) (k : OblId) : ⊢ flagTk l k ⊨ₜ[2] tokenTrSpec l :=
  GuarOfAt.guar_of

/-- The response property: whenever the flag is `0`, it is eventually `1` forever. -/
def flagResponse (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ (pointsToTr l hl_val(#0) →ₜ ◇ₜ □ₜ pointsToTr l hl_val(#1))

/-- The until gives the eventually, and in the other branch the always holds now: unlike the
flag's, the proof does not use that the flag is `0`. -/
theorem flagTrSpec_flagResponse (l : Loc) : flagTrSpec l ⊆ flagResponse l := by
  intro τ ⟨_, h⟩ m hm _
  rcases h m hm with hU | ⟨_, h₁⟩
  · exact TrProp.until_eventually _ hU
  · exact TrProp.eventually_intro _ h₁

theorem isFlag_response (l : Loc) (k : OblId) (ℓ : Layer) :
    ⊢ isFlag l k ℓ ⊨ₜ[3] flagResponse l :=
  (guar_isFlag l k ℓ).trans (guarAt_weaken (flagTrSpec_flagResponse l))

/-- A stable flag exists: its location is seen on the trace, its obligation and layer are not. -/
theorem guar_exists_isFlag :
    ⊢ iprop(∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag (S := S) x k ℓ) ⊨ₜ[3]
      ∃ₜ x : Loc, flagTrSpec x :=
  IntoGuarAt.into_guar

/-- A stable flag is allocated with its token from a location that holds `0`, on a new obligation
of the parent `p`, added to its children `K` and its bill `D`. -/
theorem isFlag_init {G : S.Know} {E : NSet Name} (l : Loc) (p : Parent) (K D : OblIds)
    (ℓ : Layer) (μ : Measure) :
    Par.le p ℓ ⊢ l ↦ hl_val(#0) -∗ Par.kids p K -∗ Par.bill p D -∗
      |={E}=>m[G] ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (D.insert k) ∗
        oblKids k ∅ ∗ Obl.fuel k ℓ μ ∗ flagTk l k ∗ isFlag l k ℓ := by
  iintro #Hle Hl HK HD
  imod Level.untilI_alloc (E := E) p K D ℓ μ $$ Hle HK HD with ⟨%k, %hk, HK, HD, Hkk, Hf, #Wk, H⟩
  imod H $$ %E %1 %pointsToN %code(l ↦ hl_val(#0)) %code(alwaysI 0 valueN (l ↦ hl_val(#1))) Hl
    with H
  icases Level.untilI_frac_split (q₁ := Qp.half 1) (q₂ := Qp.half 1) (Qp.half_add_half 1).symm
    $$ H with ⟨H1, H2⟩
  imod Level.alwaysI_alloc (E := E) (s := 2) (N := alwaysN) (p := flagInv l k) $$ [H1] with #HA
  · ileft
    unfold flagTk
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

/-- `Flag.init` makes a stable flag on a new obligation `k` of the parent `p`, at the layer `ℓ`
with the fuel `m`, added to its children `K` and its bill `D'`; the steps are paid by the bill `D`
of the thread with the fuel `μ` of each of its obligations. -/
theorem init_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (ℓ : Layer) (m : Measure)
    (p : Parent) (K D' : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.le p ℓ ∗ Par.kids p K ∗
        Par.bill p D' }}
      hl(v(&Flag.init) #()) @ i
    l{{ (l : Loc) (k : OblId), RET hl_val(#l); thCarriers i D ∗ ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗
        Par.bill p (D'.insert k) ∗ oblKids k ∅ ∗ Obl.fuel k ℓ m ∗ flagTk l k ∗ isFlag l k ℓ }} := by
  refine ⟨2, fun i D ℓ m p K D' => ?_⟩
  lwp_start
  iintro ⟨HD, HF, #Hle, HK, HD'⟩ HΦ
  ihave HF := Obl.fuels_init D 2 0 $$ HF
  unfold Flag.init
  lwp_pures
  lwp_alloc l with Hl
  lwp_value
  imod isFlag_init l p K D' ℓ m $$ Hle Hl HK HD' with ⟨%k, %hk, HK, HD', Hkk, Hf, Htk, #Hflag⟩
  imodintro
  iapply HΦ $$ %l %k
  iframe HT HD HK HD' Hkk Hf Htk Hflag
  ipureintro
  exact hk

/-- `Flag.init` when the new obligation is a child of the calling thread: it is added to the
thread's children `K` and to its bill `D`, which pays the steps. -/
theorem init_thread_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (ℓ : Layer)
    (m : Measure) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ thKids i K }}
      hl(v(&Flag.init) #()) @ i
    l{{ (l : Loc) (k : OblId), RET hl_val(#l); thCarriers i (D.insert k) ∗ ⌜k ∉ K⌝ ∗
        thKids i (K.insert k) ∗ oblKids k ∅ ∗ Obl.fuel k ℓ m ∗ flagTk l k ∗ isFlag l k ℓ }} := by
  refine ⟨2, fun i D ℓ m K => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK⟩ HΦ
  ihave HF := Obl.fuels_init D 2 0 $$ HF
  unfold Flag.init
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

/-- The body of `Flag.set`, the store, at the stable flag: from the token and a child `k` of the
parent `p` with no children of its own, it stores `1`, allocates the always of the set flag and
discharges `k`; the step is paid by the bill `D` of the thread with the fuel `μ` of each of its
obligations. The triple of `Flag.set` and its claim follow from it. -/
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
  unfold isFlag
  icases Hflag with ⟨#Wk, #HA⟩
  iinv HA with (Hinv | ⟨#Hd, -⟩)
  rotate_left
  · iexfalso
    unfold flagTk
    iapply Level.untilI_discharged_false $$ HU Hd
  unfold flagTk
  ihave HU := Level.untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ HU Hinv
  imod Level.untilI_discharge (G := G) (E := ⊤ \ ↑alwaysN) $$ HU with ⟨Hl, Hdis⟩
  lwp_store
  lwp_value
  imod Level.alwaysI_alloc (G := G) (s := 0) (N := valueN) (p := code(l ↦ hl_val(#1))) $$ Hl
    with #Av
  imod Hdis $$ %p %K %hk HK Hkk Av %_ with H
  imodintro
  imod H with ⟨-, HK, #Hd⟩
  imodintro
  isplitl []
  · iright
    iframe Av
    iexact Hd
  iapply HΦ
  iframe HT HD HK Hd

/-- `Flag.set` discharges the stable flag's obligation: its first step, then its body. -/
theorem set_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (p : Parent) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&Flag.set) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  obtain ⟨μ, hbody⟩ := set_body_spec (S := S)
  refine ⟨1 + μ, fun i D l k ℓ p K => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, HFb⟩
  ihave HF := Obl.fuels_init D 1 0 $$ HF
  unfold Flag.set
  lwp_pures
  lwp_apply hbody i D l k ℓ p K $$ [$HD $HFb $HK $Hkk $HU $Hflag] with ⟨HT, HD, HK, Hd⟩
  · ipureintro
    exact hk
  iapply HΦ
  iframe HT HD HK Hd

/-- `Flag.set` may be stored bare at the stable flag: the triple claim of `set_spec`, at every
thread, is known, from its first step and its body. -/
theorem set_known : ∃ μ : Measure, ∀ (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer) (p : Parent)
    (K : OblIds),
    ⊢@{S.iProp} known(l{{ thCarriers j D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗
        ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&Flag.set) #l) @ j ; ⊤
    l{{ v, ⌜v = hl_val(#())⌝ ∗ thCarriers j D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }}) := by
  obtain ⟨μ, hbody⟩ := set_body_spec (S := S)
  refine ⟨1 + μ, fun D l k ℓ p K => ?_⟩
  unfold Flag.set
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

/-- `Flag.wait` returns `1` with `k` discharged: the fuel `μ` of each obligation of the bill `D` of
the thread is at the layer above `ℓ`, and `Flag.wait` terminates because the setter holds `k`. -/
theorem wait_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId)
    (ℓ : Layer),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓ.succ μ) ∗ isFlag l k ℓ }}
      hl(v(&Flag.wait) #l) @ i
    l{{ RET hl_val(#1); thCarriers i D ∗ Obl.discharged k }} := by
  refine ⟨5 * ▽ + 5, fun i D l k ℓ => ?_⟩
  lwp_start
  iintro ⟨HD, HF, #Hflag⟩ HΦ
  unfold isFlag
  icases Hflag with ⟨#Wk, #HA⟩
  icases (Obl.fuel_add_set D ℓ.succ (5 * ▽) 5).1 $$ HF with ⟨HFw, HF⟩
  imod Wit.layer_ind k ℓ D ℓ.succ 5
    iprop(threadExpr i C hl(v(&Flag.wait) #l) -∗ thCarriers i D -∗
      (threadExpr i C (ofVal hl_val(#1)) ∗ (thCarriers i D ∗ Obl.discharged k) -∗
        Φ hl_val(#1)) -∗
      ([∗set] g ∈ D, Obl.fuel g ℓ.succ 5) -∗ LWP hl(v(&Flag.wait) #l) @ G ; i ; ⊤ {{ Φ }})
    (Ordinal.lt_succ ℓ) $$ [HFw] with HP
  · isplitl []
    · iintro !> IH
      imodintro
      iintro HT HD HΦ HF
      ihave HF := Obl.fuels_init D 5 ℓ.succ $$ HF
      unfold Flag.wait
      lwp_rec
      lwp_bind hl(!#l)
      iinv HA with (Hinv | ⟨#Hd, #Av⟩) Hclose
      · unfold flagTk
        imod Level.untilI_acc (G := G) (E := ⊤ \ ↑alwaysN) $$ Hinv with ⟨Hl, Hucl⟩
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
      · iinv Av with Hl Hvclose
        lwp_load
        lwp_value
        imodintro
        imod Hvclose $$ Hl
        imodintro
        imod Hclose $$ []
        · iright
          iframe Av Hd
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

/-- The stable flag as a property of the runs: always, `0` until `1` forever, or `1` forever. -/
def isFlagTr (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ ((pointsToTr l hl_val(#0) Uₜ □ₜ pointsToTr l hl_val(#1)) ∨ₜ □ₜ pointsToTr l hl_val(#1))

theorem flagTrSpec_external_subset (l : Loc) : flagTrSpec l ⊆ isFlagTr l :=
  fun _ ⟨_, h⟩ m hm => (h m hm).imp id And.right

/-- Once the flag is `1`, it stays `1`. -/
def flagStaysTr (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ (pointsToTr l hl_val(#1) →ₜ □ₜ pointsToTr l hl_val(#1))

/-- When the flag is `1`, the until, whose left formula is `0`, is fulfilled. -/
theorem isFlagTr_stays (l : Loc) : isFlagTr l ⊆ flagStaysTr l := by
  intro τ h m hm h₁
  rcases h m hm with hU | hA
  · rcases TrProp.until_unfold _ hU with hA | ⟨h₀, _⟩
    · exact hA
    · exact absurd (pointsToTr_agree h₀ h₁) (by decide)
  · exact hA

/-- The guarantee of the handle says that once the flag is `1`, it stays `1`. -/
theorem flagTrSpec_stays (l : Loc) : flagTrSpec l ⊆ flagStaysTr l :=
  TrProp.subset_trans (flagTrSpec_external_subset l) (isFlagTr_stays l)

/-- The run `Flag.flagRun`, `0, 1, 0, 1, 1, …`, goes back to `0` … -/
theorem flagRun_goes_back (l : Loc) : ¬ flagStaysTr l ⟨0, flagRun l⟩ :=
  Flag.flagRun_goes_back l

/-- … so it satisfies the guarantee of the flag (`Flag.flagRun_satisfies_guarantee`), but not
the guarantee of the stable flag. -/
theorem flagRun_violates_guarantee (l : Loc) : ¬ flagTrSpec l ⟨0, flagRun l⟩ :=
  fun h => flagRun_goes_back l (flagTrSpec_stays l _ h)

end Lantana.HeapLang.FlagStable

end

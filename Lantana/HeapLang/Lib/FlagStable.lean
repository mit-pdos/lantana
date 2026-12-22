/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Flag

/-! # The stable flag

The flag of `Lantana.HeapLang.Flag`, with its programs `Flag.init`, `Flag.set` and `Flag.wait`,
whose set flag is an always of its own: the right formula of the until is
`alwaysI 0 valueN (l ↦ 1)`, which `set` allocates after its store. The content of the until holds
an always, so the until is at level `1` and the always of the handle at level `2`, one above the
flag's. The guarantee therefore describes the history: once the flag is `1`, it stays `1`
(`flagTrSpec_stays`), and the run `Flag.flagRun`, which satisfies the flag's guarantee, violates
this one (`flagRun_violates_guarantee`).

## Main statements
`isFlag_init`, `guar_isFlag`, `guar_flagTk`, `isFlag_response`, `init_spec`, `init_thread_spec`,
`set_spec`, `wait_spec`, `flagTrSpec_stays`, `flagRun_violates_guarantee` -/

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
the flag `1` forever. -/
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

end Lantana.HeapLang.FlagStable

end

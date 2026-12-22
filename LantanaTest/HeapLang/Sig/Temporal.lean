/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Temporal
public import Lantana.HeapLang.TacticsHeap
public import Lantana.HeapLang.TemporalLaws
public import Lantana.ProofMode.CodeBinders

/-! # Tests of the temporal formulas of a signature

At a variable signature: a cell in an always, allocated, with its guarantee, and read by `iinv`
under it; the words always, until and the invariant of an obligation, with their guarantees
inferred through their codes; and a flag written with them (an always that holds half of an
until), its guarantee, its allocation and the triple of its setter (`isFlag_init`, `set_spec`). -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Sig.Temporal
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.Formula Lantana.HeapLang Lantana.HeapLangNotation
open Ordinals (Ordinal)
open scoped Lantana.TrProp

section Cell
variable {S : Sig} (G : S.Know) (N : Namespace) (l : Loc)

/-- A location holding a number. -/
abbrev cell : S.Code := code(∃ n : Nat, l ↦ hl_val(#n))

example : (l ↦ hl_val(#0) : S.iProp) ⊢ S.mupdAt G ⊤ ⊤ (S.alwaysI 0 N (cell l)) := by
  iintro Hl
  iapply Level.alwaysI_alloc
  iexists 0
  iexact Hl

example : ⊢ S.guarAt G 1 (S.alwaysI 0 N (cell l))
    (□ₜ TrProp.exists fun n : Nat => pointsToTr l hl_val(#n)) :=
  GuarOfAt.guar_of

/-- A points-to at half the fraction, checked against the property at the whole fraction: the
fraction plays no role in the state predicate, which instance search unfolds. -/
example : ⊢ S.guarAt G 0 (l ↦{.own (Qp.half 1)} hl_val(#0)) (pointsToTr l hl_val(#0)) :=
  IntoGuarAt.into_guar

theorem cell_read (C : List ECtxItem) (i : ThreadId) (D : OblIds) (Φ : Val → S.iProp) :
    S.alwaysI 0 N (cell l) ⊢ threadExpr i C hl(!#l) -∗ thCarriers i D -∗ Obl.fuels D 1 -∗
      (∀ n : Nat, threadExpr i C hl(#n) -∗ thCarriers i D -∗ Φ hl_val(#n)) -∗
      S.lwpAt G i ⊤ hl(!#l) Φ := by
  iintro #H HT HD HF HΦ
  iinv H with ⟨%n, Hl⟩
  lwp_load
  lwp_value
  imodintro
  imodintro
  isplitl [Hl]
  · iexists n
    iexact Hl
  iapply HΦ $$ HT HD

end Cell

section Words
variable {S : Sig} (G : S.Know) (N N' : Namespace) (k : OblId) (p p' : S.Code)
  {P Q : S.level.PredK} [p.Means P] [p'.Means Q]

example : P G ⊢ S.mupdAt G ⊤ ⊤ (S.alwaysI 0 N p) :=
  S.level.alwaysI_alloc 0 N p

example : Obl.variant k (P G) (Q G) ⊢ S.fupdAt G ⊤ ⊤ (S.oblInv N k p p') :=
  S.level.oblInv_alloc N k p p'

example : ⊢ S.guarAt G 1 (S.alwaysI 0 N p) (□ₜ S.canon 0 p) :=
  Level.guar_alwaysI Ordinal.zero_lt_one

example : ⊢ S.guar 1 (S.untilI 0 N k 1 p p') (S.canon 0 p Uₜ S.canon 0 p') :=
  Level.guar_untilI Ordinal.zero_lt_one

example : S.untilI 0 N k 1 p p' ⊢ Obl.assigned k (Qp.half 1) ∗ S.untilIPers 0 N k p p' :=
  Level.untilI_split

theorem oblInv_open (Φ : S.iProp) :
    S.oblInv N k p p' ⊢ (Obl.variant k (P G) (Q G) -∗ S.fupdAt G (⊤ \ ↑N) (⊤ \ ↑N)
      iprop(Obl.variant k (P G) (Q G) ∗ Φ)) -∗ S.fupdAt G ⊤ ⊤ Φ := by
  iintro #H Hstep
  iinv H with HV
  imod Hstep $$ HV with ⟨HV, HΦ⟩
  imodintro
  iframe HV
  imodintro
  iexact HΦ

/-- A finally inside the code of an always: the finally has a code through the words. -/
abbrev promise (l : Loc) : S.Code :=
  code(S.finallyI 0 N' k 1 code(l ↦ hl_val(#1)) ∨ Obl.discharged k)

example (l : Loc) :
    S.finallyI 0 N' k 1 code(l ↦ hl_val(#1)) ⊢ S.mupdAt G ⊤ ⊤ (S.alwaysI 1 N (promise N' k l)) := by
  iintro H
  iapply Level.alwaysI_alloc
  ileft
  iexact H

/-- The guarantee of an always of a finally, inferred through the words. -/
example (l : Loc) : ⊢ S.guar 2 (S.alwaysI 1 N (promise N' k l))
    (□ₜ ((◇ₜ pointsToTr l hl_val(#1)) ∨ₜ ⌜True⌝ₜ)) :=
  GuarOfAt.guar_of

/-- The guarantee of an until of two codes, checked against their canonical properties through
the words. -/
example : ⊢ S.guar 2 (S.alwaysI 1 N code(S.untilI 0 N' k 1 p p'))
    (□ₜ (S.canon 0 p Uₜ S.canon 0 p')) :=
  IntoGuarAt.into_guar

end Words

section Flag
variable {S : Sig}

/-- `λ x, x ← 1`. -/
def set : Val := hl_val(λ x, x ← #1)

/-- The root namespace of the flag. -/
abbrev flagN : Namespace := nroot.@"flag"

/-- The namespace of the flag's always. -/
abbrev alwaysN : Namespace := flagN.@"always"

/-- The namespace of the flag's until. -/
abbrev pointsToN : Namespace := flagN.@"pointsto"

/-- The content of the flag's always: half of the until on `k`, `0` until `1`, or `k` discharged
and the flag `1`. -/
abbrev flagInv (l : Loc) (k : OblId) : S.Code :=
  code(S.untilI 0 pointsToN k (Qp.half 1) code(l ↦ hl_val(#0)) code(l ↦ hl_val(#1)) ∨
    (Obl.discharged k ∗ l ↦ hl_val(#1)))

/-- The flag `l` on the obligation `k` of the witness layer `ℓ`. -/
def isFlag (l : Loc) (k : OblId) (ℓ : Layer) : S.iProp :=
  iprop(Wit.layer k ℓ ∗ S.alwaysI 1 alwaysN (flagInv l k))

/-- The setter's token: the other half of the until. -/
def flagTk (l : Loc) (k : OblId) : S.iProp :=
  S.untilI 0 pointsToN k (Qp.half 1) code(l ↦ hl_val(#0)) code(l ↦ hl_val(#1))

instance isFlag_persistent (l : Loc) (k : OblId) (ℓ : Layer) :
    Persistent (isFlag (S := S) l k ℓ) := by
  unfold isFlag; infer_instance

/-- The flag is a code. -/
instance isFlag_hasCode (l : Loc) (k : OblId) (ℓ : Layer) :
    HasCode S.level (isFlag (S := S) l k ℓ) := by
  unfold isFlag; infer_instance

/-- The flag's trace property: always, `0` until `1`, or `1`. -/
abbrev flagTrSpec (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  ⌜True⌝ₜ ∧ₜ □ₜ ((pointsToTr l hl_val(#0) Uₜ pointsToTr l hl_val(#1)) ∨ₜ
    (⌜True⌝ₜ ∧ₜ pointsToTr l hl_val(#1)))

/-- The flag's guarantee as an instance, inferred, for the guarantees of the formulas that hold
a flag. -/
instance guarOfAt_isFlag (G : S.Know) (l : Loc) (k : OblId) (ℓ : Layer) {t : Ordinal.{0}}
    [RankLe (Rank.succ 1) t] :
    GuarOfAt S.bound (S.level.dec G) t (isFlag l k ℓ) (flagTrSpec l) := by
  unfold isFlag; infer_instance

theorem guar_isFlag (l : Loc) (k : OblId) (ℓ : Layer) :
    ⊢ S.guar 2 (isFlag l k ℓ) (flagTrSpec l) :=
  GuarOfAt.guar_of

/-- A flag exists: its location is seen on the trace, its obligation and layer are not. -/
example : ⊢ S.guar 2 iprop(∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag x k ℓ)
    (TrProp.exists fun x : Loc => flagTrSpec x) :=
  IntoGuarAt.into_guar

theorem isFlag_init (G : S.Know) (E : NSet Name) (l : Loc) (p : Parent) (K D : OblIds)
    (ℓ : Layer) (μ : Measure) :
    Par.le p ℓ ⊢ l ↦ hl_val(#0) -∗ Par.kids p K -∗ Par.bill p D -∗
      S.mupdAt G E E iprop(∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗
        Par.bill p (D.insert k) ∗ oblKids k ∅ ∗ Obl.fuel k ℓ μ ∗ flagTk l k ∗ isFlag l k ℓ) := by
  iintro #Hle Hl Kp HD
  imod Level.untilI_alloc (E := E) p K D ℓ μ $$ Hle Kp HD with ⟨%k, %hk, Kp, HD, Kk, Fk, #Wk, H⟩
  imod H $$ %E %0 %pointsToN %code(l ↦ hl_val(#0)) %code(l ↦ hl_val(#1)) Hl with H
  icases Level.untilI_frac_split (q₁ := Qp.half 1) (q₂ := Qp.half 1) (Qp.half_add_half 1).symm
    $$ H with ⟨H1, H2⟩
  imod Level.alwaysI_alloc (E := E) (s := 1) (N := alwaysN) (p := flagInv l k) $$ [H1] with #HA
  · ileft
    iexact H1
  imodintro
  iexists k
  unfold flagTk isFlag
  iframe Kp HD Kk Fk H2 Wk HA
  ipureintro
  exact hk

theorem set_spec : ∃ μ : Measure, ∀ (G : S.Know) (i : ThreadId) (l : Loc) (D : OblIds)
    (p : Parent) (K : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem) (Φ : Val → S.iProp),
    ⊢ (threadExpr i C hl(v(&set) #l) ∗ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗
        Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ) -∗
      (threadExpr i C hl(#()) -∗ thCarriers i D -∗ Par.kids p (K.erase k) -∗
        Obl.discharged k -∗ Φ hl_val(#())) -∗
      S.lwpAt G i ⊤ hl(v(&set) #l) Φ := by
  refine ⟨2, fun G i l D p K k ℓ C Φ => ?_⟩
  iintro ⟨HT, HD, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  ihave HF := Obl.fuels_init D 2 0 $$ HF
  unfold isFlag set flagTk
  icases Hflag with ⟨#Wk, #HA⟩
  lwp_pures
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
  iapply HΦ $$ HT HD HK Hd

end Flag

end LantanaTest.HeapLang.Sig.Temporal

end

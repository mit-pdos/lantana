/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Flag
public import Lantana.Extensions.ProgramLogic.WeakestPre.Link

/-! # A library as a call specification, above the interface

At a signature the calls of the judgment at a knowledge `G` are the claims of `G`
(`S.glwpAt G` is against `S.callsAt G`), and a library is called by its specifications. The
general layer keeps call specifications given by triples; this test joins the two. At a variable
signature:
* the flag's `set` and `wait` as call specifications by triples, with the pre- and
  postconditions of `Flag.set_spec` and `Flag.wait_spec` and the token of the caller (`setSpec`,
  `waitSpec`), and their union `flagSpec`;
* a client that calls both, against any `J` that contains the union (`setWait_spec`), by
  `LCallSpec.glwp_call_triples`, at any bound and decoder;
* the closing: client code against `flagSpec μs μw ∪ S.callsAt G` is a judgment of the interface
  at `G`, from the flag's specifications (`flagSpec_close`, by `LCallSpec.plwp_close_triples`
  twice);
* the client's triple at the interface, from the two (`setWait_triple`). -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Sig.CallSpec
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Flag (flagTk isFlag)
open Iris.ProgramLogic.ToVal (ofVal)
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig Lantana.Measure

/-- `λ x, set x; wait x`. -/
def setWait : Val := hl_val(λ x, v(&Flag.set) x; v(&Flag.wait) x)

variable {S : Sig}

/-! ## The operations -/

/-- `set #l` at the measure `μ`: the precondition and the postcondition of `Flag.set_spec`, with
the token of the caller in the context `C`. -/
abbrev setSpec (μ : Measure) : LCallSpec S.Base S.GF Exp Val :=
  .triples (α := OblIds × Loc × OblId × Layer × Parent × OblIds × List ECtxItem)
    (fun (D, l, k, ℓ, p, K, C) i => iprop(threadExpr i C hl(v(&Flag.set) #l) ∗ thCarriers i D ∗
      ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗ flagTk l k ∗
      isFlag l k ℓ))
    (fun (_, l, _) => hl(v(&Flag.set) #l)) (fun _ => ⊤)
    (fun (D, _, k, _, p, K, C) i v => iprop(⌜v = hl_val(#())⌝ ∗ threadExpr i C (ofVal v) ∗
      thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k))

/-- `wait #l` at the measure `μ`: the precondition and the postcondition of `Flag.wait_spec`,
with the token of the caller in the context `C`. -/
abbrev waitSpec (μ : Measure) : LCallSpec S.Base S.GF Exp Val :=
  .triples (α := OblIds × Loc × OblId × Layer × List ECtxItem)
    (fun (D, l, k, ℓ, C) i => iprop(threadExpr i C hl(v(&Flag.wait) #l) ∗ thCarriers i D ∗
      ([∗set] g ∈ D, Obl.fuel g ℓ.succ μ) ∗ isFlag l k ℓ))
    (fun (_, l, _) => hl(v(&Flag.wait) #l)) (fun _ => ⊤)
    (fun (D, _, k, _, C) i v => iprop(⌜v = Flag.v1⌝ ∗ threadExpr i C (ofVal v) ∗
      thCarriers i D ∗ Obl.discharged k))

/-- The flag as a library of two operations, at the measures of its specifications. -/
abbrev flagSpec (μs μw : Measure) : LCallSpec S.Base S.GF Exp Val :=
  setSpec μs ∪ waitSpec μw

/-! ## A client against any specification that contains the flag -/

/-- The client calls `set`, then `wait`, as operations of `J`: at any bound and decoder, its own
steps paid by `3` more units of fuel at the layer `0` for each obligation of the bill. -/
theorem setWait_spec {U : Type 3 → Type 3} [InvIn S.GF U] {β : Bound Ordinal.{2}}
    {d : Label Ordinal.{2} S.Base S.GF U → S.iProp} {μs μw : Measure}
    {J : LCallSpec S.Base S.GF Exp Val} (hJ : flagSpec μs μw ≤ J) (i : ThreadId) (D : OblIds)
    (l : Loc) (k : OblId) (ℓ : Layer) (p : Parent) (K : OblIds) (C : List ECtxItem)
    (Φ : Val → S.iProp) :
    threadExpr i C hl(v(&setWait) #l) ∗ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 (3 + μs)) ∗
      ([∗set] g ∈ D, Obl.fuel g ℓ.succ μw) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
      flagTk l k ∗ isFlag l k ℓ ∗
      (threadExpr i C (ofVal Flag.v1) ∗ thCarriers i D ∗ Par.kids p (K.erase k) ∗
        Obl.discharged k -∗ Φ Flag.v1)
      ⊢ plwp β d J ⊥ i ⊤ hl(v(&setWait) #l) Φ := by
  iintro ⟨HT, HD, HF, HFw, HK, %hk, Hkk, HU, #Hflag, HΦ⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, HFs⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold setWait
  lwp_pures
  lwp_bind hl(v(&Flag.set) #l)
  iapply LCallSpec.glwp_call_triples (LCallSpec.le_trans LCallSpec.le_union_left hJ)
    (D, l, k, ℓ, p, K, _) Iris.Std.LawfulSet.subset_refl rfl
  dsimp only
  isplitl [HT HD HFs HK Hkk HU]
  · iframe HT HD HFs HK Hkk HU Hflag
    ipureintro
    exact hk
  iintro %v ⟨%hv, HT, HD, HK, #Hd⟩
  subst hv
  lwp_pures
  iapply LCallSpec.glwp_call_triples (LCallSpec.le_trans LCallSpec.le_union_right hJ)
    (D, l, k, ℓ, _) Iris.Std.LawfulSet.subset_refl rfl
  dsimp only
  isplitl [HT HD HFw]
  · iframe HT HD HFw Hflag
  iintro %v ⟨%hv, HT, HD, -⟩
  subst hv
  iapply HΦ
  iframe HT HD HK Hd

/-! ## The closing -/

/-- The flag implements `flagSpec` at every knowledge `G`: client code against
`flagSpec μs μw ∪ S.callsAt G` is a judgment of the interface at `G`. Each operation is closed by
its specification at `G`, at no hypothesis of coinduction, where the judgment is
`plwp S.bound (S.level.dec G) (S.callsAt G) ⊥` itself. -/
theorem flagSpec_close : ∃ μs μw : Measure, ∀ (G : S.Know) (i : ThreadId) (E : NSet Name)
    (e : Exp) (Φ : Val → S.iProp),
    plwp S.bound (S.level.dec G) (flagSpec μs μw ∪ S.callsAt G) ⊥ i E e Φ ⊢ S.lwpAt G i E e Φ := by
  obtain ⟨μs, hset⟩ := Flag.set_spec (S := S)
  obtain ⟨μw, hwait⟩ := Flag.wait_spec (S := S)
  refine ⟨μs, μw, fun G i E e Φ => ?_⟩
  -- `set` is closed against `waitSpec μw ∪ S.callsAt G`, then `wait` against `S.callsAt G`.
  have hassoc : flagSpec μs μw ∪ S.callsAt G ≤ setSpec μs ∪ (waitSpec μw ∪ S.callsAt G) :=
    LCallSpec.union_le (LCallSpec.union_mono (LCallSpec.le_refl _) LCallSpec.le_union_left)
      (LCallSpec.le_trans LCallSpec.le_union_right LCallSpec.le_union_right)
  refine (glwp_mono_callSpec hassoc).trans <|
    (LCallSpec.plwp_close_triples ?_).trans (LCallSpec.plwp_close_triples ?_)
  · rintro ⟨D, l, k, ℓ, p, K, C⟩ i
    refine Entails.trans ?_ (glwp_mono_callSpec LCallSpec.le_union_right)
    iintro ⟨HT, HD, HF, HK, %hk, Hkk, HU, #Hflag⟩
    iapply (hset i D l k ℓ p K C) $$ [HT HD HF HK Hkk HU]
    · iframe HT HD HF HK Hkk HU Hflag
      ipureintro
      exact hk
    iintro ⟨HT, HD, HK, Hd⟩
    dsimp only
    iframe HT HD HK Hd
    ipureintro
    rfl
  · rintro ⟨D, l, k, ℓ, C⟩ i
    iintro ⟨HT, HD, HF, #Hflag⟩
    iapply (hwait i D l k ℓ C) $$ [HT HD HF]
    · iframe HT HD HF Hflag
    iintro ⟨HT, HD, Hd⟩
    dsimp only
    iframe HT HD Hd
    ipureintro
    rfl

/-! ## The client at the interface -/

/-- The client's triple at every knowledge, from the client against the flag as an operation and
the closing; the fuel is at the layer above the flag's, lowered to `0` for `set` and the client's
own steps. -/
theorem setWait_triple : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId)
    (ℓ : Layer) (p : Parent) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓ.succ μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
        oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&setWait) #l) @ i
    l{{ RET Flag.v1; thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  obtain ⟨μs, μw, hclose⟩ := flagSpec_close (S := S)
  refine ⟨(3 + μs) + μw, fun i D l k ℓ p K => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, HFw⟩
  imod Obl.fuel_layer_mono_set D (ℓ₁ := 0) _ (Ordinal.zero_le _) $$ HF with HF
  iapply hclose G i ⊤ _ Φ
  iapply setWait_spec LCallSpec.le_union_left i D l k ℓ p K C Φ $$ [$HT $HD $HF $HFw $HK $Hkk $HU
    $Hflag $HΦ]
  ipureintro
  exact hk

end LantanaTest.HeapLang.Sig.CallSpec

end

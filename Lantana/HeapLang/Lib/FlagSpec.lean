/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.FlagStable

/-! # What a client knows of a flag

`FlagSpec S flagTr tokenTr` is a flag as its clients use it, at the signature `S`: the handle
`isFlag` and the setter's token `flagTk`, their codes, their guarantees `flagTr` and `tokenTr`
above the level of the handle, the allocation `isFlag_init`, and the triples of `Flag.init`,
`Flag.set` and `Flag.wait` in the statements of `Lantana.HeapLang.Flag`, and the triple claim of
`Flag.set`, for a client that stores it bare. The flag and the stable flag are its two values,
`Flag.spec` and `FlagStable.spec`: a client stated over a `FlagSpec` is proved once for both.

## Main statements
`FlagSpec`, `Flag.set_known`, `FlagStable.set_known`, `Flag.spec`, `FlagStable.spec` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-- A flag at the signature `S`: the handle `isFlag l k ℓ` of the flag at `l` on the obligation
`k` of the witness layer `ℓ`, persistent, and the setter's token `flagTk l k`; the handle
guarantees `flagTr l` at every level above `level`, the token `tokenTr l` at every level from
`level`. -/
structure FlagSpec (S : Sig) (flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)) where
  /-- The level of the handle. -/
  level : Ordinal.{0}
  /-- The handle of the flag at `l`, set by discharging the obligation `k` of the witness layer
  `ℓ`. -/
  isFlag : Loc → OblId → Layer → S.iProp
  /-- The setter's token: the right to set the flag at `l` and so discharge `k`. -/
  flagTk : Loc → OblId → S.iProp
  /-- The handle is persistent. -/
  isFlag_persistent (l : Loc) (k : OblId) (ℓ : Layer) : Persistent (isFlag l k ℓ)
  /-- The handle has a code, so that it is the content of a temporal formula. -/
  isFlag_hasCode (l : Loc) (k : OblId) (ℓ : Layer) : HasCode S.level (isFlag l k ℓ)
  /-- The token has a code. -/
  flagTk_hasCode (l : Loc) (k : OblId) : HasCode S.level (flagTk l k)
  /-- The handle guarantees `flagTr l` at every level above its own. -/
  guarOfAt_isFlag (G : S.Know) (l : Loc) (k : OblId) (ℓ : Layer) {t : Ordinal.{0}}
    [RankLe (Rank.succ level) t] :
    GuarOfAt S.bound (S.level.dec G) t (isFlag l k ℓ) (flagTr l)
  /-- The token guarantees `tokenTr l` at the level of the handle and above. -/
  guarOfAt_flagTk (G : S.Know) (l : Loc) (k : OblId) {t : Ordinal.{0}} [RankLe level t] :
    GuarOfAt S.bound (S.level.dec G) t (flagTk l k) (tokenTr l)
  /-- A flag is allocated with its token from a location that holds `0`, on a new obligation of
  the parent `p`, added to its children `K` and its bill `D`. -/
  isFlag_init {G : S.Know} {E : NSet Name} (l : Loc) (p : Parent) (K D : OblIds) (ℓ : Layer)
    (μ : Measure) :
    Par.le p ℓ ⊢ l ↦ hl_val(#0) -∗ Par.kids p K -∗ Par.bill p D -∗
      |={E}=>m[G] ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (D.insert k) ∗
        oblKids k ∅ ∗ Obl.fuel k ℓ μ ∗ flagTk l k ∗ isFlag l k ℓ
  /-- `Flag.init` makes a flag on a new obligation `k` of the parent `p`. -/
  init_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (ℓ : Layer) (m : Measure)
    (p : Parent) (K D' : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.le p ℓ ∗ Par.kids p K ∗
        Par.bill p D' }}
      hl(v(&Flag.init) #()) @ i
    l{{ (l : Loc) (k : OblId), RET hl_val(#l); thCarriers i D ∗ ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗
        Par.bill p (D'.insert k) ∗ oblKids k ∅ ∗ Obl.fuel k ℓ m ∗ flagTk l k ∗ isFlag l k ℓ }}
  /-- `Flag.init` when the new obligation is a child of the calling thread. -/
  init_thread_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (ℓ : Layer) (m : Measure)
    (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ thKids i K }}
      hl(v(&Flag.init) #()) @ i
    l{{ (l : Loc) (k : OblId), RET hl_val(#l); thCarriers i (D.insert k) ∗ ⌜k ∉ K⌝ ∗
        thKids i (K.insert k) ∗ oblKids k ∅ ∗ Obl.fuel k ℓ m ∗ flagTk l k ∗ isFlag l k ℓ }}
  /-- `Flag.set` sets the flag and discharges `k`, a child of the parent `p` with no children of
  its own. -/
  set_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (p : Parent) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&Flag.set) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }}
  /-- `Flag.set` may be stored bare: the triple claim of `set_spec`, at every thread, is known. -/
  set_known : ∃ μ : Measure, ∀ (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer) (p : Parent)
    (K : OblIds),
    ⊢@{S.iProp} known(l{{ thCarriers j D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗
        ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&Flag.set) #l) @ j ; ⊤
    l{{ v, ⌜v = hl_val(#())⌝ ∗ thCarriers j D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }})
  /-- `Flag.wait` returns `1` with `k` discharged; the caller's fuel is at the layer above the
  witness layer `ℓ`. -/
  wait_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓ.succ μ) ∗ isFlag l k ℓ }}
      hl(v(&Flag.wait) #l) @ i
    l{{ RET hl_val(#1); thCarriers i D ∗ Obl.discharged k }}

attribute [instance] FlagSpec.isFlag_persistent FlagSpec.isFlag_hasCode FlagSpec.flagTk_hasCode
  FlagSpec.guarOfAt_isFlag FlagSpec.guarOfAt_flagTk

variable {S : Sig}

/-! ## The claims of `Flag.set`

The triple claim of `Flag.set`, for the flag and for the stable flag: its β-step, then the store
as in `set_spec`, which is of the application and so does not give the claim. -/

/-- The triple claim of `Flag.set` at the flag, at the measure `2`. -/
theorem Flag.set_known : ∃ μ : Measure, ∀ (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (p : Parent) (K : OblIds),
    ⊢@{S.iProp} known(l{{ thCarriers j D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗
        ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗ Flag.flagTk l k ∗ Flag.isFlag l k ℓ }}
      hl(v(&Flag.set) #l) @ j ; ⊤
    l{{ v, ⌜v = hl_val(#())⌝ ∗ thCarriers j D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }}) := by
  refine ⟨2, fun D l k ℓ p K => ?_⟩
  unfold Flag.set
  refine Sig.known_intro_pure_step_triple fun G _ C i {r g} => ?_
  iintro %Φ ⟨-, HD, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  ihave HF := Obl.fuels_init D 2 0 $$ HF
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 1) rfl $$ HF with ⟨HF1, HF⟩
  iexists D, ∅
  isplitl [HD HF1]
  · iapply stepPre_nil $$ HD HF1
  iintro ⟨HT, HD, -⟩
  lwp_expr_simp
  unfold Flag.isFlag Flag.flagTk
  icases Hflag with ⟨#Wk, #HA⟩
  iinv HA with (Hinv | ⟨#Hd, -⟩)
  rotate_left
  · iexfalso
    iapply Level.untilI_discharged_false $$ HU Hd
  ihave HU := Level.untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ HU Hinv
  imod Level.untilI_discharge (G := G) (E := ⊤ \ ↑Flag.alwaysN) $$ HU with ⟨Hl, Hdis⟩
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
  ipureintro
  rfl

/-- The triple claim of `Flag.set` at the stable flag, at the measure `2`. -/
theorem FlagStable.set_known : ∃ μ : Measure, ∀ (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (p : Parent) (K : OblIds),
    ⊢@{S.iProp} known(l{{ thCarriers j D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗
        ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗ FlagStable.flagTk l k ∗ FlagStable.isFlag l k ℓ }}
      hl(v(&Flag.set) #l) @ j ; ⊤
    l{{ v, ⌜v = hl_val(#())⌝ ∗ thCarriers j D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }}) := by
  refine ⟨2, fun D l k ℓ p K => ?_⟩
  unfold Flag.set
  refine Sig.known_intro_pure_step_triple fun G _ C i {r g} => ?_
  iintro %Φ ⟨-, HD, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  ihave HF := Obl.fuels_init D 2 0 $$ HF
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 1) rfl $$ HF with ⟨HF1, HF⟩
  iexists D, ∅
  isplitl [HD HF1]
  · iapply stepPre_nil $$ HD HF1
  iintro ⟨HT, HD, -⟩
  lwp_expr_simp
  unfold FlagStable.isFlag
  icases Hflag with ⟨#Wk, #HA⟩
  iinv HA with (Hinv | ⟨#Hd, -⟩)
  rotate_left
  · iexfalso
    unfold FlagStable.flagTk
    iapply Level.untilI_discharged_false $$ HU Hd
  unfold FlagStable.flagTk
  ihave HU := Level.untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ HU Hinv
  imod Level.untilI_discharge (G := G) (E := ⊤ \ ↑Flag.alwaysN) $$ HU with ⟨Hl, Hdis⟩
  lwp_store
  lwp_value
  imod Level.alwaysI_alloc (G := G) (s := 0) (N := FlagStable.valueN)
    (p := code(l ↦ hl_val(#1))) $$ Hl with #Av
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
  ipureintro
  rfl

/-- The flag of `Lantana.HeapLang.Flag`: its handle is at level `1`. -/
abbrev Flag.spec : FlagSpec S Flag.flagTrSpec Flag.tokenTrSpec where
  level := 1
  isFlag := Flag.isFlag
  flagTk := Flag.flagTk
  isFlag_persistent := Flag.isFlag_persistent
  isFlag_hasCode := Flag.isFlag_hasCode
  flagTk_hasCode := Flag.flagTk_hasCode
  guarOfAt_isFlag := Flag.guarOfAt_isFlag
  guarOfAt_flagTk G l k := GuarOfAt.mono_level (s := 1) (Flag.guarOfAt_flagTk G l k)
  isFlag_init := Flag.isFlag_init
  init_spec := Flag.init_spec
  init_thread_spec := Flag.init_thread_spec
  set_spec := Flag.set_spec
  set_known := Flag.set_known
  wait_spec := Flag.wait_spec

/-- The stable flag of `Lantana.HeapLang.FlagStable`: its handle is at level `2`. -/
abbrev FlagStable.spec : FlagSpec S FlagStable.flagTrSpec FlagStable.tokenTrSpec where
  level := 2
  isFlag := FlagStable.isFlag
  flagTk := FlagStable.flagTk
  isFlag_persistent := FlagStable.isFlag_persistent
  isFlag_hasCode := FlagStable.isFlag_hasCode
  flagTk_hasCode := FlagStable.flagTk_hasCode
  guarOfAt_isFlag := FlagStable.guarOfAt_isFlag
  guarOfAt_flagTk G l k := GuarOfAt.mono_level (s := 2) (FlagStable.guarOfAt_flagTk G l k)
  isFlag_init := FlagStable.isFlag_init
  init_spec := FlagStable.init_spec
  init_thread_spec := FlagStable.init_thread_spec
  set_spec := FlagStable.set_spec
  set_known := FlagStable.set_known
  wait_spec := FlagStable.wait_spec

end Lantana.HeapLang

end

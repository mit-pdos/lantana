/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.ProofMode
public import Lantana.HeapLang.TemporalLaws
public import Lantana.Trace

/-! # The flag

Rocq `examples/flag.v`: a flag is a location holding `0` until it is set to `1`. Its invariant
`isFlag l k ℓ` is an `alwaysI` holding half of an until on the obligation `k` (`0` until `1`),
or its discharge; the setter holds the other half (`flagTk l k`) and discharges `k` when it
sets the flag; `wait` spins until the flag is `1`, which is fair by witness-layer induction on
`k`'s witness layer `ℓ`.

At the level of traces (`isFlagTr`), the flag is `0` until `1` and `1` afterwards. The guarantee
does not say that the flag stays `1`: `flagRun` (`0, 1, 0, 1, 1, …`) satisfies it.

The specifications are proved as in Rocq, with the measures `10` (`init`, `set`) and
`5 * ▽ + 5` (`wait`: five steps per iteration, by witness-layer induction `Wit.layer_ind`, and
five for the last one). Everything here is proved, from the obligation-forest interface and
the rules of temporal formulas (whose own proofs are M4–M6).
-/

@[expose] public noncomputable section

namespace Lantana.Examples.Flag

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The program -/

/-- `λ _, ref 0`. -/
@[lantana_alias Flag.init]
def init : Val := hl_val(λ _, ref(#0))

/-- `λ x, x ← 1`. -/
@[lantana_alias Flag.set]
def set : Val := hl_val(λ x, x ← #1)

/-- `rec wait x := if !x ≠ 1 then wait x else 1`. -/
@[lantana_alias Flag.wait]
def wait : Val := hl_val(rec wait x := if ~(!x = #1) then wait x else #1)

/-- The values `0` and `1`. -/
def v0 : Val := hl_val(#0)
def v1 : Val := hl_val(#1)

/-- The namespaces of the flag's invariant and of its until. -/
def flagN : Namespace := nroot.@"flag"
def alwaysN : Namespace := flagN.@"always"
def pointsToN : Namespace := flagN.@"pointsto"

/-- A namespace is outside its siblings. -/
theorem ndot_subset_diff (N : Namespace) {x y : String} (h : x ≠ y) :
    (↑(N.@x) : CoPset) ⊆ ⊤ \ ↑(N.@y) := by
  intro p hp
  refine Iris.Std.LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩
  exact ndot_ne_disjoint N h p ⟨hp, h'⟩

/-- The until's namespace is outside the invariant's. -/
theorem pointsToN_subset : (↑pointsToN : CoPset) ⊆ ⊤ \ ↑alwaysN :=
  ndot_subset_diff flagN (by decide)

/-! ## The invariant -/

section Invariant
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF]
  [Fairness.Assumptions Idx Exp State] [GrantsAtChooseNat Idx]

/-- The flag is `0` until it is `1` (half of the until on `k`), after which it stays `1`. -/
@[lantana_alias flag_inv]
def flagInv (l : Loc) (k : Oid) : IProp GF :=
  iprop(untilI pointsToN k (1 : Qp).half iprop(l ↦ some v0) iprop(l ↦ some v1) ∨
    (Obl.discharged k ∗ l ↦ some v1))

/-- The flag `l` on the obligation `k` with witness layer `ℓ` (persistent). -/
@[lantana_alias is_flag]
def isFlag (l : Loc) (k : Oid) (ℓ : Layer) : IProp GF :=
  iprop(Wit.layer k ℓ ∗ alwaysI alwaysN (flagInv l k))

/-- The setter's token: the other half of the until. -/
@[lantana_alias flag_tk]
def flagTk (l : Loc) (k : Oid) : IProp GF :=
  untilI pointsToN k (1 : Qp).half iprop(l ↦ some v0) iprop(l ↦ some v1)

instance isFlag_persistent (l : Loc) (k : Oid) (ℓ : Layer) :
    Persistent (isFlag (GF := GF) l k ℓ) := by
  unfold isFlag; infer_instance

/-- `l ↦ v` as a trace specification. -/
abbrev pointsToSpec (l : Loc) (v : Val) : TrSpec Exp State GF :=
  TrSpec.state (PointsToSat l (DFrac.own 1) v)

/-- The specification inferred from `isFlag`: always, `0` until `1` or `1`. -/
@[lantana_alias flag_trSpec]
def flagTrSpec (l : Loc) : TrSpec Exp State GF :=
  TrSpec.true ∧ₛ
    □ₛ ((pointsToSpec l v0 Uₛ pointsToSpec l v1) ∨ₛ
      (TrSpec.true ∧ₛ pointsToSpec l v1))

instance guarOf_flagInv (l : Loc) (k : Oid) :
    GuarOf (flagInv (GF := GF) l k)
      ((pointsToSpec l v0 Uₛ pointsToSpec l v1) ∨ₛ
        (TrSpec.true ∧ₛ pointsToSpec l v1)) := by
  unfold flagInv; infer_instance

omit [GrantsAtChooseNat Idx] in
@[lantana_alias guar_is_flag]
theorem guar_isFlag (l : Loc) (k : Oid) (ℓ : Layer) :
    ⊢@{IProp GF} isFlag l k ℓ ⊨ₜ flagTrSpec l := by
  unfold isFlag flagTrSpec; exact IntoGuar.into_guar

omit [GrantsAtChooseNat Idx] in
@[lantana_alias guar_flag_tk]
theorem guar_flagTk (l : Loc) (k : Oid) :
    ⊢@{IProp GF} flagTk l k ⊨ₜ (pointsToSpec l v0 Uₛ pointsToSpec l v1) := by
  unfold flagTk; exact IntoGuar.into_guar

/-- The flag's guarantee as an instance, for the inference (and checking) of the guarantees of
formulas containing `isFlag`. -/
instance guarOf_isFlag (l : Loc) (k : Oid) (ℓ : Layer) :
    GuarOf (isFlag (GF := GF) l k ℓ) (flagTrSpec l) :=
  ⟨guar_isFlag l k ℓ⟩

/-- The setter's token's guarantee as an instance. -/
instance guarOf_flagTk (l : Loc) (k : Oid) :
    GuarOf (flagTk (GF := GF) l k) (pointsToSpec l v0 Uₛ pointsToSpec l v1) :=
  ⟨guar_flagTk l k⟩

/-- `l ↦ v` as a trace property. -/
abbrev pointsToTr (l : Loc) (v : Val) : TrProp (Cfg Exp State) :=
  TrProp.state (PointsToSat l (DFrac.own 1) v)

/-- The response property: whenever the flag is `0`, it is eventually `1`. -/
@[lantana_alias flag_response]
def flagResponse (l : Loc) : TrProp (Cfg Exp State) :=
  □ₜ (pointsToTr l v0 →ₜ ◇ₜ pointsToTr l v1)

/-- The flag's two values differ. -/
theorem v0_ne_v1 : v0 ≠ v1 := by
  simp [v0, v1]

omit [ModelGS Idx GF] [HeapGS GF] in
/-- The until gives the eventually; in the other branch the flag is `1`, not `0`. -/
@[lantana_alias flag_response_ext]
theorem flagResponse_ext (l : Loc) : (flagTrSpec (GF := GF) l).external ⊆ flagResponse l := by
  intro τ ⟨_, h⟩ m hm h₀
  rcases h m hm with hU | ⟨_, h₁⟩
  · exact TrProp.until_eventually _ hU
  · exact absurd (HeapLang.pointsToTr_agree l (.own 1) (.own 1) v0 v1 _ ⟨h₀, h₁⟩) v0_ne_v1

omit [GrantsAtChooseNat Idx] in
@[lantana_alias is_flag_response]
theorem isFlag_response (l : Loc) (k : Oid) (ℓ : Layer) :
    ⊢@{IProp GF} isFlag l k ℓ ⊨ₜ
      (flagTrSpec l).cast (flagResponse l) (flagResponse_ext l) :=
  (guar_isFlag l k ℓ).trans (guar_cast _ _)

omit [GrantsAtChooseNat Idx] in
/-- A flag exists: its location is trace-visible, its obligation and layer are not. -/
theorem guar_exists_flag :
    ⊢@{IProp GF} iprop(∃ (x : Loc) (k : Oid) (ℓ : Layer), isFlag x k ℓ) ⊨ₜ
      (∃ₛ x : Loc, flagTrSpec x) :=
  IntoGuar.into_guar

omit [GrantsAtChooseNat Idx] in
/-- Initialization: a new obligation below `p` carrying the flag. -/
@[lantana_alias is_flag_init]
theorem isFlag_init (E : CoPset) (l : Loc) (p : Parent) (K B : Oids) (ℓ : Layer)
    (μ : Measure) :
    Par.le (GF := GF) p ℓ ⊢ l ↦ some v0 -∗ Par.kids p K -∗ Par.bill p B -∗
      |={E}=>m ∃ k : Oid, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.fuel k ℓ μ ∗ flagTk l k ∗ isFlag l k ℓ := by
  iintro #Hle Ptr Kp HB
  imod untilI_alloc (E := E) p K B ℓ μ $$ Hle Kp HB with ⟨%k, %hk, Kp, HB, Kk, Fk, #Wk, H⟩
  imod H $$ %E %pointsToN %iprop(l ↦ some v0) %iprop(l ↦ some v1) [Ptr] with H
  · inext
    iexact Ptr
  icases untilI_frac_split (q₁ := (1 : Qp).half) (q₂ := (1 : Qp).half)
    (Qp.half_add_half 1).symm $$ H with ⟨H1, H2⟩
  imod alwaysI_alloc (E := E) (N := alwaysN) (P := flagInv l k) $$ [H1] with #HA
  · inext
    unfold flagInv
    ileft
    iexact H1
  imodintro
  iexists k
  isplitr
  · ipureintro
    exact hk
  unfold flagTk isFlag
  iframe Kp HB Kk Fk H2
  isplitl
  · iexact Wk
  · iexact HA

end Invariant

/-! ## Specifications -/

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF]
  [Fairness.Assumptions Idx Exp State] [GrantsAtChooseNat Idx]

@[lantana_alias Flag_init_spec]
theorem init_spec : ∃ μ : Measure, ∀ (lc : Fuel) (i : ThreadId) (G : Oids) (p : Parent)
    (K B : Oids) (ℓ : Layer) (m : Measure) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.le p ℓ ∗ Par.kids p K ∗ Par.bill p B }}}
        hl(v(&init) #()) @ i
      l{{{ (x : Loc) (k : Oid), RET hl_val(#x); threadExpr i C hl(#x) ∗ £ₒ lc ∗
        thCarriers i G ∗ ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.fuel k ℓ m ∗
        flagTk x k ∗ isFlag x k ℓ }}} := by
  refine ⟨10, fun lc i G p K B ℓ m C => ?_⟩
  iintro %Φ !> ⟨HT, HG, HF, #HB, HK, Hb⟩ HΦ
  ihave HF := Obl.fuels_init G 10 0 $$ HF
  unfold init
  lwp_step HT HG HF with Hlc : lc
  lwp_expr_simp
  iapply lwp_mupd
  icases Obl.fuels_add 1 8 G $$ HF with ⟨HF, -⟩
  iapply lwp_alloc (o := 0) (C := C) (G := G) (R := ∅) $$ [HT HG HF]
  · iframe HT
    iapply stepPre_nil $$ HG HF
  iintro %x ⟨HT, ⟨-, HG, -⟩, Hx, -⟩
  rw [show (hl_val(#0) : Val) = v0 from rfl]
  imod isFlag_init ⊤ x p K B ℓ m $$ HB Hx HK Hb with ⟨%k, %hk, HK, Hb, Hkk, Hf, Htk, #Hflag⟩
  imodintro
  iapply HΦ $$ %x %k
  iframe
  isplitl
  · ipureintro
    exact hk
  · iexact Hflag

@[lantana_alias Flag_set_spec]
theorem set_spec : ∃ μ : Measure, ∀ (lc : Fuel) (i : ThreadId) (l : Loc) (G : Oids)
    (p : Parent) (K : Oids) (k : Oid) (ℓ : Layer) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&set) #l) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}}
        hl(v(&set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thCarriers i G ∗
        Par.kids p (K.erase k) ∗ Obl.discharged k }}} := by
  refine ⟨10, fun lc i l G p K k ℓ C => ?_⟩
  iintro %Φ !> ⟨HT, HG, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  ihave HF := Obl.fuels_init G 10 0 $$ HF
  unfold isFlag set
  icases Hflag with ⟨#Wk, #HA⟩
  lwp_step HT HG HF with Hlc : lc +ₕ 1 +ₕ 1
  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc2⟩
  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc1⟩
  lwp_expr_simp
  icases Obl.fuels_add 1 8 G $$ HF with ⟨HF, -⟩
  ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := flagInv l k)
    (fun _ _ => CoPset.mem_full) $$ HA
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hinv, Hclose⟩
  iapply lwp_credit_later $$ Hc1
  inext
  unfold flagInv flagTk
  icases Hinv with (Hinv | ⟨#Hd, -⟩)
  rotate_left
  · iexfalso
    iapply untilI_discharged_false $$ HU Hd
  ihave HU := untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ HU Hinv
  ihave HU := untilI_discharge (E := ⊤ \ ↑alwaysN) pointsToN_subset $$ HU
  ihave HU := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ HU
  imod HU
  iapply lwp_credit_later $$ Hc2
  inext
  icases HU with ⟨Hl, Hdis⟩
  iapply lwp_store (o := 0) (C := C) (G := G) (R := ∅) $$ [HT HG HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HG HF
  iintro ⟨HT, ⟨-, HG, -⟩, Hl⟩
  rw [show (hl_val(#1) : Val) = v1 from rfl]
  imod Hdis $$ %p %K %hk HK Hkk Hl %_ with H
  imod H with ⟨Hl, HK, #Hd⟩
  imodintro
  imod Hclose $$ [Hl]
  · inext
    iright
    iframe Hl
    iexact Hd
  imodintro
  iapply HΦ
  iframe
  iexact Hd

/-- The same operations when the flag's obligation is a child of the calling thread itself. -/
@[lantana_alias Flag_init_thread_spec]
theorem init_thread_spec : ∃ μ : Measure, ∀ (lc : Fuel) (i : ThreadId) (G : Oids) (ℓ : Layer)
    (m : Measure) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) }}}
        hl(v(&init) #()) @ i
      l{{{ (x : Loc) (k : Oid), RET hl_val(#x); threadExpr i C hl(#x) ∗ £ₒ lc ∗
        ⌜k ∉ G⌝ ∗ thKids i (G.insert k) ∗ thCarriers i (G.insert k) ∗ oblKids k ∅ ∗
        Obl.fuel k ℓ m ∗ flagTk x k ∗ isFlag x k ℓ }}} := by
  refine ⟨10, fun lc i G ℓ m C => ?_⟩
  iintro %Φ !> ⟨HT, HK, HG, HF⟩ HΦ
  ihave HF := Obl.fuels_init G 10 0 $$ HF
  unfold init
  lwp_step HT HG HF with Hlc : lc
  lwp_expr_simp
  iapply lwp_mupd
  icases Obl.fuels_add 1 8 G $$ HF with ⟨HF, -⟩
  iapply lwp_alloc (o := 0) (C := C) (G := G) (R := ∅) $$ [HT HG HF]
  · iframe HT
    iapply stepPre_nil $$ HG HF
  iintro %x ⟨HT, ⟨-, HG, -⟩, Hx, -⟩
  rw [show (hl_val(#0) : Val) = v0 from rfl]
  imod isFlag_init ⊤ x (.thread i) G G ℓ m $$ [] Hx HK HG with
    ⟨%k, %hk, HK, HG, Hkk, Hf, Htk, #Hflag⟩
  · iapply Par.le_thread
  imodintro
  iapply HΦ $$ %x %k
  iframe
  isplitl
  · ipureintro
    exact hk
  · iexact Hflag

@[lantana_alias Flag_set_thread_spec]
theorem set_thread_spec : ∃ μ : Measure, ∀ (lc : Fuel) (i : ThreadId) (l : Loc) (G : Oids)
    (k : Oid) (ℓ : Layer) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&set) #l) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ ⌜k ∈ G⌝ ∗ oblKids k ∅ ∗
          flagTk l k ∗ isFlag l k ℓ }}}
        hl(v(&set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thKids i (G.erase k) ∗
        thCarriers i (G.erase k) ∗ Obl.discharged k }}} := by
  refine ⟨10, fun lc i l G k ℓ C => ?_⟩
  iintro %Φ !> ⟨HT, HK, HG, HF, %hk, Hkk, HU, #Hflag⟩ HΦ
  ihave HF := Obl.fuels_init G 10 0 $$ HF
  unfold isFlag set
  icases Hflag with ⟨#Wk, #HA⟩
  lwp_step HT HG HF with Hlc : lc +ₕ 1 +ₕ 1
  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc2⟩
  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc1⟩
  lwp_expr_simp
  icases Obl.fuels_add 1 8 G $$ HF with ⟨HF, -⟩
  ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := flagInv l k)
    (fun _ _ => CoPset.mem_full) $$ HA
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hinv, Hclose⟩
  iapply lwp_credit_later $$ Hc1
  inext
  unfold flagInv flagTk
  icases Hinv with (Hinv | ⟨#Hd, -⟩)
  rotate_left
  · iexfalso
    iapply untilI_discharged_false $$ HU Hd
  ihave HU := untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ HU Hinv
  ihave HU := untilI_discharge (E := ⊤ \ ↑alwaysN) pointsToN_subset $$ HU
  ihave HU := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ HU
  imod HU
  iapply lwp_credit_later $$ Hc2
  inext
  icases HU with ⟨Hl, Hdis⟩
  iapply lwp_store (o := 0) (C := C) (G := G) (R := ∅) $$ [HT HG HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HG HF
  iintro ⟨HT, ⟨-, HG, -⟩, Hl⟩
  rw [show (hl_val(#1) : Val) = v1 from rfl]
  imod Hdis $$ %(.thread i) %G %hk HK Hkk Hl %_ with H
  imod H with ⟨Hl, HK, #Hd⟩
  imod Th.carriers_erase_discharged _ i G k $$ HG Hd with HG
  imodintro
  imod Hclose $$ [Hl]
  · inext
    iright
    iframe Hl
    iexact Hd
  imodintro
  iapply HΦ
  iframe
  iexact Hd

/-- Waiting is fair: the caller's fuel is at the layer above the flag's witness layer. -/
@[lantana_alias Flag_wait_spec]
theorem wait_spec : ∃ μ : Measure, ∀ (lc : Fuel) (i : ThreadId) (l : Loc) (G : Oids) (k : Oid)
    (ℓ : Layer) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&wait) #l) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g ℓ.succ μ) ∗ isFlag l k ℓ }}}
        hl(v(&wait) #l) @ i
      l{{{ RET v1; threadExpr i C hl(#1) ∗ £ₒ lc ∗ thCarriers i G ∗
        Obl.discharged k }}} := by
  refine ⟨5 * ▽ + 5, fun lc i l G k ℓ C => ?_⟩
  iintro %Φ !> ⟨HT, HG, HF, #Hflag⟩ HΦ
  unfold isFlag
  icases Hflag with ⟨#Wk, #HA⟩
  icases (Obl.fuel_add_set G ℓ.succ (5 * ▽) 5).mp $$ HF with ⟨HFw, HF⟩
  imod Wit.layer_ind k ℓ G ℓ.succ 5
    iprop(threadExpr i C hl(v(&wait) #l) -∗ thCarriers i G -∗
      (threadExpr i C hl(#1) ∗ £ₒ lc ∗ thCarriers i G ∗ Obl.discharged k -∗ Φ v1) -∗
      ([∗set] g ∈ G, Obl.fuel g ℓ.succ 5) -∗ lWP hl(v(&wait) #l) @ i {{ Φ }})
    (Ordinals.Ordinal.lt_succ ℓ) $$ [HFw] with HP
  · isplitl []
    · imodintro
      iintro IH
      imodintro
      iintro HT HG HΦ HF
      ihave HF := Obl.fuels_init G 5 ℓ.succ $$ HF
      unfold wait
      lwp_step with Hc : 1 +ₕ 1
      icases tlc_split.mp $$ Hc with ⟨Hc1, Hc2⟩
      lwp_expr_simp
      lwp_bind hl(!#l)
      ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := flagInv l k)
        (fun _ _ => CoPset.mem_full) $$ HA
      ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
      imod Hacc with ⟨Hinv, Hclose⟩
      iapply lwp_credit_later $$ Hc1
      inext
      unfold flagInv
      icases Hinv with (Hinv | ⟨#Hd, Hl⟩)
      · ihave Hu := untilI_acc (E := ⊤ \ ↑alwaysN) pointsToN_subset $$ Hinv
        ihave Hu := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hu
        imod Hu
        iapply lwp_credit_later $$ Hc2
        inext
        icases Hu with ⟨Hl, Hucl⟩
        icases Obl.fuels_add 1 3 G $$ HF with ⟨HF1, HF⟩
        iapply lwp_load (o := 0) (C := _ ++ C) (G := G) (R := {k}) $$ [HT HG HF1 Hl]
        · iframe HT Hl
          iapply stepPre_wit $$ HG HF1 Wk
        iintro ⟨HT, ⟨-, HG, HW⟩, Hl⟩
        icases Wit.creds_singleton k $$ HW with (Hwc | #Hd)
        rotate_left
        · imod Hucl $$ [Hl] with Hu
          · inext
            iexact Hl
          iexfalso
          iapply untilI_discharged_false $$ Hu Hd
        imod Hucl $$ [Hl] with Hu
        · inext
          iexact Hl
        imodintro
        imod Hclose $$ [Hu]
        · inext
          ileft
          iexact Hu
        imodintro
        ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
        -- `!l = 1`, `~false`, `if true`: back to `wait l`
        lwp_step
        lwp_step
        lwp_step
        imod IH $$ Hwc with ⟨HF, HP⟩
        iapply HP $$ HT HG HΦ HF
      · icases Obl.fuels_add 1 3 G $$ HF with ⟨HF1, HF⟩
        iapply lwp_load (o := 0) (C := _ ++ C) (G := G) (R := ∅) $$ [HT HG HF1 Hl]
        · iframe HT Hl
          iapply stepPre_nil $$ HG HF1
        iintro ⟨HT, ⟨-, HG, -⟩, Hl⟩
        imod Hclose $$ [Hl]
        · inext
          iright
          iframe Hl
          iexact Hd
        imodintro
        ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
        -- `!l = 1`, `~true`, `if false`: the value `1`
        lwp_step
        lwp_step
        lwp_step with Hlc : lc
        iapply lwp_value'
        rw [show Φ hl_val(#1) = Φ v1 from rfl]
        iapply HΦ
        iframe
        iexact Hd
    isplitl []
    · iexact Wk
    · iexact HFw
  iapply HP $$ HT HG HΦ HF

end Specs

/-! ## Traces -/

section Traces
variable {GF : BundledGFunctors}

/-- The flag at the level of traces: `0` until `1`, and `1` from then on. -/
@[lantana_alias is_flag_tr]
def isFlagTr (l : Loc) : TrProp (Cfg Exp State) :=
  □ₜ ((pointsToTr l v0 Uₜ pointsToTr l v1) ∨ₜ pointsToTr l v1)

@[lantana_alias flag_trSpec_impl]
theorem flagTrSpec_external_subset (l : Loc) : (flagTrSpec (GF := GF) l).external ⊆ isFlagTr l :=
  fun _ ⟨_, h⟩ m hm => (h m hm).imp id And.right

/-- The run `0, 1, 0, 1, 1, …` of the flag, with an empty pool. -/
@[lantana_alias flag_run]
def flagRun (l : Loc) (n : Nat) : Cfg Exp State :=
  ([], ⟨(∅ : Std.ExtTreeMap Loc (Option Val) compare).insert l
    (some (if n = 0 ∨ n = 2 then v0 else v1))⟩)

@[lantana_alias flag_run_at]
theorem flagRun_at (l : Loc) (m : Nat) (v : Val) :
    pointsToTr l v ⟨m, flagRun l⟩ ↔ v = if m = 0 ∨ m = 2 then v0 else v1 := by
  simp only [TrProp.state, Trace.now, flagRun, PointsToSat]
  rw [Std.ExtTreeMap.getElem?_insert_self]
  simp [eq_comm]

/-- The run satisfies the flag's guarantee … -/
@[lantana_alias flag_run_satisfies_guarantee]
theorem flagRun_satisfies_guarantee (l : Loc) :
    (flagTrSpec (GF := GF) l).external ⟨0, flagRun l⟩ := by
  refine ⟨trivial, fun m _ => ?_⟩
  by_cases hm : m = 0 ∨ m = 2
  · refine .inl ⟨m + 1, Nat.le_succ m, (flagRun_at l _ _).mpr (ite_eq_right (by omega)).symm,
      fun n (hn : m ≤ n) (hn' : n < m + 1) =>
        (flagRun_at l _ _).mpr (ite_eq_left (by omega)).symm⟩
  · exact .inr ⟨trivial, (flagRun_at l _ _).mpr (ite_eq_right hm).symm⟩

/-- … although the flag goes back to `0`: the guarantee describes each state, not the history
(see `flag_stable.v`). -/
@[lantana_alias flag_run_goes_back]
theorem flagRun_goes_back (l : Loc) :
    ¬ (□ₜ (pointsToTr l v1 →ₜ □ₜ pointsToTr l v1)) ⟨0, flagRun l⟩ := fun h =>
  v0_ne_v1 <| ((flagRun_at l 2 v1).mp <|
    h 1 (Nat.zero_le _) ((flagRun_at l 1 v1).mpr (ite_eq_right (by omega)).symm) 2
      (Nat.le_succ 1)).symm

end Traces

end Lantana.Examples.Flag

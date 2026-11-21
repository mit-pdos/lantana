/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.Flag

/-! # Nested waits to a nondeterministic depth

Rocq `examples/nondet.v`: `nest x n` sets the flag `x` after waiting for a flag `y` that a
forked `nest y (n - 1)` sets, so the waits are nested `n` deep; `nondet` chooses `n` with
`chooseNat`. Since `wait` raises the layer by one, `nest x n` needs fuel at layer `n`, and
`nondet` at layer `ω`: the only use of `chooseNat` and of an infinite layer in the examples.
Both specifications put the flag's obligation under the running thread (`Flag.init_thread_spec`,
`Flag.set_thread_spec`). The measure of `nest` does not depend on the induction hypothesis
(the new flag's obligation, whose fuel `m` is chosen freely by `Flag.init_thread_spec`, pays
for the forked thread), so `nest_spec` fixes it as in Rocq and is proved by induction on the
layer `n.toNat` (which drops in the forked thread), where Rocq uses Löb induction on the whole
`∃ μ, ∀ …` statement.

Everything here is proved, from the obligation-forest interface and the rules of temporal
formulas (whose own proofs are M4–M6).
-/

@[expose] public noncomputable section

namespace Lantana.Examples.Nondet

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.Examples.Flag (flagTk isFlag v1)
open Ordinals.Ordinal (ofNat)
open scoped Ordinals.Ordinal

/-! ## The program -/

/-- `rec fn x n := if n ≤ 0 then set x else let y := init (); fork (fn y (n - 1)); wait y;
set x`. -/
@[lantana_alias Nondet.nest]
def nest : Val :=
  hl_val(rec fn x n :=
    if n ≤ #0 then v(&Flag.set) x
    else
      let y := v(&Flag.init) #();
      fork(fn y (n - #1));
      v(&Flag.wait) y;
      v(&Flag.set) x)

/-- `λ _, let n := chooseNat; let x := init (); fork (nest x n); wait x`. -/
@[lantana_alias Nondet.nondet]
def nondet : Val :=
  hl_val(λ _,
    let n := chooseNat();
    let x := v(&Flag.init) #();
    fork(v(&nest) x n);
    v(&Flag.wait) x)

/-! ## Specifications -/

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF]
  [Fairness.Assumptions Idx Exp State] [GrantsAtChooseNat Idx]

/-- The layer grows with the nested `wait`s: `nest x n` needs fuel at layer `n`, the witness
layer of its flag `x`, whose obligation `k` is a child of the running thread. -/
@[lantana_alias Nondet_nest_spec]
theorem nest_spec : ∃ μ : Measure, ∀ (lc : Fuel) (i : ThreadId) (x : Loc) (n : Int) (G : Oids)
    (k : Oid) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&nest) #x #n) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g (ofNat n.toNat) μ) ∗ ⌜k ∈ G⌝ ∗ oblKids k ∅ ∗
          flagTk x k ∗ isFlag x k (ofNat n.toNat) }}}
        hl(v(&nest) #x #n) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thKids i (G.erase k) ∗
        thCarriers i (G.erase k) ∗ Obl.discharged k }}} := by
  obtain ⟨μfi, hfi⟩ := Flag.init_thread_spec (GF := GF)
  obtain ⟨μfs, hfs⟩ := Flag.set_thread_spec (GF := GF)
  obtain ⟨μfw, hfw⟩ := Flag.wait_spec (GF := GF)
  refine ⟨100 + μfi + μfs + μfw, fun lc i x n => ?_⟩
  generalize hm : n.toNat = m
  induction m generalizing lc i x n with
  | zero =>
    intro G k C
    iintro %Φ !> ⟨HT, HK, HG, HF, %hk, Hkk, Htk, #Hflag⟩ HΦ
    icases (Obl.fuel_add_set G _ _ _).mp $$ HF with ⟨HF, Hfw⟩
    icases (Obl.fuel_add_set G _ _ _).mp $$ HF with ⟨HF, Hfs⟩
    icases (Obl.fuel_add_set G _ _ _).mp $$ HF with ⟨HF, Hfi⟩
    ihave HF := Obl.fuels_init G _ _ $$ HF
    unfold nest
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_step HT HG HF
    rw [decide_eq_true (by omega : n ≤ 0)]
    lwp_step HT HG HF
    imod Obl.fuel_layer_mono_set G (ℓ₁ := 0) μfs (Ordinals.Ordinal.zero_le _) $$ Hfs with Hfs
    iapply hfs lc i x G k (ofNat 0) C $$ [HT HK HG Hfs Hkk Htk] HΦ
    iframe
    isplitl
    · ipureintro
      exact hk
    · iexact Hflag
  | succ m IH =>
    intro G k C
    iintro %Φ !> ⟨HT, HK, HG, HF, %hk, Hkk, Htk, #Hflag⟩ HΦ
    icases (Obl.fuel_add_set G _ _ _).mp $$ HF with ⟨HF, Hfw⟩
    icases (Obl.fuel_add_set G _ _ _).mp $$ HF with ⟨HF, Hfs⟩
    icases (Obl.fuel_add_set G _ _ _).mp $$ HF with ⟨HF, Hfi⟩
    ihave HF := Obl.fuels_init G _ _ $$ HF
    unfold nest
    lwp_step HT HG HF
    lwp_expr_simp
    rw [← nest.eq_1]
    lwp_step HT HG HF
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_step HT HG HF
    rw [decide_eq_false (by omega : ¬ n ≤ 0)]
    lwp_step HT HG HF
    lwp_bind hl(v(&Flag.init) #()) HT
    imod Obl.fuel_layer_mono_set G (ℓ₁ := 0) μfi (Ordinals.Ordinal.zero_le _) $$ Hfi with Hfi
    -- The obligation `k₀` of the new flag pays the steps of this thread until the fork, its
    -- move to the forked thread, and the steps of the forked thread.
    iapply hfi 0 i G (ofNat m) (((3 : Nat) : Measure) + (1 + (1 + (100 + μfi + μfs + μfw)))) _
      $$ [HT HK HG Hfi]
    · iframe
    iintro %y %k₀ ⟨HT, -, %hk₀, HK, HG, Hkk₀, Hf₀, Htk₀, #Hflag₀⟩
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    icases (Obl.fuel_add k₀ _ _ _).mp $$ Hf₀ with ⟨Hf₀, Hfr⟩
    icases (Obl.fuel_add k₀ _ _ _).mp $$ Hfr with ⟨Hmv, Hfj⟩
    icases Obl.fuels_add 3 92 G $$ HF with ⟨Hf₃, HF⟩
    ihave Hf₃ := Obl.fuels_insert G k₀ (ofNat m) _ $$ Hf₀ Hf₃
    lwp_step HT HG Hf₃
    lwp_step HT HG Hf₃
    lwp_expr_simp
    lwp_bind hl(fork(v(&nest) #y (#n - #1))) HT
    have hsub : ({k₀} : Oids) ⊆ G.insert k₀ := fun z hz => by
      rw [Iris.Std.LawfulSet.mem_singleton] at hz
      subst hz
      exact Std.ExtTreeSet.mem_insert_self
    iapply lwp_fork (o := 0) (G := G.insert k₀) (R := ∅) {k₀}
      iprop(oblKids k₀ ∅ ∗ Obl.fuel k₀ (ofNat m) (1 + (100 + μfi + μfs + μfw)) ∗ flagTk y k₀)
      hl(v(&nest) #y (#n - #1)) hsub $$ [] [HT HK HG Hf₃ Hmv Hkk₀ Hfj Htk₀]
    · -- The forked thread: `n - 1`, then `nest y (n - 1)` by induction.
      iintro %j %Φ' !> ⟨HTj, HAj, HKj, HGj, Hkk₀, Hfj, Htk₀⟩ HΦ'
      icases (Obl.fuel_add k₀ _ _ _).mp $$ Hfj with ⟨Hf1, Hfj⟩
      ihave Hf1 : Obl.fuels {k₀} ((0 + 1 : Nat) : Measure) $$ [Hf1]
      · unfold Obl.fuels
        iapply BigSepS.bigSepS_singleton.mpr
        iexists _
        iexact Hf1
      lwp_step HTj HGj Hf1
      iapply lwp_mupd
      iapply IH 0 j y (n - 1) (by omega) {k₀} k₀ [] $$ [HTj HKj HGj Hkk₀ Htk₀ Hfj]
      · iframe HTj HKj HGj Hkk₀ Htk₀
        isplitl [Hfj]
        · iapply BigSepS.bigSepS_singleton.mpr
          iexact Hfj
        isplitl
        · ipureintro
          exact Iris.Std.LawfulSet.mem_singleton.mpr rfl
        · iexact Hflag₀
      iintro ⟨-, -, HKj, -, -⟩
      imod Th.terminate ⊤ j $$ HAj [HKj] with #Hdone
      · iapply Par.kids_congr _ $$ HKj
        intro z
        simp only [Std.ExtTreeSet.mem_erase, Iris.Std.LawfulSet.mem_singleton,
          Std.ExtTreeSet.not_mem_empty]
        grind
      imodintro
      iapply HΦ'
      unfold lwp.liftTerm
      isplitl
      · iexact Hdone
      · ipureintro
        trivial
    · iframe HT HK Hkk₀ Hfj Htk₀
      isplitl [HG Hf₃]
      · iapply stepPre_nil $$ HG Hf₃
      · unfold Obl.fuels
        iapply BigSepS.bigSepS_singleton.mpr
        iexists _
        iexact Hmv
    iintro ⟨HT, ⟨-, HG, -⟩, HK⟩
    have hdiff : ∀ z, z ∈ G.insert k₀ \ {k₀} ↔ z ∈ G := by
      intro z
      simp only [Std.ExtTreeSet.mem_diff_iff, Std.ExtTreeSet.mem_insert, Nat.compare_eq_eq,
        Iris.Std.LawfulSet.mem_singleton]
      grind
    ihave HG := Th.carriers_congr hdiff $$ HG
    ihave HK := Par.kids_congr hdiff $$ HK
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_bind hl(v(&Flag.wait) #y) HT
    rw [Ordinals.Ordinal.ofNat_succ]
    iapply hfw 0 i y G k₀ (ofNat m) _ $$ [HT HG Hfw]
    · iframe
      iexact Hflag₀
    iintro ⟨HT, -, HG, -⟩
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    unfold v1
    lwp_step HT HG HF
    lwp_step HT HG HF
    lwp_expr_simp
    imod Obl.fuel_layer_mono_set G (ℓ₁ := 0) μfs (Ordinals.Ordinal.zero_le _) $$ Hfs with Hfs
    iapply hfs lc i x G k _ C $$ [HT HK HG Hfs Hkk Htk] HΦ
    iframe
    isplitl
    · ipureintro
      exact hk
    · iexact Hflag

/-- `nondet` terminates with `1`, by a thread whose `chooseNat` grants nothing; the layer of
`nest` depends on the chosen `n`, so the caller's fuel is at layer `ω`. -/
@[lantana_alias Nondet_nondet_spec]
theorem nondet_spec : ∃ μ : Measure, ∀ (i : ThreadId) (G : Oids) (C : List ECtxItem),
    NeverGranted (Idx := Idx) i (.chooseNat : Exp) →
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&nondet) #()) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g ω μ) }}}
        hl(v(&nondet) #()) @ i
      l{{{ (v : Val), RET v; threadExpr i C hl(&v) ∗ ⌜v = v1⌝ }}} := by
  obtain ⟨μfi, hfi⟩ := Flag.init_thread_spec (GF := GF)
  obtain ⟨μfw, hfw⟩ := Flag.wait_spec (GF := GF)
  obtain ⟨μnn, hnn⟩ := nest_spec (GF := GF)
  refine ⟨100 + μfi + μfw + μnn, fun i G C hng => ?_⟩
  iintro %Φ !> ⟨HT, HK, HG, HF⟩ HΦ
  icases (Obl.fuel_add_set G _ _ _).mp $$ HF with ⟨HF, Hnn⟩
  icases (Obl.fuel_add_set G _ _ _).mp $$ HF with ⟨HF, Hfw⟩
  icases (Obl.fuel_add_set G _ _ _).mp $$ HF with ⟨HF, Hfi⟩
  ihave HF := Obl.fuels_init G _ _ $$ HF
  unfold nondet
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind Exp.chooseNat HT
  icases Obl.fuels_add 1 98 G $$ HF with ⟨HF1, HF⟩
  iapply lwp_chooseNat (o := 0) (G := G) (R := ∅) hng $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %n ⟨HT, ⟨-, HG, -⟩⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Flag.init) #()) HT
  imod Obl.fuel_layer_mono_set G (ℓ₁ := 0) μfi (Ordinals.Ordinal.zero_le _) $$ Hfi with Hfi
  -- The obligation `k` of the flag pays the steps of this thread until the fork, its move to
  -- the forked thread, and the forked thread.
  iapply hfi 0 i G (ofNat (n : Int).toNat) (((3 : Nat) : Measure) + (1 + μnn)) _
    $$ [HT HK HG Hfi]
  · iframe
  iintro %x %k ⟨HT, -, %hk, HK, HG, Hkk, Hf, Htk, #Hflag⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  icases (Obl.fuel_add k _ _ _).mp $$ Hf with ⟨Hf, Hfr⟩
  icases (Obl.fuel_add k _ _ _).mp $$ Hfr with ⟨Hmv, Hfj⟩
  icases Obl.fuels_add 3 93 G $$ HF with ⟨Hf₃, HF⟩
  ihave Hf₃ := Obl.fuels_insert G k _ _ $$ Hf Hf₃
  lwp_step HT HG Hf₃
  lwp_step HT HG Hf₃
  lwp_expr_simp
  lwp_bind hl(fork(v(&nest) #x #(n : Int))) HT
  have hsub : ({k} : Oids) ⊆ G.insert k := fun z hz => by
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    subst hz
    exact Std.ExtTreeSet.mem_insert_self
  iapply lwp_fork (o := 0) (G := G.insert k) (R := ∅) {k}
    iprop(oblKids k ∅ ∗ Obl.fuel k (ofNat (n : Int).toNat) μnn ∗ flagTk x k)
    hl(v(&nest) #x #(n : Int)) hsub $$ [] [HT HK HG Hf₃ Hmv Hkk Hfj Htk]
  · -- The forked thread: `nest x n`.
    iintro %j %Φ' !> ⟨HTj, HAj, HKj, HGj, Hkk, Hfj, Htk⟩ HΦ'
    iapply lwp_mupd
    iapply hnn 0 j x n {k} k [] $$ [HTj HKj HGj Hkk Htk Hfj]
    · iframe HTj HKj HGj Hkk Htk
      isplitl [Hfj]
      · iapply BigSepS.bigSepS_singleton.mpr
        iexact Hfj
      isplitl
      · ipureintro
        exact Iris.Std.LawfulSet.mem_singleton.mpr rfl
      · iexact Hflag
    iintro ⟨-, -, HKj, -, -⟩
    imod Th.terminate ⊤ j $$ HAj [HKj] with #Hdone
    · iapply Par.kids_congr _ $$ HKj
      intro z
      simp only [Std.ExtTreeSet.mem_erase, Iris.Std.LawfulSet.mem_singleton,
        Std.ExtTreeSet.not_mem_empty]
      grind
    imodintro
    iapply HΦ'
    unfold lwp.liftTerm
    isplitl
    · iexact Hdone
    · ipureintro
      trivial
  · iframe HT HK Hkk Hfj Htk
    isplitl [HG Hf₃]
    · iapply stepPre_nil $$ HG Hf₃
    · unfold Obl.fuels
      iapply BigSepS.bigSepS_singleton.mpr
      iexists _
      iexact Hmv
  iintro ⟨HT, ⟨-, HG, -⟩, -⟩
  ihave HG := Th.carriers_congr (B := G) ?_ $$ HG
  · intro z
    simp only [Std.ExtTreeSet.mem_diff_iff, Std.ExtTreeSet.mem_insert, Nat.compare_eq_eq,
      Iris.Std.LawfulSet.mem_singleton]
    grind
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  imod Obl.fuel_layer_mono_set G (ℓ₁ := Ordinals.Ordinal.succ (ofNat (n : Int).toNat)) μfw
    (Ordinals.Ordinal.le_of_lt (by
      rw [← Ordinals.Ordinal.ofNat_succ]
      exact Ordinals.Ordinal.ofNat_lt_omega _)) $$ Hfw with Hfw
  iapply hfw 0 i x G k _ C $$ [HT HG Hfw]
  · iframe
    iexact Hflag
  iintro ⟨HT, -, -, -⟩
  iapply HΦ $$ %v1
  unfold v1
  iframe
  ipureintro
  trivial

end Specs

end Lantana.Examples.Nondet

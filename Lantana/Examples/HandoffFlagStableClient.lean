/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.FlagStable
public import Lantana.Examples.Handoff
public import Lantana.Examples.HandoffClient
public import Lantana.Examples.World

/-! # A client of the handoff over the stable flag

Rocq `examples/handoff_flag_stable_client.v`: a copy of `handoff_client.v`
(`Lantana.Examples.HandoffClient`) with the stable flag of `Lantana.Examples.FlagStable`. The
program `HandoffClient.main` (Rocq redefines it identically), the namespaces of the commitments,
the initial configuration and the property `rHandoff` of the handoff cell are those of
`HandoffClient`; the Rocq names carry the prefix `handoff_flag_stable_client.`.

The main thread allocates a cell `b`, forks a receiver on it, creates a flag `x`, sends the task
`set x` to the receiver and waits on the flag. The proof of `main_spec` is `HandoffClient`'s with
the specifications of `FlagStable` (same statements and measures): `20 + μ_init + μ_send +
μ_wait` for the main thread's commitments, `2 + (μ_init + μ_send)` for the flag's container and
`1 + (1 + μ_receive)` for the receiver's inbox. The main thread commits to creating a stable
flag and a handoff, so the adequacy theorem `handoffClient_adequacy` exports `isFlagTr x` of the
stable flag for some `x`: `0` until always `1`, or always `1`; in particular, once that flag is
`1`, it stays `1` (`handoffClient_flag_stays`).

The guarantee `guar_mainRes` is inferred (`IntoGuar`): the existentials of the commitment are
trace-visible for the flag's location and the handoff's cell (the target is a `TrSpec.exists` over
`Loc`) and ghost for the names and layers, from the instances of the guarantees of `isFlag`
and `isHandoff` (`FlagStable.guarOf_isFlag`, `Handoff.guarOf_isHandoff`).

Everything here is proved; the end-to-end corollaries depend only on the standard axioms
(checked in `LantanaTest.Examples`).
-/

@[expose] public noncomputable section

namespace Lantana.Examples.HandoffFlagStableClient

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.Examples.Flag (v1)
open Lantana.Examples.FlagStable (flagTk isFlag isFlagTr flagTrSpec)
open Lantana.Examples.Handoff (HandoffG HandoffName isHandoff isTask taskAt handoffInvTrSpec
  vNone)
open Lantana.Examples.HandoffClient (main returnN flagN mainPost rHandoff tp0 σ0)
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

#lantana_ignore handoff_flag_stable_client.main "The program is `HandoffClient.main`."

/-! ## The specification -/

section Spec
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [HandoffG GF]
  [Fairness.Assumptions Idx Exp State] [GrantsAtChooseNat Idx]

/-- The main proof. Besides returning, the main thread commits to creating a flag and a
handoff cell. The layers: `set` at `0`, the task below `1`, the flag's obligation at `1` (in a
container at `1`), the return obligation and the commitment at `2`. -/
@[lantana_alias handoff_flag_stable_client.main_spec]
theorem main_spec : ∃ μ : Measure, ∀ (i : ThreadId) (kl kc : Oid),
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&main) #()) ∗ thActive i ∗ thKids i {kl, kc} ∗
          thCarriers i {kl, kc} ∗ ([∗set] g ∈ ({kl, kc} : Oids), Obl.fuel g 2 μ) ∗ ⌜kl ≠ kc⌝ ∗
          oblKids kl ∅ ∗ oblKids kc ∅ ∗ finallyI returnN kl 1 (exits v1 @ i) ∗
          finallyI flagN kc 1 iprop((∃ (x : Loc) (k : Oid) (ℓ : Layer), isFlag x k ℓ) ∗
            (∃ (b : Loc) (γ : HandoffName) (ℓ : Layer), isHandoff b γ ℓ)) }}}
        hl(v(&main) #()) @ i
      l{{{ (v : Val), RET v; threadExpr i [] hl(&v) ∗
        lwp.liftTerm i (fun _ v => iprop(⌜v = v1⌝)) v }}} := by
  obtain ⟨μfi, hfi⟩ := FlagStable.init_spec (GF := GF)
  obtain ⟨μfs, hfs⟩ := FlagStable.set_spec (GF := GF)
  obtain ⟨μfw, hfw⟩ := FlagStable.wait_spec (GF := GF)
  obtain ⟨μhs, hhs⟩ := Handoff.send_spec (GF := GF)
  obtain ⟨μhr, hhr⟩ := Handoff.receive_spec (GF := GF)
  refine ⟨20 + μfi + μhs + μfw, fun i kl kc => ?_⟩
  iintro %Φ !> ⟨HT, HA, HK, HG, HF, %hne, Hkl, Hkc, HFl, HFc⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Hfw⟩
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Hhs⟩
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Hfi⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold main
  lwp_step HT HG HF with Hlc : 1 +ₕ 1
  icases tlc_split.mp $$ Hlc with ⟨Hc1, Hc2⟩
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_bind hl(allocn(#1, v(none()))) HT
  icases Obl.fuels_add 1 17 _ $$ HF with ⟨HF1, HF⟩
  iapply lwp_alloc (o := 0) (C := _) (G := {kl, kc}) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %b ⟨HT, ⟨-, HG, -⟩, Hb, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  -- The receiver's inbox, at layer `0`: an obligation of this thread until the fork moves it to
  -- the receiver. It pays the fork step, its move, and the receiver's steps.
  imod Obl.new ⊤ (.thread i) {kl, kc} {kl, kc} 0 (((1 : Nat) : Measure) + (1 + μhr))
    $$ [] HK HG with ⟨%gj, %hgj, HK, HG, Kgj, Agj, Fgj, #Wgj⟩
  · iapply Par.le_thread
  rw [show (hl_val(none()) : Val) = vNone from rfl]
  icases (pointsTo_halves b _).mp $$ Hb with ⟨Hb, Hb0⟩
  imod Handoff.isHandoff_initialize ⊤ b 1 gj $$ Hb0 Kgj Wgj with ⟨%γ, #Hh, Gv⟩
  icases (Obl.fuel_add gj _ _ _).mp $$ Fgj with ⟨F1, Fgj⟩
  icases (Obl.fuel_add gj _ _ _).mp $$ Fgj with ⟨Fmv, Fhr⟩
  icases Obl.fuels_add 1 14 _ $$ HF with ⟨HF1, HF⟩
  ihave HF1 := Obl.fuels_insert _ gj 0 _ $$ F1 HF1
  lwp_bind hl(fork(v(&Handoff.receive) #b)) HT
  have hsub : ({gj} : Oids) ⊆ ({kl, kc} : Oids).insert gj := fun z hz => by
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    subst hz
    exact Std.ExtTreeSet.mem_insert_self
  iapply lwp_fork (o := 0) (G := ({kl, kc} : Oids).insert gj) (R := ∅) {gj}
    iprop(Obl.assigned gj 1 ∗ Obl.fuel gj 0 μhr ∗ (γ.γd ↪VAR{.own (1 : Qp).half} gj))
    hl(v(&Handoff.receive) #b) hsub $$ [] [HT HK HG HF1 Fmv Agj Fhr Gv]
  · -- The forked thread receives, and terminates when it has run a task.
    iintro %j %Φ' !> ⟨HTj, HAj, HKj, HGj, Agj, Fhr, Gv⟩ HΦ'
    iapply lwp_mupd
    iapply hhr 0 j b gj γ 1 [] $$ [HTj HKj HGj Fhr Agj Gv]
    · iframe HTj HKj HGj Agj Gv
      isplitl [Fhr]
      · iapply BigSepS.bigSepS_singleton.mpr
        iexact Fhr
      · iexact Hh
    iintro %v ⟨-, -, HKj, -⟩
    imod Th.terminate ⊤ j $$ HAj HKj with #Hd
    imodintro
    iapply HΦ'
    unfold lwp.liftTerm
    isplitl
    · iexact Hd
    · ipureintro
      trivial
  · iframe HT HK Agj Fhr Gv
    isplitl [HG HF1]
    · iapply stepPre_nil $$ HG HF1
    · unfold Obl.fuels
      iapply BigSepS.bigSepS_singleton.mpr
      iexists _
      iexact Fmv
  iintro ⟨HT, ⟨-, HG, -⟩, HK⟩
  have hdiff : ∀ z, z ∈ ({kl, kc} : Oids).insert gj \ {gj} ↔ z ∈ ({kl, kc} : Oids) := by
    intro z
    simp at hgj ⊢
    grind
  ihave HG := Th.carriers_congr hdiff $$ HG
  ihave HK := Par.kids_congr hdiff $$ HK
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Flag.init) #()) HT
  -- A container for the flag's obligation, at the flag's layer `1`: the obligation is handed
  -- off from it.
  imod Obl.new ⊤ (.thread i) {kl, kc} {kl, kc} 1 (((2 : Nat) : Measure) + (μfi + μhs))
    $$ [] HK HG with ⟨%g0, %hg0, HK, HG, Kg0, Ag0, Fg0, #Wg0⟩
  · iapply Par.le_thread
  icases (Obl.fuel_add g0 _ _ _).mp $$ Fg0 with ⟨F0, Fg0⟩
  icases (Obl.fuel_add g0 _ _ _).mp $$ Fg0 with ⟨F0fi, F0hs⟩
  imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0) μfi (Ordinals.Ordinal.zero_le _) $$ Hfi with Hfi
  imod Obl.fuel_layer_mono g0 (ℓ₁ := 0) μfi (Ordinals.Ordinal.zero_le _) $$ F0fi with F0fi
  iapply hfi 0 i (({kl, kc} : Oids).insert g0) (.obl g0) ∅ ∅ 1 1 _ $$ [HT HG Hfi F0fi Kg0]
  · iframe HT HG Kg0
    isplitl [Hfi F0fi]
    · iapply (Oids.bigSepS_insert hg0).mpr
      iframe
    · iapply Par.le_obl (ℓq := 1) g0 (Ordinals.Ordinal.le_refl _) $$ Wg0
  iintro %x %k ⟨HT, -, HG, -, Kg0, -, Hkk, Fk, Htk, #Hflag⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  -- Keep the commitment: the flag and the handoff exist.
  ihave Hc1 := tlc_one_nat.mpr $$ Hc1
  imod finallyI_discharge (E := ⊤) (.thread i) (({kl, kc} : Oids).insert g0)
    (fun _ _ => CoPset.mem_full) (by simp) $$ Hc1 HK Hkc HFc [] with ⟨-, HK, #Dc⟩
  · isplitl
    · iexists x, k, 1
      iexact Hflag
    · iexists b, γ, 1
      iexact Hh
  imod Th.carriers_erase_discharged ⊤ i _ kc $$ HG Dc with HG
  have hkc : ∀ z, z ∈ (({kl, kc} : Oids).insert g0).erase kc ↔ z ∈ ({kl} : Oids).insert g0 := by
    intro z
    simp at hg0 ⊢
    grind
  ihave HG := Th.carriers_congr hkc $$ HG
  ihave HK := Par.kids_congr hkc $$ HK
  ihave HF := Obl.fuels_subset _ (B := {kl}) (fun z hz => by simp at hz ⊢; simp [hz]) $$ HF
  icases Obl.fuels_add 2 10 _ $$ HF with ⟨HF2, HF⟩
  ihave HF2 := Obl.fuels_insert _ g0 1 _ $$ F0 HF2
  lwp_step HT HG HF2
  lwp_step HT HG HF2
  lwp_expr_simp
  -- Send the task `set x`, with the flag's obligation `k`, from the container `g0`.
  lwp_bind hl(v(&Handoff.send) #b v(&Flag.set) #x) HT
  ihave Hhs := BigSepS.bigSepS_subseteq (Y := ({kl} : Oids))
    (fun z hz => by simp at hz ⊢; simp [hz]) $$ Hhs
  imod Obl.fuel_layer_mono_set {kl} (ℓ₁ := 0) μhs (Ordinals.Ordinal.zero_le _) $$ Hhs with Hhs
  imod Obl.fuel_layer_mono g0 (ℓ₁ := 0) μhs (Ordinals.Ordinal.zero_le _) $$ F0hs with F0hs
  have hg0' : g0 ∉ ({kl} : Oids) := fun h => hg0 (by simp at h ⊢; simp [h])
  iapply hhs 0 i b Flag.set hl_val(#x) (({kl} : Oids).insert g0) (.obl g0) {k} {k} γ 1 _
    $$ [HT HG Hhs F0hs Kg0 Fk Hb Htk Hkk]
  · iframe HT HG Hb
    isplitl [Hhs F0hs]
    · iapply (Oids.bigSepS_insert hg0').mpr
      iframe
    isplitl [Kg0]
    · iapply Par.kids_congr _ $$ Kg0
      intro z
      simp
    isplitr
    · ipureintro
      exact fun _ h => h
    isplitl [Fk]
    · iapply BigSepS.bigSepS_singleton.mpr
      iexact Fk
    isplitl
    · -- The task: `set x` at layer `0`, with the flag's token and the obligation's children.
      unfold isTask
      iexists 0, iprop(flagTk x k ∗ oblKids k ∅)
      isplit
      · ipureintro
        exact Ordinals.Ordinal.zero_lt_one
      iframe Htk Hkk
      iexists μfs
      unfold taskAt
      iintro %lc' %i' %G' %p' %K'' %C' %Φ'' !>
        ⟨HT', HKi', HG', HF', HK', %hK', Htk', Hkk'⟩ HΦ''
      iapply hfs lc' i' x G' p' K'' k 1 C' $$ [HT' HG' HF' HK' Hkk' Htk']
      · iframe
        isplitl
        · ipureintro
          exact hK' _ (Iris.Std.LawfulSet.mem_singleton.mpr rfl)
        · iexact Hflag
      iintro ⟨HT', Hlc', HG', HK', -⟩
      iapply HΦ''
      iframe
      iapply Par.kids_congr _ $$ HK'
      intro z
      simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_diff_iff,
        Iris.Std.LawfulSet.mem_singleton]
      grind
    · iexact Hh
  iintro ⟨HT, -, HG, Kg0⟩
  -- The container is empty: discharge it.
  imod Obl.discharge_leaf ⊤ (.thread i) _ g0 Std.ExtTreeSet.mem_insert_self $$ HK [Kg0] Ag0
    with ⟨HK, #D0⟩
  · iapply Par.kids_congr _ $$ Kg0
    intro z
    simp
  imod Th.carriers_erase_discharged ⊤ i _ g0 $$ HG D0 with HG
  have hg0e : ∀ z, z ∈ (({kl} : Oids).insert g0).erase g0 ↔ z ∈ ({kl} : Oids) := by
    intro z
    simp at hg0' ⊢
    grind
  ihave HG := Th.carriers_congr hg0e $$ HG
  ihave HK := Par.kids_congr hg0e $$ HK
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  unfold Handoff.vUnit
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  -- Wait for the flag, at layer `2` above the flag's layer `1`.
  lwp_bind hl(v(&Flag.wait) #x) HT
  ihave Hfw := BigSepS.bigSepS_subseteq (Y := ({kl} : Oids))
    (fun z hz => by simp at hz ⊢; simp [hz]) $$ Hfw
  imod Obl.fuel_layer_mono_set {kl} (ℓ₁ := Ordinals.Ordinal.succ 1) (ℓ₂ := 2) μfw
    (Ordinals.Ordinal.le_of_eq rfl) $$ Hfw with Hfw
  iapply hfw 0 i x {kl} k 1 _ $$ [HT HG Hfw]
  · iframe HT HG Hfw
    iexact Hflag
  iintro ⟨HT, -, HG, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  unfold v1
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  rw [show (hl(#1) : Exp) = .val hl_val(#1) from rfl]
  iapply lwp_value_mupd'.mpr
  ihave Hc2 := tlc_one_nat.mpr $$ Hc2
  imod threadExpr_terminate_finally i ⊤ hl_val(#1) kl returnN (fun _ _ => CoPset.mem_full)
    $$ HT Hc2 HA HK Hkl HFl with ⟨HT, #Hd⟩
  imodintro
  iapply HΦ
  iframe HT
  unfold lwp.liftTerm
  isplitl
  · iexact Hd
  · ipureintro
    rfl

/-- What the main thread `i` commits to: a flag and a handoff exist. -/
abbrev flagAndHandoff : IProp GF :=
  iprop((∃ (x : Loc) (k : Oid) (ℓ : Layer), isFlag x k ℓ) ∗
    (∃ (b : Loc) (γ : HandoffName) (ℓ : Layer), isHandoff b γ ℓ))

/-- The commitments of the main thread `i` and its resources (Rocq `Φ_P`). -/
def mainRes (i : ThreadId) (μ : Measure) : IProp GF :=
  iprop(∃ kl kc : Oid, finallyI returnN kl 1 (exits v1 @ i) ∗ finallyI flagN kc 1 flagAndHandoff ∗
    (thActive i ∗ thKids i {kl, kc} ∗ thCarriers i {kl, kc} ∗ oblKids kl ∅ ∗ oblKids kc ∅ ∗
      ⌜kl ≠ kc⌝ ∗ [∗set] g ∈ ({kl, kc} : Oids), Obl.fuel g 2 μ))

/-- From the main thread's token, its running handle, and its empty node and bill: its
commitments, and its `lWP` from them. -/
@[lantana_alias handoff_flag_stable_client.main_pre]
theorem main_pre (i : ThreadId) :
    threadExpr (GF := GF) i [] hl(v(&main) #()) ⊢ thActive i -∗ thKids i ∅ -∗ thCarriers i ∅ -∗
      |={⊤}=>m ∃ μ : Measure, mainRes i μ ∗
        (mainRes i μ -∗ |={⊤}=>m lWP hl(v(&main) #()) @ i; ⊤ {{ lwp.liftTerm i mainPost }}) := by
  obtain ⟨μ, hmain⟩ := main_spec (GF := GF)
  iintro HT HA HK HG
  imod untilI_alloc (E := ⊤) (.thread i) ∅ ∅ 2 μ $$ [] HK HG with
    ⟨%kl, -, HK, HG, Hkl, Fkl, -, Akl⟩
  · iapply Par.le_thread
  imod Akl $$ %⊤ %returnN %iprop(True) %(exits v1 @ i) [] with Ul
  · inext
    ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread i) _ _ 2 μ $$ [] HK HG with
    ⟨%kc, %hkc, HK, HG, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %flagN %iprop(True) %(flagAndHandoff (GF := GF)) [] with Uc
  · inext
    ipureintro
    trivial
  have hne : kl ≠ kc := by
    rintro rfl
    exact hkc Std.ExtTreeSet.mem_insert_self
  imodintro
  iexists μ
  have hpair : ∀ z, z ∈ (((∅ : Oids).insert kl).insert kc) ↔ z ∈ ({kl, kc} : Oids) := by
    intro z
    simp
    grind
  isplitl [Ul Uc HA HK HG Hkl Hkc Fkl Fkc]
  · unfold mainRes finallyI
    iexists kl, kc
    iframe Ul Uc HA Hkl Hkc
    isplitl [HK]
    · iapply Par.kids_congr hpair $$ HK
    isplitl [HG]
    · iapply Th.carriers_congr hpair $$ HG
    isplitr
    · ipureintro
      exact hne
    iapply (bigSepS_pair hne).mpr
    iframe
  iintro HP
  unfold mainRes
  icases HP with ⟨%kl, %kc, HFl, HFc, HA, HK, HG, Hkl, Hkc, %hne, HF⟩
  imodintro
  iapply hmain i kl kc $$ [HT HA HK HG HF Hkl Hkc HFl HFc]
  · iframe
    ipureintro
    exact hne
  iintro %v ⟨-, Hd⟩
  iexact Hd

end Spec

/-! ## Traces and the guarantee -/

section Guarantee
variable {GF : BundledGFunctors}

/-- The main thread `i` returns `1`, and a flag gets created that is `0` until it is `1`
forever, or `1` forever; in particular, the receiver thread runs the task `set x` (Rocq
`R_main`). -/
def rMain (i : ThreadId) : TrProp (Cfg Exp State) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val v1)) ∧ₜ ◇ₜ (∃ₜ x : Loc, isFlagTr x)

/-- What the commitments guarantee (Rocq `G_main`). -/
def gMain (i : ThreadId) : TrSpec Exp State GF :=
  ◇ₛ TrSpec.state (ThreadExprSat i [] (.val v1)) ∧ₛ
    ◇ₛ ((∃ₛ x : Loc, flagTrSpec x) ∧ₛ (∃ₛ b : Loc, □ₛ handoffInvTrSpec b)) ∧ₛ TrSpec.true

@[lantana_alias handoff_flag_stable_client.G_main_impl]
theorem gMain_external_subset (i : ThreadId) :
    (gMain (GF := GF) i).external ⊆ (rMain i ∧ₜ rHandoff) := by
  intro τ ⟨hr, ⟨m, hm, ⟨⟨x, hx⟩, ⟨b, hb⟩⟩, hbef⟩, _⟩
  exact ⟨⟨hr, m, hm, ⟨x, FlagStable.flagTrSpec_external_subset x _ hx⟩, hbef⟩,
    m, hm, ⟨b, Handoff.handoffInvTrSpec_ext b _ hb⟩, hbef⟩

variable {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [HandoffG GF]
  [Fairness.Assumptions Idx Exp State]

/-- Inferred, with the guarantees of the flag and of the handoff as instances: the flag's
location and the handoff's cell are trace-visible, the names and layers ghost. -/
@[lantana_alias handoff_flag_stable_client.guar_Φ_P]
theorem guar_mainRes (i : ThreadId) (μ : Measure) :
    ⊢@{IProp GF} mainRes i μ ⊨ₜ gMain i := by
  unfold mainRes gMain
  exact IntoGuar.into_guar

end Guarantee

/-! ## Adequacy -/

section Adequacy

/-- In every fair behavior from the initial configuration, the main thread returns `1`, a flag
gets created that is `0` until it is `1` forever (or `1` forever), and a handoff cell gets
created that from then on always holds `NONE` or a task. -/
@[lantana_alias handoff_flag_stable_client.handoff_client_adequacy]
theorem handoffClient_adequacy (τ : Trace (Cfg Exp State)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : τ.seq 0 = (tp0, σ0)) :
    rMain 0 τ ∧ rHandoff τ := by
  refine lwp_adequacy_temporal (GF := ExGF) σ0 tp0 (gMain 0) (rMain 0 ∧ₜ rHandoff)
    (gMain_external_subset 0) τ hbeh hfair (Fairness.Assumptions.hold_empty τ) hpos hinit ?_
  intro _ _
  refine ⟨2, ?_⟩
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplitl [Hσ]
  · iexact Hσ
  iintro Hc HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  rw [show List.range (List.length tp0) = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HK, HG⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imod main_pre 0 $$ HT HA HK HG with ⟨%μ, HP, Hwp⟩
  imodintro
  iexists mainRes 0 μ
  isplitr
  · iapply guar_mainRes
  iframe HP
  iintro HP
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

/-- The stronger flag property: some flag gets created that, once it is `1`, stays `1`. -/
theorem handoffClient_flag_stays (τ : Trace (Cfg Exp State)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : τ.seq 0 = (tp0, σ0)) :
    (◇ₜ (∃ₜ x : Loc, FlagStable.flagStaysTr x)) τ := by
  obtain ⟨⟨_, m, hm, ⟨x, hx⟩, hbef⟩, _⟩ := handoffClient_adequacy τ hbeh hfair hpos hinit
  exact ⟨m, hm, ⟨x, FlagStable.isFlagTr_stays x _ hx⟩, hbef⟩

/-- Safety: in every fair behavior from the initial configuration, no thread is ever
stuck, and once the main thread has returned, its value is `1`. -/
@[lantana_alias handoff_flag_stable_client.handoff_client_safety_adequacy]
theorem handoffClient_safety_adequacy (τ : Trace (Cfg Exp State)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : τ.seq 0 = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = v1) τ := by
  refine lwp_adequacy_safety (GF := ExGF) σ0 tp0 0 _ τ hbeh hfair
    (Fairness.Assumptions.hold_empty τ) hpos hinit (by decide) ?_
  intro _ _
  refine ⟨2, ?_⟩
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplit
  · ipureintro
    exact fun _ => .rfl
  isplitl [Hσ]
  · iexact Hσ
  iintro Hc HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  rw [show List.range (List.length tp0) = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HK, HG⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imod main_pre 0 $$ HT HA HK HG with ⟨%μ, HP, Hwp⟩
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

/-- Liveness and safety together, over the same fair behaviors. -/
@[lantana_alias handoff_flag_stable_client.handoff_client_liveness_safety]
theorem handoffClient_liveness_safety (τ : Trace (Cfg Exp State)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : τ.seq 0 = (tp0, σ0)) :
    (rMain 0 τ ∧ rHandoff τ) ∧ safetyIris 0 (fun _ v => v = v1) τ :=
  ⟨handoffClient_adequacy τ hbeh hfair hpos hinit,
    handoffClient_safety_adequacy τ hbeh hfair hpos hinit⟩

end Adequacy

end Lantana.Examples.HandoffFlagStableClient

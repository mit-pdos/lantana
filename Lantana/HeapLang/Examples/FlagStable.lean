/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Flag

/-! # The stable flag

The flag of `Lantana.HeapLang.Examples.Flag`, with the set flag an invariant of its own. The until
of the invariant `flagInv l k` has the right formula `alwaysI valueN (l ↦ 1)`, which `set` allocates
after its store, so the guarantee describes the history and not only each state: once the flag is
`1`, it stays `1` (`flagTrSpec_stays`), and the run `Flag.flagRun` (`0, 1, 0, 1, 1, …`), which
satisfies the guarantee of `Flag`, violates this one (`flagRun_violates_guarantee`).

The code is `Flag.init`, `Flag.set` and `Flag.wait`, and the run is `Flag.flagRun`.

The specifications are proved as `Flag`'s, with the same measures; `set` allocates the
invariant of the set flag after its store, and `wait` reads the set flag from it.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.FlagStable

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Flag (init set wait v0 v1 flagN alwaysN pointsToN pointsToSpec
  pointsToTr flagRun)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- The namespace of the invariant of the set flag. -/
def valueN : Namespace := flagN.@"value"

/-! ## The invariant -/

section Invariant
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]

/-- The flag is `0` until it is `1` forever (half of the until on `k`), or `k` is discharged
and the flag is `1` forever. -/
def flagInv (l : Loc) (k : OblId) : IProp GF :=
  iprop(untilI pointsToN k (1 : Qp).half iprop(l ↦ some v0) (alwaysI valueN iprop(l ↦ some v1)) ∨
    (Obl.discharged k ∗ alwaysI valueN iprop(l ↦ some v1)))

instance flagInv_hasRank (l : Loc) (k : OblId) :
    HasRank (flagInv (GF := GF) l k) (Rank.succ (Rank.succ Rank.zero)) := by
  unfold flagInv; infer_instance

/-- The flag `l` on the obligation `k` with witness layer `ℓ` (persistent). -/
def isFlag (l : Loc) (k : OblId) (ℓ : Layer) : IProp GF :=
  iprop(Wit.layer k ℓ ∗ alwaysI alwaysN (flagInv l k))

instance isFlag_hasRank (l : Loc) (k : OblId) (ℓ : Layer) :
    HasRank (isFlag (GF := GF) l k ℓ) (Rank.succ (Rank.succ (Rank.succ Rank.zero))) := by
  unfold isFlag; infer_instance

/-- The setter's token: the other half of the until. -/
def flagTk (l : Loc) (k : OblId) : IProp GF :=
  untilI pointsToN k (1 : Qp).half iprop(l ↦ some v0) (alwaysI valueN iprop(l ↦ some v1))

instance flagTk_hasRank (l : Loc) (k : OblId) :
    HasRank (flagTk (GF := GF) l k) (Rank.succ (Rank.succ Rank.zero)) := by
  unfold flagTk; infer_instance

instance isFlag_persistent (l : Loc) (k : OblId) (ℓ : Layer) :
    Persistent (isFlag (GF := GF) l k ℓ) := by
  unfold isFlag; infer_instance

/-- The property inferred from `isFlag`: always, `0` until always `1`, or always `1`. -/
def flagTrSpec (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  ⌜True⌝ₜ ∧ₜ
    □ₜ ((pointsToSpec l v0 Uₜ □ₜ pointsToSpec l v1) ∨ₜ
      (⌜True⌝ₜ ∧ₜ □ₜ pointsToSpec l v1))

instance guarOf_flagInv (l : Loc) (k : OblId) :
    GuarOf (flagInv (GF := GF) l k)
      ((pointsToSpec l v0 Uₜ □ₜ pointsToSpec l v1) ∨ₜ
        (⌜True⌝ₜ ∧ₜ □ₜ pointsToSpec l v1)) := by
  unfold flagInv; exact guarOf_or _ _

theorem guar_isFlag (l : Loc) (k : OblId) (ℓ : Layer) :
    ⊢@{IProp GF} isFlag l k ℓ ⊨ₜ flagTrSpec l := by
  unfold isFlag flagTrSpec; exact (guarOf_sep _ _).guar_of

theorem guar_flagTk (l : Loc) (k : OblId) :
    ⊢@{IProp GF} flagTk l k ⊨ₜ (pointsToSpec l v0 Uₜ □ₜ pointsToSpec l v1) := by
  unfold flagTk; exact (guarOf_untilI _ _).guar_of

/-- The flag's guarantee as an instance, for the inference (and checking) of the guarantees of
formulas containing `isFlag`. -/
instance guarOf_isFlag (l : Loc) (k : OblId) (ℓ : Layer) :
    GuarOf (isFlag (GF := GF) l k ℓ) (flagTrSpec l) :=
  ⟨guar_isFlag l k ℓ⟩

/-- The setter's token's guarantee as an instance. -/
instance guarOf_flagTk (l : Loc) (k : OblId) :
    GuarOf (flagTk (GF := GF) l k) (pointsToSpec l v0 Uₜ □ₜ pointsToSpec l v1) :=
  ⟨guar_flagTk l k⟩

/-- The response property: whenever the flag is `0`, it is eventually `1` forever. -/
def flagResponse (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ (pointsToTr l v0 →ₜ ◇ₜ □ₜ pointsToTr l v1)

/-- The until gives the eventually, and an always holds now: unlike in `Flag`, the antecedent
is not needed. -/
theorem flagTrSpec_flagResponse (l : Loc) : flagTrSpec l ⊆ flagResponse l := by
  intro τ ⟨_, h⟩ m hm _
  rcases h m hm with hU | ⟨_, h₁⟩
  · exact TrProp.until_eventually _ hU
  · exact TrProp.eventually_intro _ h₁

theorem isFlag_response (l : Loc) (k : OblId) (ℓ : Layer) :
    ⊢@{IProp GF} isFlag l k ℓ ⊨ₜ flagResponse l :=
  (guar_isFlag l k ℓ).trans (guar_weaken (flagTrSpec_flagResponse l))

/-- Initialization: a new obligation below `p` carrying the flag. -/
theorem isFlag_init [InvDomain GF] [FullDomain GF] (E : CoPset) (l : Loc) (p : Parent)
    (K B : OblIds) (ℓ : Layer) (μ : Measure) :
    Par.le (GF := GF) p ℓ ⊢ l ↦ some v0 -∗ Par.kids p K -∗ Par.bill p B -∗
      |={E}=>m ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.fuel k ℓ μ ∗ flagTk l k ∗ isFlag l k ℓ := by
  iintro #Hle Ptr Kp HB
  imod untilI_alloc (E := E) p K B ℓ μ $$ Hle Kp HB with ⟨%k, %hk, Kp, HB, Kk, Fk, #Wk, H⟩
  imod H $$ %E %pointsToN %iprop(l ↦ some v0) %(alwaysI valueN iprop(l ↦ some v1)) %_ %_ %_
    %inferInstance %inferInstance %inferInstance %inferInstance Ptr with H
  icases untilI_frac_split (q₁ := (1 : Qp).half) (q₂ := (1 : Qp).half)
    (Qp.half_add_half 1).symm $$ H with ⟨H1, H2⟩
  imod alwaysI_alloc (E := E) (N := alwaysN) (P := flagInv l k) $$ [H1] with #HA
  · unfold flagInv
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

/-! ## Specifications

The statements of `Flag`'s, for the stable flag. Initialization allocates the invariant of the
flag and is stated at the registry over the full domain; setting allocates the invariant of the
set flag and is stated at every temporal layer that registers. -/

section Specs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

section Register
variable [FullDomain GF]

theorem init_spec : ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds) (p : Parent)
    (K B : OblIds) (ℓ : Layer) (m : Measure) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.le p ℓ ∗ Par.kids p K ∗ Par.bill p B }}}
        hl(v(&init) #()) @ i
      l{{{ (x : Loc) (k : OblId), RET hl_val(#x); threadExpr i C hl(#x) ∗
        thCarriers i G ∗ ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.fuel k ℓ m ∗
        flagTk x k ∗ isFlag x k ℓ }}} := by
  refine ⟨10, fun i G p K B ℓ m C => ?_⟩
  iintro %Φ !> ⟨HT, HG, HF, #HB, HK, Hb⟩ HΦ
  ihave HF := Obl.fuels_init G 10 0 $$ HF
  unfold init
  lwp_step HT HG HF
  lwp_expr_simp
  iapply lwp_mupd
  icases Obl.fuels_add 1 8 G $$ HF with ⟨HF, -⟩
  iapply lwp_alloc (C := C) (G := G) (R := ∅) $$ [HT HG HF]
  · iframe HT
    iapply stepPre_nil $$ HG HF
  iintro %x ⟨HT, ⟨HG, -⟩, Hx, -⟩
  rw [show (hl_val(#0) : Val) = v0 from rfl]
  imod isFlag_init ⊤ x p K B ℓ m $$ HB Hx HK Hb with ⟨%k, %hk, HK, Hb, Hkk, Hf, Htk, #Hflag⟩
  imodintro
  iapply HΦ $$ %x %k
  iframe
  isplitl
  · ipureintro
    exact hk
  · iexact Hflag

/-- The same operations when the flag's obligation is a child of the calling thread itself. -/
theorem init_thread_spec : ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds) (ℓ : Layer)
    (m : Measure) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) }}}
        hl(v(&init) #()) @ i
      l{{{ (x : Loc) (k : OblId), RET hl_val(#x); threadExpr i C hl(#x) ∗
        ⌜k ∉ G⌝ ∗ thKids i (G.insert k) ∗ thCarriers i (G.insert k) ∗ oblKids k ∅ ∗
        Obl.fuel k ℓ m ∗ flagTk x k ∗ isFlag x k ℓ }}} := by
  refine ⟨10, fun i G ℓ m C => ?_⟩
  iintro %Φ !> ⟨HT, HK, HG, HF⟩ HΦ
  ihave HF := Obl.fuels_init G 10 0 $$ HF
  unfold init
  lwp_step HT HG HF
  lwp_expr_simp
  iapply lwp_mupd
  icases Obl.fuels_add 1 8 G $$ HF with ⟨HF, -⟩
  iapply lwp_alloc (C := C) (G := G) (R := ∅) $$ [HT HG HF]
  · iframe HT
    iapply stepPre_nil $$ HG HF
  iintro %x ⟨HT, ⟨HG, -⟩, Hx, -⟩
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

theorem set_thread_spec : ∃ μ : Measure, ∀ (i : ThreadId) (l : Loc) (G : OblIds)
    (k : OblId) (ℓ : Layer) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&set) #l) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ ⌜k ∈ G⌝ ∗ oblKids k ∅ ∗
          flagTk l k ∗ isFlag l k ℓ }}}
        hl(v(&set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase k) ∗
        thCarriers i (G.erase k) ∗ Obl.discharged k }}} := by
  refine ⟨10, fun i l G k ℓ C => ?_⟩
  iintro %Φ !> ⟨HT, HK, HG, HF, %hk, Hkk, HU, #Hflag⟩ HΦ
  ihave HF := Obl.fuels_init G 10 0 $$ HF
  unfold isFlag Flag.set
  icases Hflag with ⟨#Wk, #HA⟩
  lwp_step HT HG HF
  lwp_expr_simp
  icases Obl.fuels_add 1 8 G $$ HF with ⟨HF, -⟩
  ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := flagInv l k)
    (fun _ _ => CoPset.mem_full) $$ HA
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hinv, Hclose⟩
  unfold flagInv flagTk
  icases Hinv with (Hinv | ⟨#Hd, -⟩)
  rotate_left
  · iexfalso
    iapply untilI_discharged_false $$ HU Hd
  ihave HU := untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ HU Hinv
  ihave HU := untilI_discharge (E := ⊤ \ ↑alwaysN) Flag.pointsToN_subset $$ HU
  ihave HU := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ HU
  imod HU with ⟨Hl, Hdis⟩
  iapply lwp_store (C := C) (G := G) (R := ∅) $$ [HT HG HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HG HF
  iintro ⟨HT, ⟨HG, -⟩, Hl⟩
  rw [show (hl_val(#1) : Val) = v1 from rfl]
  -- The set flag becomes an invariant: the right formula of the until.
  imod alwaysI_alloc (N := valueN) (P := iprop(l ↦ some v1)) $$ Hl with #Av
  imod Hdis $$ %(.thread i) %G %hk HK Hkk Av %_ with H
  imod H with ⟨-, HK, #Hd⟩
  imod Th.carriers_erase_discharged _ i G k $$ HG Hd with HG
  imodintro
  imod Hclose $$ []
  · iright
    isplitl
    · iexact Hd
    · iexact Av
  imodintro
  iapply HΦ
  iframe
  iexact Hd

end Register

/-! Setting registers the invariant of the set flag, of rank zero, and opens invariants of ranks
zero, one and two: it holds at every temporal layer that registers (`TemporalRegister`) and over
every domain with these three ranks, so also over a cut above them, with the registry over the
cut (`lwpCutReg`). -/

section RegisterAt
variable [TemporalInterp Exp State Empty GF] [TemporalRegister Exp State Empty GF]
  [InDomain GF Rank.zero] [InDomain GF (Rank.succ Rank.zero)]
  [InDomain GF (Rank.succ (Rank.succ Rank.zero))]

/-- `set` allocates the invariant of the set flag after its store. -/
theorem set_spec : ∃ μ : Measure, ∀ (i : ThreadId) (l : Loc) (G : OblIds)
    (p : Parent) (K : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&set) #l) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}}
        hl(v(&set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thCarriers i G ∗
        Par.kids p (K.erase k) ∗ Obl.discharged k }}} := by
  refine ⟨10, fun i l G p K k ℓ C => ?_⟩
  iintro %Φ !> ⟨HT, HG, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  ihave HF := Obl.fuels_init G 10 0 $$ HF
  unfold isFlag Flag.set
  icases Hflag with ⟨#Wk, #HA⟩
  lwp_step HT HG HF
  lwp_expr_simp
  icases Obl.fuels_add 1 8 G $$ HF with ⟨HF, -⟩
  ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := flagInv l k)
    (fun _ _ => CoPset.mem_full) $$ HA
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hinv, Hclose⟩
  unfold flagInv flagTk
  icases Hinv with (Hinv | ⟨#Hd, -⟩)
  rotate_left
  · iexfalso
    iapply untilI_discharged_false $$ HU Hd
  ihave HU := untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ HU Hinv
  ihave HU := untilI_discharge (E := ⊤ \ ↑alwaysN) Flag.pointsToN_subset $$ HU
  ihave HU := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ HU
  imod HU with ⟨Hl, Hdis⟩
  iapply lwp_store (C := C) (G := G) (R := ∅) $$ [HT HG HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HG HF
  iintro ⟨HT, ⟨HG, -⟩, Hl⟩
  rw [show (hl_val(#1) : Val) = v1 from rfl]
  -- The set flag becomes an invariant: the right formula of the until.
  imod alwaysI_alloc (N := valueN) (P := iprop(l ↦ some v1)) $$ Hl with #Av
  imod Hdis $$ %p %K %hk HK Hkk Av %_ with H
  imod H with ⟨-, HK, #Hd⟩
  imodintro
  imod Hclose $$ []
  · iright
    isplitl
    · iexact Hd
    · iexact Av
  imodintro
  iapply HΦ
  iframe
  iexact Hd

end RegisterAt

/-! Waiting registers nothing and opens the invariants of ranks zero, one and two: it holds at
any temporal layer and over any domain with these three ranks. -/

section Use
variable [TemporalInterp Exp State Empty GF] [InDomain GF Rank.zero]
  [InDomain GF (Rank.succ Rank.zero)]
  [InDomain GF (Rank.succ (Rank.succ Rank.zero))]

/-- Waiting is fair: the caller's fuel is at the layer above the flag's witness layer. -/
theorem wait_spec : ∃ μ : Measure, ∀ (i : ThreadId) (l : Loc) (G : OblIds) (k : OblId)
    (ℓ : Layer) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&wait) #l) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g ℓ.succ μ) ∗ isFlag l k ℓ }}}
        hl(v(&wait) #l) @ i
      l{{{ RET v1; threadExpr i C hl(#1) ∗ thCarriers i G ∗
        Obl.discharged k }}} := by
  refine ⟨5 * ▽ + 5, fun i l G k ℓ C => ?_⟩
  iintro %Φ !> ⟨HT, HG, HF, #Hflag⟩ HΦ
  unfold isFlag
  icases Hflag with ⟨#Wk, #HA⟩
  icases (Obl.fuel_add_set G ℓ.succ (5 * ▽) 5).mp $$ HF with ⟨HFw, HF⟩
  imod Wit.layer_ind k ℓ G ℓ.succ 5
    iprop(threadExpr i C hl(v(&wait) #l) -∗ thCarriers i G -∗
      (threadExpr i C hl(#1) ∗ thCarriers i G ∗ Obl.discharged k -∗ Φ v1) -∗
      ([∗set] g ∈ G, Obl.fuel g ℓ.succ 5) -∗ lWP hl(v(&wait) #l) @ i {{ Φ }})
    (Ordinals.Ordinal.lt_succ ℓ) $$ [HFw] with HP
  · isplitl []
    · imodintro
      iintro IH
      imodintro
      iintro HT HG HΦ HF
      ihave HF := Obl.fuels_init G 5 ℓ.succ $$ HF
      unfold wait
      lwp_step HT HG HF
      lwp_expr_simp
      lwp_bind hl(!#l) HT
      ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := flagInv l k)
        (fun _ _ => CoPset.mem_full) $$ HA
      ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
      imod Hacc with ⟨Hinv, Hclose⟩
      unfold flagInv
      icases Hinv with (Hinv | ⟨#Hd, #Av⟩)
      · ihave Hu := untilI_acc (E := ⊤ \ ↑alwaysN) Flag.pointsToN_subset $$ Hinv
        ihave Hu := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hu
        imod Hu with ⟨Hl, Hucl⟩
        icases Obl.fuels_add 1 3 G $$ HF with ⟨HF1, HF⟩
        iapply lwp_load (C := _ ++ C) (G := G) (R := {k}) $$ [HT HG HF1 Hl]
        · iframe HT Hl
          iapply stepPre_wit $$ HG HF1 Wk
        iintro ⟨HT, ⟨HG, HW⟩, Hl⟩
        icases Wit.creds_singleton k $$ HW with (Hwc | #Hd)
        rotate_left
        · imod Hucl $$ Hl with Hu
          iexfalso
          iapply untilI_discharged_false $$ Hu Hd
        imod Hucl $$ Hl with Hu
        imodintro
        imod Hclose $$ [Hu]
        · ileft
          iexact Hu
        imodintro
        ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
        lwp_expr_simp
        lwp_step HT HG HF
        rw [show (v0 == hl_val(#1)) = false from rfl]
        lwp_step HT HG HF
        simp only [Bool.not_false]
        lwp_step HT HG HF
        imod IH $$ Hwc with ⟨HF, HP⟩
        iapply HP $$ HT HG HΦ HF
      · -- The set flag is read from its own invariant.
        ihave Hvacc := alwaysI_acc (E := ⊤ \ ↑alwaysN) (N := valueN) (P := iprop(l ↦ some v1))
          (Flag.ndot_subset_diff flagN (by decide)) $$ Av
        ihave Hvacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hvacc
        imod Hvacc with ⟨Hl, Hvclose⟩
        icases Obl.fuels_add 1 3 G $$ HF with ⟨HF1, HF⟩
        iapply lwp_load (C := _ ++ C) (G := G) (R := ∅) $$ [HT HG HF1 Hl]
        · iframe HT Hl
          iapply stepPre_nil $$ HG HF1
        iintro ⟨HT, ⟨HG, -⟩, Hl⟩
        imod Hvclose $$ Hl
        imodintro
        imod Hclose $$ []
        · iright
          isplitl
          · iexact Hd
          · iexact Av
        imodintro
        ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
        lwp_expr_simp
        lwp_step HT HG HF
        rw [show (v1 == hl_val(#1)) = true from rfl]
        lwp_step HT HG HF
        simp only [Bool.not_true]
        lwp_step HT HG HF
        iapply lwp_value'
        rw [show Φ hl_val(#1) = Φ v1 from rfl]
        iapply HΦ
        iframe
        iexact Hd
    isplitl []
    · iexact Wk
    · iexact HFw
  iapply HP $$ HT HG HΦ HF

end Use

end Specs

/-! ## Traces -/

section Traces

/-- The flag at the level of traces: `0` until `1` forever, or `1` forever. -/
def isFlagTr (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ ((pointsToTr l v0 Uₜ □ₜ pointsToTr l v1) ∨ₜ □ₜ pointsToTr l v1)

theorem flagTrSpec_external_subset (l : Loc) : flagTrSpec l ⊆ isFlagTr l :=
  fun _ ⟨_, h⟩ m hm => (h m hm).imp id And.right

/-- Once the flag is `1`, it stays `1`. -/
def flagStaysTr (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ (pointsToTr l v1 →ₜ □ₜ pointsToTr l v1)

/-- When the flag is `1`, the until (whose left formula is `0`) is fulfilled. -/
theorem isFlagTr_stays (l : Loc) : isFlagTr l ⊆ flagStaysTr l := by
  intro τ h m hm h₁
  rcases h m hm with hU | hA
  · rcases TrProp.until_unfold _ hU with hA | ⟨h₀, _⟩
    · exact hA
    · exact absurd (HeapLang.pointsToTr_agree l (.own 1) (.own 1) v0 v1 _ ⟨h₀, h₁⟩)
        Flag.v0_ne_v1
  · exact hA

/-- Unlike in `Flag`, the guarantee says that once the flag is `1`, it stays `1`. -/
theorem flagTrSpec_stays (l : Loc) : flagTrSpec l ⊆ flagStaysTr l :=
  TrProp.subset_trans (flagTrSpec_external_subset l) (isFlagTr_stays l)

/-- The run `0, 1, 0, 1, 1, …` goes back to `0` … -/
theorem flagRun_goes_back (l : Loc) : ¬ flagStaysTr l ⟨0, flagRun l⟩ :=
  Flag.flagRun_goes_back l

/-- … so it satisfies the guarantee of `Flag` (`Flag.flagRun_satisfies_guarantee`), but not
this one. -/
theorem flagRun_violates_guarantee (l : Loc) : ¬ flagTrSpec l ⟨0, flagRun l⟩ :=
  fun h => flagRun_goes_back l (flagTrSpec_stays l _ h)

end Traces

end Lantana.HeapLang.Examples.FlagStable

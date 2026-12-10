/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.CutReg
public import Lantana.HeapLang.Examples.FlagStable

/-! Tests for the weakest precondition over a cut that registers (`Lantana/Trace/CutReg.lean`):
`FlagStable.set_spec`, which registers the invariant of the set flag, as a task over a cut on a
flag made at the full domain, its rank found under the binders, stored in an invariant, taken
out and run over the whole domain; the invariant of the set flag, registered inside the cut, is
then read at the full domain and its guarantee used. -/

public section

namespace LantanaTest.LwpCutReg

open Iris Iris.BI Iris.ProofMode Lantana NoStepIndex Lantana.HeapLang
open Lantana.HeapLang.Examples.Flag (init set v0 v1 pointsToSpec)
open Lantana.HeapLang.Examples.FlagStable (valueN flagInv flagTk isFlag init_spec set_spec)
open scoped Lantana.TrProp

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

/-- `set` on the stable flag `l` as a task over the cut at `b` that registers. -/
noncomputable def setTask (b : GF.I) (μ : Measure) (l : Loc) (k : OblId) (ℓ : Layer) :
    IProp GF :=
  iprop(∀ (i : ThreadId) (G : OblIds) (p : Parent) (K : OblIds) (C : List ECtxItem),
    □ (threadExpr i C hl(v(&set) #l) ∗ thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗
        Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ -∗
      lwpCutReg b .NotStuck i ⊤ hl(v(&set) #l) fun v => iprop(⌜v = hl_val(#())⌝ ∗
        threadExpr i C hl(#()) ∗ thCarriers i G ∗ Par.kids p (K.erase k) ∗ Obl.discharged k)))

/-- The rank is found under the binders, the judgment over the cut included. -/
instance setTask_hasRank (b : GF.I) (μ : Measure) (l : Loc) (k : OblId) (ℓ : Layer) :
    HasRank (setTask b μ l k ℓ) (Rank.max (Rank.succ (Rank.succ (Rank.succ Rank.zero))) b) := by
  unfold setTask; infer_instance

instance setTask_persistent (b : GF.I) (μ : Measure) (l : Loc) (k : OblId) (ℓ : Layer) :
    Persistent (setTask b μ l k ℓ) := by
  unfold setTask; infer_instance

omit [InvDomain GF] in
/-- `set_spec` at the cut domain and the registry over the cut, entered by `lwp_cut_reg`. -/
theorem set_task (b : GF.I) (h0 : Rank.zero < b) (h1 : Rank.succ Rank.zero < b)
    (h2 : Rank.succ (Rank.succ Rank.zero) < b) :
    ∃ μ : Measure, ∀ (l : Loc) (k : OblId) (ℓ : Layer), ⊢@{IProp GF} setTask b μ l k ℓ := by
  obtain ⟨μ, hs⟩ := (letI := InvDomain.cut b
    letI := regTemporalInterpCut (Expr := Exp) (State := State) (Event := Empty) (GF := GF) b
    haveI : TemporalRegister Exp State Empty GF := regTemporalInterpCut_register b
    haveI := InDomain.cut_of_lt h0
    haveI := InDomain.cut_of_lt h1
    haveI := InDomain.cut_of_lt h2
    set_spec (GF := GF))
  refine ⟨μ, fun l k ℓ => ?_⟩
  unfold setTask
  iintro %i %G %p %K %C !> H
  lwp_cut_reg
  iapply hs i l G p K k ℓ C $$ H
  iintro H
  iframe
  ipureintro
  rfl

/-- The task, stored in an invariant, is taken out and run with the receiver's postcondition. -/
theorem set_task_run [FullDomain GF] (N : Namespace) (b : GF.I) (μ : Measure) (l : Loc)
    (k : OblId) (ℓ : Layer) (i : ThreadId) (G : OblIds) (p : Parent) (K : OblIds)
    (C : List ECtxItem) (Φ : Val → IProp GF) :
    inv N (setTask b μ l k ℓ) ∗ threadExpr i C hl(v(&set) #l) ∗ thCarriers i G ∗
      ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗ flagTk l k ∗
      isFlag l k ℓ ∗ (∀ v, ⌜v = hl_val(#())⌝ ∗ threadExpr i C hl(#()) ∗ thCarriers i G ∗
        Par.kids p (K.erase k) ∗ Obl.discharged k -∗ Φ v) ⊢
      |={⊤}=> lWP hl(v(&set) #l) @ i {{ Φ }} := by
  iintro ⟨#Hinv, HT, HG, HF, HK, %hk, Hkk, Htk, Hf, HΦ⟩
  iinv Hinv with #H Hclose
  imod Hclose $$ H
  imodintro
  iunfold setTask at H
  iapply lwp_lift_cut_reg_wand (FullDomain.cut_subset_dom b) $$ [HT HG HF HK Hkk Htk Hf] HΦ
  iapply H $$ %i %G %p %K %C
  iframe
  ipureintro
  exact hk

/-- The task is put in an invariant. -/
theorem set_task_alloc [FullDomain GF] (N : Namespace) (b : GF.I) (h0 : Rank.zero < b)
    (h1 : Rank.succ Rank.zero < b) (h2 : Rank.succ (Rank.succ Rank.zero) < b) :
    ∃ μ : Measure, ∀ (l : Loc) (k : OblId) (ℓ : Layer),
      ⊢@{IProp GF} |={⊤}=> inv N (setTask b μ l k ℓ) := by
  obtain ⟨μ, hs⟩ := set_task (GF := GF) b h0 h1 h2
  refine ⟨μ, fun l k ℓ => ?_⟩
  iapply inv_alloc N ⊤ (setTask b μ l k ℓ)
  iapply hs l k ℓ

/-- Once the obligation of the flag is discharged, the invariant of the set flag, registered by
`set`, is taken from the invariant of the flag. -/
theorem set_flag_stable [FullDomain GF] (l : Loc) (k : OblId) (ℓ : Layer) :
    isFlag l k ℓ ∗ Obl.discharged k ⊢ |={⊤}=> alwaysI valueN iprop(l ↦ some v1) := by
  iintro ⟨#Hflag, #Hd⟩
  iunfold isFlag at Hflag
  icases Hflag with ⟨-, #HA⟩
  imod alwaysI_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ HA with ⟨Hinv, Hclose⟩
  iunfold flagInv at Hinv
  icases Hinv with (Hinv | ⟨-, #Av⟩)
  · iexfalso
    iapply untilI_discharged_false $$ Hinv Hd
  imod Hclose $$ []
  · iunfold flagInv
    iright
    iframe Hd Av
  imodintro
  iexact Av

/-- `set (init ())`: the flag is made by `init` at the full domain, the task is stored in an
invariant, taken out and run on it; the invariant of the set flag that it registered is
returned. -/
theorem init_set_task [FullDomain GF] (N : Namespace) (b : GF.I) (h0 : Rank.zero < b)
    (h1 : Rank.succ Rank.zero < b) (h2 : Rank.succ (Rank.succ Rank.zero) < b) :
    ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds) (p : Parent) (K B : OblIds) (ℓ : Layer)
      (m : Measure),
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&set) (v(&init) #())) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.le p ℓ ∗ Par.kids p K ∗ Par.bill p B }}}
        hl(v(&set) (v(&init) #())) @ i
      l{{{ (x : Loc) (k : OblId), RET hl_val(#()); threadExpr i [] hl(#()) ∗ thCarriers i G ∗
        Obl.fuel k ℓ m ∗ Obl.discharged k ∗ alwaysI valueN iprop(x ↦ some v1) }}} := by
  obtain ⟨μi, hi⟩ := init_spec (GF := GF)
  obtain ⟨μs, hs⟩ := set_task_alloc (GF := GF) N b h0 h1 h2
  refine ⟨μi + μs, fun i G p K B ℓ m => ?_⟩
  iintro %Φ !> ⟨HT, HG, HF, #HB, HK, Hb⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Hfs⟩
  lwp_bind hl(v(&init) #()) HT
  iapply hi i G p K B ℓ m _ $$ [HT HG HF HK Hb]
  · iframe
    iexact HB
  iintro %x %k ⟨HT, HG, -, HK, -, Hkk, Hf, Htk, #Hflag⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  ihave Hinv := hs x k ℓ
  imod Hinv with #Hinv
  iapply lwp_fupd
  iapply fupd_lwp
  iapply set_task_run N b μs x k ℓ i G p (K.insert k) []
  iframe Hinv HT HG Hfs HK Hkk Htk Hflag
  isplitr
  · ipureintro
    simp
  iintro %v ⟨%hv, HT, HG, -, #Hd⟩
  subst hv
  imod set_flag_stable x k ℓ $$ [] with #Av
  · iframe Hflag Hd
  imodintro
  iapply HΦ $$ %x %k
  iframe HT HG Hf Hd Av

/-- The registered invariant of the set flag, used at the full domain: a load reads `1`. -/
theorem load_set_flag [FullDomain GF] (l : Loc) (i : ThreadId) (C : List ECtxItem)
    (G : OblIds) :
    alwaysI valueN iprop(l ↦ some v1) ∗ threadExpr i C hl(!#l) ∗ thCarriers i G ∗
      Obl.fuels G ((1 : Nat) : Measure) ⊢
      lWP hl(!#l) @ i {{ fun v => iprop(⌜v = v1⌝ ∗ threadExpr i C hl(&v)) }} := by
  iintro ⟨#Av, HT, HG, HF⟩
  iinv Av with Hl
  iapply lwp_load l (DFrac.own 1) v1 $$ [HT HG HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HG HF
  iintro ⟨HT, -, Hl⟩
  imodintro
  iframe Hl HT
  ipureintro
  rfl

omit [InvDomain GF] in
/-- Its guarantee: the flag is `1` from the registration on. -/
theorem guar_set_flag (l : Loc) :
    ⊢@{IProp GF} alwaysI (Expr := Exp) (State := State) valueN iprop(l ↦ some v1) ⊨ₜ
      □ₜ pointsToSpec l v1 :=
  GuarOf.guar_of

/--
info: 'LantanaTest.LwpCutReg.set_task' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms set_task

/--
info: 'LantanaTest.LwpCutReg.set_task_run' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms set_task_run

/--
info: 'LantanaTest.LwpCutReg.init_set_task' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms init_set_task

/--
info: 'LantanaTest.LwpCutReg.load_set_flag' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms load_set_flag

end LantanaTest.LwpCutReg

end

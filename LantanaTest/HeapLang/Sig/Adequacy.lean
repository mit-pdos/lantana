/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Adequacy
public import LantanaTest.HeapLang.Sig.Temporal
public import LantanaTest.HeapLang.Sig.Claims

/-! # Tests of adequacy at a signature

* The flag: from the initial heap that holds the flag at `0`, the premise of the main thread
  allocates the flag's obligation and invariant and gives its guarantee; the main thread sets
  the flag. Closed at `heapSig`: the temporal property, safety, and both on the same runs, each
  in the shape of a statement about the runs of the program, with its axioms.
* A fair choice: at a signature with one fair choice, of the main thread, the flag's premise
  stands as it is, and the count of the choice, from the initial resources, pays a
  `chooseNat`.
* The stored callback of the claims test: its judgment at what is known closes by the safety
  form for one main thread at `heapSig`.
* The boundary: at the knowledge that holds every claim, generated but not what is known, a
  stuck expression has a judgment with the postcondition `False`. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Sig.Adequacy
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.Formula Lantana.HeapLang Lantana.HeapLangNotation
open LantanaTest.HeapLang.Sig.Temporal (set flagTk isFlag flagTrSpec guar_isFlag isFlag_init
  set_spec)
open Ordinals (Ordinal)
open scoped Lantana.TrProp

/-! ## The flag -/

section Flag
variable {S : Sig}

/-- The location of the flag. -/
abbrev flagLoc : Loc := ⟨0⟩

/-- The initial state: the flag is `0`. -/
abbrev σ0 : State := ⟨Iris.Std.insert (M := HeapF) ∅ flagLoc (some hl_val(#0))⟩

/-- The main thread: it sets the flag. -/
abbrev setMain : Exp := hl(v(&set) #flagLoc)

/-- The initial pool: the main thread alone. -/
abbrev tp0 : ThreadPool Exp := [setMain]

/-- The premise of the main thread: the flag's obligation and invariant are allocated from the
initial heap, the flag guarantees its trace property, and the main thread sets the flag and
returns `()`. -/
theorem setMain_pre :
    threadExpr 0 [] setMain ⊢ Th.active 0 -∗ Par.kids (.thread 0) ∅ -∗ Th.carriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
      S.mupd ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : S.iProp), S.guar s P (flagTrSpec flagLoc) ∗ P ∗
        (P -∗ S.mupd ⊤ ⊤
          (S.lwp 0 ⊤ setMain (lwp.liftTerm 0 fun _ v => iprop(⌜v = hl_val(#())⌝))))) := by
  obtain ⟨μ, hset⟩ := set_spec (S := S)
  iintro HT HA HK HB - Hh
  icases (BigSepM.bigSepM_insert (Iris.Std.LawfulPartialMap.get?_empty _)).1 $$ Hh with ⟨Hl, -⟩
  imod isFlag_init S.known ⊤ flagLoc (.thread 0) ∅ ∅ 0 μ $$ [] Hl HK HB with
    ⟨%k, -, HK, HB, Hkk, Fk, Htk, #Hflag⟩
  · iapply Par.le_thread
  imodintro
  iexists 2, isFlag flagLoc k 0
  isplitr
  · iapply guar_isFlag
  isplitr
  · iexact Hflag
  iintro -
  imodintro
  iapply Sig.glwp_mupd
  rw [OblIds.insert_empty]
  iapply hset S.known 0 flagLoc {k} (.thread 0) {k} k 0 [] $$ [HT HB Fk HK Hkk Htk]
  · iframe HT HB HK Hkk Htk Hflag
    isplitl [Fk]
    · iapply (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g 0 μ)).2
      iexact Fk
    ipureintro
    exact OblIds.mem_insert.2 (.inl rfl)
  iintro HT HB HK -
  rw [OblIds.erase_singleton]
  imod Th.terminate ⊤ 0 $$ HA HK with HD
  imodintro
  isplitl [HD]
  · iexact HD
  ipureintro
  rfl

/-- The flag at `heapSig`: every fair run from the main thread at the initial state satisfies the
flag's trace property. -/
theorem setMain_temporal (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    flagTrSpec flagLoc τ :=
  Sig.plwp_adequacy_temporal_main (S := heapSig) setMain_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

/-- The flag at `heapSig`: the trace property and safety on the same runs. -/
theorem setMain_temporal_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    flagTrSpec flagLoc τ ∧ safetyIris 0 (fun _ v => v = hl_val(#())) τ :=
  Sig.plwp_adequacy_temporal_safety_main (S := heapSig) _ setMain_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

/-- The flag at `heapSig`: on every fair run from the main thread at the initial state, no
thread is ever stuck, and the main thread, once terminated, has returned `()`. -/
theorem setMain_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = hl_val(#())) τ :=
  (setMain_temporal_safety τ hbeh hfair hpos hinit).2

end Flag

/--
info: 'LantanaTest.HeapLang.Sig.Adequacy.setMain_temporal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms setMain_temporal

/--
info: 'LantanaTest.HeapLang.Sig.Adequacy.setMain_safety' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms setMain_safety

/--
info: 'LantanaTest.HeapLang.Sig.Adequacy.setMain_temporal_safety' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms setMain_temporal_safety

/-! ## A fair choice -/

section Choice

/-- One fair choice, of the main thread, granted when it returns `0`. -/
local instance unitChoice : FairChoices Unit := ⟨fun _ => ⟨0, (· = 0)⟩⟩

/-- The signature with the one fair choice. -/
abbrev choiceSig : Sig := heapSig (Idx := Unit)

/-- The initial state: the empty heap. -/
abbrev σEmpty : State := ⟨∅⟩

/-- The flag's premise, at the signature with one fair choice: every fair run from the main thread
at the initial state, on which the fair choice is strongly fair, satisfies the flag's trace
property. -/
theorem setMain_temporal_choice (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hchoice : (FairChoices.choice ()).action.strongFair (τ.map EventCfg.cfg))
    (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    flagTrSpec flagLoc τ :=
  Sig.plwp_adequacy_temporal_main (S := choiceSig) setMain_pre
    ⟨hbeh, hfair, FairChoices.hold_iff_strongFair.2 fun _ => hchoice, hpos, hinit⟩

/-- The premise of a main thread that runs `chooseNat`: the count of the fair choice, from the
counts of the initial resources, pays the step. -/
theorem chooseMain_pre :
    threadExpr 0 [] hl(chooseNat()) ⊢ Th.active 0 -∗ Par.kids (.thread 0) ∅ -∗ Th.carriers 0 ∅ -∗
      Fair.counts (fun _ : choiceSig.Idx => some 0) -∗ choiceSig.heapPointsTo σEmpty -∗
      choiceSig.mupd ⊤ ⊤ (choiceSig.lwp 0 ⊤ hl(chooseNat())
        (lwp.liftTerm 0 fun _ v => iprop(⌜∃ n : Nat, v = hl_val(#(n : Int))⌝))) := by
  iintro HT HA HK HB Hc -
  ihave Hc := (Fair.counts_const () 0).1 $$ Hc
  ihave Hpre := stepPre_nil 0 ∅ $$ HB
  imodintro
  iapply Sig.glwp_mupd
  iapply glwp_chooseNat_count (f := ()) (e := 0) rfl (fun _ _ => rfl) $$ [HT Hpre Hc]
  · iframe HT Hc
    iapply Hpre
    iapply Obl.fuels_empty
  iintro %n ⟨HT, -, -⟩
  imod Th.terminate ⊤ 0 $$ HA HK with HD
  imodintro
  isplitl [HD]
  · iexact HD
  ipureintro
  exact ⟨n, rfl⟩

/-- At the signature with one fair choice: on every fair run from the main thread that runs
`chooseNat`, on which the fair choice is strongly fair, no thread is ever stuck, and the main
thread, once terminated, has returned a natural number. -/
theorem chooseMain_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hchoice : (FairChoices.choice ()).action.strongFair (τ.map EventCfg.cfg))
    (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = ([hl(chooseNat())], σEmpty)) :
    safetyIris 0 (fun _ v => ∃ n : Nat, v = hl_val(#(n : Int))) τ :=
  Sig.plwp_adequacy_safety_main (S := choiceSig) _ chooseMain_pre
    ⟨hbeh, hfair, FairChoices.hold_iff_strongFair.2 fun _ => hchoice, hpos, hinit⟩

end Choice

/-! ## A stored callback -/

open LantanaTest.HeapLang.Sig.Claims (main main_spec)

/-- The program of the claims test, which stores a task in a cell and calls it, at `heapSig`: on
every fair run from it at the empty heap, no thread is ever stuck, and once terminated it has
returned `()`. Its judgment at what is known closes by the safety form for one main thread. -/
theorem callback_safety (k : Int) (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = ([main k], σEmpty)) :
    safetyIris 0 (fun _ v => v = hl_val(#())) τ := by
  refine Sig.plwp_adequacy_safety_main (S := heapSig) _ ?_
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩
  iintro HT HA HK HB - -
  ihave H := main_spec (S := heapSig) k 0 [] ∅ $$ [HT HB]
  · iframe HT HB
    iapply Obl.fuels_empty
  imodintro
  iapply Sig.glwp_mupd
  iapply Sig.glwp_wand $$ H
  iintro %v ⟨%hv, -, -⟩
  imod Th.terminate ⊤ 0 $$ HA HK with HD
  imodintro
  isplitl [HD]
  · iexact HD
  ipureintro
  exact hv

/--
info: 'LantanaTest.HeapLang.Sig.Adequacy.callback_safety' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms callback_safety

/-! ## The boundary: a knowledge that is merely generated -/

section Boundary
variable {S : Sig}

/-- The knowledge that holds every claim is generated. -/
example : S.Generated fun _ => iprop(True) :=
  ⟨S.theory.generated_true⟩

/-- An application of a number: no step reduces it. -/
abbrev stuck : Exp := hl(#0 #0)

/-- At the knowledge that holds every claim, generated but not what is known, the stuck
expression has a judgment with the postcondition `False`: the claim that runs it with that
postcondition is held, and a knowledge runs the claims it holds. So no adequacy holds at a
knowledge that is merely generated; the adequacy theorems are at what is known. -/
theorem lwpAt_true_stuck (i : ThreadId) :
    ⊢ S.lwpAt (fun _ => iprop(True)) i ⊤ stuck fun _ => iprop(False) := by
  iapply glwp_run_triple (L := S.level) (J' := S.callsAt fun _ => iprop(True))
    (p := fun _ => code(True)) (q := fun _ _ => code(False)) LCallSpec.le_union_left
    (fun _ h => h) rfl
  isplitr
  · iapply true_intro
  isplitr
  · iapply true_intro
  iintro %v H
  iexact H

end Boundary

end LantanaTest.HeapLang.Sig.Adequacy

end

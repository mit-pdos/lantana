/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Left for the lane of HeapLang's tactics: every example here steps by the tactics `lwp_step`,
-- `lwp_pure`, `lwp_pures`, `lwp_bind`, `lwp_expr_simp`; the loops also take `lwp_coind`, whose
-- successor is the tactic `lwp_cofix`. The hypotheses of the judgments are checked by
-- `guard_lwp`, `guard_lwp_plain` and `guard_lwp_hyps` of the old
-- `LantanaTest/ProgramLogic/Coind.lean` (the import below), whose rest is
-- `LantanaTest/ProofMode/CofixLifting.lean`: there `guard_glwp_hyps h` checks that every `glwp`
-- is at `h h` (`guard_lwp_plain` -> `guard_glwp_hyps ⊥`); `guard_lwp` has no successor yet.
-- The laws they apply are `Lantana/HeapLang/PrimitiveLaws.lean` (`lwp_load` -> `glwp_load`,
-- `lwp_fork` -> `glwp_fork`, `lwp_pure_step` -> `glwp_pure_step`; `stepPre_nil` ->
-- `Wit.layers_empty`).
module

public import Lantana.HeapLang
public import Lantana.Trace.TemporalFormula
public import LantanaTest.ProgramLogic.Coind

/-! # Tests of HeapLang's laws and step tactics at coinduction hypotheses

On a plain goal every step tactic and law leaves plain judgments (`guard_lwp_plain`); at
`lWP⟨r, g⟩` a step leaves `lWP⟨g, g⟩` (`guard_lwp_hyps`). Two loops, by the tactic `lwp_coind`
and by the lemma: a thread that regenerates its fuel by an assumed rule (the loop of the example
`NonstrictMove`), and a reader that spins on an invariant with an empty bill.
See `docs/program-logic.md`, §5. -/

namespace LantanaTest.HeapLang.Loops

open Iris Iris.BI Iris.ProofMode Lantana Lantana.HeapLang
open NoStepIndex (HasRank)
open Iris.ProgramLogic (EctxLanguage fill)

section Plain

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TemporalInterp Exp State Empty GF] [FairChoices Idx]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {C : List ECtxItem} {G R : OblIds}

/-! ## A plain goal stays plain -/

/-- `lwp_step`, `lwp_bind` and a heap law. -/
example (l : Loc) (v : Val) (Φ : Val → IProp GF) :
    threadExpr i C hl(v(λ x, !x + #1) #l) ∗ thCarriers i G ∗ Obl.fuels G 2 ∗ l ↦ some v ∗
      (threadExpr i C hl(&v + #1) -∗ lWP hl(&v + #1) @ s; i; E {{ Φ }})
      ⊢ lWP hl(v(λ x, !x + #1) #l) @ s; i; E {{ Φ }} := by
  iintro ⟨HT, HG, HF, Hl, H⟩
  lwp_step
  guard_lwp_plain
  lwp_expr_simp
  lwp_bind hl(!#l)
  guard_lwp_plain
  iapply lwp_load l (DFrac.own 1) v $$ [HT HG HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HG HF
  guard_lwp_plain
  iintro ⟨HT, -, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  iapply H $$ HT

/-- `lwp_pures` and `lwp_pure`. -/
example (Φ : Val → IProp GF) :
    threadExpr i C hl(v(λ x, if x = #1 then #4 else x + #1) #2) ∗ thCarriers i G ∗
      Obl.fuels G 5 ∗ (threadExpr i C hl(#3) -∗ Φ hl_val(#3)) ⊢
      lWP hl(v(λ x, if x = #1 then #4 else x + #1) #2) @ s; i; E {{ Φ }} := by
  iintro ⟨HT, HG, HF, H⟩
  lwp_pures
  guard_lwp_plain
  iapply lwp_value'
  iapply H $$ HT

example (Φ : Val → IProp GF) :
    threadExpr i C hl((if #true then #1 else #2) + #3) ∗ thCarriers i G ∗
      Obl.fuels G ((1 + 2 : Nat) : Measure) ∗
      (threadExpr i C hl(#1 + #3) -∗ thCarriers i G -∗ Obl.fuels G ((2 : Nat) : Measure) -∗
        |={E}=>m lWP hl(#1 + #3) @ s; i; E {{ Φ }})
      ⊢ lWP hl((if #true then #1 else #2) + #3) @ s; i; E {{ Φ }} := by
  iintro ⟨HT, HG, HF, H⟩
  lwp_pure
  guard_lwp_plain
  iexists G, 2, ∅
  isplitl [HG HF]
  · iframe
    iapply Wit.layers_empty
  iintro HG HF - HT
  iapply H $$ HT HG HF

/-- `lwp_pure_step` leaves a plain reduct. -/
example (Φ : Val → IProp GF) :
    threadExpr i C hl(if #true then #1 else #2) ∗ thCarriers i G ∗
      Obl.fuels G ((1 : Nat) : Measure) ∗ Wit.layers R ∗
      (threadExpr i C hl(#1) -∗ thCarriers i G -∗ Wit.creds R -∗
        |={E}=>m lWP hl(#1) @ s; i; E {{ Φ }})
      ⊢ lWP hl(if #true then #1 else #2) @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_pure_step 1 _ _ _ Φ trivial (by omega)
  guard_lwp_plain
  iexact H

/-- `lwp_fork` asks for a plain judgment of the forked thread. -/
example (K : OblIds) (P : IProp GF) (e : Exp) (hK : K ⊆ G) (Φ : Val → IProp GF) :
    threadExpr i C (.fork e) ∗ stepPre i G R ∗ thKids i G ∗ Obl.fuels K 1 ∗ P ∗
      (threadExpr i C (.val (.lit .unit)) ∗ stepPost i (G \ K) R ∗ thKids i (G \ K) -∗
        Φ (Val.lit .unit)) ∗
      (∀ j : ThreadId, □ ∀ Ψ,
        threadExpr j [] e ∗ thActive j ∗ thKids j K ∗ thCarriers j K ∗ P -∗
        (∀ v, lwp.liftTerm j (fun _ _ => iprop(True)) v -∗ Ψ v) -∗
        lWP e @ s; j; ⊤ {{ Ψ }})
      ⊢ lWP (Exp.fork e) @ s; i; E {{ Φ }} := by
  iintro ⟨HT, Hpre, HK, HF, HP, HΦ, #Hfork⟩
  iapply lwp_fork K P e hK $$ [] [HT Hpre HK HF HP]
  · guard_lwp_plain
    iexact Hfork
  · iframe
  · iexact HΦ

/-! ## At hypotheses a step makes the guarded hypothesis current -/

variable {r g : lwp.Hyp Exp Val GF}

example (l : Loc) (v : Val) (Φ : Val → IProp GF) :
    threadExpr i C hl(v(λ x, !x + #1) #l) ∗ thCarriers i G ∗ Obl.fuels G 2 ∗ l ↦ some v ∗
      (threadExpr i C hl(&v + #1) -∗ lWP⟨g, g⟩ hl(&v + #1) @ s; i; E {{ Φ }})
      ⊢ lWP⟨r, g⟩ hl(v(λ x, !x + #1) #l) @ s; i; E {{ Φ }} := by
  iintro ⟨HT, HG, HF, Hl, H⟩
  guard_lwp lWP⟨r, g⟩ hl(v(λ x, !x + #1) #l) @ s; i; E {{ Φ }}
  lwp_step
  guard_lwp_hyps g
  lwp_expr_simp
  lwp_bind hl(!#l)
  guard_lwp_hyps g
  iapply lwp_load l (DFrac.own 1) v $$ [HT HG HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HG HF
  iintro ⟨HT, -, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  iapply H $$ HT

example (Φ : Val → IProp GF) :
    threadExpr i C hl(v(λ x, if x = #1 then #4 else x + #1) #2) ∗ thCarriers i G ∗
      Obl.fuels G 5 ∗ (threadExpr i C hl(#3) -∗ Φ hl_val(#3)) ⊢
      lWP⟨r, g⟩ hl(v(λ x, if x = #1 then #4 else x + #1) #2) @ s; i; E {{ Φ }} := by
  iintro ⟨HT, HG, HF, H⟩
  lwp_pures
  guard_lwp_hyps g
  iapply lwp_value'
  iapply H $$ HT

/-- A plain specification of the user, a texan triple, applies at hypotheses. -/
example (l : Loc) (v : Val) (Q : IProp GF) (Φ : Val → IProp GF)
    (hspec : ⊢ l{{{ threadExpr i C hl(!#l) ∗ stepPre i G R ∗ l ↦ some v }}}
        hl(!#l) @ s ; i ; E
      l{{{ RET v; Q }}}) :
    threadExpr i C hl(!#l) ∗ stepPre i G R ∗ l ↦ some v ∗ (Q -∗ Φ v) ⊢
      lWP⟨r, g⟩ hl(!#l) @ s; i; E {{ Φ }} := by
  iintro ⟨HT, Hpre, Hl, HΦ⟩
  iapply hspec $$ [HT Hpre Hl]
  · iframe
  · iexact HΦ

end Plain

/-! ## Loops -/

section Loops

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

/-- The non-strict move of the example `NonstrictMove` (unsound there; assumed here). -/
class OblMoveNonstrict (GF : WorldSig) {Idx : Type} [InvGS GF] [ModelGS Idx GF]
    [HeapGS GF]
    [FairChoices Idx] : Prop where
  move_le (E : CoPset) (p₁ : Parent) (q : OblId) (K₁ K₂ : OblIds) (k : OblId) (ℓ ℓq : Layer) :
    k ∈ K₁ → ℓq ≤ ℓ →
    (Wit.layer q ℓq : IProp GF) ⊢ Par.kids p₁ K₁ -∗ oblKids q K₂ -∗ Obl.fuel k ℓ 1 -∗
      |={E}=>m ⌜k ∉ K₂⌝ ∗ Par.kids p₁ (K₁.erase k) ∗ oblKids q (K₂.insert k)

/-- A loop that calls itself forever. -/
def loop : Val := hl_val(rec loop _ := loop #())

/-- The loop of `NonstrictMove`: each iteration moves the thread's obligation below a fresh one,
paying its last unit of fuel, and pays the step with the fresh one. -/
theorem loop_spec [OblMoveNonstrict GF] (i : ThreadId) (r : OblId) (C : List ECtxItem)
    (Φ : Val → IProp GF) :
    threadExpr i C hl(v(&loop) #()) ⊢ thKids i {r} -∗ thCarriers i {r} -∗ Obl.fuel r 0 1 -∗
      lWP hl(v(&loop) #()) @ i {{ Φ }} := by
  iintro HT HK HG Hr
  lwp_coind as IH generalizing %r
  imod Obl.new ⊤ (.thread i) {r} {r} 0 (1 + 1) $$ [] HK HG with
    ⟨%r', %hr', HK, HG, Kr', -, Fr', #Wr'⟩
  · iapply Par.le_thread
  imod OblMoveNonstrict.move_le ⊤ (.thread i) r' (({r} : OblIds).insert r') ∅ r 0 0
    (by simp) (Ordinals.Ordinal.le_refl _) $$ Wr' HK Kr' Hr with ⟨-, HK, -⟩
  imod Th.carriers_resync ⊤ i _ _ $$ HG HK with ⟨HG, HK⟩
  have hr : ∀ z, z ∈ (({r} : OblIds).insert r').erase r ↔ z ∈ ({r'} : OblIds) := by
    intro z
    simp at hr' ⊢
    grind
  ihave HG := Th.carriers_congr hr $$ HG
  ihave HK := Par.kids_congr hr $$ HK
  icases (Obl.fuel_add r' 0 1 1).mp $$ Fr' with ⟨HF, Fr'⟩
  ihave HF := Obl.fuels_init {r'} 1 0 $$ [HF]
  · iapply BigSepS.bigSepS_singleton.mpr
    iexact HF
  unfold loop
  lwp_step HT HG HF
  guard_lwp_hyps g
  lwp_expr_simp
  iapply IH $$ %r' HT HK HG Fr'

/-- `loop_spec` by the lemma `lwp_coind`. -/
theorem loop_spec_by_lemma [OblMoveNonstrict GF] (i : ThreadId) (r : OblId) (C : List ECtxItem)
    (Φ : Val → IProp GF) :
    threadExpr i C hl(v(&loop) #()) ⊢ thKids i {r} -∗ thCarriers i {r} -∗ Obl.fuel r 0 1 -∗
      lWP hl(v(&loop) #()) @ i {{ Φ }} := by
  iintro HT HK HG Hr
  iapply (lwp_coind (i := fun _ => i) (E := fun _ => ⊤) (e := fun _ => hl(v(&loop) #()))
    (Φ := fun _ => Φ)
    (I := fun r => iprop(threadExpr i C hl(v(&loop) #()) ∗ thKids i {r} ∗ thCarriers i {r} ∗
      Obl.fuel r 0 1))) $$ [] %r [HT HK HG Hr]
  · iintro !> %g - #CIH %r ⟨HT, HK, HG, Hr⟩
    imod Obl.new ⊤ (.thread i) {r} {r} 0 (1 + 1) $$ [] HK HG with
      ⟨%r', %hr', HK, HG, Kr', -, Fr', #Wr'⟩
    · iapply Par.le_thread
    imod OblMoveNonstrict.move_le ⊤ (.thread i) r' (({r} : OblIds).insert r') ∅ r 0 0
      (by simp) (Ordinals.Ordinal.le_refl _) $$ Wr' HK Kr' Hr with ⟨-, HK, -⟩
    imod Th.carriers_resync ⊤ i _ _ $$ HG HK with ⟨HG, HK⟩
    have hr : ∀ z, z ∈ (({r} : OblIds).insert r').erase r ↔ z ∈ ({r'} : OblIds) := by
      intro z
      simp at hr' ⊢
      grind
    ihave HG := Th.carriers_congr hr $$ HG
    ihave HK := Par.kids_congr hr $$ HK
    icases (Obl.fuel_add r' 0 1 1).mp $$ Fr' with ⟨HF, Fr'⟩
    ihave HF := Obl.fuels_init {r'} 1 0 $$ [HF]
    · iapply BigSepS.bigSepS_singleton.mpr
      iexact HF
    unfold loop
    lwp_step HT HG HF
    guard_lwp_hyps g
    lwp_expr_simp
    iapply lwp_base
    iapply CIH $$ %r'
    iframe
  · iframe

/-- A reader that spins while the location holds `0`. -/
def spin : Val := hl_val(rec spin x := if !x = #0 then spin x else #())

/-- A reader that spins forever on a location that an invariant keeps at `0`; its bill is
empty, so the fuel of each step is regenerated from nothing. -/
theorem spin_spec (N : Namespace) (i : ThreadId) (l : Loc) (C : List ECtxItem)
    (Φ : Val → IProp GF) :
    inv N (l ↦ some hl_val(#0)) ⊢ threadExpr i C hl(v(&spin) #l) -∗ thCarriers i ∅ -∗
      lWP hl(v(&spin) #l) @ i {{ Φ }} := by
  iintro #Hinv HT HG
  lwp_coind as IH
  ihave HF : Obl.fuels ∅ 4 $$ []
  · iapply Obl.fuels_empty
  unfold spin
  lwp_step
  lwp_expr_simp
  lwp_bind hl(!#l)
  iinv Hinv with Hl
  iapply lwp_load l (DFrac.own 1) hl_val(#0) $$ [HT HG Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HG
    iapply Obl.fuels_empty
  iintro ⟨HT, ⟨HG, -⟩, Hl⟩
  imodintro
  iframe Hl
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step
  lwp_step
  guard_lwp_hyps g
  iapply IH $$ HT HG

/-- `spin_spec` by the lemma `lwp_coind`. -/
theorem spin_spec_by_lemma (N : Namespace) (i : ThreadId) (l : Loc)
    (C : List ECtxItem) (Φ : Val → IProp GF) :
    inv N (l ↦ some hl_val(#0)) ⊢ threadExpr i C hl(v(&spin) #l) -∗ thCarriers i ∅ -∗
      lWP hl(v(&spin) #l) @ i {{ Φ }} := by
  iintro #Hinv HT HG
  iapply (lwp_coind (i := fun _ => i) (E := fun _ => ⊤) (e := fun _ => hl(v(&spin) #l))
    (Φ := fun _ => Φ)
    (I := fun (_ : Unit) => iprop(threadExpr i C hl(v(&spin) #l) ∗ thCarriers i ∅)))
    $$ [] %() [HT HG]
  · iintro !> %g - #CIH %_ ⟨HT, HG⟩
    ihave HF : Obl.fuels ∅ 4 $$ []
    · iapply Obl.fuels_empty
    unfold spin
    lwp_step
    guard_lwp_hyps g
    lwp_expr_simp
    lwp_bind hl(!#l)
    guard_lwp_hyps g
    iinv Hinv with Hl
    iapply lwp_load l (DFrac.own 1) hl_val(#0) $$ [HT HG Hl]
    · iframe HT Hl
      iapply stepPre_nil $$ HG
      iapply Obl.fuels_empty
    iintro ⟨HT, ⟨HG, -⟩, Hl⟩
    imodintro
    iframe Hl
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    guard_lwp_hyps g
    lwp_step
    lwp_step
    guard_lwp_hyps g
    iapply lwp_base
    iapply CIH $$ %()
    iframe
  · iframe

end Loops

end LantanaTest.HeapLang.Loops

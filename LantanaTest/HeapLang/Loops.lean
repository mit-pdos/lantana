/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.TacticsHeap
public import LantanaTest.ProofMode.CofixLifting
public import NoStepIndex.ProofMode.Invariants

/-! # Tests of HeapLang's laws and step tactics at coinduction hypotheses

On a plain goal every step tactic and law leaves plain judgments (`guard_glwp_hyps ⊥`); at
`glwp β d J r g` a step leaves `glwp β d J g g` (`guard_glwp_hyps g`). Two loops, by the tactic
`lwp_cofix` and by the lemma `glwp_cofix_map`: a thread that regenerates its fuel by an assumed
rule (the loop of the limit `LantanaTest.Limits.NonstrictMove`), and a reader that spins on an
invariant with an empty bill. At any base with the heap, the thread map and the cells of the model
and of the trace layer. -/

@[expose] public section

namespace LantanaTest.HeapLang.Loops

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model Lantana.HeapLang
open Lantana.HeapLangNotation
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [HeapLangIn B]
  [ThreadMapIn B] [TraceIn Exp State Empty B] {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type}
  [ModelIn Idx B] [FairChoices Idx]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Exp Val}

section Plain

variable {i : ThreadId} {E : NSet Name} {C : List ECtxItem} {D R : OblIds}

/-! ## A plain goal stays plain -/

/-- `lwp_pure`, `lwp_bind` and a heap law. -/
example (l : Loc) (v : Val) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(λ x, !x + #1) #l) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗ l ↦ v ∗
      (threadExpr i C hl(&(Exp.ofVal v) + #1) -∗ plwp β d J ⊥ i E hl(&(Exp.ofVal v) + #1) Φ)
      ⊢ plwp β d J ⊥ i E hl(v(λ x, !x + #1) #l) Φ := by
  iintro ⟨HT, HD, HF, Hl, H⟩
  lwp_pure
  guard_glwp_hyps ⊥
  lwp_bind hl(!#l)
  guard_glwp_hyps ⊥
  iapply glwp_load l (DFrac.own 1) v $$ [HT HD HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HD HF
  guard_glwp_hyps ⊥
  iintro ⟨HT, -, -⟩
  lwp_expr_simp
  iapply H $$ HT

/-- `lwp_pures` and `tac_lwp_pure`. -/
example (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(λ x, if x = #1 then #4 else x + #1) #2) ∗ thCarriers i D ∗
      Obl.fuels D 5 ∗ (threadExpr i C hl(#3) -∗ Φ hl_val(#3)) ⊢
      plwp β d J ⊥ i E hl(v(λ x, if x = #1 then #4 else x + #1) #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures
  guard_glwp_hyps ⊥
  iapply glwp_value
  iapply H $$ HT

example (Φ : Val → iProp B GF) :
    threadExpr i C hl((if #true then #1 else #2) + #3) ∗ thCarriers i D ∗
      Obl.fuels D ((1 + 2 : Nat) : Measure) ∗
      (threadExpr i C hl(#1 + #3) -∗ thCarriers i D -∗ Obl.fuels D ((2 : Nat) : Measure) -∗
        mupd β d E E (plwp β d J ⊥ i E hl(#1 + #3) Φ))
      ⊢ plwp β d J ⊥ i E hl((if #true then #1 else #2) + #3) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  iapply tac_lwp_pure trivial Nat.one_pos $$ HT
  guard_glwp_hyps ⊥
  iexists D, 2, ∅
  isplitl [HD HF]
  · iframe
    iapply Wit.layers_empty
  iintro HD HF - HT
  iapply H $$ HT HD HF

/-- `glwp_pure_step` leaves a plain reduct. -/
example (Φ : Val → iProp B GF) :
    threadExpr i C hl(if #true then #1 else #2) ∗ thCarriers i D ∗
      Obl.fuels D ((1 : Nat) : Measure) ∗ Wit.layers R ∗
      (threadExpr i C hl(#1) -∗ thCarriers i D -∗ Wit.creds R -∗
        mupd β d E E (plwp β d J ⊥ i E hl(#1) Φ))
      ⊢ plwp β d J ⊥ i E hl(if #true then #1 else #2) Φ := by
  iintro H
  iapply glwp_pure_step 1 (by omega) trivial
  guard_glwp_hyps ⊥
  iexact H

/-- `glwp_fork` asks for a plain judgment of the forked thread. -/
example (K : OblIds) (P : iProp B GF) (e : Exp) (hK : K ⊆ D) (Φ : Val → iProp B GF) :
    threadExpr i C (.fork e) ∗ stepPre i D R ∗ thKids i D ∗ Obl.fuels K 1 ∗ P ∗
      (threadExpr i C hl(#()) ∗ stepPost i (D \ K) R ∗ thKids i (D \ K) -∗ Φ hl_val(#())) ∗
      (□ ∀ j : ThreadId, threadExpr j [] e ∗ thActive j ∗ thKids j K ∗ thCarriers j K ∗ P -∗
        plwp β d J ⊥ j ⊤ e (lwp.liftTerm j fun _ _ => iprop(True)))
      ⊢ plwp β d J ⊥ i E (.fork e) Φ := by
  iintro ⟨HT, Hpre, HK, HF, HP, HΦ, #Hfork⟩
  iapply glwp_fork K P e hK $$ [] [HT Hpre HK HF HP]
  · guard_glwp_hyps ⊥
    iexact Hfork
  · iframe
  · iexact HΦ

/-! ## At hypotheses a step makes the guarded hypothesis current -/

variable {r g : LConf B GF Exp Val → iProp B GF}

example (l : Loc) (v : Val) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(λ x, !x + #1) #l) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗ l ↦ v ∗
      (threadExpr i C hl(&(Exp.ofVal v) + #1) -∗ glwp β d J g g i E hl(&(Exp.ofVal v) + #1) Φ)
      ⊢ glwp β d J r g i E hl(v(λ x, !x + #1) #l) Φ := by
  iintro ⟨HT, HD, HF, Hl, H⟩
  lwp_pure
  guard_glwp_hyps g
  lwp_bind hl(!#l)
  guard_glwp_hyps g
  iapply glwp_load l (DFrac.own 1) v $$ [HT HD HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HD HF
  iintro ⟨HT, -, -⟩
  lwp_expr_simp
  iapply H $$ HT

example (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(λ x, if x = #1 then #4 else x + #1) #2) ∗ thCarriers i D ∗
      Obl.fuels D 5 ∗ (threadExpr i C hl(#3) -∗ Φ hl_val(#3)) ⊢
      glwp β d J r g i E hl(v(λ x, if x = #1 then #4 else x + #1) #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures
  guard_glwp_hyps g
  iapply glwp_value
  iapply H $$ HT

/-- A plain specification of the user applies at hypotheses. -/
example (l : Loc) (v : Val) (Q : iProp B GF) (Φ : Val → iProp B GF)
    (hspec : ∀ Ψ : Val → iProp B GF, threadExpr i C hl(!#l) ∗ stepPre i D R ∗ l ↦ v ⊢
      (Q -∗ Ψ v) -∗ plwp β d J ⊥ i E hl(!#l) Ψ) :
    threadExpr i C hl(!#l) ∗ stepPre i D R ∗ l ↦ v ∗ (Q -∗ Φ v) ⊢
      glwp β d J r g i E hl(!#l) Φ := by
  iintro ⟨HT, Hpre, Hl, HΦ⟩
  lwp_apply hspec $$ [HT Hpre Hl] HΦ
  iframe

end Plain

/-! ## Loops -/

section Loops

/-- The non-strict move of the limit `LantanaTest.Limits.NonstrictMove`, at the general layer
(unsound there; assumed here). -/
def OblMoveNonstrict (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF) :
    Prop :=
  ∀ (E : NSet Name) (p₁ : Parent) (q : OblId) (K₁ K₂ : OblIds) (k : OblId) (ℓ ℓq : Layer),
    k ∈ K₁ → ℓq ≤ ℓ →
    (Wit.layer q ℓq : iProp B GF) ⊢ Par.kids p₁ K₁ -∗ oblKids q K₂ -∗ Obl.fuel k ℓ 1 -∗
      mupd (Expr := Exp) (State := State) (Event := Empty) β d E E
        iprop(⌜k ∉ K₂⌝ ∗ Par.kids p₁ (K₁.erase k) ∗ oblKids q (K₂.insert k))

/-- A loop that calls itself forever. -/
def loop : Val := hl_val(rec loop _ := loop #())

/-- The loop of the limit `NonstrictMove`: each iteration moves the thread's obligation below a
fresh one, paying its last unit of fuel, and pays the step with the fresh one. -/
theorem loop_spec (hmove : OblMoveNonstrict β d) (i : ThreadId) (r : OblId) (C : List ECtxItem)
    (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(&loop) #()) ⊢ thKids i {r} -∗ thCarriers i {r} -∗ Obl.fuel r 0 1 -∗
      plwp β d J ⊥ i ⊤ hl(v(&loop) #()) Φ := by
  iintro HT HK HD Hr
  lwp_cofix as IH generalizing %r
  imod Obl.new ⊤ (.thread i) {r} {r} 0 (1 + 1) $$ [] HK HD with
    ⟨%r', %hr', HK, HD, Kr', -, Fr', #Wr'⟩
  · iapply Par.le_thread
  imod hmove ⊤ (.thread i) r' (({r} : OblIds).insert r') ∅ r 0 0
    (by simp) (Ordinals.Ordinal.le_refl _) $$ Wr' HK Kr' Hr with ⟨-, HK, -⟩
  imod Th.carriers_resync ⊤ i _ _ $$ HD HK with ⟨HD, HK⟩
  have hr : ∀ z, z ∈ (({r} : OblIds).insert r').erase r ↔ z ∈ ({r'} : OblIds) := by
    intro z
    simp at hr' ⊢
    grind
  ihave HD := Th.carriers_congr hr $$ HD
  ihave HK := Par.kids_congr hr $$ HK
  icases (Obl.fuel_add r' 0 1 1).mp $$ Fr' with ⟨HF, Fr'⟩
  ihave HF := Obl.fuels_init {r'} 1 0 $$ [HF]
  · iapply BigSepS.bigSepS_singleton.mpr
    iexact HF
  unfold loop
  lwp_pure HT HD HF
  guard_glwp_hyps g'
  iapply IH $$ %r' HT HK HD Fr'

/-- `loop_spec` by the lemma `glwp_cofix_map`. -/
theorem loop_spec_by_lemma (hmove : OblMoveNonstrict β d) (i : ThreadId) (r : OblId)
    (C : List ECtxItem) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(&loop) #()) ⊢ thKids i {r} -∗ thCarriers i {r} -∗ Obl.fuel r 0 1 -∗
      plwp β d J ⊥ i ⊤ hl(v(&loop) #()) Φ := by
  have key : ∀ r, iprop(threadExpr i C hl(v(&loop) #()) ∗ thKids i {r} ∗ thCarriers i {r} ∗
      Obl.fuel r 0 1) ⊢ plwp β d J ⊥ i ⊤ hl(v(&loop) #()) Φ :=
    glwp_cofix_map (i := fun _ => i) (E := fun _ => ⊤) (e := fun _ => hl(v(&loop) #()))
      (Φ := fun _ => Φ) fun g' _ CIH r => by
    iintro ⟨HT, HK, HD, Hr⟩
    imod Obl.new ⊤ (.thread i) {r} {r} 0 (1 + 1) $$ [] HK HD with
      ⟨%r', %hr', HK, HD, Kr', -, Fr', #Wr'⟩
    · iapply Par.le_thread
    imod hmove ⊤ (.thread i) r' (({r} : OblIds).insert r') ∅ r 0 0
      (by simp) (Ordinals.Ordinal.le_refl _) $$ Wr' HK Kr' Hr with ⟨-, HK, -⟩
    imod Th.carriers_resync ⊤ i _ _ $$ HD HK with ⟨HD, HK⟩
    have hr : ∀ z, z ∈ (({r} : OblIds).insert r').erase r ↔ z ∈ ({r'} : OblIds) := by
      intro z
      simp at hr' ⊢
      grind
    ihave HD := Th.carriers_congr hr $$ HD
    ihave HK := Par.kids_congr hr $$ HK
    icases (Obl.fuel_add r' 0 1 1).mp $$ Fr' with ⟨HF, Fr'⟩
    ihave HF := Obl.fuels_init {r'} 1 0 $$ [HF]
    · iapply BigSepS.bigSepS_singleton.mpr
      iexact HF
    lwp_rec
    guard_glwp_hyps g'
    iapply glwp_base
    iapply CIH r'
    iframe
  iintro HT HK HD Hr
  iapply key r
  iframe

section Spin

variable [NativeLabel U] {Dd : (r : Ordinal.{2}) → LabelAt B GF U r → iProp B GF}
  [ReadsNative Dd]

/-- A reader that spins while the location holds `0`. -/
def spin : Val := hl_val(rec spin x := if !x = #0 then spin x else #())

/-- A reader that spins forever on a location that an invariant keeps at `0`; its bill is
empty, so the fuel of each step is regenerated from nothing. -/
theorem spin_spec [RankIn Rank.zero β] (N : Namespace) (i : ThreadId) (l : Loc)
    (C : List ECtxItem) (Φ : Val → iProp B GF) :
    invP ↑N (l ↦ hl_val(#0)) ⊢ threadExpr i C hl(v(&spin) #l) -∗ thCarriers i ∅ -∗
      plwp β (dec Dd) J ⊥ i ⊤ hl(v(&spin) #l) Φ := by
  iintro #Hinv HT HD
  lwp_cofix as IH
  ihave HF : Obl.fuels ∅ 4 $$ []
  · iapply Obl.fuels_empty
  lwp_rec
  lwp_bind hl(!#l)
  iinv Hinv with Hl
  lwp_load
  lwp_value
  imodintro
  imodintro
  iframe Hl
  lwp_pures
  guard_glwp_hyps g'
  iapply IH $$ HT HD

/-- `spin_spec` by the lemma `glwp_cofix_map`. -/
theorem spin_spec_by_lemma [RankIn Rank.zero β] (N : Namespace) (i : ThreadId) (l : Loc)
    (C : List ECtxItem) (Φ : Val → iProp B GF) :
    invP ↑N (l ↦ hl_val(#0)) ⊢ threadExpr i C hl(v(&spin) #l) -∗ thCarriers i ∅ -∗
      plwp β (dec Dd) J ⊥ i ⊤ hl(v(&spin) #l) Φ := by
  have key : ∀ u : Unit, iprop(invP ↑N (l ↦ hl_val(#0)) ∗ threadExpr i C hl(v(&spin) #l) ∗
      thCarriers i ∅) ⊢ plwp β (dec Dd) J ⊥ i ⊤ hl(v(&spin) #l) Φ :=
    glwp_cofix_map (i := fun _ => i) (E := fun _ => ⊤) (e := fun _ => hl(v(&spin) #l))
      (Φ := fun _ => Φ) fun g' _ CIH u => by
    iintro ⟨#Hinv, HT, HD⟩
    ihave HF : Obl.fuels ∅ 4 $$ []
    · iapply Obl.fuels_empty
    lwp_rec
    guard_glwp_hyps g'
    lwp_bind hl(!#l)
    guard_glwp_hyps g'
    iinv Hinv with Hl
    lwp_load
    lwp_value
    imodintro
    imodintro
    iframe Hl
    lwp_pures
    guard_glwp_hyps g'
    iapply glwp_base
    iapply CIH u
    iframe
    iexact Hinv
  iintro #Hinv HT HD
  iapply key ()
  iframe
  iexact Hinv

end Spin

end Loops

end LantanaTest.HeapLang.Loops

end

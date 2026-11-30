/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.CrashGroup.Worker

/-! # A group of workers crashed together: the closed system and its liveness

`init`: the start of the group inside the premise of the adequacy theorem: `alloc` with the
workers' nodes, `promise_create_fresh` for `done 1` and `done 2` around `Obl.new` on each
worker's bill, `register`, and the membership invariant. `adequacy`: on every fair run of
`[kill, work a, work b]` from the live state, each worker eventually has returned or the state
is `false`; it follows from the registry's guarantee (`groupReading_external_subset`).
-/

@[expose] public noncomputable section

namespace LantanaTest.CrashGroup

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap
open Ordinals Ordinal Lantana Lantana.Model Lantana.CrashRegistry
open scoped Lantana.TrSpec Lantana.TrProp
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)

/-- The pool: the killer and two workers. -/
abbrev groupPool (a b : Nat) : ThreadPool Exp := [.kill, .work a, .work b]

/-- Eventually each worker has returned, or the state is `false`. -/
def eventuallyReturnedOrDead : TrProp (EventCfg Exp St Empty) :=
  fun τ => ∀ i, i = 1 ∨ i = 2 → (◇ₜ TrProp.state (ReturnedOrDead i)) τ

/-- The reading of the group's registry gives, where a worker has not returned, a promise
`done i` registered, whose until gives its goal; or the dead state. -/
theorem groupReading_external_subset {GF : BundledGFunctors} :
    (groupReading (GF := GF)).external ⊆ eventuallyReturnedOrDead := by
  intro τ h i hi
  have hs := TrProp.always_elim τ h
  by_cases hr : τ.now.cfg.1[i]? = some .ret
  · exact TrProp.eventually_intro τ (Or.inl hr)
  · rcases hs with ⟨tags, hl, hall⟩ | hd
    · obtain ⟨k, hk⟩ := (hl i hi).resolve_left hr
      exact TrProp.until_eventually τ (hall k (.done i) hk)
    · exact TrProp.eventually_intro τ (Or.inr hd)

section Init
variable {GF : BundledGFunctors} [ModelGS Empty GF] [GroupGS GF] [CrashRegistryG GF Tag]

omit [GroupGS GF] [CrashRegistryG GF Tag] in
/-- A terminated thread with the postcondition `True`. -/
theorem liftTerm_of_done (j : ThreadId) (v : Unit) :
    Th.done j ⊢@{IProp GF} lwp.liftTerm j (fun _ _ => iprop(True)) v := by
  iintro Hd
  unfold lwp.liftTerm
  iframe Hd

omit [ModelGS Empty GF] [CrashRegistryG GF Tag] in
/-- The state interpretation of the initial configuration. -/
theorem groupInterp_init (a b : Nat) :
    factsAuth (GF := GF) [] ⊢ groupInterp true (groupPool a b) := by
  iintro Hf
  unfold groupInterp
  isplitr
  · ipureintro
    intro j n hj
    rcases j with _ | _ | _ | j <;> simp at hj
    · exact .inl rfl
    · exact .inr rfl
  iexists []
  iframe Hf
  ipureintro
  exact ⟨by simp, fun _ h => by simp at h⟩

/-- The initial resources of `[kill, work a, work b]`: the group started with its promises
`done 1` and `done 2`, its registry for the guarantee, and the threads' `lWP`s; worker `1`'s
promise `mid 1` will hold a later credit, worker `2`'s a unit of its fuel. -/
theorem init (a b : Nat) :
    £ₙ 1 ⊢@{IProp GF}
      ([∗list] j ∈ List.range (groupPool a b).length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) -∗
      |={⊤}=>m ∃ P : IProp GF, (P ⊨ₜ groupReading) ∗ P ∗
        (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ groupPool a b,
          lWP e @ j; ⊤ {{ lwp.liftTerm j (fun _ _ => iprop(True)) }}) := by
  have hr : List.range (groupPool a b).length = [0, 1, 2] := rfl
  rw [hr]
  iintro Hc HT
  icases BigSepL.bigSepL_cons.mp $$ HT with ⟨⟨Ha0, Hk0, HB0⟩, HT⟩
  icases BigSepL.bigSepL_cons.mp $$ HT with ⟨⟨Ha1, Hk1, HB1⟩, HT⟩
  icases BigSepL.bigSepL_singleton.mp $$ HT with ⟨Ha2, Hk2, HB2⟩
  -- the group, its first members the two workers
  imod alloc (S := groupS (GF := GF)) [1, 2] $$ [Ha1 Hk1 Ha2 Hk2] with ⟨%γ, Ho, Hm, Hks⟩
  · iapply BigSepL.bigSepL_cons.mpr
    iframe Ha1 Hk1
    iapply BigSepL.bigSepL_singleton.mpr
    iframe Ha2 Hk2
  icases BigSepL.bigSepL_cons.mp $$ Hks with ⟨Hkt1, Hks⟩
  icases BigSepL.bigSepL_singleton.mp $$ Hks with Hkt2
  -- the promise `done 1`, with the fuel of worker `1`'s steps
  icases promise_create_fresh (E := ⊤) (Tag.done 1) iprop(True) (retRec 1) $$ Ho Hkt1
    with ⟨Kp, Hcr⟩
  imod Obl.new (Expr := Exp) (State := St) ⊤ (.thread 1) ∅ ∅
    ((groupS (GF := GF)).layer (.done 1)) ((a + 1 : Nat) : Measure) $$ [] Kp HB1
    with ⟨%k₁, -, Kp, HB1, Kk, Oa, F1, #W1⟩
  · iapply Par.le_thread
  imod Hcr $$ %k₁ Kp Kk Oa W1 [] [] [] with ⟨%-, Ho, Hkt1, Hown1, Hkd1, #U1⟩
  · inext
    iapply guar_left
  · inext
    iapply guar_retRec_goal (t := Tag.done 1) (i := 1) rfl
  · inext
    itrivial
  -- the promise `done 2`, with the fuel of worker `2`'s steps and one unit more
  icases promise_create_fresh (E := ⊤) (Tag.done 2) iprop(True) (retRec 2) $$ Ho Hkt2
    with ⟨Kp, Hcr⟩
  imod Obl.new (Expr := Exp) (State := St) ⊤ (.thread 2) ∅ ∅
    ((groupS (GF := GF)).layer (.done 2)) ((b + 1 + 1 : Nat) : Measure) $$ [] Kp HB2
    with ⟨%k₂, -, Kp, HB2, Kk, Oa, F2, #W2⟩
  · iapply Par.le_thread
  imod Hcr $$ %k₂ Kp Kk Oa W2 [] [] [] with ⟨%hk₂, Ho, Hkt2, Hown2, Hkd2, #U2⟩
  · inext
    iapply guar_left
  · inext
    iapply guar_retRec_goal (t := Tag.done 2) (i := 2) rfl
  · inext
    itrivial
  have hne : k₂ ≠ k₁ := fun h => by
    rw [h, get?_insert_eq rfl] at hk₂
    cases hk₂
  -- the registry, its link at the two promises
  imod register (E := ⊤) $$ Ho [] with #Hr
  · iapply (link_groupS _).2
    unfold linkOf
    isplitl
    · iright
      ipureintro
      exact ⟨k₁, by rw [get?_insert_ne hne, get?_insert_eq rfl]⟩
    · iright
      ipureintro
      exact ⟨k₂, get?_insert_eq rfl⟩
  -- the membership invariant
  imod inv_alloc membersN ⊤ (memInv γ) $$ [Hm] with #HI
  · inext
    iunfold memInv
    ileft
    iexists [1, 2]
    iframe Hm
    unfold tieOf
    isplitl
    · ileft
      ipureintro
      simp
    · ileft
      ipureintro
      simp
  have hG : ⊢@{IProp GF} registry (groupS (GF := GF)) γ ⊨ₜ groupReading := guar_alwaysIGuar
  imodintro
  iexists registry (groupS (GF := GF)) γ
  isplitr
  · iapply hG
  iframe Hr
  iintro -
  imodintro
  rw [insert_empty k₁, insert_empty k₂]
  icases Obl.fuels_succ {k₂} (b + 1) $$ [F2] with ⟨F2, L2⟩
  · iapply Obl.fuels_init {k₂} _ ((groupS (GF := GF)).layer (.done 2))
    iapply BigSepS.bigSepS_singleton.mpr
    iexact F2
  iapply BigSepL.bigSepL_cons.mpr
  isplitl [Ha0 Hk0 HB0]
  · iapply lwp_mono (liftTerm_of_done 0)
    iapply killer_spec γ $$ Hr HI Ha0 Hk0 HB0
  iapply BigSepL.bigSepL_cons.mpr
  isplitl [Hc Hown1 Hkt1 Hkd1 HB1 F1]
  · iapply lwp_mono (liftTerm_of_done 1)
    iapply worker_spec γ k₁ (£ₙ 1) a $$ Hr HI U1 Hown1 Hkt1 Hkd1 HB1 [F1] [Hc]
    · iapply Obl.fuels_init {k₁} _ ((groupS (GF := GF)).layer (.done 1))
      iapply BigSepS.bigSepS_singleton.mpr
      iexact F1
    · inext
      iexact Hc
  iapply BigSepL.bigSepL_singleton.mpr
  iapply lwp_mono (liftTerm_of_done 2)
  iapply worker_spec γ k₂ (Obl.fuels {k₂} 1) b $$ Hr HI U2 Hown2 Hkt2 Hkd2 HB2 F2 [L2]
  inext
  iexact L2

end Init

/-- **Liveness of `[kill, work a, work b]`.** On every behavior from the initial configuration,
started alive, on which the active threads are fairly scheduled, each worker eventually has
returned or the state is `false`. -/
theorem adequacy (a b : Nat) (τ : Trace (EventCfg Exp St Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = ([.kill, .work a, .work b], true)) :
    ∀ i, i = 1 ∨ i = 2 →
      (◇ₜ TrProp.state fun σ tp => tp[i]? = some Exp.ret ∨ σ = false) τ := by
  refine lwp_adequacy_temporal (GF := GroupGF) true (groupPool a b) groupReading
    eventuallyReturnedOrDead groupReading_external_subset τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit ?_
  intro _ _
  refine ⟨Ordinal.ofNat 1, ?_⟩
  imod MonoList.own_alloc (GF := GroupGF) ([] : List Fact) with ⟨%γf, Hf, -⟩
  letI : GroupGS GroupGF := { toTemporalGS := ‹_›, factsName := γf }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), (fun _ _ => iprop(True))
  isplitl [Hf]
  · iapply groupInterp_init a b
    iunfold factsAuth
    iexact Hf
  iintro Hc HT -
  ihave HT := init_threads_of_not_crashed (fun j => not_crashed_true _ j) $$ HT
  iapply init a b $$ Hc HT

/-! The theorem depends only on the standard axioms. -/

/--
info: 'LantanaTest.CrashGroup.adequacy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

end LantanaTest.CrashGroup

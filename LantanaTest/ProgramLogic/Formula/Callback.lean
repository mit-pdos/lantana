/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.ProgramLogic.Formula.Lang
public import Lantana.ProgramLogic.Formula.CallsAlone
public import NoStepIndex.Model.Formula.Invariants
public import NoStepIndex.Model.Formula.Binders
public import NoStepIndex.Model.Formula.Meaning

/-! # A callback that stores itself, at the general layer

At every level with the connectives and every theory with the live calls installed against the
empty ambient call specification, by the rules of the installed fragments alone, over the
language of cells and calls (`LantanaTest/ProgramLogic/Formula/Lang.lean`). A call of the task of
the cell `l` at `n + 1` puts the task back in the cell and calls what the cell held at `n`: itself,
once the cell holds it. A call at `n` is a live triple claim (`callOf`), at the full mask, from the
bill `D` of the running thread and the fuel of `D` for `n`, to `unit` and the bill; every step is
paid from that fuel, and the argument decreases at each call. The cell (`cell`) holds a task each
call of which is known. The calls of the task of a cell are known from the handle of the cell, by
coinduction over every argument and bill at once (`task_known`); the program that runs what the
cell holds runs and returns `unit` (`main_lwp`), and so does it from the cell alone, whose handle
is allocated with the task stored in it (`main_lwp_alloc`). A claim whose first step runs a known
call is known (`Theory.known_of_knownRuns_triple`). The theory of the live calls alone installs
them and preserves fitting. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.Formula.Callback
open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex NoStepIndex.Formula Lantana
open Lantana.Model Lantana.Formula
open LantanaTest.ProgramLogic.Formula.Lang
open Ordinals (Ordinal)

section Level
variable {S A : Signature.{3}} {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  [InvIn GF (Form S A)] {r : Ordinal.{2}} (L : Level S A Base GF r)
  [FragmentIn (liveCalls Exp Val) A]

/-! ## The claims -/

/-- The call of the task `t` at `n` billed to `D`: at the full mask, from the bill and the fuel of
`n` of the running thread, to `unit` and the bill. -/
abbrev callOf (t : Val) (n : Nat) (D : OblIds) : L.Local (liveCalls Exp Val) :=
  Code.tripleClaim ⊤ (.call t n)
    (fun i => Code.ofProp iprop(thCarriers i D ∗ Obl.fuels D (cost n : Measure)))
    (fun i v => Code.ofProp iprop(⌜v = .unit⌝ ∗ thCarriers i D))

/-- A call run at a knowledge `G` whose licence is in the call specification. -/
theorem glwp_callOf {G : L.Know} {J' : LCallSpec Base GF Exp Val}
    {X Y : LConf Base GF Exp Val → iProp Base GF} (hJ : callsLicence L G ≤ J') (t : Val)
    (n : Nat) (D : OblIds) (i : ThreadId) :
    G (Claim.inject (callOf L t n D)) ∗ (thCarriers i D ∗ Obl.fuels D (cost n : Measure)) ⊢
      L.glwpAt G J' X Y i ⊤ (.call t n) fun v => iprop(⌜v = .unit⌝ ∗ thCarriers i D) :=
  glwp_run_post_triple hJ subset_refl rfl

variable (T : Theory L) [LiveCalls (Expr := Exp) T ∅]

/-- A known call runs at what is known. -/
theorem plwp_callOf (t : Val) (n : Nat) (D : OblIds) (i : ThreadId) :
    T.known (Claim.inject (callOf L t n D)) ∗ (thCarriers i D ∗ Obl.fuels D (cost n : Measure)) ⊢
      Theory.lwp T i ⊤ (.call t n) fun v => iprop(⌜v = .unit⌝ ∗ thCarriers i D) :=
  wand_elim ((Theory.known_lwp_triple (T := T) _ _ _ _).trans (forall_elim i))

variable [Connectives L (Ty.El (Ops := TyOps.none.{2}))]

/-- The cell `l`: it holds a task `t`, every call of which is known, persistently. -/
abbrev cell (l : Nat) : Code L :=
  Code.existsData fun t : Val =>
    (Code.ofProp (pointsTo l (.own 1) t : iProp Base GF)).sep
      (Code.forallData fun n : Nat => Code.forallData fun D : OblIds =>
        Code.call (callOf L t n D)).box

/-! ## The task, by coinduction -/

/-- The calls of the task of the cell `l` are known from the handle of the cell, by coinduction
for all of them at once: after its first step, a pure one, the task at `0` returns, and at
`n + 1` it opens the cell, puts itself back in it, closes it with its own calls by the hypothesis
of the coinduction, and runs what it took at `n` by the licence of the knowledge. -/
theorem task_known (l n : Nat) (D : OblIds) :
    (cell L l).handle ⊤ ⊢ T.known (Claim.inject (callOf L (.task l) n D)) := by
  refine T.known_cofix_map (P := fun _ => (cell L l).handle ⊤)
    (fun x : Nat × OblIds => Claim.inject (callOf L (.task l) x.1 x.2))
    (fun G _ hself x => ?_) (n, D)
  obtain ⟨n, D⟩ := x
  dsimp only
  cases n with
  | zero =>
    refine Entails.trans ?_ (Theory.valid_of_pure_step_triple T (ς := token)
      (purePrimStep_callZero l) (fun i => keepsCrashed i _) (fun i => neverGranted i _))
    iintro #H %i ⟨HD, HF⟩
    icases Obl.fuels_add_nat D (n := cost 0) (m₁ := 1) (m₂ := 0) rfl $$ HF with ⟨HF, -⟩
    isplitr
    · itrivial
    iexists D
    iframe HD HF
    iexists ∅
    isplitr
    · iapply Wit.layers_empty
    iintro - HD -
    iapply glwp_value (v := Val.unit)
    isplitr
    · ipureintro
      rfl
    iexact HD
  | succ m =>
    refine Entails.trans ?_ (Theory.valid_of_pure_step_triple T (ς := token)
      (purePrimStep_callSucc l m) (fun i => keepsCrashed i _) (fun i => neverGranted i _))
    iintro #H %i ⟨HD, HF⟩
    icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := cost m + 1) (by unfold cost; omega) $$ HF
      with ⟨HF1, HF⟩
    isplitr
    · itrivial
    iexists D
    iframe HD HF1
    iexists ∅
    isplitr
    · iapply Wit.layers_empty
    iintro - HD -
    icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := cost m) (by omega) $$ HF with ⟨HF1, HF⟩
    iapply glwp_swap l m D
    iframe HD HF1
    imod (cell L l).handle_acc G (E := ⊤) (NSet.subset_univ _) $$ H
      with ⟨⟨%t, Hl, #Ht⟩, Hclose⟩
    imodintro
    iexists t
    iframe Hl
    iintro Hl HD
    imod Hclose $$ [Hl]
    · iexists Val.task l
      isplitl [Hl]
      · iexact Hl
      imodintro
      iintro %n' %D'
      iapply hself (n', D') $$ H
    imodintro
    iapply glwp_callOf L LCallSpec.le_union_left t m D i
    iframe HD HF
    iapply Ht $$ %m %D

/-! ## The program -/

/-- The program: it runs what the cell `l` holds at `k`. -/
def main (l k : Nat) : Exp := .load l k

/-- From the handle of the cell, the program runs and returns `unit`, paid with the fuel of the
bill `D` of the thread for its load and the call. -/
theorem main_lwp (l k : Nat) (D : OblIds) (i : ThreadId) :
    (cell L l).handle ⊤ ∗ thCarriers i D ∗ Obl.fuels D ((cost k + 1 : Nat) : Measure) ⊢
      Theory.lwp T i ⊤ (main l k) fun v => iprop(⌜v = .unit⌝ ∗ thCarriers i D) := by
  unfold main
  iintro ⟨#H, HD, HF⟩
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := cost k) (by omega) $$ HF with ⟨HF1, HF⟩
  iapply glwp_load l k D
  iframe HD HF1
  imod (cell L l).handle_acc T.known (E := ⊤) (NSet.subset_univ _) $$ H
    with ⟨⟨%t, Hl, #Ht⟩, Hclose⟩
  imodintro
  iexists t
  iframe Hl
  iintro Hl HD
  imod Hclose $$ [Hl]
  · iexists t
    isplitl [Hl]
    · iexact Hl
    iexact Ht
  imodintro
  iapply plwp_callOf L T t k D i
  iframe HD HF
  iapply Ht $$ %k %D

/-- The handle of a cell that holds its own task is allocated, the task closing it by
`task_known`. -/
theorem cell_alloc (l : Nat) :
    pointsTo l (.own 1) (.task l) ⊢ L.fupdAt T.known ⊤ ⊤ ((cell L l).handle ⊤) := by
  iintro Hl
  iapply Code.handle_alloc_self
  iintro #H
  iexists Val.task l
  isplitl [Hl]
  · iexact Hl
  imodintro
  iintro %n %D
  iapply task_known L T l n D $$ H

/-- From the cell holding its own task, the program runs and returns `unit`. -/
theorem main_lwp_alloc (l k : Nat) (D : OblIds) (i : ThreadId) :
    pointsTo l (.own 1) (.task l) ∗ thCarriers i D ∗ Obl.fuels D ((cost k + 1 : Nat) : Measure) ⊢
      Theory.lwp T i ⊤ (main l k) fun v => iprop(⌜v = .unit⌝ ∗ thCarriers i D) := by
  iintro ⟨Hl, HD, HF⟩
  iapply fupd_glwp
  imod cell_alloc L T l $$ Hl with #H
  imodintro
  iapply main_lwp L T l k D i
  iframe H HD HF

/-! ## A consequence -/

/-- A known call is known with a weaker postcondition. -/
example (t : Val) (n : Nat) (D : OblIds) :
    T.known (Claim.inject (callOf L t n D)) ⊢
      T.known (Claim.inject (Code.tripleClaim (L := L) ⊤ (Exp.call t n)
        (fun i => Code.ofProp iprop(thCarriers i D ∗ Obl.fuels D (cost n : Measure)))
        (fun i (_ : Val) => Code.ofProp (thCarriers i D : iProp Base GF)))) := by
  refine emp_sep.2.trans (Theory.known_consequence_triple T subset_refl fun _ _ i => ?_)
  iintro ⟨-, Hp⟩
  iapply mupd_intro
  iframe Hp
  iintro %v ⟨-, HD⟩
  iapply mupd_intro
  iexact HD

/-! ## Linking within the theory -/

/-- From the handle of the cell, a call of its task is known with a weaker postcondition by a
claim whose first step runs the known call: a run of what is known. -/
example (l n : Nat) (D : OblIds) :
    (cell L l).handle ⊤ ⊢
      T.known (Claim.inject (Code.tripleClaim (L := L) ⊤ (Exp.call (.task l) n)
        (fun i => Code.ofProp iprop(thCarriers i D ∗ Obl.fuels D (cost n : Measure)))
        (fun i (_ : Val) => Code.ofProp (thCarriers i D : iProp Base GF)))) := by
  refine Theory.known_of_knownRuns_triple T fun G _ => ?_
  iintro #H %i HP
  iapply LCallSpec.glwp_call_le LCallSpec.le_union_left
  iapply Theory.knownRuns_spec_of_known_triple (p := fun i =>
    Code.ofProp iprop(thCarriers i D ∗ Obl.fuels D (cost n : Measure)))
    (q := fun i v => Code.ofProp iprop(⌜v = .unit⌝ ∗ thCarriers i D))
  isplitl []
  · iapply task_known L T l n D $$ H
  isplitr
  · ipureintro
    exact ⟨subset_refl, rfl⟩
  iframe HP
  iintro %v ⟨-, HD⟩
  iexact HD

end Level

/-! ## The live calls alone -/

section Alone
variable {S : Signature.{3}} {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  [InvIn GF (Form S (callsOnly Exp Val))] {r : Ordinal.{2}}
  (L : Level S (callsOnly Exp Val) Base GF r) [Connectives L (Ty.El (Ops := TyOps.none.{2}))]

/-- The theory of the live calls alone installs them. -/
example : LiveCalls (callsTheory L ∅) ∅ := inferInstance

/-- It preserves fitting, by instance search, at the rank of the program parameters. -/
example : (callsTheory L ∅).PreservesFits := inferInstance

/-- The program runs in it. -/
example (l k : Nat) (D : OblIds) (i : ThreadId) :
    pointsTo l (.own 1) (.task l) ∗ thCarriers i D ∗ Obl.fuels D ((cost k + 1 : Nat) : Measure) ⊢
      Theory.lwp (callsTheory L ∅) i ⊤ (main l k) fun v => iprop(⌜v = .unit⌝ ∗ thCarriers i D) :=
  main_lwp_alloc L (callsTheory L ∅) l k D i

end Alone

end LantanaTest.ProgramLogic.Formula.Callback

end

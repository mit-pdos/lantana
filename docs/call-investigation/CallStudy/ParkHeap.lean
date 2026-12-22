import CallStudy.ParkCalls
import CallStudy.ParkSwitch
import NoStepIndex.HeapLang.HeapLang

/-! # Parked proofs in HeapLang: a stored closure run once by another thread

A thread stores a closure in a shared cell. The proof of a call of the closure captures a location
that is private to the thread, and is parked at the atomic step of the store. Its token goes into
the invariant of the cell, of the least rank. Another thread takes the closure out of the cell,
with the token, and hands off to the parked proof in the evaluation context of the call; the
postcondition that the contract promises then flows back to that context. The rules and tactics of
HeapLang are those of the package, unchanged.

## Main statements
`store_task`, `storer_wp`, `consume_wp`, `main_wp`, `main_adequate`, `not_pwp_le_pkwp` -/
noncomputable section
namespace NoStepIndex.CallStudy.ParkHeap
open Iris BI Iris.ProofMode Iris.Std Iris.Std.LawfulSet ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State HeapF)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals Park ParkCalls
open ParkSwitch (NatMap tokens tokens_empty)

/-! ## The program -/

/-- The closure that is stored: it increments the private location `r` and returns its content.
An abbreviation, so that it is the closure that `storer` stores. -/
abbrev task (r : Loc) : Val := hl_val(λ _, #r ← !#r + #1; !#r)

/-- Make a private location and store the closure over it in the cell `l`. -/
def storer : Val := hl_val(λ l, let r := ref(#41); l ← injr(λ _, r ← !r + #1; !r))

/-- Empty the cell `l` until it holds a closure; then call the closure and add one. -/
def consume : Val := hl_val(rec wait l :=
  match xchg(l, injl(#())) with
  | injl(_) => wait l
  | injr(f) => f #() + #1)

/-- Allocate an empty cell, fork the storer on it, and consume. -/
def main : Exp := hl(let l := ref(injl(#())); fork(&storer l); &consume l)

/-! ## Ghost state -/

/-- HeapLang's heap and ghost maps for the table of contracts. A contract is the closure. -/
abbrev Base : Type := HeapBase (GenMap (GhostMapR Nat Val NatMap))

/-- Invariants with native labels: a proposition is stored at a rank at which it fits. -/
abbrev GF : Type 1 → Type 1 := Over NativeOnly RegF

abbrev WProp := iProp Base GF
abbrev Config := Conf Base GF Exp Val

abbrev D : Label Ordinal.{0} Base GF NativeOnly → WProp := dec nativeOnlyInterp

/-- A token fits at every rank, for it is ghost state of the base. -/
instance (γ : GName) (n : Nat) (f : Val) :
    HasRank ((tokens γ : Tokens Base GF Val).tok n f) (Rank.zero : Ordinal.{0}) :=
  ⟨fits_ownBaseNamed _ γ _⟩

/-- The contract `f`: a call of the closure `f` at the full mask, which returns `42`. The private
location of the closure is not mentioned. -/
abbrev interp (f : Val) (x : Config) : WProp :=
  iprop(⌜x.1 = ⊤ ∧ x.2.1 = hl(&f #())⌝ ∗ ∀ v, ⌜v = hl_val(#42)⌝ -∗ x.2.2 v)

section Proofs
variable {β : Bound Ordinal.{0}} [RankIn (Rank.zero : Ordinal.{0}) β] (tk : Tokens Base GF Val)

/-- The operations of parked proofs for the contracts of this program. -/
abbrev ops (β : Bound Ordinal.{0}) (tk : Tokens Base GF Val) : CallSpec Base GF Exp Val :=
  calls β D tk interp

/-- The cell is empty, or it holds a closure whose token is beside it. -/
abbrev cell (l : Loc) : WProp :=
  iprop(l ↦ hl_val(injl(#())) ∨ ∃ (f : Val) (n : Nat), l ↦ hl_val(injr(&f)) ∗ tk.tok n f)

variable [∀ n f, HasRank (tk.tok n f) (Rank.zero : Ordinal.{0})]

/-- The invariant of the cell, at the least rank. -/
abbrev cellInv (l : Loc) : WProp := invP ⊤ (cell tk l)

variable {tk} {J : CallSpec Base GF Exp Val} {r g : Config → WProp}

/-! ## The storing thread -/

omit [RankIn (Rank.zero : Ordinal.{0}) β] [∀ n f, HasRank (tk.tok n f) (Rank.zero : Ordinal.{0})] in
/-- The proof that is parked. It owns the private location. -/
theorem task_entry {r' : Config → WProp} (r : Loc) :
    r ↦# (41 : Int) ⊢ entry interp (gwpConf β D J r' g) (task r) := by
  iintro Hr %x ⟨%h, HΦ⟩
  obtain ⟨E, e, Φ⟩ := x
  obtain ⟨rfl, rfl⟩ := h
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_pures
  wp_load
  iapply HΦ
  ipureintro
  rfl

/-- Storing a closure in the cell, for an arbitrary closure and an arbitrary proof of its contract.
The proof is parked at the step of the store, and its token goes into the invariant at once. -/
theorem store_task (hJ : ops β tk ≤ J) (l : Loc) (f : Val) {Φ : Val → WProp} :
    cellInv tk l ∗ entry interp (gwpConf β D J g g) f ∗ Φ hl_val(#()) ⊢
      gwp β D J r g ⊤ hl(#l ← v(injr(&f))) Φ := by
  refine Entails.trans ?_ (gwp_park_atomic (E₂ := ⊤ \ ⊤) hJ f rfl)
  iintro ⟨#I, He, HΦ⟩
  imod invP_acc (D := nativeOnlyInterp) (β := β) (E := ⊤) subset_refl $$ I
    with ⟨(Hl | ⟨%f', %n', Hl, -⟩), Hclose⟩
  all_goals
    imodintro
    iframe He
    wp_store
    iintro %n Ht
    imod Hclose $$ [Hl Ht]
    · iright
      iexists f, n
      iframe Hl Ht
    imodintro
    iexact HΦ

theorem storer_wp (l : Loc) :
    cellInv tk l ⊢ pwp β D (ops β tk) g ⊤ hl(&storer #l) (fun _ => iprop(True)) := by
  iintro #I
  wp_rec
  wp_alloc r with Hr
  wp_pures
  iapply store_task (CallSpec.le_refl _) l (task r)
  iframe I
  isplitl
  · iapply task_entry $$ Hr
  · itrivial

/-! ## The consuming thread -/

omit [RankIn (Rank.zero : Ordinal.{0}) β] [∀ n f, HasRank (tk.tok n f) (Rank.zero : Ordinal.{0})] in
/-- Taking a closure out of the cell and running it: the token of the closure hands off the call
`f #()` in the context `□ + #1`, which continues from the postcondition of the contract. -/
theorem run_task (hJ : ops β tk ≤ J) (n : Nat) (f : Val) :
    tk.tok n f ⊢ gwp β D J r g ⊤ hl(&f #() + #1) (fun v => iprop(⌜v = hl_val(#43)⌝)) := by
  haveI := EctxLanguage.instContextFill (Expr := Exp) [.binOpL .plus hl_val(#1)]
  refine Entails.trans ?_ (gwp_handoff (n := n) (φ := f) (E₀ := ⊤)
    (Ψ := fun v => iprop(⌜v = hl_val(#42)⌝)) hJ
    (ProgramLogic.fill (Expr := Exp) [.binOpL .plus hl_val(#1)]) (e := hl(&f #())) rfl subset_refl)
  iintro Ht
  iframe Ht
  isplitr
  · isplitr
    · ipureintro
      exact ⟨rfl, rfl⟩
    · iintro %v %hv
      ipureintro
      exact hv
  iintro %v %hv
  subst hv
  change _ ⊢ gwp β D J r g ⊤ hl(#42 + #1) _
  iintro -
  wp_pures
  ipureintro
  rfl

/-- One round of the consumer, given what it does when the cell is empty. -/
theorem consume_body (hJ : ops β tk ≤ J) (l : Loc) :
    cellInv tk l ∗ gwp β D J g g ⊤ hl(&consume #l) (fun v => iprop(⌜v = hl_val(#43)⌝)) ⊢
      gwp β D J r g ⊤ hl(match xchg(#l, injl(#())) with
        | injl(_) => &consume #l
        | injr(f) => f #() + #1) (fun v => iprop(⌜v = hl_val(#43)⌝)) := by
  iintro ⟨#I, IH⟩
  wp_pures
  wp_bind (xchg(_, _))
  iinv I with (Hl | ⟨%f, %n, Hl, Ht⟩) Hclose
  · wp_xchg
    imod Hclose $$ [Hl]
    · ileft
      iexact Hl
    imodintro
    wp_pures
    iexact IH
  · wp_xchg
    imod Hclose $$ [Hl]
    · ileft
      iexact Hl
    imodintro
    wp_pures
    iapply run_task hJ n f $$ Ht

theorem consume_wp (l : Loc) :
    cellInv tk l ⊢ pwp β D (ops β tk) ⊥ ⊤ hl(&consume #l)
      (fun v => iprop(⌜v = hl_val(#43)⌝)) := by
  iintro #I
  wp_cofix as IH
  wp_rec
  iapply consume_body (CallSpec.le_refl _) l
  iframe I
  iexact IH

/-! ## The program -/

/-- The whole program, for any proof of the consumer. -/
theorem main_wp_of (h : ∀ l, cellInv tk l ⊢ pwp β D (ops β tk) ⊥ ⊤ hl(&consume #l)
      (fun v => iprop(⌜v = hl_val(#43)⌝))) :
    ⊢ pwp β D (ops β tk) ⊥ ⊤ main (fun v => iprop(⌜v = hl_val(#43)⌝)) := by
  unfold main
  wp_alloc l with Hl
  wp_pures
  imod invP_alloc (P := cell tk l) ⊤ $$ [Hl] with #I
  · ileft
    iexact Hl
  wp_fork
  · iapply storer_wp $$ I
  wp_pures
  iapply h $$ I

theorem main_wp : ⊢ pwp β D (ops β tk) ⊥ ⊤ main (fun v => iprop(⌜v = hl_val(#43)⌝)) :=
  main_wp_of consume_wp

end Proofs

/-! ## Adequacy of the whole program -/

/-- A closed proof against the operations of parked proofs is adequate from every state, for any
meaning `I` of the contracts over the ghost name of the tokens: the heap and the table of contracts
are allocated here. -/
theorem adequate_of_interp {β : Bound Ordinal.{0}} {e : Exp} {σ : State} {φ : Val → Prop}
    (I : GName → Val → Config → WProp)
    (h : ∀ γ : GName, ⊢ pwp β D (calls β D (tokens γ) (I γ)) ⊥ ⊤ e (fun v => iprop(⌜φ v⌝))) :
    Adequate e σ φ := by
  refine pwp_calls_adequacy (B := Base) (GF := GF) (β := β) (K := Val) (U := NativeOnly)
    (initial_ownBase (heapInit_valid (H := HeapF) σ.heap []
      (unit_valid (α := GenMap (GhostMapR Nat Val NatMap))))) ?_
  refine (ownBase_heapInit_stateInterp (M := GenMap (GhostMapR Nat Val NatMap)) (GF := GF)
    (σ := σ) (ls := []) List.nodup_nil (fun _ h => nomatch h)).trans ?_
  iintro ⟨Hσ, -⟩
  imod ghostMap_alloc_empty (K := Nat) (V := Val) (H := NatMap) with ⟨%γ, Ha⟩
  imodintro
  iexists D, tokens γ, I γ
  imodintro
  iframe Hσ
  isplitl
  · iapply tokens_empty $$ Ha
  · iapply h γ

/-- `adequate_of_interp` at the contracts of this file. -/
theorem adequate_of {β : Bound Ordinal.{0}} {e : Exp} {σ : State} {φ : Val → Prop}
    (h : ∀ γ : GName, ⊢ pwp β D (ops β (tokens γ)) ⊥ ⊤ e (fun v => iprop(⌜φ v⌝))) :
    Adequate e σ φ :=
  adequate_of_interp (fun _ => interp) h

/-- From every state the program is safe, and returns `43` if it returns. No hypothesis is left. -/
theorem main_adequate (σ : State) : Adequate main σ (fun v => v = hl_val(#43)) :=
  adequate_of (β := .rank (Rank.succ Rank.zero)) fun _ => main_wp

/-! ## The new judgment is larger than that of the first round -/

/-- A call of the literal `0` is stuck. -/
theorem call_stuck (σ : State) : ¬ Reducible (hl(&hl_val(#0) #()), σ) := by
  intro h
  obtain ⟨_, _, _, _, hstep⟩ := h
  have hsub : EctxLanguage.SubredexesAreValues hl(&hl_val(#0) #()) :=
    EctxItemLanguage.subredexes_are_values fun Ki e' heq => by
      cases Ki <;> cases heq <;> rfl
  cases EctxLanguage.baseStep_of_primStep hstep hsub

/-- The converse of `pkwp_le_pwp` fails. A token for the subexpression `#0 #()` proves
`#0 #() + #1` against `calls`. The judgment of the first round has no handoff of a subexpression,
so it would have to show that the stuck expression takes a step. -/
theorem not_pwp_le_pkwp :
    ¬ ∀ (tk : Tokens Base GF Val) (x : Config),
      pwpConf ⊤ D (ops ⊤ tk) ⊥ x ⊢ pkwp ⊤ D tk interp x := by
  intro h
  haveI := EctxLanguage.instContextFill (Expr := Exp) [.binOpL .plus hl_val(#1)]
  have hred : ¬ Reducible (hl(&hl_val(#0) #() + #1), (default : State)) := fun hr =>
    not_reducible_iff_irreducible.2 (Context.irreducible_fill
      (K := ProgramLogic.fill (Expr := Exp) [.binOpL .plus hl_val(#1)]) rfl
      (not_reducible_iff_irreducible.1 (call_stuck default))) hr
  refine fupd_soundness_of_holds (I := Ordinal.{0}) (B := Base) (GF := GF) (U := NativeOnly) (β := ⊤) (E := ∅) (φ := False)
    (initial_ownBase (heapInit_valid (H := HeapF) (default : State).heap []
      (unit_valid (α := GenMap (GhostMapR Nat Val NatMap))))) ?_
  refine (ownBase_heapInit_stateInterp (M := GenMap (GhostMapR Nat Val NatMap)) (GF := GF)
    (σ := default) (ls := []) List.nodup_nil (fun _ h => nomatch h)).trans ?_
  iintro ⟨Hσ, -⟩
  imod ghostMap_alloc_empty (K := Nat) (V := Val) (H := NatMap) with ⟨%γ, Ha⟩
  ihave Ha := tokens_empty $$ Ha
  imod (tokens γ).alloc [] hl_val(#0) $$ Ha with ⟨-, Ht⟩
  imodintro
  iexists D
  ihave H := run_task (β := ⊤) (r := ⊥) (g := ⊥) (CallSpec.le_refl _) _ _ $$ Ht
  ihave H := h (tokens γ) (⊤, _, _) $$ H
  icases (pkwp_unfold _).1 $$ H with (⟨%n, %f, -, %hf, -⟩ | H)
  · exact absurd hf.2 (by intro h; cases h)
  · rw [parkPre_of_toVal_none rfl]
    imod H $$ Hσ with ⟨%hr, -⟩
    exact absurd hr hred

end NoStepIndex.CallStudy.ParkHeap

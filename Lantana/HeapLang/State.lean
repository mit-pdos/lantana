/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Instances
public import Lantana.Lib.Heap.Heap
public import Lantana.Lib.GhostMapAt
public import Lantana.ProgramLogic.Fairness
public import Lantana.ProgramLogic.Obligations.Defs
public import Lantana.ProgramLogic.WeakestPre.Program

/-! # HeapLang: the state interpretation and the notation

HeapLang's state lives in two components of the base with no ghost name: the heap, whose values
are optional (`HeapLangIn B`, the heap of `Lantana/Lib/Heap/Heap.lean`), and the thread map, a
ghost map from the threads to their expressions (`ThreadMapIn B`). The authority of the thread
map is the thread pool (`threadMapAuth tp`), and the token `threadExpr i C e` of thread `i` is
its expression, `e` in the context `C`: a law of a step reads the redex in the pool through the
token and writes the result of the step back. The state interpretation is the heap
interpretation of the state's heap with the authority of the thread map; forked threads have the
postcondition `True` (`heapLangLProgramG`). Both live in the base, so they fit at the least rank
(`heapLangLProgramRank`). A step of a thread takes its bill with one unit of fuel for each of
its obligations and gives the bill back (`stepPre`, `stepPost`).

The initial element of the thread map holds the authority of the initial pool and the token of
each initial thread (`threadMapInit`); with the heap's initial element (`exists_heap_init`) it
gives the state interpretation at the first configuration (`exists_heapLang_init`).

Iris's points-to notation, over the optional values of the heap, and the token of a thread that
returned are scoped in `Lantana.HeapLangNotation`: `l ↦{dq} v`, `l ↦ v`, `l ↦□ v`, `l ↦# n`,
`exits v @ i`. See `docs/program-logic.md`, §4.

## Main statements
`HeapLangIn`, `ThreadMapIn`, `threadMapAuth`, `threadExpr`, `heapLangLProgramG`,
`heapLangLProgramRank`, `threadMapAuth_update`, `threadMapAuth_fork`, `threadExpr_ctx`,
`pointsTo_stateInterp`, `threadExpr_stateInterp`, `stepPre`, `stepPost`, `exists_heapLang_init`,
`init_threads` -/

@[expose] public noncomputable section

namespace Lantana

/-! ## The thread pool as a map -/

namespace ThreadPool

open Iris.Std

variable {Expr : Type}

/-- The thread pool `tp` as a finite map from thread ids: thread `j` is the `j`-th expression. -/
def toMap (tp : ThreadPool Expr) : ThreadMap Expr :=
  FiniteMap.map_seq 0 tp

/-- Thread `j` of the map is thread `j` of the pool. -/
theorem get?_toMap (tp : ThreadPool Expr) (j : ThreadId) : get? (toMap tp) j = tp[j]? := by
  rw [toMap, LawfulFiniteMap.get?_map_seq]
  simp

theorem toMap_ext {m : ThreadMap Expr} {tp : ThreadPool Expr} (h : ∀ j, get? m j = tp[j]?) :
    m = toMap tp :=
  LawfulPartialMap.equiv_iff_eq.mp fun j => by rw [h, get?_toMap]

/-- Setting thread `j` of the pool inserts it in the map. -/
theorem toMap_set {tp : ThreadPool Expr} {j : ThreadId} (hj : j < tp.length) (e : Expr) :
    toMap (tp.set j e) = Iris.Std.insert (toMap tp) j e := by
  refine (toMap_ext fun k => ?_).symm
  rw [LawfulPartialMap.get?_insert, get?_toMap, List.getElem?_set]
  by_cases hk : j = k
  · subst hk; simp [hj]
  · simp [hk]

/-- Appending a thread to the pool inserts it in the map at the length of the pool. -/
theorem toMap_append_singleton (tp : ThreadPool Expr) (e : Expr) :
    toMap (tp ++ [e]) = Iris.Std.insert (toMap tp) tp.length e := by
  refine (toMap_ext fun k => ?_).symm
  rw [LawfulPartialMap.get?_insert, get?_toMap]
  rcases Nat.lt_trichotomy k tp.length with hk | rfl | hk
  · rw [ite_eq_right (show tp.length ≠ k by omega), List.getElem?_append_left hk]
  · simp
  · rw [ite_eq_right (show tp.length ≠ k by omega), List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by simp; omega)]

theorem get?_toMap_length (tp : ThreadPool Expr) : get? (toMap tp) tp.length = none := by
  simp [get?_toMap]

end ThreadPool

namespace HeapLang

open Iris Iris.BI Iris.ProofMode Iris.Std Iris.Algebra ORA NoStepIndex
open Iris.ProgramLogic
open Iris.ProgramLogic.PrimStep (primStep)
open Ordinals (Ordinal)

universe v v₁ v₂

/-! ## The heap and the thread map in a base -/

/-- The base `B` has HeapLang's heap, whose values are `Option Val` (`none` for a freed
location). -/
abbrev HeapLangIn (B : Type v) [UCMRA B] : Type v := HeapIn Loc (Option Val) HeapF B

/-- The algebra of the thread map: a ghost map from the threads to their expressions. A
definition, so that instance search does not take it for a heap (`HeapR`), whose algebra it
shares. -/
def ThreadMapR : Type := GhostMapR ThreadId Exp ThreadMap

/-- Found in one step. -/
instance ThreadMapR.instUCMRA : UCMRA ThreadMapR := by unfold ThreadMapR; infer_instance

/-- The base `B` holds HeapLang's thread map. The base is of any universe, so that the factors of
a product base are of theirs. -/
class ThreadMapIn (B : Type v) [UCMRA B] extends Component ThreadMapR B

namespace ThreadMapIn

/-- The thread map is a base. -/
instance refl : ThreadMapIn ThreadMapR where
  toComponent := Component.refl

/-- The thread map in the first factor of a product of bases. -/
instance left {B₁ : Type v₁} {B₂ : Type v₂} [UCMRA B₁] [UCMRA B₂] [ThreadMapIn B₁] :
    ThreadMapIn (B₁ × B₂) where
  toComponent := Component.left

/-- The thread map in the second factor of a product of bases. -/
instance right {B₁ : Type v₁} {B₂ : Type v₂} [UCMRA B₁] [UCMRA B₂] [ThreadMapIn B₂] :
    ThreadMapIn (B₁ × B₂) where
  toComponent := Component.right

/-- The thread map of the base, as a ghost map. -/
@[instance_reducible] def threads {B : Type v} [UCMRA B] [ThreadMapIn B] :
    Component (GhostMapR ThreadId Exp ThreadMap) B :=
  toComponent

end ThreadMapIn

/-! ## The authority of the thread map and the tokens of the threads -/

section Threads

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [ThreadMapIn B]

/-- The authority of the thread map at the pool `tp`: its whole authority at the pool as a map. -/
def threadMapAuth (tp : ThreadPool Exp) : iProp B GF :=
  ghostMapAuthAt ThreadMapIn.threads (.own 1) (ThreadPool.toMap tp)

/-- Exact ownership of thread `i`'s expression: `e` in the context `C`. -/
def threadExpr (i : ThreadId) (C : List ECtxItem) (e : Exp) : iProp B GF :=
  ghostMapElemAt ThreadMapIn.threads (.own 1) i (fill C e)

/-- The authority of the thread map lives in the base. -/
instance threadMapAuth_hasRank (tp : ThreadPool Exp) :
    HasRank (threadMapAuth tp : iProp B GF) Rank.zero := by
  unfold threadMapAuth; infer_instance

/-- The token of a thread lives in the base. -/
instance threadExpr_hasRank (i : ThreadId) (C : List ECtxItem) (e : Exp) :
    HasRank (threadExpr i C e : iProp B GF) Rank.zero := by
  unfold threadExpr; infer_instance

end Threads

end HeapLang

/-! ## The notation: `Lantana.HeapLangNotation` -/

namespace HeapLangNotation
open Iris

/-- `l ↦{dq} v`: the fraction `dq` of the location `l`, which holds the value `v`. -/
scoped notation:50 l:50 " ↦{" dq "} " v:50 => pointsTo l dq (some v)
/-- `l ↦ v`: the location `l` holds the value `v`, at the whole fraction. -/
scoped notation:50 l:50 " ↦ " v:50 => pointsTo l (DFrac.own 1) (some v)
/-- `l ↦□ v`: the location `l` holds the value `v` for ever, at the discarded fraction; it is
persistent. -/
scoped notation:50 l:50 " ↦□ " v:50 => pointsTo l DFrac.discard (some v)
/-- `l ↦# n`: the location `l` holds the literal `n` (an integer, a boolean, a location, …), at
the whole fraction. -/
scoped notation:50 l:50 " ↦# " n:50 => pointsTo l (DFrac.own 1) (some (HeapLang.Val.lit n))

/-- `exits v @ i`: thread `i` has returned the value `v`. -/
scoped notation:20 "exits " v:max " @ " i:max => HeapLang.threadExpr i [] (HeapLang.Exp.ofVal v)

/-! The printing of HeapLang's programs matches the operators and the unit literal by short names
(`BinOp.plus`, `BaseLit.unit`), which resolve where this namespace, exporting them, is open. -/

export HeapLang (BinOp.plus BinOp.offset BinOp.minus BinOp.mult BinOp.tdiv BinOp.tmod
  BinOp.and BinOp.or BinOp.xor BinOp.shiftl BinOp.shiftr BinOp.le BinOp.lt BinOp.eq
  UnOp.neg UnOp.minus BaseLit.unit)

end HeapLangNotation

namespace HeapLang

open Iris Iris.BI Iris.ProofMode Iris.Std Iris.Algebra ORA NoStepIndex
open Iris.ProgramLogic
open Iris.ProgramLogic.PrimStep (primStep)
open HeapLangNotation

/-! ## The laws of the thread map -/

section ThreadMap

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [ThreadMapIn B]

/-- The token of a filled expression is the token of the expression in the longer context. -/
theorem threadExpr_fill (i : ThreadId) (C D : List ECtxItem) (e : Exp) :
    threadExpr i C (fill D e) ⊣⊢ (threadExpr i (D ++ C) e : iProp B GF) := by
  unfold threadExpr
  rw [EctxItemLanguage.fill_append]
  exact .rfl

/-- The token of a thread is its expression in the pool. -/
theorem threadMapAuth_lookup (tp : ThreadPool Exp) (i : ThreadId) (C : List ECtxItem)
    (e : Exp) :
    threadMapAuth tp ∗ threadExpr i C e ⊢ (⌜tp[i]? = some (fill C e)⌝ : iProp B GF) :=
  ghostMapAt_lookup.trans <| pure_mono fun h => by rwa [ThreadPool.get?_toMap] at h

/-- The context of a redex in the pool is unique. -/
theorem ctx_eq_of_primStep {tp : ThreadPool Exp} {i : ThreadId} {C K : List ECtxItem} {e : Exp}
    {σ : State} {es : List Empty} {e' : Exp} {σ' : State} {efs : List Exp}
    (hs : primStep (e, σ) es (e', σ', efs))
    (hC : tp[i]? = some (fill C e)) (hK : tp[i]? = some (fill K e)) : C = K :=
  Lantana.EctxItemLanguage.fill_ctx_step_inj hs (Option.some.inj (hC.symm.trans hK))

/-- The context of the token of a thread that steps is the context of its redex in the pool. -/
theorem threadExpr_ctx (tp : ThreadPool Exp) (i : ThreadId) (C K : List ECtxItem) (e : Exp)
    {σ : State} {es : List Empty} {e' : Exp} {σ' : State} {efs : List Exp}
    (hK : tp[i]? = some (fill K e)) (hs : primStep (e, σ) es (e', σ', efs)) :
    threadMapAuth tp ∗ threadExpr i C e ⊢ (⌜C = K⌝ : iProp B GF) := by
  iintro H
  ihave %hC := threadMapAuth_lookup tp i C e $$ H
  ipureintro
  exact ctx_eq_of_primStep hs hC hK

/-- A step of thread `i` updates its token and its expression in the pool together. -/
theorem threadMapAuth_update (tp : ThreadPool Exp) (i : ThreadId) (C : List ECtxItem)
    (e e' : Exp) :
    threadMapAuth tp ∗ threadExpr i C e ⊢
      (|==> (threadMapAuth (tp.set i (fill C e')) ∗ threadExpr i C e') : iProp B GF) := by
  iintro ⟨Ha, Hf⟩
  ihave %h : ⌜tp[i]? = some (fill C e)⌝ $$ [Ha Hf]
  · iapply threadMapAuth_lookup
    iframe
  unfold threadMapAuth threadExpr
  imod ghostMapAt_update (fill C e') $$ [$Ha $Hf] with ⟨Ha, Hf⟩
  imodintro
  iframe Hf
  rw [ThreadPool.toMap_set (List.getElem?_eq_some_iff.mp h).1]
  iexact Ha

/-- A fork appends a thread to the pool and gives its token. -/
theorem threadMapAuth_fork (tp : ThreadPool Exp) (e : Exp) :
    threadMapAuth tp ⊢
      (|==> (threadMapAuth (tp ++ [e]) ∗ threadExpr tp.length [] e) : iProp B GF) := by
  unfold threadMapAuth threadExpr
  rw [ThreadPool.toMap_append_singleton, EctxItemLanguage.fill_nil]
  exact ghostMapAt_insert tp.length e (ThreadPool.get?_toMap_length tp)

end ThreadMap

/-! ## The program parameters -/

section Program

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [HeapLangIn B]
  [ThreadMapIn B]

/-- HeapLang's program parameters: the state interpretation is the heap interpretation of the
state's heap with the authority of the thread map at the pool, and ignores the events, of which
there are none; forked threads have the postcondition `True`. -/
instance heapLangLProgramG : LProgramG B GF Exp State Empty Val where
  stateInterp σ _ tp := iprop(heapInterp (H := HeapF) σ.heap ∗ threadMapAuth tp)
  forkPost _ _ := iprop(True)

/-- The state interpretation, unfolded: the proof mode takes it apart after this rewrite. -/
theorem stateInterp_eq (σ : State) (es : List Empty) (tp : ThreadPool Exp) :
    stateInterp (B := B) (GF := GF) σ es tp =
      iprop(heapInterp (H := HeapF) σ.heap ∗ threadMapAuth tp) :=
  rfl

/-- The state interpretation lives in the base. -/
instance stateInterp_hasRank (σ : State) (es : List Empty) (tp : ThreadPool Exp) :
    HasRank (stateInterp (B := B) (GF := GF) σ es tp) Rank.zero := by
  rw [stateInterp_eq]; infer_instance

/-- HeapLang's program parameters fit at the least rank. -/
instance heapLangLProgramRank : LProgramRank B GF Exp State Empty Val Rank.zero where
  fits_stateInterp _ _ _ := HasRank.fits
  fits_forkPost _ _ := fits_true _

/-! ## What the state interpretation says of the tokens and the points-to -/

/-- The token of a thread is its expression in the pool of the state interpretation. -/
theorem threadExpr_read (σ : State) (es : List Empty) (tp : ThreadPool Exp) (i : ThreadId)
    (C : List ECtxItem) (e : Exp) :
    stateInterp σ es tp ⊢ threadExpr i C e -∗ (⌜tp[i]? = some (fill C e)⌝ : iProp B GF) := by
  rw [stateInterp_eq]
  iintro ⟨-, Ha⟩ Hf
  iapply threadMapAuth_lookup
  iframe

/-- A points-to holds in the state. -/
theorem pointsTo_stateInterp (σ : State) (es : List Empty) (tp : ThreadPool Exp) (l : Loc)
    (dq : DFrac) (v : Val) :
    stateInterp σ es tp ∗ l ↦{dq} v ⊢ (⌜PointsToSat l dq v σ tp⌝ : iProp B GF) := by
  rw [stateInterp_eq]
  iintro ⟨⟨Hh, -⟩, Hl⟩
  ihave %h := pointsTo_lookup $$ [$Hh $Hl]
  ipureintro
  exact h

/-- The token of a thread holds in the pool. -/
theorem threadExpr_stateInterp (σ : State) (es : List Empty) (tp : ThreadPool Exp)
    (i : ThreadId) (C : List ECtxItem) (e : Exp) :
    stateInterp σ es tp ∗ threadExpr i C e ⊢ (⌜ThreadExprSat i C e σ tp⌝ : iProp B GF) := by
  iintro ⟨Hσ, Hf⟩
  ihave %h := threadExpr_read σ es tp i C e $$ Hσ Hf
  ipureintro
  exact threadExprSat_iff.mpr h

end Program

/-! ## Crashes: no thread of HeapLang crashes -/

/-- Every step of a thread of HeapLang keeps the crashed threads: none is crashed. -/
theorem keepsCrashed (i : ThreadId) (e : Exp) : KeepsCrashed (Ectx := List ECtxItem) i e :=
  KeepsCrashed.of_never not_crashed i e

/-- A crashed thread of HeapLang stays crashed: none is crashed. -/
theorem staysCrashed (i : ThreadId) (ρ₁ ρ₂ : Cfg Exp State) : Cfg.StaysCrashed i ρ₁ ρ₂ :=
  Cfg.staysCrashed_of_never not_crashed i ρ₁ ρ₂

/-! ## The bill of a step -/

section Bill

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [Model.ModelIn Idx B]

/-- What a step takes: the bill of the thread with one unit of fuel for each of its obligations,
and witnesses. -/
abbrev stepPre (i : ThreadId) (D R : OblIds) : iProp B GF :=
  iprop(thCarriers i D ∗ Obl.fuels D 1 ∗ Wit.layers R)

/-- What a step gives back: the bill, the witnesses' credits. -/
abbrev stepPost (i : ThreadId) (D R : OblIds) : iProp B GF :=
  iprop(thCarriers i D ∗ Wit.creds R)

end Bill

/-! ## Initial resources -/

section Init

/-- The initial element of the thread map: the whole authority of the pool `tp` and the whole
fragment of each of its threads. -/
def threadMapInit (tp : ThreadPool Exp) : ThreadMapR :=
  HeapView.Auth (.own 1)
      (Std.PartialMap.map (fun e : Exp => toAgree (⟨e⟩ : DiscreteO Exp)) (ThreadPool.toMap tp)) •
    [^ op map] j ↦ e ∈ ThreadPool.toMap tp, HeapView.Frag j (.own 1) (toAgree (⟨e⟩ : DiscreteO Exp))

/-- The initial element is valid: it is an update of the whole authority of the empty map. -/
theorem threadMapInit_valid (tp : ThreadPool Exp) : ✓ threadMapInit tp := by
  have hu := update_big_alloc
    (Std.PartialMap.map (fun e : Exp => toAgree (⟨e⟩ : DiscreteO Exp)) (∅ : ThreadMap Exp))
    (Std.PartialMap.map (fun e : Exp => toAgree (⟨e⟩ : DiscreteO Exp)) (ThreadPool.toMap tp))
    (DFrac.own 1) (LawfulPartialMap.disjoint_map (LawfulPartialMap.disjoint_empty_right _))
    DFrac.valid_own_one (LawfulPartialMap.all_map fun _ _ => Agree.toAgree_valid)
  rw [← LawfulPartialMap.map_union, LawfulPartialMap.union_empty_right,
    BigOpM.bigOpM_map_eq] at hu
  exact valid_iff_validN.mpr fun n =>
    hu n none (valid_iff_validN.mp (ghostMapAt_init_valid (K := ThreadId) (H := ThreadMap)) n)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-- The initial element gives the authority of the thread map at the pool `tp` and the token of
each of its threads. -/
theorem ownBaseIn_threadMapInit [ThreadMapIn B] (tp : ThreadPool Exp) :
    (ownBaseIn (threadMapInit tp) : iProp B GF) ⊢
      threadMapAuth tp ∗ [∗list] j ↦ e ∈ tp, threadExpr j [] e := by
  refine ownOf_op.1.trans (sep_mono_right ((ownOf_bigOpM _ _).1.trans ?_))
  refine (BigSepM.bigSepM_map_seq (M' := ThreadMap) (start := 0) (l := tp)).1.trans ?_
  simp only [Nat.zero_add]
  exact .rfl

/-- The initial resources of the thread map in a base: an element of the base, valid, whose
ownership gives the authority of the thread map at the pool `tp` and the token of each of its
threads (`ownBaseIn_threadMapInit`). A base with other cells composes their initial elements
with `threadMapInit`, as `exists_heapLang_init` does. -/
theorem exists_threadMap_init [ThreadMapIn B] (tp : ThreadPool Exp) :
    ∃ b : B, ✓ b ∧ ((ownBase b : iProp B GF) ⊢
      threadMapAuth tp ∗ [∗list] j ↦ e ∈ tp, threadExpr j [] e) :=
  ⟨ThreadMapIn.toComponent.inj (threadMapInit tp),
    Component.valid_inj_iff.2 (threadMapInit_valid tp), ownBaseIn_threadMapInit tp⟩

/-- The initial resources of HeapLang's state, in a base whose first factors are the heap and the
thread map and whose rest `B'` starts from the valid element `b'`: an element of the base, valid,
whose ownership gives the state interpretation at the state `σ` and the pool `tp`, the whole
points-to of the distinct allocated locations `ls` of `σ`, the token of each thread of `tp`, and
`b'`. -/
theorem exists_heapLang_init {B' : Type 2} [UCMRA B'] {b' : B'} (σ : State)
    (tp : ThreadPool Exp) {ls : List Loc} (hnd : ls.Nodup) (hls : ∀ l ∈ ls, σ.get? l ≠ none)
    (hb' : ✓ b') :
    ∃ b : HeapR Loc (Option Val) HeapF × ThreadMapR × B', ✓ b ∧
      ((ownBase b : iProp (HeapR Loc (Option Val) HeapF × ThreadMapR × B') GF) ⊢
        stateInterp σ [] tp ∗
          ([∗list] l ∈ ls, ∃ v, ⌜σ.get? l = some v⌝ ∗ pointsTo l (.own 1) v) ∗
          ([∗list] j ↦ e ∈ tp, threadExpr j [] e) ∗ ownBaseIn b') := by
  have hv : ✓ ((threadMapInit tp, b') : ThreadMapR × B') := ⟨threadMapInit_valid tp, hb'⟩
  obtain ⟨b, hb, hinit⟩ := exists_heap_init (GF := GF) (H := HeapF) σ.heap hnd hls hv
  refine ⟨b, hb, hinit.trans ?_⟩
  rw [stateInterp_eq]
  iintro ⟨Hh, Hls, Ht⟩
  icases (ownOf_pair _ _).1 $$ Ht with ⟨Ht, Hb'⟩
  icases ownBaseIn_threadMapInit tp $$ Ht with ⟨Ha, HT⟩
  iframe

/-- The pieces of the initial threads that the adequacy theorems hand, for HeapLang: no thread
is crashed, so every thread gets its running handle, its empty children and its empty bill. -/
theorem init_threads {Idx : Type} [Model.ModelIn Idx B] (σ : State) (tp : ThreadPool Exp) :
    ([∗list] j ∈ List.range tp.length,
        (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) ⊢@{iProp B GF}
      [∗list] j ∈ List.range tp.length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅ :=
  BigSepL.bigSepL_mono fun {_ j} _ => by
    iintro ⟨H, Hc⟩
    iframe Hc
    iapply H
    ipureintro
    exact fun ⟨e, _, hc⟩ => not_crashed e σ hc

end Init

end HeapLang

end Lantana

end

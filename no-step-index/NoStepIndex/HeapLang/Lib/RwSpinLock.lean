module

public import NoStepIndex.HeapLang.Lib.RwLock
public import NoStepIndex.Model.Ghost.Named
public import Iris.Algebra.Auth
public import Iris.Algebra.LeibnizMultiSet
public import Iris.Std.GenMultiSetsInstances

/-! # A reader-writer spin lock

Iris-Lean's reader-writer spin lock (`Iris.HeapLang.Lib.RwSpinLock`) at a signature `S` whose base
has its ghost state `RwSpinLockR`, `[Component (GenMap RwSpinLockR) S.Base]`: a lock is a cell
that holds the number of the readers, or `-1` while the writer holds it. A reader enters by a
compare and exchange from `n ≥ 0` to `n + 1` and leaves by a fetch and add of `-1`; the writer
enters by a compare and exchange from `0` to `-1` and leaves by storing `0`; `acquireReader` and
`acquireWriter` try until they succeed.

The ghost state is Iris-Lean's, the authority over the multiset of the fractions that the readers
hold, `Auth (LeibnizMultiSet ReaderFracs)`, owned by name in the base (`own γ a`, of the rank `0`):
a reader of the fraction `q` holds `◯ {q}` (`readerLocked γ q`), and the writer three quarters of
the authority over no reader (`writerLocked γ`), whose last quarter the invariant keeps.

The lock protects a family of codes `Φ`. The body of its invariant, `rwStateInv γ l Φ`, is the code
of "the cell `l` holds `-1` and the writer holds the lock, or it holds the number of the readers,
whose fractions complete `q` to `1`, with `Φ q`", written as the proposition it means, an
abbreviation, so that what it means is found from what each `Φ q` means. The handle
`isRwLock γ lk Φ` is that invariant, in the namespace `rwLockN`, for the cell of `lk`, with the fact
that the family is fractional at every knowledge: a pure proposition, where Iris-Lean keeps
`▷ internalFractional Φ`, as there is no later to put it under and no `isRwLock_iff` to carry it
along. A reader takes half of the fraction in the invariant and a writer the whole, `Φ 1`.

The specifications are Iris-Lean's, as triples at the knowledge `G` at which they take what the
codes mean; the loops of `acquireReader` and `acquireWriter` are proved by the coinduction of the
weakest precondition (`wp_cofix`), in the place of Löb induction. The spin lock is an instance of
the interface of a reader-writer lock (`instRwLock`).

Iris-Lean's `RwSpinLockF` and `RwSpinLockG` have no counterpart: the ghost state is first-order, a
member of the base. Nor have `instReaderLockedTimeless` and `instWriterLockedTimeless` (the tokens
have a rank, `readerLocked_hasRank`, `writerLocked_hasRank`), `rwStateInv_mono` and `isRwLock_iff`
(there is no contractivity to prove), and `rwStateInv_readLocked` and `rwStateInv_unlocked`: the
invariant is closed where it is opened, at what its code means.

## Main statements
`newlock_spec`, `tryAcquireReader_spec`, `acquireReader_spec`, `releaseReader_spec`,
`tryAcquireWriter_spec`, `acquireWriter_spec`, `releaseWriter_spec`, `instRwLock` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.RwSpinLock
open Iris Iris.BI Iris.ProofMode ORA Iris.Std LeibnizMultiSet FiniteMultiSet
open Iris.HeapLang (Loc Val BaseLit)
open HeapLangNotation
open Formula
open scoped Sig

/-- Make a lock: a cell at `0`, no reader and no writer. -/
def newlock : Val := hl_val(λ _, ref(#0))

/-- Try once to take a fraction of the lock as a reader: add one reader if no writer holds it. -/
def tryAcquireReader : Val :=
  hl_val(λ l, let n := !l; if #0 ≤ n then cas(l, n, n + #1) else #false)

/-- Take a fraction of the lock as a reader, trying until no writer holds it. -/
def acquireReader : Val :=
  hl_val(rec acquire l := if &tryAcquireReader l then #() else acquire l)

/-- Give a fraction of the lock back as a reader: remove one reader. -/
def releaseReader : Val := hl_val(λ l, faa(l, #(-1 : Int)); #())

/-- Try once to take the lock as the writer: from no reader to the writer. -/
def tryAcquireWriter : Val := hl_val(λ l, cas(l, #0, #(-1 : Int)))

/-- Take the lock as the writer, trying until it is free. -/
def acquireWriter : Val :=
  hl_val(rec acquire l := if &tryAcquireWriter l then #() else acquire l)

/-- Give the lock back as the writer: no reader and no writer. -/
def releaseWriter : Val := hl_val(λ l, l ← #0)

/-- The fractions of the readers: a multiset of fractions. -/
abbrev ReaderFracs := ListPerm Qp

/-- The ghost state of a lock: the authority over the multiset of the fractions of the readers. -/
abbrev RwSpinLockR := Auth (LeibnizMultiSet ReaderFracs)

/-- The namespace of the invariants of the reader-writer spin locks (Iris-Lean's `rwLockN`). -/
abbrev rwLockN : Namespace := nroot.@"rw_lock"

section Predicates

variable {S : Sig} [Component (GenMap RwSpinLockR) S.Base]

/-- Ownership of `a` under the name `γ`. -/
abbrev own (γ : GName) (a : RwSpinLockR) : S.iProp := ownBaseNamed γ a

/-- The body of the invariant of the lock of the cell `l`, which protects `Φ`: the cell holds `-1`
and the writer holds the lock, the authority keeping a quarter of it; or the cell holds the number
`z ≥ 0` of the readers, the authority holds the multiset `g` of their fractions, and `Φ q` is in
the invariant, for the fraction `q` that the readers' fractions complete to `1`. -/
abbrev rwStateInv (γ : GName) (l : Loc) (Φ : Qp → S.Code) : S.Code :=
  code(∃ z : Int, l ↦ hl_val(#z) ∗
    (⌜z = -1⌝ ∗ own γ (●{.own Qp.quarter} (.ofSet ∅))
     ∨ ⌜0 ≤ z⌝ ∗ ∃ (q : Qp) (g : ReaderFracs),
         own γ (● .ofSet g) ∗ ⌜size g = z.toNat⌝ ∗ ⌜fold Qp.add q g = 1⌝ ∗ Φ q))

/-- The lock `lk`, of the name `γ`, protects the family `Φ`, fractional at every knowledge: the
invariant of its cell. -/
def isRwLock (γ : GName) (lk : Val) (Φ : Qp → S.Code) : S.iProp :=
  iprop(⌜∀ G, Fractional fun q => (Φ q).pred G⌝ ∗
    ∃ l : Loc, ⌜lk = hl_val(#l)⌝ ∗ inv rwLockN (rwStateInv γ l Φ))

/-- The handle is persistent. -/
instance isRwLock_persistent (γ : GName) (lk : Val) (Φ : Qp → S.Code) :
    Persistent (isRwLock γ lk Φ) := by
  unfold isRwLock; infer_instance

/-- The handle has a code, found from its definition: a code stores it under its name. -/
instance isRwLock_hasCode (γ : GName) (lk : Val) (Φ : Qp → S.Code) :
    HasCode S.level (isRwLock γ lk Φ) := by
  unfold isRwLock; infer_instance

/-- A reader holds the fraction `q` of the lock of the name `γ`: `q` in the multiset. An
abbreviation, so that the ownership frames it. -/
abbrev readerLocked (γ : GName) (q : Qp) : S.iProp := own γ (◯ .ofSet {q})

/-- The writer holds the lock of the name `γ`: three quarters of the authority over no reader. An
abbreviation, so that the ownership frames it. -/
abbrev writerLocked (γ : GName) : S.iProp := own γ (●{.own Qp.threeQuarters} .ofSet ∅)

/-- The token of a reader has the rank `0`. -/
instance readerLocked_hasRank (γ : GName) (q : Qp) :
    HasRank (readerLocked (S := S) γ q) Rank.zero := by
  unfold readerLocked; infer_instance

/-- The token of the writer has the rank `0`. -/
instance writerLocked_hasRank (γ : GName) : HasRank (writerLocked (S := S) γ) Rank.zero := by
  unfold writerLocked; infer_instance

/-! ## Ghost-state lemmas for the readers' fractions -/

/-- A fraction of the readers below an authority is in its multiset. -/
theorem auth_valid_singleton {dq : DFrac} {v : Qp} {g : ReaderFracs}
    (h : ✓ ((●{dq} .ofSet g : RwSpinLockR) • ◯ LeibnizMultiSet.ofSet {v})) : v ∈ g :=
  singleton_subset_iff.mp (included_iff_subset.mp (Auth.both_dfrac_valid_discrete.mp h).2.1)

/-- Owning two elements at once gives the validity of their composition. -/
private theorem own_op_valid {γ : GName} {a₁ a₂ : RwSpinLockR} :
    own (S := S) γ a₁ ∗ own γ a₂ ⊢ ⌜✓ (a₁ • a₂)⌝ :=
  ownNamed_op.2.trans ownNamed_valid

/-- A reader's fraction owned beside an authority is in its multiset. -/
theorem own_auth_singleton_2 {γ : GName} {dq : DFrac} {v : Qp} {g : ReaderFracs} :
    own (S := S) γ (●{dq} .ofSet g) ∗ own γ (◯ .ofSet {v}) ⊢ ⌜v ∈ g⌝ :=
  own_op_valid.trans (pure_mono auth_valid_singleton)

/-- Two parts of the authority whose fractions sum above `1` are not owned at once. -/
private theorem own_auth_auth_false {γ : GName} {q₁ q₂ : Qp} {g₁ g₂ : ReaderFracs}
    (h : ¬ (q₁ + q₂).val ≤ 1) :
    own (S := S) γ (●{.own q₁} .ofSet g₁) ∗ own γ (●{.own q₂} .ofSet g₂) ⊢ False :=
  own_op_valid.trans <| pure_elim' fun hv => by
    rw [Auth.auth_dfrac_op_valid, DFrac.op_own, DFrac.valid_own] at hv
    grind

/-- The authority over no reader is the quarter that the invariant keeps while the writer holds
the lock, and the token of the writer. -/
private theorem own_auth_empty {γ : GName} :
    own (S := S) γ (● LeibnizMultiSet.ofSet ∅) ⊣⊢
      own γ (●{.own Qp.quarter} .ofSet ∅) ∗ writerLocked γ := by
  have h : (● LeibnizMultiSet.ofSet (∅ : ReaderFracs) : RwSpinLockR) =
      (●{.own Qp.quarter} LeibnizMultiSet.ofSet (∅ : ReaderFracs) : RwSpinLockR) •
        ●{.own Qp.threeQuarters} LeibnizMultiSet.ofSet ∅ := by
    rw [← Auth.auth_dfrac_op, DFrac.op_own, Qp.quarter_add_threeQuarters]
  rw [h]
  exact ownNamed_op

/-- The token of the writer is held once. -/
theorem writerLocked_exclusive (γ : GName) :
    writerLocked (S := S) γ ∗ writerLocked γ ⊢ False :=
  own_auth_auth_false (by grind)

/-- The writer and a reader do not hold the lock at once. -/
theorem writerLocked_not_readerLocked (γ : GName) (q : Qp) :
    writerLocked (S := S) γ ∗ readerLocked γ q ⊢ False :=
  own_auth_singleton_2.trans <| pure_elim' fun h => by simp at h

end Predicates

section Specs

variable {S : Sig} [Component (GenMap RwSpinLockR) S.Base] {G : S.Know}

/-- Making a lock takes what the whole of a fractional family means and gives the handle. -/
theorem newlock_spec (Φ : Qp → S.Code) {P : Qp → S.Know → S.iProp} [∀ q, (Φ q).Means (P q)]
    [hP : ∀ G', Fractional fun q => P q G'] :
    {{ P 1 G }} hl(&newlock #()) @ G ; ⊤ {{ lk γ, RET lk; isRwLock γ lk Φ }} := by
  wp_start
  iintro %Ψ HP HΨ
  wp_rec
  imod ownBaseNamed_alloc (a := (● .ofSet ∅ : RwSpinLockR)) (Auth.auth_valid.mpr trivial)
    with ⟨%γ, Hγ⟩
  wp_alloc l with Hl
  imod Sig.inv_alloc rwLockN (rwStateInv γ l Φ) $$ [Hl Hγ HP] with #Hinv
  · iexists 0
    iframe Hl
    iright
    isplitr
    · ipureintro; omega
    iexists 1, ∅
    iframe Hγ HP
    ipureintro
    exact ⟨size_empty, fold_empty⟩
  iapply HΨ $$ %_ %γ
  unfold isRwLock
  imodintro
  isplitr
  · ipureintro
    intro G'
    simpa only [Code.Means.pred_eq] using hP G'
  iexists l
  iframe Hinv
  ipureintro; rfl

/-- Trying once to take a fraction of the lock as a reader gives a token of a reader and what its
fraction means if it succeeds. -/
theorem tryAcquireReader_spec (γ : GName) (lk : Val) (Φ : Qp → S.Code)
    {P : Qp → S.Know → S.iProp} [∀ q, (Φ q).Means (P q)] :
    {{ isRwLock γ lk Φ }} hl(&tryAcquireReader &lk) @ G ; ⊤
    {{ (b : Bool), RET hl_val(#b); if b then ∃ q, readerLocked γ q ∗ P q G else True }} := by
  wp_start
  unfold isRwLock
  iintro %Ψ ⟨%hfrac, %l, %rfl, #Hinv⟩ HΨ
  wp_rec
  wp_bind (!_)
  iinv Hinv with ⟨%z, Hl, Hz⟩ Hclose
  wp_load
  imod Hclose $$ [Hl Hz] with -
  · iexists z; iframe
  imodintro
  by_cases hle : (0 : Int) ≤ z
  · wp_pures
    wp_bind (cmpXchg(_, _, _))
    iinv Hinv with ⟨%z', Hl, Hz⟩ Hclose
    wp_cmpxchg with hsuc hfail
    · obtain rfl : z = z' := by
        simp only [Val.lit.injEq, BaseLit.int.injEq] at hsuc; omega
      icases Hz with (⟨%hneg, -⟩ | ⟨-, %q, %g, Hauth, %hsize, %hfold, HΦ⟩)
      · omega
      have hP : Fractional fun q => P q G := by
        simpa only [Code.Means.pred_eq] using hfrac G
      have hsplit : P q G ⊢ P q.half G ∗ P q.half G := by
        have h := (hP.fractional q.half q.half).1
        rwa [Qp.half_add_half] at h
      icases hsplit $$ HΦ with ⟨HΦ, HΦgive⟩
      have hupd : (● LeibnizMultiSet.ofSet g : RwSpinLockR) ~~>
          (● LeibnizMultiSet.ofSet (g ⊎ {q.half})) • ◯ LeibnizMultiSet.ofSet {q.half} := by
        refine Auth.auth_update_alloc ?_
        have h := localUpdate_alloc (X := g) (Y := (∅ : ReaderFracs)) (X' := {q.half})
        rwa [disjUnion_empty_left] at h
      imod ownNamed_update hupd $$ Hauth with Hγ
      icases ownNamed_op.1 $$ Hγ with ⟨Hauth, Hview⟩
      imod Hclose $$ [Hl Hauth HΦ] with -
      · iexists z + 1
        iframe Hl
        iright
        isplitr
        · ipureintro; omega
        iexists q.half, g ⊎ {q.half}
        iframe Hauth HΦ
        ipureintro
        constructor
        · rw [size_disjUnion, size_singleton, hsize]; omega
        · rwa [fold_disjUnion (f := Qp.add) fun x y z => Qp.add_left_comm y x z, fold_singleton,
            show Qp.add q.half q.half = q from Qp.half_add_half q]
      imodintro
      wp_pures
      iapply HΨ
      simp only [↓reduceIte]
      iexists q.half
      iframe
    · imod Hclose $$ [Hl Hz] with -
      · iexists z'; iframe
      imodintro
      wp_pures
      iapply HΨ
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
  · wp_pures
    iapply HΨ
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial

/-- Taking a fraction of the lock as a reader gives a token of a reader and what its fraction
means. -/
theorem acquireReader_spec (γ : GName) (lk : Val) (Φ : Qp → S.Code) {P : Qp → S.Know → S.iProp}
    [∀ q, (Φ q).Means (P q)] :
    {{ isRwLock γ lk Φ }} hl(&acquireReader &lk) @ G ; ⊤
    {{ (q : Qp), RET hl_val(#()); readerLocked γ q ∗ P q G }} := by
  wp_start
  iintro %Ψ #Hlock HΨ
  wp_cofix as IH
  wp_rec
  wp_apply tryAcquireReader_spec $$ Hlock with %b Hb
  cases b
  · wp_pure
    iapply IH $$ HΨ
  · wp_pure
    simp only [↓reduceIte]
    icases Hb with ⟨%q, Hlocked, HΦ⟩
    iapply HΨ $$ %q
    iframe

/-- Giving a fraction of the lock back as a reader takes its token and what it means. -/
theorem releaseReader_spec (γ : GName) (lk : Val) (Φ : Qp → S.Code) (q : Qp)
    {P : Qp → S.Know → S.iProp} [∀ q, (Φ q).Means (P q)] :
    {{ isRwLock γ lk Φ ∗ readerLocked γ q ∗ P q G }} hl(&releaseReader &lk) @ G ; ⊤
    {{ RET hl_val(#()); True }} := by
  wp_start
  unfold isRwLock
  iintro %Ψ ⟨⟨%hfrac, %l, %rfl, #Hinv⟩, Hlocked, HΦ⟩ HΨ
  wp_rec
  wp_bind (faa(_, _))
  iinv Hinv with ⟨%z, Hl, Hz⟩ Hclose
  wp_faa
  icases Hz with (⟨-, Hempty⟩ | ⟨%hge, %q', %g, Hauth, %hsize, %hfold, HΦ'⟩)
  · iexfalso
    ihave %hmem := own_auth_singleton_2 $$ [$Hempty $Hlocked]
    simp at hmem
  ihave %hmem := own_auth_singleton_2 $$ [$Hauth $Hlocked]
  ihave Hown := ownNamed_op.2 $$ [$Hauth $Hlocked]
  have hupd : ((● LeibnizMultiSet.ofSet g : RwSpinLockR) • ◯ LeibnizMultiSet.ofSet {q}) ~~>
      ● LeibnizMultiSet.ofSet (g \ {q}) := by
    refine Auth.auth_update_dealloc ?_
    have h := localUpdate_dealloc (X := g) (X' := {q}) subset_refl
    rwa [difference_self] at h
  imod ownNamed_update hupd $$ Hown with Hauth
  have hP : Fractional fun q => P q G := by
    simpa only [Code.Means.pred_eq] using hfrac G
  ihave HΦ := (hP.fractional q q').2 $$ [$HΦ $HΦ']
  imod Hclose $$ [Hl Hauth HΦ] with -
  · iexists z + -1
    iframe Hl
    iright
    have hg : size g ≠ 0 := fun h => by simp [size_eq_zero_iff.mp h] at hmem
    isplitr
    · ipureintro; omega
    iexists q + q', g \ {q}
    iframe Hauth HΦ
    ipureintro
    constructor
    · rw [size_difference (singleton_subset_iff.mpr hmem), size_singleton, hsize]; omega
    · calc fold Qp.add (Qp.add q q') (g \ {q}) = Qp.add q (fold Qp.add q' (g \ {q})) :=
            fold_comm_acc fun x y => Qp.add_left_comm x q y
        _ = fold Qp.add (fold Qp.add q' (g \ {q})) {q} := fold_singleton.symm
        _ = fold Qp.add q' ({q} ⊎ (g \ {q})) :=
            (fold_disjUnion fun x y z => Qp.add_left_comm y x z).symm
        _ = fold Qp.add q' g := congrArg _ (disjUnion_singleton_difference hmem).symm
        _ = 1 := hfold
  imodintro
  wp_pures
  iapply HΨ
  itrivial

/-- Trying once to take the lock as the writer gives the token of the writer and what the whole
family means if it succeeds. -/
theorem tryAcquireWriter_spec (γ : GName) (lk : Val) (Φ : Qp → S.Code)
    {P : Qp → S.Know → S.iProp} [∀ q, (Φ q).Means (P q)] :
    {{ isRwLock γ lk Φ }} hl(&tryAcquireWriter &lk) @ G ; ⊤
    {{ (b : Bool), RET hl_val(#b); if b then writerLocked γ ∗ P 1 G else True }} := by
  wp_start
  unfold isRwLock
  iintro %Ψ ⟨-, %l, %rfl, #Hinv⟩ HΨ
  wp_rec
  wp_bind (cmpXchg(_, _, _))
  iinv Hinv with ⟨%z, Hl, Hz⟩ Hclose
  wp_cmpxchg with hsuc hfail
  · obtain rfl : z = 0 := by
      simp only [Val.lit.injEq, BaseLit.int.injEq] at hsuc; omega
    icases Hz with (⟨%hneg, -⟩ | ⟨-, %q, %g, Hauth, %hsize, %hfold, HΦ⟩)
    · omega
    obtain rfl : g = ∅ := size_eq_zero_iff.mp (by simpa using hsize)
    rw [fold_empty] at hfold
    subst hfold
    icases own_auth_empty.1 $$ Hauth with ⟨Hauth, Hgive⟩
    imod Hclose $$ [Hl Hauth] with -
    · iexists -1
      iframe Hl
      ileft
      iframe
      ipureintro; rfl
    imodintro
    wp_pures
    iapply HΨ
    simp only [↓reduceIte]
    iframe
  · imod Hclose $$ [Hl Hz] with -
    · iexists z; iframe
    imodintro
    wp_pures
    iapply HΨ
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial

/-- Taking the lock as the writer gives the token of the writer and what the whole family
means. -/
theorem acquireWriter_spec (γ : GName) (lk : Val) (Φ : Qp → S.Code) {P : Qp → S.Know → S.iProp}
    [∀ q, (Φ q).Means (P q)] :
    {{ isRwLock γ lk Φ }} hl(&acquireWriter &lk) @ G ; ⊤
    {{ RET hl_val(#()); writerLocked γ ∗ P 1 G }} := by
  wp_start
  iintro %Ψ #Hlock HΨ
  wp_cofix as IH
  wp_rec
  wp_apply tryAcquireWriter_spec $$ Hlock with %b Hb
  cases b
  · wp_pure
    iapply IH $$ HΨ
  · wp_pure
    simp only [↓reduceIte]
    iapply HΨ $$ Hb

/-- Giving the lock back as the writer takes the token of the writer and what the whole family
means. -/
theorem releaseWriter_spec (γ : GName) (lk : Val) (Φ : Qp → S.Code) {P : Qp → S.Know → S.iProp}
    [∀ q, (Φ q).Means (P q)] :
    {{ isRwLock γ lk Φ ∗ writerLocked γ ∗ P 1 G }} hl(&releaseWriter &lk) @ G ; ⊤
    {{ RET hl_val(#()); True }} := by
  wp_start
  unfold isRwLock
  iintro %Ψ ⟨⟨-, %l, %rfl, #Hinv⟩, Hlocked, HΦ⟩ HΨ
  wp_rec
  iinv Hinv with ⟨%z, Hl, Hz⟩ Hclose
  wp_store
  icases Hz with (⟨-, Hquarter⟩ | ⟨-, %-, %-, Hauth, -⟩)
  · ihave Hauth := own_auth_empty.2 $$ [$Hquarter $Hlocked]
    imod Hclose $$ [Hl Hauth HΦ] with -
    · iexists 0
      iframe Hl
      iright
      isplitr
      · ipureintro; omega
      iexists 1, ∅
      iframe Hauth HΦ
      ipureintro
      exact ⟨size_empty, fold_empty⟩
    imodintro
    iapply HΨ
    itrivial
  · iexfalso
    iapply own_auth_auth_false (q₁ := 1) (by grind) $$ [$Hauth $Hlocked]

end Specs

/-- The reader-writer spin lock, an instance of the interface of a reader-writer lock. -/
@[instance_reducible] def instRwLock {S : Sig} [Component (GenMap RwSpinLockR) S.Base] :
    RwLock S where
  newlock := newlock
  acquireReader := acquireReader
  releaseReader := releaseReader
  acquireWriter := acquireWriter
  releaseWriter := releaseWriter
  name := GName
  isRwLock := isRwLock
  readerLocked := readerLocked
  writerLocked := writerLocked
  isRwLock_persistent := isRwLock_persistent
  isRwLock_hasCode := isRwLock_hasCode
  readerLocked_hasRank := readerLocked_hasRank
  writerLocked_hasRank := writerLocked_hasRank
  writerLocked_exclusive := writerLocked_exclusive
  writerLocked_not_readerLocked := writerLocked_not_readerLocked
  newlock_spec := newlock_spec
  acquireReader_spec := acquireReader_spec
  releaseReader_spec := releaseReader_spec
  acquireWriter_spec := acquireWriter_spec
  releaseWriter_spec := releaseWriter_spec

end HeapLang.RwSpinLock
end NoStepIndex

end

module

public import NoStepIndex.Examples.ProgramLogic.QueueLibrary.Programs
public import NoStepIndex.Lib.Heap.HeapTower
public import NoStepIndex.Model.InvTower.Invariants

/-! # A spin lock, opened by an accessor

The spin lock of the task queue on a cell `l` protects a resource `P`; the body of its invariant
is `lockBody l P := l ↦ #true ∨ (l ↦ #false ∗ P)`. The proofs of `acquire` and `release` open
that invariant and nothing else, so they are proved once, for every accessor of the lock
(`Lock.Access`: a persistent handle that opens `lockBody l P` under a bound at every mask that
contains its namespace), against every call specification at all hypotheses (`gwp_acquire`,
`gwp_release`). The invariant at a label `x` of rank `r` that a decoder reads as the body,
`invAt N r x`, is an accessor under every bound that contains `r` (`Access.of_invAt`), whatever
the family of labels, and is allocated there (`lockInvAt_alloc`); the task queue uses it at the
decoder of its layout. Safety only (partial `pwp`): `acquire` may spin for ever. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace QueueLibrary.Lock
open Iris Iris.BI
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation
open QueueLibrary.Programs (acquire release)

universe u

variable {I : Type u} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type u → Type u} [∀ X, UCMRA (GF X)] {U : Type u → Type u} [InvIn GF U]
  {P : IProp I B GF}

/-! ## The body of the lock invariant -/

/-- The body of the lock invariant over the cell `l`: the lock is taken, or it is free and holds
`P`. -/
def lockBody (l : Loc) (P : IProp I B GF) : IProp I B GF :=
  iprop(l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ P))

/-! ## Accessors -/

/-- An accessor of the lock over the cell `l` protecting `P`, under the bound `β` at the decoder
`d`, with the namespace `N` and the handle `R`: at every mask that contains `N`, `R` opens
`lockBody l P`, unfolded, and the body closes it. -/
structure Access (β : Bound I) (d : Label I B GF U → IProp I B GF) (N : NSet Name)
    (l : Loc) (P R : IProp I B GF) : Prop where
  /-- Opening the lock invariant at a mask that contains the namespace `N`, and closing it. -/
  acc : ∀ {E : NSet Name}, N ⊆ E → R ⊢ fupd (below β) d E (E \ N)
    iprop((l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ P)) ∗
      ((l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ P)) -∗ fupd (below β) d (E \ N) E emp))

/-! ## The rules for clients -/

section Client

variable {β : Bound I} {E N : NSet Name} {d : Label I B GF U → IProp I B GF} {l : Loc}
  {R : IProp I B GF} [Persistent R] {J : CallSpec (IProp I B GF) Name Exp Val}
  {r g : Conf (IProp I B GF) Name Exp Val → IProp I B GF} {Φ : Val → IProp I B GF}

/-- The rule of `acquire` for clients, against every call specification and at all hypotheses:
from the handle `R`, the call returns `#()` with `P`. While the lock is taken, the call spins,
by the coinduction of the weakest precondition (`gwp_cofix_map`). -/
theorem gwp_acquire (h : Access β d N l P R) (hNE : N ⊆ E) :
    iprop(R ∗ (P -∗ Φ hl_val(#()))) ⊢ gwp (below β) d J r g E hl(v(&acquire) #l) Φ := by
  refine gwp_cofix_map (α := Unit) (P := fun _ => iprop(R ∗ (P -∗ Φ hl_val(#()))))
    (E := fun _ => E) (e := fun _ => hl(v(&acquire) #l)) (Φ := fun _ => Φ)
    (fun g' _ hg _ => ?_) ()
  change iprop(R ∗ (P -∗ Φ hl_val(#()))) ⊢ gwp (below β) d J r g' E hl(v(&acquire) #l) Φ
  iintro ⟨#HR, HΦ⟩
  hl_rec
  hl_bind
  imod h.acc hNE $$ HR with ⟨(Hl | ⟨Hl, HP⟩), Hclose⟩
  · iapply gwp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    hl_pure_step
    iapply gwp_base
    iapply hg ()
    iframe HR HΦ
  · iapply gwp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    hl_pures
    hl_value
    iapply HΦ $$ HP

/-- The rule of `release` for clients, against every call specification and at all hypotheses:
from the handle `R`, the call takes `P` and returns `#()`. -/
theorem gwp_release (h : Access β d N l P R) (hNE : N ⊆ E) :
    iprop(R ∗ P ∗ Φ hl_val(#())) ⊢ gwp (below β) d J r g E hl(v(&release) #l) Φ := by
  iintro ⟨#HR, HP, HΦ⟩
  hl_rec
  imod h.acc hNE $$ HR with ⟨(Hl | ⟨Hl, -⟩), Hclose⟩
  all_goals
    iapply gwp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl HP]
    · iright; iframe
    imodintro
    iexact HΦ

end Client

/-! ## A lock in the invariant of a label -/

section Label

variable {β : Bound I} {E : NSet Name} {d : Label I B GF U → IProp I B GF} {r : I}
  {N : NSet Name} {x : LabelAt B GF U r} {l : Loc}

/-- The invariant of a label that the decoder reads as the body of the lock is an accessor of the
lock under every bound that contains its rank. -/
theorem Access.of_invAt [RankIn r β] (he : d ⟨r, x⟩ = lockBody l P) :
    Access β d N l P (invAt N r x) := by
  refine ⟨fun {E} hNE => ?_⟩
  have h := inv_acc (S := below β) (d := d) (E := E) (c := ⟨r, x⟩)
    (fun _ hk => RankIn.mem_of_eq hk) hNE
  rw [he] at h
  exact h

/-- The invariant of a label that the decoder reads as the body of the lock is allocated from a
free lock and its resource, under every bound that contains its rank. -/
theorem lockInvAt_alloc [RankIn r β] (he : d ⟨r, x⟩ = lockBody l P) (hN : PredInfinite (· ∈ N)) :
    iprop(l ↦ hl_val(#false) ∗ P) ⊢ fupd (below β) d E E (invAt N r x) := by
  have h := inv_alloc (d := d) (E := E) (c := ⟨r, x⟩) (fresh_cell (β := β) hN x)
  rw [he] at h
  unfold lockBody at h
  refine .trans ?_ h
  iintro ⟨Hl, HP⟩
  iright
  iframe Hl HP

end Label

end QueueLibrary.Lock
end NoStepIndex

end

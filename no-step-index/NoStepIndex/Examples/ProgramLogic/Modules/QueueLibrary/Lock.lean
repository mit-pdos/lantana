module

public import NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.Programs
public import NoStepIndex.Model.InvTower.Invariants

/-! # A spin lock, opened by an accessor

The spin lock of the task queue on a cell `l` protects a resource `P`; the body of its invariant
is `lockBody l P := l ↦ #true ∨ (l ↦ #false ∗ P)`. The proofs of `acquire` and `release` open
that invariant and nothing else, so they are proved once, for every accessor of the lock
(`Lock.Access`: a persistent handle that opens `lockBody l P` at every mask that contains its
names), against every call specification at all hypotheses (`gwp_acquire`, `gwp_release`). The
invariant at a label `x` that a decoder reads as the body, `invAt N r x`, is an accessor
(`Access.of_invAt`), whatever the family of labels; the task queue uses it at the decoder of its
layout. Safety only (partial `pwp`): `acquire` may spin for ever. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace QueueLibrary.Lock
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open QueueLibrary.Programs (Cfg Spec acquire release)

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

section Accessor

/-- An accessor of the lock over the cell `l` protecting `P`, over the domain `S` at the decoder
`d`, with the names `E'` and the handle `R`: at every mask that contains `E'`, `R` opens
`lockBody l P`, unfolded, and the body closes it. -/
structure Access (S : NSet (IName I)) (d : Label I B GF U → IProp I B GF) (E' : NSet (IName I))
    (l : Loc) (P R : IProp I B GF) : Prop where
  /-- Opening the lock invariant at a mask that contains the names `E'`, and closing it. -/
  acc : ∀ {E : NSet (IName I)}, NSet.Subset E' E → R ⊢ fupd S d E (NSet.diff E E')
    iprop((l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ P)) ∗
      ((l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ P)) -∗ fupd S d (NSet.diff E E') E emp))

/-- The coinduction hypothesis of `acquire` on the cell `l`: its call at the mask `E`, with the
handle `R` of the lock. -/
abbrev acquireHyp (E : NSet (IName I)) (R : IProp I B GF) (l : Loc) (P : IProp I B GF) :
    Cfg I B GF → IProp I B GF := fun a =>
  iprop(⌜a = (E, hl(v(&acquire) #l), fun v => iprop(⌜v = hl_val(#())⌝ ∗ P))⌝ ∗ R)

namespace Access

variable {S E E' : NSet (IName I)} {d : Label I B GF U → IProp I B GF} {l : Loc}
  {R : IProp I B GF} [Persistent R]

/-- One round of `acquire`: exchange `#true` into the lock; with `#true` out, call `acquire` again
by the hypothesis, after the step of the `if`; with `#false` out, `P` is taken. -/
theorem acquireHyp_pwp (h : Access S d E' l P R) (hE : NSet.Subset E' E) (a : Cfg I B GF) :
    acquireHyp E R l P a ⊢ pwp S d ∅ (acquireHyp E R l P) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #HR⟩
  subst ha
  hl_rec
  hl_bind
  imod h.acc hE $$ HR with ⟨(Hl | ⟨Hl, HP⟩), Hclose⟩
  · iapply gwp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    iapply pwp_pure_reshape_coind trivial
    isplitr
    · ipureintro; rfl
    · iexact HR
  · iapply gwp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    hl_pures
    hl_value
    isplitr
    · ipureintro; rfl
    · iexact HP

/-- `acquire` spins until the lock is free and then returns `#()` with `P` (parameterized
coinduction, at its call). -/
theorem acquire_spec (h : Access S d E' l P R) (hE : NSet.Subset E' E) :
    R ⊢ pwp S d ∅ ⊥ E hl(v(&acquire) #l) (fun v => iprop(⌜v = hl_val(#())⌝ ∗ P)) := by
  iintro #HR
  iapply pwp_pcoind (h.acquireHyp_pwp hE)
  isplitr
  · ipureintro; rfl
  · iexact HR

theorem release_spec (h : Access S d E' l P R) (hE : NSet.Subset E' E) :
    R ⊢ P -∗ pwp S d ∅ ⊥ E hl(v(&release) #l) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iintro #HR HP
  hl_rec
  imod h.acc hE $$ HR with ⟨(Hl | ⟨Hl, -⟩), Hclose⟩
  · iapply gwp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl HP]
    · iright
      isplitl [Hl]
      · iexact Hl
      · iexact HP
    imodintro
    ipureintro; rfl
  · iapply gwp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl HP]
    · iright
      isplitl [Hl]
      · iexact Hl
      · iexact HP
    imodintro
    ipureintro; rfl

end Access

end Accessor

/-! ## The rules for clients -/

section Client

variable {S E E' : NSet (IName I)} {d : Label I B GF U → IProp I B GF} {l : Loc}
  {R : IProp I B GF} [Persistent R] {J : Spec I B GF} {r g : Cfg I B GF → IProp I B GF}
  {Φ : Val → IProp I B GF}

/-- The rule of `acquire` for clients, against every call specification and at all hypotheses:
from the handle `R`, the call returns `#()` with `P`. -/
theorem gwp_acquire (h : Access S d E' l P R) (hE : NSet.Subset E' E) :
    iprop(R ∗ (P -∗ Φ hl_val(#()))) ⊢ gwp S d J r g E hl(v(&acquire) #l) Φ := by
  refine Entails.trans (?_ : _ ⊢ pwp S d ∅ ⊥ E _ Φ)
    (gwp_of_pwp_bot.trans gwp_of_empty)
  iintro ⟨#HR, H⟩
  iapply pwp_wand
  isplitl []
  · iapply h.acquire_spec hE $$ HR
  · iintro %v ⟨%hv, HP⟩
    subst hv
    iapply H $$ HP

/-- The rule of `release` for clients, against every call specification and at all hypotheses:
from the handle `R`, the call takes `P` and returns `#()`. -/
theorem gwp_release (h : Access S d E' l P R) (hE : NSet.Subset E' E) :
    iprop(R ∗ P ∗ Φ hl_val(#())) ⊢ gwp S d J r g E hl(v(&release) #l) Φ := by
  refine Entails.trans (?_ : _ ⊢ pwp S d ∅ ⊥ E _ Φ)
    (gwp_of_pwp_bot.trans gwp_of_empty)
  iintro ⟨#HR, HP, HΦ⟩
  iapply pwp_wand
  isplitl [HP]
  · iapply h.release_spec hE $$ HR HP
  · iintro %v %hv
    subst hv
    iexact HΦ

end Client

/-! ## A lock in the invariant of a label -/

section Label

variable {S E : NSet (IName I)} {d : Label I B GF U → IProp I B GF} {r : I} {N : Name → Prop}
  {x : LabelAt B GF U r} {l : Loc}

theorem Access.of_invAt (he : d ⟨r, x⟩ = lockBody l P)
    (hNS : NSet.Subset (nspace r N) S) : Access S d (nspace r N) l P (invAt N r x) := by
  refine ⟨fun {E} hNE => ?_⟩
  have h := inv_acc (d := d) (E := E) (c := ⟨r, x⟩) hNS hNE
  rw [he] at h
  exact h

theorem lockInvAt_alloc (he : d ⟨r, x⟩ = lockBody l P) (hN : NSet.Infinite N)
    (hNS : NSet.Subset (nspace r N) S) :
    iprop(l ↦ hl_val(#false) ∗ P) ⊢ fupd S d E E (invAt N r x) := by
  have h := inv_alloc (d := d) (E := E) (c := ⟨r, x⟩) (nspace_fresh hN hNS _)
  rw [he] at h
  unfold lockBody at h
  refine .trans ?_ h
  iintro ⟨Hl, HP⟩
  iright
  isplitl [Hl]
  · iexact Hl
  · iexact HP

end Label

end QueueLibrary.Lock
end NoStepIndex

end

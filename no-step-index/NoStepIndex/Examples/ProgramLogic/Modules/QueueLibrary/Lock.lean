module

public import NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.Code
public import NoStepIndex.Model.InvTower.Invariants

/-! # A spin lock, opened by an accessor

The spin lock of the task queue on a cell `c` protects a resource `P`; the body of its invariant
is `lockBody c P := c ↦ #true ∨ (c ↦ #false ∗ P)`. The proofs of `acquire` and `release` open
that invariant and nothing else, so they are proved once, for every accessor of the lock
(`Lock.Access`: a persistent handle that opens `lockBody c P` at every mask that contains its
names), against every interface at all hypotheses (`gwp_acquire`, `gwp_release`). The invariant
at a label `x` that a decoder reads as the body, `invAt N r x`, is an accessor (`Access.of_invAt`),
whatever the family of labels; the task queue uses it at the decoders of the global knowledges.
Safety only (partial `pwp`): `acquire` may spin for ever. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace QueueLibrary.Lock
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open QueueLibrary.Code (Cfg QIface acquireV releaseV)

universe u

variable {I : Type u} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type u → Type u} [∀ X, UCMRA (GF X)] {U : Type u → Type u} [InvIn GF U]
  {P : IProp I B GF}

/-! ## The body of the lock invariant -/

/-- The body of the lock invariant over the cell `c`: the lock is taken, or it is free and holds
`P`. -/
def lockBody (c : Loc) (P : IProp I B GF) : IProp I B GF :=
  iprop(c ↦ hl_val(#true) ∨ (c ↦ hl_val(#false) ∗ P))

/-! ## Accessors -/

section Accessor

/-- An accessor of the lock over the cell `c` protecting `P`, over the domain `S` at the decoder
`d`, with the names `T` and the handle `R`: at every mask that contains `T`, `R` opens
`lockBody c P`, unfolded, and the body closes it. -/
structure Access (S : NSet (IName I)) (d : Label I B GF U → IProp I B GF) (T : NSet (IName I))
    (c : Loc) (P R : IProp I B GF) : Prop where
  /-- Opening the lock invariant at a mask that contains the names `T`, and closing it. -/
  acc : ∀ {E : NSet (IName I)}, NSet.Subset T E → R ⊢ fupd S d E (NSet.diff E T)
    iprop((c ↦ hl_val(#true) ∨ (c ↦ hl_val(#false) ∗ P)) ∗
      ((c ↦ hl_val(#true) ∨ (c ↦ hl_val(#false) ∗ P)) -∗ fupd S d (NSet.diff E T) E emp))

/-- The coinduction hypothesis of `acquire` on the cell `c`: its call at the mask `E`, with the
handle `R` of the lock. -/
abbrev acquireHyp (E : NSet (IName I)) (R : IProp I B GF) (c : Loc) (P : IProp I B GF) :
    Cfg I B GF → IProp I B GF := fun a =>
  iprop(⌜a = (E, hl(v(&acquireV) #c), fun v => iprop(⌜v = hl_val(#())⌝ ∗ P))⌝ ∗ R)

namespace Access

variable {S E T : NSet (IName I)} {d : Label I B GF U → IProp I B GF} {c : Loc}
  {R : IProp I B GF} [Persistent R]

/-- One round of `acquire`: exchange `#true` into the lock; with `#true` out, call `acquire` again
by the hypothesis, after the step of the `if`; with `#false` out, `P` is taken. -/
theorem acquireHyp_pwp (h : Access S d T c P R) (hE : NSet.Subset T E) (a : Cfg I B GF) :
    acquireHyp E R c P a ⊢ pwp S d ∅ (acquireHyp E R c P) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #HR⟩
  subst ha
  hl_rec
  hl_bind
  imod h.acc hE $$ HR with ⟨(Hc | ⟨Hc, HP⟩), Hclose⟩
  · iapply gwp_xchg $$ Hc
    iintro Hc
    imod Hclose $$ [Hc]
    · ileft; iexact Hc
    imodintro
    iapply pwp_pure_reshape_coind trivial
    isplitr
    · ipureintro; rfl
    · iexact HR
  · iapply gwp_xchg $$ Hc
    iintro Hc
    imod Hclose $$ [Hc]
    · ileft; iexact Hc
    imodintro
    hl_pures
    hl_value
    isplitr
    · ipureintro; rfl
    · iexact HP

/-- `acquire` spins until the lock is free and then returns `#()` with `P` (parameterized
coinduction, at its call). -/
theorem acquire_spec (h : Access S d T c P R) (hE : NSet.Subset T E) :
    R ⊢ pwp S d ∅ ⊥ E hl(v(&acquireV) #c) (fun v => iprop(⌜v = hl_val(#())⌝ ∗ P)) := by
  iintro #HR
  iapply pwp_pcoind (h.acquireHyp_pwp hE)
  isplitr
  · ipureintro; rfl
  · iexact HR

theorem release_spec (h : Access S d T c P R) (hE : NSet.Subset T E) :
    R ⊢ P -∗ pwp S d ∅ ⊥ E hl(v(&releaseV) #c) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iintro #HR HP
  hl_rec
  imod h.acc hE $$ HR with ⟨(Hc | ⟨Hc, -⟩), Hclose⟩
  · iapply gwp_store $$ Hc
    iintro Hc
    imod Hclose $$ [Hc HP]
    · iright
      isplitl [Hc]
      · iexact Hc
      · iexact HP
    imodintro
    ipureintro; rfl
  · iapply gwp_store $$ Hc
    iintro Hc
    imod Hclose $$ [Hc HP]
    · iright
      isplitl [Hc]
      · iexact Hc
      · iexact HP
    imodintro
    ipureintro; rfl

end Access

end Accessor

/-! ## The rules for clients -/

section Client

variable {S E T : NSet (IName I)} {d : Label I B GF U → IProp I B GF} {c : Loc}
  {R : IProp I B GF} [Persistent R] {J : QIface I B GF} {X Y : Cfg I B GF → IProp I B GF}
  {Φ : Val → IProp I B GF}

/-- The rule of `acquire` for clients, against every interface and at all hypotheses: from the
handle `R`, the call returns `#()` with `P`. -/
theorem gwp_acquire (h : Access S d T c P R) (hE : NSet.Subset T E) :
    iprop(R ∗ (P -∗ Φ hl_val(#()))) ⊢ gwp S d J X Y E hl(v(&acquireV) #c) Φ := by
  refine Entails.trans (?_ : _ ⊢ pwp S d ∅ ⊥ E _ Φ)
    (pwp_of_bot.trans gwp_of_empty)
  iintro ⟨#HR, H⟩
  iapply pwp_wand
  isplitl []
  · iapply h.acquire_spec hE $$ HR
  · iintro %v ⟨%hv, HP⟩
    subst hv
    iapply H $$ HP

/-- The rule of `release` for clients, against every interface and at all hypotheses: from the
handle `R`, the call takes `P` and returns `#()`. -/
theorem gwp_release (h : Access S d T c P R) (hE : NSet.Subset T E) :
    iprop(R ∗ P ∗ Φ hl_val(#())) ⊢ gwp S d J X Y E hl(v(&releaseV) #c) Φ := by
  refine Entails.trans (?_ : _ ⊢ pwp S d ∅ ⊥ E _ Φ)
    (pwp_of_bot.trans gwp_of_empty)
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
  {x : LabelAt B GF U r} {c : Loc}

theorem Access.of_invAt (he : d ⟨r, x⟩ = lockBody c P)
    (hNS : NSet.Subset (nspace r N) S) : Access S d (nspace r N) c P (invAt N r x) := by
  refine ⟨fun {E} hNE => ?_⟩
  have h := inv_acc (d := d) (E := E) (c := ⟨r, x⟩) hNS hNE
  rw [he] at h
  exact h

theorem lockInvAt_alloc (he : d ⟨r, x⟩ = lockBody c P) (hN : NSet.Infinite N)
    (hNS : NSet.Subset (nspace r N) S) :
    iprop(c ↦ hl_val(#false) ∗ P) ⊢ fupd S d E E (invAt N r x) := by
  have h := inv_alloc (d := d) (E := E) (c := ⟨r, x⟩) (nspace_fresh hN hNS _)
  rw [he] at h
  unfold lockBody at h
  refine .trans ?_ h
  iintro ⟨Hc, HP⟩
  iright
  isplitl [Hc]
  · iexact Hc
  · iexact HP

end Label

end QueueLibrary.Lock
end NoStepIndex

end

end

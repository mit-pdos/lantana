import NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.Code
import NoStepIndex.Model.InvTower.Invariants

/-! # A spin lock, opened by an accessor

The spin lock of the task queue (`acquireV`, `releaseV` of
`Examples/ProgramLogic/Modules/QueueLibrary/Code.lean`) on a cell `c` protects a resource `P`;
the body of its invariant is `lockBody c P := c ↦ #true ∨ (c ↦ #false ∗ P)`.

The proofs of `acquire` and `release` open that invariant and nothing else, so they are proved
once, for every *accessor* of the lock (`Lock.Access S d T c P R`: at every mask that contains
the names `T`, the persistent handle `R` opens `lockBody c P` over the domain `S` at the decoder
`d`, and the body closes it): against the empty interface (`Access.acquire_spec`,
`Access.release_spec`), and against every interface at all hypotheses (`gwp_acquire`,
`gwp_release`). The invariant of a name `u`, at a decoder that reads `u` as `lockBody c P`, is an
accessor (`Access.of_invU`, allocated by `lockInvU_alloc`); the queue of
`Examples/ProgramLogic/Modules/QueueLibrary/TaskQueue.lean` uses it at the decoders of the global
knowledges of a family of claims. Safety only (partial `pwp`): `acquire` may spin for ever. -/

noncomputable section

namespace NoStepIndex
namespace QueueLibrary.Lock
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open QueueLibrary.Code (QProp Cfg QIface acquireV releaseV)

universe u

variable {I : Type u} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type u → Type u} [∀ X, UCMRA (GF X)] {U : Type u → Type u} [InvIn GF U]
  {P : QProp I B GF}

/-! ## The body of the lock invariant -/

/-- The body of the lock invariant over the cell `c`: the lock is taken, or it is free and holds
`P`. -/
def lockBody (c : Loc) (P : QProp I B GF) : QProp I B GF :=
  iprop(c ↦ hl_val(#true) ∨ (c ↦ hl_val(#false) ∗ P))

/-! ## Accessors -/

section Accessor

/-- An *accessor* of the lock over the cell `c` protecting `P`, over the domain `S` at the decoder
`d`, with the names `T` and the handle `R`: at every mask `E` that contains `T`, `R` opens the body
of the lock invariant over `c` (`lockBody c P`, unfolded), and the body closes it. -/
structure Access (S : NSet (IName I)) (d : Label I B GF U → QProp I B GF) (T : NSet (IName I))
    (c : Loc) (P R : QProp I B GF) : Prop where
  /-- Opening the lock invariant at a mask that contains the names `T`, and closing it. -/
  acc : ∀ {E : NSet (IName I)}, NSet.Subset T E → R ⊢ fupd S d E (NSet.diff E T)
    iprop((c ↦ hl_val(#true) ∨ (c ↦ hl_val(#false) ∗ P)) ∗
      ((c ↦ hl_val(#true) ∨ (c ↦ hl_val(#false) ∗ P)) -∗ fupd S d (NSet.diff E T) E emp))

/-- The coinduction hypothesis of `acquire` on the cell `c`: its call at the mask `E`, with the
handle `R` of the lock. -/
abbrev acquireHyp (E : NSet (IName I)) (R : QProp I B GF) (c : Loc) (P : QProp I B GF) :
    Cfg I B GF → QProp I B GF := fun a =>
  iprop(⌜a = (E, hl(v(&acquireV) #c), fun v => iprop(⌜v = hl_val(#())⌝ ∗ P))⌝ ∗ R)

namespace Access

variable {S E T : NSet (IName I)} {d : Label I B GF U → QProp I B GF} {c : Loc}
  {R : QProp I B GF} [Persistent R]

/-- One round of `acquire` by an accessor, at a mask `E` that contains its names: exchange
`#true` into the lock; with `#true` out, call `acquire` again (the hypothesis, after the step of
the `if`); with `#false` out, `P` is taken. -/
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

/-- `acquire` by an accessor, at every mask that contains its names: it spins until the lock is
free and then returns `#()` with `P` (parameterized coinduction, at its call). -/
theorem acquire_spec (h : Access S d T c P R) (hE : NSet.Subset T E) :
    R ⊢ pwp S d ∅ ⊥ E hl(v(&acquireV) #c) (fun v => iprop(⌜v = hl_val(#())⌝ ∗ P)) := by
  iintro #HR
  iapply pwp_pcoind (h.acquireHyp_pwp hE)
  isplitr
  · ipureintro; rfl
  · iexact HR

/-- `release` by an accessor, at every mask that contains its names: it puts `P` back and frees
the lock. -/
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

variable {S E T : NSet (IName I)} {d : Label I B GF U → QProp I B GF} {c : Loc}
  {R : QProp I B GF} [Persistent R] {J : QIface I B GF} {X Y : Cfg I B GF → QProp I B GF}
  {Φ : Val → QProp I B GF}

/-- The rule of `acquire` for the lock `#c` of an accessor, over its domain and at its decoder,
against every interface, at every mask that contains its names and at all hypotheses: from the
handle `R`, the call returns `#()` with `P`. -/
theorem gwp_acquire (h : Access S d T c P R) (hE : NSet.Subset T E) :
    iprop(R ∗ (P -∗ Φ hl_val(#()))) ⊢ gwp S d J X Y E hl(v(&acquireV) #c) Φ := by
  refine Entails.trans (?_ : _ ⊢ pwp S d ∅ ⊥ E _ Φ)
    ((gwp_hyp_mono (fun _ => false_elim) fun _ => false_elim).trans gwp_of_empty)
  iintro ⟨#HR, H⟩
  iapply pwp_wand
  isplitl []
  · iapply h.acquire_spec hE $$ HR
  · iintro %v ⟨%hv, HP⟩
    subst hv
    iapply H $$ HP

/-- The rule of `release` for the lock `#c` of an accessor, over its domain and at its decoder,
against every interface, at every mask that contains its names and at all hypotheses: from the
handle `R`, the call takes `P` and returns `#()`. -/
theorem gwp_release (h : Access S d T c P R) (hE : NSet.Subset T E) :
    iprop(R ∗ P ∗ Φ hl_val(#())) ⊢ gwp S d J X Y E hl(v(&releaseV) #c) Φ := by
  refine Entails.trans (?_ : _ ⊢ pwp S d ∅ ⊥ E _ Φ)
    ((gwp_hyp_mono (fun _ => false_elim) fun _ => false_elim).trans gwp_of_empty)
  iintro ⟨#HR, HP, HΦ⟩
  iapply pwp_wand
  isplitl [HP]
  · iapply h.release_spec hE $$ HR HP
  · iintro %v %hv
    subst hv
    iexact HΦ

end Client

/-! ## A lock in the invariant of a name

The body of the lock invariant may be the invariant of a name `u` of the signature, at any
decoder `d` that reads `u` as that body (`d ⟨r, .inr u⟩ = lockBody c P`): its handle `invU N r u`
is then an accessor (`Access.of_invU`), and it is allocated from the free cell and `P`
(`lockInvU_alloc`). -/

section Name

variable {S E : NSet (IName I)} {d : Label I B GF U → QProp I B GF} {r : I} {N : Name → Prop}
  {u : U (Carrier B GF r)} {c : Loc}

/-- The invariant of the name `u`, at a decoder that reads `u` as the body of the lock invariant
over `c`, is an accessor of the lock over every domain that contains its names (`inv_acc`). -/
theorem Access.of_invU (he : d ⟨r, .inr u⟩ = lockBody c P)
    (hNS : NSet.Subset (nspace r N) S) : Access S d (nspace r N) c P (invU N r u) := by
  refine ⟨fun {E} hNE => ?_⟩
  have h := inv_acc (d := d) (E := E) (c := ⟨r, .inr u⟩) hNS hNE
  rw [he] at h
  exact h

/-- Allocation of the invariant of the name `u`, at a decoder that reads `u` as the body of the
lock invariant over `c`: the free cell `c` and the resource `P` give its handle, over every domain
that contains its names. -/
theorem lockInvU_alloc (he : d ⟨r, .inr u⟩ = lockBody c P) (hN : NSet.Infinite N)
    (hNS : NSet.Subset (nspace r N) S) :
    iprop(c ↦ hl_val(#false) ∗ P) ⊢ fupd S d E E (invU N r u) := by
  have h := inv_alloc (d := d) (E := E) (c := ⟨r, .inr u⟩) (nspace_fresh hN hNS _)
  rw [he] at h
  unfold lockBody at h
  refine .trans ?_ h
  iintro ⟨Hc, HP⟩
  iright
  isplitl [Hc]
  · iexact Hc
  · iexact HP

end Name

end QueueLibrary.Lock
end NoStepIndex

end

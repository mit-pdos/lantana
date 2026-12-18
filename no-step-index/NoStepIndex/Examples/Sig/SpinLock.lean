module

public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Tactics

/-! # A spin lock over a code, at every signature

A library at a variable signature `S`, with no other binder: the spin lock on a cell `l` protects
a code `R : S.Code`, and the body of its invariant is the code `lockCode l R`, the lock taken or
free with `R`. The handle `isLock N lk R` is `S.inv N (lockCode l R)` for the cell of `lk`. Its
three rules (`newLock_spec`, `acquire_spec`, `release_spec`) hold at every knowledge `G`,
against every call specification `J`, at all hypotheses `r g`, at every mask that contains the
namespace, and give or take the reading `P` of `R` at `G` (`[R.Reads P]`): for a proposition,
`R := ↑Q`, it is `Q`, and for a code that mentions what is known, its meaning at `G`. Opening the
invariant gives `l ↦ #true ∨ (l ↦ #false ∗ P G)`, the proposition a user writes. The clients are
in `Examples/Sig/LockClients.lean`.

## Main statements
`isLock`, `newLock_spec`, `acquire_spec`, `release_spec` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Sig.SpinLock
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation
open Formula

/-! ## The programs -/

/-- Make a lock: a free cell. -/
def newLock : Val := hl_val(λ _, let l := ref(#false); l)

/-- Take the lock: spin until the exchange finds it free. -/
def acquire : Val := hl_val(rec loop l := if xchg(l, #true) then loop l else #())

/-- Give the lock back. -/
def release : Val := hl_val(λ l, l ← #false)

/-! ## The handle -/

variable {S : Sig}

/-- The code of the body of the lock invariant over the cell `l` protecting `R`: the lock is
taken, or it is free and holds `R`. -/
abbrev lockCode (l : Loc) (R : S.Code) : S.Code :=
  Code.or (↑(l ↦ hl_val(#true) : S.iProp)) (Code.sep (↑(l ↦ hl_val(#false) : S.iProp)) R)

/-- The lock `lk` in the namespace `N` protects `R`. -/
abbrev isLock (N : Namespace) (lk : Val) (R : S.Code) : S.iProp :=
  iprop(∃ l : Loc, ⌜lk = hl_val(#l)⌝ ∗ S.inv N (lockCode l R))

/-! ## The rules -/

variable {G : S.Know} {J : CallSpec S.base S.GF Exp Val} {r g : Conf S.base S.GF Exp Val → S.iProp}
  {E : NSet Name} {Φ : Val → S.iProp} {N : Namespace} {lk : Val} {R : S.Code}
  {P : S.Know → S.iProp}

/-- Making a lock in the namespace `N` takes the reading of `R` and gives a handle. -/
theorem newLock_spec (N : Namespace) (R : S.Code) [R.Reads P] :
    ⊢ P G -∗ (∀ lk, isLock N lk R -∗ Φ lk) -∗ S.gwpAt G J r g E hl(v(&newLock) #()) Φ := by
  iintro HR HΦ
  hl_rec
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod Sig.inv_alloc N (lockCode l R) $$ [Hl HR] with #Hinv
  · iright
    iframe Hl HR
  hl_value
  iapply HΦ
  iexists l
  iframe Hinv
  ipureintro; rfl

/-- The loop of `acquire`, by the coinduction of the weakest precondition (`gwp_cofix_map`):
while the lock is taken, the call spins. -/
theorem acquire_loop {l : Loc} [R.Reads P] (hNE : ↑N ⊆ E) :
    iprop(S.inv N (lockCode l R) ∗ (P G -∗ Φ hl_val(#()))) ⊢
      S.gwpAt G J r g E hl(v(&acquire) #l) Φ := by
  refine gwp_cofix_map (α := Unit)
    (P := fun _ => iprop(S.inv N (lockCode l R) ∗ (P G -∗ Φ hl_val(#()))))
    (E := fun _ => E) (e := fun _ => hl(v(&acquire) #l)) (Φ := fun _ => Φ)
    (fun g' _ hg _ => ?_) ()
  change iprop(S.inv N (lockCode l R) ∗ (P G -∗ Φ hl_val(#()))) ⊢
    S.gwpAt G J r g' E hl(v(&acquire) #l) Φ
  iintro ⟨#Hinv, HΦ⟩
  hl_rec
  hl_bind
  imod Sig.inv_acc hNE $$ Hinv with ⟨(Hl | ⟨Hl, HR⟩), Hclose⟩
  · iapply gwp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    hl_pure_step
    iapply gwp_base
    iapply hg ()
    iframe Hinv HΦ
  · iapply gwp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    hl_pures
    hl_value
    iapply HΦ $$ HR

/-- Taking the lock gives the reading of `R`. -/
theorem acquire_spec [R.Reads P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    ⊢ isLock N lk R -∗ (P G -∗ Φ hl_val(#())) -∗ S.gwpAt G J r g E hl(v(&acquire) v(&lk)) Φ := by
  iintro ⟨%l, %hlk, #Hinv⟩ HΦ
  subst hlk
  iapply acquire_loop (R := R) hNE
  iframe Hinv HΦ

/-- Giving the lock back takes the reading of `R`. -/
theorem release_spec [R.Reads P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    ⊢ isLock N lk R -∗ P G -∗ Φ hl_val(#()) -∗ S.gwpAt G J r g E hl(v(&release) v(&lk)) Φ := by
  iintro ⟨%l, %hlk, #Hinv⟩ HR HΦ
  subst hlk
  hl_rec
  imod Sig.inv_acc hNE $$ Hinv with ⟨(Hl | ⟨Hl, -⟩), Hclose⟩
  all_goals
    iapply gwp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl HR]
    · iright; iframe
    imodintro
    iexact HΦ

end Examples.Sig.SpinLock
end NoStepIndex

end

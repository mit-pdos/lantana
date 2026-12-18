module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # A spin lock over a code, at every signature

A library at a variable signature `S`, with no other binder: the spin lock on a cell `l` protects
a code `R : S.Code`, and the body of its invariant is the code `lockCode l R`, the lock taken or
free with `R`. The handle `isLock lk R` is `inv lockN (lockCode l R)` for the cell of `lk`, in
the namespace of the library, as in Iris. Its three rules (`newLock_spec`, `acquire_spec`,
`release_spec`) are Iris-Lean's triples `{{ P }} e @ G ; ⊤ {{ v, RET w; Q }}`, at the full mask as
in Iris: they hold at every call specification and hypotheses of coinduction, and give or take
what `R` means at the knowledge `G` they name, `P G` (`[R.Means P]`): for a proposition,
`R := ↑Q`, it is `Q`, and for a code that mentions what is known, its meaning at `G`. As in
Iris-Lean, `R` is an explicit argument of the rules: a client gives it to `release_spec`, whose
precondition does not determine it before the client proves it. Opening the invariant (`iinv`)
gives `l ↦ #true ∨ (l ↦ #false ∗ P G)`, the proposition a user writes. The loop of `acquire` is
proved by `wp_cofix`. The clients are in `Examples/Sig/LockClients.lean`.

Iris-Lean's spin lock (`Iris/HeapLang/Lib/SpinLock.lean`) has a token `locked γ` at a ghost name
`γ` of its handle `isLock γ lk R`, which `acquire` gives and `release` takes, and takes the lock
by a compare-and-exchange; this one has no token, which its clients do not need, and takes the
lock by an exchange. Iris-Lean changes the resource of a handle by `is_lock_iff`, from
`▷ □ (R₁ ∗-∗ R₂)`; here the handle keeps its code, whose invariant is that of its formula
(`HeapLang/Sig/Invariants.lean`), and a user converts what the rules give and take: taking the
lock gives every proposition that the meaning of `R` entails (`acquire_spec_wand`), and giving it
back takes every proposition that entails it (`release_spec_wand`).

## Main statements
`isLock`, `newLock_spec`, `acquire_spec`, `release_spec`, `acquire_spec_wand`,
`release_spec_wand` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Interface.SpinLock
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation
open Formula
open scoped Sig

/-! ## The programs -/

/-- Make a lock: a free cell. -/
def newLock : Val := hl_val(λ _, let l := ref(#false); l)

/-- Take the lock: spin until the exchange finds it free. -/
def acquire : Val := hl_val(rec loop l := if xchg(l, #true) then loop l else #())

/-- Give the lock back. -/
def release : Val := hl_val(λ l, l ← #false)

/-! ## The handle -/

/-- The namespace of the invariants of the locks. -/
abbrev lockN : Namespace := nroot.@"spin_lock"

variable {S : Sig}

/-- The code of the body of the lock invariant over the cell `l` protecting `R`: the lock is
taken, or it is free and holds `R`. -/
abbrev lockCode (l : Loc) (R : S.Code) : S.Code :=
  Code.or ↑(l ↦ hl_val(#true)) (Code.sep ↑(l ↦ hl_val(#false)) R)

/-- The lock `lk` protects `R`. -/
abbrev isLock (lk : Val) (R : S.Code) : S.iProp :=
  iprop(∃ l : Loc, ⌜lk = hl_val(#l)⌝ ∗ inv lockN (lockCode l R))

/-! ## The rules -/

variable {G : S.Know} {lk : Val} {P : S.Know → S.iProp}

/-- Making a lock takes what `R` means and gives a handle. -/
theorem newLock_spec (R : S.Code) [R.Means P] :
    {{ P G }} hl(v(&newLock) #()) @ G ; ⊤ {{ lk, RET lk; isLock lk R }} := by
  wp_start
  iintro %Φ HR HΦ
  wp_rec
  wp_alloc l with Hl
  wp_pures
  imod Sig.inv_alloc lockN (lockCode l R) $$ [Hl HR] with #Hinv
  · iright
    iframe Hl HR
  iapply HΦ
  iexists l
  iframe Hinv
  ipureintro; rfl

/-- Taking the lock gives what `R` means: while the lock is taken, the call spins, by the
coinduction of the weakest precondition. -/
theorem acquire_spec (R : S.Code) [R.Means P] :
    {{ isLock lk R }} hl(v(&acquire) v(&lk)) @ G ; ⊤ {{ RET hl_val(#()); P G }} := by
  wp_start
  iintro %Φ ⟨%l, %hlk, #Hinv⟩ HΦ
  subst hlk
  wp_cofix as IH
  wp_rec
  wp_bind
  iinv Hinv with (Hl | ⟨Hl, HR⟩) Hclose
  · wp_xchg
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    wp_pures
    iapply IH $$ HΦ
  · wp_xchg
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    wp_pures
    iapply HΦ $$ HR

/-- Giving the lock back takes what `R` means. -/
theorem release_spec (R : S.Code) [R.Means P] :
    {{ isLock lk R ∗ P G }} hl(v(&release) v(&lk)) @ G ; ⊤ {{ RET hl_val(#()); emp }} := by
  wp_start
  iintro %Φ ⟨⟨%l, %hlk, #Hinv⟩, HR⟩ HΦ
  subst hlk
  wp_rec
  iinv Hinv with (Hl | ⟨Hl, -⟩) Hclose
  all_goals
    wp_store
    imod Hclose $$ [Hl HR]
    · iright; iframe
    imodintro
    iapply HΦ
    iempintro

/-! ## Converting what the rules give and take -/

/-- Taking the lock gives every proposition that what `R` means entails. -/
theorem acquire_spec_wand (R : S.Code) [R.Means P] {Q : S.iProp} :
    {{ isLock lk R ∗ □ (P G -∗ Q) }} hl(v(&acquire) v(&lk)) @ G ; ⊤ {{ RET hl_val(#()); Q }} := by
  wp_start
  iintro %Φ ⟨Hlk, #Hc⟩ HΦ
  wp_apply acquire_spec R $$ Hlk with HR
  iapply HΦ
  iapply Hc $$ HR

/-- Giving the lock back takes every proposition that entails what `R` means. -/
theorem release_spec_wand (R : S.Code) [R.Means P] {Q : S.iProp} :
    {{ isLock lk R ∗ □ (Q -∗ P G) ∗ Q }} hl(v(&release) v(&lk)) @ G ; ⊤
      {{ RET hl_val(#()); emp }} := by
  wp_start
  iintro %Φ ⟨Hlk, #Hc, HQ⟩ HΦ
  wp_apply release_spec R $$ [Hlk HQ]
  · iframe Hlk
    iapply Hc $$ HQ
  iexact HΦ

end Examples.Interface.SpinLock
end NoStepIndex

end

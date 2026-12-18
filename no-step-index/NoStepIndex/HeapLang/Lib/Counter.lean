module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics
public import NoStepIndex.Lib.MonoNat
public import Iris.Algebra.Lib.FracAuth
public import Iris.Algebra.Numbers

/-! # Counters

Iris-Lean's counters (`Iris.HeapLang.Lib.Counter`) at a signature `S`: a counter is a cell,
`incr` adds one to it by a compare and exchange until it succeeds, and `read` loads it. Both
counters keep the invariant `counterInv A l`, the code of "the cell `l` holds `n`, and `A n`
tracks it in the ghost state", for a proposition `A n` of the base (of the rank `0`, where
Iris-Lean asks it to be timeless); the proofs of `incr` and `read` are done once
(`incr_spec`, `read_spec`), the loop of `incr` by the coinduction of the weakest precondition
(`wp_cofix`), in the place of Löb induction.

The monotone counter has a lower bound of the cell, `mcounter N l n`, persistent. Its ghost state
is the monotone numbers of `Lib/MonoNat.lean`, `[Component (GenMap MonoNat) S.Base]`: Iris-Lean's
`Auth MaxNat` with a fraction on the authority, whose rules (allocation, growth, a lower bound
below the authority) that library proves; the proofs here use those rules, and no algebra.

The counter with contributions gives fractions of it, `ccounter γ q n`, each of which knows its
own contribution `n`; the whole fraction knows the value. Its ghost state is Iris-Lean's
`FracAuth` over the natural numbers with addition, `[Component (GenMap (FracAuth (A := Nat)))
S.Base]`.

Iris-Lean's `MCounterRF`, `MCounterG`, `CCounterRF` and `CCounterG` have no counterpart: the
ghost state is first-order, a member of the base. Nor have `mcounterAuth_timeless` and
`ccounterAuth_timeless`, as there is no later to strip, nor the names `mcounterInv` and
`ccounterInv`: the body of each invariant is written in place, `counterInv (mcounterAuth γ) l`,
as instance search does not find the meaning of an abbreviation whose body is another abbreviation
of an existential over data (it falls back to the meaning held by the code).

## Main statements
`newcounter_mono_spec`, `incr_mono_spec`, `read_mono_spec`, `newcounter_contrib_spec`,
`incr_contrib_spec`, `read_contrib_spec`, `read_contrib_spec_1` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.Counter
open Iris Iris.BI Iris.ProofMode ORA
open Iris.HeapLang (Loc Val BaseLit)
open HeapLangNotation
open Formula
open scoped Sig

/-- Make a counter: a cell at `0`. -/
def newcounter : Val := hl_val(λ _, ref(#0))

/-- Add one to the counter, by a compare and exchange, until it succeeds. -/
def incr : Val :=
  hl_val(rec incr l := let n := !l; if cas(l, n, #1 + n) then #() else incr l)

/-- Read the counter. -/
def read : Val := hl_val(λ l, !l)

/-! ## The generic specifications

Both counters keep the same invariant, the cell holds `n` and `A n` tracks it in the ghost state;
their proofs of `incr` and `read` differ only in the ghost state, whose exchange, made while the
invariant is open, is a premise here. -/

section CounterProof

variable {S : Sig}

/-- The body of the invariant of the counter: the cell `l` holds `n`, tracked by `A n`, a
proposition of the base (of the rank `0`). -/
abbrev counterInv (A : Nat → S.iProp) [∀ n, HasRank (A n) Rank.zero] (l : Loc) : S.Code :=
  code(∃ n : Nat, A n ∗ l ↦ hl_val(#(n : Int)))

variable (N : Namespace) {A : Nat → S.iProp} [∀ n, HasRank (A n) Rank.zero]

/-- Adding one, with the exchange `hupd` of the ghost state, from `A c ∗ P` to `A (c + 1) ∗ Q`. -/
private theorem incr_spec (P Q : S.iProp) (l : Loc)
    (hupd : ∀ c : Nat, A c ∗ P ⊢ |==> (A (c + 1) ∗ Q)) :
    {{ inv N (counterInv A l) ∧ P }} hl(v(&incr) #l) {{ RET hl_val(#()); Q }} := by
  wp_start
  iintro %Φ ⟨#Hinv, HP⟩ HΦ
  wp_cofix as IH
  wp_rec
  wp_bind (!_)
  iinv Hinv with ⟨%c, HA, Hl⟩ Hclose
  wp_load
  imod Hclose $$ [HA Hl] with -
  · iexists c; iframe
  imodintro
  wp_pures
  wp_bind (cmpXchg(_, _, _))
  iinv Hinv with ⟨%c', HA, Hl⟩ Hclose
  wp_cmpxchg with hsuc hfail
  · obtain rfl : c' = c := by
      simp only [Val.lit.injEq, BaseLit.int.injEq] at hsuc; omega
    imod hupd c' $$ [$HA $HP] with ⟨HA, HQ⟩
    imod Hclose $$ [HA Hl] with -
    · iexists c' + 1
      rw [show ((c' + 1 : Nat) : Int) = 1 + (c' : Int) by omega]
      iframe
    imodintro
    wp_pures
    iapply HΦ $$ HQ
  · imod Hclose $$ [HA Hl] with -
    · iexists c'; iframe
    imodintro
    wp_pures
    iapply IH $$ HP HΦ

/-- Reading, with the exchange `hupd` of the ghost state, from `A c ∗ P` to `A c ∗ Ψ c`. -/
private theorem read_spec (P : S.iProp) (Ψ : Nat → S.iProp) (l : Loc)
    (hupd : ∀ c : Nat, A c ∗ P ⊢ |==> (A c ∗ Ψ c)) :
    {{ inv N (counterInv A l) ∧ P }} hl(v(&read) #l)
    {{ (c : Nat), RET hl_val(#(c : Int)); Ψ c }} := by
  wp_start
  iintro %Φ ⟨#Hinv, HP⟩ HΦ
  wp_rec
  iinv Hinv with ⟨%c, HA, Hl⟩ Hclose
  wp_load
  imod hupd c $$ [$HA $HP] with ⟨HA, HΨ⟩
  imod Hclose $$ [HA Hl] with -
  · iexists c; iframe
  imodintro
  iapply HΦ $$ HΨ

end CounterProof

/-! ## The monotone counter -/

section MonoProof

variable {S : Sig} [Component (GenMap MonoNat) S.Base] (N : Namespace)

/-- The authority over the monotone counter of the name `γ`, at `n`. -/
abbrev mcounterAuth (γ : GName) (n : Nat) : S.iProp := γ ↪●MN n

/-- A lower bound `n` of the monotone counter of the name `γ`. -/
abbrev mcounterFrag (γ : GName) (n : Nat) : S.iProp := γ ↪◯MN n

/-- The cell `l` is a monotone counter at least at `n`. -/
@[reducible] def mcounter (l : Loc) (n : Nat) : S.iProp :=
  iprop(∃ γ, inv N (counterInv (mcounterAuth γ) l) ∧ mcounterFrag γ n)

/-- A lower bound of the counter is persistent. -/
instance mcounter_persistent (l : Loc) (n : Nat) : Persistent (mcounter (S := S) N l n) := by
  unfold mcounter; infer_instance

/-- Making a monotone counter gives a lower bound `0` of it. -/
theorem newcounter_mono_spec :
    {{ True }} hl(v(&newcounter) #()) {{ (l : Loc), RET hl_val(#l); mcounter (S := S) N l 0 }} := by
  wp_start
  iintro %Φ - HΦ
  wp_rec
  wp_alloc l with Hl
  imod monoNat_alloc 0 with ⟨%γ, Hγ, Hγ'⟩
  imod Sig.inv_alloc N (counterInv (mcounterAuth γ) l) $$ [Hl Hγ] with #Hinv
  · iexists 0; iframe
  imodintro
  iapply HΦ
  iexists γ
  iframe Hinv Hγ'

/-- Adding one to a monotone counter at least at `n` makes it at least `n + 1`. -/
theorem incr_mono_spec (l : Loc) (n : Nat) :
    {{ mcounter (S := S) N l n }} hl(v(&incr) #l) {{ RET hl_val(#()); mcounter N l (n + 1) }} := by
  wp_start
  iintro %Φ ⟨%γ, #Hinv, Hγf⟩ HΦ
  have hupd (c : Nat) : mcounterAuth γ c ∗ mcounterFrag γ n ⊢
      |==> (mcounterAuth γ (c + 1) ∗ mcounterFrag (S := S) γ (n + 1)) := by
    iintro ⟨Hγ, Hγf⟩
    ihave %h := monoNat_auth_lb_valid $$ [$Hγ $Hγf]
    imod monoNatAuth_update (Nat.le_succ c) $$ Hγ with ⟨Hγ, Hγf⟩
    imodintro
    iframe Hγ
    iapply monoNatLb_le (by omega) $$ Hγf
  wp_apply incr_spec N _ _ l hupd $$ [Hγf] with Hγf
  · iframe Hγf; iexact Hinv
  iapply HΦ
  iexists γ
  iframe Hinv Hγf

/-- Reading a monotone counter at least at `j` gives a number `i ≥ j`, at which it is. -/
theorem read_mono_spec (l : Loc) (j : Nat) :
    {{ mcounter (S := S) N l j }} hl(v(&read) #l)
    {{ (i : Nat), RET hl_val(#(i : Int)); ⌜j ≤ i⌝ ∧ mcounter N l i }} := by
  wp_start
  iintro %Φ ⟨%γ, #Hinv, Hγf⟩ HΦ
  have hupd (c : Nat) : mcounterAuth γ c ∗ mcounterFrag γ j ⊢
      |==> (mcounterAuth γ c ∗ iprop(⌜j ≤ c⌝ ∗ mcounterFrag (S := S) γ c)) := by
    iintro ⟨Hγ, Hγf⟩
    ihave %h := monoNat_auth_lb_valid $$ [$Hγ $Hγf]
    imod monoNatAuth_update (Nat.le_refl c) $$ Hγ with ⟨Hγ, Hγc⟩
    imodintro
    iframe Hγ Hγc
    ipureintro; exact h.2
  wp_apply read_spec N _ (fun c => iprop(⌜j ≤ c⌝ ∗ mcounterFrag γ c)) l hupd $$ [Hγf]
    with %c ⟨%hle, Hγf⟩
  · iframe Hγf; iexact Hinv
  iapply HΦ
  iframe %hle
  iexists γ
  iframe Hinv Hγf

end MonoProof

/-! ## To move to the interface

The algebra of the natural numbers with addition, the ghost state of the counter with
contributions (`FracAuth` over it): Iris-Lean gives it by scoped instances on every commutative
monoid (`CommMonoidLike`), and names them for `Nat` only for its later credits (`Credit`); they
are named here, in the scope of this namespace. -/

/-- The natural numbers are a discrete complete OFE. -/
scoped instance : COFE Nat := COFE.ofDiscrete _
/-- The natural numbers are discrete. -/
scoped instance : OFE.Discrete Nat := ⟨fun h => h⟩
/-- Addition is associative. -/
scoped instance : Std.Associative (α := Nat) (· + ·) := ⟨Nat.add_assoc⟩
/-- Addition is commutative. -/
scoped instance : Std.Commutative (α := Nat) (· + ·) := ⟨Nat.add_comm⟩
/-- `0` is a left identity of addition. -/
scoped instance : Std.LawfulLeftIdentity (α := Nat) (· + ·) 0 := ⟨Nat.zero_add⟩
/-- Addition cancels on the left. -/
scoped instance : LeftCancelAdd Nat := ⟨Nat.add_left_cancel⟩
/-- The natural numbers with addition, the core `0`. -/
scoped instance : UCMRA Nat := CommMonoidLike.instUCMRA
/-- The natural numbers with addition are discrete. -/
scoped instance : ORA.Discrete Nat := CommMonoidLike.instDiscrete

/-! ## The counter with contributions -/

section ContribProof

variable {S : Sig} [Component (GenMap (FracAuth (A := Nat))) S.Base] (N : Namespace)

/-- The authority over the counter with contributions of the name `γ`, at `n`. -/
abbrev ccounterAuth (γ : GName) (n : Nat) : S.iProp := ownBaseNamed γ (●F n : FracAuth (A := Nat))

/-- The invariant of the counter with contributions of the name `γ` at the cell `l`. -/
abbrev ccounterCtx (γ : GName) (l : Loc) : S.iProp := inv N (counterInv (ccounterAuth γ) l)

/-- A fraction `q` of the counter of the name `γ`, which has contributed `n` to it. -/
@[reducible] def ccounter (γ : GName) (q : Qp) (n : Nat) : S.iProp :=
  ownBaseNamed γ (◯F{q} n : FracAuth (A := Nat))

/-- Fractions and contributions add up. -/
theorem ccounter_op (γ : GName) (q₁ q₂ : Qp) (n₁ n₂ : Nat) :
    ccounter (S := S) γ (q₁ + q₂) (n₁ + n₂) ⊣⊢ ccounter γ q₁ n₁ ∗ ccounter γ q₂ n₂ := by
  have h : (◯F{q₁ + q₂} (n₁ + n₂) : FracAuth (A := Nat)) = (◯F{q₁} n₁) • ◯F{q₂} n₂ :=
    FracAuth.frag_op
  unfold ccounter
  rw [h]
  exact ownNamed_op

/-- The authority and a fraction of the contributions are valid together. -/
private theorem ccounter_valid {γ : GName} {c : Nat} {q : Qp} {n : Nat} :
    ccounterAuth (S := S) γ c ∗ ccounter γ q n ⊢
      ⌜✓ ((●F c : FracAuth (A := Nat)) • ◯F{q} n)⌝ :=
  ownNamed_op.2.trans ownNamed_valid

/-- The authority and the whole fraction at `0`, at a fresh name. -/
private theorem ccounter_alloc : ⊢ |==> ∃ γ, ccounterAuth (S := S) γ 0 ∗ ccounter γ 1 0 :=
  (ownNamed_alloc fun _ => FracAuth.valid trivial).trans
    (BIUpdate.mono (exists_mono fun _ => ownNamed_op.1))

/-- Making a counter with contributions gives its whole fraction, which has contributed `0`. -/
theorem newcounter_contrib_spec :
    {{ True }} hl(v(&newcounter) #())
    {{ γ (l : Loc), RET hl_val(#l); ccounterCtx (S := S) N γ l ∗ ccounter γ 1 0 }} := by
  wp_start
  iintro %Φ - HΦ
  wp_rec
  wp_alloc l with Hl
  imod ccounter_alloc with ⟨%γ, Hγ, Hγ'⟩
  imod Sig.inv_alloc N (counterInv (ccounterAuth γ) l) $$ [Hl Hγ] with #Hinv
  · iexists 0; iframe
  imodintro
  iapply HΦ
  iframe Hinv Hγ'

/-- Adding one through a fraction adds one to its contribution. -/
theorem incr_contrib_spec (γ : GName) (l : Loc) (q : Qp) (n : Nat) :
    {{ ccounterCtx (S := S) N γ l ∗ ccounter γ q n }} hl(v(&incr) #l)
    {{ RET hl_val(#()); ccounter γ q (n + 1) }} := by
  wp_start
  iintro %Φ ⟨#Hctx, Hγf⟩ HΦ
  have hupd (c : Nat) : ccounterAuth γ c ∗ ccounter γ q n ⊢
      |==> (ccounterAuth γ (c + 1) ∗ ccounter (S := S) γ q (n + 1)) := by
    have hu : ((●F c : FracAuth (A := Nat)) • ◯F{q} n) ~~> (●F (c + 1)) • ◯F{q} (n + 1) :=
      FracAuth.update (CommMonoidLike.leftCancelAdd_local_update (by grind))
    iintro H
    ihave H := ownNamed_op.2 $$ H
    imod ownNamed_update hu $$ H with H
    iapply ownNamed_op.1 $$ H
  wp_apply incr_spec N _ _ l hupd $$ [Hγf] with Hγf
  · iframe Hγf; iexact Hctx
  iapply HΦ $$ Hγf

/-- Reading through a fraction gives a number at least its contribution. -/
theorem read_contrib_spec (γ : GName) (l : Loc) (q : Qp) (n : Nat) :
    {{ ccounterCtx (S := S) N γ l ∗ ccounter γ q n }} hl(v(&read) #l)
    {{ (c : Nat), RET hl_val(#(c : Int)); ⌜n ≤ c⌝ ∧ ccounter γ q n }} := by
  wp_start
  iintro %Φ ⟨#Hctx, Hγf⟩ HΦ
  have hupd (c : Nat) : ccounterAuth γ c ∗ ccounter γ q n ⊢
      |==> (ccounterAuth γ c ∗ iprop(⌜n ≤ c⌝ ∗ ccounter (S := S) γ q n)) := by
    iintro ⟨Hγ, Hγf⟩
    ihave %Hv := ccounter_valid $$ [$Hγ $Hγf]
    imodintro
    iframe Hγ Hγf
    ipureintro
    have ⟨z, hz⟩ := CommMonoidLike.ord_iff.mp (FracAuth.ord_total Hv)
    omega
  wp_apply read_spec N _ (fun c => iprop(⌜n ≤ c⌝ ∗ ccounter γ q n)) l hupd $$ [Hγf]
    with %c ⟨%hle, Hγf⟩
  · iframe Hγf; iexact Hctx
  iapply HΦ
  iframe %hle Hγf

/-- Reading through the whole fraction gives its contribution. -/
theorem read_contrib_spec_1 (γ : GName) (l : Loc) (n : Nat) :
    {{ ccounterCtx (S := S) N γ l ∗ ccounter γ 1 n }} hl(v(&read) #l)
    {{ RET hl_val(#(n : Int)); ccounter γ 1 n }} := by
  wp_start
  iintro %Φ ⟨#Hctx, Hγf⟩ HΦ
  have hupd (c : Nat) : ccounterAuth γ c ∗ ccounter γ 1 n ⊢
      |==> (ccounterAuth γ c ∗ iprop(⌜c = n⌝ ∗ ccounter (S := S) γ 1 n)) := by
    iintro ⟨Hγ, Hγf⟩
    ihave %Hv := ccounter_valid $$ [$Hγ $Hγf]
    imodintro
    iframe Hγ Hγf
    ipureintro
    exact FracAuth.agree Hv
  wp_apply read_spec N _ (fun c => iprop(⌜c = n⌝ ∗ ccounter γ 1 n)) l hupd $$ [Hγf]
    with %c ⟨%heq, Hγf⟩
  · iframe Hγf; iexact Hctx
  subst heq
  iapply HΦ $$ Hγf

end ContribProof

end HeapLang.Counter
end NoStepIndex

end

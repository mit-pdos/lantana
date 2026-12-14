import NoStepIndex.Model.InvTower.Invariants
import NoStepIndex.ProgramLogic.Level.WeakestPre

/-! # Nested invariants and a weakest precondition inside an invariant

The examples of `docs/ordinal-semantic-levels-for-higher-order-separation-logic.md` ("note 1"),
§4 and §5, written in the proof mode with the invariants of the tower, for any world that has
them as a component (`[InvIn GF U]`; `Model/InvTower/Invariants.lean`,
`Model/InvTower/Below.lean`, `NoStepIndex/ProgramLogic/Level/WeakestPre.lean`).

* **Nested invariants** (§4). Allocate `invP N P`, then `invP M (invP N P ∗ Q)`; open the outer
  invariant, take the inner handle out, open the inner one, use `P`, close both. The rank of
  each body is found by instance search: no rank is written for either invariant. At
  `I := Nat`, and at `I := Ordinals.Ordinal.{0}` with an inner body of the limit rank `ω` (an
  existential over a family of unbounded finite ranks, ranked by one manual instance).
* **A weakest precondition inside an invariant** (§5), generic over the language. The body
  `pwp (below a) (dec D) ∅ ⊥ (below a) e Φ ∨ tok`, with an exclusive token `tok` of the base
  algebra, is a one-shot store of a weakest precondition over the names below a lower rank `a`;
  its rank is found automatically. Over the names below a higher rank `b`, give the token, open the
  invariant, take the weakest precondition out, close, and reuse it over the names below `b`. The
  same for a stored masked update over the names below `a`.
* **The predicativity boundary.** The rank found for a weakest precondition over the names below
  `b` is at least `b`, so an invariant storing it has its names at a rank not below `b`: a weakest
  precondition over the names below `b` cannot open it (the side condition of `invP_acc` over the
  names below `b` is false).

## What was awkward

* *Allocating a composite body.* When the body is assembled from several hypotheses
  (`imod invP_alloc … $$ [HQ]`), the body cannot be read off the hypothesis and is written once
  (`(P := iprop(invP N P ∗ Q))`). A body given by one hypothesis is inferred.
* *Mask and domain side conditions.* `invP_alloc` and `invP_acc` ask for the invariant's names
  to be in the domain and in the mask (`nspace r N ⊆ below b`, `nspace r N ⊆ E`). They mention
  the rank `r` found for the body, which is only known after the lemma is applied to the
  hypothesis; tactic blocks in the arguments are run after that unification, so at `Nat` every
  side condition is `by decide`. At the ordinals they are proved by the order laws
  (`Rank.max_lt`, `Rank.lt_succ`, `ofNat_lt_omega`, ...), with the rank found spelled out in
  the proof (`Rank.max (Rank.succ ω) 2`).
* *Ranks are terms.* The rank found at `Nat` is a term such as `Nat.max (Rank.succ 2) 3`, equal
  to `3` by evaluation, so it is checked by `decide` or stated as `3` by unfolding.
* *A body that names its component.* The flags own ghost state of the component of invariants,
  so their signature `U` is found by instance search from the world. As the body of `invP`, whose
  rank is searched for while the body is elaborated, `∃ n, flag n` is given its type
  (`IProp Ordinal.{0} B GF`) so that the world is known first.
* *Weakest preconditions need the rank of the program parameters.* Ranking
  `pwp (below a) (dec D) ∅ ⊥ E e Φ` needs a `ProgramRank` instance (the state interpretation and
  the postcondition of forked threads fit at a common rank) and the mask below `a` (`MaskBelow`,
  found for `below a`, differences and unions).
* *A mask-changing update in a `pwp` goal* needs an atomic expression, so the weakest
  precondition is taken out of the invariant under `fupd_gwp` (a masked update with the mask
  unchanged around the opening), not inside the `pwp` goal.

Nothing else needed an annotation: the persistent handles, the opening, the use of the body
`P` itself (there is no later to strip), and the closing are as in Iris. -/

noncomputable section

namespace NoStepIndex
namespace NestedExamples
open Iris Iris.BI Iris.ProofMode ORA

universe v

/-! ## Nested invariants at `I := Nat` -/

section Nat
variable {B : Type} {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U] [UCMRA B]
  {D : (r : Nat) → U (Carrier B GF r) → IProp Nat B GF}

/-- The rank found for the outer body `invP N P ∗ Q` is `Nat.max (Rank.succ 2) 3`, that is `3`:
the inner handle has the rank `Rank.succ 2` of a handle of a body of rank `2`. -/
example (N : Name → Prop) (P Q : IProp Nat B GF) [HasRank P 2] [HasRank Q 3] :
    HasRank (iprop(invP N P ∗ Q)) 3 := inferInstance

/-- Nested invariants: allocate `invP N P` and `invP M (invP N P ∗ Q)` over the names below `5`,
open the outer one, open the inner one, use `P`, close both. The two namespaces may overlap: the
invariants have different ranks (`2` and `3`), so their names are disjoint. -/
example (N M : Name → Prop) (hN : NSet.Infinite N)
    (hM : NSet.Infinite M) (P Q R : IProp Nat B GF) [HasRank P 2]
    [HasRank Q 3] :
    P ∗ Q ∗ (P -∗ P ∗ R) ⊢ fupd (below 5) (dec D) (below 5) (below 5) R := by
  iintro ⟨HP, HQ, Huse⟩
  imod invP_alloc (D := D) hN (nspace_subset_below (by decide)) $$ HP with #Hi
  imod invP_alloc (D := D) (P := iprop(invP N P ∗ Q)) hM (nspace_subset_below (by decide))
    $$ [HQ] with #Ho
  · isplitl []
    · iexact Hi
    · iexact HQ
  -- open the outer invariant, at the mask `below 5`
  imod invP_acc (D := D) (nspace_subset_below (by decide)) (nspace_subset_below (by decide)) $$ Ho
    with ⟨⟨#Hi', HQ⟩, Hclose⟩
  -- open the inner invariant, at the mask `below 5` minus the outer invariant's names
  imod invP_acc (D := D) (nspace_subset_below (by decide))
    (nspace_subset_below_diff (by decide) (by decide)) $$ Hi' with ⟨HP, Hclose'⟩
  -- use the body `P` itself
  icases Huse $$ HP with ⟨HP, HR⟩
  -- close the inner, then the outer invariant
  imod Hclose' $$ HP
  imod Hclose $$ [HQ]
  · isplitl []
    · iexact Hi
    · iexact HQ
  imodintro
  iexact HR

/-- The same over the whole domain `NSet.univ`, with the full mask. -/
example (N M : Name → Prop) (hN : NSet.Infinite N)
    (hM : NSet.Infinite M) (P Q R : IProp Nat B GF) [HasRank P 2]
    [HasRank Q 3] :
    P ∗ Q ∗ (P -∗ P ∗ R) ⊢ fupd NSet.univ (dec D) NSet.univ NSet.univ R := by
  iintro ⟨HP, HQ, Huse⟩
  imod invP_alloc (D := D) hN nspace_subset_univ $$ HP with #Hi
  imod invP_alloc (D := D) (P := iprop(invP N P ∗ Q)) hM nspace_subset_univ $$ [HQ] with #Ho
  · isplitl []
    · iexact Hi
    · iexact HQ
  imod invP_acc (D := D) nspace_subset_univ nspace_subset_univ $$ Ho
    with ⟨⟨#Hi', HQ⟩, Hclose⟩
  imod invP_acc (D := D) nspace_subset_univ
    (NSet.subset_diff_of_disjoint nspace_subset_univ (nspace_disjoint_of_ne (by decide)))
    $$ Hi' with ⟨HP, Hclose'⟩
  icases Huse $$ HP with ⟨HP, HR⟩
  imod Hclose' $$ HP
  imod Hclose $$ [HQ]
  · isplitl []
    · iexact Hi
    · iexact HQ
  imodintro
  iexact HR

/-- The bound variable of a binder may occur in the namespace of a handle: the rank found,
`Rank.succ 2`, does not depend on it. -/
example (P : IProp Nat B GF) [HasRank P 2] :
    HasRank (iprop(∀ i : Name, invP (· = i) P)) 3 := inferInstance

end Nat

/-! ## Nested invariants at `I := Ordinals.Ordinal.{0}`, with an inner body of rank `ω` -/

section Ordinal
open Ordinals Ordinals.Ordinal
variable {B : Type v} {GF : Type (max 1 v) → Type (max 1 v)}
  [∀ X, UCMRA (GF X)] {U : Type (max 1 v) → Type (max 1 v)} [InvIn GF U] [UCMRA B]
  {D : (r : Ordinal.{0}) → U (Carrier B GF r) → IProp Ordinal.{0} B GF}

/-- The flag of rank `n`: the enabled token of the name `0` at rank `n`, owned in the ghost state
of invariants of rank `n`. The flags have finite, unbounded ranks. -/
abbrev flag (n : Nat) : IProp Ordinal.{0} B GF :=
  ownIn (F := Over U RegF) (ofNat n) (Slots.single 0 Cell.en)

/-- `∃ n, flag n` has no common rank for instance search to find. -/
example : True := by
  fail_if_success have : ∃ r, HasRank (iprop(∃ n : Nat, flag n) : IProp Ordinal.{0} B GF) r :=
    ⟨_, inferInstance⟩
  trivial

/-- The one manual instance: every flag fits at the limit rank `ω`. -/
scoped instance hasRank_exists_flag :
    HasRank (iprop(∃ n : Nat, flag n) : IProp Ordinal.{0} B GF) ω :=
  ⟨Fits.exists fun n => HasRank.fits_of_le (Rank.succ_le_of_lt (ofNat_lt_omega n))⟩

/-- The ranks found: the inner handle has rank `Rank.succ ω`, and the outer body
`invP N (∃ n, flag n) ∗ Q`, with `Q` of rank `2`, has rank `Rank.max (Rank.succ ω) 2`. -/
example (N : Name → Prop) (Q : IProp Ordinal.{0} B GF) [HasRank Q 2] :
    HasRank (iprop(invP N (iprop(∃ n : Nat, flag n) : IProp Ordinal.{0} B GF) ∗ Q))
      (Rank.max (Rank.succ ω) 2) :=
  inferInstance

/-- `2 < ω < Rank.succ ω`. -/
private theorem two_lt_succ_omega : (2 : Ordinal.{0}) < Rank.succ ω :=
  Rank.lt_trans (ofNat_lt_omega 2) (Rank.lt_succ ω)

/-- Nested invariants across a limit rank, over the names below `Rank.succ (Rank.succ ω)`: the inner
invariant has rank `ω`, the outer one rank `Rank.max (Rank.succ ω) 2`. The mask is the set of
the names of rank in `[ω, Rank.succ (Rank.succ ω))`: the flags (enabled tokens of names of finite
rank) are outside it, so the premise is consistent with the enabled tokens of the mask. -/
example (N M : Name → Prop) (hN : NSet.Infinite N)
    (hM : NSet.Infinite M) (Q R : IProp Ordinal.{0} B GF) [HasRank Q 2] :
    (∃ n : Nat, flag n) ∗ Q ∗ ((∃ n : Nat, flag n) -∗ (∃ n : Nat, flag n) ∗ R) ⊢
      fupd (below (Rank.succ (Rank.succ ω))) (dec D)
        (NSet.diff (below (Rank.succ (Rank.succ ω))) (below ω))
        (NSet.diff (below (Rank.succ (Rank.succ ω))) (below ω)) R := by
  have hω : ω < Rank.succ (Rank.succ ω) := Rank.lt_trans (Rank.lt_succ ω) (Rank.lt_succ _)
  have hωt : ω ≤ Rank.max (Rank.succ ω) 2 :=
    Rank.le_trans (Rank.le_succ ω) (Rank.le_max_left _ _)
  have ht : Rank.max (Rank.succ ω) 2 < Rank.succ (Rank.succ ω) :=
    Rank.max_lt (Rank.lt_succ _) (Rank.lt_trans two_lt_succ_omega (Rank.lt_succ _))
  have hne : ω ≠ Rank.max (Rank.succ ω) 2 :=
    Rank.ne_of_lt (Rank.lt_of_lt_of_le (Rank.lt_succ ω) (Rank.le_max_left _ _))
  iintro ⟨HP, HQ, Huse⟩
  imod invP_alloc (D := D) hN (nspace_subset_below hω) $$ HP with #Hi
  imod invP_alloc (D := D) (P := iprop(invP N (iprop(∃ n : Nat, flag n)) ∗ Q)) hM
    (nspace_subset_below ht) $$ [HQ] with #Ho
  · isplitl []
    · iexact Hi
    · iexact HQ
  imod invP_acc (D := D) (nspace_subset_below ht) (nspace_subset_diff_below hωt ht) $$ Ho
    with ⟨⟨#Hi', HQ⟩, Hclose⟩
  imod invP_acc (D := D) (nspace_subset_below hω) (NSet.subset_diff_of_disjoint
      (nspace_subset_diff_below Rank.le_rfl hω) (nspace_disjoint_of_ne hne)) $$ Hi'
    with ⟨HP, Hclose'⟩
  icases Huse $$ HP with ⟨HP, HR⟩
  imod Hclose' $$ HP
  imod Hclose $$ [HQ]
  · isplitl []
    · iexact Hi
    · iexact HQ
  imodintro
  iexact HR

end Ordinal

/-! ## A weakest precondition inside an invariant, generic over the language -/

section WeakestPre
open Iris.ProgramLogic
variable {B : Type} {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U] [UCMRA B]
  {D : (r : Nat) → U (Carrier B GF r) → IProp Nat B GF} [Stratified D]
variable {Expr State Obs Val : Type} [Language Expr State Obs Val]
  [ProgramG (IProp Nat B GF) State Val] [ProgramRank Nat B GF State Val Rank.zero]

/-- An exclusive token of the base algebra. -/
abbrev tok (t : B) : IProp Nat B GF := ownBase t

/-- The token is exclusive. -/
theorem tok_exclusive {t : B} (ht : ¬✓ (t • t)) : tok (GF := GF) t ∗ tok t ⊢ False :=
  (Pred.ownM_op _ _).2.trans <| Pred.ownM_invalid _ <| by
    rwa [World.base_op, World.base_valid_iff]

/-- The rank found for the body: `Nat.max 3 1`, that is `3` (the lower rank `3`, the rank `1` of
the postcondition, the rank `0` of the program parameters and of the token). -/
example (e : Expr) (Φ : Val → IProp Nat B GF) [∀ v, HasRank (Φ v) 1] (t : B) :
    HasRank (iprop(pwp (below 3) (dec D) ∅ ⊥ (below 3) e Φ ∨ tok t)) 3 := inferInstance

/-- A weakest precondition over the names below `3`, stored in an invariant (one-shot, guarded by
an exclusive token, with the rank found automatically), is used over the names below `6`: give the
token, open the invariant, take the weakest precondition out, close it, and reuse the weakest
precondition over the names below `6` with the mask `below 6`. -/
example (e : Expr) (Φ : Val → IProp Nat B GF) [∀ v, HasRank (Φ v) 1] (N : Name → Prop)
    (t : B) (ht : ¬✓ (t • t)) :
    invP N (iprop(pwp (below 3) (dec D) ∅ ⊥ (below 3) e Φ ∨ tok t)) ∗ tok t ⊢
      pwp (below 6) (dec D) ∅ ⊥ (below 6) e Φ := by
  iintro ⟨#Hinv, Htok⟩
  iapply fupd_gwp
  imod invP_acc (D := D) (nspace_subset_below (by decide)) (nspace_subset_below (by decide))
    $$ Hinv with ⟨Hbody, Hclose⟩
  icases Hbody with (Hwp | Htok')
  · imod Hclose $$ [Htok]
    · iright
      iexact Htok
    imodintro
    iapply gwp_mask_mono (below_mono (by decide : (3 : Nat) ≤ 6))
    iapply gwp_below_mono (by decide : (3 : Nat) ≤ 6)
    iexact Hwp
  · iexfalso
    iapply tok_exclusive ht
    isplitl [Htok]
    · iexact Htok
    · iexact Htok'

/-- The same over the whole domain `NSet.univ`. -/
example (e : Expr) (Φ : Val → IProp Nat B GF) [∀ v, HasRank (Φ v) 1] (N : Name → Prop)
    (t : B) (ht : ¬✓ (t • t)) :
    invP N (iprop(pwp (below 3) (dec D) ∅ ⊥ (below 3) e Φ ∨ tok t)) ∗ tok t ⊢
      pwp NSet.univ (dec D) ∅ ⊥ NSet.univ e Φ := by
  iintro ⟨#Hinv, Htok⟩
  iapply fupd_gwp
  imod invP_acc (D := D) nspace_subset_univ nspace_subset_univ $$ Hinv with ⟨Hbody, Hclose⟩
  icases Hbody with (Hwp | Htok')
  · imod Hclose $$ [Htok]
    · iright
      iexact Htok
    imodintro
    iapply gwp_mask_mono (below_subset_univ 3)
    iapply gwp_below_univ
    iexact Hwp
  · iexfalso
    iapply tok_exclusive ht
    isplitl [Htok]
    · iexact Htok
    · iexact Htok'

/-! ### The predicativity boundary -/

/-- The rank found for a weakest precondition over the names below `6` is `Nat.max 6 1`, that is
`6`: an invariant storing it has its names at rank `6`. -/
example (e : Expr) (Φ : Val → IProp Nat B GF) [∀ v, HasRank (Φ v) 1] :
    HasRank (pwp (below 6) (dec D) ∅ ⊥ (below 6) e Φ) (Nat.max 6 1) := inferInstance

/-- The boundary: an invariant storing a weakest precondition over the names below `6` has its
names at the rank found, `Nat.max 6 1`, outside the names below `6`. So the accessor `invP_acc`
over the domain `below 6`, the one a weakest precondition over the names below `6` runs in, does
not apply to it: its side condition is false. (The invariant is opened over the names below a
higher rank, as above.) -/
example (N : Name → Prop) (hN : ∃ i, N i) :
    ¬NSet.Subset (nspace (Nat.max 6 1) N : NSet (IName Nat)) (below 6) :=
  nspace_not_subset_below hN (by decide)

/-- In general the rank found for a weakest precondition over the names below `b` is a maximum
with `b` as its first argument (`HasRank.pwp_iface`), hence at least `b`, and the names of an
invariant storing it are never below `b`. -/
example {I : Type} [Rank I] {b r : I} {N : Name → Prop} (hN : ∃ i, N i) :
    ¬NSet.Subset (nspace (Rank.max b r) N) (below b) :=
  nspace_not_subset_below hN (Rank.le_max_left b r)

end WeakestPre

/-! ## A masked update inside an invariant

Note 1, §5: "a masked update defined entirely at `a` is already an example of such a storable
higher-order contract". -/

section StoredUpdate
variable {B : Type} {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U] [UCMRA B]
  {D : (r : Nat) → U (Carrier B GF r) → IProp Nat B GF} [Stratified D]

/-- The rank found for a masked update over the names below `3` with a postcondition of rank `1`
is `Nat.max 3 1`, that is `3`; with a mask built from `below 3` by a difference. -/
example (R : IProp Nat B GF) [HasRank R 1] (N : Name → Prop) :
    HasRank (fupd (below 3) (dec D) (below 3) (NSet.diff (below 3) (nspace 1 N)) R) 3 :=
  inferInstance

/-- A masked update over the names below `3`, stored in a one-shot invariant, is run over the
names below `6` with the mask `below 6`. -/
example (R : IProp Nat B GF) [HasRank R 1] (N : Name → Prop) (t : B) (ht : ¬✓ (t • t)) :
    invP N (iprop(fupd (below 3) (dec D) (below 3) (below 3) R ∨ tok t)) ∗ tok t ⊢
      fupd (below 6) (dec D) (below 6) (below 6) R := by
  iintro ⟨#Hinv, Htok⟩
  imod invP_acc (D := D) (nspace_subset_below (by decide)) (nspace_subset_below (by decide))
    $$ Hinv with ⟨Hbody, Hclose⟩
  icases Hbody with (Hu | Htok')
  · imod Hclose $$ [Htok]
    · iright
      iexact Htok
    iapply fupd_mask_mono (below_mono (by decide : (3 : Nat) ≤ 6))
    iapply fupd_below_mono (by decide : (3 : Nat) ≤ 6)
    iexact Hu
  · iexfalso
    iapply tok_exclusive ht
    isplitl [Htok]
    · iexact Htok
    · iexact Htok'

end StoredUpdate

end NestedExamples
end NoStepIndex

end

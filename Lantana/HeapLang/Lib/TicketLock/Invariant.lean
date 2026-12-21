/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Triple
public import Lantana.HeapLang.TemporalLaws
public import Lantana.Lib.GhostMap
public import Lantana.Lib.GhostVar
public import Lantana.Lib.LockLevel
public import NoStepIndex.ProofMode.Invariants
public import NoStepIndex.ProofMode.Codes

/-! # The ticket lock: program, ghost state and invariant

The ticket lock on the pair `(next, curr)` of the next ticket and the ticket served. Its ghost
state is a map of tickets, a map of unlock obligations, the lock token (a ghost variable of the
ticket served), the level of the lock (`lockLevel`) and the alive token (a ghost variable of
`Unit`, whose full fraction deletes the lock); the library asks the signature for each of them
(`GhostMapIn`, `Component`) on the declarations that use them. The lock invariant keeps `next` by
a `NextCell`, the points-to or a part of it beside another invariant, so that the lock and its
specifications are stated once for both. The protected resource is a code `R`.

The contents of the invariants are codes; the handles the client holds are propositions with a
code. The lemmas on the tickets that the specifications use close the file.

## Main statements
`NextCell`, `lockInv`, `lockTokenInv`, `isFairLockWith`, `isFairLock`, `lockToken`,
`ticketSt_release`, `tickets_insert`, `tickets_update` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.TicketLock
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure Iris.Std.PartialMap

/-! ## The programs -/

/-- `λ _, (ref 0, ref 0)`: the pair `(next, curr)`. -/
def init : Val := hl_val(λ _, (ref(#0), ref(#0)))

/-- Take a ticket (`faa next 1`) and wait until it is served. -/
def acquire : Val := hl_val(λ lnc, let next := fst(lnc); let curr := snd(lnc);
  let my := faa(next, #1); (rec loop _ := if !curr = my then #() else loop #()) #())

/-- Serve the next ticket. -/
def release : Val := hl_val(λ lnc, let curr := snd(lnc); curr ← !curr + #1)

/-- Serve the next ticket as `release` does, then free both cells. -/
def delete : Val := hl_val(λ lnc, let next := fst(lnc); let curr := snd(lnc);
  curr ← !curr + #1; free(next); free(curr))

/-- The integer `n` as a value. -/
abbrev vz (n : Int) : Val := .lit (.int n)

/-- The lock `(next, curr)`. -/
abbrev vLock (next curr : Loc) : Val := hl_val((#next, #curr))

/-- The namespace of the lock. -/
abbrev ticketLockN : Namespace := nroot.@"ticket_lock"

/-- The namespace of the lock invariant. -/
abbrev invN : Namespace := ticketLockN.@"inv"

/-- The namespace of the holders' commitments to release. -/
abbrev eventuallyN : Namespace := ticketLockN.@"ev"

/-- The namespace of the token's invariant. -/
abbrev tokenN : Namespace := ticketLockN.@"token"

/-! ## The ghost state -/

/-- Finite maps keyed by the integers, the tickets. -/
abbrev IntMap (V : Type _) := Std.ExtTreeMap Int V compare

/-- What the ticket map records of a waiting ticket: its container, the layer of the container
and the measure of the unlock obligation it will get; `none` once served. -/
abbrev TicketInfo := Option (OblId × Layer × Measure)

/-- The ghost names of a lock. -/
structure TicketLockName where
  /-- The ticket map. -/
  γt : GName
  /-- The map of unlock obligations. -/
  γo : GName
  /-- The lock token. -/
  γk : GName
  /-- The level of the lock. -/
  γc : GName
  /-- The alive token. -/
  γa : GName

/-! ## The invariants -/

/-- How the lock invariant keeps `next` when `n` is the last ticket taken: its part `own next n`,
which opens to the whole points-to for the two atomic steps on `next`, `faa` inside the lock
invariant and `free` after the lock is deleted. -/
structure NextCell (S : Sig) where
  /-- The lock invariant's part of `next ↦ n`. -/
  own : Loc → Int → S.iProp
  /-- The part has a code, so that the lock invariant holds it. -/
  own_hasCode (next : Loc) (n : Int) : HasCode S.level (own next n)
  /-- Inside the lock invariant, the part opens to `next ↦ n` for `faa` and closes at
  `n + 1`. -/
  faa (G : S.Know) (next : Loc) (n : Int) :
    own next n ⊢ |={⊤ \ ↑invN, ∅}=>m[G] next ↦ vz n ∗
      (next ↦ vz (n + 1) ={∅, ⊤ \ ↑invN}=∗m[G] own next (n + 1))
  /-- After the lock is deleted, the part opens to `next ↦ n` for `free`. -/
  free (G : S.Know) (next : Loc) (n : Int) :
    own next n ⊢ |={⊤, ∅}=>m[G] next ↦ vz n ∗
      (pointsTo next (DFrac.own 1) (none : Option Val) ={∅, ⊤}=∗m[G] True)

attribute [instance] NextCell.own_hasCode

section Invariant
variable {S : Sig}

/-- The lock invariant keeps `next ↦ n`. -/
abbrev NextCell.pointsTo : NextCell S where
  own next n := next ↦ vz n
  own_hasCode _ _ := inferInstance
  faa G _ _ := by
    iintro H
    imod (fupd_mask_subset (β := S.bound) (d := S.level.dec G) (E₁ := ⊤ \ ↑invN) (E₂ := ∅)
      LawfulSet.empty_subset) with Hclose
    imodintro
    iframe H
    iintro H
    imod Hclose
    imodintro
    iexact H
  free G _ _ := by
    iintro H
    imod (fupd_mask_subset (β := S.bound) (d := S.level.dec G) (E₁ := ⊤) (E₂ := ∅)
      LawfulSet.empty_subset) with Hclose
    imodintro
    iframe H
    iintro -
    imod Hclose
    imodintro
    ipureintro
    trivial

/-- The holder's part of `curr` after its release, and the lock's resource: what the holder's
finally promises. -/
abbrev released (curr : Loc) (c : Int) (R : S.Code) : S.Code :=
  code(curr ↦{.own Qp.threeQuarters} vz (c + 1) ∗ R)

/-- The lock token's invariant: nobody holds the lock (the full ghost variable), or the holder of
ticket `c + 1` (half of the variable) with its part of `curr` and its unlock obligation `κ`, to
be released eventually. -/
abbrev lockTokenInv [Component (GenMap (GhostVarR Int)) S.Base]
    [GhostMapIn Int (Option OblId) IntMap S.Base] (γo γk : GName) (curr : Loc) (R : S.Code) :
    S.Code :=
  code(∃ c : Int, (γk ↪VAR c) ∨
    (∃ κ : OblId, (γk ↪VAR{.own (Qp.half 1)} c) ∗
      curr ↦{.own Qp.threeQuarters} vz c ∗ (γo ↪◯MAP[c + 1]{.discard} some κ) ∗
      finallyI 0 eventuallyN κ (Qp.half 1) (released curr c R)))

/-- The state of ticket `t` when `c` is served and `n` was taken last: served (with its unlock
obligation discharged), the next one, or waiting in its container `g` at layer `ℓ`. -/
def ticketSt [GhostMapIn Int TicketInfo IntMap S.Base]
    [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap LockLevelR) S.Base]
    (γt γo γc : GName) (c n t : Int) : S.iProp :=
  iprop((∃ κ : OblId, ⌜0 ≤ t ∧ t ≤ c⌝ ∗ (γt ↪◯MAP[t]{.discard} (none : TicketInfo)) ∗
      (γo ↪◯MAP[t]{.discard} some κ) ∗ Obl.discharged κ) ∨
    ⌜t = c + 1⌝ ∨
    (∃ (g : OblId) (ℓ : Layer) (μ : Measure), ⌜c + 1 < t ∧ t ≤ n⌝ ∗
      (γt ↪◯MAP[t]{.own (Qp.half 1)} (some (g, ℓ, μ) : TicketInfo)) ∗
      (γo ↪◯MAP[t] (none : Option OblId)) ∗ lockLevelLb γc ℓ ∗ oblKids g ∅ ∗ Wit.layer g ℓ))

instance ticketSt_hasRank [GhostMapIn Int TicketInfo IntMap S.Base]
    [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap LockLevelR) S.Base]
    (γt γo γc : GName) (c n t : Int) : HasRank (ticketSt (S := S) γt γo γc c n t) Rank.zero := by
  unfold ticketSt; infer_instance

/-- The next owner, not yet aware of its turn: its container `g` holds the unlock obligation `κ`
that the releasing thread allocated, with fuel `μ`, and the lock's resources. -/
abbrev nextOwner [GhostMapIn Int TicketInfo IntMap S.Base] (γt : GName) (curr : Loc)
    (R : S.Code) (c : Int) (ℓ : Layer) (κ : OblId) : S.Code :=
  code(∃ (g : OblId) (μ : Measure),
    (γt ↪◯MAP[c + 1]{.own (Qp.half 1)} (some (g, ℓ, μ) : TicketInfo)) ∗
    finallyI 0 eventuallyN κ (Qp.half 1) (released curr c R) ∗ oblKids g {κ} ∗ oblKids κ ∅ ∗
    Obl.fuel κ ℓ μ ∗ curr ↦{.own Qp.threeQuarters} vz c ∗ R)

/-- The lock is free (`c = n`), or ticket `c + 1` holds it or is about to, with its unlock
obligation `κ`. -/
abbrev holderSt [GhostMapIn Int TicketInfo IntMap S.Base]
    [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap LockLevelR) S.Base]
    (γt γo γc : GName) (curr : Loc) (R : S.Code) (c n : Int) : S.Code :=
  code((⌜c = n⌝ ∗ curr ↦{.own Qp.threeQuarters} vz c ∗ R) ∨
    (⌜c < n⌝ ∗ ∃ (ℓ : Layer) (κ : OblId), lockLevelLb γc ℓ ∗ Wit.layer κ ℓ ∗
      (γo ↪◯MAP[c + 1]{.discard} some κ) ∗
      finallyI 0 eventuallyN κ (Qp.half 1) (released curr c R) ∗
      (nextOwner γt curr R c ℓ κ ∨ (γt ↪◯MAP[c + 1]{.discard} (none : TicketInfo)))))

/-- The alive branch of the lock invariant, which keeps `next` by `X` and a quarter of `curr`
(the holder has the other three quarters). -/
abbrev lockInvAlive [GhostMapIn Int TicketInfo IntMap S.Base]
    [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap LockLevelR) S.Base]
    (X : NextCell S) (γt γo γc : GName) (next curr : Loc) (R : S.Code) : S.Code :=
  code(∃ (n c : Int) (tickets : IntMap TicketInfo) (obls : IntMap (Option OblId)),
    X.own next n ∗ curr ↦{.own Qp.quarter} vz c ∗ (γt ↪●MAP tickets) ∗
    (γo ↪●MAP obls) ∗
    ⌜(∀ t, (get? tickets t).isSome ↔ 0 ≤ t ∧ t ≤ n) ∧
      (∀ t, (get? obls t).isSome ↔ 0 ≤ t ∧ t ≤ n) ∧ 0 ≤ c ∧ c ≤ n⌝ ∗
    ([∗map] t ↦ _x ∈ tickets, ticketSt γt γo γc c n t) ∗ holderSt γt γo γc curr R c n)

/-- The lock invariant: deleted (the full alive token), or alive. -/
abbrev lockInv [GhostMapIn Int TicketInfo IntMap S.Base]
    [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap LockLevelR) S.Base]
    [Component (GenMap (GhostVarR Unit)) S.Base] (X : NextCell S) (γt γo γc γa : GName)
    (next curr : Loc) (R : S.Code) : S.Code :=
  code((γa ↪VAR ()) ∨ lockInvAlive X γt γo γc next curr R)

end Invariant

/-! ## The handles -/

section Handles
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]

/-- The lock token of the holder of the unlock obligation `κu`. -/
def lockToken (γ : TicketLockName) (κu : OblId) : S.iProp :=
  iprop(∃ c : Int, (γ.γk ↪VAR{.own (Qp.half 1)} c) ∗
    (γ.γt ↪◯MAP[c + 1]{.discard} (none : TicketInfo)) ∗ (γ.γo ↪◯MAP[c + 1]{.discard} some κu))

instance lockToken_hasCode (γ : TicketLockName) (κu : OblId) :
    HasCode S.level (lockToken (S := S) γ κu) := by
  unfold lockToken; infer_instance

variable [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]

/-- The ticket lock `tl` with ghost names `γ`, protecting `R`, whose invariant keeps `next` by
`X`. -/
def isFairLockWith (X : NextCell S) (tl : Val) (γ : TicketLockName) (R : S.Code) : S.iProp :=
  iprop(∃ next curr : Loc, ⌜tl = vLock next curr⌝ ∗
    alwaysI 1 invN (lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) ∗
    alwaysI 1 tokenN (lockTokenInv γ.γo γ.γk curr R))

instance isFairLockWith_persistent (X : NextCell S) (tl : Val) (γ : TicketLockName)
    (R : S.Code) : Persistent (isFairLockWith X tl γ R) := by
  unfold isFairLockWith; infer_instance

instance isFairLockWith_hasCode (X : NextCell S) (tl : Val) (γ : TicketLockName) (R : S.Code) :
    HasCode S.level (isFairLockWith X tl γ R) := by
  unfold isFairLockWith; infer_instance

/-- The ticket lock `tl` with ghost names `γ`, protecting `R`. -/
abbrev isFairLock (tl : Val) (γ : TicketLockName) (R : S.Code) : S.iProp :=
  isFairLockWith NextCell.pointsTo tl γ R

end Handles

/-! ## A lock that cannot be deleted

The holder of the discarded alive token knows that the lock invariant stays in its alive branch;
the always of the lock invariant is then registered with the canonical property of the alive
branch, so that the trace sees it. -/

/-- The always of the code `p` at the level `s`, registered with the trace property `T` in place
of the canonical property of `p`, has a code. Not an instance: the label of a code given by a
reducible definition does not match its key. -/
abbrev alwaysIGuarAt_hasCode {S : Sig} (s : Ordinal.{0}) (N : Namespace) (p : S.Code)
    (T : TrProp (EventCfg Exp State Empty)) :
    HasCode S.level (alwaysIGuarAt s N ⟨S.rank, p.form⟩ T) := by
  rw [alwaysIGuarAt_unfold, Code.invAt_form]; infer_instance

section Alive
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]

/-- A lock that cannot be deleted: the always of the lock invariant registered with the
canonical property of its alive branch. -/
def isFairLockAliveWith (X : NextCell S) (tl : Val) (γ : TicketLockName) (R : S.Code) :
    S.iProp :=
  iprop(isFairLockWith X tl γ R ∗ ∃ next curr : Loc, ⌜tl = vLock next curr⌝ ∗
    alwaysIGuarAt 1 invN ⟨S.rank, (lockInv X γ.γt γ.γo γ.γc γ.γa next curr R).form⟩
      (S.canon 1 (lockInvAlive X γ.γt γ.γo γ.γc next curr R)))

instance isFairLockAliveWith_persistent (X : NextCell S) (tl : Val) (γ : TicketLockName)
    (R : S.Code) : Persistent (isFairLockAliveWith X tl γ R) := by
  unfold isFairLockAliveWith; infer_instance

instance isFairLockAliveWith_hasCode (X : NextCell S) (tl : Val) (γ : TicketLockName)
    (R : S.Code) : HasCode S.level (isFairLockAliveWith X tl γ R) := by
  have (next curr : Loc) := alwaysIGuarAt_hasCode 1 invN
    (lockInv X γ.γt γ.γo γ.γc γ.γa next curr R)
    (S.canon 1 (lockInvAlive X γ.γt γ.γo γ.γc next curr R))
  unfold isFairLockAliveWith; infer_instance

theorem isFairLockAliveWith_isFairLockWith (X : NextCell S) (tl : Val) (γ : TicketLockName)
    (R : S.Code) : isFairLockAliveWith X tl γ R ⊢ isFairLockWith X tl γ R := by
  unfold isFairLockAliveWith
  iintro ⟨H, -⟩
  iexact H

/-- A lock that cannot be deleted. -/
abbrev isFairLockAlive (tl : Val) (γ : TicketLockName) (R : S.Code) : S.iProp :=
  isFairLockAliveWith NextCell.pointsTo tl γ R

end Alive

end Lantana.HeapLang.TicketLock

end

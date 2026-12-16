/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Lib.GhostMap
public import Lantana.HeapLang.Examples.Lib
public import Lantana.BaseLogic.LockLevel
public import Lantana.BaseLogic.Ranks

/-! # The starvation-free ticket lock: program, ghost state and invariant

The program (`init`, `acquire` with its spin loop `spin`, `release`), the ghost state
(`TicketLock2G`: the ghost maps `γt` of the tickets' obligations and `γa` of their
acknowledgements, and the level `γc` of the lock, `γ ↪LOCK{dq} ℓ`) and the invariant `lockInv`:
`next ↦ n`, half of `curr ↦ c` and, for each ticket `t ≤ n`, its obligation `κ` with a witness at
the layer `tkLayer ℓ t`, discharged if `t ≤ c`, else with half of
`finallyI eventuallyN κ (curr ↦ t ∗ R)`. The entries of the big conjunctions are definitions
(`ticketEntry`, `ackEntry`, with `_iff` lemmas), so that an entry taken out can be put back.

See `Lantana/HeapLang/Examples/TicketLock2.lean` for an overview.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock2

open Iris Iris.BI NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Iris.Std (get? insert delete)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The program -/

/-- `λ _, (ref 0, ref 0)`: the next ticket and the ticket being served. -/
def init : Val := hl_val(λ _, (ref(#0), ref(#0)))

/-- Take a ticket, and spin until it is served. -/
def acquire : Val :=
  hl_val(λ lnc,
    let next := fst(lnc);
    let curr := snd(lnc);
    let myTicket := faa(next, #1);
    (rec loop _ := if !curr = myTicket then #() else loop #()) #())

/-- Serve the next ticket. -/
def release : Val := hl_val(λ lnc, let curr := snd(lnc); curr ← !curr + #1)

/-- The spin loop of `acquire`, waiting for the ticket `my` to be served. -/
abbrev spin (curr : Loc) (my : Int) : Val :=
  hl_val(rec loop _ := if !#curr = #my then #() else loop #())

/-! ## Ghost state -/

/-- The cameras of the lock: the obligations and the acknowledgements of
the tickets, and the level of the lock. -/
class TicketLock2G (GF : WorldSig) where
  [ticketG : GhostMapG GF Int OblId IntMap]
  [ackG : GhostMapG GF Int Bool IntMap]
  [levelG : LockLevelG GF]

attribute [reducible, instance] TicketLock2G.ticketG TicketLock2G.ackG TicketLock2G.levelG

/-- The ghost names of a lock. -/
structure TicketLockName where
  /-- The obligations of the tickets. -/
  γt : GName
  /-- The acknowledgements of the tickets. -/
  γa : GName
  /-- The level of the lock. -/
  γc : GName

/-- The namespaces of the lock, of its invariant and of the unlock obligations. -/
def ticketLockN : Namespace := nroot.@"ticket_lock"
def invN : Namespace := ticketLockN.@"inv"
def eventuallyN : Namespace := ticketLockN.@"eventually"

theorem eventuallyN_subset : (↑eventuallyN : CoPset) ⊆ ⊤ \ ↑invN := by
  intro p hp
  refine Iris.Std.LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩
  exact ndot_ne_disjoint ticketLockN (by decide) p ⟨hp, h'⟩

/-- The layer of the obligation of the ticket `t` of a lock at level `ℓ`. -/
abbrev tkLayer (ℓ : Layer) (t : Int) : Layer := ℓ +ₕ Ordinals.Ordinal.ofNat t.toNat

/-- A layer above `ω`, for the waiting of `acquire`. -/
abbrev aleph : Layer := Ordinals.Ordinal.succ ω

theorem omega_lt_aleph (ℓ : Layer) : ℓ +ₕ ω < ℓ +ₕ aleph :=
  Ordinals.Ordinal.nadd_lt_nadd_left (Ordinals.Ordinal.lt_succ ω) ℓ

theorem lt_tkLayer (ℓ : Layer) {t : Int} (ht : 0 < t) : ℓ < tkLayer ℓ t := by
  have h := Ordinals.Ordinal.nadd_lt_nadd_left (a := ℓ)
    (Ordinals.Ordinal.ofNat_lt_ofNat_iff.mpr (show 0 < t.toNat by omega))
  rwa [Ordinals.Ordinal.ofNat_zero, Ordinals.Ordinal.nadd_zero] at h

theorem tkLayer_lt_tkLayer {ℓ ℓ' : Layer} {t t' : Int} (hℓ : ℓ ≤ ℓ') (ht : 0 ≤ t)
    (htt : t < t') : tkLayer ℓ t < tkLayer ℓ' t' :=
  Ordinals.Ordinal.lt_of_le_of_lt
    (Ordinals.Ordinal.nadd_le_nadd hℓ (Ordinals.Ordinal.le_refl _))
    (Ordinals.Ordinal.nadd_lt_nadd_left
      (Ordinals.Ordinal.ofNat_lt_ofNat_iff.mpr (by omega)) ℓ')

theorem tkLayer_lt_omega (ℓ : Layer) (t : Int) : tkLayer ℓ t < ℓ +ₕ ω :=
  Ordinals.Ordinal.nadd_lt_nadd_left (Ordinals.Ordinal.ofNat_lt_omega _) ℓ

/-- The value of an integer. -/
abbrev vInt (n : Int) : Val := hl_val(#n)

/-- Half of a points-to. -/
abbrev half : DFrac := .own (1 : Qp).half

/-! ## The invariant -/

section Invariant
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLock2G GF] [FairChoices Idx]

/-- The ticket `t`, whose obligation is `κ`: its registration, the witness of `κ` at the layer
`ℓ + t` for a level `ℓ` the lock has had; and `κ` is discharged if `t` has been served, or `t`
is pending and half of the finally of `κ` says that it will be served. -/
def ticketEntry (γt γc : GName) (curr : Loc) (R : IProp GF) {r : GF.I} [HasRank R r]
    (c n t : Int) (κ : OblId) : IProp GF :=
  iprop((∃ ℓ : Layer, (γt ↪◯MAP[t]{.discard} κ) ∗ Wit.layer κ (tkLayer ℓ t) ∗
      lockLevelLb γc ℓ) ∗
    ((⌜0 ≤ t ∧ t ≤ c⌝ ∧ Obl.discharged κ) ∨
      (⌜c + 1 ≤ t ∧ t ≤ n⌝ ∧
        finallyI eventuallyN κ (1 : Qp).half iprop(curr ↦{half} some (vInt t) ∗ R))))

instance ticketEntry_hasRank (γt γc : GName) (curr : Loc) (R : IProp GF) {r : GF.I}
    [HasRank R r] (c n t : Int) (κ : OblId) :
    HasRank (ticketEntry γt γc curr R c n t κ) (Rank.succ r) := by
  unfold ticketEntry; infer_instance

/-- The acknowledgement of the ticket `t`: served tickets are acknowledged, the next one is
being served, and the later ones are not acknowledged (the other half is with their thread). -/
def ackEntry (γa : GName) (c n t : Int) : IProp GF :=
  iprop((⌜0 ≤ t ∧ t ≤ c⌝ ∧ (γa ↪◯MAP[t]{.discard} true)) ∨ ⌜t = c + 1⌝ ∨
    (⌜c + 1 < t ∧ t ≤ n⌝ ∧ (γa ↪◯MAP[t]{half} false)))

instance ackEntry_hasRank (γa : GName) (c n t : Int) :
    HasRank (ackEntry (GF := GF) γa c n t) Rank.zero := by
  unfold ackEntry; infer_instance

/-- The invariant of the lock: `next ↦ n`, half of `curr ↦ c`; the tickets
`0 … n` with their obligations and acknowledgements; and the lock is free with `R` and the other
half of `curr`, or the next ticket `c + 1` is not acknowledged yet (and the lock is free), or it
has been taken by its thread. -/
def lockInv (γt γa γc : GName) (next curr : Loc) (R : IProp GF) {r : GF.I} [HasRank R r] :
    IProp GF :=
  iprop(∃ (n c : Int) (tickets : IntMap OblId) (acks : IntMap Bool),
    next ↦ some (vInt n) ∗ curr ↦{half} some (vInt c) ∗
    ((γt ↪●MAP tickets) ∗ (γa ↪●MAP acks)) ∗
    ⌜∀ t, (get? tickets t).isSome ↔ (get? acks t).isSome⌝ ∗
    ⌜0 ≤ c ∧ c ≤ n⌝ ∗
    ⌜∀ t, (get? tickets t).isSome ↔ (0 ≤ t ∧ t ≤ n)⌝ ∗
    bigSepM (M := IntMap) (fun t κ => ticketEntry γt γc curr R c n t κ) tickets ∗
    bigSepM (M := IntMap) (fun t (_ : Bool) => ackEntry γa c n t) acks ∗
    ((⌜c = n⌝ ∧ (curr ↦{half} some (vInt c) ∗ R)) ∨
      (⌜c < n⌝ ∧ (((γa ↪◯MAP[c + 1]{half} false) ∗ curr ↦{half} some (vInt c) ∗ R) ∨
        (γa ↪◯MAP[c + 1]{.discard} true)))))

instance lockInv_hasRank (γt γa γc : GName) (next curr : Loc) (R : IProp GF) {r : GF.I}
    [HasRank R r] : HasRank (lockInv γt γa γc next curr R) (Rank.succ r) := by
  unfold lockInv; infer_instance

/-- The holder of the lock serving `u`: the other half of `curr`, the
registration of its unlock obligation `κu` at `u + 1`, and half of its finally. -/
def lockToken (tl : Val) (γ : TicketLockName) (κu : OblId) (R : IProp GF) {r : GF.I}
    [HasRank R r] : IProp GF :=
  iprop(∃ (next curr : Loc) (u : Int), ⌜tl = hl_val((#next, #curr))⌝ ∧
    (curr ↦{half} some (vInt u) ∗ (γ.γt ↪◯MAP[u + 1]{.discard} κu) ∗
      finallyI eventuallyN κu (1 : Qp).half iprop(curr ↦{half} some (vInt (u + 1)) ∗ R)))

instance lockToken_hasRank (tl : Val) (γ : TicketLockName) (κu : OblId) (R : IProp GF)
    {r : GF.I} [HasRank R r] : HasRank (lockToken tl γ κu R) (Rank.succ r) := by
  unfold lockToken; infer_instance

/-- The lock `tl` protecting `R`. -/
def isFairLock (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] :
    IProp GF :=
  iprop(∃ next curr : Loc, ⌜tl = hl_val((#next, #curr))⌝ ∧
    alwaysI invN (lockInv γ.γt γ.γa γ.γc next curr R))

instance isFairLock_hasRank (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] : HasRank (isFairLock tl γ R) (Rank.succ (Rank.succ r)) := by
  unfold isFairLock; infer_instance

/-- The fraction `dq` of the level `ℓ` of the lock (notation `γ ↪LOCK{dq} ℓ`). -/
abbrev ownFairLockLevel (γ : TicketLockName) (ℓ : Layer) (dq : DFrac) : IProp GF :=
  lockLevel γ.γc dq ℓ

instance isFairLock_persistent (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] : Persistent (isFairLock tl γ R) := by
  unfold isFairLock; infer_instance

omit [InvGS GF] [ModelGS Idx GF] [HeapGS GF] in
theorem lock_reconfig (γ : TicketLockName) {ℓ₁ ℓ₂ : Layer} (h : ℓ₁ ≤ ℓ₂) :
    ownFairLockLevel (GF := GF) γ ℓ₁ (.own 1) ⊢ |==> ownFairLockLevel γ ℓ₂ (.own 1) :=
  lockLevel_update γ.γc h

omit [InvGS GF] [ModelGS Idx GF] [HeapGS GF] in
theorem lock_config_persist (γ : TicketLockName) (dq : DFrac) (ℓ : Layer) :
    ownFairLockLevel (GF := GF) γ ℓ dq ⊢ |==> ownFairLockLevel γ ℓ .discard :=
  lockLevel_persist γ.γc dq ℓ

/-- `ticketEntry` unfolded (for `icases`, which does not unfold definitions). -/
theorem ticketEntry_iff (γt γc : GName) (curr : Loc) (R : IProp GF) {r : GF.I} [HasRank R r]
    (c n t : Int) (κ : OblId) :
    ticketEntry γt γc curr R c n t κ ⊣⊢
      (∃ ℓ : Layer, (γt ↪◯MAP[t]{.discard} κ) ∗ Wit.layer κ (tkLayer ℓ t) ∗
        lockLevelLb γc ℓ) ∗
      ((⌜0 ≤ t ∧ t ≤ c⌝ ∧ Obl.discharged κ) ∨
        (⌜c + 1 ≤ t ∧ t ≤ n⌝ ∧
          finallyI eventuallyN κ (1 : Qp).half iprop(curr ↦{half} some (vInt t) ∗ R))) := by
  unfold ticketEntry; exact .rfl

omit [InvGS GF] [ModelGS Idx GF] [HeapGS GF] in
/-- `ackEntry` unfolded. -/
theorem ackEntry_iff (γa : GName) (c n t : Int) :
    ackEntry (GF := GF) γa c n t ⊣⊢
      (⌜0 ≤ t ∧ t ≤ c⌝ ∧ (γa ↪◯MAP[t]{.discard} true)) ∨ ⌜t = c + 1⌝ ∨
        (⌜c + 1 < t ∧ t ≤ n⌝ ∧ (γa ↪◯MAP[t]{half} false)) := by
  unfold ackEntry; exact .rfl

/-- A ticket stays registered when more tickets are taken. -/
theorem ticketEntry_take (γt γc : GName) (curr : Loc) (R : IProp GF) {r : GF.I} [HasRank R r]
    {c n n' t : Int} (κ : OblId) (h : n ≤ n') :
    ticketEntry γt γc curr R c n t κ ⊢ ticketEntry γt γc curr R c n' t κ := by
  unfold ticketEntry
  iintro ⟨H1, (⟨%ht, H2⟩ | ⟨%ht, H2⟩)⟩
  · iframe H1
    ileft
    isplit
    · ipureintro
      exact ht
    · iexact H2
  · iframe H1
    iright
    isplit
    · ipureintro
      omega
    · iexact H2

omit [InvGS GF] [ModelGS Idx GF] [HeapGS GF] in
/-- An acknowledgement stays when more tickets are taken. -/
theorem ackEntry_take (γa : GName) {c n n' t : Int} (h : n ≤ n') :
    ackEntry (GF := GF) γa c n t ⊢ ackEntry γa c n' t := by
  unfold ackEntry
  iintro (⟨%ht, #H⟩ | %ht | ⟨%ht, H⟩)
  · ileft
    isplit
    · ipureintro
      exact ht
    · iexact H
  · iright
    ileft
    ipureintro
    exact ht
  · iright
    iright
    isplit
    · ipureintro
      omega
    · iexact H

/-- A ticket other than the next one stays registered when the next one is served. -/
theorem ticketEntry_serve (γt γc : GName) (curr : Loc) (R : IProp GF) {r : GF.I} [HasRank R r]
    {c n t : Int} (κ : OblId) (ht : t ≠ c + 1) :
    ticketEntry γt γc curr R c n t κ ⊢ ticketEntry γt γc curr R (c + 1) n t κ := by
  unfold ticketEntry
  iintro ⟨H1, (⟨%ht', H2⟩ | ⟨%ht', H2⟩)⟩
  · iframe H1
    ileft
    isplit
    · ipureintro
      omega
    · iexact H2
  · iframe H1
    iright
    isplit
    · ipureintro
      omega
    · iexact H2

omit [InvGS GF] [ModelGS Idx GF] [HeapGS GF] in
/-- When the next ticket `c + 1` has been acknowledged and is served, the acknowledgements of
the tickets other than `c + 1 + 1` stay. -/
theorem ackEntry_serve (γa : GName) {c n t : Int} (hc : 0 ≤ c) (ht : t ≠ c + 1 + 1) :
    (γa ↪◯MAP[c + 1]{.discard} true) ⊢ ackEntry (GF := GF) γa c n t -∗ ackEntry γa (c + 1) n t := by
  unfold ackEntry
  iintro #Hc (⟨%ht', #H⟩ | %ht' | ⟨%ht', H⟩)
  · ileft
    isplit
    · ipureintro
      omega
    · iexact H
  · ileft
    subst ht'
    isplit
    · ipureintro
      omega
    · iexact Hc
  · iright
    iright
    isplit
    · ipureintro
      omega
    · iexact H

end Invariant

end Lantana.HeapLang.Examples.TicketLock2

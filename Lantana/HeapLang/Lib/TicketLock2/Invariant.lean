/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLock.Invariant

/-! # The starvation-free ticket lock: program, ghost state and invariant

The lock is the pair `(next, curr)` of `vLock`, with the programs `init`, `acquire` and
`release`. Its ghost state is a map of the tickets' obligations, a map of their acknowledgements
and the level of the lock; the library asks the signature for each of them (`GhostMapIn`,
`Component`) on the declarations that use them. The invariant holds `next ↦ n`, half of
`curr ↦ c` and, for each ticket `t ≤ n`, its obligation with a witness at the layer
`tkLayer ℓ t`: discharged if `t ≤ c`, and otherwise with half of a finally that says that `t`
will be served (`served`). The protected resource is a code `R`.

The invariant is a code. Its entries, nested under the big separating conjunctions of the
invariant, are propositions: an acknowledgement has a rank, and a ticket a code, which the big
separating conjunction over a map passes on (`bigSepM_hasCode`). The handles the client holds,
`isFairLock` and `lockToken`, are propositions with a code. The lemmas on the entries close the
file.

## Main statements
`tkLayer`, `served`, `ticketEntry`, `ackEntry`, `lockInv`, `isFairLock`, `lockToken`,
`bigSepM_hasCode`, `ticketEntry_take`, `ticketEntry_serve`, `ackEntry_take`, `ackEntry_serve` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.TicketLock2
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock (IntMap vLock)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure Ordinals.Ordinal Iris.Std.PartialMap

/-! ## The programs -/

/-- `λ _, (ref 0, ref 0)`: the next ticket and the ticket served. -/
def init : Val := hl_val(λ _, (ref(#0), ref(#0)))

/-- Take a ticket (`faa next 1`) and wait until it is served. -/
def acquire : Val := hl_val(λ lnc, let next := fst(lnc); let curr := snd(lnc);
  let my := faa(next, #1); (rec loop _ := if !curr = my then #() else loop #()) #())

/-- Serve the next ticket. -/
def release : Val := hl_val(λ lnc, let curr := snd(lnc); curr ← !curr + #1)

/-- The loop of `acquire`, waiting on `curr` for the ticket `my`. -/
abbrev spin (curr : Loc) (my : Int) : Val :=
  hl_val(rec loop _ := if !#curr = #my then #() else loop #())

/-- The namespace of the lock. -/
abbrev ticketLockN : Namespace := nroot.@"ticket_lock"

/-- The namespace of the lock invariant. -/
abbrev invN : Namespace := ticketLockN.@"inv"

/-- The namespace of the tickets' finallys. -/
abbrev eventuallyN : Namespace := ticketLockN.@"eventually"

/-! ## The layers

A ticket's obligation has its witness at the layer `ℓ + t` above a level `ℓ` the lock has had,
so that a later ticket waits on an earlier one at a lower layer. The waiting of `acquire` is paid
at the layer `ℓ + ω`, above every ticket, and the acquiring thread's fuel is at `ℓ + aleph`. -/

/-- The layer of the obligation of the ticket `t` of a lock at level `ℓ`. -/
abbrev tkLayer (ℓ : Layer) (t : Int) : Layer := ℓ +ₕ Ordinal.ofNat t.toNat

/-- A layer above `ω`, for the waiting of `acquire`. -/
abbrev aleph : Layer := Ordinal.succ ω

/-- The waiting's layer is below the thread's fuel. -/
theorem omega_lt_aleph (ℓ : Layer) : ℓ +ₕ ω < ℓ +ₕ aleph :=
  Ordinal.nadd_lt_nadd_left (Ordinal.lt_succ ω) ℓ

/-- A ticket after `0` is above the level. -/
theorem lt_tkLayer (ℓ : Layer) {t : Int} (ht : 0 < t) : ℓ < tkLayer ℓ t := by
  have h := Ordinal.nadd_lt_nadd_left (a := ℓ)
    (Ordinal.ofNat_lt_ofNat_iff.mpr (show 0 < t.toNat by omega))
  rwa [Ordinal.ofNat_zero, Ordinal.nadd_zero] at h

/-- A later ticket, at a level not below, is at a higher layer. -/
theorem tkLayer_lt_tkLayer {ℓ ℓ' : Layer} {t t' : Int} (hℓ : ℓ ≤ ℓ') (ht : 0 ≤ t)
    (htt : t < t') : tkLayer ℓ t < tkLayer ℓ' t' :=
  Ordinal.lt_of_le_of_lt (Ordinal.nadd_le_nadd hℓ (Ordinal.le_refl _))
    (Ordinal.nadd_lt_nadd_left (Ordinal.ofNat_lt_ofNat_iff.mpr (by omega)) ℓ')

/-- Every ticket is below the waiting's layer. -/
theorem tkLayer_lt_omega (ℓ : Layer) (t : Int) : tkLayer ℓ t < ℓ +ₕ ω :=
  Ordinal.nadd_lt_nadd_left (Ordinal.ofNat_lt_omega _) ℓ

/-! ## The ghost state -/

/-- The ghost names of a lock. -/
structure TicketLockName where
  /-- The obligations of the tickets. -/
  γt : GName
  /-- The acknowledgements of the tickets. -/
  γa : GName
  /-- The level of the lock. -/
  γc : GName

/-! ## A code for a big separating conjunction over a map -/

/-- A big separating conjunction over a map has a code when its elements have one: the code of
the big separating conjunction over the list of the bindings of the map. -/
instance bigSepM_hasCode {S : Sig} {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K]
    (Φ : K → V → S.iProp) [∀ k v, HasCode S.level (Φ k v)] (m : M V) :
    HasCode S.level iprop([∗map] k ↦ v ∈ m, Φ k v) :=
  ⟨Code.bigSepL (fun kv : K × V => Code.ofHasCode (Φ kv.1 kv.2)) (toList m), rfl⟩

/-! ## The invariant -/

section Invariant
variable {S : Sig}

/-- What the finally of the ticket `t` promises: half of `curr` at `t`, and the lock's resource. -/
abbrev served (curr : Loc) (t : Int) (R : S.Code) : S.Code :=
  code(curr ↦{.own (Qp.half 1)} hl_val(#t) ∗ R)

/-- The ticket `t`, whose obligation is `κ`, when `c` is served and `n` was taken last: its
registration, the witness of `κ` at the layer `ℓ + t` for a level `ℓ` the lock has had; and `κ`
is discharged if `t` has been served, or `t` is pending and half of the finally on `κ` says that
it will be served. -/
def ticketEntry [GhostMapIn Int OblId IntMap S.Base] [Component (GenMap LockLevelR) S.Base]
    (γt γc : GName) (curr : Loc) (R : S.Code) (c n t : Int) (κ : OblId) : S.iProp :=
  iprop((∃ ℓ : Layer, (γt ↪◯MAP[t]{.discard} κ) ∗ Wit.layer κ (tkLayer ℓ t) ∗
      lockLevelLb γc ℓ) ∗
    ((⌜0 ≤ t ∧ t ≤ c⌝ ∗ Obl.discharged κ) ∨
      (⌜c + 1 ≤ t ∧ t ≤ n⌝ ∗ finallyI 0 eventuallyN κ (Qp.half 1) (served curr t R))))

/-- A ticket is a code. -/
instance ticketEntry_hasCode [GhostMapIn Int OblId IntMap S.Base]
    [Component (GenMap LockLevelR) S.Base] (γt γc : GName) (curr : Loc) (R : S.Code)
    (c n t : Int) (κ : OblId) : HasCode S.level (ticketEntry γt γc curr R c n t κ) := by
  unfold ticketEntry; infer_instance

/-- The acknowledgement of the ticket `t`: served tickets are acknowledged, the next one is being
served, and the later ones are not acknowledged (the other half is with their thread). -/
def ackEntry [GhostMapIn Int Bool IntMap S.Base] (γa : GName) (c n t : Int) : S.iProp :=
  iprop((⌜0 ≤ t ∧ t ≤ c⌝ ∗ (γa ↪◯MAP[t]{.discard} true)) ∨ ⌜t = c + 1⌝ ∨
    (⌜c + 1 < t ∧ t ≤ n⌝ ∗ (γa ↪◯MAP[t]{.own (Qp.half 1)} false)))

/-- An acknowledgement is ghost state, of rank `0`. -/
instance ackEntry_hasRank [GhostMapIn Int Bool IntMap S.Base] (γa : GName) (c n t : Int) :
    HasRank (ackEntry (S := S) γa c n t) Rank.zero := by
  unfold ackEntry; infer_instance

/-- The invariant of the lock: `next ↦ n`, half of `curr ↦ c`; the tickets `0 … n` with their
obligations and acknowledgements; and the lock is free with `R` and the other half of `curr`, or
the next ticket `c + 1` is not acknowledged yet (and the lock is free for it), or its thread has
taken the lock. -/
abbrev lockInv [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
    [Component (GenMap LockLevelR) S.Base] (γt γa γc : GName) (next curr : Loc) (R : S.Code) :
    S.Code :=
  code(∃ (n c : Int) (tickets : IntMap OblId) (acks : IntMap Bool),
    next ↦ hl_val(#n) ∗ curr ↦{.own (Qp.half 1)} hl_val(#c) ∗ (γt ↪●MAP tickets) ∗
    (γa ↪●MAP acks) ∗
    ⌜(∀ t, (get? tickets t).isSome ↔ 0 ≤ t ∧ t ≤ n) ∧
      (∀ t, (get? acks t).isSome ↔ 0 ≤ t ∧ t ≤ n) ∧ 0 ≤ c ∧ c ≤ n⌝ ∗
    ([∗map] t ↦ κ ∈ tickets, ticketEntry γt γc curr R c n t κ) ∗
    ([∗map] t ↦ _a ∈ acks, ackEntry γa c n t) ∗
    ((⌜c = n⌝ ∗ curr ↦{.own (Qp.half 1)} hl_val(#c) ∗ R) ∨
      (⌜c < n⌝ ∗ (((γa ↪◯MAP[c + 1]{.own (Qp.half 1)} false) ∗
        curr ↦{.own (Qp.half 1)} hl_val(#c) ∗ R) ∨ (γa ↪◯MAP[c + 1]{.discard} true)))))

end Invariant

/-! ## The handles -/

section Handles
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base]

/-- The holder of the lock `tl` serving the ticket `u`: the other half of `curr`, the
registration of its unlock obligation `κu` at the ticket `u + 1`, and half of the finally on
`κu`. -/
def lockToken (tl : Val) (γ : TicketLockName) (κu : OblId) (R : S.Code) : S.iProp :=
  iprop(∃ (next curr : Loc) (u : Int), ⌜tl = vLock next curr⌝ ∗
    curr ↦{.own (Qp.half 1)} hl_val(#u) ∗ (γ.γt ↪◯MAP[u + 1]{.discard} κu) ∗
    finallyI 0 eventuallyN κu (Qp.half 1) (served curr (u + 1) R))

/-- A lock token is a code. -/
instance lockToken_hasCode (tl : Val) (γ : TicketLockName) (κu : OblId) (R : S.Code) :
    HasCode S.level (lockToken tl γ κu R) := by
  unfold lockToken; infer_instance

variable [GhostMapIn Int Bool IntMap S.Base] [Component (GenMap LockLevelR) S.Base]

/-- The lock `tl` with ghost names `γ`, protecting `R`. -/
def isFairLock (tl : Val) (γ : TicketLockName) (R : S.Code) : S.iProp :=
  iprop(∃ next curr : Loc, ⌜tl = vLock next curr⌝ ∗
    alwaysI 1 invN (lockInv γ.γt γ.γa γ.γc next curr R))

/-- The handle is persistent. -/
instance isFairLock_persistent (tl : Val) (γ : TicketLockName) (R : S.Code) :
    Persistent (isFairLock tl γ R) := by
  unfold isFairLock; infer_instance

/-- The handle is a code. -/
instance isFairLock_hasCode (tl : Val) (γ : TicketLockName) (R : S.Code) :
    HasCode S.level (isFairLock tl γ R) := by
  unfold isFairLock; infer_instance

end Handles

/-! ## The entries when the lock changes -/

section Entries
variable {S : Sig}

/-- `ticketEntry` unfolded, for `icases`, which does not unfold definitions. -/
theorem ticketEntry_iff [GhostMapIn Int OblId IntMap S.Base]
    [Component (GenMap LockLevelR) S.Base] (γt γc : GName) (curr : Loc) (R : S.Code)
    (c n t : Int) (κ : OblId) :
    ticketEntry γt γc curr R c n t κ ⊣⊢
      (∃ ℓ : Layer, (γt ↪◯MAP[t]{.discard} κ) ∗ Wit.layer κ (tkLayer ℓ t) ∗
        lockLevelLb γc ℓ) ∗
      ((⌜0 ≤ t ∧ t ≤ c⌝ ∗ Obl.discharged κ) ∨
        (⌜c + 1 ≤ t ∧ t ≤ n⌝ ∗ finallyI 0 eventuallyN κ (Qp.half 1) (served curr t R))) := by
  unfold ticketEntry; exact .rfl

/-- `ackEntry` unfolded, for `icases`. -/
theorem ackEntry_iff [GhostMapIn Int Bool IntMap S.Base] (γa : GName) (c n t : Int) :
    ackEntry (S := S) γa c n t ⊣⊢
      (⌜0 ≤ t ∧ t ≤ c⌝ ∗ (γa ↪◯MAP[t]{.discard} true)) ∨ ⌜t = c + 1⌝ ∨
        (⌜c + 1 < t ∧ t ≤ n⌝ ∗ (γa ↪◯MAP[t]{.own (Qp.half 1)} false)) := by
  unfold ackEntry; exact .rfl

/-- A ticket keeps its state when one more ticket is taken. -/
theorem ticketEntry_take [GhostMapIn Int OblId IntMap S.Base]
    [Component (GenMap LockLevelR) S.Base] (γt γc : GName) (curr : Loc) (R : S.Code)
    {c n n' t : Int} (κ : OblId) (h : n ≤ n') :
    ticketEntry γt γc curr R c n t κ ⊢ ticketEntry γt γc curr R c n' t κ := by
  unfold ticketEntry
  iintro ⟨H1, (⟨%ht, H2⟩ | ⟨%ht, H2⟩)⟩
  · iframe H1
    ileft
    iframe H2
    ipureintro
    exact ht
  · iframe H1
    iright
    iframe H2
    ipureintro
    omega

/-- Every ticket but `c + 1` keeps its state when `c + 1` is served. -/
theorem ticketEntry_serve [GhostMapIn Int OblId IntMap S.Base]
    [Component (GenMap LockLevelR) S.Base] (γt γc : GName) (curr : Loc) (R : S.Code)
    {c n t : Int} (κ : OblId) (ht : t ≠ c + 1) :
    ticketEntry γt γc curr R c n t κ ⊢ ticketEntry γt γc curr R (c + 1) n t κ := by
  unfold ticketEntry
  iintro ⟨H1, (⟨%ht', H2⟩ | ⟨%ht', H2⟩)⟩
  · iframe H1
    ileft
    iframe H2
    ipureintro
    omega
  · iframe H1
    iright
    iframe H2
    ipureintro
    omega

/-- An acknowledgement keeps its state when one more ticket is taken. -/
theorem ackEntry_take [GhostMapIn Int Bool IntMap S.Base] (γa : GName) {c n n' t : Int}
    (h : n ≤ n') : ackEntry (S := S) γa c n t ⊢ ackEntry γa c n' t := by
  unfold ackEntry
  iintro (⟨%ht, #H⟩ | %ht | ⟨%ht, H⟩)
  · ileft
    iframe H
    ipureintro
    exact ht
  · iright
    ileft
    ipureintro
    exact ht
  · iright
    iright
    iframe H
    ipureintro
    omega

/-- When the ticket `c + 1` is served, acknowledged, every acknowledgement but that of `c + 2`
keeps its state. -/
theorem ackEntry_serve [GhostMapIn Int Bool IntMap S.Base] (γa : GName) {c n t : Int}
    (hc : 0 ≤ c) (ht : t ≠ c + 1 + 1) :
    (γa ↪◯MAP[c + 1]{.discard} true) ⊢ ackEntry (S := S) γa c n t -∗ ackEntry γa (c + 1) n t := by
  unfold ackEntry
  iintro #Hc (⟨%ht', #H⟩ | %ht' | ⟨%ht', H⟩)
  · ileft
    iframe H
    ipureintro
    omega
  · subst ht'
    ileft
    iframe Hc
    ipureintro
    omega
  · iright
    iright
    iframe H
    ipureintro
    omega

end Entries

end Lantana.HeapLang.TicketLock2

end

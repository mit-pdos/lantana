module

public import Iris.BI
public import Iris.ProofMode

/-! # The token interface: a registry of instance data

Persistent tokens for first-order instance data, as an interface over an arbitrary separation
logic with a basic update. Like the heap (`Model/Heap/Heap.lean`), it is first-order ghost state:
the tower provides the model (`Model/Tokens/TokensTower.lean`), in the base algebra of its world, over
the registry algebra `RegCam H` (`Model/Tokens/RegCam.lean`). This file imports only Iris-Lean's logic
and proof mode, nothing of the judgment: it is a class of resources, which the model side of the
tower (`Model/Tokens/TokensTower.lean`, `Model/Tokens/InvFam.lean`) uses without the program logic.

A registry is named by a static name `γ : Nat`, which each library picks for itself; its
instances are the data `h : H`.

* `tokFree γs`: the registries outside `γs` are not taken yet. A run starts with `tokFree []`.
* `tokAuth γ hs`: the authority of the registry `γ`, whose registered instances are `hs`.
* `tok γ h`: the instance `h` is registered in `γ`. It is persistent.

The laws: a token is registered at the authority (`tokAuth_tok`); the authority registers any
instance and gives its token (`tokAuth_alloc`, also for an instance registered already); and a
registry that is not taken is taken from the free ones (`tokFree_take`). Derived laws: the lookup
that keeps the authority (`TokenG.tokAuth_tok_mem`), a token of an instance outside the
registered ones contradicts the authority (`TokenG.tokAuth_tok_false`), and a list of instances is
registered at once (`TokenG.tokAuth_alloc_list`).
There is no law to remove an instance: a token is never revoked.

**Tickets** (`TicketG`, over a token interface): `tkt γ h`, the *ticket* of the instance `h`, is
exclusive (`tkt_exclusive`) and handed out once, with the token, by the registration of an
instance that is not registered yet (`tokAuth_alloc_tkt`; a list of fresh instances at once,
`TicketG.tokAuth_alloc_tkt_list`). A ticket is a right to use something once: a library keeps,
in an invariant, either a resource of the instance or its ticket, and exchanges them
(`Examples/ProgramLogic/Tokens/Closures.lean`: the one-shot entries of the code table). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI

/-- A registry of instance data `H`, with persistent tokens.

* `tokFree γs`: the registries outside `γs` are not taken yet.
* `tokAuth γ hs`: the authority of the registry `γ`, whose registered instances are `hs`.
* `tok γ h`: the instance `h` is registered in the registry `γ` (persistent). -/
class TokenG (PROP : Type _) [BI PROP] [BIUpdate PROP] (H : outParam (Type _)) where
  /-- `tokAuth γ hs`: the authority of the registry `γ`, whose registered instances are `hs`. -/
  tokAuth : Nat → List H → PROP
  /-- `tok γ h`: the instance `h` is registered in the registry `γ`. -/
  tok : Nat → H → PROP
  /-- `tokFree γs`: the registries outside `γs` are not taken yet. -/
  tokFree : List Nat → PROP
  /-- A token is persistent. -/
  tok_persistent (γ : Nat) (h : H) : Persistent (tok γ h)
  /-- A token is registered at the authority. -/
  tokAuth_tok {γ : Nat} {hs : List H} {h : H} : tokAuth γ hs ∗ tok γ h ⊢ ⌜h ∈ hs⌝
  /-- The authority registers any instance, registered already or not, and gives its token. -/
  tokAuth_alloc {γ : Nat} {hs : List H} (h : H) :
    tokAuth γ hs ⊢ |==> (tokAuth γ (h :: hs) ∗ tok γ h)
  /-- A registry that is not taken is taken from the free ones, with an empty authority. -/
  tokFree_take {γ : Nat} {γs : List Nat} :
    γ ∉ γs → tokFree γs ⊢ tokFree (γ :: γs) ∗ tokAuth γ []

export TokenG (tokAuth tok tokFree)

namespace TokenG

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] {H : Type _} [TokenG PROP H]

/-- A token is persistent. -/
instance (γ : Nat) (h : H) : Persistent (tok (PROP := PROP) γ h) := tok_persistent γ h

/-- A token is registered at the authority, which is kept. -/
theorem tokAuth_tok_mem {γ : Nat} {hs : List H} {h : H} :
    tokAuth (PROP := PROP) γ hs ∗ tok γ h ⊢ tokAuth γ hs ∗ ⌜h ∈ hs⌝ :=
  (and_intro tokAuth_tok .rfl).trans (pure_elim_left fun hm => sep_mono_right (pure_intro hm))

/-- A token of an instance that is not registered contradicts the authority. -/
theorem tokAuth_tok_false {γ : Nat} {hs : List H} {h : H} (hh : h ∉ hs) :
    tokAuth (PROP := PROP) γ hs ∗ tok γ h ⊢ False :=
  tokAuth_tok.trans (pure_elim' fun hm => (hh hm).elim)

/-- Instances registered at once: the authority of a registry gives the authority with the
instances `ks` added and a token of each (`tokAuth_alloc`, once per instance). The tokens exist
before anything is proved about the instances, so what is proved of one may use the tokens of
all. -/
theorem tokAuth_alloc_list {γ : Nat} {hs : List H} (ks : List H) :
    tokAuth (PROP := PROP) γ hs ⊢ |==> (tokAuth γ (ks ++ hs) ∗ [∗list] k ∈ ks, tok γ k) := by
  induction ks with
  | nil => exact (sep_emp.2.trans (sep_mono_right BigSepL.bigSepL_nil.2)).trans bupd_intro
  | cons k ks ih =>
    refine ih.trans ((bupd_mono ?_).trans bupd_trans)
    refine (sep_mono_left (tokAuth_alloc k)).trans (bupd_frame_right.trans (bupd_mono ?_))
    exact sep_assoc.1.trans
      (sep_mono_right (BigSepL.bigSepL_cons (Φ := fun _ k => tok γ k)).2)

end TokenG

/-- Exclusive tickets for the instances of the registries of a token interface.

* `tkt γ h`: the ticket of the instance `h` of the registry `γ`. It is exclusive.

The authority of a registry holds the tickets of the instances not registered yet; registering
such an instance hands out its token and its ticket. Registering an instance again
(`TokenG.tokAuth_alloc`) gives no ticket, so each instance has at most one ticket. -/
class TicketG (PROP : Type _) [BI PROP] [BIUpdate PROP] (H : outParam (Type _))
    [TokenG PROP H] where
  /-- `tkt γ h`: the ticket of the instance `h` of the registry `γ`. -/
  tkt : Nat → H → PROP
  /-- A ticket is exclusive. -/
  tkt_exclusive {γ : Nat} {h : H} : tkt γ h ∗ tkt γ h ⊢ False
  /-- Registering an instance that is not registered yet hands out its token and its ticket. -/
  tokAuth_alloc_tkt {γ : Nat} {hs : List H} {h : H} :
    h ∉ hs → tokAuth γ hs ⊢ |==> (tokAuth γ (h :: hs) ∗ tok γ h ∗ tkt γ h)

export TicketG (tkt)

namespace TicketG

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] {H : Type _} [TokenG PROP H]
  [TicketG PROP H]

/-- Fresh instances registered at once, each with its token and its ticket: the authority of a
registry gives the authority with the distinct instances `ks`, none registered yet, added. -/
theorem tokAuth_alloc_tkt_list {γ : Nat} {hs : List H} (ks : List H) (hks : ks.Nodup)
    (hfresh : ∀ k ∈ ks, k ∉ hs) :
    tokAuth (PROP := PROP) γ hs ⊢
      |==> (tokAuth γ (ks ++ hs) ∗ [∗list] k ∈ ks, tok γ k ∗ tkt γ k) := by
  induction ks generalizing hs with
  | nil => exact (sep_emp.2.trans (sep_mono_right BigSepL.bigSepL_nil.2)).trans bupd_intro
  | cons k ks ih =>
    have hk : k ∉ ks := (List.nodup_cons.mp hks).1
    have hkf : k ∉ ks ++ hs := fun hm =>
      (List.mem_append.mp hm).elim hk (hfresh k List.mem_cons_self)
    refine (ih (List.nodup_cons.mp hks).2
      fun k' hk' => hfresh k' (List.mem_cons_of_mem _ hk')).trans ((bupd_mono ?_).trans bupd_trans)
    refine (sep_mono_left (tokAuth_alloc_tkt hkf)).trans (bupd_frame_right.trans (bupd_mono ?_))
    exact sep_assoc.1.trans
      (sep_mono_right (BigSepL.bigSepL_cons (Φ := fun _ k => iprop(tok γ k ∗ tkt γ k))).2)

end TicketG

end NoStepIndex

end

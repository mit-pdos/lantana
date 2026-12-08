/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Fixpoint.ReflectionRegistry
public import NoStepIndex.Examples.Switch.Hart

/-! # Storing a resumption wand across a context switch

The Rocq file `SwitchInstance.v` of the xv6 switch proof of concept (`docs/xv6-switch-poc.md`):
a two-level model of the xv6 process/scheduler calling convention in which the sender deposits
its opaque upper resumption wand into a saved record and the receiver recovers the same wand from
the lower record.

*The model.* A footprint is a set of atoms (`Foot`). A record of role `o` is a saved control
point with a footprint made of the shell of the role (its saved cells and stack) and the caller's
private atoms (`Pack`). An ABI (`Abi`) fixes, for each role, the restoration indices, the peer
that resumes, the hart, and the start state of the hart machine of `Hart.lean`. A lower test
(`Test`) is a restoration bundle (`bundle`, containing the basis of the restore) and a peer
record footprint (`peer`); it is admissible (`lowerAdm A X`) when the shapes are disjoint and the
peer is in the opposite role's class `X`. Its outcome (`lowerObs`) is a protected read of the
process's private key at entry and the safety of the hart. The lower wand is the universally
quantified test (`lowerWand A X = allTests …`) and the lower record (`lowerRecord A X`) the
records whose private part passes the wand. Upstairs (`upperAdm`, `upperObs`, `upperWand`,
`upperRecord`) a frame `g` of credentials is added, an upper test also carries a peer frame and a
handler frame, and the hart is the upper machine, authorized by the credentials.

*Which general theorem each main result instantiates.*

* `exact_wand` is `test_reflection` (§2.6): `upperWand A (preimage Prod.fst X)` is the lift of
  `lowerWand A X`. Admissible upper tests project, prepared states have the same weakest
  precondition (`hart_wp_prepared`), and every lower test is realized under a fresh credential
  name (`Registry.nextName`).
* `exact_record` says that the upper role operators commute with the lift: these are exactly the
  commutation hypotheses of `Anchored.of_descent`.
* `process_record_fold` and `scheduler_record_fold` say that the independently defined lower
  records `(processRecord, schedulerRecord)` are a lower exact pair; `stratified_records` is its
  lift, an upper exact pair (`eq_cross_preimage`).
* `anchored_records` is `Anchored.of_descent`: the two concrete returning anchors (the healthy
  process with its key, the healthy scheduler on hart 0, both with empty upper frames) lie in
  the lifted pair and are sufficient (`upperRecord_processAbi_anchor_le`,
  `upperRecord_schedulerAbi_anchor_le`, by the canonical tests). Then
  `full_pair_unique_from_tests` is `Anchored.pair_unique` (Theorem 1 for two roles): an arbitrary
  upper exact pair above the anchors is the lifted lower pair, so it does not depend on the upper
  frames, which is a conclusion and not an assumption. `Anchored.pair_eq` gives moreover that
  passing the opposite anchor's tests alone is constant on the fibres (`upperRecord_anchor_eq`).
* `opaque_wands_of_any_anchored_solution` composes it with the deposit/resume equivalences.
* The greatest fixed point of the composed role operators is not the intended pair, at the record
  level as at the code level (`vacuous_code_pair`): `gfpPair_lowerRecord` computes it (every
  packed process record, no scheduler record), `gfpPair_upperRecord` lifts it by
  `gfpPair_preimage` (Rocq's `paired_role_transfer`), and `gfpPair_upperRecord_ne` separates it.

| Rocq (`SwitchInstance.v`) | Lean |
|---|---|
| `role`, `atom`, `foot`, `emptyF`, `unionF` | `Role`, `Atom`, `Foot`, `emptyFoot`, `unionFoot` |
| `apart`, `shell`, `private`, `pack` | `Apart`, `shell`, `Private`, `Pack` |
| `empty_private`, `basic_pack` | `private_emptyFoot`, `pack_emptyFoot` |
| `park`, `parked` | `Park`, `parked` |
| `proc_point`, `sched_point` | `ProcessPoint`, `SchedulerPoint` |
| `abi`, `proc_abi`, `sched_abi` | `Abi`, `processAbi`, `schedulerAbi` |
| `sched_test` | `ParkedProcess` |
| `basis`, `lw`, `test`, `shape`, `peer_ok` | `basis`, `_ × Foot`, `Test`, `Shape`, `PeerOk` |
| `ladm`, `local_key`, `entry_read`, `lobs` | `lowerAdm`, `localKey`, `EntryRead`, `lowerObs` |
| `lwand`, `lrecord` | `lowerWand`, `lowerRecord` |
| `creds`, `names`, `compatible`, `has` | `Creds`, `names`, `Compatible`, `HasCredential` |
| `included`, `handler` | `List.Subset` (`⊆`), `Handler` |
| `handler_has`, `handler_intro` | `handler_iff` |
| `mem_sum`, `fresh`, `fresh_ok` | `Registry.lt_nextName`, `Registry.nextName`, `compatible_fresh` |
| `hw`, `htest`, `erase_test`, `hpeer` | `_ × Creds`, `HighTest`, `HighTest.test`, `HighPeerOk` |
| `hadm`, `hobs`, `hwand`, `hrecord` | `upperAdm`, `upperObs`, `upperWand`, `upperRecord` |
| `up` | `preimage Prod.fst` |
| `peer_project`, `prepared_test` | `highPeerOk_preimage`, `upperObs_iff` |
| `exact_wand`, `exact_record` | `exact_wand`, `exact_record` (set equalities) |
| `known`, `P`, `SRec` | (inlined), `processRecord`, `schedulerRecord` |
| `key_only`, `proc_seed` | `keyOnly`, `processSeed` |
| `seed_private`, `key_pack`, `key_in_pack` | `private_keyOnly`, `pack_keyOnly`, `key_in_pack` |
| `basis_separate_*`, `private_separate_*` | `shape_schedulerProbe`, `shape_processProbe` |
| `admissible_scheduler_test` | `admissible_scheduler_test` |
| `admissible_process_test` | `admissible_process_test` |
| `process_wand_characterization` | `process_wand_characterization` |
| `scheduler_wand_characterization` | `scheduler_wand_characterization` |
| `process_record_fold`, `scheduler_record_fold` | same names, set equalities |
| `stratified_records` | `stratified_records` |
| `process_deposit_resume`, `scheduler_deposit_resume` | same names |
| `failed_opaque_deposit`, `service_with_private_key` | same names |
| `same_service_without_key`, `pinned_scheduler_works` | same names |
| `control_point`, `whose`, `lower_payload` | `ControlPoint`, `ControlPoint.role`, `lowerPayload` |
| `supplied_wand`, `exact_payload` | `suppliedWand`, `exact_payload` |
| `packet`, `boundary`, `exchange` | `Packet`, `Boundary`, `Boundary.exchange` |
| `in_slot`, `captured`, `resumed`, `crosses_on` | `inSlot`, `captured`, `resumed`, `CrossesOn` |
| `unpack_slot`, `switch_with_opaque_caller` | same names |
| `canonical_test` | `lowerObs_of_upperWand` |
| `hrecord_anti`, `hwand_anti` | `antitone_upperRecord`, `antitone_upperWand` |
| `full_pair_unique_from_tests` | `anchored_records` and `full_pair_unique_from_tests` |
| `opaque_wands_of_any_anchored_solution` | `opaque_wands_of_any_anchored_solution` |
| (prose) | `gfpPair_lowerRecord`, `gfpPair_upperRecord`, `gfpPair_upperRecord_ne` |
| — | `canonicalTest`, `upperAdm_canonicalTest`, `schedulerProbe`, `processProbe` |
| — | `goodProc_of_lowerObs`, `processAnchor`, `schedulerAnchor` |
| — | `upperRecord_processAbi_anchor_le`, `upperRecord_schedulerAbi_anchor_le` |
| — | `upperRecord_anchor_eq` |
| — | `packable`, `lowerRecord_schedulerAbi_packable`, `lowerRecord_processAbi_empty` |

Deviations. Tuples of the Rocq are structures (`Test`, `HighTest`) or right-nested products
(`ParkedProcess = Hart × Park × Pc`); `same` inside definitions (`Pack`, `PeerOk`) is equality of
footprints. The fresh credential name is `Registry.nextName` instead of one plus the sum of the
names.

Naming: sets and set-valued maps (footprints, records, wands, admissibility and observation
families, `processRecord`, `lowerWand`, …) are lowerCamelCase; relations and propositions used as
hypotheses (`Apart`, `Pack`, `Shape`, `PeerOk`, `EntryRead`, `Handler`, …) are UpperCamelCase. -/

@[expose] public section

namespace NoStepIndex
namespace Switch

open Lattice

/-! ## Roles, atoms and footprints -/

/-- The two roles: the process, and the scheduler of a hart. -/
inductive Role
  | /-- The process. -/ process
  | /-- The scheduler pinned to a hart. -/ scheduler (h : Hart)

/-- The atoms of ownership. -/
inductive Atom
  | /-- The saved context cells of a role. -/ cells (o : Role)
  | /-- The stack of a role. -/ stack (o : Role)
  | /-- A private atom of a role. -/ priv (o : Role) (n : Nat)
  | /-- The machine state of a hart. -/ machine (h : Hart)
  | /-- The process lock. -/ procLock
  | /-- The tag of a hart. -/ hartTag (h : Hart)

/-- Footprints: sets of atoms. -/
abbrev Foot := Atom → Prop

/-- The empty footprint. -/
def emptyFoot : Foot := fun _ => False

/-- Two footprints are disjoint. -/
def Apart (r d : Foot) : Prop := ∀ a, r a → d a → False

/-- The union of two footprints. -/
def unionFoot (r d : Foot) : Foot := fun a => r a ∨ d a

/-- The shell of a record of role `o`: its saved cells and its stack. -/
def shell (o : Role) : Foot := fun a => a = .cells o ∨ a = .stack o

/-- A footprint of private atoms of role `o`. -/
def Private (o : Role) (r : Foot) : Prop := ∀ a, r a → ∃ n, a = .priv o n

/-- The whole footprint of a record of role `o` is its shell and the private footprint `r`. -/
def Pack (o : Role) (r whole : Foot) : Prop := Private o r ∧ whole = unionFoot (shell o) r

/-- The empty footprint is private. -/
theorem private_emptyFoot (o : Role) : Private o emptyFoot := fun _ h => h.elim

/-- A record with no private atoms is its shell. -/
theorem pack_emptyFoot (o : Role) : Pack o emptyFoot (shell o) :=
  ⟨private_emptyFoot o, funext fun a => (or_false (shell o a)).symm⟩

/-! ## The two ABIs -/

/-- How a process parks. -/
inductive Park
  | /-- Runnable. -/ ready
  | /-- Sleeping. -/ asleep
  | /-- Exited. -/ dead

/-- The slot record of a process parked at `k`. -/
def parked : Park → Pc → Slot
  | .ready, k => .runnable k
  | .asleep, k => .sleeping k
  | .dead, _ => .zombie

/-- The saved control points of a process. -/
abbrev ProcessPoint := Pc

/-- The saved control points of a scheduler: its hart and its code point. -/
abbrev SchedulerPoint := Hart × SchedPc

/-- A calling convention for records of control points `C`, resumed by peers of control points
`O`, through restoration indices `I`. -/
structure Abi (C O I : Type) where
  /-- The role of the record. -/
  owner : C → Role
  /-- The peer that resumes, if any. -/
  resumer : I → Option O
  /-- The hart of the restoration. -/
  cpuOf : I → Hart
  /-- The restorations that the record accepts. -/
  permitted : C → I → Prop
  /-- Whether the restoration also hands over the raw process cells (on exit). -/
  rawCase : I → Bool
  /-- The start state of the hart. -/
  start : C → I → Phase

/-- The process ABI: restored by a scheduler on its hart, on either hart. -/
def processAbi : Abi ProcessPoint SchedulerPoint SchedulerPoint where
  owner _ := .process
  resumer := some
  cpuOf := Prod.fst
  permitted _ _ := True
  rawCase _ := false
  start k i := .startProc k i.2

/-- The restoration index of a scheduler: the hart, how the process parks, and its code point. -/
abbrev ParkedProcess := Hart × Park × Pc

/-- The scheduler ABI: pinned to its hart, restored by a process that parks runnable, sleeping,
or as a zombie with no returning record. -/
def schedulerAbi : Abi SchedulerPoint ProcessPoint ParkedProcess where
  owner k := .scheduler k.1
  resumer i := match i.2.1 with
    | .dead => none
    | _ => some i.2.2
  cpuOf i := i.1
  permitted k i := k.1 = i.1
  rawCase i := match i.2.1 with
    | .dead => true
    | _ => false
  start k i := .startSched k.2 (parked i.2.1 i.2.2)

variable {C O I : Type}

/-- The physical resources that a restoration hands over: the record's cells, the machine, the
lock, the hart tag, and the raw process cells on exit. -/
def basis (A : Abi C O I) (k : C) (i : I) : Foot := fun a =>
  a = .cells (A.owner k) ∨ a = .machine (A.cpuOf i) ∨ a = .procLock ∨
    a = .hartTag (A.cpuOf i) ∨ (A.rawCase i = true ∧ a = .cells .process)

/-- A lower test: a restoration, its bundle of resources, and the peer record's footprint. -/
structure Test (I : Type) where
  /-- The restoration index. -/
  restore : I
  /-- The restoration bundle. -/
  bundle : Foot
  /-- The footprint of the peer record. -/
  peer : Foot

/-- The shape of a test for the record `x` with private footprint `x.2`: permitted, the bundle
contains the basis, and the bundle, the peer and the private footprint are disjoint. -/
def Shape (A : Abi C O I) (x : C × Foot) (t : Test I) : Prop :=
  A.permitted x.1 t.restore ∧ basis A x.1 t.restore ≤ t.bundle ∧ Apart t.bundle t.peer ∧
    Apart x.2 (unionFoot t.bundle t.peer)

/-- The peer is a record of the opposite role's class, or empty when no record returns. -/
def PeerOk {O : Type} (X : O × Foot → Prop) : Option O → Foot → Prop
  | some k, q => X (k, q)
  | none, q => q = emptyFoot

/-- The admissible lower tests. -/
def lowerAdm (A : Abi C O I) (X : O × Foot → Prop) : C × Foot → Test I → Prop := fun x t =>
  Shape A x t ∧ PeerOk X (A.resumer t.restore) t.peer

/-- The process's private read capability. -/
def localKey : Atom := .priv .process 0

/-- The protected read at the resumption boundary of a process: the key is in the joint
footprint. A scheduler has no protected read. -/
def EntryRead (A : Abi C O I) (x : C × Foot) (t : Test I) : Prop :=
  match A.owner x.1 with
  | .process => unionFoot x.2 (unionFoot t.bundle t.peer) localKey
  | .scheduler _ => True

/-- The lower outcome of a test: the protected read and the safety of the hart. -/
def lowerObs (A : Abi C O I) : C × Foot → Test I → Prop := fun x t =>
  EntryRead A x t ∧ lowSafe (A.start x.1 t.restore)

/-- The lower resumption wand: passing every admissible lower test. -/
def lowerWand (A : Abi C O I) (X : O × Foot → Prop) : C × Foot → Prop :=
  allTests (lowerAdm A X) (lowerObs A)

/-- The lower saved record: a packed footprint whose private part passes the lower wand. -/
def lowerRecord (A : Abi C O I) (X : O × Foot → Prop) : C × Foot → Prop := fun x =>
  ∃ r, Pack (A.owner x.1) r x.2 ∧ lowerWand A X (x.1, r)

/-! ## The upper level -/

/-- A finite map of exclusive credential names to harts. -/
abbrev Creds := List (Nat × Hart)

/-- The names of a credential map. -/
def names (g : Creds) : List Nat := g.map Prod.fst

/-- Two credential maps have disjoint names. -/
def Compatible (g e : Creds) : Prop := ∀ n, n ∈ names g → n ∈ names e → False

/-- The credential map holds a credential for the hart. -/
def HasCredential (h : Hart) (g : Creds) : Prop := ∃ n, (n, h) ∈ g

/-- A handler package for the hart: a predicate on credential maps, preserved by extension, that
holds of `g` and establishes a credential for the hart. -/
def Handler (h : Hart) (g : Creds) : Prop :=
  ∃ E : Creds → Prop, (∀ a b, a ⊆ b → E a → E b) ∧ E g ∧ ∀ a, E a → HasCredential h a

/-- A handler package exists iff the map holds a credential for the hart. -/
theorem handler_iff {h : Hart} {g : Creds} : Handler h g ↔ HasCredential h g :=
  ⟨fun ⟨_, _, hg, hE⟩ => hE _ hg,
    fun hg => ⟨HasCredential h, fun _ _ hab ⟨n, hn⟩ => ⟨n, hab hn⟩, hg, fun _ h => h⟩⟩

/-- A one-entry map under a fresh name is compatible with the map. -/
theorem compatible_fresh (g : Creds) (h : Hart) :
    Compatible g [(Registry.nextName g, h)] := by
  intro n hn hn'
  obtain ⟨⟨m, b⟩, hm, rfl⟩ := List.mem_map.1 hn
  cases hn' with
  | head => exact Nat.lt_irrefl _ (Registry.lt_nextName hm)
  | tail _ h => nomatch h

/-- An upper test: a lower test, the credential frame of the peer, and the handler's frame. -/
structure HighTest (I : Type) where
  /-- The underlying lower test. -/
  test : Test I
  /-- The credential frame of the peer record. -/
  peerFrame : Creds
  /-- The credential frame of the handler package. -/
  handlerFrame : Creds

/-- The upper peer is a record of the opposite role's upper class at its frame, or empty. -/
def HighPeerOk {O : Type} (X : (O × Foot) × Creds → Prop) : Option O → Foot → Creds → Prop
  | some k, q, g => X ((k, q), g)
  | none, q, _ => q = emptyFoot

/-- The admissible upper tests at a caller with credential frame `x.2`: the lower shape, the
upper peer, disjoint credential frames, and a handler package for the hart. -/
def upperAdm (A : Abi C O I) (X : (O × Foot) × Creds → Prop) :
    (C × Foot) × Creds → HighTest I → Prop := fun x u =>
  Shape A x.1 u.test ∧ HighPeerOk X (A.resumer u.test.restore) u.test.peer u.peerFrame ∧
    Compatible x.2 (u.peerFrame ++ u.handlerFrame) ∧ Compatible u.peerFrame u.handlerFrame ∧
    Handler (A.cpuOf u.test.restore) u.handlerFrame

/-- The upper outcome: the protected read and the safety of the upper hart machine, authorized
by the joint credentials. -/
def upperObs (A : Abi C O I) : (C × Foot) × Creds → HighTest I → Prop := fun x u =>
  EntryRead A x.1 u.test ∧
    highSafe (A.cpuOf u.test.restore) ⟨A.start x.1.1 u.test.restore,
      fun h' => HasCredential h' (x.2 ++ u.peerFrame ++ u.handlerFrame), x.2.length⟩

/-- The upper resumption wand: passing every admissible upper test. -/
def upperWand (A : Abi C O I) (X : (O × Foot) × Creds → Prop) : (C × Foot) × Creds → Prop :=
  allTests (upperAdm A X) (upperObs A)

/-- The upper saved record. -/
def upperRecord (A : Abi C O I) (X : (O × Foot) × Creds → Prop) : (C × Foot) × Creds → Prop :=
  fun x => ∃ r, Pack (A.owner x.1.1) r x.1.2 ∧ upperWand A X ((x.1.1, r), x.2)

/-! ## The upper wand of a lifted class is the lifted lower wand -/

/-- The upper peer condition at a lifted class is the lower one. -/
theorem highPeerOk_preimage {X : O × Foot → Prop} {p : Option O} {q : Foot} {g : Creds} :
    HighPeerOk (preimage Prod.fst X) p q g ↔ PeerOk X p q := by
  cases p <;> exact .rfl

/-- On an admissible upper test the upper outcome is the lower one: the handler package
authorizes the hart, so `hart_wp_prepared` applies. -/
theorem upperObs_iff {A : Abi C O I} {X : (O × Foot) × Creds → Prop} {x : (C × Foot) × Creds}
    {u : HighTest I} (hu : upperAdm A X x u) : upperObs A x u ↔ lowerObs A x.1 u.test :=
  and_congr_right fun _ => hart_wp_prepared <|
    (handler_iff.1 hu.2.2.2.2).elim fun n hn => ⟨n, List.mem_append_right _ hn⟩

/-- The canonical upper test realizing a lower test at the caller's frame `g`: the same test,
no peer credentials, and a handler credential under a fresh name. -/
def canonicalTest (A : Abi C O I) (g : Creds) (t : Test I) : HighTest I :=
  ⟨t, [], [(Registry.nextName g, A.cpuOf t.restore)]⟩

/-- The canonical test is admissible as soon as the lower shape and the upper peer at the empty
peer frame are. -/
theorem upperAdm_canonicalTest {A : Abi C O I} {X : (O × Foot) × Creds → Prop} {x : C × Foot}
    {g : Creds} {t : Test I} (hs : Shape A x t)
    (hp : HighPeerOk X (A.resumer t.restore) t.peer []) :
    upperAdm A X (x, g) (canonicalTest A g t) :=
  ⟨hs, hp, compatible_fresh g _, nofun, handler_iff.2 ⟨_, List.mem_singleton_self _⟩⟩

/-- An upper wand passes the canonical test (Rocq's `canonical_test`). -/
theorem lowerObs_of_upperWand {A : Abi C O I} {X : (O × Foot) × Creds → Prop} {x : C × Foot}
    {g : Creds} {t : Test I} (hs : Shape A x t)
    (hp : HighPeerOk X (A.resumer t.restore) t.peer []) (hw : upperWand A X (x, g)) :
    lowerObs A x t :=
  have had := upperAdm_canonicalTest (g := g) hs hp
  (upperObs_iff had).1 (hw _ had)

/-- The upper wand of a lifted class is the lifted lower wand: `test_reflection`. -/
theorem exact_wand (A : Abi C O I) (X : O × Foot → Prop) :
    upperWand A (preimage Prod.fst X) = preimage Prod.fst (lowerWand A X) :=
  test_reflection HighTest.test
    (fun _ _ _ hu => ⟨hu.1, highPeerOk_preimage.1 hu.2.1⟩)
    (fun _ _ _ hu => (upperObs_iff hu).2)
    (fun _ g _ ht =>
      have had := upperAdm_canonicalTest (X := preimage Prod.fst X) (g := g) ht.1
        (highPeerOk_preimage.2 ht.2)
      ⟨_, had, (upperObs_iff had).1⟩)

/-- The upper record operator commutes with the lift: `upperRecord A ∘ preimage Prod.fst =
preimage Prod.fst ∘ lowerRecord A`, the commutation hypothesis of `Anchored.of_descent`. -/
theorem exact_record (A : Abi C O I) (X : O × Foot → Prop) :
    upperRecord A (preimage Prod.fst X) = preimage Prod.fst (lowerRecord A X) := by
  funext ⟨⟨k, q⟩, g⟩
  exact propext <| exists_congr fun r => and_congr_right fun _ =>
    iff_of_eq (congrFun (exact_wand A X) ((k, r), g))

/-! ## Antitonicity of the role operators -/

/-- The lower peer condition is monotone in the class. -/
theorem PeerOk.mono {X Y : O × Foot → Prop} (h : X ≤ Y) {p : Option O} {q : Foot}
    (hp : PeerOk X p q) : PeerOk Y p q := by
  cases p with
  | some k => exact h _ hp
  | none => exact hp

/-- The upper peer condition is monotone in the class. -/
theorem HighPeerOk.mono {X Y : (O × Foot) × Creds → Prop} (h : X ≤ Y) {p : Option O} {q : Foot}
    {g : Creds} (hp : HighPeerOk X p q g) : HighPeerOk Y p q g := by
  cases p with
  | some k => exact h _ hp
  | none => exact hp

/-- The lower wand is antitone in the opposite role's class. -/
theorem antitone_lowerWand (A : Abi C O I) : Antitone (lowerWand A) :=
  fun _ _ h => allTests_anti fun _ _ ht => ⟨ht.1, ht.2.mono h⟩

/-- The lower record is antitone in the opposite role's class. -/
theorem antitone_lowerRecord (A : Abi C O I) : Antitone (lowerRecord A) :=
  fun _ _ h _ ⟨r, hp, hw⟩ => ⟨r, hp, antitone_lowerWand A h _ hw⟩

/-- The upper wand is antitone in the opposite role's class. -/
theorem antitone_upperWand (A : Abi C O I) : Antitone (upperWand A) :=
  fun _ _ h => allTests_anti fun _ _ hu => ⟨hu.1, hu.2.1.mono h, hu.2.2⟩

/-- The upper record is antitone in the opposite role's class. -/
theorem antitone_upperRecord (A : Abi C O I) : Antitone (upperRecord A) :=
  fun _ _ h _ ⟨r, hp, hw⟩ => ⟨r, hp, antitone_upperWand A h _ hw⟩

/-! ## The lower records, defined independently -/

/-- The lower process record: the healthy service, holding its key, on a packed footprint. -/
def processRecord : ProcessPoint × Foot → Prop := fun x =>
  (goodProc x.1 ∧ x.2 localKey) ∧ ∃ r, Pack .process r x.2

/-- The lower scheduler record: the healthy scheduler on a packed footprint of its hart. -/
def schedulerRecord : SchedulerPoint × Foot → Prop := fun x =>
  goodSched x.1.2 ∧ ∃ r, Pack (.scheduler x.1.1) r x.2

/-- The footprint of the key alone. -/
def keyOnly : Foot := fun a => a = localKey

/-- The footprint of a process record that holds the key. -/
def processSeed : Foot := unionFoot (shell .process) keyOnly

/-- The key is a private atom of the process. -/
theorem private_keyOnly : Private .process keyOnly := fun _ h => ⟨0, h⟩

/-- The seed is a packed process record. -/
theorem pack_keyOnly : Pack .process keyOnly processSeed := ⟨private_keyOnly, rfl⟩

/-- A packed process record holds the key iff its private part does. -/
theorem key_in_pack {r q : Foot} (h : Pack .process r q) : q localKey ↔ r localKey := by
  obtain ⟨_, rfl⟩ := h
  refine ⟨fun h => h.elim (fun h => h.elim ?_ ?_) id, .inr⟩ <;> exact fun e => Atom.noConfusion e

/-- The canonical scheduler test of a process record: the healthy scheduler of hart `h`, with
its shell as the peer record. -/
def schedulerProbe (k : ProcessPoint) (h : Hart) : Test SchedulerPoint :=
  ⟨(h, .schedulerService), basis processAbi k (h, .schedulerService), shell (.scheduler h)⟩

/-- A process test of a scheduler record: a process at `k` with the packed footprint `q`, parking
runnable on the scheduler's hart. -/
def processProbe (s : SchedulerPoint) (k : Pc) (q : Foot) : Test ParkedProcess :=
  ⟨(s.1, .ready, k), basis schedulerAbi s (s.1, .ready, k), q⟩

/-- The scheduler probe has the right shape for every private process footprint. -/
theorem shape_schedulerProbe {k : ProcessPoint} {h : Hart} {r : Foot} (hr : Private .process r) :
    Shape processAbi (k, r) (schedulerProbe k h) := by
  refine ⟨trivial, le_refl _, ?_, ?_⟩
  · rintro a (rfl | rfl | rfl | rfl | ⟨hc, rfl⟩) (e | e) <;> cases e
  · intro a ha hb
    obtain ⟨n, rfl⟩ := hr a ha
    rcases hb with (e | e | e | e | ⟨_, e⟩) | (e | e) <;> cases e

/-- A process probe whose peer is a packed process record has the right shape for every private
footprint of the scheduler. -/
theorem shape_processProbe {s : SchedulerPoint} {k : Pc} {r r' q : Foot}
    (hr : Private (.scheduler s.1) r) (hq : Pack .process r' q) :
    Shape schedulerAbi (s, r) (processProbe s k q) := by
  obtain ⟨hr', rfl⟩ := hq
  refine ⟨rfl, le_refl _, ?_, ?_⟩
  · rintro a (rfl | rfl | rfl | rfl | ⟨hc, rfl⟩) ((e | e) | ha')
    all_goals first
      | cases hc
      | cases e
      | (obtain ⟨n, e⟩ := hr' _ ha'; cases e)
  · intro a ha hb
    obtain ⟨n, rfl⟩ := hr a ha
    rcases hb with (e | e | e | e | ⟨_, e⟩) | ((e | e) | ha')
    all_goals first
      | cases e
      | (obtain ⟨m, e⟩ := hr' _ ha'; cases e)

/-- The canonical scheduler test is an admissible lower test of every process record. -/
theorem admissible_scheduler_test {k : ProcessPoint} {r : Foot} (h : Hart)
    (hr : Private .process r) :
    lowerAdm processAbi schedulerRecord (k, r) (schedulerProbe k h) :=
  ⟨shape_schedulerProbe hr, rfl, _, pack_emptyFoot _⟩

/-- The canonical process test (the healthy process with its key) is an admissible lower test of
every scheduler record. -/
theorem admissible_process_test {s : SchedulerPoint} {r : Foot}
    (hr : Private (.scheduler s.1) r) :
    lowerAdm schedulerAbi processRecord (s, r) (processProbe s .service processSeed) :=
  ⟨shape_processProbe hr pack_keyOnly, ⟨rfl, .inr rfl⟩, _, pack_keyOnly⟩

/-- Passing the canonical scheduler test of hart 0 forces the healthy code and the key in the
caller's own private footprint (the test withholds the key). -/
theorem goodProc_of_lowerObs {k : ProcessPoint} {r : Foot}
    (h : lowerObs processAbi (k, r) (schedulerProbe k .hart0)) : goodProc k ∧ r localKey := by
  refine ⟨(clean_scheduler_detects_process k).1 h.2, ?_⟩
  rcases h.1 with h | (e | e | e | e | ⟨_, e⟩) | (e | e)
  · exact h
  all_goals cases e

/-- The lower process wand against the scheduler record: the healthy code with the key. -/
theorem process_wand_characterization {k : ProcessPoint} {r : Foot} (hr : Private .process r) :
    lowerWand processAbi schedulerRecord (k, r) ↔ goodProc k ∧ r localKey := by
  refine ⟨fun hw => goodProc_of_lowerObs (hw _ (admissible_scheduler_test .hart0 hr)), ?_⟩
  rintro ⟨hk, hkey⟩ ⟨⟨h, sc⟩, d, q⟩ ⟨_, hsc, _⟩
  cases hk
  cases hsc
  exact ⟨.inl hkey, repeated_service_safe⟩

/-- The lower scheduler wand against the process record: the healthy code. -/
theorem scheduler_wand_characterization {s : SchedulerPoint} {r : Foot}
    (hr : Private (.scheduler s.1) r) :
    lowerWand schedulerAbi processRecord (s, r) ↔ goodSched s.2 := by
  refine ⟨fun hw =>
    (runnable_service_detects_scheduler s.2).1 (hw _ (admissible_process_test hr)).2, ?_⟩
  obtain ⟨h, sc⟩ := s
  rintro hsc ⟨⟨h', st, k⟩, d, q⟩ ⟨_, hp⟩
  cases hsc
  refine ⟨trivial, ?_⟩
  cases st with
  | ready => obtain ⟨⟨hk, _⟩, _⟩ := hp; cases hk; exact ready_service_safe
  | asleep => obtain ⟨⟨hk, _⟩, _⟩ := hp; cases hk; exact sleeping_service_safe
  | dead => exact zombie_payload_safe

/-- The lower process record is the lower record operator of the process ABI applied to the
scheduler record. -/
theorem process_record_fold : processRecord = lowerRecord processAbi schedulerRecord := by
  funext ⟨k, q⟩
  refine propext ⟨fun ⟨⟨hk, hq⟩, r, hp⟩ =>
    ⟨r, hp, (process_wand_characterization hp.1).2 ⟨hk, (key_in_pack hp).1 hq⟩⟩, ?_⟩
  rintro ⟨r, hp, hw⟩
  obtain ⟨hk, hkey⟩ := (process_wand_characterization hp.1).1 hw
  exact ⟨⟨hk, (key_in_pack hp).2 hkey⟩, r, hp⟩

/-- The lower scheduler record is the lower record operator of the scheduler ABI applied to the
process record. -/
theorem scheduler_record_fold : schedulerRecord = lowerRecord schedulerAbi processRecord := by
  funext ⟨s, q⟩
  exact propext ⟨fun ⟨hsc, r, hp⟩ => ⟨r, hp, (scheduler_wand_characterization hp.1).2 hsc⟩,
    fun ⟨r, hp, hw⟩ => ⟨(scheduler_wand_characterization hp.1).1 hw, r, hp⟩⟩

/-- The lifted lower records satisfy the unrestricted upper record equations: an upper exact
pair (`eq_cross_preimage`). -/
theorem stratified_records :
    (preimage Prod.fst processRecord, preimage Prod.fst schedulerRecord) =
      cross (upperRecord processAbi) (upperRecord schedulerAbi)
        (preimage Prod.fst processRecord, preimage Prod.fst schedulerRecord) :=
  eq_cross_preimage (exact_record processAbi) (exact_record schedulerAbi) process_record_fold
    scheduler_record_fold

/-! ## Deposit and resumption -/

/-- Deposit and resumption for a process: the upper wand at the lifted scheduler record, on the
caller's private footprint `r` and any upper frame `g`, is the lower process record of the whole
footprint `q`. -/
theorem process_deposit_resume {k : ProcessPoint} {r q : Foot} (g : Creds)
    (hp : Pack .process r q) :
    upperWand processAbi (preimage Prod.fst schedulerRecord) ((k, r), g) ↔
      processRecord (k, q) := by
  rw [exact_wand]
  change lowerWand processAbi schedulerRecord (k, r) ↔ _
  rw [process_wand_characterization hp.1]
  exact ⟨fun ⟨hk, hr⟩ => ⟨⟨hk, (key_in_pack hp).2 hr⟩, r, hp⟩,
    fun ⟨⟨hk, hq⟩, _⟩ => ⟨hk, (key_in_pack hp).1 hq⟩⟩

/-- Deposit and resumption for a scheduler: the upper wand at the lifted process record is the
lower scheduler record. -/
theorem scheduler_deposit_resume {h : Hart} {sc : SchedPc} {r q : Foot} (g : Creds)
    (hp : Pack (.scheduler h) r q) :
    upperWand schedulerAbi (preimage Prod.fst processRecord) (((h, sc), r), g) ↔
      schedulerRecord ((h, sc), q) := by
  rw [exact_wand]
  change lowerWand schedulerAbi processRecord ((h, sc), r) ↔ _
  rw [scheduler_wand_characterization hp.1]
  exact ⟨fun hsc => ⟨hsc, r, hp⟩, fun h => h.1⟩

/-- `parkFault` cannot deposit its wand, whatever the upper frame. -/
theorem failed_opaque_deposit (g : Creds) :
    ¬ upperWand processAbi (preimage Prod.fst schedulerRecord) ((.parkFault, keyOnly), g) :=
  fun h => Pc.noConfusion ((process_deposit_resume g pack_keyOnly).1 h).1.1

/-- The service holding its key has a valid wand. -/
theorem service_with_private_key (g : Creds) :
    upperWand processAbi (preimage Prod.fst schedulerRecord) ((.service, keyOnly), g) :=
  (process_deposit_resume g pack_keyOnly).2 ⟨⟨rfl, .inr rfl⟩, _, pack_keyOnly⟩

/-- The same service without its key has no valid wand: the canonical scheduler test withholds
the key. -/
theorem same_service_without_key (g : Creds) :
    ¬ upperWand processAbi (preimage Prod.fst schedulerRecord) ((.service, emptyFoot), g) :=
  fun h => (((process_deposit_resume g (pack_emptyFoot .process)).1 h).1.2).elim
    (fun e => Atom.noConfusion e) (fun e => Atom.noConfusion e)

/-- The healthy scheduler, pinned to any hart, has a valid wand. -/
theorem pinned_scheduler_works (h : Hart) (g : Creds) :
    upperWand schedulerAbi (preimage Prod.fst processRecord)
      (((h, .schedulerService), emptyFoot), g) :=
  (scheduler_deposit_resume g (pack_emptyFoot _)).2 ⟨rfl, _, pack_emptyFoot _⟩

/-! ## The switch -/

/-- The saved control points of both roles. -/
inductive ControlPoint
  | /-- A process at `k`. -/ process (k : Pc)
  | /-- The scheduler of hart `h` at `sc`. -/ scheduler (h : Hart) (sc : SchedPc)

/-- The role of a control point. -/
def ControlPoint.role : ControlPoint → Role
  | .process _ => .process
  | .scheduler h _ => .scheduler h

/-- The lower body of the slot, indexed by the saved control point: the lower record. -/
def lowerPayload : ControlPoint → Foot → Prop
  | .process k, q => processRecord (k, q)
  | .scheduler h sc, q => schedulerRecord ((h, sc), q)

/-- The upper wand that a caller at a control point supplies. -/
def suppliedWand : ControlPoint → Foot → Creds → Prop
  | .process k, r, g => upperWand processAbi (preimage Prod.fst schedulerRecord) ((k, r), g)
  | .scheduler h sc, r, g =>
    upperWand schedulerAbi (preimage Prod.fst processRecord) (((h, sc), r), g)

/-- The supplied upper wand is the lower payload, for both roles. -/
theorem exact_payload {p : ControlPoint} {r q : Foot} (g : Creds) (hp : Pack p.role r q) :
    suppliedWand p r g ↔ lowerPayload p q := by
  cases p with
  | process k => exact process_deposit_resume g hp
  | scheduler h sc => exact scheduler_deposit_resume g hp

/-- A packet: a saved control point and its footprint. -/
abbrev Packet := ControlPoint × Foot

/-- A switch boundary: the active packet and the packet parked in the slot. -/
structure Boundary where
  /-- The active packet. -/
  active : Packet
  /-- The parked packet. -/
  parkedPacket : Packet

/-- The atomic exchange: the parked packet becomes active and the active one is parked, with
the same footprints. -/
def Boundary.exchange (b : Boundary) : Boundary := ⟨b.parkedPacket, b.active⟩

/-- The slot holds a packet: its lower payload. -/
def inSlot : Packet → Prop := fun p => lowerPayload p.1 p.2

/-- The active caller's packet with its upper wand at the frame `g`. -/
def captured (p : Packet) (g : Creds) : Prop :=
  ∃ r, Pack p.1.role r p.2 ∧ suppliedWand p.1 r g

/-- A resumed packet: its upper wand at every upper frame. -/
def resumed : Packet → Prop := fun p => ∃ r, Pack p.1.role r p.2 ∧ ∀ g, suppliedWand p.1 r g

/-- The two control points are of opposite roles and cross on the hart `h`. -/
def CrossesOn (h : Hart) : ControlPoint → ControlPoint → Prop
  | .process _, .scheduler h' _ => h' = h
  | .scheduler h' _, .process _ => h' = h
  | _, _ => False

/-- A lower payload is packed. -/
theorem unpack_slot {p : ControlPoint} {q : Foot} (h : lowerPayload p q) :
    ∃ r, Pack p.role r q := by
  cases p with
  | process k => exact h.2
  | scheduler h sc => exact h.2

/-- The switch with an opaque caller: the caller deposits its upper wand, which becomes the lower
payload of the slot, and the resumed packet recovers its upper wand at every upper frame; the
exchange keeps the crossing, the disjointness and the joint footprint. -/
theorem switch_with_opaque_caller (h : Hart) (b : Boundary) (g : Creds)
    (hc : CrossesOn h b.active.1 b.parkedPacket.1) (hap : Apart b.active.2 b.parkedPacket.2)
    (hcap : captured b.active g) (hslot : inSlot b.parkedPacket) :
    inSlot b.exchange.parkedPacket ∧ resumed b.exchange.active ∧
      CrossesOn h b.exchange.active.1 b.exchange.parkedPacket.1 ∧
      Apart b.exchange.active.2 b.exchange.parkedPacket.2 ∧
      unionFoot b.active.2 b.parkedPacket.2 =
        unionFoot b.exchange.active.2 b.exchange.parkedPacket.2 := by
  obtain ⟨⟨a, qa⟩, ⟨p, qp⟩⟩ := b
  obtain ⟨r, hr, hw⟩ := hcap
  obtain ⟨s, hs⟩ := unpack_slot hslot
  refine ⟨(exact_payload g hr).1 hw, ⟨s, hs, fun g' => (exact_payload g' hs).2 hslot⟩, ?_,
    fun x h1 h2 => hap x h2 h1, funext fun _ => propext Or.comm⟩
  cases a <;> cases p <;> exact hc

/-! ## Uniqueness from two concrete anchors (Theorem 1 for two roles) -/

/-- The process anchor: the healthy process with its key, at the empty upper frame. -/
def processAnchor : (ProcessPoint × Foot) × Creds := ((.service, processSeed), [])

/-- The scheduler anchor: the healthy scheduler of hart 0, at the empty upper frame. -/
def schedulerAnchor : (SchedulerPoint × Foot) × Creds :=
  (((.hart0, .schedulerService), shell (.scheduler .hart0)), [])

/-- Sufficiency in the process role: an upper process record whose wand only has to work with the
scheduler anchor is already a lifted lower process record (the canonical scheduler test). -/
theorem upperRecord_processAbi_anchor_le :
    upperRecord processAbi (· = schedulerAnchor) ≤ preimage Prod.fst processRecord := by
  rintro ⟨⟨k, q⟩, g⟩ ⟨r, hp, hw⟩
  obtain ⟨hk, hkey⟩ := goodProc_of_lowerObs (lowerObs_of_upperWand (X := (· = schedulerAnchor))
    (shape_schedulerProbe (k := k) (h := .hart0) hp.1) rfl hw)
  exact ⟨⟨hk, (key_in_pack hp).2 hkey⟩, r, hp⟩

/-- Sufficiency in the scheduler role: an upper scheduler record whose wand only has to work with
the process anchor is already a lifted lower scheduler record (the canonical process test). -/
theorem upperRecord_schedulerAbi_anchor_le :
    upperRecord schedulerAbi (· = processAnchor) ≤ preimage Prod.fst schedulerRecord := by
  rintro ⟨⟨s, q⟩, g⟩ ⟨r, hp, hw⟩
  exact ⟨(runnable_service_detects_scheduler s.2).1 (lowerObs_of_upperWand
    (X := (· = processAnchor)) (shape_processProbe (k := .service) hp.1 pack_keyOnly) rfl hw).2,
    r, hp⟩

/-- Theorem 1 for two roles, by descent: the lifted lower records are anchored for the joint
upper record operator above the two concrete anchors (`Anchored.of_descent`). -/
theorem anchored_records :
    Anchored (cross (upperRecord processAbi) (upperRecord schedulerAbi))
      ((· = processAnchor), (· = schedulerAnchor))
      (preimage Prod.fst processRecord, preimage Prod.fst schedulerRecord) :=
  Anchored.of_descent (exact_record processAbi) (exact_record schedulerAbi) process_record_fold
    scheduler_record_fold (fun _ e => by cases e; exact ⟨⟨rfl, .inr rfl⟩, _, pack_keyOnly⟩)
    (fun _ e => by cases e; exact ⟨rfl, _, pack_emptyFoot _⟩)
    upperRecord_processAbi_anchor_le upperRecord_schedulerAbi_anchor_le

/-- Passing the tests of the opposite anchor alone depends only on the lower record: the upper
records that work with the anchor are exactly the lifted lower records (`Anchored.pair_eq`; the
"`D = C_R(T)`" of note 3, §2.6, with a test family whose passing is constant on the fibres). -/
theorem upperRecord_anchor_eq :
    upperRecord processAbi (· = schedulerAnchor) = preimage Prod.fst processRecord ∧
      upperRecord schedulerAbi (· = processAnchor) = preimage Prod.fst schedulerRecord :=
  have h := (anchored_records.pair_eq (antitone_upperRecord _) (antitone_upperRecord _)).2
  ⟨h.1.symm, h.2.symm⟩

/-- Every upper exact pair of records that admits the two anchors is the lifted lower pair, on
every footprint and every upper frame (`Anchored.pair_unique` of `anchored_records`). The upper
pair is not assumed to forget the upper frames. -/
theorem full_pair_unique_from_tests (X : (ProcessPoint × Foot) × Creds → Prop)
    (Y : (SchedulerPoint × Foot) × Creds → Prop) (hX : X = upperRecord processAbi Y)
    (hY : Y = upperRecord schedulerAbi X) (hp : X processAnchor) (hs : Y schedulerAnchor) :
    X = preimage Prod.fst processRecord ∧ Y = preimage Prod.fst schedulerRecord :=
  anchored_records.pair_unique (antitone_upperRecord _) (antitone_upperRecord _) hX hY
    (fun _ e => e ▸ hp) (fun _ e => e ▸ hs)

/-- The wands of any anchored upper solution are the lower records: the sender may present the
wand of an independently chosen upper solution, and it is pinned down by the two anchors. -/
theorem opaque_wands_of_any_anchored_solution (X : (ProcessPoint × Foot) × Creds → Prop)
    (Y : (SchedulerPoint × Foot) × Creds → Prop) (hX : X = upperRecord processAbi Y)
    (hY : Y = upperRecord schedulerAbi X) (hp : X processAnchor) (hs : Y schedulerAnchor) :
    (∀ k r q g, Pack .process r q →
      (upperWand processAbi Y ((k, r), g) ↔ processRecord (k, q))) ∧
    (∀ h sc r q g, Pack (.scheduler h) r q →
      (upperWand schedulerAbi X (((h, sc), r), g) ↔ schedulerRecord ((h, sc), q))) := by
  obtain ⟨rfl, rfl⟩ := full_pair_unique_from_tests X Y hX hY hp hs
  exact ⟨fun _ _ _ g hq => process_deposit_resume g hq,
    fun _ _ _ _ g hq => scheduler_deposit_resume g hq⟩

/-! ## The greatest fixed point of the composed role operators -/

/-- The packed process records, whatever their code. -/
def packable : ProcessPoint × Foot → Prop := fun x => ∃ r, Pack .process r x.2

/-- A runnable faulty process exposes every scheduler. -/
theorem not_lowSafe_runnable_fault (sc : SchedPc) :
    ¬ lowSafe (.startSched sc (.runnable .fault)) := by
  cases sc
  · exact bad_process_exposed_on_dispatch
  · exact fun hs => hs (.after (.ord (.brokenScheduler _)) (.here rfl))

/-- Against every packed process record, no scheduler record survives. -/
theorem lowerRecord_schedulerAbi_packable :
    lowerRecord schedulerAbi packable = fun _ => False := by
  funext ⟨⟨h, sc⟩, q⟩
  refine propext ⟨fun ⟨r, hp, hw⟩ => ?_, False.elim⟩
  have ht : lowerAdm schedulerAbi packable ((h, sc), r)
      (processProbe (h, sc) .fault (shell .process)) :=
    ⟨shape_processProbe hp.1 (pack_emptyFoot _), _, pack_emptyFoot _⟩
  exact not_lowSafe_runnable_fault sc (hw _ ht).2

/-- Against no scheduler record, every packed process record survives. -/
theorem lowerRecord_processAbi_empty : lowerRecord processAbi (fun _ => False) = packable :=
  funext fun _ => propext ⟨fun ⟨r, hp, _⟩ => ⟨r, hp⟩,
    fun ⟨r, hp⟩ => ⟨r, hp, fun _ ht => False.elim ht.2⟩⟩

/-- At the record level, the greatest fixed point of the composed lower role operators selects
the vacuous pair: every packed process record and no scheduler record. -/
theorem gfpPair_lowerRecord :
    gfpPair (lowerRecord processAbi) (lowerRecord schedulerAbi) = (packable, fun _ => False) := by
  have hgfp : (gfp fun x => lowerRecord processAbi (lowerRecord schedulerAbi x)) = packable := by
    refine le_antisymm (le_trans (gfp_unfold_le (monotone_comp_of_antitone
      (antitone_lowerRecord _) (antitone_lowerRecord _))) fun _ ⟨r, hp, _⟩ => ⟨r, hp⟩)
      (gfp_coind (le_of_eq ?_))
    show packable = lowerRecord processAbi (lowerRecord schedulerAbi packable)
    rw [lowerRecord_schedulerAbi_packable, lowerRecord_processAbi_empty]
  refine Prod.ext hgfp ?_
  change lowerRecord schedulerAbi (gfp fun x => lowerRecord processAbi (lowerRecord schedulerAbi x))
    = _
  rw [hgfp, lowerRecord_schedulerAbi_packable]

/-- The upper greatest fixed point pair is the lift of the lower one (`gfpPair_preimage`, Rocq's
`paired_role_transfer`). -/
theorem gfpPair_upperRecord :
    gfpPair (upperRecord processAbi) (upperRecord schedulerAbi) =
      (preimage Prod.fst packable, fun _ => False) := by
  rw [gfpPair_preimage (antitone_upperRecord _) (antitone_upperRecord _)
    (antitone_lowerRecord _) (antitone_lowerRecord _) (exact_record processAbi)
    (exact_record schedulerAbi), gfpPair_lowerRecord]
  rfl

/-- The greatest fixed point of the composed upper role operators is not the anchored pair. -/
theorem gfpPair_upperRecord_ne :
    gfpPair (upperRecord processAbi) (upperRecord schedulerAbi) ≠
      (preimage Prod.fst processRecord, preimage Prod.fst schedulerRecord) := by
  rw [gfpPair_upperRecord]
  intro h
  exact (congrFun (congrArg Prod.snd h) schedulerAnchor).mpr ⟨rfl, _, pack_emptyFoot _⟩

end Switch
end NoStepIndex

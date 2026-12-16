# Redesign of the port on the redesigned prototype

This note is the design and the plan of the second redesign of Lantana's port without step
indexing (`docs/history/lantana/port-without-step-indexing.md` describes the port before it). The port was built
on a fork of the first prototype. The prototype has since been redesigned twice on
`agent/no-step-index-theory` (`docs/two-foundations.md`, `docs/consistent-knowledge.md`,
`no-step-index/README.md`): its model is a tower of worlds over any ghost state, and it has a
second foundation, consistent knowledge, for a claim whose judgment mentions the claim. This
redesign puts the port on that package, uses the second foundation where the port needs it, and
keeps the two foundations separate in the port in the way the prototype does (R7, §3). A user
of the port states and proves at one world (R8, §7).

Status of each part is in §9. The names of the parts that are done are checked against the
sources; the names of a part that §9 lists as planned are the planned ones.

## 1. What was studied

* The package `no-step-index/` at `ec61f34` (186 files): the two foundations, their combination
  (`Model/Combined/Support.lean`,
  `ec61f34:no-step-index/NoStepIndex/ProgramLogic/Combined/Claims.lean`), the regimes of
  knowledge (`Model/Regimes/`), the claims about code (`ProgramLogic/Knowledge/Claims.lean`),
  the callback examples (`Examples/ProgramLogic/Foundations/`).
* The port (`Lantana/`, 200 files; `LantanaTest/`, 90 files), by four surveys: the trace layer
  and every use of a rank in it; the base logic and what it takes from the fork; every place
  where code is stored, against the prototype's claims; a census of the rank vocabulary per
  file.

Three findings decide the design.

**(F1) The port takes little from the model.** No file of Lantana mentions the world, `ownM`,
the registry or world satisfaction. The port works through `iOwn`, the fancy update with `CoPset`
masks, `inv N P`, the vocabulary of ranks (`HasRank`, `Fits`, `floor`), the ghost libraries and
the coinduction lemmas. So the port can change its foundation below a stable surface.

**(F2) A rank does two jobs in the trace layer.** One index `s` of `GF.I` is used

* *for storage*: `recordAt s G n` is `floor s (record s G n)`, kept in the handle of a registered
  formula and in the body of an obligation invariant; a guarantee `P ⊨ₜ[s] G` concludes such a
  floor so that it fits where `P` does (`guarAt_hasRank`, which needs `StateInterpRank`);
* *as an order on evidence*: the check of the system at rank `s` certifies the entries of rank
  below `s` (`cert`), and the one-step property of the running system is proved by induction on
  the rank (`sysStep_sysOf`, the only use of `Rank.lt_wf` in Lantana).

The two are independent: the sources already use the order with no storage in three places (a
guarantee for a content of no rank, `guarAt_packed`, the premise of adequacy).

**(F3) The port's judgment is already relative to a decoder.** Every rule of `lWP` takes the
instance `[InvGS GF]`, the interpretation of the application labels. A validity can therefore
be stated at the instance that a knowledge defines, which is what the prototype's claims do with
`A.dec G`.

## 2. Decisions

**R1. The port is built on the redesigned package.** The fork of the first prototype goes. Its
port-specific layers move into `Lantana/BaseLogic/` and are rebuilt on the package: the ghost
state of first-order cameras (`GSig`, `GRes`, `ElemG`, `iOwn`, the ghost libraries), the `CoPset`
masks with the instance of Iris-Lean's fancy update, and `inv N P`. The rest is the package's:
ranks, fitting, floors, labels and decoders, the registry of invariants, saved propositions,
lattices, parameterized coinduction, knowledge.

**R2. A world has higher-order ghost state at every rank.** `WorldSig` gains the ghost state
functor of the tower: the propositions of a world are `IProp GF.I (GRes GF.G) GF.F`. The
first-order cameras `GF.G` are the base of the tower, as before. The invariant registry and the
saved propositions are components of `GF.F`, found by instance (`InvIn`, `GhostIn`); a library
can ask for its own component at a rank. The registry component is a field of `WorldSig`, so
the handle `inv N P` does not depend on an interpretation. `InvGS GF` stays the one instance
argument of the rules: the interpretation of the labels, stratified.

**R3. The package is imported as Lean modules.** Lantana's files are modules, and a module
cannot import a plain file. `scripts/no-step-index/modulize.py` puts the package in module form
and `scripts/no-step-index/fix-style.py` makes it pass the root package's linters; both are
rerun after a merge of the theory's branch (§8).

**R4. Temporal evidence is ordered by a level; nothing temporal is stored.** In the trace
layer the index of `cert`, `bundle`, `sysStep`, `record` and `⊨ₜ[ℓ]` is a *level*: the order
along which evidence is certified. It restricts no resource.

* *Evidence is registered.* A record is kept in the registry state, as the interpretation of an
  entry `.record ℓ G` registered at the position of the record. The handle of a registered formula
  and the body of an obligation invariant hold the index of that entry (`regIdx`), which is
  first-order. The registry state is part of the interpretation of the temporal layer
  (`TemporalInterp`, threaded beside the state interpretation); it is never the body of
  an invariant, so no record and no guarantee needs a rank.
* *A record is relative to the records below it.* A record at level `ℓ` is about a system that
  gives the records registered at the levels below `ℓ` (`reads ℓ Sys`). The record judgment at
  a level thus mentions the records of lower levels, which the registry holds. No level
  mentions itself, so the records are defined by recursion on the level (`recordBody`, with the
  unfolding `record_unfold`): a registered record unfolds to the judgment, in both directions.
  This definition is in the common part and uses neither foundation. On the side of knowledge
  it is a theorem that the records are the stratified knowledge of the record judgment along
  the order on levels (`Lattice.knownStrat` and `Lattice.eq_knownStrat_of_const`,
  `no-step-index/NoStepIndex/Model/Knowledge/Strata.lean`).
* *A level is not a rank.* The levels are an order of their own (`Level`, a well-founded linear
  order with a least element and successors), with no relation to the support of a
  proposition. The ranks of a tower are one such order, and that is the instance that the
  forms with a stored content use.
* *The order stays.* The certificates of the check at level `ℓ` are for the entries below `ℓ`,
  and the one-step property of the running system is by induction on the level, as before.
* *Ranks keep one job.* A rank says where a proposition is stored: the content `P` of
  `inv N P`, of an obligation invariant, of a saved proposition. The forms of an until take the
  level explicitly (`untilIGuar s N k q P Q G₁ G₂`, with `P ⊨ₜ[s] G`); `alwaysIGuar N P G` and
  the short forms (`alwaysI N P`, `untilI`, `finallyI`, `P ⊨ₜ G`) take the rank of the content
  as the level, which is always high enough: a content that holds the handle of a registered
  formula has a rank above the rank of that formula's content.

Gone with it: `recordAt`, the floors in handles and in `untilDischarged`, `StateInterpRank` and
the rank-zero instances of the state interpretations that only `guarAt_hasRank` used,
`FitsBelow` in guarantees, the subtype `{P // Fits s P}` at the level of an entry (the content
keeps a rank of its own). New: the right formula of an until needs no rank, only a guarantee
at the level.

**R5. Stored code that mentions its store is a claim.** A judgment `lWP` kept in an invariant
and able to use that invariant is an equation of mixed variance in the decoder; the floor at
the rank of the store cannot hold it (`floor_inv`: the floor at `r` of the handle of an
invariant of rank `r` is `False`). The port gets the claims of the prototype for its own
judgment (`Lantana/ProgramLogic/Knowledge/Claims.lean`): a family of claims with a decoder at
each knowledge, validity as a step into client code against the runs of the claims held at the
knowledge, closing by `lwp_close_guarded`, and what is known (`known`). This part uses no rank: it
is stated over the common judgment, and it reaches a closed theorem at the flat model. Where
the claims meet the tower (`Lantana/ProgramLogic/Combined/Claims.lean`), a claim that is known
is the meaning of a label; stored below a floor at the successor rank it may hold the handle of
the invariant that stores it, and validation preserves the support of the claims. The test is
a reentrant callback (`LantanaTest/Foundations/Callback.lean`): a cell holds a task that
exchanges itself for what the cell holds and runs it. The task queue of the examples does not
need a claim: its reentrant client is client code against the specification of the queue's
`putTask` (R6), stored as a floor, with its liveness and safety theorems.

**R6. What stays.** Libraries compose by call specifications: `lWP[J]` is the one judgment,
against a call specification `J` (`lwp.CallSpec`), and a library closes its specification by
an implementation (`lwp.CallSpec_gen.Implemented`, `lwp_close_guarded`).  A consistent knowledge
closes the runs of its claims in the same way (`lwp.Claims.Consistent.lwp_close`). A stored
judgment that does not mention its store stays a floor (D11 of the port). Ranks stay wherever a
proposition is stored.

**R7. The two foundations are separate in the port, as in the prototype.** The prototype keeps
stratification and consistent knowledge apart: a module that reaches `Model/Tower/Rank.lean`
uses stratification, one that reaches `Model/Knowledge/Knowledge.lean` uses knowledge, and only
the modules of its two directories `Combined/` use both (rule R6 of
`no-step-index/scripts/check-layers.py`). Its program logic is common: the judgment is stated
over any separation logic with a registry of invariants and a decoder; the tower is one model
of it and the flat model another. The port has the same four parts, with the same markers and
the same rule, checked by `scripts/check-foundations.py`:

* *common*: the logic of the port as an interface, and everything that is stated over it: the
  first-order ghost state, the fancy update, invariants as labels read by a decoder, the model
  of obligations, the judgment `lWP` with its call specifications, their closing and adequacy,
  the trace layer, the rules of the languages;
* *ranks* (the directories `Ranks/`): the tower of worlds as a model of the interface, native
  storage (`inv N P` for a `P` that fits at a rank), the ranks of the assertions, floors and
  the judgments stored below them, saved guarantees, closed worlds;
* *knowledge* (the directories `Knowledge/`): the claims about `lWP`; the records of the trace
  layer as a stratified knowledge;
* *combined* (the directories `Combined/`): the claims at a rank, that is the decoders with
  floors and the support of what is known.

A module of the common part reaches neither marker, a module under `Ranks/` does not reach
knowledge, a module under `Knowledge/` does not reach ranks, and a module that reaches both is
under `Combined/`. §3 gives the interface and the map.

**R8. A user states and proves at one world.** The interface of R7 has five indices (the
propositions, the ghost signature, the names and the labels of the registry, the levels). They
are the right indices for the metatheory and they are not what a user writes. The user's
parameter is one world `GF : WorldSig` of the tower, which carries both foundations (ranks
natively, knowledge through a decoder with floors):

* the propositions are `IProp GF`, and a user never names the parameter `PROP` of a rule: a
  proof finds it from its goal, and a statement that nothing else fixes is ascribed at
  `IProp GF`;
* the name of a class of the library has one reading, its form at a world (`HeapGS GF`,
  `ModelGS Idx GF`, `LantanaGS Expr State Event Val GF`, `GhostMapG GF K V H`), which is the
  general class at the indices of the world; the general class over the interface is
  `HeapGS_gen`, and the entry points (the adequacy theorems) are named the same way, so that
  no statement of a user mentions `PROP`, a ghost signature, the names, the labels or the
  levels;
* the ranks of a world are the ordinals: a world has no rank order of its own;
* a closed world is built from what depends on the program proof, its cameras and the names of
  its stored claims; the registry is fixed by the constructor;
* a development of the library that verifies a system (ToyMach's) is written at one world, as
  an example is; a language and its rules are over the interface;
* a development that uses claims declares them once, and the library gives the decoder at
  every knowledge, the decoder at what is known as the invariant state of the world, and the
  rules at it.

The common interface and the flat model stay what they are: the metatheory, and the evidence
that each foundation stands alone. One fact of the metatheory is added, because the knowledge
of a development is about judgments at its ghost names: the decoder is chosen after the ghost
names are allocated. §7 gives the forms.

## 3. The two foundations in the port (R7)

### 3.1 The common interface

The port takes little from the model (F1), so that little is an interface, in the style of the
prototype's `Registry`, `HeapG` and `ProgramG`. `PROP` is the type of propositions.

    GhostG PROP G        an affine separation logic with a basic update and ownership of the
                         first-order ghost state: ownG : GRes G → PROP, with the laws of
                         composition, validity, update, unit and persistence
    MaskG PROP Nm K      a registry of invariants (NoStepIndex.Registry PROP Nm K) whose names
                         have a local name, a positive; a mask is a CoPset of local names, and
                         every label is admitted by fresh names of any namespace
    LogicG PROP G Nm K   GhostG and MaskG, with pure facts under the basic update
    DecGS PROP K         the decoder of a development, dec : K → PROP; the one instance
                         argument of the rules
    |={E₁,E₂}=> P        NoStepIndex.fupd at world satisfaction over every name and at dec
    invL N c             the handle of an invariant of the namespace N with the label c;
                         opening it gives dec c
    Stored P c           the label c is read as P: dec c = P
    inv N P              invL N c, for Stored P c: allocation from P, opening gives P
    SoundG PROP          a pure fact proved, from the ownership of a valid ghost resource,
                         under a basic update that gives a decoder and then a masked update at
                         it, is true (so at any decoder chosen first)

The interface is `Lantana/BaseLogic/Logic.lean`. `iOwn γ a`, the ghost libraries, the fancy
update with its proof-mode instances (`Lantana/BaseLogic/Mask/FUpd.lean`), the rules of
invariants (`Lantana/BaseLogic/Mask/Invariants.lean`) and the model of obligations are stated
over it. A statement that stores a content asks for the
equation `Stored P c` and nothing else: how a content gets a label is the business of a model
or of a development.

Two models. *The tower* (`Lantana/BaseLogic/Ranks/`): `WorldSig`, `IProp GF`, and `InvGS GF`,
a stratified interpretation of the application labels, which gives the decoder. Storage is
native: a `P` with `HasRank P r` is stored under the label of its own representation
(`Stored.native : Stored P ⟨r, NativeLabel.encode (repr r P)⟩`, by `ReadsNative.read_repr`),
found by instance, so `inv N P` reads as before on this side, and it is the tower's `invP`
(`inv_eq_invP`). *The flat
model* (`Lantana/BaseLogic/Flat.lean`): the package's `Flat.FlatProp (GRes G) K`, a ghost
resource and one registry, with any decoder. It has no rank; the closed theorem of the
knowledge side is stated there.

### 3.2 The map

| the prototype | the port |
|---|---|
| `Model/Order`, `Model/Logic`, `Model/Inv` (common) | `Lantana/BaseLogic/`: the interface, the ghost state, masks and invariants, the model of obligations, the flat model |
| `Model/Tower`, `Model/Ghost`, `Model/InvTower` (ranks) | `Lantana/BaseLogic/Ranks/`: the tower as a model, native storage, the ranks of the assertions, closed worlds |
| `ProgramLogic/Coinduction`, `ProgramLogic/Judgment` (common) | `Lantana/ProgramLogic/`: `lWP`, call specifications and their closing, adequacy from `SoundG` |
| `ProgramLogic/Ranks` (ranks) | `Lantana/ProgramLogic/Ranks/`: the ranks of the judgment's assertions, the judgments stored below a floor |
| `ProgramLogic/Knowledge` (knowledge) | `Lantana/ProgramLogic/Knowledge/`: claims |
| `ProgramLogic/Combined`, `ProgramLogic/Formula` (combined) | `Lantana/ProgramLogic/Combined/`: claims at a rank, the claims of a world, formulas as labels |
| (the prototype has no trace layer) | `Lantana/Trace/`: levels, records, the registry of formulas over labels; `Trace/Ranks/`: the forms with a stored content, saved guarantees; `Trace/Knowledge/`: the records as a stratified knowledge |
| `HeapLang` (the rules common, adequacy of ranks) | `Lantana/HeapLang/`, `Lantana/ToyMach/`, `Lantana/Budget/`: the rules; their `Ranks/`: the ranks of their assertions, their worlds, and ToyMach's verified system at one world |
| `Examples/*/Foundations` | `LantanaTest/Foundations/`: a route by ranks alone, a route by knowledge alone to a closed theorem at the flat model, and their meeting |

The examples (`Lantana/*/Examples/`, `LantanaTest/`) may use both foundations; the tests of
`LantanaTest/Foundations/` are checked against the foundation listed for each.

### 3.3 What the check enforces

`scripts/check-foundations.py` reads the foundation of a module of `Lantana/` off its path and
compares it with what the module reaches. It also asks that a directory `Ranks/` has a module
that uses ranks and a directory `Knowledge/` one that uses knowledge. A part of the library
that is not separated would be listed in the script (`PENDING`) and counted in its output; the
list is empty, and the gate runs the script with `--strict`, under which a module of such a
part is a violation.

## 4. The base logic on the package (R1 to R3)

| the port's layer | before | after |
|---|---|---|
| propositions | `NoStepIndex.IProp GF.I (GRes GF.G) GF.U` | `NoStepIndex.IProp GF.I (GRes GF.G) GF.F` |
| first-order ghost state | `NoStepIndex/Ghost/{Res,Own}`, `Ghost/Lib/*` (fork) | `Lantana/BaseLogic/Ghost/*`, over `ownBase` |
| invariant state | `InvGS` over the fork's `Tower/Registry` | `InvGS` over `InvIn GF.F GF.U` and a decoder |
| masks, `fupd`, `inv N P` | `NoStepIndex/Mask/*` (fork) | `Lantana/BaseLogic/Mask/*`, over `Model/Inv`, `Model/InvTower` |
| ranks, fitting, floors | fork's `Tower/*` | `Model/Tower/*` (same statements) |
| saved propositions | registry tags, allocated by a fancy update | ghost state at a rank, allocated by a basic update (`Model/Ghost/Saved.lean`) |
| lattices, coinduction | fork's `Fixpoint/*` | `Model/Order/*`, `ProgramLogic/Coinduction/*` |
| knowledge | none | `Model/Knowledge/*`, `Model/Combined/*` |

The surface that the rest of Lantana uses keeps its names: `IProp GF`, `IPropAt GF r`,
`ElemG GF A`, `iOwn`, `[InvGS GF]`, `|={E₁,E₂}=> P`, `inv N P`, `HasRank`, `Fits`, `floor`,
`RankLe`, the ghost libraries.

## 5. The trace layer (R4)

Definitions, in the order of the files (`Lantana/ProgramLogic/TemporalRegistry.lean`,
`Lantana/Trace/Guarantee.lean`, `Lantana/Trace/TemporalFormula.lean`), over the interface of
§3.1. `s`, `t` are levels of an order `Lv` with `Level Lv` (`Lantana/Prelude/Level.lean`: a
well-founded linear order with a least element and successors); `c` is a label of the registry
of invariants, read by the decoder.

    RegEntry      .mark | .always s N G | .until s N k G₁ G₂ | .record s G
    cert s n τf   the certificate of an entry at the check at n; nothing for .record
    sysStep s Sys the one-step property of the system at the level s
    reads s Sys   □ ∀ … (hs : s' < s) G, regIdx j p (.record s' G) -∗ Sys n σ tp -∗
                    Sys n σ tp ∗ record s' G p
    record s G n  by recursion on s (recordBody, record_unfold): for a system Sys with
                  sysStep s Sys and reads s Sys, from the bundle of the check at n and the system
                  at n + 1, the fancy update of G at n on the run
    P ⊨ₜ[s] G     □ ∀ …, historyInterp h n σ tp ∗ modelInterp … ∗ P -∗ record s G n

`reads s Sys` says that the system gives the records registered below `s`. The running system
has it (`reads_sysOf`, from `sysOf_record`) because the interpretation of the temporal layer
(`TemporalInterp`, beside the state interpretation) holds the interpretation of every entry
(`regEntryInterp`):

    .always s N G       ∃ c, invL N c ∗ (dec c ⊨ₜ[s] G)
    .until s N k G₁ G₂  ∃ P c (_ : Stored (Obl.content k P (untilDischarged s k G₂)) c),
                          Obl.inv N k P (untilDischarged s k G₂) ∗ (P ⊨ₜ[s] G₁)
    .record s G  at p   record s G p

    untilDischarged s k G₂ := ∃ n' i' j Ω', eventObl i' (n', Ω') k .discharged ∗
                                regIdx j n' (.record s G₂)

A registered formula is first-order apart from the handle of its invariant; the guarantee of
the right formula of an until is a pure fact:

    alwaysIGuarAt s N P G [Stored P c] :=
      ∃ j j' p st, regIdx j p (.always s N G) ∗ regIdx j' p (.record s G) ∗ histEvent p st ∗
        inv N P
    untilIGuar s N k q P Q G₁ G₂ [Stored (Obl.content k P (untilDischarged s k G₂)) c] :=
      Obl.assigned k q.half ∗ ⌜⊢ Q ⊨ₜ[s] G₂⌝ ∗ untilIGuarPers s N k P G₁ G₂

Where a stored record was read (at the position of the registration, at the discharge in the
run and in the check), the record is given by the system from the index. The allocation of a
formula registers the record of its content with the entry; a discharge registers the record of
the right formula. The proofs of the loops keep their structure.

On the tower (`Lantana/Trace/Ranks/`) the level of a formula may be the rank of its content,
found by instance: `alwaysIGuar N P G` is `alwaysIGuarAt s N P G` at the rank `s` of `P` with
its native label, `P ⊨ₜ G` is `P ⊨ₜ[s] G` at the rank `s` of `P`, and the rules of these short
forms are instances of the common ones. On the side of knowledge
(`Lantana/Trace/Knowledge/Record.lean`) the records are the stratified knowledge of their body
(`record_eq_knownStrat`). The crash registry (`Lantana/Trace/CrashRegistry/`) is stated the
same way: its specification names the labels it admits for the promises (`Spec_gen.labels`),
and on the tower a specification whose labels are those of rank at most its level is
`Spec_gen.Ranked`.

## 6. Claims for `lWP` (R5)

On the side of knowledge (`Lantana/ProgramLogic/Knowledge/Claims.lean`), over the common
judgment and any model of the interface:

    structure lwp.Claims          the index C of the claims; for each knowledge G : C → PROP the
                                  decoder at G (an instance of DecGS); for each claim its
                                  expression, its precondition (the run-time resources that the
                                  runner gives: thread, fuel) and its postcondition
    valid G c                     a step, paid by the runner, into client code against the
                                  runs of the claims of G joined with an ambient call
                                  specification
    known                         what is known for valid
    known_lwp                     a claim that is known is the judgment at the decoder at known,
                                  against the ambient call specification alone

The world of a development that uses claims is the one at the decoder at `known`; adequacy is
taken at that instance. At the flat model this gives a closed theorem with no rank.

Where the two foundations meet (`Lantana/ProgramLogic/Combined/Claims.lean`), over the tower:
the decoder floors the body of a name at the successor of the rank of the name
(`floorInvGS body G`), so it is stratified at every knowledge and a body may hold handles of
that rank. The validity at a rank `b` is the floor at `b` of the validity (`validAt`), and what
is known at `b` is what is known for it (`knownAt`): it fits at `b` (`fits_knownAt`) and is
consistent (`knownAt_consistent`). A family whose bodies fit at `b` at a knowledge that fits at
`b` (`AtLevel`) reads a name by its body, with no floor, at every knowledge that the validity
generates and at what is known (`AtLevel.dec_of_fits`, `AtLevel.dec_knownAt`).

The validity at a rank is a floor, not a judgment over the names below a cut as in the
prototype (`fits_valid` of its `Claims.AtLevel`): the port's `lWP` runs over every name of the
world, and its temporal registry holds contents of every rank. A judgment over a cut would need
regions of names in the fancy update of the port and a registry whose content fits at the cut.
This is left open (§9).

## 7. The user's interface (R8)

### 7.1 The classes at a world

A class of the library that has an index among a ghost signature, a level type and a
proposition type has two declarations, named as Iris-Lean names a general class and its usual
form (`InvGS_gen`, `InvGS`): the general class over the interface is `C_gen`, and `C`, in the
same namespace, is its form at a world, an abbreviation:

    HeapGS GF                         := HeapGS_gen GF.I GF.G
    ModelGS Idx GF                    := ModelGS_gen Idx GF.G
    GhostMapG GF K V H                := GhostMapG_gen GF.G K V H
    TemporalGS Expr State Event GF    := TemporalGS_gen Expr State Event GF.I GF.G
    LantanaGS Expr State Event Val GF := LantanaGS_gen Expr State Event Val GF.I (IProp GF)

So the name `C` has one reading. A user writes

    variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
      [TemporalInterp Exp State Empty GF]

a goal prints these binders as they are written, and the rules of the library, which are
stated over the general classes, apply: the abbreviations unfold to them. The metatheory names
the general form. The structures a user applies are named the same way (`lwp.Hyp`,
`lwp.CallSpec`, `CrashRegistry.Spec`, with `lwp.Hyp_gen` and the others over a
proposition type), and so are the entry points (§7.2). The members of a general declaration
are in its namespace (`ModelGS_gen.ofNames`, `lwp.CallSpec_gen.Implemented.close`); one that
users call has a form at a world (`ModelGS.ofNames`).

The forms at a world are in the modules `AtWorld.lean` of the directories `Ranks/`
(`Lantana/BaseLogic/Ranks/AtWorld.lean`, `Lantana/ProgramLogic/Ranks/AtWorld.lean`,
`Lantana/Trace/Ranks/AtWorld.lean`, `Lantana/HeapLang/Ranks/AtWorld.lean`,
`Lantana/ToyMach/Ranks/AtWorld.lean`), imported by the aggregator of the rank side of each
layer; the cameras of HeapLang's state before allocation have theirs with the examples' world
(`HeapStateGpreS`, `Lantana/HeapLang/Examples/World.lean`). The rule of names is in
`docs/naming.md`, and the naming lint checks `C_gen` as `C`.

Two things follow from the form at a world being an abbreviation. A projection of a class is
reached from an instance (`H.toHeapStateGS`), not under the plain name
(`HeapGS_gen.toHeapStateGS` is the declaration). And Lean names the projection to a parent
after the general class, so a class of a user that extends a class of the library names the
parent, as the library's own classes do:

    class CrashGS (GF : WorldSig) extends toTemporalGS : TemporalGS Exp St Empty GF where

**The propositions are never named.** A definition or a lemma of the library applied by a
user elaborates at `IProp GF` by itself: its parameter `PROP` is found by unification, in a
statement from a definition of the user and in a proof from the goal (the proof mode
elaborates a lemma before it knows the goal and unifies afterwards). Where nothing fixes the
type, the user ascribes it, as `⊢@{iPropI Σ}` in Iris:

    theorem pointsTo_halves (l : Loc) (v : Option Val) :
        l ↦ v ⊣⊢@{IProp GF} l ↦{.own (1 : Qp).half} v ∗ l ↦{.own (1 : Qp).half} v
    have h : ⊢@{IProp GF} _ := ghost_var_split γ a (1 : Qp).half (1 : Qp).half

Iris needs fewer ascriptions, because its libraries above the BI layer are stated at `iProp Σ`
and Coq's instance search fills `Σ` from the section's `heapGS Σ`; here the library is stated
once for both models, and Lean's instance search does not assign a metavariable from a local
instance. No user file names `PROP` (§7.4).

### 7.2 Entry points, ranks and worlds

The adequacy theorems are named as the classes are. Over the interface the safety theorems are
`lwp_adequacy_safety_gen` and its variants; at a world the plain names take the world as a
named argument (`lwp_adequacy_safety (GF := W)`, `lwp_adequacy_safety_dec_late`, in
`Lantana/Trace/Ranks/AtWorld.lean`), beside the temporal theorems with a resource of a rank
(`lwp_adequacy_temporal (GF := W)`, `Lantana/Trace/Ranks/Adequacy/Temporal.lean`). Soundness at
a world takes the world (`fupd_soundness_emp W`).

**The ranks of a world are the ordinals.** A world has no rank order of its own:

    structure WorldSig where
      G : Ghost.GSig                   the cameras of the first-order ghost state
      F : Type _ → Type _              the ghost state at each rank, with [ucmra]
      U : Type _ → Type _              the labels
      [nativeLabel : NativeLabel U]    a native label for every raw predicate
      [invIn : InvIn F U]              the registry of invariants over U is in F

    abbrev WorldSig.I (GF : WorldSig.{u}) := Ordinals.Ordinal.{u}

`GF.I` is the type a user writes for a rank (`r : GF.I`); it ties the universe of the ranks to
the world (the cameras are one universe above), so a user's file has no universe annotation
but the one of its closed world. The package is general in the rank order; the port chooses.
At every world a rank is written with numerals, `+` and `max`, or with the operations of the
rank order, which are the same (`Rank.zero_eq_zero`, `Rank.succ_eq_add_one`,
`Rank.max_eq_max`); instance search ranks a proposition and compares ranks in either spelling
(`RankValue`, `RankOffset`, the instances of `RankEq` and `RankLe`), and `rank_decide` decides
a comparison of finite ranks or of ranks above a common one (`r < r + 1`). All of it is in
`Lantana/BaseLogic/Ranks/OrdinalRank.lean`, stated at the ordinals. The levels of the temporal
layer on the tower are these ranks: the order of levels of a rank order and the one of the
ordinals are one instance (checked in `Lantana/BaseLogic/Ranks/Level.lean`).

A closed world is built from what depends on the program proof
(`Lantana/BaseLogic/Ranks/ClosedWorld.lean`): `WorldSig.withLabels G U` takes the cameras `G`
and a family `U` of labels with native labels and gives the registry over them;
`WorldSig.closedWith G N` is the case of the names `N` of the stored claims beside the native
labels, the same names at every rank (`WithNative`), and `WorldSig.closed G` the case of native
labels only (`NativeOnly`), with the interpretation that reads them as their lift as its invariant
state. A camera of `G` is found at the world by instance. The words of a world for its labels
are `GF.LabelAt r`, `GF.Labels` and `GF.label r u` (`Lantana/BaseLogic/Ranks/Names.lean`); at a
closed world with names a name is written as the element of `N` it is, and an interpretation of
the names is one of the labels (`WorldSig.closedWith.interp`).

**A system verified in the library is written at one world.** A language and its rules are
over the interface (HeapLang's, ToyMach's: they are common, and read at any model). A
development that verifies programs is a user's: the examples of HeapLang, and ToyMach's system
(its programs, harts, device, registry of eras, invariants, closed world and theorems, in
`Lantana/ToyMach/Ranks/` and `Lantana/Budget/ToyMach/Ranks/`), over
`{GF : WorldSig} [InvGS GF] [ModelGS Idx GF] [ToyGS GF]` at `IProp GF`, with its contents
stored natively by rank. Being under `Ranks/`, the system is checked to use stratification
alone.

### 7.3 The knowledge of a world

The adequacy theorems take the decoder as an instance, fixed before a ghost name is allocated.
What is known in a development is defined from the validity of its claims, a judgment at the
instances that hold the ghost names; with the decoder fixed first it would have to range over
every set of instances. So soundness is stated with the decoder chosen after a basic update
(`SoundG`), and each adequacy theorem has a form whose premise allocates, chooses the decoder
and continues at it (suffix `_dec_late`); the forms at an ambient decoder are instances. For
the same reason the claims take the interpretation of the temporal layer at the decoder of
each knowledge (`TemporalInterpDec`): the registry's interpretation reads the decoder.

On the tower, a development declares the claims of its world once, at its instances
(`Lantana/ProgramLogic/Combined/WorldClaims.lean`):

    structure lwp.WorldClaims Expr Val GF C (b : GF.I)
      body       the body of a label of rank r at a knowledge, reading a native label as its lift
      claims     the family of claims, at every decoder of a knowledge
      fits_body  at a knowledge that fits at b, the body of a label of rank r with
                 b ≤ Rank.succ r fits at Rank.succ r

The library gives from it, each as an instance of §6: the decoder at every knowledge (`dec`,
the bodies under floors), the family and its `AtLevel` (`family`, `atLevel`), what is known at
`b` (`known`, `fits_known`, `known_consistent`), the invariant state at what is known
(`invGS : InvGS GF`), the content of a name with no floor at every knowledge the validity
generates and at what is known (`Global.dec_label`, `dec_label_known`, and the instance
`body_stored`, so that `inv N P` is written for a body), introduction and coinduction
(`known_intro`, `known_coind`), and the run rules (`known_lwp`, `known_lwp_run`). A development
at a closed world installs the invariant state as one instance, and its statements are then
at `IProp GF` with the ambient `[InvGS GF]`; it is closed by
`lwp_adequacy_safety_dec_late (GF := W)` (`Lantana/Trace/Ranks/AtWorld.lean`) for safety and by
`lwp_adequacy_temporal_dec_late (GF := W)` for liveness. The tower callback is written this
way (`LantanaTest/Foundations/CallbackTower.lean`), with both closings (`safety`, `liveness`):

    abbrev cbW : WorldSig.{1} := WorldSig.closedWith (exG Empty) Loc
    def cbClaims : lwp.WorldClaims Exp Val cbW Call (Rank.succ Rank.zero) where
      body G := WorldSig.closedWith.interp fun _ l => cell G l
      claims := tasks
      fits_body _ hG _ u hr := WorldSig.closedWith.fits_interp (fun l => (fits_cell hG l).mono hr) u
    instance invGS : InvGS cbW := cbClaims.invGS .NotStuck ∅

What is left to the client is the bodies, their fit, and the validity of the claims.

### 7.4 The check

`scripts/check-surface.py` reads the files a user would write: the examples, ToyMach's system,
the tests outside `LantanaTest/Foundations/`, and the three tower tests there that are clients
of the knowledge of a world, listed in it. It reports a projection of a world to its cameras, a
rank type used as an index, a named index of the interface in a statement or in a proof (the
propositions included), a name of the interface, and a general form `X_gen`. The files that
define a world and its cameras are listed in it with the reason.

## 8. The package inside the port

The package is developed on `agent/no-step-index-theory` as plain files under its own
`lakefile.toml`. On the port's branch it is a library of the root package, in module form. After
a merge of the theory's branch: take its version of every file under `no-step-index/`, run
`scripts/no-step-index/modulize.py`, build, run `scripts/no-step-index/fix-style.py` on the
build log, and repair by hand what `lake build --wfail NoStepIndex` still reports (four places
at `ec61f34`, the same four at the tag `clean-audit-done`, `bd5cb897`, which is the version on
this branch; the docstring of `fix-style.py` lists them). The package's own checks (`no-step-index/scripts/check-all.sh`) read the module
form; the numbers of lines in the review guide follow it
(`no-step-index/scripts/check-guide.py --fix`).

## 9. Plan and status

| phase | content | status |
|---|---|---|
| 0 | merge of `agent/no-step-index-theory`; the package as modules | done (`256b487`, `68c0a92`) |
| A1 | the base logic on the package (R1, R2); the fork deleted | done (`c8f491f`) |
| A2 | the trace layer with levels and registered evidence (R4) | done (`25d2b97`) |
| S1 | the interface of §3.1; the base logic and the model of obligations over it; the tower and the flat model as its models (R7) | done (`22738bb`) |
| S2 | the program logic of `lWP` over the interface, with the order of levels (`Lantana/Prelude/Level.lean`); the ranks of its assertions under `Ranks/` | done (`758d5e0`) |
| S3 | the trace layer over the interface, with levels of their own; the forms with a stored content under `Ranks/`; the records as a stratified knowledge (`Lantana/Trace/Knowledge/Record.lean`) | done (`7c03edb`) |
| S3b | `BIPersistentlyForall` in the interface (`917573d`); the crash registry over the interface | done (`8a6ac33`) |
| S4 | the rules of HeapLang, the budget core and the budget for HeapLang over the interface; their ranks under `Ranks/` | done (`0ba87d2`) |
| S4b | the rules of ToyMach and its budget over the interface | done (`0fb4421`) |
| B1 | claims for `lWP` on the side of knowledge; claims at a rank in `Combined/` (R5) | done (`a93f1e0`) |
| B2 | the tests of the foundations, each to a closed theorem: by ranks, by knowledge at the flat model, combined on the tower (a reentrant callback) | done (`5af1234`) |
| C1 | the documents of the port in line with the sources (model, program logic, adequacy, trace layer, temporal logic, fairness, budget core) | done (`3bb4050`) |
| U2a | soundness and adequacy with the decoder chosen after the ghost names are allocated; the claims with the temporal interpretation at the decoder of the knowledge; the callback tests at fixed instances (R8, §7.3) | done (`f8af4ee`) |
| U1 | the classes at a world, the entry points at a world; the examples and the tests restated; `scripts/check-surface.py` (R8, §7.1, §7.2, §7.4) | done (`3c979d3`) |
| U2b | the knowledge of a world on the tower; closed worlds with names (R8, §7.2, §7.3) | done (`8285127`) |
| C2 | documents (crash registry, ToyMach, the tests of the foundations, the decoder chosen late, the user's interface, the knowledge of a world, the review guide); the gate with `scripts/check-foundations.py --strict` and `scripts/check-surface.py` | done (`8d4b13d`) |
| U3 | one reading per class name: the plain name is the form at a world, the general declaration is `X_gen` | done (`700e6cc`) |
| U4 | the ranks of a world are the ordinals: `WorldSig` without a rank order, the numerals and `rank_decide` at every world | done (`3c189f9`) |
| U5 | ToyMach's system at one world, read by the surface check | done (`18f0089`) |
| U6 | the reentrant callback terminates: liveness by knowledge, at both models | done (`d4b2df0`) |
| C3 | documents for U3 to U6; the surface check forbids `PROP` on the user's side (`90ea1a9`) | done (`6a52458`) |
| P | one judgment `lWP[J]` against a call specification; closing and implemented specifications (`Lantana/ProgramLogic/Closing.lean`); the rules, the tactics and the claims at every specification; the claims of a world whose labels are formulas; a world's labels as one family with native labels; the examples against call specifications; the package at the tag `clean-audit-done` (`bd5cb897`) | done (`3c57109b`) |

### Open points

* *Claims at a rank are a floor of the validity* (§6). A judgment over the names below a cut,
  as in the prototype, would need regions of names in the fancy update of the port and a
  temporal registry whose content fits at the cut.
* *A form at a world is an abbreviation* (§7.1). Its members are those of the general
  declaration: a projection is reached from an instance, a qualified name is the general one
  (`HeapGS_gen.toHeapStateGS`), and a class of a user that extends a class of the library
  names the parent to keep the plain name of the projection. A member that users call by its
  qualified name gets a form at a world (`ModelGS.ofNames` has one).
* *Ascriptions.* A statement of a user that only connectives of the library make up is
  ascribed at `IProp GF` (§7.1). A default that would find the world from the instances in
  context, as Coq's instance search does for `Σ`, is not given: Lean assigns no metavariable
  from a local instance, and a default instance would guess.
* *The adequacy theorems with a guarantee at a level have no form at a world*
  (`lwp_adequacy_temporal_notStuck_si_late_at` and its family, for a resource of no rank). The
  one place that applies one on the tower, ToyMach's adequacy
  (`toy_adequacy_at`, `Lantana/ToyMach/Ranks/World.lean`, a file that defines a world), names
  the propositions; the system's theorems use the form with a resource of a rank.
* *The levels of the interface are a parameter* (`{Lv} [Level Lv]`), although every model that
  is used takes the ordinals. The metatheory keeps the order of temporal evidence abstract;
  the user never sees it.
* *The interpretation of the temporal layer at every decoder* (`TemporalInterpDec`) is a class
  of the common program logic beside `TemporalInterp`; a development that does not use claims
  never names it.
* *The task queue of the examples is verified by ranks and a call specification, not by
  claims* (R5, R6). Two other versions are tests, with the same joint theorem: tasks held by
  their captures, with no coinduction (`LantanaTest/HeapLang/QueueProviders.lean`), and tasks
  that hold the handle of their queue as known claims
  (`LantanaTest/HeapLang/QueueClaimsClient.lean`); `docs/program-logic.md`, §2.6.

# Redesign of the port on the redesigned prototype

This note is the design and the plan of the second redesign of Lantana's port without step
indexing (`docs/port-without-step-indexing.md` describes the port before it). The port was built
on a fork of the first prototype. The prototype has since been redesigned twice on
`agent/no-step-index-theory` (`docs/two-foundations.md`, `docs/consistent-knowledge.md`,
`no-step-index/README.md`): its model is a tower of worlds over any ghost state, and it has a
second foundation, consistent knowledge, for a claim whose judgment mentions the claim. This
redesign puts the port on that package and uses the second foundation where the port needs it.

Status of each part is in §7. The names of this note are checked against the sources.

## 1. What was studied

* The package `no-step-index/` at `ec61f34` (186 files): the two foundations, their combination
  (`Model/Combined/Support.lean`, `ProgramLogic/Combined/Claims.lean`), the regimes of knowledge
  (`Model/Regimes/`), the claims about code (`ProgramLogic/Knowledge/Claims.lean`), the callback
  examples (`Examples/ProgramLogic/Foundations/`).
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
can ask for its own component at a rank. `InvGS GF` stays the one instance argument of the
rules: the registry component and the interpretation of the labels.

**R3. The package is imported as Lean modules.** Lantana's files are modules, and a module
cannot import a plain file. `scripts/no-step-index/modulize.py` puts the package in module form
and `scripts/no-step-index/fix-style.py` makes it pass the root package's linters; both are
rerun after a merge of the theory's branch (§6).

**R4. Temporal evidence is ordered by a level; nothing temporal is stored.** In the trace
layer the index of `cert`, `bundle`, `sysStep`, `record` and `⊨ₜ[ℓ]` is a *level*: the order
along which evidence is certified. It restricts no resource.

* *Evidence is registered.* A record is kept in the registry state, as the interpretation of an
  entry `.rec ℓ G` registered at the position of the record. The handle of a registered formula
  and the body of an obligation invariant hold the index of that entry (`regIdx`), which is
  first-order. The registry state is part of the state interpretation; it is never the body of
  an invariant, so no record and no guarantee needs a rank.
* *A record is relative to the records below it.* A record at level `ℓ` is about a system that
  gives the records registered at the levels below `ℓ`. The record judgment at a level thus
  mentions the records of lower levels, which the registry holds: records are the stratified
  knowledge of this judgment along the order on levels (`Lattice.knownStrat`,
  `no-step-index/NoStepIndex/Model/Regimes/Strata.lean`). No level mentions itself, so it is the
  solution of the recursion on the level (`Lattice.knownStrat_eq_of_const`): a registered
  record unfolds to the judgment, in both directions.
* *The order stays.* The certificates of the check at level `ℓ` are for the entries below `ℓ`,
  and the one-step property of the running system is by induction on the level, as before.
* *Ranks keep one job.* A rank says where a proposition is stored: the content `P` of
  `inv N P`, of an obligation invariant, of a saved proposition. The forms with an explicit
  trace property take the level explicitly (`alwaysIGuar ℓ N P G`, `P ⊨ₜ[ℓ] G`); the short forms
  (`alwaysI N P`, `untilI`, `finallyI`, `P ⊨ₜ G`) take the rank of the content as the level,
  which is always high enough: a content that holds the handle of a registered formula has a
  rank above the rank of that formula's content.

Gone with it: `recordAt`, the floors in handles and in `untilDischarged`, `StateInterpRank` and
the rank-zero instances of the state interpretations that only `guarAt_hasRank` used,
`FitsBelow` in guarantees, the subtype `{P // Fits s P}` at the level of an entry (the content
keeps a rank of its own). New: the right formula of an until needs no rank, only a guarantee
at the level.

**R5. Stored code that mentions its store is a claim.** A judgment `lWP` kept in an invariant
and able to use that invariant is an equation of mixed variance in the decoder; the floor at
the rank of the store cannot hold it (`floor_inv`: the floor at `r` of the handle of an
invariant of rank `r` is `False`). The port gets the claims of the prototype for its own
judgment (`Lantana/ProgramLogic/Claims.lean`): a family of claims with a decoder at each
knowledge (an instance of `InvGS` at each knowledge), validity as a step into the judgment
against the licence of the knowledge, closing by `Lattice.Consistent.sound`, and what is known
(`known`). A claim that is known is the meaning of a label; stored below a floor at the
successor rank it may hold the handle of the invariant that stores it. The reentrant client of
the task queue is the test: a task holds the handle of its queue and puts its successor by the
queue's own rule.

**R6. What stays.** Interfaces and linking (`lwpI`, `lwp.CallSpec`, `lwpI_link*`) stay: they
are the composition of libraries, and consistency of a knowledge is an implementation of its
licence (`Claims.Consistent.impl`). A stored judgment that does not mention its store stays a
floor (D11 of the port). Ranks stay wherever a proposition is stored.

## 3. The base logic on the package (R1 to R3)

| the port's layer | before | after |
|---|---|---|
| propositions | `NoStepIndex.IProp GF.I (GRes GF.G) GF.U` | `NoStepIndex.IProp GF.I (GRes GF.G) GF.F` |
| first-order ghost state | `NoStepIndex/Ghost/{Res,Own}`, `Ghost/Lib/*` (fork) | `Lantana/BaseLogic/Ghost/*`, over `ownBase` |
| invariant state | `InvGS` over the fork's `Tower/Registry` | `InvGS` over `InvIn GF.F GF.U` and a decoder |
| masks, `fupd`, `inv N P` | `NoStepIndex/Mask/*` (fork) | `Lantana/BaseLogic/Mask/*`, over `Model/Inv`, `Model/InvTower` |
| ranks, fitting, floors | fork's `Tower/*` | `Model/Tower/*` (same statements) |
| saved propositions | registry tags, allocated by a fancy update | ghost state at a rank, allocated by a basic update (`Model/Saved/Saved.lean`) |
| lattices, coinduction | fork's `Fixpoint/*` | `Model/Order/*`, `ProgramLogic/Coinduction/*` |
| knowledge | none | `Model/Knowledge/*`, `Model/Regimes/*`, `Model/Combined/*` |

The surface that the rest of Lantana uses keeps its names: `IProp GF`, `IPropAt GF r`,
`ElemG GF A`, `iOwn`, `[InvGS GF]`, `|={E₁,E₂}=> P`, `inv N P`, `HasRank`, `Fits`, `floor`,
`RankLe`, the ghost libraries.

## 4. The trace layer (R4)

Definitions, in the order of the files. `ℓ`, `t` are levels; `r` is a rank.

    RegEntry      .mark | .always ℓ N G | .until ℓ N k G₁ G₂ | .rec ℓ G
    cert ℓ n τf   as before; nothing for .rec
    sysStep ℓ Sys as before
    record ℓ G n  for a system Sys with sysStep ℓ Sys that gives the records registered below ℓ,
                  from the bundle of the check at n and the system at n + 1: |={⊤}=> ⌜G ⟨n, τf⟩⌝
    P ⊨ₜ[ℓ] G     □ ∀ …, historyInterp h n σ tp ∗ modelInterp … ∗ P -∗ record ℓ G n

"Gives the records registered below `ℓ`" is a hypothesis on the system: from the index of an
entry `.rec ℓ' G'` at position `p`, with `ℓ' < ℓ`, and the system, the record `record ℓ' G' p`.
The running system has it because its registry state holds the interpretation of every entry:

    .always ℓ N G       ∃ r (P : IPropAt GF r), inv N P ∗ (P ⊨ₜ[ℓ] G)
    .until ℓ N k G₁ G₂  ∃ r (P : IPropAt GF r), Obl.inv N k P (untilDischarged ℓ k G₂) ∗ (P ⊨ₜ[ℓ] G₁)
    .rec ℓ G  at p      record ℓ G p

    untilDischarged ℓ k G₂ := ∃ n' i' Ω' j, eventObl i' (n', Ω') k .discharged ∗
                                regIdx j n' (.rec ℓ G₂)

A registered formula is first-order apart from the handle of its invariant:

    alwaysIGuar ℓ N P G := ∃ j j' p st, regIdx j p (.always ℓ N G) ∗ regIdx j' p (.rec ℓ G) ∗
                             histEvent p st ∗ inv N P

Where a stored record was read (at the position of the registration in `always_record` and
`until_record`, at the discharge in `until_run_discharged` and in the check), the record is now
given by the system from the index. The allocation of a formula registers the record of its
content with the entry; a discharge registers the record of the right formula. The proofs of
the loops keep their structure.

## 5. Claims for `lWP` (R5)

    structure lwp.Claims          the index C of the claims; for each knowledge G : C → IProp GF
                                  the instance of InvGS (the decoder at G); for each claim its
                                  expression, its precondition (the run-time resources that the
                                  runner gives: thread, fuel) and its postcondition
    valid G c                     a step, paid by the runner, into the judgment against the
                                  licence of G joined with an ambient interface
    known                         what is known for valid
    known_lwp                     a claim that is known is the judgment at the decoder at known,
                                  against the ambient interface alone

The world of a development that uses claims is the one at the decoder at `known`; adequacy is
taken at that instance. The decoder floors a stored claim at the successor of the rank of its
label, so it is stratified at every knowledge and the claim may hold handles of that rank.

## 6. The package inside the port

The package is developed on `agent/no-step-index-theory` as plain files under its own
`lakefile.toml`. On the port's branch it is a library of the root package, in module form. After
a merge of the theory's branch: take its version of every file under `no-step-index/`, run
`scripts/no-step-index/modulize.py`, build, run `scripts/no-step-index/fix-style.py` on the
build log, and repair by hand what `lake build --wfail NoStepIndex` still reports (four places
at `ec61f34`). The package's own checks (`no-step-index/scripts/check-all.sh`) read the module
form.

## 7. Plan and status

| phase | content | status |
|---|---|---|
| 0 | merge of `agent/no-step-index-theory`; the package as modules | done (`256b487`, `68c0a92`) |
| A1 | the base logic on the package (R1, R2); the fork deleted | planned |
| A2 | the trace layer with levels and registered evidence (R4) | planned |
| B1 | claims for `lWP` (R5) | planned |
| B2 | the examples and tests on the new rules; the reentrant queue client by claims | planned |
| C | documents, the gate | planned |

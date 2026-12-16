# Lantana without step-indexing

This document describes the port of Lantana from Iris-Lean's step-indexed model to a logic
without step-indexing, on the package `NoStepIndex` (`no-step-index/`). "Before" is the
step-indexed Lantana at commit `e26bde2`, "now" the port. It covers the logic and its models as
a Lantana user meets them (§1), the decisions (§2), the changes layer by layer (§3), the shape
of proofs at one world (§4), the statements of the examples (§5), what was not carried over
(§6), the decisions left to the owner (§7), some numbers (§8) and the two foundations in the
port, with their tests (§9).
Library paths `NoStepIndex/…` are relative to `no-step-index/`. The design of the port on the
package, the map of its parts to the package's and the status of each part are in
`docs/history/lantana/port-redesign.md`.

## 1. The logic and its models in one page

**The logic.** Lantana's logic is an interface (`Lantana/BaseLogic/Logic.lean`), and what needs
no model is stated over it. `PROP` is the type of propositions:

    GhostG PROP G        an affine separation logic with a basic update and ownership of the
                         first-order ghost state of the cameras G: ownG : GRes G → PROP, with the
                         laws of composition, validity, update, unit and persistence
    MaskG PROP Nm K      a registry of invariants (NoStepIndex.Registry PROP Nm K) whose names
                         have a local name, a positive; outside any list, every namespace has a
                         name that admits a given label
    LogicG PROP G Nm K   GhostG and MaskG, with pure facts under the basic update (BUpdPure) and
                         the persistence modality commuting with ∀ (BIPersistentlyForall)
    DecGS PROP K         the decoder of a development, dec : K → PROP
    Stored P c           the decoder reads the label c as P: dec c = P
    SoundG PROP          a pure fact proved, from the ownership of a valid ghost resource,
                         under a basic update that gives a decoder and then a masked update
                         over every name at it, is true (so at any decoder chosen first)

The proof mode applies. The later of the `BI` interface is used nowhere; in both models it is
`True`. Ghost-state classes are indexed by the ghost signature `G : GSig`, and `iOwn γ a` is
`ownG` of a singleton (`Lantana/BaseLogic/Ghost/Own.lean`), with Iris-Lean's lemma names.

**Updates.** The fancy update `|={E₁,E₂}=> P` is `DecGS.fupd` (`Lantana/BaseLogic/Mask/FUpd.lean`):

    def DecGS.fupd [D : DecGS PROP K] (E₁ E₂ : CoPset) (P : PROP) : PROP :=
      NoStepIndex.fupd NSet.univ D.dec (Mask.names PROP E₁) (Mask.names PROP E₂) P

World satisfaction ranges over every name, at the decoder of the development. Masks stay `CoPset`
and namespaces stay `Namespace`; a mask stands for the names whose local name it contains
(`Mask.names`). `BIFUpdate` has no instance: with `◇ P` equal to `True`, its law `except0` would
give `True ⊢ |={E₁,E₂}=> P`. Only `FUpd` is instantiated, for the notation. The laws are those of
`NoStepIndex.fupd`, under Iris-Lean's names with the proof-mode instances
(`Lantana/BaseLogic/FUpd.lean`). Pure facts are read under updates while the resources stay:
`bupd_pure` (`|==> ⌜φ⌝ ⊢ ⌜φ⌝`), `fupd_pure_keep` (`(R -∗ |={E}=> ⌜φ⌝) ∗ R ⊢ |={E}=> ⌜φ⌝ ∗ R`),
`fupd_pure_forall`, and the soundness `fupd_soundness_emp` (from `⊢ |={⊤}=> ⌜φ⌝`, `φ`, given
`SoundG PROP`), with its form `fupd_soundness_emp_dec_late` whose premise chooses the decoder
after a basic update.

**Invariants.** The content of an invariant is a label. `invL N c` is the handle of an invariant
of the namespace `N` with the label `c`, and `inv N P` is `invL N c` for the label that `P` is
stored under (`Lantana/BaseLogic/Mask/Invariants.lean`):

    def inv [DecGS PROP K] (N : Namespace) (P : PROP) {c : K} [Stored P c] : PROP := invL N c

A statement that stores a content asks for `Stored P c` and nothing else. Opening gives the body
itself: for `↑N ⊆ E`, `inv_acc` proves `⊢ inv N P ={E, E \ ↑N}=∗ P ∗ (P ={E \ ↑N, E}=∗ True)`,
and `inv_alloc` proves `⊢ P ={E}=∗ inv N P`. The handle records its label exactly. No rule turns
`inv N P` into `inv N Q` for `P ⊢ Q`, even under an update.

**The tower.** The first model is the tower of resource worlds of the package
(`Lantana/BaseLogic/Ranks/IProp.lean`). A world signature fixes the cameras, the ghost state at
the ranks and the labels, with a native label for every raw predicate and the registry of
invariants among the components of the ghost state; its ranks are the ordinals:

    structure WorldSig where
      G : Ghost.GSig.{u + 1}
      F : Type (u + 1) → Type (u + 1)
      [ucmra : ∀ X, UCMRA (F X)]
      U : Type (u + 1) → Type (u + 1)
      [nativeLabel : NativeLabel U]
      [invIn : InvIn F U]

    abbrev WorldSig.I (_GF : WorldSig.{u}) : Type (u + 1) := Ordinals.Ordinal.{u}

`IProp GF` is `NoStepIndex.IProp GF.I (GRes GF.G) GF.F`: upward-closed predicates on the valid
elements of the world, whose base is the ghost resource of the cameras `GF.G` and whose ghost
state at each rank `r` is `GF.F` over the carrier of `r`, the raw predicates on the world below
`r`. It is a model of the interface (`Lantana/BaseLogic/Ranks/Logic.lean`: `Tower.instGhostG`,
whose ownership is `ownBase`; `Tower.instLogicG`, whose names are pairs of a rank and a local
name; `Tower.instSoundG`).

**Ranks.** `Fits r P` says that `P` observes only the world below `r`. It is a property of `P`,
not part of its type. `HasRank P r` (with `r` an `outParam`) finds such a rank by instance
search through the connectives, `RankEq a b` lets an instance compute a rank and simplify a
maximum, and `RankLe a b` compares two ranks by instance search
(`NoStepIndex/Model/Tower/HasRank.lean`). `IPropAt GF r := {P : IProp GF // Fits r P}` is what a
statement of the tower quantifies over when a proposition of a rank is kept, because a
quantification over all of `IProp GF` fits at no rank.

**Labels and native storage.** The labels of rank `r` are those of the family `GF.U` over the
raw predicates of rank `r` (`GF.LabelAt r`, `Lantana/BaseLogic/Ranks/Names.lean`), among which
the native label of each, the representative of a proposition that fits at `r`. `InvGS GF`
(`Lantana/BaseLogic/Ranks/Mask/FUpd.lean`) is a stratified interpretation of the labels that
reads a native label as its lift (`ReadsNative`), and it gives the decoder (`InvGS.toDecGS`). A
content of rank `r` is stored under its own native label
(`Lantana/BaseLogic/Ranks/Mask/Invariants.lean`):

    instance Stored.native {P : IProp GF} {r : GF.I} [HasRank P r] :
        Stored P (⟨r, NativeLabel.encode (repr r P)⟩ : GF.Labels) :=
      ⟨ReadsNative.read_repr (D := G.interp) HasRank.fits⟩

So in the tower `inv N P` needs `[HasRank P r]` and nothing else. It is the tower's `invP`
(`inv_eq_invP`), and the handle has rank `Rank.succ r` (`HasRank.inv`); it does not fit at `r`
(`not_fits_inv`, and `floor_inv`: its floor at `r` is `False`). The registry is a field of the
world signature (`WorldSig.invIn`), so the handle depends on no interpretation. Saved
propositions are ghost state at a rank and agree exactly:
`savedProp D r γ P ∗ savedProp D r γ Q ⊢ ⌜P = Q⌝` (`savedProp_agree`,
`NoStepIndex/Model/Ghost/Saved.lean`).

**The floor.** `floor s P` (`NoStepIndex/Model/Tower/Floor.lean`) is the greatest proposition
below `P` that fits at `s` (`fits_floor`, `floor_elim`, `floor_intro`). A judgment that is stored
and does not mention its store is stored as its floor (§4). In the proof mode `floor s` is a
modality: `imodintro` introduces it when every hypothesis fits below `s` (`FitsBelow s P`, from
`HasRank P r` and `RankLe r s`), and `imod` eliminates it (`Lantana/BaseLogic/Ranks/Floor.lean`).

**The flat model.** `Lantana/BaseLogic/Flat.lean` makes the package's `Flat.FlatProp (GRes G) K`,
a ghost resource and one registry of invariants with labels `K`, a model of the interface at any
decoder (`Flat.instGhostG`, `Flat.instLogicG`, `Flat.instSoundG`). It has no rank.

**Levels.** The trace layer orders its evidence by a level (`Level`,
`Lantana/Prelude/Level.lean`): a well-founded linear order with a least element and successors,
which restricts no resource. The ranks of a tower are levels (`Level.ofRank`,
`Lantana/BaseLogic/Ranks/Level.lean`).

**The ranks of a world.** The ranks of every world are the ordinals, `Ordinals.Ordinal.{u}` at
`WorldSig.{u}`, which live in `Type (u + 1)` with the cameras, the ghost state and the labels.
The fuel camera lives in `Type 2`, so the closed worlds of the examples (`ExGF`, `ToyGF`) are
`WorldSig.{1}`, at the ranks `Ordinal.{1}`. At every world, a world that is a variable
included, a rank is written with numerals, `+` and `max` or with the operations of `Rank`
(`Rank.succ r` is `r + 1`, `Rank.succ_eq_add_one`); `RankValue a n` says that a rank is the
numeral `n`, `rank_decide` decides `≤`, `<` and `=` between finite ranks and between ranks above
a common one, and in guarantee inference `RankLe.offset` compares them
(`Lantana/BaseLogic/Ranks/OrdinalRank.lean`).

**Closed worlds.** The labels of a world `GF` are the family `GF.U`, with a native label for
every raw predicate (`NativeLabel`); its invariant state reads a native label as its lift
(`ReadsNative`). `WorldSig.withLabels G U` (`Lantana/BaseLogic/Ranks/ClosedWorld.lean`) is the
world of the cameras `G` whose labels are those of `U`, with the registry of invariants over them
as its ghost state at the ranks. `WorldSig.closed G` is the closed world with native labels only
(`NativeOnly`), with the interpretation `WorldSig.closed.invGS` that reads them as their lift;
`WorldSig.closedWith G N` is the closed world with the names `N` beside the native labels at
every rank (`WithNative`), a name written as an element of `N` by coercion and an
interpretation of the names extended to the labels by `WorldSig.closedWith.interp`. The labels
of rank `r`, the labels and the label `u` of rank `r` of any world are `GF.LabelAt r`,
`GF.Labels` and `GF.label r u` (`Lantana/BaseLogic/Ranks/Names.lean`).

The package is described in `no-step-index/README.md`. The trace layer's design is in
`docs/history/lantana/trace-without-step-indexing.md`.

| Step-indexed (`e26bde2`) | Now |
|---|---|
| `IProp GF`, `GF : BundledGFunctors` | `PROP` with `[LogicG PROP G Nm K]`; in the tower `IProp GF`, `GF : WorldSig` |
| `▷`, `◇`, `Timeless`, `Laterable` | removed; `▷ P` is `True`, unused |
| `Timeless P` instances | in the tower, `HasRank P Rank.zero` instances |
| later credits `£ₒ`, `£ₙ`, `alc`; `RUpd` | removed |
| `inv N P` for any `P`; opens to `▷ P` | `[Stored P c]`, in the tower from `[HasRank P r]`; opens to `P` |
| `inv_iff`, `inv_alter`, `inv_split`, … | none: the handle records its label |
| a specification stored in an invariant | its floor at the rank of the invariant; a claim if it mentions the invariant (§9) |
| `∃ P : IProp GF` where `P` is kept in an invariant | `∃ (P : PROP) (c : K) (_ : Stored P c)`; in the tower `∃ (s : GF.I) (P : IPropAt GF s)` |
| `ModelGS` holds the invariant state | `[DecGS PROP K] [ModelGS_gen Idx G]`; at a world `[InvGS GF] [ModelGS Idx GF]` |
| `lWP`, a least fixpoint; loops by `iloeb` | `lWP[J]⟨r, g⟩` (gpaco), `lWP` its gfp; `lwp_cofix`, `lwp_coind` |
| specifications of a library | also a call specification `J : lwp.CallSpec_gen` (at a world `lwp.CallSpec`), closed by its implementation |
| `mupd` by `bi_least_fixpoint` | `mupd` by `lfp` |
| `TrSpec` (two readings), `ₛ`, `.external` | `TrProp (EventCfg Expr State Event)`, `ₜ` |
| `record G n`, a guarded fixed point | `record s G n` at a level, by well-founded recursion on the level; registered |
| `P ⊨ₜ G` for any `P` | `P ⊨ₜ[s] G` at a level `s`; in the tower `P ⊨ₜ G` at the rank of `[HasRank P s]` |
| registry entries with saved readings | first-order `RegEntry Lv C` with a level; contents as labels |
| adequacy: `∃ c : Fuel`, `£ₒ c`, `∃ P : IProp GF` | `_at` forms: `∃ (s : Lv) (P : PROP)`; in the tower `∃ (s) (P : IPropAt GF s)` |

## 2. Decisions

The decisions are the port's, and each can be revisited (§7).

**D1 In place.** `Lantana/` is rewritten with its file layout and names, so a per-file diff
against `e26bde2` shows what the change of model did to each file. Layers were ported bottom-up
and the root imported only ported modules, so the default target always built. Rejected: a second
tree beside the step-indexed one, which would lose that comparison.

**D2 One package.** `NoStepIndex` is a library of the `lantana` package (a `[[lean_lib]]` with
`srcDir = "no-step-index"`). It is the package of `agent/no-step-index-theory` in module form:
Lantana's files are modules, a module cannot import a plain file, and
`scripts/no-step-index/modulize.py` puts the package in module form (`docs/history/lantana/port-redesign.md`,
§7). The manifest is unchanged, and the library imports nothing from `Lantana/`.

**D3 The logic as an interface.** Statements are over `PROP` with `[LogicG PROP G Nm K]` and,
where a fancy update or an invariant appears, the decoder `[DecGS PROP K]` (§1). Ghost-state
classes are indexed by the ghost signature `G : GSig` and named `X_gen` (D16). Ownership
(`iOwn`, `ElemG`) exists for discrete cameras under Iris-Lean's lemma names, so the ghost
libraries port by deleting `Timeless` and non-expansiveness. What needs the tower is stated at
`IProp GF` under a directory `Ranks/` (§9).

**D4 Masks and invariants.** Masks stay `CoPset`, and the content of `inv N P` is the label that
`P` is stored under; in the tower a content of rank `r` is stored under its own representative.
World satisfaction ranges over every name, so the rules that open invariants are Iris-Lean's
without the later. `BIFUpdate` is not instantiated (§1).

**D5 No later, no credits.** `▷`, `◇`, `£`, `alc`, `RUpd`, `Timeless`, `Laterable` and the credit
arguments of specifications are removed rather than kept as vacuous. `▷ P` is `True` here, and a
vacuous credit would add premises that carry nothing.

**D6 `lWP` is a greatest fixed point** of `lwp.pre`, while the model update `mupd` stays a least
one. Liveness never rested on `lWP` being least: it rests on the progress round of every step.
`lWP[J]⟨r, g⟩` is generalized parameterized coinduction (`gpaco`,
`NoStepIndex/ProgramLogic/Coinduction/GPaco.lean`) over a step against a call specification `J`
(D12), up to bind, weakening, model updates and custody of the state interpretation. `r` is
usable at once (`lwp_base`), `g` after a step (`lwp_step_intro`), and `lWP` is the case without
hypotheses at `J = ∅` (`lwp_unfold`). Every rule that concludes `lWP` holds at any `J` and any
`⟨r, g⟩`, with `lWP[J]⟨g, g⟩` after a step, so rules and tactics work unchanged inside a loop.
A loop is proved by coinduction, at the Lean level (`lwp_cofix`, `lwp_cofix_indexed`) or in the
proof mode (`lwp_coind`). Rejected:
- the hypothesis as a type-class parameter (definitions that store `lWP` would depend on it);
- a step token, or a hypothesis `□ (H -∗ H)` (not monotone);
- listing a loop's configurations for plain coinduction (it defeats the step tactics);
- a judgment with rules only for values, updates and bind (a pure step in a loop body needs
  every rule).

**D7 Trace specifications are trace properties.** Since `|==> ⌜φ⌝ ⊢ ⌜φ⌝`, a record concludes a
pure fact about the run and keeps its resources. The internal reading `Trace → IProp`, `TrIProp`,
saved readings and satisfiability go. With them goes the guarded recursion between records and
the one-step property, which becomes a well-founded recursion on levels (§3).

**D8 Scope and order.** Core, HeapLang and its examples came first, then the tests, the crash
registry, Budget and ToyMach.

**D9 No `TrSpec`.** A specification is a `TrProp (EventCfg Expr State Event)`. `TrSpec`,
`.external`, `Complete`, `Instant`, `cast` and the `ₛ` notations are deleted. Statements use the
`ₜ` notations and the atoms of `Lantana/Trace/StateAtom.lean`, and `⊑ₛ` is `⊆`. An abbreviation
`TrSpec` with `ₛ` notations over `TrProp` can be added back without touching a proof (Q6).

**D10 The decoder beside the model's ghost state.** `ModelGS_gen` does not contain the invariant
state, and updates and judgments take `[DecGS PROP K]`, the decoder of the development. In the
tower the decoder comes from `[InvGS GF]`, the interpretation of the labels; the
registry is the field `WorldSig.invIn`, so the handle `inv N P` depends on no interpretation.
Cost: the class in section headers, and `omit` lines where a theorem states no update (Q21). Not
taken: the interpretation as a field of `WorldSig`, which changes the closed-world construction
(Q21).

**D11 Stored code is a floor, or a claim.** A specification kept in an invariant of rank `r` that
does not mention that invariant is the floor at `r` of an ordinary judgment (§4). The floor fits
at `r` whatever the judgment opens or registers, so the judgment runs at the thread's decoder and
temporal layer, and the receiver uses it after `floor_elim`. A judgment kept in an invariant that
it may open cannot be a floor at the rank of the store (`floor_inv`); it is a claim of a family
`lwp.Claims`, whose meaning is fixed by a knowledge rather than by a rank (§9). Rejected:
judgments over a cut of the invariant state, which open only the invariants below a rank, need a
lift to the thread's state and a registry of their own.

**D12 A library is a call specification.** `lWP[J]⟨r, g⟩` is the judgment against a call
specification `J`, operations given by their specifications that a step may call (§4), and
`lWP⟨r, g⟩` is the case `J = ∅`. A library can state its operations as a call specification (the
ticket lock, the task queue); its clients are proved against it, and the library closes it by
its implementation (`lwp.CallSpec_gen.Implemented`, `lwp.CallSpec_gen.ImplementedBy`). The task
queue needs it: a task that puts its successor calls `putTask` through the specification,
without the queue's handle (Q29).

**D13 The guarantee at an explicit level.** `P ⊨ₜ[s] G` is the primitive, at a level `s` of a
level order `Lv`. In the tower the levels are the ranks, and `P ⊨ₜ G` is the guarantee at the
rank found for `P`. The rules at one level have no side condition, inference compares levels
only at the temporal formulas, and the adequacy theorems have forms that take the level (§4).

**D14 Temporal evidence is registered.** A record is kept in the registry state, as the
interpretation of an entry `.record s G` registered at the position of the record; the handle of
a registered formula and the body of an obligation invariant hold the index of that entry
(`regIdx`), which is first-order. The registry state is part of the interpretation of the
temporal layer, threaded beside the state interpretation, and is never the body of an
invariant, so no record and no guarantee needs a rank, and a level is not a rank
(`docs/history/lantana/port-redesign.md`, R4).

**D15 Two foundations, kept apart.** The port carries the package's two foundations,
stratification and consistent knowledge, as separate parts with the package's markers and rule,
checked by `scripts/check-foundations.py` (§9).

**D16 A user states and proves at one world.** The interface has five indices; a development
writes one world `GF : WorldSig` of the tower instead (§4; `docs/history/lantana/port-redesign.md`, R8 and §7).
The name of a class, a structure or an entry point of the library has one reading, its form at a
world (`HeapGS GF`, `lwp.Hyp Expr Val GF`, `lwp_adequacy_safety`); the general declaration over
the interface is `X_gen` (`HeapGS_gen`, `lwp.Hyp_gen`, `lwp_adequacy_safety_gen`), as Iris-Lean
names `InvGS_gen` and `InvGS`. A user never names the type of propositions: a proof finds it
from its goal, and a statement that nothing else fixes is ascribed at `IProp GF`. The ranks of
every world are the ordinals, so numerals, `+`, `max` and `rank_decide` work at a world that is a
variable. Cost: the ascriptions, and the limits of a form at a world being an abbreviation
(Q35).

**D17 The decoder is chosen after the ghost names.** Soundness (`SoundG`) and each adequacy
theorem have forms whose premise allocates by basic updates and then chooses the decoder
(`_dec_late`), so that a decoder defined from what is known about code, which mentions the ghost
names, can be chosen (§9; `docs/adequacy.md`, §5.1).

## 3. Layer by layer

**Init, Prelude, Temporal, Algebra.** These are unchanged, except that
`Lantana/Temporal/TracePropRules.lean` gains `always_iff`, `until_iff` and `until_next`,
`Lantana/Prelude/Level.lean` (levels) is new, and comments of `Lantana/Algebra/OCM.lean` and
`Lantana/Prelude/Ordinal.lean` change.

**BaseLogic.**
- New, common: `Lantana/BaseLogic/Logic.lean` (the interface, §1);
  `Lantana/BaseLogic/Mask/CoPset.lean`, `Lantana/BaseLogic/Mask/FUpd.lean` and
  `Lantana/BaseLogic/Mask/Invariants.lean` (masks, the fancy update `DecGS.fupd` and invariants
  over the registry of the interface); `Lantana/BaseLogic/Flat.lean` (the flat model).
- New, under `Lantana/BaseLogic/Ranks/`: `Lantana/BaseLogic/Ranks/IProp.lean` (`WorldSig`,
  `IProp`, `IPropAt`, `ElemG`, and the package's rank vocabulary and floor re-exported:
  `HasRank.fits_of_le`, `HasRank.of_eq`, `Rank.max_of_lt`, `RankLe`, `FitsBelow`, `floor`,
  `floor_intro`, …); `Lantana/BaseLogic/Ranks/Logic.lean` (the tower as a model);
  `Lantana/BaseLogic/Ranks/Mask/FUpd.lean` (`InvGS`); `Lantana/BaseLogic/Ranks/Mask/Invariants.lean`
  (`Stored.native`, `inv_eq_invP`, `floor_inv`, `not_fits_inv`, `HasRank.inv`);
  `Lantana/BaseLogic/Ranks/OrdinalRank.lean` (numerals, `+`, `max`, `RankValue` and
  `rank_decide` at the ranks of every world); `Lantana/BaseLogic/Ranks/Level.lean`;
  `Lantana/BaseLogic/Ranks/ClosedWorld.lean`; `Lantana/BaseLogic/Ranks/AtWorld.lean` (the classes
  of the base logic at a world, §4); and modules at the relative paths of common modules, with the
  `HasRank` instances of their assertions (`Lantana/BaseLogic/Ranks/Model/*.lean`,
  `Lantana/BaseLogic/Ranks/Ghost/Lib/*.lean`, …).
- Restated over `PROP`: `Lantana/BaseLogic/FUpd.lean` and `Lantana/BaseLogic/Invariants.lean`,
  which re-export the laws of `Lantana.Mask` (§1); `Lantana/BaseLogic/CInvariants.lean`, whose
  content `P ∨ own γ 1` is stored under a label; the ghost libraries and
  `Lantana/BaseLogic/Model/*.lean`, where `Timeless` instances become rank-zero instances in the
  modules under `Ranks/` and `mupd n P := lfp (mupdPre n) P`. Their classes over a ghost
  signature are named `X_gen` (`GhostVarG_gen G A`, `ModelGS_gen Idx G`).
- Gone: `LaterCredits.lean`, `LaterPersistent.lean`, `RUpd.lean`, `Satisfiable.lean`; `inv_iff`,
  `inv_alter`, `inv_combine`, `inv_split` (§1); `fupd_mask_frame_right_strong`.

**ProgramLogic.**
- Unchanged: `Lantana/ProgramLogic/Language.lean`, `Lantana/ProgramLogic/Configuration.lean`,
  `Lantana/ProgramLogic/Fairness.lean`.
- Restated over `PROP`:
  - `Notation.lean`: `Lwp` gains the call specification, the type of hypotheses, `noSpec` and
    `noHyp`; new notations `lWP[J]⟨r, g⟩ …`, `lWP[J] …`, `lWP⟨r, g⟩ …` and
    `l⟦J⟧⟨r, g⟩{{{ … }}}`, `l⟦J⟧{{{ … }}}`, `l⟨r, g⟩{{{ … }}}`.
  - `WeakestPre.lean` (D6): `lwp_ind`, `lwp_ind_strong`, `lwp_credit_later*` and `isExcept0Lwp`
    are gone; `lwp_unfold`, `lwp_unfold_at`, `lwp_step_intro`, `lwp_call`, `lwp_base`,
    `lwp_plain`, `lwp_hyp_mono`, `lwp_mono_iface`, `lwp_of_empty`, `lwp_cofix`,
    `lwp_cofix_indexed`, `lwp_coind`, `lwp_coind_gen`, `lwp_coind_gen_le`, `lwp_coind_le` and
    `lwp_coind_plain` are new. The class of a development is
    `LantanaGS_gen Expr State Event Val Lv PROP`.
  - `Lifting.lean`, `EctxLifting.lean`: step rules at `lWP[J]⟨r, g⟩`, with no credit argument.
  - `OblForest*.lean`, `OwnedActions.lean`; `Obl.inv N k P R` takes the label of its content
    `Obl.content k P R`.
  - `HistoryInterp.lean`: the history and the state interpretation, over `[GhostG PROP G]`.
  - `TemporalClass.lean`, `TemporalRegistry.lean`: first-order entries `RegEntry Lv C`
    (`.mark`, `.always s N G`, `.until s N k G₁ G₂`, `.record s G`) at a level, and the base
    `regBase q m`, a prefix of the registry owned in fractions; `RegGS_gen Expr State Event Lv G`
    and `TemporalGS_gen Expr State Event Lv G`.
- New:
  - `Coind.lean`: the tactic `lwp_coind as IH generalizing …` (`tac_lwp_coind`).
  - `CallSpec.lean`: call specifications `lwp.CallSpec_gen`, their order, union and `Sub`,
    specifications by triples (`lwp.CallSpec_gen.triples`) and families over tokens
    (`lwp.CallSpec_gen.family`), and the call of a specification (`lwp.CallSpec_gen.call`) (§4).
  - `Call.lean`: the rules of a call of a specification contained in `J` (`lwp_call_le`,
    `lwp_call_of_sub`, `lwp_call_triples`) (§4).
  - `Closing.lean`: closing a specification (`lwp_close_guarded`, `lwp_close_frame`,
    `lwp_close_union`, `lwp_close_family`, `lwp_close_triples`) and implemented specifications
    (`lwp.CallSpec_gen.Implemented`, `lwp.CallSpec_gen.ImplementedBy`) (§4).
  - `Lantana/ProgramLogic/Knowledge/Claims.lean`, `Lantana/ProgramLogic/Knowledge/Along.lean`,
    `Lantana/ProgramLogic/Combined/Claims.lean`, `Lantana/ProgramLogic/Combined/WorldClaims.lean`
    and `Lantana/ProgramLogic/Combined/Formula.lean`: claims about `lWP` (§9).
  - `Lantana/ProgramLogic/Ranks/`: the ranks of the history, the registry and the predicates of
    the obligation forest (`Obl.inv_hasRank`, …), `mupd_sep_homomorphism`, and the classes and
    structures at a world (`Lantana/ProgramLogic/Ranks/AtWorld.lean`: `LantanaGS`, `lwp.Hyp`,
    `lwp.CallSpec`, …).

These are the changed lines of the step rule `lwp_pure_step`
(`Lantana/ProgramLogic/Lifting.lean`):

    -theorem lwp_pure_step [Inhabited State] {ς : ThreadId → Expr → IProp GF} [PureExecSI ς i]
    +theorem lwp_pure_step [Inhabited State] {ς : ThreadId → Expr → PROP} [PureExecSI ς i]
    -    (n : Nat) (o : Fuel) (E' : CoPset) {φ : Prop} {e₂ : Expr}
    +    (n : Nat) (hn : 0 < n) (E' : CoPset) {φ : Prop} {e₂ : Expr}
    -          (thCarriers i G -∗ Wit.creds R -∗ alc iprop(£ₒ o ={E',E}=∗ |={E}=>m P)))) n
    -      iprop(ς i e₂ -∗ |={E}=>m lWP e₂ @ s; i; E {{ Φ }})
    -      ⊢ lWP e₁ @ s; i; E {{ Φ }} := by
    +          (thCarriers i G -∗ Wit.creds R -∗ |={E',E}=> |={E}=>m P))) n
    +      iprop(ς i e₂ -∗ |={E}=>m lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }})
    +      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by

**Trace.** `Lantana/Trace/StateAtom.lean` is unchanged. The common modules are stated over
`PROP` at a level order `Lv`; the forms with a stored content and its rank as the level are under
`Lantana/Trace/Ranks/`.
- `Guarantee.lean`: certificates are persistent propositions (`cert`) kept in the `bundle`. The
  record `record s G n` is defined by well-founded recursion on the level (`recordBody`,
  `record_eq`, `record_unfold`): a record at `s` is about a system that gives the records
  registered below `s` (`reads s Sys`). `P ⊨ₜ[s] G` (`guarAt`) concludes `record s G n`, and
  `TrProp.canonAt s Q` is taken at the level `s`. In `Lantana/Trace/Ranks/Guarantee.lean`,
  `P ⊨ₜ G` (`guar`) is the guarantee at the rank of `[HasRank P s]`, and `TrProp.canon Q` the
  canonical property at the rank found for `Q`.
- `GuaranteeRules.lean`: the rules at one level (`guarAt_sep`, `guarAt_or`, `guarAt_mono`, …),
  with no side condition, `guarAt_mono_rank` and `guarAt_packed`. In
  `Lantana/Trace/Ranks/GuaranteeRules.lean`, the rules at the rank found, with rank side
  conditions (`guar_mono (hst : s ≤ t)`, `guar_sep`, `guar_or`, `guar_mono_rank`), and
  `guar_packed` over `{P : IProp GF // Fits s P}`.
- `TemporalFormula.lean`: the registry state and the interpretation of its entries
  (`regEntryInterp`), the class `TemporalRegister` (a temporal layer that registers entries of
  every level), and the formulas at an explicit level, whose content is a label:
  `alwaysIGuarAt s N P G`, `untilIGuar s N k q P Q G₁ G₂`, `untilIDoneGuar s k Q G₂`. In
  `Lantana/Trace/Ranks/TemporalFormula.lean`, the short forms at the rank of the content and the
  ranks of the formulas:
  - `alwaysI N P`: `Rank.succ s`;
  - `untilI N k q P Q`: `Rank.succ (Rank.max r r')`;
  - `finallyI N k q Q`: `Rank.succ r'`;
  - `untilIDone k Q`: `r'`.
- `TemporalFormulaRun.lean`: the running system `sysOf`, which gives the registered records
  (`reads_sysOf`); the one-step property `sysStep_sysOf` by induction on levels; `always_run`;
  `until_run` by induction on the measure of the obligation. The guarantee of a formula at the
  level `t` needs its level below `t` (`guarAt_alwaysIGuarAt`; in the tower
  `guarAt_alwaysI_valid`, `Lantana/Trace/Ranks/TemporalFormulaRun.lean`).
- `TemporalFormulaRules.lean`: `untilIGuar_discharge_lc` becomes `untilIGuar_discharge_mupd`. The
  other rules that lost a credit premise keep their names. The rules of the short forms
  (`alwaysI_alloc`, `untilI_alloc`, `untilI_discharge`, …) are in
  `Lantana/Trace/Ranks/TemporalFormulaRules.lean`.
- `GuaranteeRec.lean`: guarantees of fixpoints of trace properties (`guarAt_gfp_coind`,
  `guarAt_gfp_canon`, `guarAt_lfp_rank`, `guarAt_lfp_fold`, and in the tower `guar_gfp_coind`,
  `guar_gfp_canon`, `guar_lfp_rank`, `guar_lfp_fold`; before: `guar_nu_*`, `guar_mu_*`).
- `CrashRegistry/`: `Spec_gen Expr State Event PROP Tag s` takes the level `s` of its promises and
  the labels of their contents (`labels`); `promisePers S k t P Q` takes `P Q : PROP` and keeps
  the content under a label of the group. In `Lantana/Trace/Ranks/CrashRegistry/`, a ranked
  group (`Spec_gen.Ranked`: its labels are those of rank at most `s`) has `promisePers` of rank
  `Rank.succ s`, and the rules take formulas of ranks at most `s` (`docs/crash-registry.md`).
  `opened`, `later_content_elim` and `later_content_intro` are gone.
- `Adequacy/`: `lwp_adequacy_temporal_at` and its siblings (`lwp_adequacy_safety_gen`,
  `lwp_adequacy_temporal_safety_at`, `lwp_adequacy_temporal_notStuck_at`), at a level order and
  any model of the interface with `SoundG PROP`; in `Lantana/Trace/Ranks/Adequacy/`, the forms
  for a resource of a rank (`lwp_adequacy_temporal`, shown below, `lwp_adequacy_temporal_safety`,
  `lwp_adequacy_temporal_notStuck`). Each has a form whose premise chooses the decoder after
  the ghost names are allocated (`_dec_late`, `docs/adequacy.md`, §5.1), and the safety theorems
  have forms at a world under the plain name (`lwp_adequacy_safety`,
  `Lantana/Trace/Ranks/AtWorld.lean`). `threadsRun_safety` is proved by
  induction on steps. The satisfiability lemmas `iPropSat.*` and `safetyIrisTrI*` are gone; the
  proof ends with `fupd_soundness_emp_dec_late`.

New: `GuaranteeInfer.lean`, inference at one level, in place of `trSpecOf` and `trOf`: the
classes `GuarOfAt s P G` (inference) and `IntoGuarAt s P G` (checking). The instances for the
connectives pass the level to the parts; those of the temporal formulas, in
`Lantana/Trace/Ranks/GuaranteeInfer.lean`, take `RankLe` side conditions, which instance search
decides at the ranks of every world. `Lantana/Trace/Knowledge/Record.lean`: the records are the
stratified knowledge of their body (`record_eq_knownStrat`). Gone: `TrIProp.lean`, `TrSpec.lean`,
`TrSpecModel.lean`, `TrSpecFixpoint.lean`, `UntilChain.lean` (§6).

`Lantana/Trace/Ranks/GuaranteeSaved.lean` is stated over the package's saved propositions, for a
world whose ghost state at the ranks holds them (`[GhostIn (GNamed (Over GF.U SavedF)) GF.F]`).
`savedGuar γ P G := savedProp InvGS.interp s γ P ∗ ⌜⊢ P ⊨ₜ G⌝` has rank `Rank.succ s` for `P` of
rank `s`; `savedGuar_alloc` is a fancy update; `savedGuar_agree` concludes `⌜P = Q⌝`.
`requestMapInv s γm G` takes the bound `s`: a request's formula is a proposition of rank at most
`s`, where before it was any proposition. The closed worlds of the examples have no saved
propositions, so the file is exercised at a world of its own in `LantanaTest/GuaranteeSaved.lean`
(§7, Q24).

Before, the record was `record G n := recordTrI G.internal n`, where `recordTrI` is the guarded
fixed point of `recordPre`. Its body concluded the internal reading `f ⟨n, τf⟩ : IProp GF` from
`sysStepPre tg Sys` and `bundlePre tg l n`, both of which mention the record. Now the record at a
level reads the records below it, which the registry holds (`Lantana/Trace/Guarantee.lean`):

    def readsWith (s : Lv)
        (R : ∀ s' : Lv, s' < s → TrProp (EventCfg Expr State Event) → Nat → PROP)
        (Sys : SysT Expr State PROP) : PROP :=
      iprop(□ ∀ (n : Nat) (σ : State) (tp : ThreadPool Expr) (j p : Nat) (s' : Lv)
          (hs : s' < s) (G : TrProp (EventCfg Expr State Event)),
        regIdx j p (.record s' G) -∗ Sys n σ tp -∗ Sys n σ tp ∗ R s' hs G p)

    def recordBody (s : Lv)
        (R : ∀ s' : Lv, s' < s → TrProp (EventCfg Expr State Event) → Nat → PROP)
        (G : TrProp (EventCfg Expr State Event)) (n : Nat) : PROP :=
      iprop(□ ∀ (Sys : SysT Expr State PROP)
          (l : List (Nat × RegEntry Lv (EventCfg Expr State Event)))
          (h : List (HistEntry Expr State Event)) (g : List MEvent) (v : Nat) (Ω Ω' : Obligations)
          (W : Witnesses) (FW : FairWitMap (Idx × FairWitness))
          (τf : Nat → EventCfg Expr State Event) (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat)
          (δ : Idx → Nat → Nat) (σ : State) (tp : ThreadPool Expr),
        sysStep s Sys -∗ readsWith s R Sys -∗
        ⌜OblStep γ n Ω Ω' ∧ FairRunAt τf sched γ δ h (n + 1) Ω' W FW⌝ -∗
        bundle s l n τf -∗
        historyInterp h (n + 1) σ tp ∗
          modelInterp g v Ω' W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗ Sys (n + 1) σ tp -∗
        |={⊤}=> ⌜G ⟨n, τf⟩⌝)

    def record : Lv → TrProp (EventCfg Expr State Event) → Nat → PROP :=
      WellFounded.fix (C := fun _ => TrProp (EventCfg Expr State Event) → Nat → PROP)
        Level.lt_wf recordBody

The registry state holds the interpretation of every entry (`regEntryInterp`,
`Lantana/Trace/TemporalFormula.lean`):

    def regEntryInterp : Nat → RegEntry Lv (EventCfg Expr State Event) → PROP
      | _, .mark => iprop(True)
      | _, .always s N G => iprop(∃ c : K, invL N c ∗ (DecGS.dec c ⊨ₜ[s] G))
      | _, .until s N k G₁ G₂ => iprop(∃ (P : PROP) (c : K)
          (_ : Stored (Obl.content k P (untilDischarged s k G₂)) c),
          Obl.inv N k P (untilDischarged s k G₂) ∗ (P ⊨ₜ[s] G₁))
      | p, .record s G => record s G p

The changed lines of `lwp_adequacy_temporal` (`Lantana/Trace/Ranks/Adequacy/Temporal.lean`):

    -    [EvContext Expr Ectx] [Crash Expr State Event Val] {GF : BundledGFunctors}
    -    {Idx : Type} [TemporalGpreS Idx Expr State Event GF] [Fairness.Assumptions Idx Expr State]
    -    (σ : State) (tp : ThreadPool Expr) (G : TrSpec Expr State Event GF)
    -    (R : TrProp (EventCfg Expr State Event)) (hGR : G.external ⊆ R)
    +    [EvContext Expr Ectx] [Crash Expr State Event Val] {GF : WorldSig} [InvGS GF]
    +    {Idx : Type} [TemporalGpreS_gen Idx Expr State Event GF.I GF.G]
    +    [Fairness.Assumptions Idx Expr State]
    +    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    +    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
         …
    -    (hwp : ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
    -      ∃ c : Fuel, ⊢@{IProp GF} |={⊤}=>
    -        ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
    +    (hwp : ∀ [ModelGS_gen Idx GF.G] [TemporalGS_gen Expr State Event GF.I GF.G],
    +      ⊢@{IProp GF} |={⊤}=>
    +        ∃ (SI : StateInterp_gen Expr State Event (IProp GF)) (forkPost : ThreadId → Val → IProp GF)
         …
    -          let _ : LantanaGS Expr State Event Val GF :=
    +          let _ : LantanaGS_gen Expr State Event Val GF.I (IProp GF) :=
         …
    -            (£ₒ c -∗
    -              ([∗list] j ∈ List.range tp.length,
    +            (([∗list] j ∈ List.range tp.length,
         …
    -              |={⊤}=>m ∃ P : IProp GF, (P ⊨ₜ G) ∗ P ∗
    -                (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) :
    +              |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
    +                (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) :

The interpretation is the theorem's own. The proposition handed to the guarantee carries its
rank, so that the guarantee is at that rank. `lwp_adequacy_temporal_at`
(`Lantana/Trace/Adequacy/Temporal.lean`) is the form at any model of the interface, with
`[LogicG PROP GS Nm K] [DecGS PROP K] [SoundG PROP]` and a level order `Lv`; its premise takes
the level: `∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] G) ∗ P ∗ …`.

**Budget.Core.** `Layer`, `Measure`, `Depth` and `Cost` are unchanged. `Fund.lean` and `Gas.lean`
are stated over `PROP`, and `Lantana/Budget/Core/Ranks/Fund.lean` and
`Lantana/Budget/Core/Ranks/Gas.lean` give rank-zero instances in place of `Timeless`:
`fund_hasRank`, `unit_hasRank`, `paid_hasRank`, `seed_hasRank`, `gas_hasRank`, `clock_hasRank`.

**HeapLang, Budget.HeapLang.**
- Unchanged: `Syntax`, `Notation`, `Semantics`, `Instances`, `Fairness` and `Budget/HeapLang/Size`.
- `PrimitiveLaws.lean` states `l⟨r, g⟩{{{ … }}}` triples over `PROP` with `stepPost i G R`, which
  has no credit argument; the ghost state is `HeapGS_gen Lv G`, which extends
  `TemporalGS_gen Exp State Empty Lv G` and `HeapStateGS_gen G`. The ranks of `threadExpr` and
  of the state interpretation are in `Lantana/HeapLang/Ranks/PrimitiveLaws.lean`.
- In `ProofMode.lean`, `lwp_step` loses its `with H : c` clause.
- `TemporalLaws.lean` gives the heap assertions as state facts over `PROP`.
- The budget tactics (`gas_step`, `gas_pures`, `gas_fuel`, `gas_unit`) follow the same changes.
- The examples are stated at one world, at `IProp GF` with `[InvGS GF] [ModelGS Idx GF]
  [HeapGS GF]` (§4); their statements are in §5.

**ToyMach, Budget.ToyMach.** `Lang`, `Prog`, `Step`, `Shape`, `Spec`, `SpecBytes`, `Runs` and
`BytesLive` are unchanged. The language's other modules, its rules and the readings of the
system's formulas (`Lantana/ToyMach/Readings.lean`) are stated over the interface, as HeapLang's.
The weakest preconditions take the coinduction hypotheses last:
`wpHartAt γs g h i c B m (rh gh : lwp.Hyp_gen Expr Val PROP := ⊥)`, and likewise `wpHart`,
`wpDevAt`, `wpDev` and `wpPower`. Loops use `wpHart_coind`, `wpDev_coind`, `wpHartAt_coind`,
`wpDevAt_coind` and `wpPower_coind`, built on `lwp_coind_gen_le`. The verified system is a
development at one world, as an example is, in `Lantana/ToyMach/Ranks/`: the eras' crash
registries, the invariants, the harts, the device and the power thread, at `IProp GF` with their
contents stored natively, the closed world `ToyGF := WorldSig.closed toyG` and the theorems.
`docs/toymach.md` describes the ported development. Budget.ToyMach follows ToyMach file by
file: its rules over the interface (`Lantana/Budget/ToyMach/Rules.lean`), its system at one
world (`Lantana/Budget/ToyMach/Ranks/`).

**Tests.**
- New: `Cameras`, `ClosedWorld`, `Coind`, `Interface`, `Ranks`, `TraceCore`, `TraceRules`,
  `TraceRun`, `HeapLang/FlagInterface`, `HeapLang/Loops`, `HeapLang/TaskQueueUse`, and the tests
  of the foundations under `LantanaTest/Foundations/` (§9). `lake test` builds every file under
  `LantanaTest/`.
- Gone: `Credits`.
- Reduced and renamed: `TrSpec` is `TrProp` (existentials of trace properties) and `TrSpecModel`
  is `ModelAlloc` (the allocation of the model at a closed world).
- New with the ported files: `GuaranteeSaved`.
- Restated: `GuaranteeInfer`; the test languages `Events`, `Crash` and `CrashGroup`, with
  unchanged end-to-end statements (§5).

## 4. What a proof looks like now

**One world.** The library is stated over the interface (§9); a development is stated and
proved at one world `GF : WorldSig` of the tower (`docs/history/lantana/port-redesign.md`, §7, and the README,
"Writing a development at one world"). The name of a class of the library has one reading, its
form at a world, an abbreviation in a module `AtWorld.lean` of a directory `Ranks/`; the general
class over the interface is named `X_gen` (`HeapGS GF := HeapGS_gen GF.I GF.G`,
`ModelGS Idx GF := ModelGS_gen Idx GF.G`). So a section of
`Lantana/HeapLang/Examples/Handoff.lean` reads

    variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
      [HandoffG GF] [FairChoices Idx] (rt : GF.I)

with the example's cameras a class at a world:

    class HandoffG (GF : WorldSig) where
      [ghostVar : GhostVarG GF OblId]

The closing theorems are at the closed world of a set of cameras, `WorldSig.closed G`, or of
cameras and names, `WorldSig.closedWith G N` (a development with claims, below); the
examples' is `ExFairGF Idx := WorldSig.closed (exG Idx)` (`Lantana/HeapLang/Examples/World.lean`,
with the cameras `exG` in `Lantana/HeapLang/Examples/Cameras.lean`), and a closing theorem names
it when it applies adequacy, as `Coin.adequacy` does:

    refine lwp_adequacy_temporal (GF := ExFairGF Unit) σ0 tp0 gClient rClient

The structures and the entry points are named the same way: the safety theorems and soundness
at a world take the plain names (`lwp_adequacy_safety (GF := ExGF)`, `fupd_soundness_emp GF`),
and their general forms are `lwp_adequacy_safety_gen` and `fupd_soundness_emp_gen`. A user never
names the type of propositions: a lemma of the library applied in a proof finds it from the goal
(`imod ghost_var_alloc g`, `Handoff.isHandoff_initialize`), and a statement that nothing else
fixes is ascribed at `IProp GF`, `(threadExpr 0 [] hl(v(&writer) #()) : IProp GF)` (`Coin.pre`)
or `⊢@{IProp GF}`. A projection of a class is reached from an instance (`H.toHeapStateGS`), and a
class of a user that extends a class of the library names the parent
(`extends toTemporalGS : TemporalGS Exp St Empty GF`, `LantanaTest/Crash/Lang.lean`).
`scripts/check-surface.py` checks the files a user writes.

**Ranks.** In the tower, a predicate that is stored, put in a temporal formula or guaranteed at
its rank gets a rank instance, usually found by unfolding its definition
(`Lantana/HeapLang/Examples/Flag.lean`):

    instance flagInv_hasRank (l : Loc) (k : OblId) :
        HasRank (flagInv (GF := GF) l k) (Rank.succ Rank.zero) := by
      unfold flagInv; infer_instance

The rank gives the label: `Stored.native` stores the predicate under its representative, so
`inv N (flagInv l k)` needs no other argument. A maximum of finite ranks is computed by instance
search, at a world that is a variable as well: `mainRes_hasRank`
(`Lantana/HeapLang/Examples/FlagFork.lean`) ends with `exact inferInstance`.

The ranks of every world are the ordinals, and a numeral is neither `Rank.zero` nor
`Rank.succ _` for instance search. The number of a finite rank built from numerals, `Rank.zero`,
`Rank.succ`, `+`, `max` and `Rank.max` is computed by instance search
(`Lantana/BaseLogic/Ranks/OrdinalRank.lean`):

    class RankValue (a : Ordinal.{u}) (n : outParam Nat) : Prop where
      eq : a = Ordinal.ofNat n

`RankEq.max_numeral` turns a maximum of finite ranks into a numeral, `rank_decide` decides `≤`,
`<` and `=` between finite ranks and between ranks above a common one (`r < r + 1`), and
`RankLe.offset` gives the `RankLe` side conditions of guarantee inference
(`LantanaTest/Ranks.lean` tests them at a world that is a variable).

**Loops.** `lwp_coind as IH generalizing …` replaces `iloeb`. After a step the goal is at
`⟨g', g'⟩`, where the hypothesis is usable at once, so `IH` closes it without a credit
(`loop_spec`, `Lantana/HeapLang/Examples/NonstrictMove.lean`):

    -  iloeb as IH generalizing %r
    +  lwp_coind as IH generalizing %r
    -  lwp_step HT HG HF with Hc : 1
    +  lwp_step HT HG HF
       lwp_expr_simp
    -  iapply lwp_credit_later $$ Hc
    -  inext
    -  iapply IH $$ HT HK HG Fr'
    +  iapply IH $$ %r' HT HK HG Fr'

A loop over a family of configurations is proved at the Lean level by `lwp_cofix_indexed`, at
every call specification, whose hypothesis on the new `g'` is an entailment.

**Opening an invariant** gives its body, so the credits that stripped the later go, along with
the steps that split them (`Flag.set_spec`, `Lantana/HeapLang/Examples/Flag.lean`):

    -  lwp_step HT HG HF with Hlc : lc +ₕ 1 +ₕ 1
    -  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc2⟩
    -  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc1⟩
    +  lwp_step HT HG HF
       imod Hacc with ⟨Hinv, Hclose⟩
    -  iapply lwp_credit_later $$ Hc1
    -  inext
       unfold flagInv flagTk

**Guarantees at a level.** `P ⊨ₜ[s] G` (`Lantana/Trace/Guarantee.lean`) gives, from `P`, the
history and the model, the record of `G` at the level `s`. The rules at one level have no side
condition (`guarAt_sep`, `guarAt_or`, …). A comparison of levels appears where a temporal formula
holds a content registered at a lower level (`Lantana/Trace/TemporalFormulaRun.lean`), and in
the tower at the rank of the content (`Lantana/Trace/Ranks/TemporalFormulaRun.lean`):

    theorem guarAt_alwaysIGuarAt {G : TrProp (EventCfg Expr State Event)} (hst : s < t) :
        ⊢ alwaysIGuarAt (Expr := Expr) (State := State) s N P G ⊨ₜ[t] □ₜ G

    theorem guarAt_alwaysI_valid {G : TrProp (EventCfg Expr State Event)} (hst : s < t)
        (hG : ⊢ P ⊨ₜ[s] G) : ⊢ alwaysI (Expr := Expr) (State := State) N P ⊨ₜ[t] □ₜ G

Inference is at one level too (`Lantana/Trace/GuaranteeInfer.lean`): `GuarOfAt s P G` infers `G`
from the shape of `P`, and `IntoGuarAt s P G` checks a given `G`. The instances for the
connectives pass `s` to the parts unchanged, and those of the temporal formulas
(`Lantana/Trace/Ranks/GuaranteeInfer.lean`) compare the rank of their content with `s`
(`RankLe`). An example proves the guarantee of its initial resources by `IntoGuarAt.into_guar`
(`FlagFork.guar_mainRes`); the instance of a definition at the ranks above its own comes from
`GuarOfAt.mono_rank` or `IntoGuarAt.mono_rank`.

**Adequacy corollaries.** The premise binds no fuel, and the proposition handed over is packed
with its rank (`FlagFork.main_adequacy`):

    -  refine ⟨2, ?_⟩
    -  iintro Hc HG -
    +  iintro HG -
    -  iexists mainRes 0 μ
    +  iexists _, ⟨mainRes 0 μ, HasRank.fits⟩

**Storing code: the floor.** A specification kept in an invariant of rank `r` is the floor at `r`
of an ordinary judgment. A task of `Lantana/HeapLang/Examples/Handoff.lean` is the judgment `lWP`
of `f a` with a fixed postcondition (`taskAt ℓt μ f a K`), and the cell stores its floor at the
task rank `rt`:

    def isTask (ℓ : Layer) (f a : Val) (K : OblIds) : IProp GF :=
      iprop(∃ ℓt : Layer, ⌜ℓt < ℓ⌝ ∧ ∃ μ : Measure, floor rt (taskAt ℓt μ f a K))

The floor fits at `rt` whatever the judgment opens or registers, and the task's private resources
are inside it. The client proves it by `imodintro`, which leaves the judgment as the goal when
every hypothesis has a rank at most `rt` (`HandoffClient.isTask_set`, whose context holds the
flag's token, `oblKids k ∅` and the flag's handle). The receiver eliminates the floor with `imod`
and runs the judgment with `lwp_plain` and `lwp_wand`. The task of `HandoffFlagStableClient`,
`FlagStable.set`, registers `alwaysI valueN (x ↦ 1)`, at the thread's temporal layer like any
other code. A task cannot hold the handle of the invariant that stores it: the handle has rank
`Rank.succ rt` and does not fit at `rt` (`not_fits_inv`). Code that holds the handle of its
store is a claim (§9).

**Claims at a world.** A development whose stored code holds the handle of its store declares
the claims of its world once (`lwp.WorldClaims`, `docs/program-logic.md`, §2.5) and states and
proves at that world. The reentrant callback on the tower
(`LantanaTest/Foundations/CallbackTower.lean`) takes the closed world whose names are the cells,
stores a cell under the least rank, declares the calls of tasks as the claims of the world at
its successor, and installs the decoder at what is known as the one invariant state of the
world:

    abbrev cbW : WorldSig.{1} := WorldSig.closedWith (exG Empty) Loc

    abbrev lab (l : Loc) : cbW.Labels := cbW.label Rank.zero l

    def cbClaims : lwp.WorldClaims Exp Val cbW Call (Rank.succ Rank.zero) where
      body G := WorldSig.closedWith.interp fun _ l => cell G l
      claims := tasks
      fits_body _ hG _ u hr := WorldSig.closedWith.fits_interp (fun l => (fits_cell hG l).mono hr) u

    instance invGS : InvGS cbW := cbClaims.invGS .NotStuck ∅

What is left to the client is the world, the bodies and their fit, and the proofs of validity:
the calls are known from the handle of a cell by `cbClaims.known_coind` (`task_knownAt`), and
the program runs at the invariant state of the world (`main_lwp`). The closing theorems apply
the forms at a world whose premise chooses the invariant state after basic updates, for safety
(`Lantana/Trace/Ranks/AtWorld.lean`) and for the liveness of the main thread
(`Lantana/Trace/Ranks/Adequacy/Temporal.lean`):

    refine lwp_adequacy_safety_dec_late (GF := cbW) σ0 [main k] 0 _ τ hbeh hfair
      (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit (by simp) ?_
    refine lwp_adequacy_temporal_dec_late (GF := cbW) σ0 [main k] (returnsUnit 0) _ (fun _ h => h)
      τ hbeh hfair (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit ?_

and each proof allocates the heap's ghost names (`imod heapState_init σ0 [main k]`), then gives
the instance by `iexists inferInstance`. For a world given as a variable, a statement takes the
invariant state of its claims `W` by `letI := W.invGS s ∅` (`tower_loop_lwp`,
`LantanaTest/Foundations/ClaimsTower.lean`).

**A library as a call specification.** A call specification `J : lwp.CallSpec_gen Expr Val PROP`
gives the operations that a thread may call without running them: `J.spec W i E e Q` is a call of
`e` by thread `i` at the mask `E`, whose callbacks are judgments of the family `W`
(`lwp.Hyp_gen Expr Val PROP`, functions of `(i, E, e, Φ)`; at a world, `lwp.CallSpec Expr Val GF`
and `lwp.Hyp Expr Val GF`), with the continuation `Q` (`Lantana/ProgramLogic/CallSpec.lean`). A
step of `lWP[J]` is a step of the program or a call of `J` (`lwp_call`), and `lWP⟨r, g⟩` is the
case `J = ∅`. `lwp.client s J`, the plain `lWP[J]` as a family, is client code against `J`; a
client is proved with the rules and tactics of `lWP`, which hold at every `J`. An operation given
by a triple is `lwp.CallSpec_gen.triples pre call M post`: the arguments, the call, the masks, a
precondition `pre W a i` that may read the family `W`, and a postcondition. `lwp_call_triples`
is the rule of a call at any `J` that contains it (`lwp.CallSpec_gen.Sub`, by instance search;
`Lantana/ProgramLogic/Call.lean`). A library closes its specification `C` by its implementation
(`Lantana/ProgramLogic/Closing.lean`): `C.Implemented s` says that client code against `C ∪ J`
is client code against `J` for every `J`, built from plain triples (`Implemented.triples`) and
unions, and `C.ImplementedBy s R` says the same with a persistent handle `R X` of the
implementation at a family `X` that contains the client code. `Implemented.close_empty` and
`ImplementedBy.close_empty` give the plain `lWP`.

The task queue stores a task as the floor at `r` of its judgment in a family `X`
(`Task.isTask r X ℓ f a K`, `Lantana/HeapLang/Examples/Task.lean`), and its specifications hold
for every `X`. Its tasks are client code against the specification of its own `putTask`
(`putSpec r ql ℓ`, whose precondition is that of `putTask_spec` without the queue's handle;
`taskQ r ql ℓ`). The queue implements it with its handle at the family of its tasks
(`putSpec_implementedBy`), so with the handle client code against it is a plain `lWP`
(`Lantana/HeapLang/Examples/TaskQueue.lean`):

    theorem putSpec_close (ql : Val) (γ : QueueName) (ℓ : Layer) {i : ThreadId} {E : CoPset}
        {e : Exp} {Φ : Val → IProp GF} :
        isTaskQueue r ql γ ℓ ∗ lWP[putSpec r ql ℓ] e @ i; E {{ Φ }} ⊢ lWP e @ i; E {{ Φ }}

A task that puts its successor into the queue that stores it calls `putTask` through the
specification (`putSpec_call`), so its judgment does not hold the queue's handle. The reentrant
task of `TaskQueueClient` is client code at every argument, against every `J` that contains
`putSpec`, by coinduction (`decrReentrant_putSpec`, by `lwp_cofix_indexed`), which replaces the
Löb induction of the original. The ticket lock is also a call specification
(`Lantana/HeapLang/Examples/TicketLock2Iface.lean`), which it implements
(`lockSpec_implemented`), with a client and a contended client proved against it and closed
(`Lantana/HeapLang/Examples/TicketLock2IfaceClient.lean`,
`Lantana/HeapLang/Examples/TicketLock2IfaceContended.lean`).

**Workarounds.**
- A guarantee inferred for a large proposition can exceed the default size of an answer of
  instance search (128 nodes; a `finallyI` leaf costs about 40). The proof then infers a named
  part first, as a local instance (`have : IntoGuarAt s (flagAndQueue (GF := GF)) G :=
  inferInstance` in `TaskQueueClient.guar_mainRes`, with the rank and the formula written out),
  and the final search uses it as a leaf.
- When a hypothesis is specialised, its instance arguments are passed by hand as
  `%_ %inferInstance` (§7).

## 5. Statements of the examples

The end-to-end theorems are statements about traces, so the change of model shows in them only
through their hypotheses. "Same" means the same text as at `e26bde2`; the proofs changed.

| Example or language | End-to-end theorems | Plain | Budget |
|---|---|---|---|
| `CertDischarge` | `adequacy`, `safety_adequacy`, `liveness_safety` | same | same |
| `Coin` | `adequacy` | same | same |
| `FlagClient` | `adequacy`, `safety_of`, `safety_adequacy`, `liveness_safety` | same | same |
| `FlagFork` | `main_adequacy`, `main_safety_adequacy`, `main_liveness_safety` | same | same |
| `FlagStableClient` | five `flagClient_*` theorems | same | same |
| `HandoffClient` | `adequacy`, `safety_adequacy`, `liveness_safety` | same | same |
| `TicketLock2Client` | three `ticketLockClient_*` theorems | same | same |
| `TicketLock2IfaceClient` | three `ticketLockClient_*` theorems | `TicketLock2Client`'s | `TicketLock2Client`'s |
| `TicketLock2IfaceContended` | three `contendedClient_*` theorems | new | the plain ones |
| `NonstrictMove` | `unsound`, `absurd` | same | none |
| `Paradox` | `loop_paradox`, `no_lc_absurd` | gone (§6) | none |
| `HandoffFlagStableClient` | four `handoffClient_*` theorems | same | same |
| `TaskQueueClient` | `adequacy`, `safety_adequacy`, `liveness_safety` | same | same |
| `TaskQueueFlagStableClient` | four `taskQueueClient_*` theorems | same | same |
| test language `Events` | `adequacy` | same | none |
| test language `Crash` | `adequacy`, `revive_adequacy` | same | none |
| test language `CrashGroup` | `adequacy` | same | none |
| ToyMach | `toy_theorem`, `toy_theorem_of_strongFair`, `toy_corollary` | same | same |

The `flagClient_*` theorems are `flagClient_adequacy`, `flagClient_flag_stays`,
`flagClient_safety_of`, `flagClient_safety_adequacy` and `flagClient_liveness_safety`. The
`ticketLockClient_*` theorems are `ticketLockClient_adequacy`, `ticketLockClient_safety_adequacy`
and `ticketLockClient_liveness_safety`; the clients against the lock's call specification
state them, and `main_spec` and
`main_pre`, as `TicketLock2Client` does, checked by `rfl` at the end of each file. The
`contendedClient_*` theorems are `contendedClient_adequacy`, `contendedClient_safety_adequacy`
and `contendedClient_liveness_safety`. `Nondet`, `ExtendedInt`, `TicketLock`, `TicketLockMono`,
`TicketLock2`, `TicketLock2Iface`, `Queue`, `Handoff`, `Task`, `TaskQueue`, `Flag` and
`FlagStable` are libraries without an end-to-end theorem.

The `handoffClient_*` theorems are `handoffClient_adequacy`, `handoffClient_flag_stays`,
`handoffClient_safety_adequacy` and `handoffClient_liveness_safety`. The task of
`HandoffFlagStableClient`, `FlagStable.set`, registers a formula (§4); its task rank is three,
the rank of the stable flag's `isFlag`.

The `taskQueueClient_*` theorems are `taskQueueClient_adequacy`, `taskQueueClient_flag_stays`,
`taskQueueClient_safety_adequacy` and `taskQueueClient_liveness_safety`. The reentrant task
`decrReentrant` of the two clients is client code against its queue by coinduction (§4), at
rank two, the rank of `isFlag`, and at rank three over the stable flag. The specifications
`decrReentrant_spec` and `main_spec` differ from `e26bde2` only by the credit and by the rank
argument of `isTaskQueue`.

What a user of the specifications notices, and why:

1. No credits (D5). The binders `(lc : Fuel)` and the conjuncts `£ₒ lc` are gone
   (`Coin.waitZero_spec`, `Flag.set_spec`, `TaskQueue.putTask_spec`, …). `stepPost i G R` has no
   credit argument, and `lwp_pure_step` asks for `0 < n`.
2. Ranks on resources, so that they can be stored in the tower. `flagInv` and `flagTk` have rank
   `Rank.succ Rank.zero`, and `isFlag` has rank `Rank.succ (Rank.succ Rank.zero)`. The ranks of
   formulas are listed in §3.
3. Propositions handed to a guarantee in the tower are quantified at a rank. The adequacy
   premises and the `init` lemmas of the test languages conclude
   `∃ (s : GF.I) (P : IPropAt GF s)`, and the premises of the forms at an explicit level
   `∃ (s : Lv) (P : PROP)` with `P ⊨ₜ[s] G`. `CrashRegistry.promise_create` takes
   `[HasRank P r] [HasRank Q r'] (hr : r ≤ s) (hr' : r' ≤ s)`.
4. The rank of what a library stores is a parameter, and stored tasks change form:
   - `Handoff.isHandoff rt` has rank `Rank.succ rt`. Its stored task is the floor at `rt` of a
     judgment with a fixed postcondition, where it was a resource `P` and a Texan triple from `P`.
   - `TaskQueue.isTaskQueue r ql γ ℓ` has rank `Rank.succ (Rank.succ r)`. It is
     `isTaskQueueOf r (taskQ r ql ℓ) ql γ ℓ`, the queue whose tasks are client code against the
     specification of its `putTask`. `putTask_spec`, `runTask_spec`, `worker_spec` and `init_spec` hold for every
     family `X` of tasks (`isTask r X ℓ f a B`, `isTaskQueueOf r X ql γ ℓ`), and those that run a
     task ask that `X` runs with the queue's handle (`Runs r X ql γ ℓ`).
   - `HandoffClient.taskRank GF` and `TaskQueueClient.taskRank GF` are
     `Rank.succ (Rank.succ Rank.zero)`, the rank of `isFlag`, and the task ranks of the two
     variants over the stable flag are one more.
   - `Queue.isQueue` takes `[∀ v B, HasRank (φ v B) s]` and has rank `Rank.succ (Rank.succ s)`,
     and the element predicate of `Queue.init_spec` may depend on the queue:
     `φ : Val → Val → OblIds → IProp GF`, with `isQueueInit ql γ (φ ql)` in the postcondition.
5. Section headers read `[InvGS GF] [ModelGS Idx GF] [HeapGS GF] …` at one world, with the
   classes at a world (§4), and `[LogicG PROP G Nm K] [DecGS PROP K] [ModelGS_gen Idx G] …`
   over the interface (D10). A statement whose arguments do not determine the type of
   propositions ascribes it: `PureExecSI (fun i e => (threadExpr i C e : IProp GF)) i`
   (`LantanaTest/HeapLang/Laws.lean`); no user file names it.
6. Specifications are `TrProp`: `.external ⊆` becomes `⊆`, and `□ₛ` becomes `□ₜ`.
7. ToyMach's language and rules are stated over the interface, and its verified system at one
   world (`docs/toymach.md`):
   - The weakest preconditions take `(rh gh : lwp.Hyp_gen Expr Val PROP := ⊥)`.
   - `wpHartAt_discharge` and `wpHartAt_halt_discharge` take a discharging resource of the least
     rank with its guarantee at that rank, `[HasRank R Rank.zero]` and
     `hR : ⊢ R ⊨ₜ (eraSpec (GF := GF) g).goal t`; the era's registry stores its contents
     natively.
   - `toy_start` concludes `∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ □ₜ toySpec) ∗ P.1 ∗ …`.
   - `toy_adequacy_at` (`Lantana/ToyMach/Ranks/World.lean`) loses `(c : Fuel)` and `£ₒ c`, and
     takes `G : TrProp …` with `hGR : G ⊆ R`.
8. In `CrashGroup`, worker 1's promise `mid 1` holds `True` where it held a later credit `£ₙ 1`,
   and the workers' resources `L` ask for `[HasRank L Rank.zero]`.

## 6. What was not carried over and why

**`Paradox.lean`, the two-loop refutation.** Before, the file refuted a rule for a pure step that
pays no fuel and gives no later credit, yet yields witness credits (`LwpNoLc`). Thread 0 iterated
the rule by Löb induction. It stripped the later of the Löb hypothesis with credits that thread 1,
which pays for its steps, left in an invariant.

Here a coinduction hypothesis is usable only after a step of `lwp.pre`. The assumed rule, stated
literally, continues with a plain `lWP`, so it cannot be iterated. Thread 0's loop
(`px_loop1_spec`, `px_loop_pre`) fails exactly where the credits were spent, and nothing that
thread 1 can hand over plays their role. The rule restated in the form of this model's step laws
(`lWP⟨g, g⟩` after the step) is refuted by one thread and a short coinduction, without witness
credits. That is a weaker theorem about a stronger hypothesis.

Kept: the class `LwpNoLc`, thread 1's loop `px_loop2_spec`, `pxInv`, `px_init`, `mainRes` with
`guar_mainRes`, and the fair run `loopRun_fairScheduling`. Gone: thread 0's loop, `loop_paradox`
and `no_lc_absurd` (Q22).

**`GuaranteeRec`: `nest` and `renew`.** `nest N Q G` was an invariant holding `Q` and itself, and
`renew N Q G` an until whose right formula holds the next link. Both were guarded fixed points.
In the tower an invariant's content has a rank below its handle, so a formula that contains
itself has no rank. Gone: `nest`, `renew`, `nestBody`, `nestTrSpec`, `nestPre`, `renewTrSpec`,
`renewPre` and their lemmas. Kept, as facts about traces: `TrProp.gfp_renewBody_subset` and
`TrProp.eventually_subset_gfp_renewBody`.

**`TrSpecFixpoint.lean`** goes with `TrSpec` (D9). Fixpoints of trace properties are `TrProp.gfp`
and `TrProp.lfp` (`Lantana/Temporal/Trace.lean`), with the rules of
`Lantana/Trace/GuaranteeRec.lean`.

**`UntilChain.lean`.** Its chained until recursed over all smaller fuels, so it has no rank, and
nothing used it.

**Except-0 state facts.** `StateFactExcept0`, `StateEventsFactExcept0`, their instances, and the
rules `guar_state_except0` and `guar_stateEvents_except0` are deleted: they are unsound when
`◇ P` is `True`. `StateFact` and `StateEventsFact` stay.

**Internal-reading examples.** `naive_imp_rule_unsound` and `trSpec_imp_true_false_empty` were
about the in-logic reading of an implication of specifications, which no longer exists.
`example_higher_order` is kept, restated over `P : IPropAt GF s`
(`Lantana/Trace/Ranks/GuaranteeInfer.lean`).

**Other.**
- `inv_iff`, `inv_alter`, `inv_combine`, `inv_split` (§1).
- `fupd_mask_frame_right_strong` (§3).
- `lwp_ind`, `lwp_ind_strong` and the credit rules of `lWP`.
- `iPropSat.*` and `safetyIrisTrI*`.
- `opened`, `later_content_elim` and `later_content_intro` of the crash registry.
- the test file `Credits` of `LantanaTest/`.

## 7. Open decisions for the owner

For each question the port went ahead on a default. "Recommended" marks the port's
recommendation.

**Scope and form.**
- Q1, Q2. Budget and ToyMach are part of the port, which is done in place on this branch (D1).
- Q5. An example without a solution in the model is reported first, then decided (Q22).

**Statements.**
- Q3. Credit conjuncts are removed everywhere (D5). Recommended: keep.
- Q6. Should statements use `TrProp` and `ₜ`, or an abbreviation `TrSpec` with `ₛ` (D9)?
  Default: `TrProp` only. Recommended: keep; the abbreviation can be added later.
- Q8, Q9. In the tower the adequacy premise quantifies over `∃ (s : GF.I) (P : IPropAt GF s)`,
  and the forms at an explicit level over `∃ (s : Lv) (P : PROP)` with `P ⊨ₜ[s] G`.
  Recommended: keep.
- Q11. Only `untilIGuar_discharge_lc` is renamed. The except-0 rules and the internal-reading
  examples are deleted (§6). Recommended: keep.
- Q12. `TrProp.canon Q` depends on the rank found for `Q`; `TrProp.canonAt s Q` takes the level.
  Recommended: accept and document.

**The decoder.**
- Q21, Q23. These cover `[DecGS PROP K]` beside `[ModelGS_gen Idx G]`, in the tower `[InvGS GF]`
  (D10), and the interpretation as a field of `WorldSig`; the registry is a field
  (`WorldSig.invIn`), the interpretation is not. Recommended: keep the class, and leave the
  field for a later cleanup.

**Stored specifications and libraries.**
- Q15, Q16, Q18. The task rank is a parameter of `Handoff`, the rank of the tasks a parameter of
  `TaskQueue`, and both are numerals in clients. `Queue`'s element resource uses the instance
  form `[∀ v B, HasRank (φ v B) s]`, not `IPropAt`. Recommended: keep.
- Q29. One judgment. The call specification is a parameter of `lWP`, and `lWP⟨r, g⟩` is
  `lWP[J]⟨r, g⟩` at `J = ∅`. The rules, the notation and the goal recognizers of the tactics are
  at every `J`, the inversions at a value and `lwp_coind_plain` included; the unfolding into
  `lwp.pre` (`lwp_unfold`) and adequacy are at `∅`, and `lwp_unfold_at` unfolds one step against
  `J`. A separate judgment against a specification, with `lWP` as its case at `∅`, would double
  the rules. Default: one judgment.
- Q31. The until allocator's shape. `untilI_alloc` returns, with the new obligation, a
  continuation that takes the formulas `P` and `Q` and three instance arguments (`HasRank P r`,
  `HasRank Q r'`, `RankEq (Rank.max r r') m`), which callers pass as `%inferInstance`; `Obl.new`
  followed by `untilI_init` needs none. Default: the allocator as it is, at its 66 calls.
- Q34. The handoffs (plain and budget) keep their own `taskAt` and `isTask` next to those of
  `Task.lean`, which take the family `X`, and `Task.Budgeted.taskAt X Lt d f a K` is
  `Task.taskAt X Lt d.unit f a K` by `rfl`. One definition could serve the four, the handoffs
  using `Task.taskAt` at `lwpFamily`. Default: four definitions.

**The user's interface.**
- Q35. What one world still costs a user (§4). The forms at a world are abbreviations of the
  general declarations, so:
  - a statement whose type of propositions nothing else fixes is ascribed at `IProp GF`
    (`⊢@{IProp GF}`, `(… : IProp GF)`), as `⊢@{iPropI Σ}` in Iris;
  - a projection of a class is reached from an instance (`H.toHeapStateGS`), not under the plain
    name of the class;
  - a class of a user that extends a class of the library names the parent
    (`extends toTemporalGS : TemporalGS Exp St Empty GF`, `LantanaTest/Crash/Lang.lean`);
  - an explicit application lists every implicit argument of the general lemma
    (`@regAuth_append _ _ _ _ _ _ _ G`, `LantanaTest/Registry.lean`).

  Default: the plain name is the form at a world, the general declaration is `X_gen`.

**Boundaries.**
- Q10. `UntilChain` is deleted, and `GuaranteeSaved` is stated over the package's saved
  propositions (§3). Recommended: keep.
- Q24. `GuaranteeSaved` needs a world whose ghost state at the ranks holds saved propositions, and
  the closed worlds hold only the registry of invariants. Nothing in the common parts of
  `Lantana/BaseLogic/` or `Lantana/Trace/` assumes a closed world, and the rank arithmetic
  (numerals, `max`, `RankValue`, `rank_decide`) holds at every world
  (`Lantana/BaseLogic/Ranks/OrdinalRank.lean`). The option is a closed world with saved
  propositions in `Lantana/BaseLogic/Ranks/ClosedWorld.lean`, with `closedWith G N` its case
  without them.
  Recommended: add it when an example stores saved propositions.
- Q22. `Paradox.lean` (§6) has four options:
  - (a) leave it partial;
  - (b) replace it by the one-thread refutation of the step law without fuel;
  - (c) write the two-thread refutation of the restated rule;
  - (d) remove it and explain in the documentation why the paradox does not arise.

  Recommended: (b), with a paragraph on why later credits made the original subtle.
- Q33. Pruning the package. Lantana reaches 41 of the 182 modules of `NoStepIndex`: parts of
  `NoStepIndex/Model/` (the logic, the tower, ghost state and labels, invariants, saved
  propositions, lattices, knowledge and its regimes, one module of their combination) and
  `NoStepIndex/ProgramLogic/Coinduction/`. The package's own judgment, its HeapLang and its
  examples build as part of `NoStepIndex` and back `no-step-index/README.md`. Default: kept.

**Smaller findings.**
- Specialisation does not synthesise instance arguments of a hypothesis, so they are passed by
  hand: 208 times as `%inferInstance` (e.g. `Lantana/HeapLang/Examples/HandoffClient.lean`).
  Continuations at `IPropAt`, or a specialisation pattern that synthesises them, would remove
  these.
- Ranks have no normal form. Normalising instances were tried and reverted. The lemmas
  `Rank.succ_lt_succ_iff`, `Rank.succ_le_succ_iff` and `Rank.max_succ_succ`
  (`NoStepIndex/Model/Tower/Rank.lean`) remain.
- When an answer exceeds the size bound of instance search, guarantee inference can fall back
  to the low-priority `guarOfAt_default` without an error.
- Names kept from the step-indexed development, so that the per-file diff stays readable. Nine
  lemma names say `external`: `gMain_external_subset`, `gClient_external_subset`,
  `gCrash_external_subset`, `gEvents_external_subset`, `FlagStable.flagTrSpec_external_subset`
  and the four `always_toySpec_external_subset_*`. Sixteen trace properties are named `…TrSpec`
  (`flagTrSpec`, `lockInvTrSpec`, `handoffInvTrSpec`, `taskQueueTrSpec`, …), and
  `Paradox.LwpNoLc` with `lwp_pure_step_no_lc` says `lc`. Renaming them is one pass with
  `docs/naming.md`.
- Clean-ups:
  - the `omit` lines (§8) were inserted mechanically;
  - rank instances are named in several styles (`flagInv_hasRank`, `HasRank.inv`,
    `HasRank.floor`);
  - `Lantana/BaseLogic/GhostMapP.lean` and `Lantana/BaseLogic/MonoListP.lean` duplicate the
    ghost libraries of `Lantana/BaseLogic/Ghost/Lib/` in other universes.
- Outside the build: the prototypes under `docs/history/lantana/fuel-study/` were written against the
  step-indexed library. `docs/history/lantana/performance.md` is a measurement of the step-indexed development
  and was not redone.

## 8. Numbers

Measured at the head of the port against `e26bde2`, from the repository root.

| | `e26bde2` | port |
|---|---|---|
| Lean files, lines in `Lantana/`, `LantanaTest/` | 276, 87637 | 395, 102780 |
| Lean files, lines in `no-step-index/NoStepIndex/` | 54, 19552 | 137, 22544 |
| `omit` lines in `Lantana/`, `LantanaTest/` | 112 | 230 |
| `%inferInstance` | 0 | 214 |
| `iloeb` | 44 | 0 |
| `lwp_coind as` | 0 | 27 |
| `sorry`, `admit`, `axiom`, `native_decide` (port: with the library) | 0 | 0 |

Every file under `Lantana/` is imported by the root, and `lake test` builds every file under
`LantanaTest/`. ToyMach's loops use `wpHart_coind` and its siblings rather than
`lwp_coind as`.

`git diff --shortstat e26bde2 HEAD`, by path:

| Paths | Files | Lines |
|---|---|---|
| `Lantana`, `LantanaTest` and their root files | 338 | +34785/−19625 |
| `no-step-index` | 196 | +23228/−18644 |
| `scripts` | 29 | +2106/−409 |

The commands for the first table, at the port (at `e26bde2`, the same through `git ls-tree` and
`git grep`):

    git ls-files Lantana LantanaTest | grep '\.lean$' | wc -l
    git ls-files Lantana LantanaTest | grep '\.lean$' | xargs cat | wc -l
    git ls-files no-step-index/NoStepIndex | grep '\.lean$' | wc -l
    git ls-files no-step-index/NoStepIndex | grep '\.lean$' | xargs cat | wc -l
    grep -rEn "^\s*omit\b" Lantana LantanaTest --include=*.lean | wc -l
    grep -ro "%inferInstance" Lantana LantanaTest --include=*.lean | wc -l
    grep -rEn "^\s*iloeb\b" Lantana LantanaTest --include=*.lean | wc -l
    grep -rEn "^\s*lwp_coind as\b" Lantana LantanaTest --include=*.lean | wc -l
    grep -rEn --include=*.lean '\bsorry\b|(^|\bby|[;(·>])\s*admit\b|^\s*axiom\b|\bnative_decide\b' \
      Lantana Lantana.lean LantanaTest no-step-index/NoStepIndex | wc -l

The pattern for `admit` is that of `scripts/audit.sh`: the tactic, not the English word in a
comment. The gate of the README (`lake build --wfail Lantana NoStepIndex LantanaTest`,
`scripts/audit.sh`, `scripts/check-imports.sh`, `scripts/check-foundations.py --strict`,
`scripts/check-surface.py`, `lake test`, `scripts/naming/lint.sh`) passes at the head of the
port.

## 9. The two foundations in the port

The package has two foundations (`no-step-index/README.md`). *Stratification*, the ranks of the
tower, says where a stored proposition lives. *Consistent knowledge* says what a proposition
means that refers to itself: a family of claims takes its decoder as a function of a knowledge,
and what is known is consistent. The port carries them as the same separate parts, with the
package's markers: a module uses stratification if its imports reach
`NoStepIndex.Model.Tower.Rank`, and knowledge if they reach `NoStepIndex.Model.Knowledge.Knowledge`.
The four parts are:

- *common*, every module of a layer outside the directories below: the interface of §1 and what
  is stated over it, the first-order ghost state, the fancy update, invariants as labels read by
  the decoder, the model of obligations, `lWP` with its call specifications, their closing and
  adequacy from `SoundG`, the trace layer with its levels and the crash registry, the rules of
  HeapLang and of ToyMach, the budget core and the budgets of the two languages; the flat model;
- *ranks*, the directories `Ranks/`: the tower as a model of the interface, native storage, the
  ranks of the assertions of each layer, floors and the judgments stored below them, the names
  and labels of a world, the ranks of every world as ordinals, closed worlds with and without
  names, the forms of the trace layer at the rank of a content, saved guarantees, adequacy for a
  resource of a rank, the crash registry of a ranked group, ToyMach's verified system at one
  world with its closed world and its theorem, and the classes and entry points at a world
  (`AtWorld.lean`);
- *knowledge*, the directories `Knowledge/`: the claims about `lWP`
  (`Lantana/ProgramLogic/Knowledge/Claims.lean`: `lwp.Claims`, `lwp.Claims.valid`,
  `lwp.Claims.known`, `lwp.Claims.known_lwp`, closing by `lwp.Claims.Consistent.lwp_close`;
  a family read along a key, `Lantana/ProgramLogic/Knowledge/Along.lean`), and the records of
  the trace layer as a stratified knowledge (`Lantana/Trace/Knowledge/Record.lean`);
- *combined*, the directories `Combined/`: the claims at a rank of the tower
  (`Lantana/ProgramLogic/Combined/Claims.lean`: the decoder `floorInvGS body G`, which floors a
  stored claim at the successor of the rank of its label; `lwp.Claims.validAt`,
  `lwp.Claims.knownAt`, `lwp.Claims.fits_knownAt`), and the claims of a world, declared once
  (`Lantana/ProgramLogic/Combined/WorldClaims.lean`: `lwp.WorldClaims`, from which the library
  derives the decoder, what is known and the invariant state of the world there), and the claims
  of a world whose labels are formulas (`Lantana/ProgramLogic/Combined/Formula.lean`:
  `WorldSig.formulas`, `Formula.worldClaims`).

The interface is `Lantana/BaseLogic/Logic.lean` (§1). The tower and the flat model are its
models; the flat model has no rank, so a statement of the knowledge side holds there with no
stratification at all.

The aggregator of a layer (`Lantana/BaseLogic.lean`, `Lantana/ProgramLogic.lean`,
`Lantana/Trace.lean`, `Lantana/HeapLang.lean`, `Lantana/ToyMach.lean`) imports the aggregator of
its `Ranks/`, so a common module imports the modules it needs, not the aggregator of its layer.
`Lantana/Budget/Core.lean` and `Lantana/Budget/ToyMach.lean` are common, and the root imports
`Lantana.Budget.Core.Ranks` and `Lantana.Budget.ToyMach.Ranks`. The modules of knowledge and the
combined module are imported by the root `Lantana.lean` only: the layers above `Trace` import
`Lantana.Trace` and must not reach knowledge. The examples (`Lantana/*/Examples/`,
`LantanaTest/`) may use both foundations.

`scripts/check-foundations.py` reads the foundation of a module of `Lantana/` off its path and
compares it with what the module reaches; a directory `Ranks/` has a module that uses
stratification, and a directory `Knowledge/` one that uses knowledge. The aggregators and the
examples are not checked by path; the tests listed in its `FOUNDATIONS` are checked against the
foundation listed for each. Every part of the library is separated (its list `PENDING` of parts
that are not is empty), and the gate runs it with `--strict`, under which a pending module would
be a violation. `--list` prints the foundation that every module uses.

**The tests of the foundations** (`LantanaTest/Foundations/`), each at the foundation that the
script checks:

| test | foundation | what it shows |
|---|---|---|
| `Storage` | ranks | higher-order storage by ranks alone: the handle of an invariant stored in an invariant and in a saved proposition, every rank found by instance search; and a closed theorem about a program, `queue_liveness_safety`, the liveness and safety of the client of the task queue, whose tasks are floors |
| `Claims` | knowledge | a claim over any model of the interface: a loop stored in an invariant that it opens at each round; the knowledge that holds the handle is consistent, the claim is known from the handle, and a thread runs the loop by the plain judgment |
| `ClaimsFlat` | knowledge | the same at the flat model (`Lantana/BaseLogic/Flat.lean`), where the decoder at a knowledge reads the label by definition: no hypothesis about the propositions or the decoder remains |
| `ClaimsTower` | combined | the same at a rank of the tower, as the claims of a world (`loopWorld`) at any world: the decoder floors the content at the successor of its rank, the claim is known at that rank, and a thread runs the loop at the invariant state at what is known |
| `Callback` | knowledge | a reentrant callback over any model of the interface: a cell holds a task that exchanges itself for what the cell holds and runs it; the calls are claims, known from the handle of the cell by coinduction, and the program runs at the decoder at what is known, with a bill paid with its fuel; the main thread commits to return `()` by an until whose content is stored under a label (`returnRes`) and discharges it at its return (`main_live`) |
| `CallbackFlat` | knowledge | the callback at the flat model, with three closed theorems on every fair behavior: `liveness`, the main thread returns `()` (`returnsUnit 0`, by `lwp_adequacy_temporal_at_dec_late`), `safety`, the Iris-style safety of the program (by `lwp_adequacy_safety_dec_late_gen`), and `liveness_safety`, both |
| `CallbackTower` | combined | the callback at the closed world whose names are the cells (`WorldSig.closedWith (exG Empty) Loc`), its calls the claims of the world (`cbClaims`) and its invariant state the decoder at what is known, with the same closed theorems `liveness`, `safety` and `liveness_safety` by the forms at a world `lwp_adequacy_temporal_dec_late (GF := cbW)` and `lwp_adequacy_safety_dec_late (GF := cbW)`; beside the cells the same world stores invariants natively, the main thread's commitment to return among them |
| `FormulaCallback` | combined | the callback at a world whose labels are the formulas of the connectives (`fW`, `WorldSig.formulas`), read by the level of the least rank (`Formula.logicLevel`): a call is a live claim with native codes for its pre- and postcondition, the cell is a code stored under its formula, and the calls are known from the handle of a cell by coinduction along the keys (`task_knownAt`); the closed theorems are those of `CallbackTower` |

The closed theorems of the callback apply the adequacy theorems whose premise chooses the
decoder (`_dec_late`): the decoder of the program is defined from what is known, a judgment at
the instances that hold the heap's ghost names, so adequacy allocates the names first and the
premise chooses the decoder after them (`docs/adequacy.md`, §5.1). Soundness is stated that way
(`SoundG`, with the decoder chosen after a basic update), and the claims take the interpretation
of the temporal layer at the decoder of each knowledge (`TemporalInterpDec`,
`docs/program-logic.md`, §2.5).

**The user's interface.** The interface has five indices, and a user writes none of them: a
development is stated and proved at one world `GF : WorldSig` of the tower, which carries both
foundations, with the classes and the entry points at a world under their plain names, and the
propositions `IProp GF`, never named (§4; `docs/history/lantana/port-redesign.md`, §7). A development with claims
declares them as the claims of its world and installs the decoder at what is known as the
invariant state of the world (§4, "Claims at a world"). The common part does not import the
tower and names the general declarations `X_gen`. `scripts/check-surface.py` checks the user's
side: the examples, ToyMach's verified system (`Lantana/ToyMach/Ranks/` but its `AtWorld.lean`,
and `Lantana/Budget/ToyMach/Ranks/`), the tests outside `LantanaTest/Foundations/`, and the three
tower tests `ClaimsTower`, `CallbackTower` and `FormulaCallback` (`FOUNDATIONS_USER`). It reports
a projection of a world, a named index (`PROP` among them) in a statement or in a proof, a name
of the interface and a general form `X_gen` of a declaration that has a form at a world, and
prints `check-surface: ok` with the number of files read; the six files that define a world or
its cameras (`WORLDS`) are not read.

The tables of the map between the package and the port, and what each part holds, are in
`docs/history/lantana/port-redesign.md`, §3.

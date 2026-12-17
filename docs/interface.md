# The interface of the logic and the user's side

The library of Lantana is stated over an interface, a few classes over a type `PROP` of
propositions, and not over one model; a development is written at one world of the tower. This
document is the home of five things: the interface and its two models (§1); the general form of a
declaration and its form at a world (§2); the two foundations by directory, and what the checks
enforce (§3); a development at one world, the user's side (§4); the entry modules (§5). The theory
of the package that the models come from is in [`docs/two-foundations.md`](two-foundations.md);
the file map is [`docs/review-guide.md`](review-guide.md).

## 1. The interface over `PROP`

The classes are in `Lantana/BaseLogic/Logic.lean`:

| Class | What it gives |
|---|---|
| `GhostG PROP G` | an affine separation logic with a basic update, and ownership `ownG` of the ghost resource `GRes G` of the cameras `G`, with the laws of composition, validity, order, update, unit and persistence |
| `MaskG PROP Nm K` | a registry of invariants (the package's `Registry PROP Nm K`) whose names `Nm` have a local name, a positive, so that a mask is a `CoPset`; outside any list of names, every namespace has a name that admits a given label of `K` |
| `LogicG PROP G Nm K` | `GhostG` and `MaskG`, with pure facts under the basic update and the persistence modality commuting with universal quantification |
| `DecGS PROP K` | the decoder of a development, `dec : K → PROP`: the proposition that a label is read as |
| `Stored P c` | the decoder reads the label `c` as `P` |
| `SoundG PROP` | soundness of masked updates: a pure fact proved under them from the ownership of a valid ghost resource, at a decoder chosen after a basic update, is true |

Over them, `Lantana/BaseLogic/FUpd.lean` defines the fancy update `|={E₁,E₂}=> P` (`DecGS.fupd`):
the package's masked update with world satisfaction over every name at the decoder, at the names
of the two masks. Its laws carry Iris-Lean's names but are stated there, because Iris-Lean's
`BIFUpdate` has a law, `except0`, that fails without a later. `Lantana/BaseLogic/Invariants.lean`
defines the handle `invL N c` of an invariant of the namespace `N` at the label `c`, and, for a
proposition stored under a label, `inv N P`, which is `invL N c` (`inv_eq_invL`), is allocated
from `P` (`inv_alloc`) and opens to `P` (`inv_acc`). There is no later modality. A statement that
stores a proposition asks for `Stored P c` and nothing else: how a proposition gets a label is the
business of a model or of a development.

The classes of the layers above take the indices they need: the ghost signature
(`ModelGS_gen Idx G`, the obligation model), the levels of the temporal layer, a type `Lv` with
`Level Lv` (`Lantana/Prelude/Level.lean`; `TemporalGS_gen Expr State Event Lv G`), and the
propositions (`LantanaGS_gen Expr State Event Val Lv PROP`, the judgment). A statement over the
interface takes `[LogicG PROP G Nm K]`, and `[DecGS PROP K]` where it states a fancy update, the
judgment or an invariant.

The interface has two models.

- The tower (`Lantana/BaseLogic/Ranks/`). The package's propositions over the ghost resource of the
  cameras are a model, whose names `(r, i)` have the local name `i` (`Tower.instLogicG`,
  `Tower.instSoundG`, `Lantana/BaseLogic/Ranks/Logic.lean`). A world `GF : WorldSig`
  (`Lantana/BaseLogic/Ranks/World.lean`) fixes the cameras `GF.G`, the ghost state at the ranks with
  the registry among its components, and the labels, with a native label for every raw predicate;
  its propositions are `IProp GF` and its ranks the ordinals, `GF.I`. Its invariant state
  `InvGS GF` is a stratified interpretation of the labels that reads a native label as its lift; it
  is the decoder (`InvGS.toDecGS`). Storage is native: a proposition with `HasRank P r` is stored
  under the native label of its own representative (`Stored.native`,
  `Lantana/BaseLogic/Ranks/Invariants.lean`), so `inv N P` asks for nothing else, and it is the
  package's `invP` (`inv_eq_invP`). Its handle has the rank above `r` and does not fit at `r`
  (`not_fits_inv`).
- The flat world (`Lantana/BaseLogic/Flat.lean`): the package's
  `NoStepIndex.Flat.FlatProp (GRes G) K`, a ghost resource and one registry with the names `Nat`
  and the labels `K`, at any decoder (`Flat.instLogicG`, `Flat.instSoundG`). It has no rank, so a
  statement of knowledge alone holds there with no stratification
  (`Lantana/Examples/Foundations/ClaimsFlat.lean`).

## 2. General forms and forms at a world

A declaration that a user reads at a world has two names, as Iris-Lean has `InvGS_gen` and
`InvGS`: the general form over the interface is `X_gen`, and `X`, in the same namespace, is its
form at a world `GF`, an abbreviation (`docs/naming.md`, §2):

    ModelGS Idx GF                     := ModelGS_gen Idx GF.G
    GhostVarG GF A                     := GhostVarG_gen GF.G A
    TemporalGS Expr State Event GF     := TemporalGS_gen Expr State Event GF.I GF.G
    LantanaGS Expr State Event Val GF  := LantanaGS_gen Expr State Event Val GF.I (IProp GF)
    HeapGS GF                          := HeapGS_gen GF.I GF.G
    lwp.CallSpec Expr Val GF           := lwp.CallSpec_gen Expr Val (IProp GF)

So the name `X` has one reading: the ghost signature of a world is `GF.G`, its levels are its ranks
`GF.I`, and its propositions are `IProp GF`. The forms at a world are in the modules that
`scripts/check-surface.py` lists in `AT_WORLD`:

- `Lantana/BaseLogic/Ranks/AtWorld.lean`: the ghost libraries, the obligation model, soundness at a
  world (`fupd_soundness_emp`);
- `Lantana/ProgramLogic/Ranks.lean`: the classes of the temporal layer and of the judgment,
  `lwp.Hyp`, `lwp.CallSpec`;
- `Lantana/Trace/Ranks/AtWorld.lean`: the classes of the crash registry and `CrashRegistry.Spec`;
- `Lantana/Trace/Ranks/Adequacy.lean`: the adequacy theorems at a world;
- `Lantana/HeapLang/Ranks.lean` (`HeapStateGS`, `HeapGS`), `Lantana/ToyMach/Ranks.lean` (`ToyGpreS`,
  `ToyGS`) and `Lantana/HeapLang/Examples/World.lean` (`HeapStateGpreS`).

The members of a general declaration are in its namespace (`ModelGS_gen.ofNames`), and one that
users call has a form at a world (`ModelGS.ofNames`). The rules about call specifications are
declared once, under `lwp.CallSpec_gen` (`lwp.CallSpec_gen.lwp_close_guarded`), and
`Lantana/ProgramLogic/Ranks.lean` exports those a client applies under the namespace of the form
at a world, the spelling that the user's side must use (§4); `Implemented`, `ImplementedBy` and
`Frames` are reached by dot notation on a specification (`TicketLock2Iface.lockSpec_implemented`).
The adequacy theorems are named the same way: `lwp_adequacy_temporal_gen` and
`lwp_adequacy_safety_gen` are over the interface (`Lantana/Trace/Adequacy/`), and
`lwp_adequacy_temporal`, `lwp_adequacy_safety` and their forms `_dec_late` and `_si_late` take the
world as a named argument (`lwp_adequacy_safety (GF := W)`).

Two things follow from a form at a world being an abbreviation. A projection of a class is reached
from an instance (`H.toHeapStateGS`), since the declaration is the general one
(`HeapGS_gen.toHeapStateGS`). And Lean names the projection to a parent after the general class,
so a class of a user that extends a class of the library names the parent, as the library's own
classes do (`Lantana/Examples/CrashWorker/Lang.lean`):

    class CrashGS (GF : WorldSig) extends toTemporalGS : TemporalGS Exp St Empty GF where

## 3. The two foundations, by directory

The package rests on two foundations that do not depend on each other: stratification, the ranks
of the tower, says where a stored proposition lives, and consistent knowledge says what a
proposition means that refers to itself (`no-step-index/README.md`). Lantana keeps them apart with
the package's markers: a module uses stratification if its imports reach
`NoStepIndex.Model.Tower.Rank`, and knowledge if they reach `NoStepIndex.Model.Knowledge.Knowledge`.
`scripts/check-foundations.py` reads the foundation of a module of `Lantana/` off its path and
compares it with what the module reaches:

| Path | Foundation | The module uses |
|---|---|---|
| under a directory `Ranks/`, or a module named `Ranks` | ranks | the tower, not knowledge |
| under a directory `Knowledge/`, or a module named `Knowledge` | knowledge | knowledge, not the tower |
| under a directory `Combined/` | combined | both |
| every other module of a layer | common | neither: it is stated over the interface |

A directory `Ranks/` has a module that uses the tower, and a directory `Knowledge/` one that uses
knowledge. Not checked by path are the root `Lantana`, the entry module of each layer, and
the developments at one world: every module under a directory `Examples/` or `System/`, which may
use both foundations. The examples listed in the script's `FOUNDATIONS` (those of
`Lantana/Examples/Foundations/` and the routes of the task queue) are checked against the
foundation listed for each. The gate runs the script with `--strict`; `--list` prints the
foundation that every module uses.

So the common part holds what is stated without ranks and without knowledge: the interface, the
ghost libraries, the fancy update and invariants, the obligation model and the flat world, the
judgment with its call specifications, their closing and adequacy from `SoundG`, the trace layer
and the crash registry, the rules of HeapLang and of ToyMach, the budget core. The ranks part holds
the tower as a model, native storage and the floor, the ranks of the assertions of each layer,
closed worlds, the forms of the trace layer at the rank of a content, and the forms at a world (§2).
The knowledge part holds the claims about the judgment (`Lantana/ProgramLogic/Knowledge/`) and the
records of the trace layer as a stratified knowledge (`Lantana/Trace/Knowledge.lean`). The combined
part holds the claims at a rank of the tower, the claims of a world and the claims of a world of
formulas (`Lantana/ProgramLogic/Combined/`).

What this asks of a developer:

- Entries come in pairs. The check follows imports, so the entry of a layer cannot import its
  knowledge or combined parts: `Lantana/ProgramLogic/Knowledge.lean`,
  `Lantana/ProgramLogic/Combined.lean` and `Lantana/Trace/Knowledge.lean` are entries of their own,
  imported by the root alone. `Lantana/ProgramLogic.lean`, `Lantana/Trace.lean`,
  `Lantana/HeapLang.lean` and `Lantana/ToyMach.lean` import their ranks part;
  `Lantana/BaseLogic.lean` is the common part alone, and `Lantana/BaseLogic/Ranks.lean` the tower.
- A common module imports the modules it needs, not the entries `Lantana.ProgramLogic`,
  `Lantana.Trace`, `Lantana.HeapLang` or `Lantana.ToyMach`, which bring in their ranks.
- A development's stored-code claims sit in a file of their own. The hand-off's tasks are known
  claims (`Lantana/HeapLang/Examples/TaskClaims.lean`, combined) beside the floored tasks of
  `Lantana/HeapLang/Examples/Task.lean` (ranks): inside `Task.lean` they would make every module
  that imports it combined, among them the routes of the task queue listed with the foundation of
  ranks (`QueueEnvelope`, `QueueClient`, `QueueProviders`).

The examples of `Lantana/Examples/Foundations/` show each side apart and their meeting: knowledge
alone over any model (`Claims`, `Callback`) and at the flat world (`ClaimsFlat`, `CallbackFlat`),
ranks alone (`Storage`), and both at a rank of the tower (`ClaimsTower`, `CallbackTower`) and at a
world of formulas (`FormulaCallback`).

## 4. A development at one world

A development states and proves at one world `GF : WorldSig` of the tower, which carries both
foundations, with the forms at a world (§2) under their plain names. A section of
`Lantana/HeapLang/Examples/Handoff.lean` opens with

    variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
      [HandoffG GF] [FairChoices Idx] (rt : GF.I)

and its propositions are `IProp GF`. The forms at a world unfold to the general classes, so the
rules of the library apply. A development's own cameras are a class at a world whose fields are
classes at a world:

    class HandoffG (GF : WorldSig) where
      [ghostVar : GhostVarG GF OblId]

    attribute [reducible, instance] HandoffG.ghostVar

A user never names the type of propositions. A definition or a lemma of the library elaborates at
`IProp GF` by itself: in a statement from the definitions of the user, and in a proof from the
goal (`Handoff.isHandoff_initialize`):

    imod ghost_var_alloc g with ⟨%γ, Gv⟩

Where nothing fixes the type (a statement with only connectives of the library, a `have` with no
goal yet), it is ascribed at `IProp GF`, as `⊢@{iPropI Σ}` in Iris (`pointsTo_halves` in
`Lantana/HeapLang/Examples/Lib.lean`, `Coin.pre`):

    l ↦ v ⊣⊢@{IProp GF} l ↦{.own (1 : Qp).half} v ∗ l ↦{.own (1 : Qp).half} v
    have h := (inferInstance : Fractional fun q => (l ↦{.own q} v : IProp GF)).fractional …
    (threadExpr 0 [] hl(v(&writer) #()) : IProp GF) ⊢ threadExpr 1 [] hl(v(&reader) #()) -∗ …

The ranks of every world are the ordinals (`Lantana/BaseLogic/Ranks/World.lean`). At a world that is
a variable, a rank is written with numerals, `+` and `max`, or with the operations of the rank
order, which are the same (`Rank.succ_eq_add_one`); instance search ranks a proposition (`HasRank`)
and compares ranks (`RankLe`, `RankEq`, computing finite ranks with `RankValue` and `RankOffset`),
and `rank_decide` decides a comparison of finite ranks or of ranks above a common one
(`LantanaTest/BaseLogic/Ranks.lean`):

    example (P : IProp GF) [HasRank P (r + 1)] : Fits (r + 3) (inv N P) :=
      HasRank.fits_of_le (by rank_decide)

A predicate that is stored, put in a temporal formula or guaranteed at its rank gets an instance
of `HasRank`, usually by unfolding its definition (`Handoff.handoffInv_hasRank`):

    instance handoffInv_hasRank (b : Loc) (γd : GName) (ℓ : Layer) :
        HasRank (handoffInv rt b γd ℓ) rt := by
      unfold handoffInv; infer_instance

The closing theorems are at a closed world (`Lantana/BaseLogic/Ranks/ClosedWorld.lean`).
`WorldSig.withLabels G U` is the world of the cameras `G : GSig` whose labels are those of a
family `U` with native labels; `WorldSig.closed G` has the native labels only, read as their lift
(`WorldSig.closed.invGS`), and `WorldSig.closedWith G N` has the names `N` beside them at every
rank, for a development that stores claims (below). An instance at `G` is an instance at each of
these worlds (`Lantana/BaseLogic/Ranks/AtWorld.lean`). The world `WorldSig.formulas`
(`Lantana/ProgramLogic/Combined/Formula.lean`) has the formulas of a signature as its labels. The
examples' cameras are `exG Idx` (`Lantana/HeapLang/Examples/Cameras.lean`), and their world is

    abbrev ExFairGF (Idx : Type) : WorldSig.{1} := WorldSig.closed (exG Idx)

and `ExGF` is `ExFairGF Empty` (`Lantana/HeapLang/Examples/World.lean`, which also gives the
instances of the examples' classes there). A closing theorem applies adequacy at the world,
which it names (`Coin.adequacy`):

    refine lwp_adequacy_temporal (GF := ExFairGF Unit) σ0 tp0 (gClient _ _) rClient
      FlagClient.gClient_external_subset τ hbeh hfair
      (FairChoices.hold_iff_strongFair.2 fun _ => hcoin) hpos hinit ?_
    intro _ _
    imod heapState_init σ0 tp0 with ⟨%hs, Hσ, Hl, -, HT⟩
    letI : HeapGS (ExFairGF Unit) := { toTemporalGS := ‹_›, toHeapStateGS := hs }

A development whose stored code holds the handle of its store declares the claims of its world
once (`lwp.WorldClaims`, `Lantana/ProgramLogic/Combined/WorldClaims.lean`), at a closed world whose
names are what it stores, and installs the decoder at what is known as the invariant state of the
world. The reentrant callback of `Lantana/Examples/Foundations/CallbackTower.lean` stores cells:

    abbrev cbW : WorldSig.{1} := WorldSig.closedWith (exG Empty) Loc

    def cbClaims : lwp.WorldClaims Exp Val cbW Call (Rank.succ Rank.zero) where
      body G := WorldSig.closedWith.interp fun _ l => cell G l
      claims := tasks
      fits_body _ hG _ u hr := WorldSig.closedWith.fits_interp (fun l => (fits_cell hG l).mono hr) u

    instance invGS : InvGS cbW := cbClaims.invGS .NotStuck ∅

The client gives the world, the body of each name at a knowledge (a native label reads as its
lift) with its fit, and the validity of the claims. The library gives the decoder at a knowledge,
which floors the body of a label of rank `r` at the rank above (`lwp.WorldClaims.dec_label`), what
is known (`lwp.WorldClaims.known`, `lwp.WorldClaims.known_consistent`), the invariant state
(`lwp.WorldClaims.invGS`), and, at what is known, a label read as its body
(`lwp.WorldClaims.dec_label_known`). At a world of formulas the same is `Formula.worldClaims`
with `Formula.invGS` (`Lantana/Examples/Foundations/FormulaCallback.lean`). The decoder of such a
world is defined from what is known, a judgment at the instances that hold the ghost names, so its
closing theorems choose the invariant state after the ghost names are allocated, by the forms
`_dec_late` of the adequacy theorems (`docs/adequacy.md`, §5.1):

    refine lwp_adequacy_safety_dec_late (GF := cbW) σ0 [main k] 0 _ τ hbeh hfair
      (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit (by simp) ?_
    refine lwp_adequacy_temporal_dec_late (GF := cbW) σ0 [main k] (returnsUnit 0) _ (fun _ h => h)
      τ hbeh hfair (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit ?_

`scripts/check-surface.py` checks the user's side: `Lantana/HeapLang/Examples/`,
`Lantana/Budget/HeapLang/Examples/`, the verified systems `Lantana/ToyMach/System/` and
`Lantana/Budget/ToyMach/System/`, `Lantana/Examples/` but the examples of the interface itself in
`Lantana/Examples/Foundations/` (it reads the three written as a user writes: `ClaimsTower`,
`CallbackTower`, `FormulaCallback`), and `LantanaTest/`. It reports a projection of a world, a named
index of the interface (`PROP` among them) in a statement or in a proof, a name of the interface,
and the general form `X_gen` of a declaration that has a form at a world. The files that define a
world or cameras over a ghost signature are listed in it and not read.

## 5. The entry modules

`import Lantana` (`Lantana.lean`) gives the whole library, the examples included, and
`LantanaTest.lean` the tests. The entries below it, in the order of the layers of
`scripts/check-imports.sh`:

| Entry | What it imports |
|---|---|
| `Lantana/Init.lean`, `Lantana/Prelude.lean`, `Lantana/Temporal.lean`, `Lantana/Algebra.lean` | Iris-Lean's environment; the prelude; traces, thread systems and fairness; measures and the cameras of fuel and credits |
| `Lantana/BaseLogic.lean` | the common part of the base logic: the interface, the ghost libraries, the fancy update, invariants, the obligation model (`Lantana/BaseLogic/Obligations.lean`), the flat world |
| `Lantana/BaseLogic/Ranks.lean` | the tower |
| `Lantana/ProgramLogic.lean` | the judgment, with its ranks (`Lantana/ProgramLogic/Ranks.lean`) |
| `Lantana/ProgramLogic/Knowledge.lean`, `Lantana/ProgramLogic/Combined.lean` | claims, and claims in the tower |
| `Lantana/Trace.lean` | the trace layer, with its ranks (`Lantana/Trace/Ranks.lean`) |
| `Lantana/Trace/Knowledge.lean` | the records as a stratified knowledge (one module) |
| `Lantana/HeapLang.lean`, `Lantana/ToyMach.lean` | the two languages, each with its ranks |
| `Lantana/HeapLang/Examples.lean`, `Lantana/ToyMach/System.lean` | HeapLang's case studies; the toy machine's verified system |
| `Lantana/Budget.lean` | the budget tree: `Lantana/Budget/Core.lean` (with `Lantana.Budget.Core.Ranks`), `Lantana/Budget/HeapLang.lean`, `Lantana/Budget/HeapLang/Examples.lean`, `Lantana/Budget/ToyMach.lean`, `Lantana/Budget/ToyMach/System.lean` |
| `Lantana/Examples.lean` | the examples of the foundations and of the languages with events and crashes (`Lantana/Examples/Foundations.lean`, `Events.lean`, `CrashWorker.lean`, `CrashGroup.lean`) |

`scripts/check-imports.sh` checks the layering: a module of a layer imports only its own layer and
earlier ones, a language does not import the other, and the trees `Lantana.Budget` and
`Lantana.Examples` sit above both languages, where no module but the root imports them and their
entries import only their own tree. A development imports the parts it uses by module (the case
studies import `Lantana.HeapLang.Ranks` and `Lantana.Trace`, and a development that stores claims
a module of `Lantana/ProgramLogic/Combined/`).

# Lantana without step-indexing

This document describes the port of Lantana from Iris-Lean's step-indexed model to the stratified
model of the library `NoStepIndex` (`no-step-index/`). "Before" is the step-indexed Lantana at
commit `e26bde2`, "now" the port. It covers the model as a Lantana user meets it (§1), the
decisions (§2), the changes layer by layer (§3), the shape of proofs (§4), the statements of the
examples (§5), what was not carried over (§6), the decisions left to the owner (§7) and some
numbers (§8). Library paths `NoStepIndex/…` are relative to `no-step-index/`.

## 1. The model in one page

**Propositions.** `IProp GF` is `NoStepIndex.IProp GF.I (GRes GF.G) GF.U`: upward-closed
predicates on the valid elements of a discrete resource algebra, the world. It is a `BI` with a
basic update and ownership, so the Iris proof mode applies. The later of the `BI` interface is
`True` and is used nowhere. The world signature `GF : WorldSig` (`Lantana/BaseLogic/IProp.lean`)
has a well-founded linear order of ranks `GF.I`, the cameras `GF.G` and the application labels
`GF.U`, a type constructor over the raw predicates of a rank.

**Ranks.** The world is built by well-founded recursion on the rank. The world below `r` holds the
base and, for every rank `s < r`, the registry cells of the names of rank `s`, whose labels are
predicates on the world below `s` or application labels. `Fits r P` says that `P` observes only
the world below `r`. It is a property of `P`, not part of its type. `HasRank P r` (with `r` an
`outParam`) finds such a rank by instance search through the connectives, `RankEq a b` lets
an instance compute a rank and simplify a maximum, and `RankLe a b` compares two ranks by instance
search (`NoStepIndex/Tower/RankLe.lean`). `IPropAt GF r := {P : IProp GF // Fits r P}` is what a
statement quantifies over when a proposition of a rank is kept in an invariant or a registry
entry, because a quantification over all of `IProp GF` fits at no rank.

**The floor.** `floor s P` (`NoStepIndex/Tower/Floor.lean`) is the greatest proposition below `P`
that fits at `s` (`fits_floor`, `floor_elim`, `floor_intro`). A proposition that fits nowhere,
such as a record or a judgment, is stored as its floor. In the proof mode `floor s` is a modality:
`imodintro` introduces it when every hypothesis fits below `s` (`FitsBelow s P`, from
`HasRank P r` and `RankLe r s`), and `imod` eliminates it.

**Invariants at a rank.** `inv N P` needs `[HasRank P r]`. It is a tag at a name of rank `r` in
`↑N`, and the handle has rank `Rank.succ r` (`HasRank.inv`); it does not fit at `r`
(`not_fits_inv`, and `floor_inv`: its floor at `r` is `False`). Opening gives the body itself:
for `↑N ⊆ E`, `inv_acc` (`NoStepIndex/Mask/Invariants.lean`) proves
`⊢ inv N P ={E, E \ ↑N}=∗ P ∗ (P ={E \ ↑N, E}=∗ True)`.

The handle records its body exactly. No rule turns `inv N P` into `inv N Q` for `P ⊢ Q`, even
under an update (`not_inv_covariant`, `NoStepIndex/Examples/InvNotCovariant.lean`). Saved
propositions agree exactly: `savedProp k P ∗ savedProp k Q ⊢ ⌜P = Q⌝` (`savedProp_agree`).

**The invariant state.** `InvGS GF` (`Lantana/BaseLogic/FUpd.lean`) is the interpretation of the
application labels. The instance `InvGS.toTower` gives the library's `NoStepIndex.InvGS` from
it. World satisfaction ranges over every name. Masks stay `CoPset` and namespaces stay
`Namespace`. A mask stands for the names whose local part it contains, at every rank
(`Mask.names`).

**Updates.** `BIFUpdate` has no instance: with `◇ P` equal to `True`, its law `except0` would give
`True ⊢ |={E₁,E₂}=> P`. Only `FUpd` is instantiated, for the notation. The laws are those of
`NoStepIndex.Mask`, re-exported under Iris-Lean's names with the proof-mode instances. Pure facts
are read under updates while the resources stay: `bupd_pure` (`|==> ⌜φ⌝ ⊢ ⌜φ⌝`),
`fupd_pure_keep` (`(R -∗ |={E}=> ⌜φ⌝) ∗ R ⊢ |={E}=> ⌜φ⌝ ∗ R`), `fupd_pure_forall`, and the
soundness `fupd_soundness_emp` (from `⊢ |={⊤}=> ⌜φ⌝`, `φ`).

**Closed worlds.** `WorldSig.closed G` (`Lantana/BaseLogic/ClosedWorld.lean`) has the ranks
`Ordinals.Ordinal`, one universe below the cameras, no application labels
(`U := fun _ => PEmpty`) and the empty interpretation `WorldSig.closed.invGS`. The tower has one
universe for ranks, base and labels, and the fuel camera lives in `Type 2`, so the closed worlds
of the examples (`ExGF`, `ToyGF`) are `WorldSig.{2}`, at the ranks `Ordinal.{1}`. Finite ranks
are compared by `rank_decide`, by `WorldSig.closed.RankValue` and, in guarantee inference, by
`RankLe.closed` (all in `Lantana/BaseLogic/ClosedWorld.lean`).

The library is described in `no-step-index/README.md` and, briefly, in
`docs/stratified-model-and-anchored-fixed-points-digest.md`. The trace layer's design is in
`docs/trace-without-step-indexing.md`. The later redesign of the prototype on the branch
`agent/no-step-index-theory` (consistent knowledge and claims), which is not part of the port,
is summarized in `docs/core-theory-and-consistent-knowledge-digest.md` as a model and a program
logic. `docs/prototype-redesign-model-and-program-logic.md` proposes to divide that package in
the same two parts.

| Step-indexed (`e26bde2`) | Now |
|---|---|
| `IProp GF`, `GF : BundledGFunctors` | `IProp GF`, `GF : WorldSig` |
| `▷`, `◇`, `Timeless`, `Laterable` | removed; `▷ P` is `True`, unused |
| `Timeless P` instances | `HasRank P Rank.zero` instances |
| later credits `£ₒ`, `£ₙ`, `alc`; `RUpd` | removed |
| `inv N P` for any `P`; opens to `▷ P` | `[HasRank P r]`; opens to `P` |
| `inv_iff`, `inv_alter`, `inv_split`, … | none (`not_inv_covariant`) |
| a specification stored in an invariant | its floor at the rank of the invariant |
| `∃ P : IProp GF` where `P` is kept in an invariant | `∃ (s : GF.I) (P : IPropAt GF s)` |
| `ModelGS` holds the invariant state | `[InvGS GF] [ModelGS Idx GF]` |
| `lWP`, a least fixpoint; loops by `iloeb` | `lWP⟨r, g⟩` (gpaco), `lWP` its gfp; `lwp_cofix`, `lwp_coind` |
| specifications of a library | also an interface: `lwpI s J r g`, `lwp.CallSpec` |
| `mupd` by `bi_least_fixpoint` | `mupd` by `lfp` |
| `TrSpec` (two readings), `ₛ`, `.external` | `TrProp (EventCfg Expr State Event)`, `ₜ` |
| `record G n`, a guarded fixed point | `record s G n`, a pure conclusion; `recordAt` |
| `P ⊨ₜ G` for any `P` | `P ⊨ₜ[s] G` at a rank `s`; `P ⊨ₜ G` at the rank of `[HasRank P s]` |
| registry entries with saved readings | first-order `RegEntry` with a rank |
| adequacy: `∃ c : Fuel`, `£ₒ c`, `∃ P : IProp GF` | `∃ (s) (P : IPropAt GF s)`; `_at` forms: `∃ (s) (P : IProp GF)` |

## 2. Decisions

The decisions are the port's, and each can be revisited (§7).

**D1 In place.** `Lantana/` is rewritten with its file layout and names, so a per-file diff
against `e26bde2` shows what the change of model did to each file. Layers were ported bottom-up
and the root imported only ported modules, so the default target always built. Rejected: a second
tree beside the step-indexed one, which would lose that comparison.

**D2 One package.** `NoStepIndex` is a library of the `lantana` package (a `[[lean_lib]]` with
`srcDir = "no-step-index"`). Its files are modules, since a module cannot import a non-module.
The manifest is unchanged, and the library imports nothing from `Lantana/`.

**D3 The logic.** Statements keep the spelling `IProp GF`, now at a world signature. Ghost-state
classes keep `GF` as a plain parameter. Ownership (`iOwn`, `ElemG`) exists for discrete cameras
under Iris-Lean's lemma names, so the ghost libraries port by deleting `Timeless` and
non-expansiveness.

**D4 Masks and invariants.** Masks stay `CoPset`, and `inv N P` lives at the rank found for `P`.
World satisfaction ranges over every name, so the rules that open invariants are Iris-Lean's
without the later. `BIFUpdate` is not instantiated (§1).

**D5 No later, no credits.** `▷`, `◇`, `£`, `alc`, `RUpd`, `Timeless`, `Laterable` and the credit
arguments of specifications are removed rather than kept as vacuous. `▷ P` is `True` here, and a
vacuous credit would add premises that carry nothing.

**D6 `lWP` is a greatest fixed point** of `lwp.pre`, while the model update `mupd` stays a least
one. Liveness never rested on `lWP` being least: it rests on the progress round of every step.
`lWP⟨r, g⟩` is generalized parameterized coinduction (`gpaco`, `NoStepIndex/Fixpoint/GPaco.lean`)
up to bind, weakening, model updates and custody of the state interpretation. `r` is usable at
once (`lwp_base`), `g` after a step (`lwp_step_intro`), and `lWP` is the case without hypotheses
(`lwp_unfold`). Every rule that concludes `lWP` holds at any `⟨r, g⟩`, with `lWP⟨g, g⟩` after a
step, so rules and tactics work unchanged inside a loop. A loop is proved by coinduction, at the
Lean level (`lwp_cofix`, `lwp_cofix_indexed`) or in the proof mode (`lwp_coind`). Rejected:
- the hypothesis as a type-class parameter (definitions that store `lWP` would depend on it);
- a step token, or a hypothesis `□ (H -∗ H)` (not monotone);
- listing a loop's configurations for plain coinduction (it defeats the step tactics);
- a judgment with rules only for values, updates and bind (a pure step in a loop body needs
  every rule).

**D7 Trace specifications are trace properties.** Since `|==> ⌜φ⌝ ⊢ ⌜φ⌝`, a record concludes a
pure fact about the run and keeps its resources. The internal reading `Trace → IProp`, `TrIProp`,
saved readings and satisfiability go. With them goes the guarded recursion between records and
the one-step property, which becomes a well-founded induction on ranks (§3).

**D8 Scope and order.** Core, HeapLang and its examples came first, then the tests, the crash
registry, Budget and ToyMach.

**D9 No `TrSpec`.** A specification is a `TrProp (EventCfg Expr State Event)`. `TrSpec`,
`.external`, `Complete`, `Instant`, `cast` and the `ₛ` notations are deleted. Statements use the
`ₜ` notations and the atoms of `Trace/StateAtom.lean`, and `⊑ₛ` is `⊆`. An abbreviation `TrSpec`
with `ₛ` notations over `TrProp` can be added back without touching a proof (Q6).

**D10 The invariant state beside the model's ghost state.** `ModelGS` does not contain the
invariant state, and updates and judgments take `[InvGS GF]`, the interpretation of the
application labels. Cost: the class in section headers, and `omit` lines where a theorem states
no update (Q21). Not taken: the interpretation as a field of `WorldSig`, which changes the
closed-world construction (Q21).

**D11 Stored code is a floor.** A specification kept in an invariant of rank `r` is the floor at
`r` of an ordinary judgment (§4). The floor fits at `r` whatever the judgment opens or registers,
so the judgment runs at the thread's invariant state and temporal layer, and the receiver uses
it after `floor_elim`. Rejected: judgments over a cut of the invariant state, which open only the
invariants below a rank, need a lift to the thread's state and a registry of their own.

**D12 A library is an interface.** Next to `lWP⟨r, g⟩` there is `lwpI s J r g`, the judgment
against an interface `J` of operations given by their specifications (§4), and `lwpI s ∅ r g` is
`lWP⟨r, g⟩`. A library can state its operations as an interface (the ticket lock, the task
queue); its clients are proved against it and linked with the implementation. The task queue
needs it: a task that puts its successor calls `putTask` through the interface, without the
queue's handle (Q29).

**D13 The guarantee at an explicit rank.** `P ⊨ₜ[s] G` is the primitive, and `P ⊨ₜ G` is it at
the rank found for `P`. The rules at one rank have no rank side condition, inference compares
ranks only at the temporal formulas, and the adequacy theorems have forms that take the rank
(§4).

## 3. Layer by layer

**Init, Prelude, Temporal, Algebra.** These are unchanged, except that
`Temporal/TracePropRules.lean` gains `always_iff`, `until_iff` and `until_next`, and a comment of
`Algebra/OCM.lean` changes.

**BaseLogic.**
- New: `IProp.lean` (`WorldSig`, `IProp`, `IPropAt`, `ElemG`, and the library's rank vocabulary
  and floor re-exported: `HasRank.fits_of_le`, `HasRank.of_eq`, `Rank.max_of_lt`, `RankLe`,
  `FitsBelow`, `floor`, `floor_intro`, …); `ClosedWorld.lean`.
- Restated: `FUpd.lean` (§1); `Invariants.lean`, now the library's rules re-exported with
  `floor_inv` and `not_fits_inv`; `CInvariants.lean`; the ghost libraries and `Model/*.lean`,
  where `Timeless` instances become rank-zero instances and `mupd n P := lfp (mupdPre n) P`.
- Gone: `LaterCredits.lean`, `LaterPersistent.lean`, `RUpd.lean`, `Satisfiable.lean`; `inv_iff`,
  `inv_alter`, `inv_combine`, `inv_split` (§1); `fupd_mask_frame_right_strong`.

**ProgramLogic.**
- Unchanged: `Language.lean`, `Configuration.lean`, `Fairness.lean`.
- Restated:
  - `Notation.lean`: `Lwp` gains the type of hypotheses and `noHyp`; new notations
    `lWP⟨r, g⟩ …` and `l⟨r, g⟩{{{ … }}}`.
  - `WeakestPre.lean` (D6): `lwp_ind`, `lwp_ind_strong`, `lwp_credit_later*` and `isExcept0Lwp`
    are gone; `lwp_unfold`, `lwp_step_intro`, `lwp_base`, `lwp_plain`, `lwp_hyp_mono`,
    `lwp_cofix`, `lwp_cofix_indexed`, `lwp_coind`, `lwp_coind_gen`, `lwp_coind_gen_le`,
    `lwp_coind_le` and `lwp_coind_plain` are new.
  - `Lifting.lean`, `EctxLifting.lean`: step rules at `⟨r, g⟩`, with no credit argument.
  - `OblForest*.lean`, `OwnedActions.lean`.
  - `HistoryInterp.lean`: `StateInterpRank`, which says the state interpretation has rank zero,
    so that a guarantee has a rank.
  - `TemporalClass.lean`, `TemporalRegistry.lean`: first-order entries `RegEntry I C`
    (`.mark`, `.always s N G`, `.until s N k G₁ G₂`) with `RegEntry.rank`, and the base
    `regBase q m`, a prefix of the registry owned in fractions.
- New:
  - `Coind.lean`: the tactic `lwp_coind as IH generalizing …` (`tac_lwp_coind`).
  - `Interface.lean`: interfaces `lwp.Iface`, the judgment `lwpI` against them, client code
    `lwp.client`, linking (`lwpI_link`, `lwpI_link_union`, `lwpI_link_closed`) and coinduction
    (`lwpI_cofix`, `lwpI_cofix_indexed`) (§4).
  - `Call.lean`: the specification of an operation `lwp.CallSpec`, its interface `.iface`, the
    rule of a call `lwp_call`, and `lwp.CallSpec.Implements` with its link (§4).

These are the changed lines of the step rule `lwp_pure_step` (`Lantana/ProgramLogic/Lifting.lean`):

```diff
-    (n : Nat) (o : Fuel) (E' : CoPset) {φ : Prop} {e₂ : Expr}
+    (n : Nat) (hn : 0 < n) (E' : CoPset) {φ : Prop} {e₂ : Expr}
-          (thCarriers i G -∗ Wit.creds R -∗ alc iprop(£ₒ o ={E',E}=∗ |={E}=>m P)))) n
-      iprop(ς i e₂ -∗ |={E}=>m lWP e₂ @ s; i; E {{ Φ }})
-      ⊢ lWP e₁ @ s; i; E {{ Φ }} := by
+          (thCarriers i G -∗ Wit.creds R -∗ |={E',E}=> |={E}=>m P))) n
+      iprop(ς i e₂ -∗ |={E}=>m lWP⟨g, g⟩ e₂ @ s; i; E {{ Φ }})
+      ⊢ lWP⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
```

**Trace.** `StateAtom.lean` is unchanged. Restated:
- `Guarantee.lean`: certificates are persistent propositions (`cert`) kept in the `bundle`. The
  storable record is `recordAt s G n := floor s (record s G n)`. `P ⊨ₜ[s] G` (`guarAt`) concludes
  `recordAt s G n`, and `P ⊨ₜ G` (`guar`) is it at the rank of `[HasRank P s]`.
  `TrProp.canonAt s Q` is taken at the rank `s`, and `TrProp.canon Q` at the rank found for `Q`.
- `GuaranteeRules.lean`: the rules at one rank (`guarAt_sep`, `guarAt_or`, `guarAt_mono`, …),
  with no rank side condition, then the rules at the rank found, with rank side conditions
  (`guar_mono (hst : s ≤ t)`, `guar_sep`, `guar_or`, `guar_mono_rank`), and `guar_packed` over
  `IPropAt GF s`.
- `TemporalFormula.lean`: the ranks of the formulas, and the class `TemporalRegister` (a temporal
  layer that registers entries of every rank). The ranks are:
  - `alwaysI N P`: `Rank.succ s`;
  - `untilI N k q P Q`: `Rank.succ (Rank.max r r')`;
  - `finallyI N k q Q`: `Rank.succ r'`;
  - `untilIDone k Q`: `r'`.
- `TemporalFormulaRun.lean`: the one-step property `sysStep_sysOf` by induction on ranks;
  `always_run`; `until_run` by induction on the measure of the obligation. The guarantee of a
  formula at the rank `t` needs the rank of its content to be below `t` (`guarAt_alwaysI_valid`).
- `TemporalFormulaRules.lean`: `untilIGuar_discharge_lc` becomes `untilIGuar_discharge_mupd`. The
  other rules that lost a credit premise keep their names.
- `GuaranteeRec.lean`: guarantees of fixpoints of trace properties (`guar_gfp_coind`,
  `guar_gfp_canon`, `guar_lfp_rank`, `guar_lfp_fold`; before: `guar_nu_*`, `guar_mu_*`).
- `CrashRegistry/`: `Spec Expr State Event Tag s` reads at rank `s`. `promisePers S k t P Q`
  takes `P Q : IPropAt GF s` and has rank `Rank.succ s`. `opened`, `later_content_elim` and
  `later_content_intro` are gone.
- `Adequacy/`: the theorem shown below and its siblings (`lwp_adequacy_safety`,
  `lwp_adequacy_temporal_safety`, `lwp_adequacy_temporal_notStuck`), and their forms at an
  explicit rank (`lwp_adequacy_temporal_at`, …). `threadsRun_safety` is now proved by induction
  on steps. The satisfiability lemmas `iPropSat.*` and `safetyIrisTrI*` are gone; the proof ends
  with `fupd_soundness_emp`.

New: `GuaranteeInfer.lean`, inference at one rank, in place of `trSpecOf` and `trOf`: the
classes `GuarOfAt s P G` (inference) and `IntoGuarAt s P G` (checking). The instances for the
connectives pass the rank to the parts; those of the temporal formulas take `RankLe` side
conditions, which closed worlds decide. Gone: `TrIProp.lean`, `TrSpec.lean`, `TrSpecModel.lean`,
`TrSpecFixpoint.lean`, `UntilChain.lean` (§6).

`GuaranteeSaved.lean` is restated over the tower's ranked saved propositions, for a world whose
application labels include them (`[SavedLabel GF.U]`, decoded trivially by the interpretation:
`[SavedDec InvGS.interp]`). `savedGuar k P G := savedProp k P ∗ (P ⊨ₜ G)` has rank `Rank.succ s`
for `P` of rank `s`; `savedGuar_alloc` is a fancy update, because allocating a name needs world
satisfaction; `savedGuar_agree` concludes `⌜P = Q⌝`. `requestMapInv s γm G` takes the bound `s`:
a request's formula is a proposition of rank at most `s`, where before it was any proposition.
The closed worlds of the examples have no labels, so the file is exercised at a world with saved
labels in `LantanaTest/GuaranteeSaved.lean` (§7, Q24).

Before, the record was `record G n := recordTrI G.internal n`, where `recordTrI` is the guarded
fixed point of `recordPre`. Its body concluded the internal reading `f ⟨n, τf⟩ : IProp GF` from
`sysStepPre tg Sys` and `bundlePre tg l n`, both of which mention the record. Now (binder types
elided):

```lean
def record (s : GF.I) (G : TrProp (EventCfg Expr State Event)) (n : Nat) : IProp GF :=
  iprop(□ ∀ (Sys : SysT Expr State GF) (l …) (h …) (g …) (v : Nat) (Ω Ω' : Obligations)
      (W …) (FW …) (τf …) (sched …) (γ …) (δ …) (σ : State) (tp : ThreadPool Expr),
    sysStep s Sys -∗ ⌜OblStep γ n Ω Ω' ∧ FairRunAt τf sched γ δ h (n + 1) Ω' W FW⌝ -∗
    bundle s l n τf -∗
    historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω' W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗ Sys (n + 1) σ tp -∗
    |={⊤}=> ⌜G ⟨n, τf⟩⌝)
```

The changed lines of `lwp_adequacy_temporal` (`Lantana/Trace/Adequacy/Temporal.lean`):

```diff
-    [EvContext Expr Ectx] [Crash Expr State Event Val] {GF : BundledGFunctors}
+    [EvContext Expr Ectx] [Crash Expr State Event Val] {GF : WorldSig} [InvGS GF]
-    (σ : State) (tp : ThreadPool Expr) (G : TrSpec Expr State Event GF)
-    (R : TrProp (EventCfg Expr State Event)) (hGR : G.external ⊆ R)
+    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
+    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
     (hwp : ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
-      ∃ c : Fuel, ⊢@{IProp GF} |={⊤}=>
+      ⊢@{IProp GF} |={⊤}=>
-            (£ₒ c -∗
-              ([∗list] j ∈ List.range tp.length,
+            (([∗list] j ∈ List.range tp.length,
-              |={⊤}=>m ∃ P : IProp GF, (P ⊨ₜ G) ∗ P ∗
-                (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) :
+              |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
+                (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) :
```

The interpretation is the theorem's own. The proposition handed to the guarantee carries its
rank, so that the guarantee has one. `lwp_adequacy_temporal_at` takes the rank instead:
`∃ (s : GF.I) (P : IProp GF), (P ⊨ₜ[s] G) ∗ P ∗ …`.

**Budget.Core.** `Layer`, `Measure`, `Depth` and `Cost` are unchanged. `Fund.lean` and `Gas.lean`
give rank-zero instances in place of `Timeless`: `fund_hasRank`, `unit_hasRank`, `paid_hasRank`,
`seed_hasRank`, `gas_hasRank`, `clock_hasRank`.

**HeapLang, Budget.HeapLang.**
- Unchanged: `Syntax`, `Notation`, `Semantics`, `Instances`, `Fairness` and `Budget/HeapLang/Size`.
- `PrimitiveLaws.lean` states `l⟨r, g⟩{{{ … }}}` triples with `stepPost i G R`, which has no
  credit argument.
- In `ProofMode.lean`, `lwp_step` loses its `with H : c` clause.
- `TemporalLaws.lean` gives `instStateInterpRank`.
- The budget tactics (`gas_step`, `gas_pures`, `gas_fuel`, `gas_unit`) follow the same changes.
- The examples are in §5.

**ToyMach, Budget.ToyMach.** `Lang`, `Prog`, `Step`, `Shape`, `Spec`, `SpecBytes`, `Runs` and
`BytesLive` are unchanged. The weakest preconditions take the coinduction hypotheses last:
`wpHartAt γs g h i c B m (rh gh : lwp.Hyp Expr Val GF := ⊥)`, and likewise `wpHart`, `wpDevAt`,
`wpDev` and `wpPower`. Loops use `wpHart_coind`, `wpDev_coind`, `wpHartAt_coind`,
`wpDevAt_coind` and `wpPower_coind`, built on `lwp_coind_gen_le`. `ToyGF` is
`WorldSig.closed toyG`. `docs/toymach.md` describes the ported development. Budget.ToyMach
follows ToyMach file by file.

**Tests.**
- New: `Cameras`, `ClosedWorld`, `Coind`, `GuaranteeInfer`, `Interface`, `TraceCore`,
  `TraceRules`, `TraceRun`, `HeapLang/FlagInterface`, `HeapLang/Loops`, `HeapLang/TaskQueueUse`.
  `lake test` builds every file under `LantanaTest/`.
- Gone: `Credits`.
- Reduced and renamed: `TrSpec` is `TrProp` (existentials of trace properties) and `TrSpecModel`
  is `ModelAlloc` (the allocation of the model at a closed world).
- New with the ported files: `GuaranteeSaved`.
- Restated: the test languages `Events`, `Crash` and `CrashGroup`, with unchanged end-to-end
  statements (§5).

## 4. What a proof looks like now

**Ranks.** A predicate that is stored, put in a temporal formula or guaranteed gets a rank
instance, usually found by unfolding its definition (`Lantana/HeapLang/Examples/Flag.lean`):

```lean
instance flagInv_hasRank (l : Loc) (k : OblId) :
    HasRank (flagInv (GF := GF) l k) (Rank.succ Rank.zero) := by
  unfold flagInv; infer_instance
```

When search leaves a maximum it cannot simplify, the instance states the normal form and proves
the equation. For example, `mainRes_hasRank` (`Lantana/HeapLang/Examples/FlagFork.lean`) ends with
`exact HasRank.of_eq (Rank.max_of_lt (Rank.lt_succ_iff.mpr (Rank.le_succ _)))`.

At a closed world the ranks are ordinals, and a numeral is neither `Rank.zero` nor `Rank.succ _`
for instance search. The number of a finite rank built from numerals, `Rank.zero`, `Rank.succ`,
`+`, `max` and `Rank.max` is computed by instance search (`Lantana/BaseLogic/ClosedWorld.lean`):

```lean
class RankValue (a : (closed G).I) (n : outParam Nat) : Prop where
  eq : a = Ordinals.Ordinal.ofNat n
```

`rankEq_max` turns a maximum of finite ranks into a numeral, `rank_decide` decides `≤`, `<` and
`=` between finite ranks, and `RankLe.closed` gives the `RankLe` side conditions of guarantee
inference.

**Loops.** `lwp_coind as IH generalizing …` replaces `iloeb`. After a step the goal is at
`⟨g', g'⟩`, where the hypothesis is usable at once, so `IH` closes it without a credit
(`loop_spec`, `Lantana/HeapLang/Examples/NonstrictMove.lean`):

```diff
-  iloeb as IH generalizing %r
+  lwp_coind as IH generalizing %r
-  lwp_step HT HG HF with Hc : 1
+  lwp_step HT HG HF
   lwp_expr_simp
-  iapply lwp_credit_later $$ Hc
-  inext
-  iapply IH $$ HT HK HG Fr'
+  iapply IH $$ %r' HT HK HG Fr'
```

A loop over a family of configurations is proved at the Lean level by `lwp_cofix_indexed` (and
`lwpI_cofix_indexed` against an interface), whose hypothesis on the new `g'` is an entailment.

**Opening an invariant** gives its body, so the credits that stripped the later go, along with
the steps that split them (`Flag.set_spec`, `Lantana/HeapLang/Examples/Flag.lean`):

```diff
-  lwp_step HT HG HF with Hlc : lc +ₕ 1 +ₕ 1
-  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc2⟩
-  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc1⟩
+  lwp_step HT HG HF
   imod Hacc with ⟨Hinv, Hclose⟩
-  iapply lwp_credit_later $$ Hc1
-  inext
   unfold flagInv flagTk
```

**Guarantees at a rank.** `P ⊨ₜ[s] G` (`Lantana/Trace/Guarantee.lean`) gives, from `P`, the
history and the model, the record of `G` at the rank `s`. The rules at one rank have no rank side
condition (`guarAt_sep`, `guarAt_or`, …). A rank comparison appears where a temporal formula
holds a content of a lower rank (`Lantana/Trace/TemporalFormulaRun.lean`):

```lean
theorem guarAt_alwaysI_valid {G : TrProp (EventCfg Expr State Event)} (hst : s < t)
    (hG : ⊢ P ⊨ₜ[s] G) : ⊢ alwaysI (Expr := Expr) (State := State) N P ⊨ₜ[t] □ₜ G
```

Inference is at one rank too (`Lantana/Trace/GuaranteeInfer.lean`): `GuarOfAt s P G` infers `G`
from the shape of `P`, and `IntoGuarAt s P G` checks a given `G`. The instances for the
connectives pass `s` to the parts unchanged, and those of the temporal formulas compare the rank
of their content with `s` (`RankLe`). An example proves the guarantee of its initial resources by
`IntoGuarAt.into_guar` (`FlagFork.guar_mainRes`); the instance of a definition at the ranks above
its own comes from `GuarOfAt.mono_rank` or `IntoGuarAt.mono_rank`.

**Adequacy corollaries.** The premise binds no fuel, and the proposition handed over is packed
with its rank (`FlagFork.main_adequacy`):

```diff
-  refine ⟨2, ?_⟩
-  iintro Hc HG -
+  iintro HG -
-  iexists mainRes 0 μ
+  iexists _, ⟨mainRes 0 μ, HasRank.fits⟩
```

**Storing code: the floor.** A specification kept in an invariant of rank `r` is the floor at `r`
of an ordinary judgment. A task of `Lantana/HeapLang/Examples/Handoff.lean` is the judgment `lWP`
of `f a` with a fixed postcondition (`taskAt ℓt μ f a K`), and the cell stores its floor at the
task rank `rt`:

```lean
def isTask (ℓ : Layer) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(∃ ℓt : Layer, ⌜ℓt < ℓ⌝ ∧ ∃ μ : Measure, floor rt (taskAt ℓt μ f a K))
```

The floor fits at `rt` whatever the judgment opens or registers, and the task's private resources
are inside it. The client proves it by `imodintro`, which leaves the judgment as the goal when
every hypothesis has a rank at most `rt` (`HandoffClient.isTask_set`, whose context holds the
flag's token, `oblKids k ∅` and the flag's handle). The receiver eliminates the floor with `imod`
and runs the judgment with `lwp_plain` and `lwp_wand`. The task of `HandoffFlagStableClient`,
`FlagStable.set`, registers `alwaysI valueN (x ↦ 1)`, at the thread's temporal layer like any
other code. A task cannot hold the handle of the invariant that stores it: the handle has rank
`Rank.succ rt` and does not fit at `rt` (`not_fits_inv`).

**A library as an interface.** An interface `J : lwp.Iface Expr Val GF` is a monotone operator on
the families of judgments `lwp.Hyp Expr Val GF` (functions of `(i, E, e, Φ)`). The judgment
against `J` steps by a step of the program or by an operation of `J`
(`Lantana/ProgramLogic/Interface.lean`):

```lean
def lwpI (s : Stuckness) (J : lwp.Iface Expr Val GF) (r g : lwp.Hyp Expr Val GF) :
    lwp.Hyp Expr Val GF :=
  Lattice.gpaco (preI s J) lwp.clo r g
```

`lwp.client s J := lwpI s J ⊥ ⊥` is client code against `J`, and `lwpI s ∅ r g` is `lWP⟨r, g⟩`
(`lwpI_empty`). A client is proved with the rules and tactics of `lWP` at `lWP⟨X, X⟩` with
`X = lwpI s J r g` (`lwp_lwpI_self_apply`). An operation is given by its specification
`C : lwp.CallSpec Expr Val GF` (`Lantana/ProgramLogic/Call.lean`): the arguments, the call, the
masks, a precondition `pre X a i` in which the family `X` stands for client code, and a
postcondition. `C.iface` is the interface with the one operation, and `lwp_call` is the rule of a
call at any interface that contains it (`lwp.Iface.Sub`, by instance search). Linking turns
client code against `J` with a persistent `R` into client code against `J'`, here `∅`, the plain
`lWP` (`lwpI_link_closed`), when every operation of `J` is implemented: `C.Implements s R X`
says that under `R` the plain judgment proves the triple of `C`, and
`lwp.CallSpec.Implements.link` discharges the obligation of `lwpI_link` with it.

The task queue stores a task as the floor at `r` of its judgment in a family `X`
(`Task.isTask r X ℓ f a K`, `Lantana/HeapLang/Examples/Task.lean`), and its specifications hold
for every `X`. Its tasks are client code against the interface of its own `putTask`
(`putCall r ql ℓ`, whose precondition is that of `putTask_spec` without the queue's handle;
`taskQ r ql ℓ`), and the handle is the `R` of the link (`Lantana/HeapLang/Examples/TaskQueue.lean`):

```lean
theorem taskQ_link (ql : Val) (γ : QueueName) (ℓ : Layer) {i : ThreadId} {E : CoPset} {e : Exp}
    {Φ : Val → IProp GF} :
    isTaskQueue r ql γ ℓ ∗ taskQ r ql ℓ (i, E, e, Φ) ⊢
      lWP e @ Stuckness.NotStuck; i; E {{ Φ }}
```

A task that puts its successor into the queue that stores it calls `putTask` through the
interface (`lwp_call`), so its judgment does not hold the queue's handle. The reentrant task of
`TaskQueueClient` is client code at every argument by coinduction (`decrReentrant_taskQ`, by
`lwpI_cofix_indexed`), which replaces the Löb induction of the original. The ticket lock is also
an interface (`TicketLock2Iface.lean`), with a client and a contended client proved against it
and linked (`TicketLock2IfaceClient.lean`, `TicketLock2IfaceContended.lean`).

**Workarounds.**
- A maximum that search does not simplify: `HasRank.of_eq`, as above.
- A guarantee inferred for a large proposition can exceed the default size of an answer of
  instance search (128 nodes; a `finallyI` leaf costs about 40). The proof then infers a named
  part first, as a local instance (`have : IntoGuarAt s flagAndQueue G := inferInstance` in
  `TaskQueueClient.guar_mainRes`), and the final search uses it as a leaf.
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
and `ticketLockClient_liveness_safety`; the interface clients state them, and `main_spec` and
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
2. Ranks on resources, so that they can be stored. `flagInv` and `flagTk` have rank
   `Rank.succ Rank.zero`, and `isFlag` has rank `Rank.succ (Rank.succ Rank.zero)`. The ranks of
   formulas are listed in §3.
3. Propositions handed to a guarantee are quantified at a rank. The adequacy premises and the
   `init` lemmas of the test languages conclude `∃ (s : GF.I) (P : IPropAt GF s)`, and the
   premises of the forms at an explicit rank `∃ (s : GF.I) (P : IProp GF)` with `P ⊨ₜ[s] G`.
   `CrashRegistry.promise_create` takes `[HasRank P r] [HasRank Q r'] (hr : r ≤ s) (hr' : r' ≤ s)`.
4. The rank of what a library stores is a parameter, and stored tasks change form:
   - `Handoff.isHandoff rt` has rank `Rank.succ rt`. Its stored task is the floor at `rt` of a
     judgment with a fixed postcondition, where it was a resource `P` and a Texan triple from `P`.
   - `TaskQueue.isTaskQueue r ql γ ℓ` has rank `Rank.succ (Rank.succ r)`. It is
     `isTaskQueueOf r (taskQ r ql ℓ) ql γ ℓ`, the queue whose tasks are client code against its
     `putTask`. `putTask_spec`, `runTask_spec`, `worker_spec` and `init_spec` hold for every
     family `X` of tasks (`isTask r X ℓ f a B`, `isTaskQueueOf r X ql γ ℓ`), and those that run a
     task ask that `X` runs with the queue's handle (`Runs r X ql γ ℓ`).
   - `HandoffClient.taskRank GF` and `TaskQueueClient.taskRank GF` are
     `Rank.succ (Rank.succ Rank.zero)`, the rank of `isFlag`, and the task ranks of the two
     variants over the stable flag are one more.
   - `Queue.isQueue` takes `[∀ v B, HasRank (φ v B) s]` and has rank `Rank.succ (Rank.succ s)`,
     and the element predicate of `Queue.init_spec` may depend on the queue:
     `φ : Val → Val → OblIds → IProp GF`, with `isQueueInit ql γ (φ ql)` in the postcondition.
5. Section headers read `[InvGS GF] [ModelGS Idx GF] …` (D10).
6. Specifications are `TrProp`: `.external ⊆` becomes `⊆`, and `□ₛ` becomes `□ₜ`.
7. ToyMach:
   - The weakest preconditions take `(rh gh : lwp.Hyp Expr Val GF := ⊥)`.
   - `wpHartAt_discharge` and `wpHartAt_halt_discharge` ask for `[HasRank R Rank.zero]`.
   - `toy_start` concludes `∃ (s : GF.I) (P : IPropAt GF s)`.
   - `toy_adequacy` loses `(c : Fuel)` and `£ₒ c`, and takes `G : TrProp …` with `hGR : G ⊆ R`.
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
An invariant's content has a rank below its handle, so a formula that contains itself has no
rank. Gone: `nest`, `renew`, `nestBody`, `nestTrSpec`, `nestPre`, `renewTrSpec`, `renewPre` and
their lemmas. Kept, as facts about traces: `TrProp.gfp_renewBody_subset` and
`TrProp.eventually_subset_gfp_renewBody`.

**`TrSpecFixpoint.lean`** goes with `TrSpec` (D9). Fixpoints of trace properties are `TrProp.gfp`
and `TrProp.lfp` (`Lantana/Temporal/Trace.lean`), with the rules of `GuaranteeRec.lean`.

**`UntilChain.lean`.** Its chained until recursed over all smaller fuels, so it has no rank, and
nothing used it.

**Except-0 state facts.** `StateFactExcept0`, `StateEventsFactExcept0`, their instances, and the
rules `guar_state_except0` and `guar_stateEvents_except0` are deleted: they are unsound when
`◇ P` is `True`. `StateFact` and `StateEventsFact` stay.

**Internal-reading examples.** `naive_imp_rule_unsound` and `trSpec_imp_true_false_empty` were
about the in-logic reading of an implication of specifications, which no longer exists.
`example_higher_order` is kept, restated over `P : IPropAt GF s`.

**Other.**
- `inv_iff`, `inv_alter`, `inv_combine`, `inv_split` (§1).
- `fupd_mask_frame_right_strong` (§3).
- `lwp_ind`, `lwp_ind_strong` and the credit rules of `lWP`.
- `iPropSat.*` and `safetyIrisTrI*`.
- `opened`, `later_content_elim` and `later_content_intro` of the crash registry.
- `LantanaTest/Credits.lean`.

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
- Q7. A guarantee has a rank only if the state interpretation has rank zero (`StateInterpRank`,
  with instances for HeapLang and ToyMach). A language whose state interpretation holds
  invariants is out of scope. Recommended: keep.
- Q8, Q9. The adequacy premise quantifies over `∃ (s : GF.I) (P : IPropAt GF s)`, and the forms
  at an explicit rank over `∃ (s : GF.I) (P : IProp GF)` with `P ⊨ₜ[s] G`. Recommended: keep.
- Q11. Only `untilIGuar_discharge_lc` is renamed. The except-0 rules and the internal-reading
  examples are deleted (§6). Recommended: keep.
- Q12. `TrProp.canon Q` depends on the rank found for `Q`; `TrProp.canonAt s Q` takes the rank.
  Recommended: accept and document.

**The invariant state.**
- Q21, Q23. These cover `[InvGS GF]` beside `[ModelGS Idx GF]` (D10) and the interpretation as a
  field of `WorldSig`. Recommended: keep the class, and leave the field for a later cleanup.

**Stored specifications and libraries.**
- Q15, Q16, Q18. The task rank is a parameter of `Handoff`, the rank of the tasks a parameter of
  `TaskQueue`, and both are numerals in clients. `Queue`'s element resource uses the instance
  form `[∀ v B, HasRank (φ v B) s]`, not `IPropAt`. Recommended: keep.
- Q29. One judgment or two. `lwpI s J r g` exists next to `lWP⟨r, g⟩`, not in place of it, and
  `lWP⟨r, g⟩` is `lwpI s ∅ r g` (`lwpI_empty`). The interface could be a parameter of `lWP`: its
  definition, every rule, the notation and the goal recognizers of the tactics would change, and
  the rules that hold only at `∅` (the unfolding, the inversions at a value, `lwp_coind_plain`,
  adequacy) would need a restriction. Default: two judgments.
- Q31. The until allocator's shape. `untilI_alloc` returns, with the new obligation, a
  continuation that takes the formulas `P` and `Q` and three instance arguments (`HasRank P r`,
  `HasRank Q r'`, `RankEq (Rank.max r r') m`), which callers pass as `%inferInstance`; `Obl.new`
  followed by `untilI_init` needs none. Default: the allocator as it is, at its 66 calls.
- Q34. The handoffs (plain and budget) keep their own `taskAt` and `isTask` next to those of
  `Task.lean`, which take the family `X`, and `Task.Budgeted.taskAt X Lt d f a K` is
  `Task.taskAt X Lt d.unit f a K` by `rfl`. One definition could serve the four, the handoffs
  using `Task.taskAt` at `lwpFamily`. Default: four definitions.

**Ranks.**
- Q30. The field `WorldSig.I`. Every world signature carries its rank order, and the closed worlds
  take `Ordinals.Ordinal.{u}`. Removing the field would make the ranks of every world the
  ordinals: it removes one field and shifts the universes of the worlds, no statement gets
  simpler, and generic theorems lose their polymorphism in the ranks. Default: the field is
  kept.
- Q32. Floors in the registries. The temporal registry's entries (`regEntryInterp`) and the crash
  registry's promises (`promisePers`) keep propositions with a rank (`{P : IProp GF // Fits s P}`,
  `IPropAt GF s`). They could keep the floor at `s` of any proposition, which needs no pair
  `⟨P, HasRank.fits⟩` and no instance argument. Default: propositions with a rank.

**Boundaries.**
- Q10. `UntilChain` is deleted, and `GuaranteeSaved` is ported over ranked saved propositions
  (§3). Recommended: keep.
- Q24. `GuaranteeSaved` needs a world with saved labels, and the closed worlds have none. Nothing
  in `BaseLogic/` or `Trace/` assumes a closed world, but the rank arithmetic (numerals, `max`,
  `RankValue`, `rank_decide`) is stated only for `WorldSig.closed G`. The option is a signature
  `WorldSig.labelled G U` in `ClosedWorld.lean`, with `closed G` its case without labels.
  Recommended: add it when an example stores saved propositions.
- Q22. `Paradox.lean` (§6) has four options:
  - (a) leave it partial;
  - (b) replace it by the one-thread refutation of the step law without fuel;
  - (c) write the two-thread refutation of the restated rule;
  - (d) remove it and explain in the documentation why the paradox does not arise.

  Recommended: (b), with a paragraph on why later credits made the original subtle.
- Q28. The library under `no-step-index/` is a fork of that of `agent/no-step-index-proto`, with
  `Ghost/` and `Mask/` added for the port and the floor, `RankLe` and `Fixpoint/Simulation.lean`
  taken from the prototype. That branch has moved on (its program logic is in other files, with
  interfaces and linking of its own). Default: not merged.
- Q33. Pruning the library. Lantana does not import the library's own judgment (`Program/*`), its
  examples (`Examples/*`), the files of note 3 (`Fixpoint/Antitone.lean`, …) or
  `Tower/WeakestPre.lean`, `Tower/Adequacy.lean`, `Tower/Block.lean`; they build as part of
  `NoStepIndex` and back `no-step-index/README.md`. Default: kept.

**Smaller findings.**
- Specialisation does not synthesise instance arguments of a hypothesis, so they are passed by
  hand: 208 times as `%inferInstance` (e.g. `Lantana/HeapLang/Examples/HandoffClient.lean`).
  Continuations at `IPropAt`, or a specialisation pattern that synthesises them, would remove
  these.
- Ranks have no normal form. Normalising instances were tried and reverted. The lemmas
  `Rank.succ_lt_succ_iff`, `Rank.succ_le_succ_iff` and `Rank.max_succ_succ` remain.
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
  - `GhostMapP.lean` and `MonoListP.lean` duplicate the library's `Ghost/Lib/`.
- Outside the build: the prototypes under `scripts/fuel-study/` and `scripts/no-step-index/`
  were written against the step-indexed library. `docs/performance.md` is a measurement of the
  step-indexed development and was not redone.

## 8. Numbers

Measured at the head of the port against `e26bde2`, from the repository root.

| | `e26bde2` | port |
|---|---|---|
| Lean files, lines in `Lantana/`, `LantanaTest/` | 276, 87637 | 290, 90032 |
| Lean files, lines in `no-step-index/NoStepIndex/` | 54, 19552 | 74, 24413 |
| `omit` lines in `Lantana/`, `LantanaTest/` | 112 | 207 |
| `%inferInstance` | 0 | 208 |
| `iloeb` | 44 | 0 |
| `lwp_coind as` | 0 | 24 |
| `sorry`, `admit`, `axiom`, `native_decide` (port: with the library) | 0 | 0 |

Every file under `Lantana/` is imported by the root, and `lake test` builds every file under
`LantanaTest/`. ToyMach's loops use `wpHart_coind` and its siblings rather than
`lwp_coind as`.

`git diff --shortstat e26bde2 HEAD`, by path:

| Paths | Files | Lines |
|---|---|---|
| `Lantana`, `LantanaTest` and their root files | 224 | +19145/−16743 |
| `no-step-index` | 76 | +5364/−445 |
| `scripts` | 3 | +31/−13 |

The commands for the first table, at the port (at `e26bde2`, the same through `git ls-tree` and
`git grep`):

```
git ls-files Lantana LantanaTest | grep '\.lean$' | wc -l
git ls-files Lantana LantanaTest | grep '\.lean$' | xargs cat | wc -l
git ls-files no-step-index/NoStepIndex | grep '\.lean$' | xargs cat | wc -l
grep -rEn "^\s*omit\b" Lantana LantanaTest --include=*.lean | wc -l
grep -ro "%inferInstance" Lantana LantanaTest --include=*.lean | wc -l
grep -rEn "^\s*iloeb\b" Lantana LantanaTest --include=*.lean | wc -l
grep -rEn "^\s*lwp_coind as\b" Lantana LantanaTest --include=*.lean | wc -l
grep -rEn --include=*.lean '\bsorry\b|\badmit\b|^\s*axiom\b|\bnative_decide\b' Lantana \
  Lantana.lean LantanaTest no-step-index/NoStepIndex | wc -l
```

`lake build --wfail`, `lake test`, `scripts/audit.sh`, `scripts/check-imports.sh` and
`scripts/naming/lint.sh` pass at the head of the port.

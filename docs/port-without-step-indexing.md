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
`outParam`) finds such a rank by instance search through the connectives, and `RankEq a b` lets
an instance compute a rank and simplify a maximum. `IPropAt GF r := {P : IProp GF // Fits r P}`
is what a statement quantifies over when the proposition is to be stored or guaranteed, because a
quantification over all of `IProp GF` fits at no rank. `floor s P` (`NoStepIndex/Tower/Floor.lean`)
is the greatest proposition below `P` that fits at `s` (`fits_floor`, `floor_elim`,
`floor_intro`). A proposition that fits nowhere, such as a record, is stored as its floor.

**Invariants at a rank.** `inv N P` needs `[HasRank P r]`. It is a tag at a name of rank `r` in
`↑N`, and the handle has rank `Rank.succ r` (`HasRank.inv`). Opening gives the body itself
(`NoStepIndex/Mask/Invariants.lean`):

```lean
theorem inv_acc {E : CoPset} {N : Namespace} {P : IProp I B U} [HasRank P r] [InDomain G r]
    (hsub : ↑N ⊆ E) : ⊢ inv N P ={E, E \ ↑N}=∗ P ∗ (P ={E \ ↑N, E}=∗ True)
```

The handle records its body exactly. No rule turns `inv N P` into `inv N Q` for `P ⊢ Q`, even
under an update (`not_inv_covariant`, `NoStepIndex/Examples/InvNotCovariant.lean`). Saved
propositions agree exactly: `savedProp k P ∗ savedProp k Q ⊢ ⌜P = Q⌝` (`savedProp_agree`).

**The invariant state.** Two classes (`Lantana/BaseLogic/FUpd.lean`): `InvGS GF`, the
interpretation of the application labels, and `InvDomain GF`, the names in the domain of world
satisfaction. The library's `NoStepIndex.InvGS` is the derived instance `InvDomain.invGS`. The
domains in use are `InvDomain.full` and `InvDomain.cut b`, the names of the ranks below `b`.
`FullDomain GF` says that every name is in the domain, and `InDomain GF r` that the names of rank
`r` are. A rule that opens an invariant of rank `r` asks for `InDomain GF r`, so it also holds
over a cut. An update over `InvDomain.cut b` fits at `Rank.max b r` when its postcondition fits at
`r` (`HasRank.fupd_cut`), so it can be stored. It lifts to every domain that contains the cut
(`fupd_lift_cut`, and `fupd_lift_cut_bracket` for an update that opens to `∅` and closes again).
Masks stay `CoPset` and namespaces stay `Namespace`. A mask stands for the names whose local part
it contains, at every rank (`Mask.names`).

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
`RankLe.closed`.

The library is described in `no-step-index/README.md` and, briefly, in
`docs/stratified-model-and-anchored-fixed-points-digest.md`. The trace layer's design is in
`docs/trace-without-step-indexing.md`.

| Step-indexed (`e26bde2`) | Now |
|---|---|
| `IProp GF`, `GF : BundledGFunctors` | `IProp GF`, `GF : WorldSig` |
| `▷`, `◇`, `Timeless`, `Laterable` | removed; `▷ P` is `True`, unused |
| `Timeless P` instances | `HasRank P Rank.zero` instances |
| later credits `£ₒ`, `£ₙ`, `alc`; `RUpd` | removed |
| `inv N P` for any `P`; opens to `▷ P` | `[HasRank P r] [InDomain GF r]`; opens to `P` |
| `inv_iff`, `inv_alter`, `inv_split`, … | none (`not_inv_covariant`) |
| `∃ P : IProp GF` where `P` is stored or guaranteed | `∃ (s : GF.I) (P : IPropAt GF s)` |
| `ModelGS` holds the invariant state | `[InvGS GF] [InvDomain GF] [ModelGS Idx GF]` |
| `lWP`, a least fixpoint; loops by `iloeb` | `lWP⟨r, g⟩` (gpaco), `lWP` its gfp; `lwp_coind` |
| `mupd` by `bi_least_fixpoint` | `mupd` by `lfp` |
| `TrSpec` (two readings), `ₛ`, `.external` | `TrProp (EventCfg Expr State Event)`, `ₜ` |
| `record G n`, a guarded fixed point | `record s G n`, a pure conclusion; `recordAt` |
| `P ⊨ₜ G` for any `P` | `P ⊨ₜ G` at the rank of `[HasRank P s]` |
| registry entries with saved readings | first-order `RegEntry` with a rank |
| adequacy: `∃ c : Fuel`, `£ₒ c`, `∃ P : IProp GF` | `∃ (s) (P : IPropAt GF s)` |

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
The domain is carried by a class, so a cut is a local instance and no rule gains a parameter.
Rules ask for `InDomain GF r` at the ranks they open, so they hold over a cut as stated.
`BIFUpdate` is not instantiated (§1).

**D5 No later, no credits.** `▷`, `◇`, `£`, `alc`, `RUpd`, `Timeless`, `Laterable` and the credit
arguments of specifications are removed rather than kept as vacuous. `▷ P` is `True` here, and a
vacuous credit would add premises that carry nothing.

**D6 `lWP` is a greatest fixed point** of `lwp.pre`, while the model update `mupd` stays a least
one. Liveness never rested on `lWP` being least: it rests on the progress round of every step.
`lWP⟨r, g⟩` is generalized parameterized coinduction (`gpaco`, `NoStepIndex/Fixpoint/GPaco.lean`)
up to bind, weakening, model updates and custody of the state interpretation. `r` is usable at
once (`lwp_base`), `g` after a step (`lwp_step_intro`), and `lWP` is the case without hypotheses
(`lwp_unfold`). Every rule that concludes `lWP` holds at any `⟨r, g⟩`, with `lWP⟨g, g⟩` after a
step, so rules and tactics work unchanged inside a loop. Rejected:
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

**D10 The invariant state beside the model's ghost state.** `ModelGS` no longer contains the
invariant state, and updates and judgments take `[InvGS GF]`. With the invariant state inside
`ModelGS`, a hypothesis written outside a cut did not unify with what the rules inside it ask
for (`iexact: cannot unify Flag.isFlag x k ℓ and Flag.isFlag x k ℓ`). Component instances at the
leaves did not help, because the proof mode unifies at reducible transparency. Cost: the class
in section headers, and `omit` lines where a theorem states no update (Q21). Rejected: an
unfolding equation per predicate, the user's included, with a tactic that retypes hypotheses at
a cut.

**D11 The domain beside the interpretation; records at the full domain.** `InvGS GF` is the
interpretation and `InvDomain GF` the domain. Only updates and judgments take the domain, and a
cut replaces it (`letI := InvDomain.cut b`). `physStep`, `sysStep` and `record` state their
updates at `InvDomain.full`, for two reasons. A record's premise is contravariant, so a record
over a cut and one over the full domain do not imply each other. And the step a record is given
comes from the running program, at the full domain. As a result, temporal formulas, guarantees
and the registry are the same propositions inside a cut, guarantee lemmas take no domain
hypothesis, and `lwpCut b …` takes no domain: a stored specification does not depend on where it
is stated. Not taken: the interpretation as a field of `WorldSig`, which changes the closed-world
construction (Q23).

## 3. Layer by layer

**Init, Prelude, Temporal, Algebra.** These are unchanged, except that
`Temporal/TracePropRules.lean` gains `always_iff`, `until_iff` and `until_next`, and a comment of
`Algebra/OCM.lean` changes.

**BaseLogic.**
- New: `IProp.lean` (`WorldSig`, `IProp`, `IPropAt`, `ElemG`, and the library's rank vocabulary
  re-exported: `HasRank.fits_of_le`, `HasRank.of_eq`, `Rank.max_of_lt`, …); `ClosedWorld.lean`;
  `Model/Cut.lean` (`mupd`, `mprog`, `mcrash`, `mphys` over a cut have a rank and lift to larger
  domains: `mupd_lift_cut`, …).
- Restated: `FUpd.lean` (§1); `Invariants.lean`, now the library's rules re-exported;
  `CInvariants.lean`; the ghost libraries and `Model/*.lean`, where `Timeless` instances become
  rank-zero instances and `mupd n P := lfp (mupdPre n) P`.
- Gone: `LaterCredits.lean`, `LaterPersistent.lean`, `RUpd.lean`, `Satisfiable.lean`; `inv_iff`,
  `inv_alter`, `inv_combine`, `inv_split` (§1); `fupd_mask_frame_right_strong`, which fails over
  a cut with an empty domain.

**ProgramLogic.**
- Unchanged: `Language.lean`, `Configuration.lean`, `Fairness.lean`.
- Restated:
  - `Notation.lean`: `Lwp` gains the type of hypotheses and `noHyp`; new notations
    `lWP⟨r, g⟩ …` and `l⟨r, g⟩{{{ … }}}`.
  - `WeakestPre.lean` (D6): `lwp_ind`, `lwp_ind_strong`, `lwp_credit_later*` and `isExcept0Lwp`
    are gone; `lwp_unfold`, `lwp_step_intro`, `lwp_base`, `lwp_plain`, `lwp_hyp_mono`,
    `lwp_coind`, `lwp_coind_gen`, `lwp_coind_le` and `lwp_coind_plain` are new.
  - `Lifting.lean`, `EctxLifting.lean`: step rules at `⟨r, g⟩`, with no credit argument.
  - `OblForest*.lean`, `OwnedActions.lean`.
  - `HistoryInterp.lean`: `StateInterpRank`, which says the state interpretation has rank zero,
    so that a guarantee has a rank.
  - `TemporalClass.lean`, `TemporalRegistry.lean`: first-order entries `RegEntry I C`
    (`.mark`, `.always s N G`, `.until s N k G₁ G₂`) with `RegEntry.rank`, and the base
    `regBase q m`, a prefix of the registry owned in fractions.
- New:
  - `Coind.lean`: the tactic `lwp_coind as IH generalizing …` and `lwp_coind_gen_le`.
  - `Cut.lean`: `lwpCut`, `lwpCut_hasRank`, `fits_lwpCut`, the tactic `lwp_cut`, `ForkPostRank`
    and `TemporalInterp.empty`.
  - `CutLift.lean`: `lwp_lift_cut`, `lwp_lift_cut_wand`, `lwp_lift_cut_full`, `lwpCut_lift_cut`,
    and, for a cut with its own temporal layer, `mupd_lift_cut_layer`, `lwp_step_lift_cut_layer`
    and `lwp_lift_cut_layer`.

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
- `Guarantee.lean`: certificates are persistent propositions (`cert`) kept in the `bundle`.
  `physStep`, `sysStep` and `record` are at `InvDomain.full`. The storable record is
  `recordAt s G n := floor s (record s G n)`. `P ⊨ₜ G` takes the rank of `[HasRank P s]` and
  concludes `recordAt s G n`. `TrProp.canon Q` is taken at the rank found for `Q`.
- `GuaranteeRules.lean`: rank side conditions (`guar_mono (hst : s ≤ t)`, `guar_sep`, `guar_or`,
  `guar_mono_rank`), side conditions `RankLe` (the library's class,
  `NoStepIndex/Tower/RankLe.lean`), and `guar_packed` over `IPropAt GF s`.
- `TemporalFormula.lean`: the ranks of the formulas, and the class `TemporalRegister` (a temporal
  layer that registers entries of every rank in the domain). The ranks are:
  - `alwaysI N P`: `Rank.succ s`;
  - `untilI N k q P Q`: `Rank.succ (Rank.max r r')`;
  - `finallyI N k q Q`: `Rank.succ r'`;
  - `untilIDone k Q`: `r'`.
- `TemporalFormulaRun.lean`: the one-step property `sysStep_sysOf` by induction on ranks;
  `always_run`; `until_run` by induction on the measure of the obligation. The guarantee of a
  formula needs its rank to be above that of its content.
- `TemporalFormulaRules.lean`: `untilIGuar_discharge_lc` becomes `untilIGuar_discharge_mupd`. The
  other rules that lost a credit premise keep their names.
- `GuaranteeInfer.lean`: `TrProp.inferred P` and `guar_inferred` replace `trSpecOf` and `trOf`.
  `guarOf_sep` and its siblings take `RankLe` side conditions, which closed worlds decide.
- `GuaranteeRec.lean`: guarantees of fixpoints of trace properties (`guar_gfp_coind`,
  `guar_gfp_canon`, `guar_lfp_rank`, `guar_lfp_fold`; before: `guar_nu_*`, `guar_mu_*`).
- `CrashRegistry/`: `Spec Expr State Event Tag s` reads at rank `s`. `promisePers S k t P Q`
  takes `P Q : IPropAt GF s` and has rank `Rank.succ s`. `opened`, `later_content_elim` and
  `later_content_intro` are gone.
- `Adequacy/`: the theorem shown below and its siblings (`lwp_adequacy_safety`,
  `lwp_adequacy_temporal_safety`, `lwp_adequacy_temporal_notStuck`). `threadsRun_safety` is now
  proved by induction on steps. The satisfiability lemmas `iPropSat.*` and `safetyIrisTrI*` are
  gone; the proof ends with `fupd_soundness_emp`.

New: `RegistryCut.lean` (`regStateCut b`, the registry as the temporal layer of a judgment over
the cut at `b`: half of the base and, after it, only entries below `b`) and `CutReg.lean`
(`lwpCutReg`, §4). Gone: `TrIProp.lean`, `TrSpec.lean`, `TrSpecModel.lean`,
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
-    (hwp : ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
-      ∃ c : Fuel, ⊢@{IProp GF} |={⊤}=>
+    (hwp : ∀ [InvDomain GF] [FullDomain GF] [ModelGS Idx GF] [TemporalGS Expr State Event GF],
+      ⊢@{IProp GF} |={⊤}=>
-            (£ₒ c -∗
-              ([∗list] j ∈ List.range tp.length,
+            (([∗list] j ∈ List.range tp.length,
-              |={⊤}=>m ∃ P : IProp GF, (P ⊨ₜ G) ∗ P ∗
-                (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) :
+              |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
+                (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))) :
```

The interpretation is the theorem's own, and `hwp` holds at every full domain. The proposition
handed to the guarantee carries its rank, so that the guarantee has one.

**Budget.Core.** `Layer`, `Measure`, `Depth` and `Cost` are unchanged. `Fund.lean` and `Gas.lean`
give rank-zero instances in place of `Timeless`: `fund_hasRank`, `unit_hasRank`, `paid_hasRank`,
`seed_hasRank`, `gas_hasRank`, `clock_hasRank`.

**HeapLang, Budget.HeapLang.**
- Unchanged: `Syntax`, `Notation`, `Semantics`, `Instances`, `Fairness` and `Budget/HeapLang/Size`.
- `PrimitiveLaws.lean` states `l⟨r, g⟩{{{ … }}}` triples with `stepPost i G R`, which has no
  credit argument.
- In `ProofMode.lean`, `lwp_step` loses its `with H : c` clause.
- `TemporalLaws.lean` gives `instStateInterpRank` and `instForkPostRank`.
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
- New: `Cameras`, `ClosedWorld`, `Coind`, `CutPredicates`, `LwpCut`, `LwpCutLift`, `LwpCutReg`,
  `MUpdCut`, `TraceCore`, `TraceRules`, `TraceRun`, `HeapLang/Loops`, `HeapLang/TaskQueueUse`.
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

**Guarantees** of formulas are proved at a rank above the rank of their content, and that rank
inequality is given as an argument (`Lantana/Trace/GuaranteeInfer.lean`):

```lean
theorem example_dynamic_inv (G : TrProp (EventCfg Expr State Event)) :
    ⊢@{IProp GF} alwaysI (Expr := Expr) (State := State) N
      iprop(∃ P : IPropAt GF s, P.1 ∗ (P.1 ⊨ₜ G)) ⊨ₜ □ₜ G :=
  guar_alwaysI_valid (Rank.lt_succ s) (guar_packed s G)
```

**Adequacy corollaries.** The premise binds two more instances and no fuel, and the proposition
handed over is packed with its rank (`FlagFork.main_adequacy`):

```diff
-  intro _ _
-  refine ⟨2, ?_⟩
+  intro _ _ _ _
-  iintro Hc HG -
+  iintro HG -
-  iexists mainRes 0 μ
+  iexists _, ⟨mainRes 0 μ, HasRank.fits⟩
```

**Storing a specification over a cut.** A specification stored in an invariant of rank `b` or
more is a judgment over the cut at `b` with a fixed postcondition. There are two, which differ in
their temporal layer. `lwpCut b …` (`Lantana/ProgramLogic/Cut.lean`) has the empty layer
`TemporalInterp.empty`: the stored code registers no temporal formula. `lwpCutReg b …`
(`Lantana/Trace/CutReg.lean`) has the registry over the cut, so the stored code registers
formulas of the ranks below `b`:

```lean
def lwpCutReg [InvGS GF] [ModelGS Idx GF] [LantanaGS Expr State Event Val GF] (b : GF.I)
    (s : Stuckness) (i : ThreadId) (E : CoPset) (e : Expr) (Φ : Val → IProp GF) : IProp GF :=
  letI : InvDomain GF := InvDomain.cut b
  letI := regTemporalInterpCut (Expr := Expr) (State := State) (Event := Event) (GF := GF) b
  lWP e @ s; i; E {{ Φ }}
```

The rank of either is found by instance search (`lwpCut_hasRank`, `lwpCutReg_hasRank`: the
maximum of `b` and the rank of the postcondition). Fork postconditions have rank zero
(`ForkPostRank`). `lwpCut_lwpCutReg` turns a judgment that registers nothing into a registering
one at any larger cut. The registry over the cut holds half of a frozen base of the registry (the
prefix registered before the cut was entered, `regBase`) and, after it, only entries below `b`;
`regStateFull_open b` and `regStateFull_close b` bracket a lifted step. A registering judgment
cannot itself lift a registering judgment, since the inner cut would have to move the base it
holds half of (§7, Q25).

A task of `Lantana/HeapLang/Examples/Handoff.lean` is a registering judgment:

```lean
def taskAt (ℓt : Layer) (μ : Measure) (P : IProp GF) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(□ ∀ (i : ThreadId) (G : OblIds) (p : Parent) (K' : OblIds) (C : List ECtxItem),
    threadExpr i C hl(v(&f) v(&a)) ∗ thKids i G ∗ thCarriers i G ∗
        ([∗set] g ∈ G, Obl.fuel g ℓt μ) ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ ∗ P -∗
      lwpCutReg rt .NotStuck i ⊤ hl(v(&f) v(&a)) fun (rv : Val) => iprop(threadExpr i C hl(&rv) ∗
        thKids i G ∗ thCarriers i G ∗ Par.kids p (K' \ K)))
```

Before, the task was a Texan triple under `∀ (lc : Fuel)` with `£ₒ lc` in its postcondition, and
`isTask` quantified over `P : IProp GF`. Now `isTask` quantifies over `P : IPropAt GF rt`.

The receiver lifts the task and weakens its postcondition in one step:
`iapply lwp_lift_cut_reg_wand (FullDomain.cut_subset_dom rt) $$ [HT HK HG Fμ Kc HP]`.

The client (`HandoffClient.isTask_set`) instantiates `Flag.set_spec` at the cut. It uses
`letI := InvDomain.cut (taskRank GF)`, `letI := regTemporalInterpCut … (taskRank GF)`, and
`haveI := InDomain.cut_of_lt (b := taskRank GF) …` for each rank it opens. It then enters the cut
of the goal with `lwp_cut_reg`. A task that itself registers adds one line,
`haveI : TemporalRegister Exp State Empty GF := regTemporalInterpCut_register …`
(`HandoffFlagStableClient.isTask_set`, whose task `FlagStable.set` registers
`alwaysI valueN (x ↦ 1)`). `LantanaTest/LwpCutReg.lean` stores such a task in a plain invariant,
runs it, and reads the invariant it registered at the full domain.

**Storing a task as membership in a class.** The task queue stores no judgment. It stores the
task's resource and a pure fact: the task is in a class of tasks
(`Lantana/HeapLang/Examples/Task.lean`, `TaskQueue.lean`; the design is in
`docs/task-queue-without-step-indexing.md`). A pure fact fits at every rank, so the task's triple
is an ordinary triple at the ambient domain and temporal layer, with no cut and no lift:

```lean
def TaskContract (r : GF.I) (Perm : Measure → TaskPred GF Layer → IProp GF)
    (J : TaskPred GF Layer) (ℓt : Layer) (P : IProp GF) (f a : Val) (K : OblIds) : Prop :=
  Fits r P ∧ ∀ μp : Measure, ∃ μ : Measure, ⊢ Perm μp J -∗ taskAt ℓt μ P f a K

abbrev queueTasks (ql : Val) (ℓ : Layer) : TaskPred GF Layer :=
  TaskClass (TaskContract r (putPerm ql ℓ))
```

`taskAt` is the Texan triple of a task, as at `e26bde2` without its credit. `TaskClass F` is the
greatest fixed point of a monotone operator `F` on classes (`TaskClass.contract`,
`taskClass_of_contract`, `taskClass_coind`). The contract is monotone because the class occurs
only in the permission `putPerm ql ℓ μp J`: the triple of `putTask` for tasks of `J`, without the
queue's handle, which is antitone in `J` (`putPerm_anti`). The queue's handle gives the
permission at the class (`putPerm_of_isTaskQueue`), so `runTask` runs a dequeued task from its
own handle. The element `taskElem r ql ℓ v B` has rank `r` by a manual instance (a pure guard,
`fits_isTaskOf`), and `isTaskQueue r ql γ ℓ` has rank `Rank.succ (Rank.succ r)`.

A closed task is in every class. The client proves `∃ μ, ⊢ taskAt ℓt μ P f a K`, with the
persistent context of the proof moved into the resource `P`, and applies
`Task.taskClass_of_closed` (`LantanaTest/HeapLang/TaskQueueUse.lean`). A reentrant family is in
the class by coinduction, which replaces the Löb induction of the original
(`TaskQueueClient.decrReentrant_mem`). The triple of the family is proved once, from
`putPerm ql ℓq μp J` for any class `J` that contains the family (`decrReentrant_spec_putPerm`),
and `Task.taskClass_coind` closes the circle. A task that puts its successor into the queue that
stores it cannot be a stored judgment over a cut, because the judgment would have to open the
invariant that stores it. The restriction that remains is that a task's resource fits at `r`
(`TaskClass.fits`), so a task cannot carry the handle of its own queue.

**Workarounds.**
- A maximum that search does not simplify: `HasRank.of_eq`, as above.
- Inferred guarantees with rank side conditions exceed the default instance size. They need
  `set_option synthInstance.maxSize 512 in` or `1024 in` (e.g. `guarOf_lockInv`,
  `Lantana/HeapLang/Examples/TicketLock2.lean`).
- `imodintro` under a cut written in the statement needs the cut as a local instance, so the
  proof starts with `letI : InvDomain GF := InvDomain.cut b`. Without it no instance is found,
  and at the ambient domain the kernel rejects the term (`LantanaTest/CutPredicates.lean`).
- After `iexists _, ⟨P, h⟩` the goal mentions `⟨P, h⟩.1`, and `dsimp only` must reduce it before
  `iframe` (`HandoffClient.isTask_set`).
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
| `NonstrictMove` | `unsound`, `absurd` | changed (below) | none |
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
and `ticketLockClient_liveness_safety`. `Nondet`, `ExtendedInt`, `TicketLock`, `TicketLockMono`,
`TicketLock2`, `Queue`, `Handoff`, `Task`, `TaskQueue`, `Flag` and `FlagStable` are libraries
without an end-to-end theorem. In `NonstrictMove`, the hypothesis `hns` now also binds the domain:
`(hns : ∀ [InvDomain ExGF] [ModelGS Empty ExGF] [HeapGS ExGF], OblMoveNonstrict ExGF)`.

The `handoffClient_*` theorems are `handoffClient_adequacy`, `handoffClient_flag_stays`,
`handoffClient_safety_adequacy` and `handoffClient_liveness_safety`. The task of
`HandoffFlagStableClient`, `FlagStable.set`, registers a formula, so it needs the registering
judgment of §4; its task rank is three, the rank of the stable flag's `isFlag`.

The `taskQueueClient_*` theorems are `taskQueueClient_adequacy`, `taskQueueClient_flag_stays`,
`taskQueueClient_safety_adequacy` and `taskQueueClient_liveness_safety`. The reentrant task
`decrReentrant` of the two clients is in the class of its queue by coinduction (§4), at rank
two, the rank of `isFlag`, and at rank three over the stable flag. The specifications
`decrReentrant_spec` and `main_spec` differ from `e26bde2` only by the credit and by the rank
argument of `isTaskQueue`.

What a user of the specifications notices, and why:

1. No credits (D5). The binders `(lc : Fuel)` and the conjuncts `£ₒ lc` are gone
   (`Coin.waitZero_spec`, `Flag.set_spec`, `TaskQueue.putTask_spec`, …). `stepPost i G R` has no
   credit argument, and `lwp_pure_step` asks for `0 < n`.
2. Ranks on resources, so that they can be stored. `flagInv` and `flagTk` have rank
   `Rank.succ Rank.zero`, and `isFlag` has rank `Rank.succ (Rank.succ Rank.zero)`. The ranks of
   formulas are listed in §3.
3. Stored or guaranteed propositions are quantified at a rank. `Handoff.isTask` takes
   `P : IPropAt GF rt`. The adequacy premises and the `init` lemmas of the test languages
   conclude `∃ (s : GF.I) (P : IPropAt GF s)`. `CrashRegistry.promise_create` takes
   `[HasRank P r] [HasRank Q r'] (hr : r ≤ s) (hr' : r' ≤ s)`.
4. The rank of what a library stores is a parameter, and stored tasks change form:
   - `Handoff.isHandoff rt` has rank `Rank.succ rt`. Its stored task is a persistent
     `lwpCutReg rt` judgment with a fixed postcondition, not a Texan triple.
   - `TaskQueue.isTaskQueue r` has rank `Rank.succ (Rank.succ r)`. `putTask_spec` takes
     `isTaskOf (queueTasks r ql ℓ) ℓ f a B` where it took `isTask ℓ f a B`: the task's
     resource, which fits at `r`, and its membership in the class of the queue, in place of
     the resource and a triple (§4).
   - `HandoffClient.taskRank GF` and `TaskQueueClient.taskRank GF` are
     `Rank.succ (Rank.succ Rank.zero)`, the rank of `isFlag`, and the task ranks of the two
     variants over the stable flag are one more.
   - `Queue.isQueue` takes `[∀ v B, HasRank (φ v B) s]` and has rank `Rank.succ (Rank.succ s)`,
     and the element predicate of `Queue.init_spec` may depend on the queue:
     `φ : Val → Val → OblIds → IProp GF`, with `isQueueInit ql γ (φ ql)` in the postcondition.
5. Specifications that a task of the handoff calls hold at any domain containing the ranks
   they open:
   - `Flag.set_spec` and `Flag.wait_spec` assume `[InDomain GF Rank.zero]` and
     `[InDomain GF (Rank.succ Rank.zero)]`, at any temporal layer.
   - `FlagStable.set_spec` assumes `[TemporalRegister Exp State Empty GF]` and `InDomain` for the
     ranks up to two.
   - All other specifications assume `[FullDomain GF]`.
   - Section headers read `[InvGS GF] [InvDomain GF] [ModelGS Idx GF] …`.
6. Specifications are `TrProp`: `.external ⊆` becomes `⊆`, and `□ₛ` becomes `□ₜ`.
7. ToyMach:
   - The weakest preconditions take `(rh gh : lwp.Hyp Expr Val GF := ⊥)`.
   - `wpHartAt_discharge` and `wpHartAt_halt_discharge` ask for `[HasRank R Rank.zero]`.
   - `toy_start` concludes `∃ (s : GF.I) (P : IPropAt GF s)`.
   - `toy_adequacy` loses `(c : Fuel)` and `£ₒ c`, takes `G : TrProp …` with `hGR : G ⊆ R`, and
     its premise binds `[InvDomain ToyGF] [FullDomain ToyGF]`.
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
- Q4. The rank order of the closed worlds is `ULift.{2} Nat`, because the tower has one universe.
  Plain `Nat` needs the universes of `NoStepIndex/Tower/` separated, a mechanical change to every
  signature there. Recommended: keep.
- Q5. An example without a solution in the model is reported first, then decided (Q22).

**Statements.**
- Q3. Credit conjuncts are removed everywhere (D5). Recommended: keep.
- Q6. Should statements use `TrProp` and `ₜ`, or an abbreviation `TrSpec` with `ₛ` (D9)?
  Default: `TrProp` only. Recommended: keep; the abbreviation can be added later.
- Q7. A guarantee has a rank only if the state interpretation has rank zero (`StateInterpRank`,
  with instances for HeapLang and ToyMach). A language whose state interpretation holds
  invariants is out of scope. Recommended: keep.
- Q8, Q9. The adequacy premise quantifies over `∃ (s : GF.I) (P : IPropAt GF s)`. Adequacy runs
  at a full domain, because the registry's check opens the invariants of every registered rank.
  There is no variant over a cut. Recommended: keep.
- Q11. Only `untilIGuar_discharge_lc` is renamed. The except-0 rules and the internal-reading
  examples are deleted (§6). Recommended: keep.
- Q12. `TrProp.canon Q` depends on the rank found for `Q`. Recommended: accept and document.

**The invariant state.**
- Q19. The bracket that lifts a cut step is in the library (`NoStepIndex.fupd_lift_cut_bracket`),
  with a Lantana wrapper. Answered.
- Q20. A specification that a stored task calls assumes `InDomain` at the ranks it opens, not
  `[FullDomain GF]`. Only the specifications that the examples' tasks call are stated this way
  (§5, item 5). Recommended: keep, and restate others when a task needs them.
- Q21, Q23. These cover `[InvGS GF]` beside `[ModelGS Idx GF]` (D10), the names `InvDomain`,
  `InvDomain.cut` and `InvDomain.full`, the interpretation as a field of `WorldSig`, and
  splitting the library's `InvGS` the same way (D11). Recommended: keep the names, and leave the
  field for a later cleanup.

**Stored specifications.**
- Q13. A specification stored as a judgment has no `Φ`: it is
  `□ (P -∗ lwpCutReg b s i E e Q)`, lifted and weakened by the receiver. The cut judgments
  have no notation (`lWP↓b` was proposed); statements and documents write `lwpCut b …` and
  `lwpCutReg b …`. Recommended: no notation while the uses are this few.
- Q14. There are two cut judgments, with an empty temporal layer (`lwpCut`) and with the registry
  over the cut (`lwpCutReg`). The tasks of `Handoff` are the second, because the type of
  tasks cannot say whether a task registers; `lwpCut` is used by the tests only, and
  converts (`lwpCut_lwpCutReg`). One registry per rank was rejected: it breaks the single list
  ordered by time, with its markers, that the bundle of certificates reads. Recommended: keep
  both, or drop `lwpCut` if a specification that provably registers nothing is of no use.
- Q25. A registering judgment cannot lift a registering judgment (§4): the registry over a cut
  holds half of one base, and an inner cut would have to move it. No example nests. The fix is
  one base per nesting level. Recommended: leave it until an example needs it.
- Q17, Q26. `TaskQueueClient` and `TaskQueueFlagStableClient`, plain and budget, are ported on
  the class of tasks (§4), by the design of `docs/task-queue-without-step-indexing.md`. The
  programs and the end-to-end statements are those of `e26bde2`. The restriction is that a
  task's resource fits at the queue's rank. Answered.
- Q27. There are two notions of stored task: `TaskQueue` stores membership in a class, and
  `Handoff` stores a judgment over a cut. The design note proposes the class for `Handoff`
  too, with a permission that is `True`. The task of a handoff would then be an ordinary
  triple, `Flag.set_spec` and `FlagStable.set_spec` would need no `InDomain` form (Q20), and
  the cut judgments would have no user among the examples (Q13, Q14, Q25). Default: `Handoff`
  as ported. Recommended: move `Handoff` to the class, and keep the cut judgments in the
  library with their tests.
- Q15, Q16, Q18. The task rank is a parameter of `Handoff`, the rank of the tasks' resources
  a parameter of `TaskQueue`, and both are numerals in clients. Fork postconditions in a
  stored judgment have rank zero (`ForkPostRank`). `Queue`'s element resource uses the
  instance form `[∀ v B, HasRank (φ v B) s]`, not `IPropAt`. Recommended: keep.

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
- Q28. The library under `no-step-index/` is that of `agent/no-step-index-proto` at `e26bde2`
  with the port's additions (§8). That branch has moved on since, and a merge conflicts in
  five files of the library: `Program/HeapLang.lean`, `Program/WeakestPre.lean`,
  `Tower/Cut.lean`, `Tower/FitsFix.lean` and its `README.md`. Its weakest precondition now
  takes an interface, the specification of the operations that a program calls and does not
  implement, and its task queue is a client of that interface with no class of tasks
  (`docs/task-queue-without-step-indexing.md`, §11). `lWP` has no interface parameter.
  Default: not merged, and no interface in `lWP`.

**Smaller findings.**
- Specialisation does not synthesise instance arguments of a hypothesis, so they are passed by
  hand: 108 times as `%inferInstance` (e.g. `Lantana/Budget/HeapLang/Examples/HandoffClient.lean`).
  Continuations at `IPropAt`, or a specialisation pattern that synthesises them, would remove
  these.
- The proof mode accepts `imodintro` under a cut written in a statement, at the ambient domain,
  but produces a term the kernel rejects (§4). This should be reported upstream.
- Ranks have no normal form. Normalising instances were tried and reverted. The lemmas
  `Rank.succ_lt_succ_iff`, `Rank.succ_le_succ_iff` and `Rank.max_succ_succ` remain.
- If `synthInstance.maxSize` is too small, guarantee inference can fall back to the low-priority
  `guarOf_default` without an error.
- Names kept from the step-indexed development, so that the per-file diff stays readable. Nine
  lemmas still say `external`: `gMain_external_subset`, `gClient_external_subset`,
  `gCrash_external_subset`, `gEvents_external_subset`, `FlagStable.flagTrSpec_external_subset`
  and the four `always_toySpec_external_subset_*`. About twenty trace properties are still named
  `…TrSpec` (`flagTrSpec`, `lockInvTrSpec`, `handoffInvTrSpec`, `taskQueueTrSpec`, …), and
  `Paradox.LwpNoLc` with `lwp_pure_step_no_lc` still says `lc`. Renaming them is one pass with
  `docs/naming.md`.
- Clean-ups:
  - the `omit` lines (§8) were inserted mechanically;
  - rank instances are named in several styles (`flagInv_hasRank`, `HasRank.fupd_cut`,
    `HasRank.inv`);
  - `GhostMapP.lean` and `MonoListP.lean` duplicate the library's `Ghost/Lib/`;
  - `ClosedWorld.lean` declares global instances on `ULift Nat`.
- Outside the build: the prototypes under `scripts/fuel-study/` and `scripts/no-step-index/`
  were written against the step-indexed library. `docs/performance.md` is a measurement of the
  step-indexed development and was not redone.

## 8. Numbers

Measured at the head of the port against `e26bde2`, from the repository root.

| | `e26bde2` | port |
|---|---|---|
| Lean files, lines in `Lantana/`, `LantanaTest/` | 276, 87637 | 290, 88875 |
| Lean files, lines in `no-step-index/NoStepIndex/` | 54, 19552 | 80, 27735 |
| `omit` lines in `Lantana/`, `LantanaTest/` | 112 | 206 |
| `set_option synthInstance.maxSize` | 1 | 18 |
| `iloeb` | 44 | 0 |
| `lwp_coind as` | 0 | 24 |
| `sorry`, `admit`, `axiom`, `native_decide` (port: with the library) | 0 | 0 |

Every file under `Lantana/` is imported by the root, and `lake test` builds every file under
`LantanaTest/`. ToyMach's loops use `wpHart_coind` and its siblings rather than
`lwp_coind as`.

`git diff --shortstat e26bde2 HEAD`, by path:

| Paths | Files | Lines |
|---|---|---|
| `Lantana`, `LantanaTest` and their root files | 225 | +17689/−16440 |
| `no-step-index` | 82 | +8470/−244 |
| `docs`, `README.md` | 24 | +3234/−745 |
| `scripts` | 3 | +27/−13 |

Line counts are of the `*.lean` files. The commands for the other rows of the first table:

```
grep -rEn "^\s*omit\b" Lantana LantanaTest --include=*.lean | wc -l
grep -rn "set_option synthInstance.maxSize" Lantana LantanaTest --include=*.lean | wc -l
grep -rEn "^\s*iloeb\b" Lantana LantanaTest --include=*.lean | wc -l
grep -rEn "^\s*lwp_coind as\b" Lantana LantanaTest --include=*.lean | wc -l
grep -rEn --include=*.lean '\bsorry\b|\badmit\b|^\s*axiom\b|\bnative_decide\b' Lantana \
  Lantana.lean LantanaTest no-step-index/NoStepIndex | wc -l
```

At the head of the port, `lake build --wfail` (536 jobs), the build of the library alone (337
jobs), `lake test`, `scripts/audit.sh`, `scripts/check-imports.sh` and `scripts/naming/lint.sh`
pass.

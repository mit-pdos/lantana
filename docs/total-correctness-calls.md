# Total correctness against a call specification

The total weakest precondition of `no-step-index/` has no call specification. A total proof runs
no call of an operation of a library; it runs total claims of smaller measures. This document says
what the library has of total correctness, from the weakest precondition to the interface, what
it lacks, and a design for a total weakest precondition against a call specification. The design
is not in the library: the Lean file beside this document proves its statements.

Paths are relative to `no-step-index/NoStepIndex/`. The proof file is
`docs/total-correctness-calls/TotalCalls.lean`. It is outside the library, imports only modules of
the core, and step 8 of `no-step-index/scripts/check-all.sh` elaborates it against the built
package: with no warning, so with no `sorry`, and with no axiom beyond the standard three. Its
weakest precondition is `twpJ`, beside the library's `twp`, and its names carry a `J`
(`CallSpec.twpJ_close`). A name of the design in the library would drop the `J`.

## What the library has

- **The weakest precondition.** `twp β d E e Φ := Lattice.lfp (wpPre β d) (E, e, Φ)`
  (`ProgramLogic/WeakestPre/TotalWeakestPre.lean`), under the bound `β` at the decoder `d`, is the
  least fixed point of the program step alone. Its rules are `twp_unfold`, `twp_ind`,
  `twp_ind_strong`, `twp_value`, `fupd_twp`, `twp_atomic`, `twp_strong_mono` and `twp_bind`.
  `twp_gwp` gives from a total weakest precondition the weakest precondition `gwp` against every
  `J`.
- **How it differs from the partial side.** `gwp β d J r g` is the gpaco of `wpStep β d J`, where
  `wpStep` is a masked update followed by either a program step (`wpPre`) or a call (`J.call`).
  In `twp`, the family `X` of `twp_ind` plays the part of the guarded `g`. It holds at every
  sub-derivation, so no step is needed before it is used, and there is no `r`. Bind and
  weakening are proved by induction, with no closure.
- **Adequacy** (`ProgramLogic/WeakestPre/TotalAdequacy.lean`): `twp_twptp`, `twptp_total`,
  `twp_total`, and for HeapLang `twp_total_heap` (`HeapLang/Adequacy.lean`). They conclude strong
  normalization only.
- **HeapLang.** The laws of `twp` at HeapLang are in `HeapLang/Total.lean` (`twp_alloc`, …, and at
  an array `twp_allocN`), and the tactics of `HeapLang/Tactics.lean` (`wp_pure`, `wp_bind`,
  `wp_rec`, `wp_value`, …) take a goal at `twp` as one at `gwp`. Under `twp` a program that loops
  gives `False` from its state interpretation, under a masked update
  (`Tests.ProgramLogic.WeakestPre.HeapLangBasic.loop_twp_false`).
- **Total claims** (`ProgramLogic/Knowledge/TotalClaims.lean`): `Claims.RunsBelow`, `Claims.tvalid`
  (the measured validity), `Claims.TConsistent.total` (Theorem 5, `Lattice.le_of_le_measured`),
  `Claims.TGenerated`, `Claims.tknown`, `Claims.tknown_total`, `Claims.tknown_intro`,
  `Claims.tknown_cofix`. A total claim is a triple: under its precondition, its expression satisfies
  `twp` with its postcondition (`Claims.total`). There is no licence and no ambient `J`. A claim
  runs the claims below it by applying the Lean hypothesis `RunsBelow`
  (`Tests.ProgramLogic.Knowledge.KnotFactorial.fact_isFactT`,
  `Tests.ProgramLogic.Knowledge.KnotFactorial.main_total`).
- **Total call claims** (`ProgramLogic/Formula/TotalCalls.lean`): the total claims as a library of
  claims of the formula layer, beside the calls. A total call claim is a triple with a measure, a
  natural number (`Code.totalTripleClaim`; with no precondition, `Code.totalCallClaim`). It is
  valid by the measured validity (`Formula.totalCallsValidity`), run as `twp` under its
  precondition (`Formula.Theory.known_total`, `Formula.Theory.known_twp_triple`,
  `Formula.Theory.known_twp`), and introduced by its total weakest precondition at every generated
  knowledge at which the total call claims of smaller measures run
  (`Formula.Theory.known_of_twp_triple`, `Formula.Theory.known_of_twp`).
- **Fitting.** `fits_twp`, `HasRank.twp` (`ProgramLogic/WeakestPre/Fits.lean`),
  `Claims.AtRank.fits_tvalid` and `Claims.AtRank.fits_tknown`
  (`ProgramLogic/Knowledge/AtRank.lean`).
- **The interface** (`HeapLang/Sig/`). A signature has the total weakest precondition at a
  knowledge and at what is known (`Sig.twpAt`, `Sig.twp`, `HeapLang/Sig/Basic.lean`), written
  `WP e @ G ; E [{ v, Q }]` and `WP e @ E [{ v, Q }]`, and the total triple
  `[{ P }] e @ E [{ v, RET w; Q }]`, a specification at every knowledge
  (`HeapLang/Sig/Triple.lean`, `HeapLang/Sig/Notation.lean`). A total claim carries its measure:
  `known([{ p }] e @ E [{ v, q }] at n)` (`Sig.totalTripleClaim`) and
  `known(WP e @ E [{ v, q }] at n)` (`Sig.totalCallClaim`). It is introduced by
  `Sig.known_of_twp_triple` or `Sig.known_of_twp`, whose proof may run total claims of smaller
  measures, and it runs at what is known by `Sig.known_twp_triple` or `Sig.known_twp`
  (`HeapLang/Sig/Claims.lean`). A total weakest precondition at the full mask terminates from
  every state, at what is known (`Sig.twp_total`) and at any knowledge (`Sig.twpAt_total`), also
  from the points-to assertions of cells of the initial state (`Sig.twp_total_pointsTo`,
  `Sig.twpAt_total_pointsTo`, `HeapLang/Sig/Adequacy.lean`), and a total triple from emp with a
  pure postcondition is adequate and terminates (`Sig.total_triple_adequacy`). The usage guide
  shows them at work (`docs/no-step-index-usage.md` §7 and §10).
- **Tests, libraries and case studies.** A countdown loop proved by induction as a total triple at
  every knowledge (`Tests.Interface.Total.countdown_spec`), and its termination
  (`Tests/Interface/Adequacy.lean`); the total rule of an assertion
  (`HeapLang.Assert.twp_assert`, `HeapLang/Lib/Assert.lean`); Landin's knot in its total form, whose
  cell stores total triple claims (`HeapLang.LandinsKnot.landinsKnot_total_spec`,
  `HeapLang/Lib/LandinsKnot.lean`); two functions that call each other, as a family of total
  claims whose measure is their argument (`Examples.EvenOdd.parity_total_known`,
  `Examples.EvenOdd.parity_terminates`); the factorial through the knot
  (`Examples.LandinsKnot.factF_total_spec`, `Examples.LandinsKnot.main_terminates`).

## What is missing

- `twp` takes no `J`. It has no rule of a call, no monotonicity in the call specification and no
  closing, so a total client cannot be proved against a library's specification of calls. At the
  interface a total triple has no calls to run; a total proof runs total claims of smaller
  measures, and the measure takes the place of the guard.
- Total claims have no ambient `J` and no licence form, and neither have the total call claims
  of the formula layer: the call claims of `ProgramLogic/Formula/Calls.lean` run as `pwp` against
  `J` (`Formula.Theory.known_plain`, `Formula.Theory.wp`), the total call claims as `twp` against
  none (`Formula.Theory.known_total`), and `docs/two-foundations.md` §5, "The limits", says so.
- The library does not say why `CallSpec.pwp_close` has no total counterpart; D3 below does.

No verified library, case study or test of the package needs a total weakest precondition
against a call specification: their total proofs run total claims, or no call at all. The design
is for a client proved total against the specification of a library's operations, as a partial
client is against one and closed by `CallSpec.pwp_close`.

## The design

**D1, the weakest precondition** *(proved)*.
`twpJ β d J E e Φ := Lattice.lfp (wpStep β d J) (E, e, Φ)`, the least fixed point of the step of
`gwp`. Its rules, in the section `basic` of the proof file:
- `twpJ_empty_eq`: at `∅`, Lean equality of families with the library's `twp`, by `lfp_mono`
  both ways with `wpStep_empty` and `fupd_wpPre`. Also `twpJ_empty_fp`.
- Unfolding and induction: `twpJ_unfold`, `twpJ_ind`, `twpJ_ind_strong`, `fupd_twpJ`, and
  `wpPre_twpJ_fold`, which feeds the laws of `HeapLang/Laws.lean`.
- Calls: `call_twpJ` and
  `CallSpec.twpJ_call_le (h : J' ≤ J) : J'.spec (twpJConf β d J) E e Φ ⊢ twpJ β d J E e Φ`.
- `twpJ_mono_callSpec` (by `lfp_mono`, with no monotonicity premise), `twpJ_bind` (by
  `wpStep_bind`), `twpJ_weaken` (by `wpStep_weaken`), `twpJ_strong_mono` and `twpJ_gwp`.
- `fits_twpJ`, as `fits_pwp`: under `.rank b`, at a decoder that fits below `b`, it fits at every
  rank `m` from `b` up, above the rank zero, with `hJ : J.PreservesFits m`.
- `twpJ_atomic` takes the inner weakest precondition at `∅`, as `gwp_atomic` does, because
  `twpJ β d J` is not a fixed point of `wpPre`:
  `fupd β d E₁ E₂ (twpJ β d ∅ E₂ e fun v => fupd β d E₂ E₁ (Φ v)) ⊢ twpJ β d J E₁ e Φ`.

**D2, closing** *(proved)*. It needs no guard, no step and no measure; the proof is `twpJ_ind`
with `twpJ_bind`. Its premise is exact (`CallSpec.twpJ_close_iff`). In
`docs/total-correctness-calls/TotalCalls.lean`:
```lean
theorem CallSpec.twpJ_close {J' J : CallSpec B GF Expr Val}
    (hJ' : ∀ E e Q, J'.spec (twpJConf β d J) E e Q ⊢ twpJ β d J E e Q) :
    twpJ β d (J' ∪ J) E e Φ ⊢ twpJ β d J E e Φ
```
Callbacks are proved at `twpJ β d J`. A callback is a sub-derivation of the client, and the
closing is an induction over the client's derivation.

**D3, recursive implementations** *(proved)*. The well-founded closing of a measured family is not
primitive. It follows from D2 in 20 lines (`WellFounded.induction`), and a call need not take a
step. In `docs/total-correctness-calls/TotalCalls.lean`:
```lean
noncomputable def CallSpec.below {α : Type _} (tok : α → iProp B GF) (lt : α → α → Prop)
    (J' : α → CallSpec B GF Expr Val) (i : α) : CallSpec B GF Expr Val :=
  CallSpec.family (fun i' => iprop(⌜lt i' i⌝ ∗ tok i')) J'
```
```lean
theorem CallSpec.twpJ_close_wf {α : Type _} {tok : α → iProp B GF} {lt : α → α → Prop}
    (hwf : WellFounded lt) {J' : α → CallSpec B GF Expr Val}
    {J : CallSpec B GF Expr Val}
    (hJ' : ∀ i E e Q, tok i ∗ (J' i).spec (twpJConf β d J) E e Q ⊢
      twpJ β d (CallSpec.below tok lt J' i ∪ J) E e Q) :
    twpJ β d (CallSpec.family tok J' ∪ J) E e Φ ⊢ twpJ β d J E e Φ
```
There is no guarded total closing. `Test.no_guarded_total_close` shows that `CallSpec.pwp_close`
with `twpJ` in place of `pwp` is false. The specification `loopSpec` ("`loopProg` returns") meets
the guarded premise through its β-step (`Test.loopSpec_guarded`), and the conclusion contradicts
`twp_total_heap`.

**D4, total claims against `J`** *(proved)*. `Claims.totalJ`, `Claims.tvalidJ`,
`Claims.TConsistentJ` and `Claims.tknownJ` take `J`; a claim is a triple, run under its
precondition. The proofs of `Claims.TConsistentJ.total` and `Claims.tknownJ_total` are those of
`Claims.TConsistent.total` and `Claims.tknown_total`.
- `Claims.TConsistentJ.twp_close`: from a totally consistent knowledge `G`,
  `twpJ β (A.dec G) (A.relative J G) … ⊢ twpJ β (A.dec G) J …`. It is Theorem 5 followed by D2
  (through `Claims.family_runOne_twpJ`), not D3, because Theorem 5 has already done the induction.
- `Claims.runBelow lt G c := CallSpec.family (fun c' => iprop(⌜lt c' c⌝ ∗ G c')) (A.runOne G)`.
- `Claims.tknownJ_intro_run`: if `P ⊢ A.pre G c -∗ twpJ β (A.dec G) (A.runBelow lt G c ∪ J) …`
  at every generated `G`, the claim is known. The claims below are run by the rule of a call, as
  in `Claims.gwp_run`.

**D5, adequacy at `∅`**. `twp_total` takes `twp β d ⊤ e Φ`, at the full mask, and
`twpJ_empty_eq` rewrites `twpJ β d ∅` to `twp β d` (`Test.fact_total`). In the library,
`twp_twptp` would gain `wpStep_empty` and `fupd_wpPre`, or the rewrite.

**The test** (the namespace `Test` of the proof file). The factorial is a family `factSpec n`.
Member `n + 1` calls member `n` (`Test.factSpec_impl`, with no induction). A client calls member 5
(`Test.client_twp`), D3 closes the family (`Test.fact_closed`), and adequacy at `∅` gives
termination, under the top and at the full mask, at the world of the core with native labels only
(`Test.fact_total`). The proofs run the tactics of the proof file at `twpJ` (`hlJ_pure`,
`hlJ_rec`, `hlJ_bind`), the tactics of `HeapLang/Tactics.lean` with the rules
`twpJ_pure_fill` and `twpJ_bind_fill`.

## Putting the design in the library

1. `ProgramLogic/WeakestPre/TotalWeakestPre.lean`: D1, about +55 lines. The section `basic` of the
   proof file carries over with `twp` for `twpJ`.
2. A module of its own beside `ProgramLogic/WeakestPre/Call.lean`: D2, D3 and
   `CallSpec.le_below_union`, about 90 lines.
3. Mechanical: `ProgramLogic/WeakestPre/TotalAdequacy.lean`; `HeapLang/Total.lean` (sixteen uses of
   `(twp_unfold a).2`, which become the fold of `wpPre_twpJ_fold`); `HeapLang/Adequacy.lean`;
   `[J.PreservesFits _]` in `ProgramLogic/WeakestPre/Fits.lean` and
   `ProgramLogic/Knowledge/AtRank.lean`; `elimModal_fupd_twp_atomic` at `∅`; the tactics of
   `HeapLang/Tactics.lean` at `twp β d J`.
4. `ProgramLogic/Knowledge/TotalClaims.lean`: D4, about +55 lines; the total call claims
   (`ProgramLogic/Formula/TotalCalls.lean`) and the total weakest preconditions of a level
   (`Formula.Level.twpAt`, `ProgramLogic/Formula/WeakestPre.lean`) at `∅`, and so those of a
   signature (`Sig.twpAt`, `Sig.twp`).
5. Tests: `∅` in `Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean` and
   `Tests/ProgramLogic/Knowledge/KnotFactorial.lean`.
6. Documents: `docs/consistent-knowledge.md` §2.2 (the paragraph *Total correctness*),
   `docs/two-foundations.md` (§5, "The limits"; §6, "What you will not find"),
   `docs/no-step-index-review-guide.md`, `docs/no-step-index-usage.md` §12 and this document.

**Pitfalls**, met in the proof file:
- The proof mode does not unfold a structure's `spec`: apply an introduction lemma
  (`Test.factSpec_intro`) with `iapply`.
- `refine Entails.trans ?_ …` inside the proof mode turns the context into a wand.
- After `refine` at a closed goal, run `iintro -` first.
- `iexact` does not unfold `factorial 0`.
- A named recursive function stays folded after `hlJ_rec`, so the pure steps stop at the call.

## Open questions

- One weakest precondition `twp β d J`, like `pwp β d J` and closed at `∅`, or a closed one beside
  one against calls.
- The tokens of D3: the plain family is `tok := fun _ => iprop(emp)`.
- Whether D3 belongs to the core or to a library.
- Whether to keep `twpJ_weaken` beside `twpJ_strong_mono`, and `Claims.tknownJ_intro_run`.
- *Not designed:* a total `Claims.known_le_known`, where the calls of `J` would have to be runs of
  claims below `c'` in the other family's order; total call claims against `J` in the formula
  layer, and so total claims at the interface that call the operations of a library.

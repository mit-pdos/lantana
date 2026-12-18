# Total correctness against a call specification

A design for calls in the total weakest precondition of `no-step-index/`, whose statements the
Lean file beside this document proves. The total weakest precondition has no call specification;
this says what exists, what is missing, what the port of Lantana needs of it, and the design.

Paths are relative to `no-step-index/NoStepIndex/`. Names marked *(proposed)* are not in the
package. The proofs are in `docs/total-correctness-calls/TotalCalls.lean`, outside the library,
which imports only modules of the core and which step 8 of `no-step-index/scripts/check-all.sh`
elaborates against the built package: with no warning, so with no `sorry`, and with no axiom
beyond the standard three.
There the proposed names carry a `J` (`twpJ`, `CallSpec.twpJ_close`), beside the package's `twp`.

## What exists

- `twp β d E e Φ := Lattice.lfp (wpPre β d) (E, e, Φ)`
  (`ProgramLogic/WeakestPre/TotalWeakestPre.lean`), under the bound `β` at the decoder `d`, is the
  least fixed point of the program step alone. Its rules are `twp_unfold`, `twp_ind`,
  `twp_ind_strong`, `twp_value`, `fupd_twp`, `twp_atomic`, `twp_strong_mono` and `twp_bind`.
  `twp_gwp` gives from a total weakest precondition the weakest precondition `gwp` against every
  `J`.
- How it differs from the partial side. `gwp β d J r g` is the gpaco of `wpStep β d J`, where
  `wpStep` is a masked update followed by either a program step (`wpPre`) or a call (`J.call`).
  In `twp`, the family `X` of `twp_ind` plays the part of the guarded `g`. It holds at every
  sub-derivation, so no step is needed before it is used, and there is no `r`. Bind and
  weakening are proved by induction, with no closure.
- Adequacy (`TotalAdequacy.lean`): `twp_twptp`, `twptp_total`, `twp_total`, and for HeapLang
  `twp_total_heap` (`HeapLang/Adequacy.lean`). They conclude strong normalization only.
- Total claims (`ProgramLogic/Knowledge/TotalClaims.lean`): `Claims.RunsBelow`, `Claims.tvalid`
  (measured validity), `Claims.TConsistent.total` (Theorem 5, `Lattice.le_of_le_measured`),
  `Claims.TGenerated`, `Claims.tknown`, `Claims.tknown_total`, `Claims.tknown_intro`,
  `Claims.tknown_cofix`. There is no licence and no ambient `J`. A claim runs the claims below it
  by applying the Lean hypothesis `RunsBelow` (`Knowledge.KnotFactorial.fact_isFactT`).
- Total call claims (`ProgramLogic/Formula/TotalCalls.lean`): the total claims as a library of
  claims of the formula layer, beside the calls, valid by the measured validity
  (`Formula.totalCallsValidity`), run as `twp` (`Formula.Theory.known_total`,
  `Formula.Theory.known_twp`) and introduced with their measure (`Formula.Theory.known_of_twp`).
- Users: `fits_twp`, `HasRank.twp` (`ProgramLogic/WeakestPre/Fits.lean`),
  `Claims.AtRank.fits_tvalid` and `Claims.AtRank.fits_tknown`
  (`ProgramLogic/Knowledge/AtRank.lean`), `HeapLang/Total.lean`, the tactics `hl_pure`,
  `hl_bind`, `hl_rec`, `hl_value` (they name `twp_*` lemmas), and the examples
  `Basics.HeapLangBasic.loop_twp_false` and `Knowledge.KnotFactorial.main_total`.

## What is missing

- `twp` takes no `J`. It has no rule of a call, no monotonicity in the call specification and no
  closing, so a total client cannot be proved against a library's specification.
- Total claims have no ambient `J` and no licence form, and neither have the total call claims
  of the formula layer: the call claims of `ProgramLogic/Formula/Calls.lean` run as `pwp` against
  `J` (`Formula.Theory.known_plain`, `Formula.Theory.wp`), the total call claims as `twp` against
  none (`Formula.Theory.known_total`), and `docs/two-foundations.md` §5, "The limits", says so.
- Nothing says why `CallSpec.pwp_close` has no total counterpart.

## What the port needs

No terminating weakest precondition. No `.lean` file under `Lantana/` or `LantanaTest/` uses
`twp`, here or in the port (`agent/no-step-index-port` @ `b2ac8244`).
- `lWP` (`Lantana/ProgramLogic/WeakestPre.lean`):
  - The port's plan: "`lWP` is a least fixpoint that is in effect guarded [...] Without a later,
    a least fixed point would force every thread to terminate."
  - Decision D6: "`lWP` is a greatest fixed point of `lwp.pre` [...] Liveness never rested on
    `lWP` being least: it rests on the progress round of every step."
  - The port's copy of the package has a `twp` with no call specification, the least fixed
    point of its step functional `wpPre` (`ProgramLogic/Judgment/TotalJudgment.lean` there).
- In Lantana, measures on calls appear as fuel and layers: `Depth.above`
  (`Lantana/Budget/Core/Depth.lean`), `Budget.fund_wait_ind`, stored tasks at a lower layer
  (`HeapLang.Examples.Task.isTask`), and well-founded induction on witness fuel inside a gfp
  proof (`HeapLang.Examples.TicketLock2.acquire_spin`). The port's log: "the spin loop needed no
  coinduction (well-founded induction on the witness fuel, as before)".
- Calls in the port are partial (`lWP[J]`, `lwp_close_frame`, `lwp_call`, `lwp.Claims` with a
  guard). `mupd` and `TrProp.lfp` are least fixed points that run no program.
- `twp` could not serve inside `lWP` anyway. Each step of `lWP` runs the progress round, while
  `wpPre` pays nothing. A total `lWP[J]` would be an `lfp` of the port's step against `J`,
  `lwp.stepAt s J`, and the design below carries over to it.

So the port carries the total weakest precondition with `J` as a part of the package (its D2),
for generality, and tests it on package examples.

## The recommended design

**D1, the weakest precondition** *(proposed, in place of `twp`; proved)*. The guess is right
here. `def twp β d J E e Φ := Lattice.lfp (wpStep β d J) (E, e, Φ)`. Rules, all proved:
- `twp_empty_eq`: Lean equality of families with the package's `twp` at `∅`, by `lfp_mono` both
  ways with `wpStep_empty` and `fupd_wpPre`. Also `twp_empty_fp`.
- Unfolding and induction: `twp_unfold`, `twp_ind`, `twp_ind_strong`, `fupd_twp`, and
  `wpPre_twp_fold`, which feeds `HeapLang/Laws.lean`.
- Calls: `call_twp` and `CallSpec.twp_call_le (h : J' ≤ J) : J'.spec (twpConf β d J) E e Φ ⊢ …`.
- `twp_mono_callSpec` (by `lfp_mono`, with no monotonicity premise), `twp_bind` (`wpStep_bind`),
  `twp_weaken` (`wpStep_weaken`), `twp_strong_mono` and `twp_gwp`.
- `fits_twp`, as `fits_pwp`: under `.rank b`, at a decoder that fits below `b`, it fits at every
  rank `m` from `b` up, above the rank zero, with `hJ : J.PreservesFits m` (`fits_twpJ` in the
  proof file).
- *Correction to the guess:* `twp_atomic` takes the inner weakest precondition at `∅`, as
  `gwp_atomic` does, because `twp β d J` is not a fixed point of `wpPre`:
  `fupd β d E₁ E₂ (twp β d ∅ E₂ e fun v => fupd β d E₂ E₁ (Φ v)) ⊢ twp β d J E₁ e Φ`.

**D2, closing** *(proposed `CallSpec.twp_close`; proved)*. It needs no guard, no step and no
measure; the proof is `twp_ind` with `twp_bind`. Its premise is exact (`twp_close_iff`, proved).
In the proof file:
```lean
theorem CallSpec.twpJ_close {J' J : CallSpec B GF Expr Val}
    (hJ' : ∀ E e Q, J'.spec (twpJConf β d J) E e Q ⊢ twpJ β d J E e Q) :
    twpJ β d (J' ∪ J) E e Φ ⊢ twpJ β d J E e Φ
```
Callbacks are proved at `twp β d J`. A callback is a sub-derivation of the client, and the
closing is an induction over the client's derivation.

**D3, recursive implementations** *(proposed `CallSpec.below`, `CallSpec.twp_close_wf`; proved)*.
*Correction to the guess:* the well-founded closing of a measured family is not primitive. It
follows from D2 in 20 lines (`WellFounded.induction`), and a call need not take a step. In the
proof file:
```lean
noncomputable def CallSpec.below {α : Type _} (tok : α → iProp B GF) (lt : α → α → Prop)
    (J' : α → CallSpec B GF Expr Val) (i : α) : CallSpec B GF Expr Val :=
  CallSpec.family (fun i' => iprop(⌜lt i' i⌝ ∗ tok i')) J'

theorem CallSpec.twpJ_close_wf {α : Type _} {tok : α → iProp B GF} {lt : α → α → Prop}
    (hwf : WellFounded lt) {J' : α → CallSpec B GF Expr Val}
    {J : CallSpec B GF Expr Val}
    (hJ' : ∀ i E e Q, tok i ∗ (J' i).spec (twpJConf β d J) E e Q ⊢
      twpJ β d (CallSpec.below tok lt J' i ∪ J) E e Q) :
    twpJ β d (CallSpec.family tok J' ∪ J) E e Φ ⊢ twpJ β d J E e Φ
```
There is no guarded total closing. `Example.no_guarded_total_close` (proved) shows that
`CallSpec.pwp_close` with `twp` in place of `pwp` is false. The specification `loopSpec`
("`loopProg` returns") meets the guarded premise through its β-step, and the conclusion
contradicts `twp_total_heap`.

**D4, total claims against `J`** *(proposed; proved)*. `Claims.total β J`, `tvalid lt β J`,
`TConsistent`, `TGenerated` and `tknown` take `J`. The proofs of `TConsistent.total` and
`tknown_total` do not change.
- `Claims.TConsistent.twp_close : twp β (A.dec G) (A.relative J G) … ⊢ twp β (A.dec G) J …`. It
  is Theorem 5 followed by D2 (through `family_runOne_twp`), not D3, because Theorem 5 has
  already done the induction.
- `Claims.runBelow lt G c := CallSpec.family (fun c' => iprop(⌜lt c' c⌝ ∗ G c')) (A.runOne G)`.
- `Claims.tknown_intro_run`: if `P ⊢ twp β (A.dec G) (A.runBelow lt G c ∪ J) …` at every
  generated `G`, the claim is known. The claims below are run by the rule of a call, as in
  `Claims.gwp_run`.

**D5, adequacy at `∅`** (the guess is right). `twp_total` takes `twp β d ∅ NSet.univ e Φ`, at
the full mask. `twp_twptp` gains `wpStep_empty` and `fupd_wpPre`, or a rewrite by
`twp_empty_eq`.

## How to start

1. `TotalWeakestPre.lean`: D1, about +55 lines. The section `basic` of the proof file carries
   over with `twp` for `twpJ`.
2. `TotalCall.lean` *(proposed)*: D2, D3 and `CallSpec.le_below_union`, about 90 lines.
3. Mechanical: `TotalAdequacy.lean`; `HeapLang/Total.lean` (ten uses of `(twp_unfold a).2`,
   which becomes `wpPre_twp_fold`); `HeapLang/Adequacy.lean`; `[J.PreservesFits _]` in
   `WeakestPre/Fits.lean` and `Knowledge/AtRank.lean`; `elimModal_fupd_twp_atomic` at `∅`.
4. `TotalClaims.lean`: D4, about +55 lines; the total call claims
   (`ProgramLogic/Formula/TotalCalls.lean`) at `∅`.
5. Examples: `∅` in `HeapLangBasic` and `KnotFactorial`. The `hl_*` tactics keep working.
6. Documents: `docs/consistent-knowledge.md` §2.2 (the paragraph *Total correctness*), the README,
   `docs/two-foundations.md` (§5, "The limits"; §6, "What you will not find"),
   `docs/no-step-index-review-guide.md`, `docs/naming.md`, and `scripts/check-citations.py`.

Estimate: core +210 lines, examples +170, documents about 30.

**Test first:** `Example.fact_total` in the proof file. The factorial is a family
`factSpec n`. Member `n + 1` calls member `n` (`factSpec_impl`, with no induction). A client
calls member 5 (`client_twp`), D3 closes the family (`fact_closed`), and adequacy at `∅` gives
termination, under the top and at the full mask, at the world of the core with native labels
only. Next, `no_guarded_total_close`.

**Pitfalls:**
- The proof mode does not unfold a structure's `spec`: apply an introduction lemma
  (`factSpec_intro`) with `iapply`.
- `refine Entails.trans ?_ …` inside the proof mode turns the context into a wand.
- After `refine` at a closed goal, run `iintro -` first.
- `iexact` does not unfold `factorial 0`.
- A named recursive function stays folded after `hl_rec`, so `hl_pures` stops at the call.

## Open choices

- *Owner:* one weakest precondition `twp β d J`, recommended (like `pwp β d J`, closed at `∅`),
  or a closed one beside a second one. The port's Q29 chose one: `lWP` is `lWP[J]` at `∅`.
- *Owner:* does Lantana want a total `lWP`, meaning termination under every scheduler? Nothing in
  Lantana asks for one.
- *Port agent:*
  - tokens in D3 (the plain family is `tok := fun _ => iprop(emp)`);
  - whether D3 sits in the core or in the user layer;
  - whether to keep `twp_weaken` beside `twp_strong_mono`, and `Claims.tknown_intro_run`.
- *Not designed:* a total `known_le_known`, where the calls of `J` would have to be runs of
  claims below `c'` in the other family's order. Also total call claims against `J` in the
  formula layer.

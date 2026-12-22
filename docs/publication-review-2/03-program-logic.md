# 3. `ProgramLogic/`

18 files, 4,193 lines, 401 declarations. I read every line of these files myself. The verdict on
each declaration is in [`declarations/program-logic.md`](declarations/program-logic.md).

How the declarations are used (reach is the dependency closure, declaration by declaration):

| File | Lines | Decl. | Case studies and libraries | Interface only | `Lib/`, `Extensions/` only | Limits only | Tests only | Nothing |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `WeakestPre/Core.lean` | 343 | 27 | 24 | 0 | 2 | 0 | 1 | 0 |
| `WeakestPre/CallSpec.lean` | 241 | 25 | 18 | 0 | 3 | 4 | 0 | 0 |
| `WeakestPre/Step.lean` | 325 | 36 | 30 | 0 | 5 | 1 | 0 | 0 |
| `WeakestPre/WeakestPre.lean` | 404 | 50 | 38 | 3 | 1 | 1 | 6 | 1 |
| `WeakestPre/Call.lean` | 117 | 6 | 4 | 0 | 0 | 0 | 1 | 1 |
| `WeakestPre/TotalWeakestPre.lean` | 222 | 22 | 18 | 1 | 0 | 0 | 1 | 2 |
| `WeakestPre/Simulation.lean` | 191 | 11 | **0** | 0 | 3 | 0 | 3 | 5 |
| `WeakestPre/Fits.lean` | 158 | 14 | **0** | 12 | 0 | 0 | 1 | 1 |
| `WeakestPre/Adequacy.lean` | 241 | 13 | 13 | 0 | 0 | 0 | 0 | 0 |
| `WeakestPre/TotalAdequacy.lean` | 245 | 19 | 19 | 0 | 0 | 0 | 0 | 0 |
| `Knowledge/Claims.lean` | 373 | 36 | 14 | 0 | 8 | 2 | 8 | 4 |
| `Knowledge/TotalClaims.lean` | 91 | 12 | 6 | 0 | 0 | 0 | 4 | 2 |
| `Knowledge/AtRank.lean` | 94 | 7 | **0** | 3 | 0 | 0 | 4 | 0 |
| `Knowledge/Positions.lean` | 83 | 7 | **0** | 0 | 0 | 2 | 0 | 5 |
| `Formula/WeakestPre.lean` | 82 | 5 | 4 | 1 | 0 | 0 | 0 | 0 |
| `Formula/Calls.lean` | 641 | 73 | 28 | 2 | 8 | 12 | 12 | 11 |
| `Formula/CallsAlone.lean` | 79 | 6 | 1 | 0 | 0 | 2 | 0 | 3 |
| `Formula/TotalCalls.lean` | 263 | 30 | 25 | 2 | 0 | 0 | 0 | 3 |

Four files of the critical path — `Simulation.lean`, `Fits.lean`, `AtRank.lean`,
`Positions.lean`, 526 lines — hold no declaration that a case study or a library reaches. The
largest file, `Calls.lean`, is used for 28 of its 73 declarations.

The theory-level findings are in chapter 1: T3 (soundness and its base), T4 (total correctness),
T5 (the program logic is fixed at the ordinals), T6 (two knowledge interfaces, restated rules),
T2 (`Fits.lean` and `AtRank.lean` serve an obligation that nothing consumes).

## 3.1 What is strong

- **`wpPre` and the rules for any fixed point.** `Core.lean` defines the step functional once
  (Iris's, with the laters dropped) and proves the rules `wpPre_fp_*` for *any* fixed point and
  `wpPre_fold_*` for *any* pre-fixed point. `gwp`, `pwp` and `twp` and all 16 laws of HeapLang are
  instances. This is the right factoring and should be shown as a design point.
- **`Step.lean`** — `wpStep β d J W := fupd E E (wpPre W ∨ J.call W)` with the closures `bindClo`,
  `weakenClo`, `fupdClo`, `wpClo` and their compatibility — is clean: each closure is one
  definition, one `rfl` unfolding, one compatibility lemma.
- **Adequacy** is stated for any bound and for a decoder that the user gives, against the empty
  call specification, with the invariance and progress forms (`pwp_strong_adequacy`,
  `pwp_invariance_result`, `pwp_progress`, `pwp_adequacy`), and for the total logic (`twp_total`).
  All 32 declarations of the two adequacy files are used.
- **The closing theorem** `pwp_close` (`Call.lean`) and its instance for a family are short and
  say what they mean.

## 3.2 Findings

### P1 (medium). `Simulation.lean` is a file of monotonicity lemmas with no client on the user's side

Its eleven declarations are `gwp_sim`, the monotonicity of `gwp`, `pwp` and `twp` in the update
(`*_mono_fupdLe`), in the bound (`*_mono_bound`) and in a persistent frame of the call
specification. None is reached by the interface, a library or a case study; five are used by
nothing. `gwp_sim` is advertised in its docstring as the tool for compilers and has one user,
`gwp_mono_callSpec_persistent`, which has none. The file is on the path because
`Knowledge/Claims.lean` imports it for `valid_of_fupdLe`, which only `Extensions/` and two tests
use (through `Theory.Generated.valid_of_fupdLe` and `Above.import_known`). With
`Model/Inv/FUpdLe.lean` (M5), `wpPre_mono_fupdLe(_post)` in `Core.lean`,
`wpStep_mono_fupdLe_post` and `wpClo_mono_fupdLe` in `Step.lean`, and the rules stated with
`FUpdLe` (`Claims.valid_of_fupdLe`, `Claims.Consistent.valid_fupdLe`, `Claims.known_le_known`;
`Theory.Generated.valid_of_fupdLe`, `Theory.known_of_fupdLe(_triple)` in `Formula/Calls.lean`),
this is one extension — "moving a proof to another bound, decoder or call specification" — and
belongs in `Extensions/` beside its clients (`Above`, `Import`, `Link`). The rules go with the
file: they are what keeps it on the path. The name `Simulation` describes one of its eleven
statements.

The lemmas named `…_fupdLe` take the raw hypothesis
`∀ E₁ E₂ P, fupd β d E₁ E₂ P ⊢ fupd β' d' E₁ E₂ P`, not the structure `FUpdLe`; the name promises
the structure.

### P2 (medium). Rules in pairs `X_triple` / `X`

`Calls.lean` states 14 rules twice: for a claim with a precondition (`tripleClaim`) and for the
claim with precondition `True` (`callClaim`), the second derived from the first by `true_sep`
boilerplate. The census shows that the pairs are not used as pairs:
`known_consequence_triple` has two users and `known_consequence` none; `known_of_knownRuns` is
used by nothing and its `_triple` form by it alone; `known_cofix_pure_step` is used by one test
and its `_triple` form by it alone. `TotalCalls.lean` has 2 more pairs, `Extensions/…/Import.lean` 3,
`HeapLang/Sig/Claims.lean` 6.

State each rule once, for the triple; make the call claim an abbreviation whose rules are obtained
by `simp` or by a macro that generates the second form; or let `callClaim` be notation for the
triple with `True`.

### P3 (minor). General facts about languages are stated in the program logic

`instance context_id` (re-declares Iris-Lean's `instContext_id` as an instance), `context_comp`,
`PureExec.one_step` (`Core.lean`); `step_append_inv` ("a copy of Iris-Lean's private lemma"),
`not_step_nil`, `step_singleton_inv` (`TotalAdequacy.lean`). They are about any language or any
thread pool, sit in `namespace NoStepIndex` under generic names, and belong upstream; until then,
in `Prelude/`.

### P4 (minor). Names

- `gwp_acc` is paco's *accumulation*. Everywhere else in the package `_acc` is an *accessor*
  (`invAt_acc`, `handle_acc`, `inv_acc`). Rename (`gwp_accumulate`).
- Partial and total are not parallel: `gwp_weaken` against `twp_strong_mono`; `gwp_value_fupd` is
  an entailment and `twp_value_fupd` an equivalence.
- `noHyp` has the scoped notation `⊥`; `Lattice.bot` has the scoped notation `⊥`. Two notations
  with one glyph in one package.
- `gwp β d J r g E e Φ` has eight explicit arguments. The interface hides them (`S.gwpAt`), which
  is right; the theory files would read better with `β d J` as section variables made implicit
  where a hypothesis determines them.
- `Claims.known`, `Theory.known`, `Lattice.known`, `Sig.known`; `Claims.Generated`,
  `Theory.Generated`, `Lattice.Generated`, `Sig.Generated`: four layers under one word each, which
  is consistent — but see T6 for the cost.

### P5 (minor). `Positions.lean`: five of seven statements are unused

`known_of_fupdLe`, `plain_known_of_fupdLe`, `negative_elim`, `mixed_intro`, `mixed_elim` have no
user anywhere; `negative_elim` is `wand_mono_left`. The file is on the path because `Calls.lean`
imports it for `valid_of_plain`, which limits use. The theory of positions (which occurrences of a
claim may be replaced) is in `Extensions/Model/Knowledge/Polarity.lean` and the two `Replacement`
files; the two used statements can move to `Claims.lean` and the rest there.

### P6 (medium). `TotalCalls.lean` mirrors `Calls.lean`

`TotalCallOp` (mask, expression, measure) repeats `CallOp` with one more field;
`totalCallMask`/`Expr`/`Pre`/`Post` and three `eval_*` lemmas repeat the accessors and lemmas of
`Calls.lean`. `TotalCallOp` can extend `CallOp`. With T4 (a total weakest precondition against a
call specification) most of the file becomes an instance of `Calls.lean`.

### P7 (minor). `CallSpec` has an order with no order structure

`CallSpec` has `∅`, `∪`, `≤` and the indexed union `family`, with its order lemmas proved by hand
(`le_refl`, `le_trans`, `empty_le`, `le_union_left`, `le_union_right`, `union_le`, `family_mono`). The package has its own `CompleteLattice`, and the knowledge theory is stated for
one. If `CallSpec` is one (its four laws are preserved by unions and intersections of
specifications), the instance gives the lemmas, `family` is `sSup`, and `pwp_close` reads as a
statement about a post-fixed point — which is what it is.

### P8 (minor). What the program logic does not have

`ProgramG` has `stateInterp : State → iProp` and `forkPost`: no observations (so no prophecy
variables), no fork count, no step counter. The documents say that prophecy is not supported. The
type of observations `Obs` is nevertheless a parameter of every statement (through `Language`).
One table in the documents — what Iris-Lean's weakest precondition has and this one has not, and
why — would settle the question a reader has at the first signature.

It also has no second language. Every statement of `ProgramLogic/` is over any `Language` with a
`ProgramG`, and the package has one instance of `ProgramG` and one of `ProgramRank`, HeapLang's
(`HeapLang/Basic.lean` ll. 33, 40). The generality is exercised only in that three tests are
stated for every language (`Tests/ProgramLogic/WeakestPre/BackEdge.lean`, `Nested.lean`,
`Knowledge/Replacement.lean`). Nothing shows that `ProgramG` and `ProgramRank` are the right
interface for another language. A toy language of two constructors with its adequacy theorem
would, and it is the first test of H1 (the interface for any language).

### P9 (nit)

`Adequacy.lean` lines 156–157: a `with` clause continues on a line that is indented as a new
tactic.

## 3.3 File by file

### `WeakestPre/Core.lean` (343)
`ProgramG`, `Conf`, `wpPre`, its monotonicity, the rules for fixed points and pre-fixed points.
§3.1. P3, P8. `wpPre_mono_fupdLe(_post)` go with P1. `wpPre_pure_step_elim` is used by one test.

### `WeakestPre/CallSpec.lean` (241)
`CallSpec`: a specification of calls as a predicate transformer with four laws (`mono`, `wand`,
`not_value`, `mask_mono`). The notion — what the context promises about calls it does not show —
is the analogue of the function specifications of CCR and of the protocols of effect handlers; the
documents should say what it is closest to. P7. `CallSpec.triples` and three small lemmas are used
by limits only.

### `WeakestPre/Step.lean` (325)
§3.1. `fupdClo_eq` and `wpClo_eq` are `rfl` lemmas whose one use is a `simp only` in
`Extensions/ProgramLogic/WeakestPre/Link.lean` (l. 115). `wpStep_empty` is used by limits.

### `WeakestPre/WeakestPre.lean` (404)
`gwp` by `Lattice.gpaco`, `pwp` as its instance at no hypothesis, the rules, `gwp_cofix`,
`gwp_cofix_map`, `gwp_acc`, `pwp_eq_gfp`, `gwp_bind_guarded`, `gwp_atomic`. Six proof-mode instances
(M1); `addModal_fupd_gwp` is selected by nothing. Six statements are used by tests only
(`gwp_cofix_map`, `gwp_acc`, `gwp_of_pure_step_self`, `pwp_pcoind`, `pwp_mono`,
`elimAcc_gwp_nonatomic`): the accumulation rules of paco are the reason to build on `gpaco` at
all, and no library or case study uses them. Either show a proof that needs accumulation, or say
that `gpaco` is there for `wp_cofix` alone. P4.

### `WeakestPre/Call.lean` (117)
`gwp_call_le`, `wpStep_union`, `wpStep_close`, `pwp_close`, `pwp_close_union`,
`pwp_close_family`. The last has no user.

### `WeakestPre/TotalWeakestPre.lean` (222)
`twp := lfp (wpPre β d)`, induction, the rules through `wpPre_fp_*`, `twp_gwp`. T4. Six
proof-mode instances (M1), of which `elimModal_bupd_twp` and `addModal_fupd_twp` are selected by
nothing and `elimModal_fupd_twp` by `twp_bind`, on the path.

### `WeakestPre/Simulation.lean` (191)
P1.

### `WeakestPre/Fits.lean` (158)
`PostFits`, `FitsConf`, `CallSpec.PreservesFits`, `ProgramRank`, fitting of `wpPre`, `wpStep`,
`pwp`, `twp`. T2: reached by the user's side only through the `PreservesFits` obligation; the two
instances `HasRank.pwp` and `HasRank.twp`, which are what a user would store a weakest
precondition with, are used by one test and by nothing. Their two proofs repeat the bookkeeping of
`max`.

### `WeakestPre/Adequacy.lean` (241), `TotalAdequacy.lean` (245)
§3.1. `Adequate` (T10). P3, P9.

### `Knowledge/Claims.lean` (373)
The flat interface: `Claims` (decoder, mask, expression, pre- and postcondition, each a function of
the knowledge), `runOne`, `licence`, `relative`, `valid`, `Consistent`, the closing lemmas, `known`
and its rules. T6: the structure, the validity and the closing lemmas are what the formula layer
uses (14 declarations); the rules of `known` are used by tests, limits and `Extensions/`. T10:
`Consistent` is `Lattice.Consistent` written out. Four statements have no user
(`valid_of_wpPre`, `pwp_of_claim`, `Consistent.wpStep_relative`, `known_gwp_fupdLe`). The module
docstring credits relation transition systems for "consistent"; that credit should be in the
documents' related work too (it is, in `docs/consistent-knowledge.md`).

### `Knowledge/TotalClaims.lean` (91)
`total`, `RunsBelow`, `tvalid := Lattice.measured lt (total β)`, `TConsistent`, `tknown`. T4, T6,
T10. `tvalid_elim` and `tknown_cofix` have no user.

### `Knowledge/AtRank.lean` (94)
Fitting of the validity of claims. T2.

### `Knowledge/Positions.lean` (83)
P5.

### `Formula/WeakestPre.lean` (82)
`Level.gwpAt`, `Level.twpAt`, `CallPos`, `Level.claimsAt`: the weakest precondition at the decoder
of a level. Small and right. `Level.claimsAt_atRank` serves T2.

### `Formula/Calls.lean` (641)
The fragment of calls, its claims and validity, the class `Calls T J`, and the rules of the
interface. P2. Eleven statements have no user; twelve are used by tests only and twelve by limits
only. What the interface uses is `wp_close`, `valid_of_pure_step(_triple)`,
`known_intro_pure_step(_triple)`, `known_consequence_triple`, `gwp_run(_triple)` and what they rest
on: 28 of the 73 declarations.

### `Formula/CallsAlone.lean` (79)
The theory whose only fragment is the calls. `callsTheory` and its instance are used by tests (30
uses) and limits (16): a fixture. `callsView`, `callsView_valid`, `callsView_known` have no user;
the last is the one statement that connects the two knowledge interfaces, and it is stated with
the one-fragment view of `Model/Formula/Single.lean`, which only tests use (T8). It goes with that
view, and it wants a test if `Claims.known` is published (E21).

### `Formula/TotalCalls.lean` (263)
The fragment of total calls. P6, T4. `Code.totalCall` and one `eval` lemma have no user.

# Declarations: `ProgramLogic/`

Columns: **Users** = declarations that mention it, by part (kernel level, `example`s included). **Reach**: `C` in the closure of the case studies and libraries (`Examples/`, `HeapLang/Lib/`); `I` only in the closure of the interface (`HeapLang/Sig/`, `HeapLang/`, `ProofMode/`); `E` only of `Lib/` or `Extensions/`; `L` only of `Limits/`; `T` only of `Tests/`; `–` of nothing. **D** = cited in a document. **Verdict**: `keep`, `move`, `merge`, `drop`, `rename`, `test` (keep, but nothing exercises it), `decide` (depends on a finding of the report); a trailing `·` marks a verdict that is the default for the row's Reach and not a rule that names the declaration.


## `ProgramLogic/Formula/Calls.lean` — 641 lines, 73 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 36 | `Formula.CallOp` | structure | 11 (path 5, examples 6) | C | D | keep· |  |
| 44 | `Formula.calls` | abbrev | 235 (path 74, ext 24, sig 8, examples 6, tests 90, limits 33) | C | D | keep· |  |
| 54 | `Formula.tripleClaim` | abbrev | 11 (path 1, ext 1, examples 6, tests 3) | C | D | keep· |  |
| 60 | `Formula.callMask` | abbrev | 21 (path 10, ext 3, tests 1, limits 7) | C | D | keep· |  |
| 64 | `Formula.callExpr` | abbrev | 16 (path 10, ext 2, tests 1, limits 3) | C | D | keep· |  |
| 68 | `Formula.callPre` | abbrev | 27 (path 19, ext 4, tests 1, limits 3) | C | D | keep· |  |
| 72 | `Formula.callPost` | abbrev | 28 (path 19, ext 4, tests 2, limits 3) | C | D | keep· |  |
| 87 | `Formula.Code.tripleClaim` | abbrev | 28 (path 23, ext 3, sig 2) | C | D | keep· |  |
| 94 | `Formula.Code.callClaim` | abbrev | 47 (path 20, ext 3, sig 2, tests 16, limits 6) | C | D | keep· |  |
| 99 | `Formula.Code.eval_callPre_tripleClaim` | theorem | 9 (path 9) | C | D | keep· |  |
| 104 | `Formula.Code.eval_callPost_tripleClaim` | theorem | 9 (path 9) | C | D | keep· |  |
| 109 | `Formula.Code.eval_callPre_callClaim` | theorem | 1 (limits 1) | L |  | keep· | limits only |
| 113 | `Formula.Code.eval_callPost_callClaim` | theorem | 1 (limits 1) | L | D | keep· | limits only |
| 120 | `Formula.Code.call` | abbrev | 32 (tests 22, limits 10) | L | D | keep· | limits only |
| 131 | `Formula.callsClaims` | abbrev | 20 (path 17, tests 1, limits 2) | C | D | keep· |  |
| 138 | `Formula.callsLicence` | abbrev | 14 (path 11, sig 2, tests 1) | C | D | keep· |  |
| 142 | `Formula.callsRelative` | abbrev | 22 (path 12, sig 3, tests 6, limits 1) | C | D | keep· |  |
| 150 | `Formula.triples_le_family_runOne` | theorem | 2 (path 2) | – |  | drop | used only by `Formula.Theory.triples_le_knownRuns`, `Formula.triples_le_callsRelative`, dropped too |
| 172 | `Formula.triples_le_callsRelative` | theorem | 0 | – |  | drop | no user |
| 186 | `Formula.callsValidity` | def | 25 (path 12, sig 3, tests 10) | C | D | keep· |  |
| 193 | `Formula.Calls` | class | 81 (path 45, ext 21, sig 1, tests 11, limits 3) | C | D | keep· |  |
| 211 | `Formula.callsValidity_preservesFits` | theorem | 2 (path 1, tests 1) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 217 | `Formula.callsValidity_preservesFitsAll` | instance | 9 (sig 1, tests 8) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 231 | `Formula.Theory.wpAt` | abbrev | 17 (path 8, ext 1, tests 4, limits 4) | C | D | keep· |  |
| 237 | `Formula.Theory.wp` | abbrev | 29 (path 9, ext 4, tests 13, limits 3) | C | D | keep· |  |
| 242 | `Formula.Theory.plainAt` | abbrev | 10 (path 3, limits 7) | E | D | keep· | Lib/Extensions only |
| 248 | `Formula.Theory.plain` | abbrev | 24 (path 4, ext 15, tests 4, limits 1) | E | D | keep· | Lib/Extensions only |
| 255 | `Formula.Theory.plainAt_tripleClaim` | theorem | 2 (path 2) | L | D | keep· | limits only |
| 262 | `Formula.Theory.plain_tripleClaim` | theorem | 0 | – | D | drop | no user |
| 267 | `Formula.Theory.plainAt_callClaim` | theorem | 3 (path 1, limits 2) | L | D | keep· | limits only |
| 273 | `Formula.Theory.plain_callClaim` | theorem | 3 (tests 2, limits 1) | L | D | keep· | limits only |
| 284 | `Formula.Theory.knownRuns` | abbrev | 10 (path 8, ext 1, tests 1) | E | D | keep· | Lib/Extensions only |
| 293 | `Formula.Theory.knownRuns_spec_of_known_triple` | theorem | 1 (path 1) | T |  | merge | one of a pair `X` / `X_triple`, or the rule at one more layer; tests only (P2, T6) |
| 310 | `Formula.Theory.knownRuns_spec_of_known` | theorem | 1 (tests 1) | T | D | merge | one of a pair `X` / `X_triple`, or the rule at one more layer; tests only (P2, T6) |
| 317 | `Formula.Theory.triples_le_knownRuns` | theorem | 0 | – |  | drop | no user |
| 327 | `Formula.Theory.Generated.knownRuns_le_callsLicence` | theorem | 1 (path 1) | E |  | keep· | Lib/Extensions only |
| 338 | `Formula.Theory.valid_call` | theorem | 5 (path 3, limits 2) | C | D | keep· |  |
| 344 | `Formula.Theory.callsClaims_consistent` | theorem | 2 (path 2) | C | D | keep· |  |
| 348 | `Formula.Theory.known_plain` | theorem | 13 (path 2, ext 5, tests 2, limits 4) | E | D | keep· | Lib/Extensions only |
| 352 | `Formula.Theory.known_plain_of_eq` | theorem | 2 (path 1, ext 1) | E | D | keep· | Lib/Extensions only |
| 361 | `Formula.Theory.known_wp_triple` | theorem | 3 (path 3) | L | D | keep· | limits only |
| 368 | `Formula.Theory.known_wp` | theorem | 8 (tests 5, limits 3) | L | D | keep· | limits only |
| 374 | `Formula.Theory.known_wp_wand_triple` | theorem | 1 (path 1) | T | D | merge | one of a pair `X` / `X_triple`, or the rule at one more layer; tests only (P2, T6) |
| 382 | `Formula.Theory.known_wp_wand` | theorem | 1 (tests 1) | T | D | merge | one of a pair `X` / `X_triple`, or the rule at one more layer; tests only (P2, T6) |
| 388 | `Formula.Theory.wp_close` | theorem | 2 (sig 2) | C | D | keep· |  |
| 395 | `Formula.Theory.valid_of_wp_triple` | theorem | 2 (path 2) | L |  | keep· | limits only |
| 402 | `Formula.Theory.valid_of_wp` | theorem | 1 (limits 1) | L | D | keep· | limits only |
| 406 | `Formula.Theory.valid_of_pure_step_triple` | theorem | 4 (path 3, sig 1) | C |  | keep· |  |
| 413 | `Formula.Theory.valid_of_pure_step` | theorem | 2 (sig 1, tests 1) | C | D | keep· |  |
| 419 | `Formula.Theory.known_of_wp_triple` | theorem | 1 (path 1) | L | D | keep· | limits only |
| 424 | `Formula.Theory.known_of_wp` | theorem | 8 (tests 5, limits 3) | L | D | keep· | limits only |
| 429 | `Formula.Theory.known_intro_pure_step_triple` | theorem | 2 (path 1, sig 1) | C | D | keep· |  |
| 436 | `Formula.Theory.known_intro_pure_step` | theorem | 6 (sig 1, tests 4, limits 1) | C | D | keep· |  |
| 443 | `Formula.Theory.known_cofix_pure_step_triple` | theorem | 1 (path 1) | T | D | merge | one of a pair `X` / `X_triple`, or the rule at one more layer; tests only (P2, T6) |
| 450 | `Formula.Theory.known_cofix_pure_step` | theorem | 1 (tests 1) | T | D | merge | one of a pair `X` / `X_triple`, or the rule at one more layer; tests only (P2, T6) |
| 458 | `Formula.Theory.Generated.valid_of_fupdLe` | theorem | 3 (path 2, ext 1) | E | D | move | a rule of the comparison of updates, used by extensions only: `Extensions/ProgramLogic/Formula/`, with `FUpdLe.lean` (M5, P1) |
| 478 | `Formula.Theory.known_of_fupdLe_triple` | theorem | 2 (path 1, ext 1) | E |  | move | a rule of the comparison of updates, used by extensions only: `Extensions/ProgramLogic/Formula/`, with `FUpdLe.lean` (M5, P1) |
| 490 | `Formula.Theory.known_of_fupdLe` | theorem | 1 (tests 1) | T | D | merge | one of the pair with `known_of_fupdLe_triple`, which goes to `Extensions/ProgramLogic/Formula/` (M5); tests only (P2) |
| 498 | `Formula.Theory.known_of_knownRuns_triple` | theorem | 1 (path 1) | – |  | drop | used only by `Formula.Theory.known_of_knownRuns`, dropped too |
| 509 | `Formula.Theory.known_of_knownRuns` | theorem | 0 | – | D | drop | no user |
| 519 | `Formula.Theory.known_consequence_triple` | theorem | 2 (path 1, sig 1) | C | D | keep· |  |
| 537 | `Formula.Theory.known_consequence` | theorem | 0 | – | D | drop | no user |
| 547 | `Formula.Theory.known_gwp_fupdLe_triple` | theorem | 1 (path 1) | – |  | drop | used only by `Formula.Theory.known_gwp_fupdLe`, dropped too |
| 559 | `Formula.Theory.known_gwp_fupdLe` | theorem | 0 | – | D | drop | no user |
| 569 | `Formula.Theory.mixed_elim` | theorem | 2 (tests 2) | T | D | merge | one of a pair `X` / `X_triple`, or the rule at one more layer; tests only (P2, T6) |
| 582 | `Formula.gwp_run_triple` | theorem | 4 (path 3, sig 1) | C |  | keep· |  |
| 592 | `Formula.gwp_run` | theorem | 2 (path 1, sig 1) | C | D | keep· |  |
| 598 | `Formula.gwp_run_post_triple` | theorem | 2 (path 2) | T |  | merge | one of a pair `X` / `X_triple`, or the rule at one more layer; tests only (P2, T6) |
| 605 | `Formula.gwp_run_post` | theorem | 2 (path 1, tests 1) | T | D | merge | one of a pair `X` / `X_triple`, or the rule at one more layer; tests only (P2, T6) |
| 611 | `Formula.pwp_of_tripleClaim` | theorem | 0 | – |  | drop | no user |
| 617 | `Formula.pwp_of_callClaim` | theorem | 2 (tests 2) | T | D | merge | one of a pair `X` / `X_triple`, or the rule at one more layer; tests only (P2, T6) |
| 622 | `Formula.pwp_of_tripleClaim_wand` | theorem | 0 | – |  | drop | no user |
| 628 | `Formula.pwp_of_callClaim_wand` | theorem | 1 (tests 1) | T | D | merge | one of a pair `X` / `X_triple`, or the rule at one more layer; tests only (P2, T6) |

## `ProgramLogic/Formula/CallsAlone.lean` — 79 lines, 6 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 20 | `Formula.callsOnly` | abbrev | 21 (path 2, sig 4, tests 15) | C |  | keep· |  |
| 32 | `Formula.callsTheory` | abbrev | 8 (path 1, tests 7) | L | D | move | the theory with calls only is a fixture of tests and limits (T6) |
| 37 | `Formula.callsTheory_calls` | instance | 47 (tests 31, limits 16) | L | D | move | the theory with calls only is a fixture of tests and limits (T6) |
| 50 | `Formula.callsView` | abbrev | 2 (path 2) | – | D | move | `callsView_known`, the one statement that connects the two knowledge interfaces, has no user; with the one-fragment view of `Model/Formula/Single.lean` that it is stated with, to `Extensions/`; it wants a test if `Claims.known` is published, else drop (E21, T6) |
| 62 | `Formula.callsView_valid` | theorem | 1 (path 1) | – | D | move | `callsView_known`, the one statement that connects the two knowledge interfaces, has no user; with the one-fragment view of `Model/Formula/Single.lean` that it is stated with, to `Extensions/`; it wants a test if `Claims.known` is published, else drop (E21, T6) |
| 69 | `Formula.callsView_known` | theorem | 0 | – | D | move | `callsView_known`, the one statement that connects the two knowledge interfaces, has no user; with the one-fragment view of `Model/Formula/Single.lean` that it is stated with, to `Extensions/`; it wants a test if `Claims.known` is published, else drop (E21, T6) |

## `ProgramLogic/Formula/TotalCalls.lean` — 263 lines, 30 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 28 | `Formula.TotalCallOp` | structure | 10 (path 7, examples 3) | C |  | decide | the measure is `Nat` (T4) |
| 38 | `Formula.totalCalls` | abbrev | 41 (path 25, sig 13, examples 3) | C | D | keep· |  |
| 48 | `Formula.totalTripleClaim` | abbrev | 4 (path 1, examples 3) | C | D | keep· |  |
| 54 | `Formula.totalCallMask` | abbrev | 4 (path 4) | C |  | keep· |  |
| 58 | `Formula.totalCallExpr` | abbrev | 4 (path 4) | C |  | keep· |  |
| 62 | `Formula.totalCallPre` | abbrev | 5 (path 5) | C |  | keep· |  |
| 66 | `Formula.totalCallPost` | abbrev | 6 (path 6) | C |  | keep· |  |
| 70 | `Formula.TotalCallsLt` | abbrev | 6 (path 6) | C |  | decide | the measure is `Nat` (T4) |
| 74 | `Formula.totalCallsLt_wf` | theorem | 1 (path 1) | C |  | decide | the measure is `Nat` (T4) |
| 88 | `Formula.Code.totalTripleClaim` | abbrev | 9 (path 6, sig 3) | C | D | keep· |  |
| 95 | `Formula.Code.totalCallClaim` | abbrev | 6 (path 3, sig 3) | C | D | keep· |  |
| 101 | `Formula.Code.eval_totalCallPre_totalTripleClaim` | theorem | 1 (path 1) | C |  | keep· |  |
| 106 | `Formula.Code.eval_totalCallPost_totalTripleClaim` | theorem | 1 (path 1) | C |  | keep· |  |
| 111 | `Formula.Code.eval_totalCallPost_totalCallClaim` | theorem | 0 | – |  | drop | no user |
| 118 | `Formula.Code.totalCall` | abbrev | 0 | – |  | drop | no user |
| 129 | `Formula.totalCallsClaims` | abbrev | 4 (path 4) | C |  | keep· |  |
| 137 | `Formula.totalCallsValidity` | def | 10 (path 7, sig 3) | C | D | keep· |  |
| 142 | `Formula.TotalCalls` | class | 10 (path 7, sig 1, tests 2) | C | D | keep· |  |
| 154 | `Formula.totalCalls_validityFor` | instance | 0 | – |  | move | goes with the declared families: `Extensions/` or drop (T8) |
| 163 | `Formula.totalCallsValidity_preservesFits` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 168 | `Formula.totalCallsValidity_preservesFitsAll` | instance | 1 (sig 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 182 | `Formula.Theory.twp` | abbrev | 4 (path 2, sig 2) | C | D | keep· |  |
| 187 | `Formula.Level.totalAt` | abbrev | 1 (path 1) | C |  | keep· |  |
| 193 | `Formula.Theory.total` | abbrev | 2 (path 2) | C | D | keep· |  |
| 204 | `Formula.Theory.totalCallsClaims_consistent` | theorem | 1 (path 1) | C |  | keep· |  |
| 209 | `Formula.Theory.known_total` | theorem | 1 (path 1) | C | D | keep· |  |
| 214 | `Formula.Theory.known_twp_triple` | theorem | 2 (path 1, sig 1) | C | D | keep· |  |
| 224 | `Formula.Theory.known_twp` | theorem | 1 (sig 1) | C | D | keep· |  |
| 229 | `Formula.Theory.known_of_twp_triple` | theorem | 2 (path 1, sig 1) | C | D | keep· |  |
| 245 | `Formula.Theory.known_of_twp` | theorem | 1 (sig 1) | C | D | keep· |  |

## `ProgramLogic/Formula/WeakestPre.lean` — 82 lines, 5 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 33 | `Formula.Level.gwpAt` | abbrev | 41 (path 18, ext 2, sig 5, tests 12, limits 4) | C | D | keep· |  |
| 40 | `Formula.Level.twpAt` | abbrev | 8 (path 5, sig 3) | C | D | keep· |  |
| 50 | `Formula.CallPos` | inductive | 19 (path 10, examples 9) | C | D | keep· |  |
| 59 | `Formula.Level.claimsAt` | abbrev | 5 (path 5) | C | D | keep· |  |
| 70 | `Formula.Level.claimsAt_atRank` | theorem | 2 (path 2) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |

## `ProgramLogic/Knowledge/AtRank.lean` — 94 lines, 7 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 36 | `Claims.AtRank` | structure | 11 (path 8, tests 3) | I | D | decide | fitting of claims: reached only through the `PreservesFits` obligation, or by tests (T2) |
| 47 | `Claims.AtRank.fits_valid` | theorem | 4 (path 2, tests 2) | I | D | decide | fitting of claims: reached only through the `PreservesFits` obligation, or by tests (T2) |
| 60 | `Claims.AtRank.fits_generated` | theorem | 1 (path 1) | T | D | decide | fitting of claims: reached only through the `PreservesFits` obligation, or by tests (T2) |
| 64 | `Claims.AtRank.fits_known` | theorem | 3 (tests 3) | T | D | decide | fitting of claims: reached only through the `PreservesFits` obligation, or by tests (T2) |
| 76 | `Claims.AtRank.fits_tvalid` | theorem | 2 (path 2) | I | D | decide | fitting of claims: reached only through the `PreservesFits` obligation, or by tests (T2) |
| 82 | `Claims.AtRank.fits_tgenerated` | theorem | 1 (path 1) | T |  | decide | fitting of claims: reached only through the `PreservesFits` obligation, or by tests (T2) |
| 86 | `Claims.AtRank.fits_tknown` | theorem | 1 (tests 1) | T | D | decide | fitting of claims: reached only through the `PreservesFits` obligation, or by tests (T2) |

## `ProgramLogic/Knowledge/Claims.lean` — 373 lines, 36 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 30 | `Claims` | structure | 117 (path 71, ext 10, tests 27, limits 9) | C | D | keep· |  |
| 55 | `Claims.runOne` | def | 17 (path 13, tests 3, limits 1) | C | D | keep· |  |
| 73 | `Claims.licence` | def | 22 (path 15, tests 4, limits 3) | C | D | keep· |  |
| 79 | `Claims.family_runOne_spec` | theorem | 6 (path 4, tests 1, limits 1) | C |  | keep· |  |
| 87 | `Claims.licence_spec` | theorem | 5 (path 2, tests 1, limits 2) | C |  | keep· |  |
| 93 | `Claims.relative` | abbrev | 29 (path 19, tests 7, limits 3) | C | D | keep· |  |
| 101 | `Claims.valid` | def | 48 (path 34, ext 2, tests 6, limits 6) | C | D | keep· |  |
| 108 | `Claims.plain` | abbrev | 21 (path 6, ext 8, tests 5, limits 2) | E | D | decide | the flat interface to knowledge: tests, limits and extensions only (T6) |
| 114 | `Claims.Consistent` | def | 7 (path 6, limits 1) | C | D | merge | `Lattice.Consistent` of the validity, defined again: an abbreviation (T10) |
| 121 | `Claims.valid_eq` | theorem | 4 (path 2, tests 1, limits 1) | E |  | decide | the flat interface to knowledge: tests, limits and extensions only (T6) |
| 126 | `Claims.valid_pwp` | theorem | 1 (path 1) | E |  | decide | the flat interface to knowledge: tests, limits and extensions only (T6) |
| 132 | `Claims.valid_of_wpPre` | theorem | 0 | – | D | drop | no user |
| 139 | `Claims.valid_of_pure_step` | theorem | 3 (path 3) | C | D | keep· |  |
| 146 | `Claims.gwp_run` | theorem | 2 (path 2) | C | D | keep· |  |
| 160 | `Claims.gwp_run_post` | theorem | 3 (path 1, tests 2) | T | D | decide | the flat interface to knowledge: tests, limits and extensions only (T6) |
| 167 | `Claims.pwp_of_claim` | theorem | 0 | – | D | drop | no user |
| 178 | `Claims.family_runOne_step` | theorem | 2 (path 2) | C | D | keep· |  |
| 197 | `Claims.Consistent.licence_step` | theorem | 2 (path 2) | C | D | keep· |  |
| 204 | `Claims.Consistent.wpStep_relative` | theorem | 0 | – | D | drop | no user |
| 213 | `Claims.Consistent.pwp_close` | theorem | 4 (path 3, limits 1) | C | D | keep· |  |
| 218 | `Claims.Consistent.plain` | theorem | 3 (path 2, limits 1) | E | D | decide | the flat interface to knowledge: tests, limits and extensions only (T6) |
| 224 | `Claims.Generated` | abbrev | 26 (path 13, ext 2, tests 8, limits 3) | E | D | decide | the flat interface to knowledge: tests, limits and extensions only (T6) |
| 230 | `Claims.known` | def | 47 (path 18, ext 10, tests 15, limits 4) | E | D | decide | the flat interface to knowledge: tests, limits and extensions only (T6) |
| 235 | `Claims.generated_known` | theorem | 1 (path 1) | T | D | decide | the flat interface to knowledge: tests, limits and extensions only (T6) |
| 237 | `Claims.known_intro` | theorem | 6 (path 6) | L | D | decide | the flat interface to knowledge: tests, limits and extensions only (T6) |
| 241 | `Claims.known_cofix` | theorem | 2 (path 1, limits 1) | L | D | decide | the flat interface to knowledge: tests, limits and extensions only (T6) |
| 246 | `Claims.known_cofix_map` | theorem | 1 (tests 1) | T | D | decide | the flat interface to knowledge: tests, limits and extensions only (T6) |
| 253 | `Claims.known_intro_pure_step` | theorem | 1 (tests 1) | T | D | decide | the flat interface to knowledge: tests, limits and extensions only (T6) |
| 261 | `Claims.known_cofix_pure_step` | theorem | 2 (tests 2) | T | D | decide | the flat interface to knowledge: tests, limits and extensions only (T6) |
| 268 | `Claims.known_plain` | theorem | 10 (path 3, ext 3, tests 2, limits 2) | E | D | decide | the flat interface to knowledge: tests, limits and extensions only (T6) |
| 271 | `Claims.valid_consequence` | theorem | 2 (path 2) | C |  | keep· |  |
| 296 | `Claims.known_consequence` | theorem | 1 (tests 1) | T | D | decide | the flat interface to knowledge: tests, limits and extensions only (T6) |
| 305 | `Claims.known_gwp_fupdLe` | theorem | 0 | – | D | drop | no user |
| 315 | `Claims.valid_of_fupdLe` | theorem | 5 (path 3, tests 2) | E | D | move | a rule of the comparison of updates, used by extensions and tests only: `Extensions/ProgramLogic/Knowledge/`, with `FUpdLe.lean` (M5, P1) |
| 335 | `Claims.Consistent.valid_fupdLe` | theorem | 1 (path 1) | T |  | move | a rule of the comparison of updates, used by extensions and tests only: `Extensions/ProgramLogic/Knowledge/`, with `FUpdLe.lean` (M5, P1) |
| 354 | `Claims.known_le_known` | theorem | 1 (tests 1) | T | D | move | a rule of the comparison of updates, used by extensions and tests only: `Extensions/ProgramLogic/Knowledge/`, with `FUpdLe.lean` (M5, P1) |

## `ProgramLogic/Knowledge/Positions.lean` — 83 lines, 7 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 31 | `Claims.valid_of_plain` | theorem | 2 (path 2) | L | D | keep· | limits only |
| 35 | `Claims.known_of_plain` | theorem | 4 (path 1, tests 2, limits 1) | L | D | keep· | limits only |
| 40 | `Claims.known_of_fupdLe` | theorem | 0 | – | D | drop | no user; `negative_elim` is `wand_mono_left` (P5) |
| 52 | `Claims.plain_known_of_fupdLe` | theorem | 0 | – | D | drop | no user; `negative_elim` is `wand_mono_left` (P5) |
| 63 | `Claims.negative_elim` | theorem | 0 | – | D | drop | no user; `negative_elim` is `wand_mono_left` (P5) |
| 69 | `Claims.mixed_intro` | theorem | 0 | – | D | drop | no user; `negative_elim` is `wand_mono_left` (P5) |
| 75 | `Claims.mixed_elim` | theorem | 0 | – | D | drop | no user; `negative_elim` is `wand_mono_left` (P5) |

## `ProgramLogic/Knowledge/TotalClaims.lean` — 91 lines, 12 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 30 | `Claims.total` | abbrev | 12 (path 10, tests 2) | C | D | keep· |  |
| 34 | `Claims.RunsBelow` | def | 6 (path 5, tests 1) | C | D | keep· |  |
| 38 | `Claims.tvalid` | def | 12 (path 12) | C | D | keep· |  |
| 43 | `Claims.TConsistent` | def | 2 (path 2) | C |  | merge | `Lattice.Consistent` of the measured validity, defined again (T10) |
| 49 | `Claims.tvalid_intro` | theorem | 3 (path 3) | C |  | keep· |  |
| 54 | `Claims.tvalid_elim` | theorem | 0 | – |  | drop | no user |
| 58 | `Claims.TConsistent.total` | theorem | 2 (path 2) | C | D | keep· |  |
| 63 | `Claims.TGenerated` | abbrev | 4 (path 3, tests 1) | T | D | decide | the flat interface to total knowledge: tests only (T4, T6) |
| 68 | `Claims.tknown` | def | 6 (path 4, tests 2) | T | D | decide | the flat interface to total knowledge: tests only (T4, T6) |
| 73 | `Claims.tknown_total` | theorem | 1 (tests 1) | T | D | decide | the flat interface to total knowledge: tests only (T4, T6) |
| 77 | `Claims.tknown_intro` | theorem | 1 (tests 1) | T | D | decide | the flat interface to total knowledge: tests only (T4, T6) |
| 82 | `Claims.tknown_cofix` | theorem | 0 | – | D | drop | no user |

## `ProgramLogic/WeakestPre/Adequacy.lean` — 241 lines, 14 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 31 | `wptp` | abbrev | 9 (path 9) | C | D | keep· |  |
| 36 | `wptp_singleton` | theorem | 2 (path 2) | C |  | keep· |  |
| 42 | `wptp_step` | theorem | 1 (path 1) | C |  | keep· |  |
| 68 | `wptp_steps_aux` | private theorem | 1 (path 1) |  |  | keep· |  |
| 89 | `wptp_steps` | theorem | 2 (path 2) | C |  | keep· |  |
| 98 | `pwp_not_stuck` | theorem | 1 (path 1) | C |  | keep· |  |
| 114 | `wptp_progress` | theorem | 1 (path 1) | C |  | keep· |  |
| 123 | `wptp_progress_steps` | theorem | 1 (path 1) | C |  | keep· |  |
| 133 | `wptp_postconditions` | theorem | 1 (path 1) | C |  | keep· |  |
| 168 | `Adequate` | structure | 60 (path 2, hl 2, sig 4, hllib 1, examples 32, tests 15, limits 4) | C | D | keep | re-defines Iris-Lean's `adequate` (T10) |
| 182 | `pwp_strong_adequacy` | theorem | 1 (path 1) | C |  | keep· |  |
| 201 | `pwp_invariance_result` | theorem | 1 (path 1) | C |  | keep· |  |
| 214 | `pwp_progress` | theorem | 1 (path 1) | C |  | keep· |  |
| 224 | `pwp_adequacy` | theorem | 1 (hl 1) | C | D | keep· |  |

## `ProgramLogic/WeakestPre/Call.lean` — 117 lines, 6 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 35 | `CallSpec.gwp_call_le` | theorem | 6 (path 1, tests 4, limits 1) | C | D | keep· |  |
| 50 | `CallSpec.wpStep_union` | theorem | 3 (path 3) | C | D | keep· |  |
| 66 | `CallSpec.wpStep_close` | theorem | 2 (path 2) | C | D | keep· |  |
| 76 | `CallSpec.pwp_close` | theorem | 6 (path 3, tests 3) | C | D | keep· |  |
| 92 | `CallSpec.pwp_close_union` | theorem | 1 (tests 1) | T | D | keep· | tests only |
| 102 | `CallSpec.pwp_close_family` | theorem | 0 | – | D | drop | no user |

## `ProgramLogic/WeakestPre/CallSpec.lean` — 241 lines, 25 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 22 | `CallSpec` | structure | 596 (path 232, pm 6, ext 41, hl 39, sig 13, hllib 18, examples 11, tests 206, limits 30) | C | D | keep· |  |
| 44 | `CallSpec.instEmptyCollection` | instance | 203 (path 20, ext 1, hl 2, sig 13, hllib 18, examples 11, tests 113, limits 25) | C |  | keep· |  |
| 52 | `CallSpec.instUnion` | instance | 45 (path 22, ext 5, tests 16, limits 2) | C |  | keep· |  |
| 66 | `CallSpec.empty_spec` | theorem | 1 (limits 1) | L |  | keep· | limits only |
| 69 | `CallSpec.union_spec` | theorem | 2 (tests 1, limits 1) | L |  | keep· | limits only |
| 74 | `CallSpec.instLE` | instance | 45 (path 33, ext 3, tests 7, limits 2) | C |  | keep· |  |
| 82 | `CallSpec.le_refl` | theorem | 11 (path 3, tests 6, limits 2) | L |  | keep· | limits only |
| 85 | `CallSpec.le_trans` | theorem | 8 (path 3, tests 4, limits 1) | E |  | keep· | Lib/Extensions only |
| 88 | `CallSpec.empty_le` | theorem | 4 (path 1, tests 3) | C |  | keep· |  |
| 91 | `CallSpec.le_union_left` | theorem | 24 (path 9, sig 2, tests 12, limits 1) | C | D | keep· |  |
| 94 | `CallSpec.le_union_right` | theorem | 9 (path 7, tests 2) | C | D | keep· |  |
| 97 | `CallSpec.union_le` | theorem | 2 (path 2) | E | D | keep· | Lib/Extensions only |
| 102 | `CallSpec.mono_post` | theorem | 3 (path 2, ext 1) | C |  | keep· |  |
| 110 | `CallSpec.triples` | abbrev | 8 (path 3, tests 4, limits 1) | L | D | keep· | limits only |
| 134 | `CallSpec.call` | def | 36 (path 34, ext 2) | C | D | keep· |  |
| 146 | `CallSpec.call_eq` | theorem | 9 (path 7, ext 2) | C |  | keep· |  |
| 151 | `CallSpec.call_monotone` | theorem | 3 (path 3) | C |  | keep· |  |
| 156 | `CallSpec.call_le` | theorem | 6 (path 6) | C |  | keep· |  |
| 161 | `CallSpec.call_empty` | theorem | 2 (path 2) | C |  | keep· |  |
| 166 | `CallSpec.call_union` | theorem | 2 (path 1, ext 1) | C |  | keep· |  |
| 176 | `CallSpec.call_intro` | theorem | 1 (path 1) | C |  | keep· |  |
| 183 | `CallSpec.call_not_value` | theorem | 2 (path 2) | C |  | keep· |  |
| 192 | `CallSpec.call_bind` | theorem | 4 (path 4) | C |  | keep· |  |
| 220 | `CallSpec.family` | def | 19 (path 14, ext 1, tests 3, limits 1) | C | D | keep· |  |
| 231 | `CallSpec.family_mono` | theorem | 3 (path 3) | E |  | keep· | Lib/Extensions only |

## `ProgramLogic/WeakestPre/Core.lean` — 343 lines, 27 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 23 | `ProgramG` | class | 375 (path 299, pm 6, ext 35, hl 18, tests 11, limits 6) | C | D | keep· |  |
| 33 | `Conf` | abbrev | 540 (path 200, pm 6, ext 15, hl 72, sig 14, hllib 73, examples 69, tests 89, limits 2) | C | D | keep· |  |
| 45 | `wpPre` | def | 104 (path 62, ext 2, hl 35, tests 4, limits 1) | C | D | keep· |  |
| 65 | `wpPre_of_toVal_some` | theorem | 13 (path 13) | C |  | keep· |  |
| 69 | `wpPre_of_toVal_none` | theorem | 12 (path 10, hl 1, limits 1) | C |  | keep· |  |
| 76 | `wpPre_monotone` | theorem | 6 (path 6) | C |  | keep· |  |
| 88 | `fupd_wpPre` | theorem | 2 (path 2) | C | D | keep· |  |
| 99 | `context_id` | instance | 5 (path 5) | C |  | move | a general fact about languages: Prelude / upstream (P3) |
| 102 | `context_comp` | theorem | 1 (path 1) | C |  | move | a general fact about languages: Prelude / upstream (P3) |
| 111 | `wpPre_bind` | theorem | 5 (path 5) | C |  | keep· |  |
| 140 | `wpPre_mono_fupdLe_post` | theorem | 2 (path 2) | E |  | move | goes with `Simulation.lean`: `Extensions/` (P1) |
| 155 | `wpPre_mono_fupdLe` | theorem | 3 (path 2, ext 1) | E |  | move | goes with `Simulation.lean`: `Extensions/` (P1) |
| 163 | `wpPre_lift_pure_det_step` | theorem | 2 (path 2) | C |  | keep· |  |
| 182 | `wpPre_pure_step` | theorem | 5 (path 2, tests 3) | C |  | keep· |  |
| 191 | `wpPre_pure_step_elim` | theorem | 1 (tests 1) | T |  | keep· | tests only |
| 206 | `PureExec.one_step` | theorem | 3 (hl 3) | C |  | move | a general fact about languages: Prelude / upstream (P3) |
| 222 | `wpPre_fp_of_toVal_some` | theorem | 3 (path 3) | C |  | keep· |  |
| 225 | `wpPre_fp_of_toVal_none` | theorem | 3 (path 3) | C |  | keep· |  |
| 232 | `wpPre_fp_value` | theorem | 2 (path 2) | C |  | keep· |  |
| 235 | `wpPre_fp_fupd` | theorem | 1 (path 1) | C |  | keep· |  |
| 238 | `wpPre_fp_atomic` | theorem | 2 (path 2) | C |  | keep· |  |
| 277 | `wpPre_fp_step_inv` | theorem | 1 (path 1) | C |  | keep· |  |
| 298 | `wpPre_fold_some` | theorem | 1 (path 1) | C |  | keep· |  |
| 301 | `wpPre_fold_none` | theorem | 1 (path 1) | C |  | keep· |  |
| 308 | `wpPre_fold_lift_atomic_step` | theorem | 1 (hl 1) | C |  | keep· |  |
| 329 | `wpPre_fold_pure_step` | theorem | 1 (path 1) | C |  | keep· |  |
| 333 | `wpPre_fold_pure_steps` | theorem | 1 (hl 1) | C |  | keep· |  |

## `ProgramLogic/WeakestPre/Fits.lean` — 158 lines, 14 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 33 | `PostFits` | def | 12 (path 11, tests 1) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 38 | `FitsConf` | def | 9 (path 8, tests 1) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 44 | `CallSpec.PreservesFits` | class | 19 (path 12, tests 7) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 51 | `CallSpec.PreservesFits.empty` | instance | 26 (sig 1, tests 25) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 55 | `CallSpec.PreservesFits.union` | instance | 1 (path 1) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 59 | `fits_call` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 71 | `ProgramRank` | class | 25 (path 15, hl 1, tests 9) | I | D | keep· | no case study or library reaches it |
| 80 | `ProgramRank.mono` | theorem | 3 (path 3) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 86 | `fits_wpPre` | theorem | 2 (path 2) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 104 | `fits_twp` | theorem | 2 (path 2) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 109 | `fits_wpStep` | theorem | 2 (path 2) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 117 | `fits_pwp` | theorem | 2 (path 2) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 128 | `HasRank.pwp` | instance | 8 (tests 8) | T | D | decide | a native weakest precondition under an invariant: tests only (T2) |
| 142 | `HasRank.twp` | instance | 0 | – | D | decide | a native weakest precondition under an invariant: tests only (T2) |

## `ProgramLogic/WeakestPre/Simulation.lean` — 191 lines, 11 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 41 | `gwp_sim` | theorem | 1 (path 1) | – | D | move | monotonicity in the bound, the decoder and the call specification: no client on the user's side: `Extensions/` (P1) |
| 62 | `gwp_mono_fupdLe` | theorem | 2 (path 2) | E | D | move | monotonicity in the bound, the decoder and the call specification: no client on the user's side: `Extensions/` (P1) |
| 76 | `pwp_mono_fupdLe` | theorem | 5 (path 4, limits 1) | E | D | move | monotonicity in the bound, the decoder and the call specification: no client on the user's side: `Extensions/` (P1) |
| 80 | `pwp_wand_fupdLe` | theorem | 2 (path 2) | – |  | move | monotonicity in the bound, the decoder and the call specification: no client on the user's side: `Extensions/` (P1) |
| 84 | `twp_mono_fupdLe` | theorem | 1 (path 1) | T |  | move | monotonicity in the bound, the decoder and the call specification: no client on the user's side: `Extensions/` (P1) |
| 93 | `gwp_mono_bound` | theorem | 3 (tests 3) | T | D | move | monotonicity in the bound, the decoder and the call specification: no client on the user's side: `Extensions/` (P1) |
| 96 | `pwp_mono_bound` | theorem | 0 | – | D | move | monotonicity in the bound, the decoder and the call specification: no client on the user's side: `Extensions/` (P1) |
| 100 | `twp_mono_bound` | theorem | 1 (tests 1) | T |  | move | monotonicity in the bound, the decoder and the call specification: no client on the user's side: `Extensions/` (P1) |
| 113 | `wpPre_sep_persistent` | theorem | 2 (path 1, ext 1) | E |  | move | monotonicity in the bound, the decoder and the call specification: no client on the user's side: `Extensions/` (P1) |
| 137 | `wpClo_sep_persistent` | theorem | 1 (path 1) | – |  | move | monotonicity in the bound, the decoder and the call specification: no client on the user's side: `Extensions/` (P1) |
| 152 | `gwp_mono_callSpec_persistent` | theorem | 0 | – | D | move | monotonicity in the bound, the decoder and the call specification: no client on the user's side: `Extensions/` (P1) |

## `ProgramLogic/WeakestPre/Step.lean` — 325 lines, 36 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 28 | `wpStep` | def | 82 (path 66, ext 4, tests 9, limits 3) | C | D | keep· |  |
| 42 | `wpStep_eq` | theorem | 5 (path 5) | C |  | keep· |  |
| 46 | `wpStep_elim` | theorem | 8 (path 6, ext 2) | C |  | keep· |  |
| 50 | `wpStep_monotone` | theorem | 18 (path 17, ext 1) | C |  | keep· |  |
| 54 | `wpPre_wpStep` | theorem | 8 (path 4, ext 1, tests 3) | C |  | keep· |  |
| 57 | `call_wpStep` | theorem | 3 (path 2, ext 1) | C |  | keep· |  |
| 60 | `wpStep_empty` | theorem | 1 (limits 1) | L | D | keep· | limits only |
| 64 | `wpStep_mono_callSpec` | theorem | 2 (path 1, tests 1) | E |  | keep | used by `Claims.valid_pwp` of the flat interface (T6) and by one test |
| 69 | `wpStep_bind` | theorem | 4 (path 3, ext 1) | C | D | keep· |  |
| 86 | `wpStep_weaken` | theorem | 3 (path 3) | C | D | keep· |  |
| 109 | `wpStep_mono_fupdLe_post` | theorem | 1 (path 1) | E |  | move | goes with `Simulation.lean`: `Extensions/` (P1) |
| 126 | `bindClo` | def | 14 (path 14) | C |  | keep· |  |
| 133 | `weakenClo` | def | 14 (path 14) | C | D | keep· |  |
| 140 | `fupdClo` | def | 13 (path 13) | C |  | keep· |  |
| 145 | `wpClo` | def | 38 (path 36, ext 2) | C | D | keep· |  |
| 158 | `bindClo_eq` | theorem | 4 (path 3, ext 1) | C |  | keep· |  |
| 163 | `weakenClo_eq` | theorem | 3 (path 2, ext 1) | C |  | keep· |  |
| 168 | `fupdClo_eq` | theorem | 1 (ext 1) | E |  | keep | a `rfl` lemma; its one use is a `simp only` of `Extensions/ProgramLogic/WeakestPre/Link.lean` (l. 115), which the kernel does not record |
| 171 | `wpClo_eq` | theorem | 1 (ext 1) | E |  | keep | a `rfl` lemma; its one use is a `simp only` of `Extensions/ProgramLogic/WeakestPre/Link.lean` (l. 115), which the kernel does not record |
| 175 | `bindClo_monotone` | theorem | 1 (path 1) | C |  | keep· |  |
| 181 | `weakenClo_monotone` | theorem | 1 (path 1) | C |  | keep· |  |
| 185 | `fupdClo_monotone` | theorem | 1 (path 1) | C |  | keep· |  |
| 189 | `wpClo_monotone` | theorem | 11 (path 10, ext 1) | C |  | keep· |  |
| 193 | `bindClo_intro` | theorem | 2 (path 2) | C |  | keep· |  |
| 202 | `weakenClo_intro` | theorem | 2 (path 2) | C |  | keep· |  |
| 209 | `bindClo_wpClo` | theorem | 2 (path 2) | C |  | keep· |  |
| 212 | `weakenClo_wpClo` | theorem | 2 (path 2) | C |  | keep· |  |
| 216 | `fupdClo_wpClo` | theorem | 1 (path 1) | C |  | keep· |  |
| 219 | `wpClo_mono_fupdLe` | theorem | 1 (path 1) | E |  | move | goes with `Simulation.lean`: `Extensions/` (P1) |
| 235 | `le_gupaco_apply` | theorem | 4 (path 4) | C |  | keep· |  |
| 239 | `wpStep_le_gupaco_apply` | theorem | 1 (path 1) | C |  | keep· |  |
| 243 | `wpClo_gupaco_apply` | theorem | 2 (path 2) | C |  | keep· |  |
| 256 | `fupdClo_wpStep` | theorem | 1 (path 1) | C |  | keep· |  |
| 264 | `bindClo_wpStep` | theorem | 1 (path 1) | C |  | keep· |  |
| 307 | `weakenClo_wpStep` | theorem | 1 (path 1) | C |  | keep· |  |
| 317 | `wpClo_wcompatible` | theorem | 2 (path 2) | C | D | keep· |  |

## `ProgramLogic/WeakestPre/TotalAdequacy.lean` — 245 lines, 19 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 29 | `step_append_inv` | theorem | 1 (path 1) | C |  | move | a fact about thread pools of any language: Prelude / upstream (P3) |
| 45 | `not_step_nil` | theorem | 1 (path 1) | C |  | move | a fact about thread pools of any language: Prelude / upstream (P3) |
| 51 | `step_singleton_inv` | theorem | 1 (path 1) | C |  | move | a fact about thread pools of any language: Prelude / upstream (P3) |
| 63 | `twptpPre` | def | 13 (path 13) | C |  | keep· |  |
| 69 | `twptpPre_monotone` | theorem | 3 (path 3) | C |  | keep· |  |
| 74 | `twptp` | def | 11 (path 11) | C | D | keep· |  |
| 77 | `twptp_unfold` | theorem | 4 (path 4) | C |  | keep· |  |
| 80 | `twptp_ind` | theorem | 2 (path 2) | C |  | keep· |  |
| 84 | `twptp_ind_strong` | theorem | 2 (path 2) | C |  | keep· |  |
| 89 | `twptpPre_intro` | theorem | 4 (path 4) | C |  | keep· |  |
| 98 | `twptpPre_elim` | theorem | 3 (path 3) | C |  | keep· |  |
| 106 | `twptp_perm` | theorem | 1 (path 1) | C |  | keep· |  |
| 121 | `twptp_nil` | theorem | 1 (path 1) | C |  | keep· |  |
| 125 | `twptp_app_inner` | private theorem | 1 (path 1) | C |  | keep· |  |
| 152 | `twptp_app` | theorem | 2 (path 2) | C |  | keep· |  |
| 164 | `twptp_of_bigSepL` | theorem | 1 (path 1) | C |  | keep· |  |
| 172 | `twp_twptp` | theorem | 1 (path 1) | C | D | keep· |  |
| 204 | `twptp_total` | theorem | 1 (path 1) | C | D | keep· |  |
| 230 | `twp_total` | theorem | 1 (hl 1) | C | D | keep· |  |

## `ProgramLogic/WeakestPre/TotalWeakestPre.lean` — 222 lines, 22 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 28 | `twp` | def | 102 (path 30, hl 34, sig 4, hllib 2, examples 4, tests 28) | C | D | decide | no call specification (T4) |
| 35 | `twpConf` | abbrev | 26 (path 9, hl 17) | C |  | keep· |  |
| 44 | `twp_unfold` | theorem | 24 (path 7, hl 17) | C | D | keep· |  |
| 48 | `twp_ind` | theorem | 4 (path 3, tests 1) | C | D | keep· |  |
| 52 | `twp_ind_strong` | theorem | 2 (path 2) | C | D | keep· |  |
| 57 | `twp_of_toVal_some` | theorem | 1 (path 1) | C |  | keep· |  |
| 60 | `twp_value_fupd` | theorem | 2 (path 1, hl 1) | C |  | keep· |  |
| 63 | `twp_value` | theorem | 1 (hl 1) | C | D | keep· |  |
| 66 | `fupd_twp` | theorem | 5 (path 4, sig 1) | C | D | keep· |  |
| 69 | `twp_atomic` | theorem | 2 (path 2) | C | D | keep· |  |
| 81 | `elimModal_fupd_twp` | instance | 4 (path 1, hllib 1, examples 1, tests 1) | C |  | keep | a proof-mode instance that proofs of the critical path select: it stays below them, in a file or under a heading of its own (M1) |
| 87 | `elimModal_bupd_twp` | instance | 0 | – |  | test | proof-mode instance that nothing selects: a test, or drop (M1) |
| 93 | `elimModal_fupd_twp_atomic` | instance | 3 (examples 2, tests 1) | C | D | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |
| 100 | `addModal_fupd_twp` | instance | 0 | – |  | test | proof-mode instance that nothing selects: a test, or drop (M1) |
| 112 | `twp_strong_mono` | theorem | 3 (path 3) | C | D | keep· |  |
| 137 | `twp_mono` | theorem | 3 (path 2, sig 1) | C |  | keep· |  |
| 145 | `twp_wand` | theorem | 9 (path 2, sig 5, tests 2) | C | D | keep· |  |
| 153 | `twp_bind` | theorem | 1 (hl 1) | C | D | keep· |  |
| 181 | `twp_fupd` | theorem | 2 (path 1, sig 1) | I |  | keep· | no case study or library reaches it |
| 188 | `elimAcc_twp_atomic` | instance | 2 (hllib 1, tests 1) | C |  | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |
| 197 | `elimAcc_twp_nonatomic` | instance | 1 (tests 1) | T |  | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |
| 215 | `twp_gwp` | theorem | 1 (sig 1) | C | D | keep· |  |

## `ProgramLogic/WeakestPre/WeakestPre.lean` — 404 lines, 51 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 36 | `noHyp` | abbrev | 343 (path 76, ext 6, hl 9, sig 9, hllib 67, examples 58, tests 100, limits 18) | C |  | keep | a second `⊥` beside `Lattice.bot` (P4) |
| 40 | `noHyp_eq_bot` | theorem | 4 (path 3, ext 1) | C |  | keep· |  |
| 43 | `«term⊥»` | def | 0 |  |  | keep | a second `⊥` beside `Lattice.bot` (P4) |
| 51 | `gwp` | def | 348 (path 53, pm 2, ext 3, hl 37, sig 1, hllib 65, examples 55, tests 124, limits 8) | C | D | keep· |  |
| 60 | `pwp` | abbrev | 157 (path 49, ext 3, hl 4, sig 3, hllib 18, examples 11, tests 59, limits 10) | C | D | keep· |  |
| 68 | `gwpConf` | abbrev | 57 (path 28, pm 6, ext 1, hl 17, tests 4, limits 1) | C |  | keep· |  |
| 74 | `pwpConf` | abbrev | 43 (path 26, ext 3, tests 11, limits 3) | C |  | keep· |  |
| 87 | `gwp_base` | theorem | 7 (path 3, pm 1, ext 1, tests 2) | C |  | keep· |  |
| 90 | `gwp_step` | theorem | 6 (path 5, ext 1) | C |  | keep· |  |
| 94 | `wpPre_gwp` | theorem | 3 (path 2, hl 1) | C |  | keep· |  |
| 98 | `call_gwp` | theorem | 1 (path 1) | C |  | keep· |  |
| 102 | `wpStep_gwp_fold` | theorem | 2 (path 2) | C |  | keep· |  |
| 107 | `wpPre_gwp_fold` | theorem | 18 (path 2, hl 16) | C |  | keep· |  |
| 112 | `gwp_value_fupd` | theorem | 2 (path 1, hl 1) | C |  | keep· |  |
| 115 | `gwp_value` | theorem | 7 (path 1, hl 2, tests 1, limits 3) | C |  | keep· |  |
| 120 | `fupd_gwp` | theorem | 11 (path 4, sig 1, tests 3, limits 3) | C |  | keep· |  |
| 124 | `gwp_weaken` | theorem | 6 (path 6) | C | D | keep· |  |
| 129 | `gwp_bind_wand` | theorem | 2 (path 2) | C |  | keep· |  |
| 135 | `gwp_bind` | theorem | 5 (path 3, ext 1, hl 1) | C | D | keep· |  |
| 144 | `gwp_mono` | theorem | 3 (path 2, sig 1) | I |  | keep· | no case study or library reaches it |
| 152 | `gwp_mask_mono` | theorem | 6 (path 1, ext 2, tests 2, limits 1) | E |  | keep· | Lib/Extensions only |
| 160 | `gwp_fupd` | theorem | 2 (path 1, sig 1) | C |  | keep· |  |
| 167 | `gwp_wand` | theorem | 8 (path 2, sig 1, tests 5) | C |  | keep· |  |
| 175 | `elimModal_fupd_gwp` | instance | 22 (hllib 4, examples 5, tests 12, limits 1) | C |  | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |
| 182 | `elimModal_bupd_gwp` | instance | 7 (hllib 4, examples 1, tests 2) | C |  | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |
| 188 | `addModal_fupd_gwp` | instance | 0 | – |  | test | proof-mode instance that nothing selects: a test, or drop (M1) |
| 195 | `gwp_hyp_mono` | theorem | 4 (path 4) | C |  | keep· |  |
| 199 | `gwp_mono_callSpec` | theorem | 7 (path 2, ext 1, tests 4) | C |  | keep· |  |
| 204 | `gwp_of_empty` | theorem | 2 (path 1, tests 1) | C |  | keep· |  |
| 209 | `gwp_cofix` | theorem | 2 (path 1, pm 1) | C | D | keep· |  |
| 215 | `gwp_cofix_map` | theorem | 1 (tests 1) | T | D | keep· | tests only |
| 222 | `gwp_acc` | theorem | 2 (path 2) | T |  | rename | `_acc` is the suffix of accessors (`invAt_acc`); this is accumulation (P4) |
| 230 | `gwp_lift_pure_det_step` | theorem | 1 (path 1) | C |  | keep· |  |
| 236 | `gwp_pure_step` | theorem | 6 (path 2, tests 2, limits 2) | C |  | keep· |  |
| 244 | `gwp_pure_steps` | theorem | 1 (hl 1) | C |  | keep· |  |
| 256 | `gwp_of_pure_step_self` | theorem | 1 (tests 1) | T |  | keep· | tests only |
| 280 | `gwp_of_pwp` | theorem | 3 (path 2, hl 1) | I |  | keep· | no case study or library reaches it |
| 283 | `gwp_of_pwp_bot` | theorem | 7 (path 3, hl 1, sig 2, tests 1) | C |  | keep· |  |
| 286 | `pwp_pcoind` | theorem | 1 (tests 1) | T |  | keep· | tests only |
| 290 | `pwp_mono` | theorem | 2 (path 1, tests 1) | T |  | keep· | tests only |
| 293 | `pwp_wand` | theorem | 5 (path 3, ext 1, tests 1) | C |  | keep· |  |
| 305 | `pwp_bot_eq_gpaco` | theorem | 3 (path 2, ext 1) | C |  | keep· |  |
| 311 | `pwp_eq_gfp` | theorem | 1 (path 1) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 314 | `pwp_unfold` | theorem | 7 (path 6, limits 1) | C |  | keep· |  |
| 321 | `pwp_value_inv` | theorem | 1 (limits 1) | L |  | keep· | limits only |
| 326 | `gwp_bind_guarded` | theorem | 5 (hl 4, tests 1) | C | D | keep· |  |
| 359 | `pwp_empty_fp` | theorem | 4 (path 4) | C | D | keep· |  |
| 366 | `gwp_atomic` | theorem | 2 (path 2) | C | D | keep· |  |
| 374 | `elimModal_fupd_gwp_atomic` | instance | 43 (hllib 11, examples 11, tests 19, limits 2) | C |  | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |
| 382 | `elimAcc_gwp_atomic` | instance | 7 (hllib 7) | C |  | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |
| 391 | `elimAcc_gwp_nonatomic` | instance | 1 (tests 1) | T |  | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |

# Declarations: `Extensions/`, `Lib/`, `ProofMode/`

Columns: **Users** = declarations that mention it, by part (kernel level, `example`s included). **Reach**: `C` in the closure of the case studies and libraries (`Examples/`, `HeapLang/Lib/`); `I` only in the closure of the interface (`HeapLang/Sig/`, `HeapLang/`, `ProofMode/`); `E` only of `Lib/` or `Extensions/`; `L` only of `Limits/`; `T` only of `Tests/`; `–` of nothing. **D** = cited in a document. **Verdict**: `keep`, `move`, `merge`, `drop`, `rename`, `test` (keep, but nothing exercises it), `decide` (depends on a finding of the report); a trailing `·` marks a verdict that is the default for the row's Reach and not a rule that names the declaration.


## `Extensions/Model/Formula/Above.lean` — 115 lines, 11 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 29 | `Formula.Level.Above` | structure | 16 (ext 15, tests 1) | E | D | keep· | Lib/Extensions only |
| 41 | `Formula.Level.Above.fitsAll` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 46 | `Formula.Level.Above.fits_eval` | theorem | 3 (ext 3) | E | D | keep· | Lib/Extensions only |
| 49 | `Formula.Level.Above.fupdLe` | theorem | 3 (ext 2, tests 1) | E | D | keep· | Lib/Extensions only |
| 64 | `Formula.Level.above` | abbrev | 5 (ext 5) | E | D | keep· | Lib/Extensions only |
| 78 | `Formula.Level.above_rest_of_lt` | theorem | 2 (ext 1, tests 1) | E | D | keep· | Lib/Extensions only |
| 82 | `Formula.Level.above_rest_of_not_lt` | theorem | 1 (tests 1) | T | D | keep· | tests only |
| 86 | `Formula.Level.above_above` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 91 | `Formula.Level.above_algebraIn` | instance | 2 (tests 2) | T |  | keep· | tests only |
| 103 | `Formula.Theory.above` | abbrev | 5 (ext 1, tests 4) | E | D | keep· | Lib/Extensions only |
| 107 | `Formula.Theory.above_above` | theorem | 1 (tests 1) | T | D | keep· | tests only |

## `Extensions/Model/Formula/Replacement.lean` — 148 lines, 13 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 28 | `Formula.replaceLocal` | def | 10 (ext 9, tests 1) | E | D | keep· | Lib/Extensions only |
| 36 | `Formula.replaceLocal_inject` | theorem | 4 (ext 3, tests 1) | E |  | keep· | Lib/Extensions only |
| 43 | `Formula.replaceLocal_of_ne` | theorem | 2 (ext 2) | E |  | keep· | Lib/Extensions only |
| 50 | `Formula.replaceLocal_cases` | theorem | 4 (ext 4) | E |  | keep· | Lib/Extensions only |
| 69 | `Polarity.inject` | def | 9 (ext 7, tests 2) | E | D | keep· | Lib/Extensions only |
| 74 | `Polarity.inject_pos` | theorem | 2 (ext 1, tests 1) | E | D | keep· | Lib/Extensions only |
| 77 | `Polarity.inject_neg` | theorem | 2 (ext 1, tests 1) | E | D | keep· | Lib/Extensions only |
| 80 | `Moves.claim_inject` | theorem | 1 (tests 1) | T | D | keep· | tests only |
| 97 | `Polarity.replaces_replaceLocal` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 111 | `Moves.to_replaceLocal` | theorem | 2 (ext 1, tests 1) | E | D | keep· | Lib/Extensions only |
| 120 | `Moves.of_replaceLocal` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 136 | `Formula.Theory.Generated.positive` | theorem | 1 (tests 1) | T | D | keep· | tests only |
| 140 | `Formula.Theory.Generated.negative` | theorem | 0 | – | D | keep | no user, not even a test: an extension should be exercised |

## `Extensions/Model/Knowledge/Monotone.lean` — 41 lines, 5 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 19 | `Lattice.known_generated_eq_gfp` | theorem | 0 | – | D | move | the theorem that the construction generalizes coinduction: beside `known`, as `known_eq_gfp_of_monotone`, with a test (T10) |
| 23 | `Lattice.le_knownAt_of_monotone` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 27 | `Lattice.knownAt_eq_apply_of_monotone` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 32 | `Lattice.knownAt_lfp` | theorem | 0 | – | D | keep | no user, not even a test: an extension should be exercised |
| 35 | `Lattice.lfp_le_knownAt` | theorem | 0 | – | D | keep | no user, not even a test: an extension should be exercised |

## `Extensions/Model/Knowledge/Polarity.lean` — 185 lines, 22 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 23 | `Polarity` | structure | 67 (ext 53, tests 14) | E | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 35 | `Polarity.flip` | def | 10 (ext 6, tests 4) | E | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 40 | `Polarity.replaces` | abbrev | 26 (ext 26) | E | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 45 | `Polarity.replaces_flip` | theorem | 5 (ext 5) | E |  | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 51 | `Moves` | def | 40 (ext 38, tests 2) | E | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 62 | `Moves.const` | theorem | 5 (ext 2, tests 3) | E | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 65 | `Moves.pure` | theorem | 0 | – | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 68 | `Moves.claim` | theorem | 5 (ext 1, tests 4) | E | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 73 | `Moves.sep` | theorem | 2 (ext 1, tests 1) | E | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 77 | `Moves.wand` | theorem | 4 (tests 4) | T | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 87 | `Moves.or` | theorem | 0 | – | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 90 | `Moves.and` | theorem | 0 | – | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 94 | `Moves.imp` | theorem | 0 | – |  | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 105 | `Moves.intuitionistically` | theorem | 2 (tests 2) | T | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 112 | `Moves.persistently` | theorem | 0 | – |  | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 119 | `Moves.bupd` | theorem | 0 | – | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 122 | `Moves.forall` | theorem | 2 (tests 2) | T | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 126 | `Moves.exists` | theorem | 1 (tests 1) | T | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 130 | `Moves.bigSepL` | theorem | 1 (tests 1) | T | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 139 | `Moves.weaken` | theorem | 0 | – |  | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 152 | `Moves.comp` | theorem | 0 | – | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |
| 170 | `Moves.elim` | theorem | 9 (ext 8, tests 1) | E | D | move | a calculus for any BI, with nothing about knowledge: a directory of its own / upstream (X1) |

## `Extensions/Model/Knowledge/Robust.lean` — 120 lines, 24 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 27 | `Lattice.Robust` | def | 4 (ext 4) | E | D | rename | two names that differ by case (T10) |
| 31 | `Lattice.robust` | def | 9 (ext 9) | E | D | rename | two names that differ by case (T10) |
| 36 | `Lattice.robust_le_apply` | theorem | 3 (ext 3) | E | D | keep· | Lib/Extensions only |
| 38 | `Lattice.le_robust` | theorem | 2 (ext 2) | E | D | keep· | Lib/Extensions only |
| 41 | `Lattice.robust_monotone` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 44 | `Lattice.robust_iff` | theorem | 2 (ext 2) | E | D | keep· | Lib/Extensions only |
| 49 | `Lattice.knownAmong` | def | 13 (ext 12, tests 1) | E | D | keep· | Lib/Extensions only |
| 53 | `Lattice.knownAmong_unfold` | theorem | 2 (ext 2) | E | D | keep· | Lib/Extensions only |
| 56 | `Lattice.robust_knownAmong` | theorem | 2 (ext 2) | E | D | keep· | Lib/Extensions only |
| 59 | `Lattice.Robust.le_knownAmong` | theorem | 2 (ext 2) | E | D | keep· | Lib/Extensions only |
| 61 | `Lattice.knownAmong_consistent` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 64 | `Lattice.knownAmong_const` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 70 | `Lattice.robust_known` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 72 | `Lattice.knownAmong_le_known` | theorem | 1 (ext 1) | E | D | decide | optimality holds under a weaker hypothesis at a smaller class (T1) |
| 76 | `Lattice.knownAmong_generated` | theorem | 2 (ext 1, tests 1) | E | D | decide | optimality holds under a weaker hypothesis at a smaller class (T1) |
| 87 | `Lattice.env` | def | 8 (ext 8) | E | D | merge | `env F` is `robust (fun _ => True) F` (T10) |
| 91 | `Lattice.env_le_apply` | theorem | 3 (ext 3) | E |  | merge | `env F` is `robust (fun _ => True) F` (T10) |
| 93 | `Lattice.le_env` | theorem | 2 (ext 2) | E |  | merge | `env F` is `robust (fun _ => True) F` (T10) |
| 96 | `Lattice.env_monotone` | theorem | 0 | – | D | merge | `env F` is `robust (fun _ => True) F` (T10) |
| 99 | `Lattice.env_le` | theorem | 0 | – | D | merge | `env F` is `robust (fun _ => True) F` (T10) |
| 101 | `Lattice.le_env_of_monotone` | theorem | 0 | – | D | merge | `env F` is `robust (fun _ => True) F` (T10) |
| 105 | `Lattice.env_not` | theorem | 1 (ext 1) | E | D | merge | `env F` is `robust (fun _ => True) F` (T10) |
| 109 | `Lattice.gfp_env_not` | theorem | 1 (ext 1) | E |  | keep· | Lib/Extensions only |
| 112 | `Lattice.exists_gfp_env_ne` | theorem | 0 | – | D | keep | no user, not even a test: an extension should be exercised |

## `Extensions/Model/Knowledge/Strata.lean` — 65 lines, 6 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 22 | `Lattice.knownStrat` | def | 8 (ext 5, tests 3) | E | D | keep· | Lib/Extensions only |
| 33 | `Lattice.knownStrat_eq` | theorem | 4 (ext 3, tests 1) | E | D | keep· | Lib/Extensions only |
| 38 | `Lattice.knownStrat_consistent` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 44 | `Lattice.knownStrat_generated_consistent` | theorem | 1 (tests 1) | T | D | keep· | tests only |
| 49 | `Lattice.knownStrat_eq_of_const` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 54 | `Lattice.eq_knownStrat_of_const` | theorem | 0 | – | D | keep | no user, not even a test: an extension should be exercised |

## `Extensions/Model/Tower/Floor.lean` — 51 lines, 8 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 21 | `floor` | def | 13 (ext 7, tests 4, limits 2) | E | D | keep· | Lib/Extensions only |
| 26 | `floor_holds_sect` | theorem | 3 (ext 2, limits 1) | E |  | keep· | Lib/Extensions only |
| 30 | `fits_floor` | theorem | 3 (ext 2, tests 1) | E | D | keep· | Lib/Extensions only |
| 32 | `floor_elim` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 36 | `floor_intro` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 41 | `floor_mono` | theorem | 0 | – |  | keep | no user, not even a test: an extension should be exercised |
| 44 | `floor_of_fits` | theorem | 2 (ext 1, tests 1) | E | D | keep· | Lib/Extensions only |
| 46 | `fits_iff_floor_eq` | theorem | 0 | – | D | keep | no user, not even a test: an extension should be exercised |

## `Extensions/ProgramLogic/Formula/Import.lean` — 120 lines, 10 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 27 | `Formula.Level.promoteCall` | def | 15 (ext 9, tests 6) | E | D | keep· | Lib/Extensions only |
| 39 | `Formula.Level.Above.eval_callPre_promoteCall` | theorem | 2 (ext 2) | E |  | keep· | Lib/Extensions only |
| 43 | `Formula.Level.Above.eval_callPost_promoteCall` | theorem | 2 (ext 2) | E | D | keep· | Lib/Extensions only |
| 50 | `Formula.Level.Above.known_wp_triple` | theorem | 2 (ext 2) | E | D | keep· | Lib/Extensions only |
| 57 | `Formula.Level.Above.known_wp` | theorem | 3 (tests 3) | T | D | keep· | tests only |
| 63 | `Formula.Level.Above.known_wp_wand_triple` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 71 | `Formula.Level.Above.known_wp_wand` | theorem | 0 | – | D | keep | no user, not even a test: an extension should be exercised |
| 80 | `Formula.Level.Above.import_plain_triple` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 91 | `Formula.Level.Above.import_plain` | theorem | 2 (tests 2) | T | D | keep· | tests only |
| 104 | `Formula.Level.Above.import_known` | theorem | 1 (tests 1) | T | D | keep· | tests only |

## `Extensions/ProgramLogic/Formula/Replacement.lean` — 108 lines, 14 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 27 | `Formula.Theory.plainKnown` | def | 15 (ext 13, tests 2) | E | D | keep· | Lib/Extensions only |
| 35 | `Formula.Theory.plainKnown_inject` | theorem | 1 (tests 1) | T | D | keep· | tests only |
| 39 | `Formula.Theory.plainKnown_of_ne` | theorem | 0 | – | D | keep | no user, not even a test: an extension should be exercised |
| 43 | `Formula.Theory.known_le_plainKnown` | theorem | 0 | – | D | keep | no user, not even a test: an extension should be exercised |
| 50 | `Formula.Theory.replaces_known_plainKnown` | theorem | 2 (ext 2) | E | D | keep· | Lib/Extensions only |
| 56 | `Formula.Theory.replaces_plainKnown_known` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 61 | `Formula.Theory.withdraw_persistent` | theorem | 0 | – | D | keep | no user, not even a test: an extension should be exercised |
| 66 | `Formula.Theory.deposit_persistent` | theorem | 0 | – | D | keep | no user, not even a test: an extension should be exercised |
| 71 | `Formula.Theory.withdraw` | theorem | 2 (ext 2) | E | D | keep· | Lib/Extensions only |
| 76 | `Formula.Theory.deposit` | theorem | 2 (ext 2) | E | D | keep· | Lib/Extensions only |
| 81 | `Formula.Theory.withdraw_inject` | theorem | 1 (tests 1) | T | D | keep· | tests only |
| 87 | `Formula.Theory.deposit_inject` | theorem | 1 (tests 1) | T | D | keep· | tests only |
| 93 | `Formula.Theory.positive` | theorem | 1 (tests 1) | T | D | keep· | tests only |
| 98 | `Formula.Theory.negative` | theorem | 0 | – | D | keep | no user, not even a test: an extension should be exercised |

## `Extensions/ProgramLogic/Knowledge/Replacement.lean` — 83 lines, 10 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 31 | `Claims.replaces_known_plain` | theorem | 2 (ext 2) | E | D | merge | the eight rules of `Extensions/ProgramLogic/Formula/Replacement.lean` for the flat family (X2, T6) |
| 37 | `Claims.replaces_plain_known` | theorem | 1 (ext 1) | E | D | merge | the eight rules of `Extensions/ProgramLogic/Formula/Replacement.lean` for the flat family (X2, T6) |
| 42 | `Claims.withdraw_persistent` | theorem | 0 | – | D | merge | the eight rules of `Extensions/ProgramLogic/Formula/Replacement.lean` for the flat family (X2, T6) |
| 47 | `Claims.deposit_persistent` | theorem | 0 | – | D | merge | the eight rules of `Extensions/ProgramLogic/Formula/Replacement.lean` for the flat family (X2, T6) |
| 53 | `Claims.withdraw` | theorem | 1 (ext 1) | E | D | merge | the eight rules of `Extensions/ProgramLogic/Formula/Replacement.lean` for the flat family (X2, T6) |
| 58 | `Claims.deposit` | theorem | 2 (ext 1, tests 1) | E | D | merge | the eight rules of `Extensions/ProgramLogic/Formula/Replacement.lean` for the flat family (X2, T6) |
| 63 | `Claims.positive` | theorem | 1 (tests 1) | T | D | merge | the eight rules of `Extensions/ProgramLogic/Formula/Replacement.lean` for the flat family (X2, T6) |
| 67 | `Claims.negative` | theorem | 1 (tests 1) | T | D | merge | the eight rules of `Extensions/ProgramLogic/Formula/Replacement.lean` for the flat family (X2, T6) |
| 71 | `Claims.Generated.positive` | theorem | 0 | – | D | merge | the eight rules of `Extensions/ProgramLogic/Formula/Replacement.lean` for the flat family (X2, T6) |
| 75 | `Claims.Generated.negative` | theorem | 0 | – | D | merge | the eight rules of `Extensions/ProgramLogic/Formula/Replacement.lean` for the flat family (X2, T6) |

## `Extensions/ProgramLogic/WeakestPre/Link.lean` — 260 lines, 14 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 36 | `CallSpec.Frames` | def | 9 (ext 9) | E | D | keep· | Lib/Extensions only |
| 42 | `CallSpec.Frames.of_const` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 46 | `CallSpec.Frames.empty` | theorem | 1 (tests 1) | T | D | keep· | tests only |
| 49 | `CallSpec.Frames.union` | theorem | 0 | – | D | keep | no user, not even a test: an extension should be exercised |
| 53 | `CallSpec.Frames.family` | theorem | 0 | – | D | keep | no user, not even a test: an extension should be exercised |
| 58 | `CallSpec.Frames.sep_spec` | theorem | 0 | – | D | keep | no user, not even a test: an extension should be exercised |
| 81 | `linkMap` | def | 6 (ext 6) | E |  | keep· | Lib/Extensions only |
| 88 | `linkMap_intro` | theorem | 4 (ext 4) | E |  | keep· | Lib/Extensions only |
| 95 | `linkMap_galois` | theorem | 1 (ext 1) | E |  | keep· | Lib/Extensions only |
| 111 | `linkMap_wpClo` | theorem | 1 (ext 1) | E |  | keep· | Lib/Extensions only |
| 144 | `wpStep_linkMap` | theorem | 1 (ext 1) | E |  | keep· | Lib/Extensions only |
| 178 | `CallSpec.wpStep_link` | theorem | 1 (ext 1) | E |  | keep· | Lib/Extensions only |
| 219 | `CallSpec.pwp_close_frame` | theorem | 1 (ext 1) | E | D | keep· | Lib/Extensions only |
| 245 | `CallSpec.pwp_link` | theorem | 1 (tests 1) | T | D | keep· | tests only |

## `Lib/GhostMap.lean` — 350 lines, 53 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 26 | `GhostMapR` | abbrev | 22 (lib 5, tests 17) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 31 | `GhostMapIn` | class | 49 (lib 48, tests 1) | E | D | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 42 | `GhostMapIn.refl` | instance | 24 (lib 20, tests 4) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 44 | `GhostMapIn.left` | instance | 5 (lib 1, tests 4) | E | D | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 47 | `GhostMapIn.right` | instance | 4 (tests 4) | T | D | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 55 | `ghostMapAuth` | def | 35 (lib 33, tests 2) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 59 | `ghostMapElem` | def | 33 (lib 30, tests 3) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 63 | `«term_↪●MAP{_}_»` | def | 0 |  |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 65 | `«term_↪●MAP_»` | def | 0 |  |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 67 | `«term_↪◯MAP[_]{_}_»` | def | 0 |  |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 69 | `«term_↪◯MAP[_]_»` | def | 0 |  |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 77 | `HasRank.ghostMapElem` | instance | 1 (tests 1) | T |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 81 | `ghostMapElem_persistent` | instance | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 85 | `ghostMapElem_op` | theorem | 2 (lib 2) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 90 | `ghostMapElem_fractional` | instance | 1 (lib 1) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 94 | `asFractional_ghostMapElem` | instance | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 101 | `ghostMapElem_valid` | theorem | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 104 | `ghostMapElem_valid_2` | theorem | 3 (lib 3) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 110 | `ghostMapElem_agree` | theorem | 1 (lib 1) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 114 | `ghostMapElem_combine` | theorem | 1 (lib 1) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 122 | `combineSepGives_ghostMapElem` | instance | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 128 | `combineSepAs_ghostMapElem` | instance | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 135 | `ghostMapElem_frac_ne` | theorem | 1 (lib 1) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 141 | `ghostMapElem_ne` | theorem | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 148 | `ghostMapElem_persist` | theorem | 2 (lib 2) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 152 | `ghostMapElem_unpersist` | theorem | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 160 | `HasRank.ghostMapAuth` | instance | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 164 | `ghostMapAuth_persistent` | instance | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 168 | `ghostMapAuth_op` | theorem | 1 (lib 1) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 173 | `ghostMapAuth_fractional` | instance | 1 (lib 1) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 177 | `asFractional_ghostMapAuth` | instance | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 183 | `ghostMapAuth_valid` | theorem | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 186 | `ghostMapAuth_valid_2` | theorem | 1 (lib 1) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 194 | `ghostMapAuth_agree` | theorem | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 198 | `ghostMapAuth_persist` | theorem | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 201 | `ghostMapAuth_unpersist` | theorem | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 209 | `ghostMap_lookup` | theorem | 3 (lib 3) | E | D | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 221 | `combineSepGives_ghostMapAuth_ghostMapElem` | instance | 1 (tests 1) | T |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 227 | `combineSepGives_ghostMapElem_ghostMapAuth` | instance | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 233 | `ghostMap_insert` | theorem | 2 (lib 2) | E | D | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 241 | `ghostMap_insert_persist` | theorem | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 247 | `ghostMap_delete` | theorem | 1 (lib 1) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 254 | `ghostMap_update` | theorem | 1 (tests 1) | T | D | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 263 | `ghostMap_lookup_big` | theorem | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 273 | `ghostMap_insert_big` | theorem | 2 (lib 2) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 285 | `ghostMap_insert_persist_big` | theorem | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 293 | `ghostMap_delete_big` | theorem | 1 (tests 1) | T |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 302 | `ghostMap_update_big` | theorem | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 319 | `ghostMap_alloc_strong_empty` | theorem | 1 (lib 1) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 325 | `ghostMap_alloc_strong` | theorem | 2 (lib 2) | E |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 336 | `ghostMap_alloc_cofinite` | theorem | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 340 | `ghostMap_alloc` | theorem | 1 (tests 1) | T |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |
| 345 | `ghostMap_alloc_empty` | theorem | 0 | – |  | decide | the algebra is that of the heap (`rfl`); no client but two tests: derive from, or merge with, `Lib/Heap` (X4) |

## `Lib/GhostVar.lean` — 147 lines, 24 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 26 | `GhostVarR` | abbrev | 38 (lib 21, tests 17) | E |  | decide | no client but tests (X4) |
| 32 | `ghostVar` | def | 24 (lib 20, tests 4) | E |  | decide | no client but tests (X4) |
| 36 | `«term_↪VAR{_}_»` | def | 0 |  |  | decide | no client but tests (X4) |
| 38 | `«term_↪VAR_»` | def | 0 |  |  | decide | no client but tests (X4) |
| 43 | `HasRank.ghostVar` | instance | 3 (tests 3) | T |  | decide | no client but tests (X4) |
| 47 | `ghostVar_persistent` | instance | 0 | – |  | decide | no client but tests (X4) |
| 53 | `ghostVar_op` | theorem | 3 (lib 3) | E |  | decide | no client but tests (X4) |
| 57 | `ghostVar_fractional` | instance | 1 (lib 1) | E |  | decide | no client but tests (X4) |
| 61 | `asFractional_ghostVar` | instance | 3 (lib 1, tests 2) | E |  | decide | no client but tests (X4) |
| 67 | `frame_ghostVar` | instance | 0 | – |  | decide | no client but tests (X4) |
| 73 | `ghostVar_split` | theorem | 0 | – |  | decide | no client but tests (X4) |
| 79 | `ghostVar_alloc_strong` | theorem | 1 (lib 1) | E |  | decide | no client but tests (X4) |
| 83 | `ghostVar_alloc_cofinite` | theorem | 0 | – |  | decide | no client but tests (X4) |
| 87 | `ghostVar_alloc` | theorem | 1 (tests 1) | T |  | decide | no client but tests (X4) |
| 90 | `ghostVar_valid_2` | theorem | 2 (lib 2) | E |  | decide | no client but tests (X4) |
| 96 | `ghostVar_agree` | theorem | 1 (lib 1) | E | D | decide | no client but tests (X4) |
| 99 | `ghostVar_combine` | theorem | 1 (lib 1) | E |  | decide | no client but tests (X4) |
| 106 | `combineSepGives_ghostVar` | instance | 0 | – |  | decide | no client but tests (X4) |
| 113 | `combineSepAs_ghostVar` | instance | 0 | – |  | decide | no client but tests (X4) |
| 122 | `ghostVar_update` | theorem | 1 (tests 1) | T | D | decide | no client but tests (X4) |
| 125 | `ghostVar_update_2` | theorem | 1 (lib 1) | E |  | decide | no client but tests (X4) |
| 131 | `ghostVar_update_halves` | theorem | 0 | – |  | decide | no client but tests (X4) |
| 137 | `ghostVar_persist` | theorem | 0 | – |  | decide | no client but tests (X4) |
| 140 | `ghostVar_unpersist` | theorem | 0 | – |  | decide | no client but tests (X4) |

## `Lib/Heap/Heap.lean` — 357 lines, 40 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 30 | `HeapR` | abbrev | 172 (lib 10, hl 7, sig 4, tests 120, limits 31) | C | D | keep· |  |
| 35 | `HeapIn` | class | 36 (lib 31, hl 3, tests 2) | C | D | keep· |  |
| 45 | `HeapIn.refl` | instance | 162 (lib 22, hl 5, sig 3, tests 103, limits 29) | C |  | keep· |  |
| 47 | `HeapIn.left` | instance | 144 (lib 4, hl 5, sig 3, tests 103, limits 29) | C | D | keep· |  |
| 50 | `HeapIn.right` | instance | 0 | – | D | keep | a port of an Iris-Lean law with no user here; kept for parity with upstream's library (X3) |
| 60 | `heapInterp` | def | 23 (lib 9, hl 12, limits 2) | C | D | keep· |  |
| 65 | `pointsTo` | def | 322 (lib 25, hl 51, sig 3, hllib 49, examples 57, tests 127, limits 10) | C | D | keep· |  |
| 75 | `pointsTo_persistent` | instance | 4 (examples 1, tests 3) | C |  | keep· |  |
| 79 | `pointsTo_op` | theorem | 2 (lib 2) | C |  | keep· |  |
| 84 | `pointsTo_fractional` | instance | 2 (lib 1, hl 1) | C |  | keep· |  |
| 89 | `asFractional_pointsTo` | instance | 3 (lib 1, examples 1, tests 1) | C |  | keep· |  |
| 96 | `pointsTo_valid` | theorem | 0 | – |  | keep | a port of an Iris-Lean law with no user here; kept for parity with upstream's library (X3) |
| 100 | `pointsTo_valid_2` | theorem | 3 (lib 3) | C |  | keep· |  |
| 107 | `pointsTo_agree` | theorem | 1 (lib 1) | E |  | keep· | Lib/Extensions only |
| 110 | `pointsTo_combine` | theorem | 1 (lib 1) | E |  | keep· | Lib/Extensions only |
| 117 | `combineSepGives_pointsTo` | instance | 2 (examples 1, tests 1) | C |  | keep· |  |
| 123 | `combineSepAs_pointsTo` | instance | 0 | – |  | keep | a port of an Iris-Lean law with no user here; kept for parity with upstream's library (X3) |
| 131 | `pointsTo_frac_ne` | theorem | 1 (lib 1) | E |  | keep· | Lib/Extensions only |
| 137 | `pointsTo_ne` | theorem | 0 | – |  | keep | a port of an Iris-Lean law with no user here; kept for parity with upstream's library (X3) |
| 144 | `pointsTo_persist` | theorem | 2 (examples 1, tests 1) | C | D | keep· |  |
| 147 | `pointsTo_unpersist` | theorem | 0 | – |  | keep | a port of an Iris-Lean law with no user here; kept for parity with upstream's library (X3) |
| 153 | `frame_pointsTo` | instance | 0 | – |  | keep | a port of an Iris-Lean law with no user here; kept for parity with upstream's library (X3) |
| 168 | `pointsTo_lookup` | theorem | 7 (hl 7) | C |  | keep· |  |
| 181 | `heap_update` | theorem | 5 (hl 5) | C |  | keep· |  |
| 191 | `heap_alloc` | theorem | 1 (hl 1) | C |  | keep· |  |
| 200 | `heap_alloc_big` | theorem | 1 (hl 1) | C | D | keep· |  |
| 219 | `fits_heapInterp` | theorem | 4 (hl 1, tests 3) | I |  | keep· | no case study or library reaches it |
| 222 | `fits_pointsTo` | theorem | 11 (examples 1, tests 10) | C |  | keep· |  |
| 226 | `HasRank.heapInterp` | instance | 0 | – | D | keep | a port of an Iris-Lean law with no user here; kept for parity with upstream's library (X3) |
| 229 | `HasRank.pointsTo` | instance | 100 (hl 1, hllib 34, examples 31, tests 34) | C | D | keep· |  |
| 241 | `heapFrags` | def | 13 (lib 13) | C |  | keep· |  |
| 248 | `get?_heapFrags` | theorem | 1 (lib 1) | C |  | keep· |  |
| 264 | `get?_heapFrags_of_not_mem` | theorem | 1 (lib 1) | C |  | keep· |  |
| 276 | `auth_op_heapFrags_valid` | theorem | 1 (lib 1) | C |  | keep· |  |
| 286 | `ownBaseIn_heapFrags` | theorem | 1 (lib 1) | C |  | keep· |  |
| 315 | `heapInit` | def | 6 (lib 3, hl 3) | C | D | keep· |  |
| 322 | `heapInit_valid` | theorem | 3 (lib 1, hl 2) | C |  | keep· |  |
| 325 | `ownBase_heapInit` | theorem | 2 (lib 1, hl 1) | C |  | keep· |  |
| 333 | `exists_heap_init` | theorem | 1 (lib 1) | E | D | keep· | Lib/Extensions only |
| 340 | `exists_heap_init_one` | theorem | 2 (limits 2) | L |  | keep· | limits only |

## `Lib/MonoNat.lean` — 150 lines, 26 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 28 | `monoNatAuth` | def | 28 (lib 20, hllib 5, tests 3) | C |  | keep· |  |
| 33 | `monoNatLb` | def | 19 (lib 11, hllib 4, tests 4) | C |  | keep· |  |
| 37 | `«term_↪●MN{_}_»` | def | 0 |  |  | keep· |  |
| 38 | `«term_↪●MN_»` | def | 0 |  |  | keep· |  |
| 39 | `«term_↪●MN□_»` | def | 0 |  |  | keep· |  |
| 40 | `«term_↪◯MN_»` | def | 0 |  |  | keep· |  |
| 44 | `HasRank.monoNatAuth` | instance | 4 (hllib 2, tests 2) | C |  | keep· |  |
| 48 | `HasRank.monoNatLb` | instance | 1 (tests 1) | T |  | keep· | tests only |
| 52 | `monoNatAuth_persistent` | instance | 0 | – |  | keep | a port of an Iris-Lean law with no user here; kept for parity with upstream's library (X3) |
| 56 | `monoNatLb_persistent` | instance | 4 (lib 1, hllib 3) | C |  | keep· |  |
| 62 | `monoNat_auth_op` | theorem | 1 (lib 1) | E |  | keep· | Lib/Extensions only |
| 67 | `monoNatAuth_fractional` | instance | 1 (lib 1) | E |  | keep· | Lib/Extensions only |
| 72 | `asFractional_monoNatAuth` | instance | 0 | – |  | keep | a port of an Iris-Lean law with no user here; kept for parity with upstream's library (X3) |
| 80 | `monoNat_auth_agree` | theorem | 0 | – |  | keep | a port of an Iris-Lean law with no user here; kept for parity with upstream's library (X3) |
| 87 | `monoNat_auth_exclusive` | theorem | 0 | – |  | keep | a port of an Iris-Lean law with no user here; kept for parity with upstream's library (X3) |
| 92 | `monoNat_auth_lb_valid` | theorem | 2 (lib 1, tests 1) | C | D | keep· |  |
| 98 | `combineSepGives_monoNatAuth_monoNatLb` | instance | 2 (hllib 2) | C |  | keep· |  |
| 104 | `monoNat_lb_get` | theorem | 1 (lib 1) | C |  | keep· |  |
| 108 | `monoNat_lb_le` | theorem | 2 (hllib 1, tests 1) | C |  | keep· |  |
| 113 | `monoNat_lb_zero` | theorem | 0 | – |  | keep | a port of an Iris-Lean law with no user here; kept for parity with upstream's library (X3) |
| 117 | `monoNat_alloc_strong` | theorem | 1 (lib 1) | E |  | keep· | Lib/Extensions only |
| 123 | `monoNat_alloc_cofinite` | theorem | 0 | – |  | keep | a port of an Iris-Lean law with no user here; kept for parity with upstream's library (X3) |
| 127 | `monoNat_alloc` | theorem | 2 (hllib 1, tests 1) | C |  | keep· |  |
| 132 | `monoNat_update` | theorem | 3 (hllib 2, tests 1) | C | D | keep· |  |
| 138 | `monoNat_persist` | theorem | 0 | – |  | keep | a port of an Iris-Lean law with no user here; kept for parity with upstream's library (X3) |
| 142 | `monoNat_unpersist` | theorem | 0 | – |  | keep | a port of an Iris-Lean law with no user here; kept for parity with upstream's library (X3) |

## `Lib/Token.lean` — 61 lines, 8 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 25 | `TokenR` | abbrev | 82 (lib 7, hllib 19, examples 21, tests 35) | C | D | keep· |  |
| 31 | `token` | def | 22 (lib 6, hllib 7, tests 9) | C | D | keep· |  |
| 35 | `HasRank.token` | instance | 11 (hllib 4, tests 7) | C | D | keep· |  |
| 38 | `token_alloc_strong` | theorem | 1 (lib 1) | E |  | keep· | Lib/Extensions only |
| 42 | `token_alloc_cofinite` | theorem | 1 (tests 1) | T |  | keep· | tests only |
| 46 | `token_alloc` | theorem | 4 (hllib 2, tests 2) | C | D | keep· |  |
| 49 | `token_exclusive` | theorem | 3 (lib 1, hllib 1, tests 1) | C | D | keep· |  |
| 53 | `combineSepGives_token` | instance | 2 (hllib 1, tests 1) | C |  | keep· |  |

## `ProofMode/CodeNotation.lean` — 513 lines, 43 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 36 | `Formula.codeNotation` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 41 | `Formula.Code.codeLeaf` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 44 | `Formula.Code.codeProp` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 47 | `Formula.Code.codeExists` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 50 | `Formula.Code.codeForall` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 53 | `Formula.Code.codeRank` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 61 | `Formula.Code.binderVar` | def | 2 (pm 2) | I |  | keep· | no case study or library reaches it |
| 67 | `Formula.Code.explicitBinderList` | def | 1 (pm 1) | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 81 | `Formula.Code.forallBinderList` | def | 1 (pm 1) | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 98 | `Formula.Code.nestBinders` | def | 2 (pm 2) | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 167 | `Formula.Code.levelOf?` | def | 3 (pm 3) | I |  | keep· | no case study or library reaches it |
| 172 | `Formula.Code.levelType` | def | 4 (pm 4) | I |  | keep· | no case study or library reaches it |
| 178 | `Formula.Code.propTypeOf` | def | 6 (pm 5, sig 1) | I |  | keep· | no case study or library reaches it |
| 183 | `Formula.Code.mkNative` | def | 1 (pm 1) | I |  | keep· | no case study or library reaches it |
| 198 | `Formula.Code.rankInBound` | def | 3 (pm 3) | I |  | keep· | no case study or library reaches it |
| 213 | `Formula.Code.ofHasCode?` | def | 2 (pm 2) | I |  | keep· | no case study or library reaches it |
| 219 | `Formula.Code.elabPropLeaf` | def | 4 (pm 3, sig 1) | I |  | keep· | no case study or library reaches it |
| 229 | `Formula.Code.expectedLevel` | def | 2 (pm 2) | I |  | keep· | no case study or library reaches it |
| 238 | `Formula.Code.elabLeaf` | def | 3 (pm 3) | I |  | keep· | no case study or library reaches it |
| 269 | `Formula.Code.elabProp` | def | 0 | – | D | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 285 | `Formula.Code.isTypeCode` | def | 1 (pm 1) | I |  | keep· | no case study or library reaches it |
| 296 | `Formula.Code.elabBinder` | def | 2 (pm 2) | I |  | keep· | no case study or library reaches it |
| 310 | `Formula.Code.elabExists` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 314 | `Formula.Code.elabForall` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 318 | `Formula.Code.refusal` | def | 1 (pm 1) | I |  | keep· | no case study or library reaches it |
| 329 | `Formula.Code.elabRank` | def | 0 | – | D | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 374 | `Formula.Code.isCodeForm` | def | 1 (pm 1) | I |  | keep· | no case study or library reaches it |
| 386 | `Formula.Code.unpackCode` | def | 7 (pm 4, sig 3) | I |  | keep· | no case study or library reaches it |
| 400 | `Formula.Code.delabArg` | def | 5 (pm 5) |  |  | keep· |  |
| 404 | `Formula.Code.whenNotation` | def | 9 (pm 9) | I |  | keep· | no case study or library reaches it |
| 410 | `Formula.Code.delabSep` | def | 0 |  | D | keep· |  |
| 416 | `Formula.Code.delabWand` | def | 0 |  |  | keep· |  |
| 422 | `Formula.Code.delabOr` | def | 0 |  |  | keep· |  |
| 428 | `Formula.Code.delabBox` | def | 0 |  |  | keep· |  |
| 434 | `Formula.Code.delabPure` | def | 0 |  |  | keep· |  |
| 444 | `Formula.Code.delabDataBinder` | def | 2 (pm 2) |  |  | keep· |  |
| 460 | `Formula.Code.delabExistsData` | def | 0 |  |  | keep· |  |
| 464 | `Formula.Code.delabForallData` | def | 0 |  |  | keep· |  |
| 468 | `Formula.Code.delabTypeCodeBinder` | def | 2 (pm 2) |  |  | keep· |  |
| 478 | `Formula.Code.delabExists` | def | 0 |  |  | keep· |  |
| 482 | `Formula.Code.delabForall` | def | 0 |  |  | keep· |  |
| 486 | `Formula.Code.delabBigSepL` | def | 0 |  |  | keep· |  |
| 495 | `Formula.Code.delabIte` | def | 0 |  |  | keep· |  |

## `ProofMode/Codes.lean` — 50 lines, 2 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 28 | `Formula.intoInv_handle` | instance | 0 | – | D | keep | selected by `iinv` at elaboration time; leaves no kernel reference |
| 32 | `Formula.intoAcc_handle` | instance | 46 (hllib 19, examples 14, tests 13) | C | D | keep· |  |

## `ProofMode/Cofix.lean` — 253 lines, 9 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 26 | `IntoCofix` | class | 5 (pm 5) | C | D | keep· |  |
| 54 | `intoCofix_gwp` | instance | 20 (hllib 13, examples 1, tests 6) | C |  | keep· |  |
| 69 | `intoCofix_wand` | instance | 15 (hllib 11, tests 4) | C |  | keep· |  |
| 85 | `intoCofix_forall` | instance | 9 (hllib 4, tests 5) | C |  | keep· |  |
| 105 | `tac_gwp_cofix` | theorem | 20 (hllib 13, examples 1, tests 6) | C | D | keep· |  |
| 144 | `renameBinders` | opaque | 1 (pm 1) | I |  | keep· | no case study or library reaches it |
| 157 | `wpCofixStep` | def | 1 (pm 1) | I |  | keep· | no case study or library reaches it |
| 205 | `wpCofixCore` | def | 1 (pm 1) | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 221 | `wpCofix` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |

## `ProofMode/Invariants.lean` — 77 lines, 3 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 34 | `intoInv_invAt` | instance | 0 | – | D | keep | selected by `iinv` at elaboration time; leaves no kernel reference |
| 41 | `intoAcc_invAt` | instance | 1 (tests 1) | T | D | keep· | tests only |
| 57 | `intoAcc_invP` | instance | 5 (tests 5) | T | D | keep· | tests only |

## `ProofMode/Namespaces.lean` — 119 lines, 11 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 28 | `nclose` | def | 108 (pm 10, sig 6, hllib 40, examples 20, tests 32) | C | D | keep· |  |
| 32 | `instCoeOutNamespaceNSetName` | instance | 0 | – |  | keep | a coercion: its use is unfolded and leaves no kernel reference |
| 36 | `mem_nclose` | theorem | 2 (pm 2) | C |  | keep· |  |
| 40 | `nclose_root` | theorem | 0 | – |  | drop· | no user |
| 44 | `nclose_subset` | theorem | 5 (pm 2, tests 3) | I | D | keep· | no case study or library reaches it |
| 48 | `ndot_preserve_disjoint_left` | theorem | 1 (tests 1) | T |  | keep· | tests only |
| 53 | `ndot_preserve_disjoint_right` | theorem | 1 (tests 1) | T |  | keep· | tests only |
| 58 | `ndot_ne_disjoint` | theorem | 4 (tests 4) | T | D | keep· | tests only |
| 64 | `InfiniteNames.nclose` | instance | 5 (sig 3, tests 2) | C | D | keep· |  |
| 74 | `isNamesGoal` | def | 1 (pm 1) | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 81 | `tacticSolve_ndisj` | def | 0 |  |  | keep· |  |

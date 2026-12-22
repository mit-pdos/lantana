# Declarations: `HeapLang/` (core, `Sig/`, `Lib/`)

Columns: **Users** = declarations that mention it, by part (kernel level, `example`s included). **Reach**: `C` in the closure of the case studies and libraries (`Examples/`, `HeapLang/Lib/`); `I` only in the closure of the interface (`HeapLang/Sig/`, `HeapLang/`, `ProofMode/`); `E` only of `Lib/` or `Extensions/`; `L` only of `Limits/`; `T` only of `Tests/`; `–` of nothing. **D** = cited in a document. **Verdict**: `keep`, `move`, `merge`, `drop`, `rename`, `test` (keep, but nothing exercises it), `decide` (depends on a finding of the report); a trailing `·` marks a verdict that is the default for the row's Reach and not a rule that names the declaration.


## `HeapLang/Adequacy.lean` — 81 lines, 7 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 30 | `HeapBase` | abbrev | 51 (hl 6, sig 5, tests 32, limits 8) | C |  | keep· |  |
| 34 | `HeapBase.instUCMRA` | instance | 264 (hl 5, sig 3, tests 210, limits 46) | C |  | keep· |  |
| 43 | `ownBase_heapInit_stateInterp` | theorem | 2 (hl 2) | C |  | keep· |  |
| 48 | `pwp_adequacy_heap_pointsTo` | theorem | 3 (hl 1, sig 1, tests 1) | C | D | keep· |  |
| 58 | `pwp_adequacy_heap` | theorem | 12 (sig 1, tests 7, limits 4) | C | D | keep· |  |
| 64 | `twp_total_heap_pointsTo` | theorem | 2 (hl 1, sig 1) | C |  | keep· |  |
| 73 | `twp_total_heap` | theorem | 2 (sig 1, tests 1) | C | D | keep· |  |

## `HeapLang/Array.lean` — 132 lines, 16 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 28 | `array` | def | 60 (hl 48, hllib 6, examples 1, tests 5) | C | D | rename | clashes with `Iris.HeapLang.array` when both namespaces are open (H3) |
| 35 | `HeapLangNotation.«term_↦∗{_}_»` | def | 0 |  |  | keep· |  |
| 37 | `HeapLangNotation.«term_↦∗_»` | def | 0 |  |  | keep· |  |
| 44 | `array_fractional` | instance | 1 (hl 1) | C |  | keep· |  |
| 48 | `asFractional_array` | instance | 1 (examples 1) | C |  | keep· |  |
| 55 | `HasRank.array` | instance | 1 (examples 1) | C | D | keep· |  |
| 59 | `array_nil` | theorem | 0 | – |  | drop· | no user |
| 61 | `array_singleton` | theorem | 0 | – |  | drop· | no user |
| 66 | `array_app` | theorem | 0 | – |  | drop· | no user |
| 76 | `array_cons` | theorem | 4 (hl 1, hllib 3) | C | D | keep· |  |
| 84 | `frame_array_cons` | instance | 2 (hllib 2) | C |  | keep· |  |
| 90 | `update_array` | theorem | 5 (hl 5) | C | D | keep· |  |
| 95 | `set_getElem?_self` | private theorem | 1 (hl 1) | C |  | keep· |  |
| 99 | `update_array_read` | theorem | 2 (hl 2) | C |  | keep· |  |
| 108 | `pointsTo_seq_array` | theorem | 1 (hl 1) | C |  | keep· |  |
| 119 | `allocCells_toSeq_pointsTo` | theorem | 1 (hl 1) | C |  | keep· |  |

## `HeapLang/Basic.lean` — 78 lines, 9 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 23 | `HeapLangIn` | abbrev | 258 (hl 103, sig 2, examples 2, tests 149, limits 2) | C | D | keep· |  |
| 31 | `heapLangProgramG` | instance | 510 (hl 94, sig 30, hllib 67, examples 59, tests 232, limits 28) | C | D | keep· |  |
| 37 | `stateInterp_eq` | theorem | 7 (hl 7) | C |  | keep· |  |
| 40 | `heapLangProgramRank` | instance | 11 (sig 1, tests 10) | I | D | keep· | no case study or library reaches it |
| 48 | `purePrimStep_beta` | theorem | 16 (tests 13, limits 3) | L |  | keep· | limits only |
| 56 | `HeapLangNotation.«term_↦{_}_»` | def | 0 |  |  | keep· |  |
| 58 | `HeapLangNotation.«term_↦_»` | def | 0 |  |  | keep· |  |
| 60 | `HeapLangNotation.«term_↦□_»` | def | 0 |  |  | keep· |  |
| 63 | `HeapLangNotation.«term_↦#_»` | def | 0 |  |  | keep· |  |

## `HeapLang/Laws.lean` — 526 lines, 42 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 32 | `post_value` | private theorem | 9 (hl 9) | C |  | keep· |  |
| 47 | `wpPre_fold_lift_atomic_base_step` | theorem | 10 (hl 10) | C |  | keep· |  |
| 64 | `wpPre_fold_load` | theorem | 3 (hl 3) | C |  | keep· |  |
| 84 | `wpPre_fold_store` | theorem | 3 (hl 3) | C |  | keep· |  |
| 104 | `wpPre_fold_alloc` | theorem | 2 (hl 2) | C |  | keep· |  |
| 124 | `wpPre_fold_fork` | theorem | 2 (hl 2) | I |  | keep· | no case study or library reaches it |
| 144 | `wpPre_fold_free` | theorem | 2 (hl 2) | C |  | keep· |  |
| 164 | `wpPre_fold_xchg` | theorem | 3 (hl 3) | C |  | keep· |  |
| 186 | `wpPre_fold_faa` | theorem | 3 (hl 3) | C |  | keep· |  |
| 208 | `wpPre_fold_cmpXchg_fail` | theorem | 3 (hl 3) | C |  | keep· |  |
| 232 | `wpPre_fold_cmpXchg_suc` | theorem | 3 (hl 3) | C |  | keep· |  |
| 268 | `gwp_alloc` | theorem | 8 (hl 1, tests 7) | C |  | keep· |  |
| 273 | `gwp_load` | theorem | 72 (hllib 17, examples 21, tests 31, limits 3) | C | D | keep· |  |
| 278 | `gwp_store` | theorem | 40 (hllib 12, examples 15, tests 13) | C |  | keep· |  |
| 283 | `gwp_free` | theorem | 2 (hllib 1, tests 1) | C |  | keep· |  |
| 288 | `gwp_xchg` | theorem | 6 (hllib 1, examples 2, tests 3) | C |  | keep· |  |
| 293 | `gwp_faa` | theorem | 3 (hllib 1, examples 1, tests 1) | C |  | keep· |  |
| 298 | `gwp_cmpXchg_fail` | theorem | 5 (hl 1, hllib 1, tests 3) | C |  | keep· |  |
| 303 | `gwp_cmpXchg_suc` | theorem | 4 (hl 1, hllib 1, tests 2) | C |  | keep· |  |
| 308 | `gwp_fork` | theorem | 1 (tests 1) | T |  | keep | one of three statements of a law (`wpPre_fold_X`, `gwp_X`, `twp_X`): generate them (H2) |
| 313 | `gwp_fork_ctx` | theorem | 1 (hl 1) | C |  | keep· |  |
| 353 | `wpPre_fold_allocN` | theorem | 2 (hl 2) | C |  | keep· |  |
| 374 | `wpPre_fold_load_offset` | theorem | 2 (hl 2) | C |  | keep· |  |
| 383 | `wpPre_fold_store_offset` | theorem | 2 (hl 2) | I |  | keep· | no case study or library reaches it |
| 393 | `wpPre_fold_xchg_offset` | theorem | 2 (hl 2) | I |  | keep· | no case study or library reaches it |
| 402 | `wpPre_fold_faa_offset` | theorem | 2 (hl 2) | I |  | keep· | no case study or library reaches it |
| 412 | `wpPre_fold_cmpXchg_fail_offset` | theorem | 2 (hl 2) | I |  | keep· | no case study or library reaches it |
| 423 | `wpPre_fold_cmpXchg_suc_offset` | theorem | 2 (hl 2) | I |  | keep· | no case study or library reaches it |
| 440 | `gwp_allocN` | theorem | 2 (hl 2) | C | D | keep· |  |
| 445 | `gwp_load_offset` | theorem | 3 (hl 1, examples 1, tests 1) | C |  | keep· |  |
| 449 | `gwp_store_offset` | theorem | 2 (hl 1, tests 1) | I |  | keep· | no case study or library reaches it |
| 454 | `gwp_xchg_offset` | theorem | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 458 | `gwp_faa_offset` | theorem | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 463 | `gwp_cmpXchg_fail_offset` | theorem | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 469 | `gwp_cmpXchg_suc_offset` | theorem | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 480 | `gwp_allocN_vec` | theorem | 0 | – |  | keep | one of three statements of a law (`wpPre_fold_X`, `gwp_X`, `twp_X`): generate them (H2) |
| 485 | `gwp_load_offset_vec` | theorem | 6 (hl 5, tests 1) | I |  | keep· | no case study or library reaches it |
| 490 | `gwp_store_offset_vec` | theorem | 0 | – |  | keep | one of three statements of a law (`wpPre_fold_X`, `gwp_X`, `twp_X`): generate them (H2) |
| 496 | `gwp_xchg_offset_vec` | theorem | 0 | – |  | keep | one of three statements of a law (`wpPre_fold_X`, `gwp_X`, `twp_X`): generate them (H2) |
| 502 | `gwp_faa_offset_vec` | theorem | 0 | – |  | keep | one of three statements of a law (`wpPre_fold_X`, `gwp_X`, `twp_X`): generate them (H2) |
| 508 | `gwp_cmpXchg_fail_offset_vec` | theorem | 0 | – |  | keep | one of three statements of a law (`wpPre_fold_X`, `gwp_X`, `twp_X`): generate them (H2) |
| 513 | `gwp_cmpXchg_suc_offset_vec` | theorem | 0 | – |  | keep | one of three statements of a law (`wpPre_fold_X`, `gwp_X`, `twp_X`): generate them (H2) |

## `HeapLang/Lib/Arith.lean` — 77 lines, 6 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 24 | `HeapLang.Arith.minimum` | def | 2 (hllib 2) | C |  | test | a small port with no user, not even a test: apply it once in `Tests/` (H22) |
| 27 | `HeapLang.Arith.maximum` | def | 2 (hllib 2) | C |  | test | a small port with no user, not even a test: apply it once in `Tests/` (H22) |
| 32 | `HeapLang.Arith.minimum_spec` | theorem | 1 (hllib 1) | C | D | test | a small port with no user, not even a test: apply it once in `Tests/` (H22) |
| 45 | `HeapLang.Arith.minimum_spec_nat` | theorem | 0 | – |  | test | a small port with no user, not even a test: apply it once in `Tests/` (H22) |
| 53 | `HeapLang.Arith.maximum_spec` | theorem | 1 (hllib 1) | C | D | test | a small port with no user, not even a test: apply it once in `Tests/` (H22) |
| 66 | `HeapLang.Arith.maximum_spec_nat` | theorem | 0 | – |  | test | a small port with no user, not even a test: apply it once in `Tests/` (H22) |

## `HeapLang/Lib/Array.lean` — 259 lines, 14 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 26 | `HeapLang.Array.arrayFree` | def | 3 (hllib 1, examples 2) | C |  | keep· |  |
| 32 | `HeapLang.Array.arrayCopyTo` | def | 3 (hllib 3) | C |  | keep· |  |
| 38 | `HeapLang.Array.arrayClone` | def | 3 (hllib 1, examples 2) | C |  | keep· |  |
| 45 | `HeapLang.Array.arrayInitLoop` | def | 3 (hllib 3) | C |  | keep· |  |
| 52 | `HeapLang.Array.arrayInit` | def | 4 (hllib 2, examples 2) | C | D | keep· |  |
| 59 | `HeapLang.Array.loc_add_ofNat_succ` | private theorem | 1 (hllib 1) | C |  | move | a general lemma, copied from a private lemma of Iris-Lean: upstream, or stated for any BI in `Prelude/`; else `HeapLang/Array.lean` (H23) |
| 64 | `HeapLang.Array.loc_add_nat_zero` | private theorem | 1 (hllib 1) | C |  | move | a general lemma, copied from a private lemma of Iris-Lean: upstream, or stated for any BI in `Prelude/`; else `HeapLang/Array.lean` (H23) |
| 73 | `HeapLang.Array.arrayFree_spec` | theorem | 1 (examples 1) | C | D | keep· |  |
| 95 | `HeapLang.Array.arrayCopyTo_spec` | theorem | 1 (hllib 1) | C |  | keep· |  |
| 128 | `HeapLang.Array.arrayClone_spec` | theorem | 1 (examples 1) | C | D | keep· |  |
| 146 | `HeapLang.Array.arrayInitLoop_spec` | theorem | 1 (hllib 1) | C |  | decide | takes the computation at no hypothesis of coinduction: restate with the premise at `WP[g, g]` (H18, check C13) |
| 190 | `HeapLang.Array.arrayInit_spec` | theorem | 2 (hllib 1, examples 1) | C | D | decide | takes the computation at no hypothesis of coinduction: restate with the premise at `WP[g, g]` (H18, check C13) |
| 218 | `HeapLang.Array.bigSepL_exists_eq` | private theorem | 1 (hllib 1) | C |  | move | a general lemma, copied from a private lemma of Iris-Lean: upstream, or stated for any BI in `Prelude/`; else `HeapLang/Array.lean` (H23) |
| 236 | `HeapLang.Array.arrayInit_spec_fmap` | theorem | 0 | – |  | decide | takes the computation at no hypothesis of coinduction: restate with the premise at `WP[g, g]` (H18, check C13); no user; the name says `fmap`, the statement `map` (H24) |

## `HeapLang/Lib/Assert.lean` — 47 lines, 2 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 26 | `HeapLang.Assert.wp_assert` | theorem | 0 | – | D | decide | at no hypothesis of coinduction on both sides: restate at `WP[r, g]` (H18, check C13); no user (H22) |
| 35 | `HeapLang.Assert.twp_assert` | theorem | 0 | – | D | test | a small port with no user, not even a test: apply it once in `Tests/` (H22) |

## `HeapLang/Lib/Counter.lean` — 261 lines, 23 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 32 | `HeapLang.Counter.newcounter` | def | 6 (hllib 2, examples 4) | C |  | keep· |  |
| 35 | `HeapLang.Counter.incr` | def | 7 (hllib 3, examples 4) | C |  | keep· |  |
| 39 | `HeapLang.Counter.read` | def | 8 (hllib 4, examples 4) | C | D | keep· |  |
| 50 | `HeapLang.Counter.counterInv` | abbrev | 11 (hllib 11) | C |  | keep· |  |
| 56 | `HeapLang.Counter.incr_spec` | private theorem | 2 (hllib 2) | C |  | keep· |  |
| 88 | `HeapLang.Counter.read_spec` | private theorem | 3 (hllib 3) | C |  | keep· |  |
| 111 | `HeapLang.Counter.mcounterAuth` | abbrev | 6 (hllib 6) | C |  | keep· |  |
| 114 | `HeapLang.Counter.mcounterFrag` | abbrev | 5 (hllib 5) | C |  | keep· |  |
| 117 | `HeapLang.Counter.mcounterInv` | abbrev | 5 (hllib 5) | C |  | keep· |  |
| 120 | `HeapLang.Counter.mcounter` | abbrev | 5 (hllib 4, examples 1) | C |  | keep· |  |
| 124 | `HeapLang.Counter.mcounter_persistent` | instance | 1 (examples 1) | C |  | keep· |  |
| 127 | `HeapLang.Counter.newcounter_mono_spec` | theorem | 1 (examples 1) | C |  | keep· |  |
| 141 | `HeapLang.Counter.incr_mono_spec` | theorem | 1 (examples 1) | C | D | keep· |  |
| 156 | `HeapLang.Counter.read_mono_spec` | theorem | 1 (examples 1) | C |  | keep· |  |
| 182 | `HeapLang.Counter.ccounterAuth` | abbrev | 9 (hllib 8, examples 1) | C |  | keep· |  |
| 185 | `HeapLang.Counter.ccounterInv` | abbrev | 6 (hllib 5, examples 1) | C |  | keep· |  |
| 188 | `HeapLang.Counter.ccounterCtx` | abbrev | 5 (hllib 4, examples 1) | C |  | keep· |  |
| 191 | `HeapLang.Counter.ccounter` | abbrev | 8 (hllib 5, examples 3) | C |  | keep· |  |
| 195 | `HeapLang.Counter.ccounter_op` | theorem | 2 (examples 2) | C |  | keep· |  |
| 199 | `HeapLang.Counter.newcounter_contrib_spec` | theorem | 1 (examples 1) | C |  | keep· |  |
| 214 | `HeapLang.Counter.incr_contrib_spec` | theorem | 1 (examples 1) | C | D | keep· |  |
| 226 | `HeapLang.Counter.read_contrib_spec` | theorem | 0 | – |  | test | no user (H22) |
| 242 | `HeapLang.Counter.read_contrib_spec_1` | theorem | 1 (examples 1) | C |  | keep· |  |

## `HeapLang/Lib/Diverge.lean` — 34 lines, 2 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 20 | `HeapLang.Diverge.diverge` | def | 1 (hllib 1) | C |  | test | a small port with no user, not even a test: apply it once in `Tests/` (H22) |
| 25 | `HeapLang.Diverge.wp_diverge` | theorem | 0 | – | D | test | a small port with no user, not even a test: apply it once in `Tests/` (H22) |

## `HeapLang/Lib/LandinsKnot.lean` — 168 lines, 7 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 29 | `HeapLang.LandinsKnot.landinsKnot` | def | 8 (hllib 3, examples 5) | C |  | keep· |  |
| 33 | `HeapLang.LandinsKnot.landinN` | abbrev | 4 (hllib 3, tests 1) | C |  | keep· |  |
| 41 | `HeapLang.LandinsKnot.knotInv` | abbrev | 6 (hllib 4, tests 2) | C |  | decide | the statement holds with no claim, for arbitrary propositions (check C15); the claims serve a functional that stores the function (H20) |
| 45 | `HeapLang.LandinsKnot.landinsKnot_spec` | theorem | 2 (examples 2) | C | D | decide | the statement holds with no claim, for arbitrary propositions (check C15); the claims serve a functional that stores the function (H20) |
| 79 | `HeapLang.LandinsKnot.wp_landinsKnot` | theorem | 0 | – | D | drop | no user (one `#check` of `Tests/Interface/Printing.lean` pins its statement); no example shows how to obtain its precondition (H20) |
| 121 | `HeapLang.LandinsKnot.knotTotalInv` | abbrev | 1 (hllib 1) | C |  | decide | the statement holds with no claim, for arbitrary propositions (check C15); the claims serve a functional that stores the function (H20) |
| 126 | `HeapLang.LandinsKnot.landinsKnot_total_spec` | theorem | 1 (examples 1) | C | D | decide | the statement holds with no claim, for arbitrary propositions (check C15); the claims serve a functional that stores the function (H20) |

## `HeapLang/Lib/Lock.lean` — 87 lines, 2 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 28 | `HeapLang.Lock` | class | 47 (hllib 16, examples 26, tests 5) | C | D | decide | the field `newlock_spec_delay_init` fixes the resource before the call (H19, check C14) |
| 72 | `HeapLang.Lock.newlock_spec` | theorem | 8 (hllib 1, examples 7) | C | D | keep· |  |

## `HeapLang/Lib/LockedQueue.lean` — 200 lines, 14 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 26 | `HeapLang.LockedQueue.listVal` | def | 7 (hllib 7) | C |  | keep· |  |
| 31 | `HeapLang.LockedQueue.newQueue` | def | 4 (hllib 2, examples 2) | C | D | keep· |  |
| 35 | `HeapLang.LockedQueue.push` | def | 5 (hllib 3, examples 2) | C |  | keep· |  |
| 39 | `HeapLang.LockedQueue.pop` | def | 5 (hllib 3, examples 2) | C |  | keep· |  |
| 53 | `HeapLang.LockedQueue.content` | abbrev | 6 (hllib 6) | C | D | keep· |  |
| 58 | `HeapLang.LockedQueue.isQueue` | def | 10 (hllib 8, examples 1, tests 1) | C |  | keep· |  |
| 64 | `HeapLang.LockedQueue.isQueue_persistent` | instance | 4 (hllib 3, examples 1) | C |  | keep· |  |
| 67 | `HeapLang.LockedQueue.isQueue_hasCode` | instance | 2 (hllib 1, tests 1) | C |  | keep· |  |
| 76 | `HeapLang.LockedQueue.newQueue_spec` | theorem | 2 (hllib 1, examples 1) | C | D | keep· |  |
| 94 | `HeapLang.LockedQueue.push_spec` | theorem | 2 (hllib 1, examples 1) | C | D | keep· |  |
| 112 | `HeapLang.LockedQueue.pop_spec` | theorem | 2 (hllib 1, examples 1) | C | D | keep· |  |
| 153 | `HeapLang.LockedQueue.put_spec` | theorem | 1 (hllib 1) | C | D | merge | the same 28 lines as in `Mailbox.lean`: once, over a class of containers (H21) |
| 165 | `HeapLang.LockedQueue.take_spec` | theorem | 1 (hllib 1) | C | D | merge | the same 28 lines as in `Mailbox.lean`: once, over a class of containers (H21) |
| 182 | `HeapLang.LockedQueue.instTaskQueue` | def | 1 (examples 1) | C | D | keep· |  |

## `HeapLang/Lib/Mailbox.lean` — 179 lines, 14 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 26 | `HeapLang.Mailbox.newMailbox` | def | 7 (hllib 2, examples 5) | C |  | keep· |  |
| 29 | `HeapLang.Mailbox.send` | def | 8 (hllib 3, examples 5) | C |  | keep· |  |
| 32 | `HeapLang.Mailbox.take` | def | 8 (hllib 3, examples 5) | C |  | keep· |  |
| 35 | `HeapLang.Mailbox.mailboxN` | abbrev | 6 (hllib 6) | C |  | keep· |  |
| 43 | `HeapLang.Mailbox.mailboxInv` | abbrev | 6 (hllib 6) | C | D | keep· |  |
| 48 | `HeapLang.Mailbox.isMailbox` | def | 10 (hllib 8, examples 1, tests 1) | C |  | keep· |  |
| 53 | `HeapLang.Mailbox.isMailbox_persistent` | instance | 4 (hllib 3, examples 1) | C |  | keep· |  |
| 56 | `HeapLang.Mailbox.isMailbox_hasCode` | instance | 2 (hllib 1, tests 1) | C |  | keep· |  |
| 66 | `HeapLang.Mailbox.newMailbox_spec` | theorem | 2 (hllib 1, examples 1) | C |  | decide | stated for one code; `Examples/RecursiveMailbox.lean` proves it again at another code with the same meaning (H21, E2) |
| 80 | `HeapLang.Mailbox.send_spec` | theorem | 2 (hllib 1, examples 1) | C | D | decide | stated for one code; `Examples/RecursiveMailbox.lean` proves it again at another code with the same meaning (H21, E2) |
| 98 | `HeapLang.Mailbox.take_spec` | theorem | 2 (hllib 1, examples 1) | C | D | decide | stated for one code; `Examples/RecursiveMailbox.lean` proves it again at another code with the same meaning (H21, E2) |
| 133 | `HeapLang.Mailbox.put_spec` | theorem | 1 (hllib 1) | C | D | merge | the same 28 lines as in `LockedQueue.lean`: once, over a class of containers (H21) |
| 145 | `HeapLang.Mailbox.take_task_spec` | theorem | 1 (hllib 1) | C |  | merge | the same 28 lines as in `LockedQueue.lean`: once, over a class of containers (H21) |
| 162 | `HeapLang.Mailbox.instTaskQueue` | def | 1 (examples 1) | C | D | keep· |  |

## `HeapLang/Lib/NondetBool.lean` — 50 lines, 3 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 21 | `HeapLang.NondetBool.nondetBool` | def | 1 (hllib 1) | C |  | test | a small port with no user, not even a test: apply it once in `Tests/` (H22) |
| 24 | `HeapLang.NondetBool.nondetBoolN` | abbrev | 1 (hllib 1) | C |  | test | a small port with no user, not even a test: apply it once in `Tests/` (H22) |
| 29 | `HeapLang.NondetBool.nondetBool_spec` | theorem | 0 | – | D | test | a small port with no user, not even a test: apply it once in `Tests/` (H22) |

## `HeapLang/Lib/Par.lean` — 87 lines, 5 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 29 | `HeapLang.Par.parN` | abbrev | 1 (hllib 1) | C |  | keep· |  |
| 32 | `HeapLang.Par.par` | def | 8 (hllib 2, examples 6) | C |  | keep· |  |
| 41 | `HeapLang.Par.«hl_exp_‖_»` | def | 0 |  |  | decide | the notation `‖`, unscoped and identical to Iris-Lean's production: make it `scoped` (H24) |
| 51 | `HeapLang.Par.par_spec` | theorem | 1 (hllib 1) | C | D | decide | takes the computation at no hypothesis of coinduction: restate with the premise at `WP[g, g]` (H18, check C13) |
| 69 | `HeapLang.Par.wp_par` | theorem | 3 (examples 3) | C | D | decide | takes the computation at no hypothesis of coinduction: restate with the premise at `WP[g, g]` (H18, check C13) |

## `HeapLang/Lib/Quicksort.lean` — 308 lines, 20 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 29 | `HeapLang.Quicksort.nil` | def | 3 (hllib 3) | C |  | keep· |  |
| 32 | `HeapLang.Quicksort.cons` | def | 9 (hllib 9) | C |  | keep· |  |
| 35 | `HeapLang.Quicksort.append` | def | 3 (hllib 3) | C |  | keep· |  |
| 46 | `HeapLang.Quicksort.partition` | def | 3 (hllib 3) | C |  | keep· |  |
| 62 | `HeapLang.Quicksort.quicksort` | def | 3 (hllib 3) | C |  | keep· |  |
| 78 | `HeapLang.Quicksort.makeList` | def | 7 (hllib 7) | C |  | keep· |  |
| 83 | `HeapLang.Quicksort.checkSorted` | def | 3 (hllib 3) | C |  | keep· |  |
| 103 | `HeapLang.Quicksort.isList` | def | 10 (hllib 10) | C |  | keep· |  |
| 109 | `HeapLang.Quicksort.isList_nil` | theorem | 1 (hllib 1) | C |  | keep· |  |
| 111 | `HeapLang.Quicksort.isList_cons` | theorem | 4 (hllib 4) | C |  | keep· |  |
| 121 | `HeapLang.Quicksort.nil_spec` | theorem | 1 (hllib 1) | C |  | keep· |  |
| 130 | `HeapLang.Quicksort.cons_spec` | theorem | 4 (hllib 4) | C |  | keep· |  |
| 143 | `HeapLang.Quicksort.append_spec` | theorem | 1 (hllib 1) | C | D | keep· |  |
| 164 | `HeapLang.Quicksort.partition_spec` | theorem | 1 (hllib 1) | C |  | keep· |  |
| 196 | `HeapLang.Quicksort.quicksort_spec` | theorem | 1 (hllib 1) | C | D | keep· |  |
| 226 | `HeapLang.Quicksort.wp_makeList` | theorem | 1 (hllib 1) | C |  | rename | a triple among `…_spec`: `makeList_spec`, `checkSorted_spec` (H24) |
| 241 | `HeapLang.Quicksort.wp_checkSorted` | theorem | 1 (hllib 1) | C |  | rename | a triple among `…_spec`: `makeList_spec`, `checkSorted_spec` (H24) |
| 280 | `HeapLang.Quicksort.sortAndCheck` | def | 2 (hllib 2) | C |  | move | a closed case study inside a library: `Examples/` (H22) |
| 286 | `HeapLang.Quicksort.sortAndCheck_spec` | theorem | 1 (hllib 1) | C |  | move | a closed case study inside a library: `Examples/` (H22) |
| 299 | `HeapLang.Quicksort.sortAndCheck_adequate` | theorem | 0 | – | D | move | a closed case study inside a library: `Examples/` (H22) |

## `HeapLang/Lib/RwLock.lean` — 98 lines, 1 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 30 | `HeapLang.RwLock` | class | 10 (hllib 2, examples 7, tests 1) | C | D | decide | the handle takes a meaning and an instance, where every other handle is a function of its codes (H21) |

## `HeapLang/Lib/RwSpinLock.lean` — 385 lines, 34 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 31 | `HeapLang.RwSpinLock.newlock` | def | 2 (hllib 2) | C |  | keep· |  |
| 34 | `HeapLang.RwSpinLock.tryAcquireReader` | def | 3 (hllib 3) | C |  | keep· |  |
| 38 | `HeapLang.RwSpinLock.acquireReader` | def | 2 (hllib 2) | C |  | keep· |  |
| 42 | `HeapLang.RwSpinLock.releaseReader` | def | 2 (hllib 2) | C |  | keep· |  |
| 45 | `HeapLang.RwSpinLock.tryAcquireWriter` | def | 3 (hllib 3) | C |  | keep· |  |
| 48 | `HeapLang.RwSpinLock.acquireWriter` | def | 2 (hllib 2) | C |  | keep· |  |
| 52 | `HeapLang.RwSpinLock.releaseWriter` | def | 2 (hllib 2) | C |  | keep· |  |
| 55 | `HeapLang.RwSpinLock.ReaderFracs` | abbrev | 33 (hllib 29, examples 3, tests 1) | C |  | keep· |  |
| 58 | `HeapLang.RwSpinLock.RwSpinLockR` | abbrev | 27 (hllib 23, examples 3, tests 1) | C |  | keep· |  |
| 61 | `HeapLang.RwSpinLock.rwLockN` | abbrev | 8 (hllib 8) | C |  | keep· |  |
| 68 | `HeapLang.RwSpinLock.own` | abbrev | 18 (hllib 18) | C | D | keep· |  |
| 71 | `HeapLang.RwSpinLock.rwStateInv` | abbrev | 10 (hllib 10) | C |  | keep· |  |
| 79 | `HeapLang.RwSpinLock.isRwLock` | def | 11 (hllib 10, tests 1) | C |  | decide | the handle takes a meaning and an unused instance (the lint has an exception for it) (H21) |
| 85 | `HeapLang.RwSpinLock.isRwLock_persistent` | instance | 3 (hllib 3) | C |  | decide | the handle takes a meaning and an unused instance (the lint has an exception for it) (H21) |
| 89 | `HeapLang.RwSpinLock.isRwLock_hasCode` | instance | 2 (hllib 1, tests 1) | C |  | decide | the handle takes a meaning and an unused instance (the lint has an exception for it) (H21) |
| 93 | `HeapLang.RwSpinLock.readerLocked` | abbrev | 6 (hllib 6) | C |  | keep· |  |
| 97 | `HeapLang.RwSpinLock.writerLocked` | abbrev | 7 (hllib 7) | C |  | keep· |  |
| 101 | `HeapLang.RwSpinLock.readerLocked_hasRank` | instance | 1 (hllib 1) | C |  | keep· |  |
| 105 | `HeapLang.RwSpinLock.writerLocked_hasRank` | instance | 1 (hllib 1) | C |  | keep· |  |
| 110 | `HeapLang.RwSpinLock.auth_valid_singleton` | theorem | 1 (hllib 1) | C |  | keep· |  |
| 114 | `HeapLang.RwSpinLock.own_auth_singleton_2` | theorem | 2 (hllib 2) | C |  | rename | a Rocq suffix (H24) |
| 118 | `HeapLang.RwSpinLock.own_auth_auth_false` | private theorem | 2 (hllib 2) | C |  | keep· |  |
| 125 | `HeapLang.RwSpinLock.writerLocked_exclusive` | theorem | 1 (hllib 1) | C |  | keep· |  |
| 129 | `HeapLang.RwSpinLock.writerLocked_not_readerLocked` | theorem | 1 (hllib 1) | C |  | keep· |  |
| 138 | `HeapLang.RwSpinLock.rwStateInv_readLocked` | private theorem | 3 (hllib 3) | C |  | keep· |  |
| 151 | `HeapLang.RwSpinLock.rwStateInv_unlocked` | private theorem | 2 (hllib 2) | C |  | keep· |  |
| 161 | `HeapLang.RwSpinLock.newlock_spec` | theorem | 1 (hllib 1) | C | D | keep· |  |
| 178 | `HeapLang.RwSpinLock.tryAcquireReader_spec` | theorem | 1 (hllib 1) | C |  | keep· |  |
| 229 | `HeapLang.RwSpinLock.acquireReader_spec` | theorem | 1 (hllib 1) | C | D | keep· |  |
| 247 | `HeapLang.RwSpinLock.releaseReader_spec` | theorem | 1 (hllib 1) | C |  | keep· |  |
| 286 | `HeapLang.RwSpinLock.tryAcquireWriter_spec` | theorem | 1 (hllib 1) | C |  | keep· |  |
| 320 | `HeapLang.RwSpinLock.acquireWriter_spec` | theorem | 1 (hllib 1) | C | D | keep· |  |
| 336 | `HeapLang.RwSpinLock.releaseWriter_spec` | theorem | 1 (hllib 1) | C |  | keep· |  |
| 358 | `HeapLang.RwSpinLock.instRwLock` | def | 1 (examples 1) | C | D | keep· |  |

## `HeapLang/Lib/Spawn.lean` — 118 lines, 7 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 29 | `HeapLang.Spawn.spawn` | def | 5 (hllib 3, examples 2) | C | D | keep· |  |
| 33 | `HeapLang.Spawn.join` | def | 5 (hllib 3, examples 2) | C | D | keep· |  |
| 41 | `HeapLang.Spawn.spawnInv` | abbrev | 4 (hllib 4) | C |  | keep· |  |
| 47 | `HeapLang.Spawn.joinHandle` | def | 7 (hllib 4, examples 2, tests 1) | C |  | keep· |  |
| 51 | `HeapLang.Spawn.joinHandle_hasCode` | instance | 3 (examples 2, tests 1) | C |  | keep· |  |
| 61 | `HeapLang.Spawn.spawn_spec` | theorem | 2 (hllib 1, examples 1) | C | D | decide | takes the computation at no hypothesis of coinduction: restate with the premise at `WP[g, g]` (H18, check C13) |
| 90 | `HeapLang.Spawn.join_spec` | theorem | 2 (hllib 1, examples 1) | C | D | keep· |  |

## `HeapLang/Lib/SpinLock.lean` — 177 lines, 17 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 26 | `HeapLang.SpinLock.newlock` | def | 2 (hllib 2) | C |  | keep· |  |
| 29 | `HeapLang.SpinLock.tryAcquire` | def | 5 (hllib 3, tests 2) | C |  | keep· |  |
| 32 | `HeapLang.SpinLock.acquire` | def | 4 (hllib 2, tests 2) | C | D | keep· |  |
| 35 | `HeapLang.SpinLock.release` | def | 2 (hllib 2) | C |  | keep· |  |
| 38 | `HeapLang.SpinLock.spinLockN` | abbrev | 14 (hllib 6, tests 8) | C |  | keep· |  |
| 45 | `HeapLang.SpinLock.locked` | abbrev | 19 (hllib 10, tests 9) | C | D | keep· |  |
| 48 | `HeapLang.SpinLock.locked_hasRank` | instance | 12 (hllib 5, tests 7) | C | D | keep· |  |
| 51 | `HeapLang.SpinLock.lockInv` | abbrev | 11 (hllib 6, tests 5) | C | D | keep· |  |
| 56 | `HeapLang.SpinLock.isLock` | def | 12 (hllib 7, tests 5) | C | D | keep· |  |
| 60 | `HeapLang.SpinLock.isLock_persistent` | instance | 7 (hllib 4, tests 3) | C |  | keep· |  |
| 64 | `HeapLang.SpinLock.isLock_hasCode` | instance | 3 (hllib 1, tests 2) | C | D | keep· |  |
| 68 | `HeapLang.SpinLock.locked_exclusive` | theorem | 1 (hllib 1) | C |  | keep· |  |
| 78 | `HeapLang.SpinLock.newlock_spec` | theorem | 1 (hllib 1) | C | D | decide | the resource is an argument of the theorem, where Iris-Lean quantifies it in the postcondition (H19, check C14) |
| 100 | `HeapLang.SpinLock.tryAcquire_spec` | theorem | 2 (hllib 1, tests 1) | C | D | keep· |  |
| 125 | `HeapLang.SpinLock.acquire_spec` | theorem | 2 (hllib 1, tests 1) | C | D | keep· |  |
| 139 | `HeapLang.SpinLock.release_spec` | theorem | 1 (hllib 1) | C | D | keep· |  |
| 158 | `HeapLang.SpinLock.instLock` | def | 5 (examples 5) | C | D | keep· |  |

## `HeapLang/Lib/TaskQueue.lean` — 134 lines, 9 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 32 | `HeapLang.TaskQueue.task` | abbrev | 14 (hllib 8, examples 6) | C | D | keep· |  |
| 37 | `HeapLang.TaskQueue.taskCode` | abbrev | 6 (hllib 6) | C | D | keep· |  |
| 46 | `HeapLang.TaskQueue` | class | 25 (hllib 9, examples 15, tests 1) | C | D | decide | the instance at tasks of a container specification that both implementations prove at any family of codes (H21) |
| 80 | `HeapLang.TaskQueue.run` | def | 9 (hllib 3, examples 6) | C |  | keep· |  |
| 86 | `HeapLang.TaskQueue.worker` | def | 3 (hllib 3) | C |  | keep· |  |
| 90 | `HeapLang.TaskQueue.start` | def | 5 (hllib 1, examples 4) | C |  | keep· |  |
| 96 | `HeapLang.TaskQueue.run_spec` | theorem | 4 (hllib 1, examples 3) | C | D | keep· |  |
| 108 | `HeapLang.TaskQueue.worker_spec` | theorem | 1 (hllib 1) | C | D | keep· |  |
| 117 | `HeapLang.TaskQueue.start_spec` | theorem | 2 (examples 2) | C |  | keep· |  |

## `HeapLang/Lib/TicketLock.lean` — 261 lines, 26 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 31 | `HeapLang.TicketLock.waitLoop` | def | 3 (hllib 3) | C |  | keep· |  |
| 35 | `HeapLang.TicketLock.newlock` | def | 2 (hllib 2) | C |  | keep· |  |
| 38 | `HeapLang.TicketLock.acquire` | def | 2 (hllib 2) | C | D | keep· |  |
| 44 | `HeapLang.TicketLock.release` | def | 2 (hllib 2) | C |  | keep· |  |
| 47 | `HeapLang.TicketLock.Tickets` | abbrev | 27 (hllib 20, examples 6, tests 1) | C |  | keep· |  |
| 50 | `HeapLang.TicketLock.TicketR` | abbrev | 26 (hllib 19, examples 6, tests 1) | C |  | keep· |  |
| 54 | `HeapLang.TicketLock.ticketLockN` | abbrev | 7 (hllib 7) | C |  | keep· |  |
| 61 | `HeapLang.TicketLock.own` | abbrev | 13 (hllib 13) | C | D | keep· |  |
| 64 | `HeapLang.TicketLock.auth` | abbrev | 5 (hllib 5) | C |  | keep· |  |
| 67 | `HeapLang.TicketLock.owner` | abbrev | 8 (hllib 8) | C |  | keep· |  |
| 70 | `HeapLang.TicketLock.ticket` | abbrev | 7 (hllib 7) | C |  | keep· |  |
| 73 | `HeapLang.TicketLock.lockInv` | abbrev | 7 (hllib 7) | C | D | keep· |  |
| 79 | `HeapLang.TicketLock.isLock` | def | 8 (hllib 7, tests 1) | C | D | keep· |  |
| 83 | `HeapLang.TicketLock.issued` | def | 2 (hllib 2) | C |  | keep· |  |
| 86 | `HeapLang.TicketLock.locked` | def | 6 (hllib 6) | C | D | decide | a `def`, where `SpinLock.locked` is an `abbrev` (H23) |
| 89 | `HeapLang.TicketLock.isLock_persistent` | instance | 1 (hllib 1) | C |  | keep· |  |
| 93 | `HeapLang.TicketLock.isLock_hasCode` | instance | 2 (hllib 1, tests 1) | C | D | keep· |  |
| 97 | `HeapLang.TicketLock.locked_hasRank` | instance | 1 (hllib 1) | C | D | keep· |  |
| 102 | `HeapLang.TicketLock.own_owner_exclusive` | private theorem | 2 (hllib 2) | C |  | keep· |  |
| 105 | `HeapLang.TicketLock.own_ticket_exclusive` | private theorem | 1 (hllib 1) | C |  | keep· |  |
| 110 | `HeapLang.TicketLock.locked_exclusive` | theorem | 1 (hllib 1) | C |  | keep· |  |
| 119 | `HeapLang.TicketLock.newlock_spec` | theorem | 1 (hllib 1) | C | D | decide | the resource is an argument of the theorem, where Iris-Lean quantifies it in the postcondition (H19, check C14) |
| 145 | `HeapLang.TicketLock.waitLoop_spec` | theorem | 1 (hllib 1) | C | D | keep· |  |
| 173 | `HeapLang.TicketLock.acquire_spec` | theorem | 1 (hllib 1) | C | D | keep· |  |
| 211 | `HeapLang.TicketLock.release_spec` | theorem | 1 (hllib 1) | C | D | keep· |  |
| 242 | `HeapLang.TicketLock.instLock` | def | 4 (examples 4) | C | D | keep· |  |

## `HeapLang/Lib/Unwrap.lean` — 34 lines, 2 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 19 | `HeapLang.Unwrap.unwrap` | def | 1 (hllib 1) | C | D | test | a small port with no user, not even a test: apply it once in `Tests/` (H22) |
| 24 | `HeapLang.Unwrap.unwrap_spec` | theorem | 0 | – | D | test | a small port with no user, not even a test: apply it once in `Tests/` (H22) |

## `HeapLang/Sig/Adequacy.lean` — 66 lines, 6 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 29 | `Sig.wp_adequacy_pointsTo` | theorem | 1 (tests 1) | T | D | keep | the form with initial points-to facts; tests only |
| 35 | `Sig.wp_adequacy` | theorem | 5 (sig 2, hllib 1, tests 2) | C | D | keep· |  |
| 41 | `Sig.twpAt_total_pointsTo` | theorem | 2 (sig 1, tests 1) | I | D | keep | the form with initial points-to facts; tests only |
| 48 | `Sig.twpAt_total` | theorem | 2 (sig 1, tests 1) | C | D | keep· |  |
| 52 | `Sig.twp_total_pointsTo` | theorem | 1 (tests 1) | T | D | keep | the form with initial points-to facts; tests only |
| 58 | `Sig.twp_total` | theorem | 1 (sig 1) | C | D | keep· |  |

## `HeapLang/Sig/Basic.lean` — 339 lines, 58 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 43 | `Sig.El` | abbrev | 158 (sig 5, hllib 50, examples 70, tests 33) | C | D | keep· |  |
| 47 | `Sig.stdNodes` | abbrev | 6 (sig 6) | C |  | keep· |  |
| 50 | `Sig.stdAsks` | abbrev | 8 (sig 8) | C |  | keep· |  |
| 54 | `Sig.StdGF` | abbrev | 5 (sig 5) | C |  | keep· |  |
| 61 | `Sig.BaseOf` | def | 75 (sig 24, hllib 7, examples 34, tests 10) | C | D | keep· |  |
| 67 | `Sig.BaseOf.instUCMRA` | instance | 484 (sig 89, hllib 143, examples 143, tests 109) | C |  | keep· |  |
| 72 | `Sig.BaseOf.heapIn` | instance | 261 (sig 33, hllib 80, examples 85, tests 63) | C |  | keep· |  |
| 75 | `Sig.BaseOf.component` | instance | 15 (examples 12, tests 3) | C | D | keep· |  |
| 80 | `Sig.nodesOf` | def | 256 (sig 41, hllib 74, examples 98, tests 43) | C |  | keep· |  |
| 83 | `Sig.asksOf` | def | 257 (sig 42, hllib 74, examples 98, tests 43) | C |  | keep· |  |
| 86 | `Sig.GFOf` | def | 76 (sig 25, hllib 7, examples 34, tests 10) | C |  | keep· |  |
| 94 | `Sig.GFOf.instUCMRA` | instance | 478 (sig 90, hllib 135, examples 143, tests 110) | C |  | keep· |  |
| 98 | `Sig.GFOf.invIn` | instance | 236 (sig 45, hllib 78, examples 67, tests 46) | C |  | keep· |  |
| 101 | `Sig.GFOf.ghostIn_saved` | instance | 7 (sig 4, tests 3) | I |  | keep· | no case study or library reaches it |
| 105 | `Sig.GFOf.ghostIn` | instance | 3 (tests 3) | T | D | keep· | part of an interface; tests only |
| 109 | `Sig.handles_fragmentIn` | instance | 14 (sig 1, hllib 5, tests 8) | C |  | keep· |  |
| 112 | `Sig.connectives_fragmentIn` | instance | 1 (sig 1) | C |  | keep· |  |
| 115 | `Sig.nodesOf_fragmentIn` | instance | 6 (sig 1, examples 2, tests 3) | C | D | keep· |  |
| 119 | `Sig.calls_fragmentIn` | instance | 16 (sig 13, tests 3) | C |  | keep· |  |
| 122 | `Sig.totalCalls_fragmentIn` | instance | 9 (sig 7, tests 2) | C |  | keep· |  |
| 125 | `Sig.updates_fragmentIn` | instance | 6 (sig 4, tests 2) | I |  | keep· | no case study or library reaches it |
| 128 | `Sig.asksOf_fragmentIn` | instance | 4 (sig 1, tests 3) | I | D | keep· | no case study or library reaches it |
| 134 | `Sig.stdAlgebras` | abbrev | 1 (sig 1) | C |  | keep· |  |
| 139 | `Sig.stdValidities` | abbrev | 2 (sig 2) | C |  | keep· |  |
| 147 | `Sig.levelOf` | def | 60 (sig 13, hllib 6, examples 33, tests 8) | C |  | keep· |  |
| 155 | `Sig.theoryOf` | def | 6 (sig 6) | C |  | keep· |  |
| 166 | `Sig.levelOf_handles` | instance | 12 (hllib 5, tests 7) | C |  | keep· |  |
| 169 | `Sig.levelOf_connectives` | instance | 160 (hllib 51, examples 74, tests 35) | C |  | keep· |  |
| 172 | `Sig.levelOf_algebraIn` | instance | 2 (examples 1, tests 1) | C | D | keep· |  |
| 179 | `Sig.theoryOf_calls` | instance | 10 (sig 7, tests 3) | C |  | keep· |  |
| 183 | `Sig.theoryOf_totalCalls` | instance | 6 (sig 4, tests 2) | C |  | keep· |  |
| 186 | `Sig.theoryOf_updates` | instance | 4 (sig 2, tests 2) | I |  | keep· | no case study or library reaches it |
| 189 | `Sig.theoryOf_validityIn` | instance | 2 (tests 2) | T | D | keep· | part of an interface; tests only |
| 194 | `Sig.theoryOf_preservesFits` | instance | 2 (tests 2) | T |  | decide | the one consumer of the `PreservesFitsAll` obligation; two test examples use it (T2) |
| 205 | `Sig` | structure | 514 (sig 83, hllib 149, examples 165, tests 117) | C | D | keep· |  |
| 241 | `Sig.nodes` | abbrev | 349 (sig 65, hllib 99, examples 91, tests 94) | C | D | keep· |  |
| 244 | `Sig.asks` | abbrev | 348 (sig 65, hllib 99, examples 90, tests 94) | C | D | keep· |  |
| 247 | `Sig.Base` | abbrev | 446 (sig 74, hllib 143, examples 123, tests 106) | C | D | keep· |  |
| 250 | `Sig.GF` | abbrev | 439 (sig 74, hllib 135, examples 123, tests 107) | C | D | keep· |  |
| 253 | `Sig.level` | abbrev | 342 (sig 64, hllib 99, examples 89, tests 90) | C | D | keep· |  |
| 257 | `Sig.theory` | abbrev | 25 (sig 18, tests 7) | C | D | keep· |  |
| 263 | `Sig.iProp` | abbrev | 350 (sig 58, hllib 124, examples 101, tests 67) | C | D | keep· |  |
| 266 | `Sig.instBIAffine` | instance | 178 (sig 10, hllib 70, examples 65, tests 33) | C |  | keep· |  |
| 271 | `Sig.Claim` | abbrev | 16 (sig 7, hllib 1, examples 4, tests 4) | C | D | keep· |  |
| 274 | `Sig.Know` | abbrev | 228 (sig 51, hllib 84, examples 63, tests 30) | C | D | keep· |  |
| 277 | `Sig.Code` | abbrev | 168 (sig 33, hllib 64, examples 23, tests 48) | C | D | keep· |  |
| 280 | `Sig.bound` | abbrev | 6 (sig 1, tests 5) | I | D | keep· | no case study or library reaches it |
| 284 | `Sig.known` | abbrev | 126 (sig 27, hllib 4, examples 63, tests 32) | C | D | keep· |  |
| 287 | `Sig.Generated` | class | 57 (sig 18, hllib 3, examples 32, tests 4) | C | D | keep· |  |
| 295 | `Sig.generated_known` | instance | 15 (examples 15) | C | D | keep· |  |
| 300 | `Sig.fupdAt` | abbrev | 43 (sig 11, hllib 14, examples 9, tests 9) | C | D | keep· |  |
| 304 | `Sig.fupd` | abbrev | 16 (sig 1, tests 15) | I | D | keep· | no case study or library reaches it |
| 308 | `Sig.callsAt` | abbrev | 152 (sig 10, hllib 65, examples 58, tests 19) | C |  | keep· |  |
| 313 | `Sig.gwpAt` | abbrev | 150 (sig 14, hllib 74, examples 50, tests 12) | C | D | keep· |  |
| 319 | `Sig.wpAt` | abbrev | 147 (sig 10, hllib 66, examples 58, tests 13) | C | D | keep· |  |
| 323 | `Sig.wp` | abbrev | 15 (sig 4, hllib 1, tests 10) | C | D | keep· |  |
| 327 | `Sig.twpAt` | abbrev | 21 (sig 11, hllib 2, examples 4, tests 4) | C | D | keep· |  |
| 331 | `Sig.twp` | abbrev | 8 (sig 5, hllib 1, examples 1, tests 1) | C | D | keep· |  |

## `HeapLang/Sig/Claims.lean` — 352 lines, 26 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 38 | `Sig.tripleClaim` | abbrev | 23 (sig 8, hllib 3, examples 7, tests 5) | C | D | keep· |  |
| 43 | `Sig.callClaim` | abbrev | 33 (sig 4, hllib 2, examples 23, tests 4) | C | D | keep· |  |
| 48 | `Sig.totalTripleClaim` | abbrev | 5 (sig 3, hllib 2) | C | D | keep· |  |
| 54 | `Sig.totalCallClaim` | abbrev | 4 (sig 2, examples 2) | C | D | keep· |  |
| 58 | `Sig.storedUpdateClaim` | abbrev | 1 (tests 1) | T | D | decide | no library and no case study uses the stored update (T8) |
| 68 | `Sig.known_le` | theorem | 3 (sig 1, examples 2) | C | D | keep· |  |
| 71 | `Sig.fromAssumption_known` | instance | 15 (hllib 2, examples 12, tests 1) | C |  | keep· |  |
| 76 | `Sig.asEmpValid_emp_entails` | instance | 3 (hllib 1, examples 1, tests 1) | C |  | move | a general proof-mode fact stated at `S.iProp`: `ProofMode/` / upstream (H7) |
| 87 | `Sig.known_wp_triple` | theorem | 8 (hllib 2, examples 4, tests 2) | C | D | keep· |  |
| 100 | `Sig.wand_of_triple` | private theorem | 3 (sig 3) | C |  | keep· |  |
| 110 | `Sig.known_intro_pure_step_triple_wand` | theorem | 3 (sig 1, examples 2) | C | D | keep· |  |
| 120 | `Sig.known_intro_pure_step_triple` | theorem | 2 (hllib 2) | C | D | keep· |  |
| 130 | `Sig.known_cofix_map_pure_step_triple_wand` | theorem | 2 (sig 2) | I |  | keep· | no case study or library reaches it |
| 145 | `Sig.known_cofix_map_pure_step_triple` | theorem | 1 (tests 1) | T | D | merge | one of nine instances of `known_cofix_map_pure_step_triple_wand`; no example uses it (H6, T6) |
| 158 | `Sig.known_cofix_pure_step_triple_wand` | theorem | 1 (sig 1) | I |  | merge | one of nine instances of `known_cofix_map_pure_step_triple_wand`; no example uses it (H6, T6) |
| 168 | `Sig.known_cofix_pure_step_triple` | theorem | 0 | – | D | merge | one of nine instances of `known_cofix_map_pure_step_triple_wand`; no example uses it (H6, T6) |
| 179 | `Sig.known_consequence_triple` | theorem | 1 (examples 1) | C | D | keep· |  |
| 201 | `Sig.known_wp` | theorem | 16 (hllib 1, examples 13, tests 2) | C | D | keep· |  |
| 213 | `Sig.known_intro_pure_step` | theorem | 8 (examples 7, tests 1) | C | D | keep· |  |
| 224 | `Sig.known_cofix_map_pure_step` | theorem | 4 (sig 1, examples 3) | C | D | keep· |  |
| 239 | `Sig.known_cofix_pure_step` | theorem | 4 (examples 4) | C | D | keep· |  |
| 256 | `Sig.known_twp_triple` | theorem | 1 (hllib 1) | C | D | keep· |  |
| 270 | `Sig.known_of_twp_triple_wand` | theorem | 1 (sig 1) | C |  | keep· |  |
| 292 | `Sig.known_of_twp_triple` | theorem | 1 (hllib 1) | C | D | keep· |  |
| 312 | `Sig.known_twp` | theorem | 1 (examples 1) | C | D | keep· |  |
| 324 | `Sig.known_of_twp` | theorem | 1 (examples 1) | C | D | keep· |  |

## `HeapLang/Sig/Invariants.lean` — 104 lines, 13 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 32 | `Sig.inv` | abbrev | 98 (sig 5, hllib 47, examples 21, tests 25) | C | D | keep· |  |
| 39 | `Sig.inv_alloc` | theorem | 23 (hllib 8, examples 6, tests 9) | C | D | keep· |  |
| 43 | `Sig.inv_alloc_self` | theorem | 3 (hllib 3) | C | D | keep· |  |
| 47 | `Sig.inv_alloc_open` | theorem | 1 (tests 1) | T | D | keep· | part of an interface; tests only |
| 54 | `Sig.inv_acc` | theorem | 0 | – | D | keep· | part of an interface; nothing in the package uses it |
| 58 | `Sig.inv_ofForm` | theorem | 1 (examples 1) | C |  | keep· |  |
| 66 | `Sig.savedProp` | abbrev | 8 (sig 3, tests 5) | I | D | decide | no library and no case study uses saved propositions or the stored update (M3, T8) |
| 71 | `Sig.storable` | theorem | 3 (sig 3) | I |  | decide | no library and no case study uses saved propositions or the stored update (M3, T8) |
| 75 | `Sig.savedProp_alloc` | theorem | 3 (tests 3) | T | D | decide | no library and no case study uses saved propositions or the stored update (M3, T8) |
| 79 | `Sig.savedProp_update` | theorem | 1 (tests 1) | T | D | decide | no library and no case study uses saved propositions or the stored update (M3, T8) |
| 83 | `Sig.savedProp_update_halves` | theorem | 1 (tests 1) | T |  | decide | no library and no case study uses saved propositions or the stored update (M3, T8) |
| 91 | `Sig.storedUpdate_intro` | theorem | 1 (tests 1) | T | D | decide | no library and no case study uses saved propositions or the stored update (M3, T8) |
| 96 | `Sig.storedUpdate_elim` | theorem | 1 (tests 1) | T | D | decide | no library and no case study uses saved propositions or the stored update (M3, T8) |

## `HeapLang/Sig/Notation.lean` — 376 lines, 31 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 45 | `Sig.sigHole` | def | 0 | – |  | keep· | part of an interface; nothing in the package uses it |
| 48 | `Sig.sigDefault` | def | 0 | – |  | keep· | part of an interface; nothing in the package uses it |
| 52 | `Sig.sigsOfContext` | def | 1 (sig 1) | I |  | keep· | no case study or library reaches it |
| 60 | `Sig.elabSigDefault` | def | 4 (sig 4) | I |  | keep· | no case study or library reaches it |
| 80 | `Sig.elabSigHole` | def | 0 | – |  | keep· | part of an interface; nothing in the package uses it |
| 92 | `Sig.codeLevel?` | def | 3 (sig 3) | I |  | keep· | no case study or library reaches it |
| 97 | `Sig.elabPropCode` | def | 1 (sig 1) | I |  | keep· | no case study or library reaches it |
| 104 | `Sig.elabCoeCode` | def | 0 | – | D | keep· | part of an interface; nothing in the package uses it |
| 117 | `Sig.«term\|={_,_}=>[_]_»` | def | 0 |  |  | keep· |  |
| 119 | `Sig.«term\|={_}=>[_]_»` | def | 0 |  |  | keep· |  |
| 121 | `Sig.«term_={_,_}=∗[_]_»` | def | 0 |  |  | keep· |  |
| 123 | `Sig.«term_={_}=∗[_]_»` | def | 0 |  |  | keep· |  |
| 126 | `Sig.«termWP[_,_]___»` | def | 0 |  |  | keep· |  |
| 130 | `Sig.termInv___` | def | 0 |  |  | keep· |  |
| 133 | `Sig.«termKnown(_)»` | def | 0 |  |  | keep· |  |
| 136 | `Sig.«termKnown[_](_)»` | def | 0 |  |  | keep· |  |
| 138 | `Sig.termWP___At_` | def | 0 |  |  | keep· |  |
| 141 | `Sig.term_____` | def | 0 |  |  | keep· |  |
| 144 | `Sig.term_____At_` | def | 0 |  |  | keep· |  |
| 147 | `Sig.«termWP[Plain]___»` | def | 0 |  |  | keep· |  |
| 175 | `Sig.parseWpArgs` | def | 2 (sig 2) | C |  | keep· |  |
| 211 | `Sig.tripleBinders` | def | 1 (sig 1) | C |  | keep· |  |
| 221 | `Sig.tripleCont` | def | 1 (sig 1) | C |  | keep· |  |
| 266 | `Sig.invOrCode` | def | 0 | – |  | keep· | part of an interface; nothing in the package uses it |
| 275 | `Sig.parseClaimPost` | def | 1 (sig 1) | C |  | keep· |  |
| 284 | `Sig.parseClaim` | def | 1 (sig 1) | C |  | keep· |  |
| 316 | `Sig.knownClaim` | def | 0 | – |  | keep· | part of an interface; nothing in the package uses it |
| 318 | `Sig.knownAtClaim` | def | 0 | – |  | keep· | part of an interface; nothing in the package uses it |
| 335 | `Sig.elabKnownClaim` | def | 1 (sig 1) | I |  | keep· | no case study or library reaches it |
| 349 | `Sig.elabInvOrCode` | def | 0 | – | D | keep· | part of an interface; nothing in the package uses it |
| 364 | `Sig.elabKnownAtClaim` | def | 0 | – |  | keep· | part of an interface; nothing in the package uses it |

## `HeapLang/Sig/Printing.lean` — 655 lines, 64 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 39 | `Sig.sigOfLevel?` | def | 12 (sig 12) | I |  | keep· | no case study or library reaches it |
| 47 | `Sig.sigOfBound?` | def | 2 (sig 2) | I |  | keep· | no case study or library reaches it |
| 53 | `Sig.sigOfDec?` | def | 2 (sig 2) | I |  | keep· | no case study or library reaches it |
| 64 | `Sig.sigOfTheory?` | def | 5 (sig 5) | I |  | keep· | no case study or library reaches it |
| 72 | `Sig.isKnownOf` | def | 6 (sig 6) | I |  | keep· | no case study or library reaches it |
| 78 | `Sig.isFullMask` | def | 7 (sig 7) | I |  | keep· | no case study or library reaches it |
| 82 | `Sig.isEmptySpec` | def | 5 (sig 5) | I |  | keep· | no case study or library reaches it |
| 86 | `Sig.isCallsAt` | def | 2 (sig 2) | I |  | keep· | no case study or library reaches it |
| 94 | `Sig.isNoHyp` | def | 4 (sig 4) | I |  | keep· | no case study or library reaches it |
| 98 | `Sig.delabAtWith` | def | 3 (sig 3) |  |  | keep· |  |
| 103 | `Sig.delabAt` | def | 4 (sig 4) |  |  | keep· |  |
| 107 | `Sig.getAt` | def | 2 (sig 2) | I |  | keep· | no case study or library reaches it |
| 114 | `Sig.mkSigWord` | def | 4 (sig 4) | I |  | keep· | no case study or library reaches it |
| 120 | `Sig.delabTheorySig` | def | 1 (sig 1) |  |  | keep· |  |
| 126 | `Sig.delabLevelSig` | def | 3 (sig 3) |  |  | keep· |  |
| 132 | `Sig.postInner` | def | 2 (sig 2) | I |  | keep· | no case study or library reaches it |
| 142 | `Sig.mkFupd` | def | 4 (sig 4) | I |  | keep· | no case study or library reaches it |
| 151 | `Sig.mkWp` | def | 3 (sig 3) | I |  | keep· | no case study or library reaches it |
| 164 | `Sig.delabHyp` | def | 3 (sig 3) |  |  | keep· |  |
| 168 | `Sig.mkLevelGwpAt` | def | 2 (sig 2) | I |  | keep· | no case study or library reaches it |
| 176 | `Sig.mkPlainWp` | def | 4 (sig 4) | I |  | keep· | no case study or library reaches it |
| 184 | `Sig.delabKnow?` | def | 2 (sig 2) |  |  | keep· |  |
| 193 | `Sig.delabFupd` | def | 8 (sig 8) |  |  | keep· |  |
| 205 | `Sig.delabFupdAt` | def | 0 |  |  | keep· |  |
| 215 | `Sig.delabLevelFupdAt` | def | 0 |  |  | keep· |  |
| 226 | `Sig.delabSigFupd` | def | 0 |  |  | keep· |  |
| 234 | `Sig.delabWandFupdAt` | def | 0 |  |  | keep· |  |
| 247 | `Sig.delabModelWp` | def | 3 (sig 3) |  |  | keep· |  |
| 283 | `Sig.delabGwp` | def | 0 |  | D | keep· |  |
| 289 | `Sig.delabPwp` | def | 0 |  |  | keep· |  |
| 295 | `Sig.delabTwp` | def | 0 |  |  | keep· |  |
| 301 | `Sig.delabWord` | def | 8 (sig 8) |  |  | keep· |  |
| 316 | `Sig.delabGwpAt` | def | 0 |  |  | keep· |  |
| 323 | `Sig.delabWpAt` | def | 0 |  |  | keep· |  |
| 330 | `Sig.delabWp` | def | 0 |  |  | keep· |  |
| 337 | `Sig.delabTwpAt` | def | 0 |  |  | keep· |  |
| 344 | `Sig.delabSigTwp` | def | 0 |  |  | keep· |  |
| 351 | `Sig.delabLevelGwpAt` | def | 0 |  |  | keep· |  |
| 369 | `Sig.delabTheoryWpAt` | def | 0 |  |  | keep· |  |
| 381 | `Sig.delabTheoryWp` | def | 0 |  |  | keep· |  |
| 392 | `Sig.delabLevelTwpAt` | def | 0 |  |  | keep· |  |
| 400 | `Sig.delabTheoryTwp` | def | 0 |  |  | keep· |  |
| 408 | `Sig.delabUniv` | def | 0 |  |  | keep· |  |
| 416 | `Sig.delabInvArg` | def | 2 (sig 2) |  |  | keep· |  |
| 420 | `Sig.mkInv` | def | 2 (sig 2) | I |  | keep· | no case study or library reaches it |
| 430 | `Sig.delabHandle` | def | 0 |  | D | keep· |  |
| 438 | `Sig.delabCodeInv` | def | 0 |  |  | keep· |  |
| 447 | `Sig.delabSigInv` | def | 0 |  |  | keep· |  |
| 456 | `Sig.delabClaimPost` | def | 1 (sig 1) |  |  | keep· |  |
| 467 | `Sig.isTruePre` | def | 1 (sig 1) | I |  | keep· | no case study or library reaches it |
| 473 | `Sig.delabClaim` | def | 4 (sig 4) |  |  | keep· |  |
| 533 | `Sig.delabKnown` | def | 0 |  | D | keep· |  |
| 540 | `Sig.delabTheoryKnown` | def | 0 |  |  | keep· |  |
| 551 | `Sig.delabOfClaim` | def | 0 |  |  | keep· |  |
| 559 | `Sig.delabKnowAt` | def | 0 |  |  | keep· |  |
| 572 | `Sig.delabLevelWord` | def | 4 (sig 4) |  |  | keep· |  |
| 580 | `Sig.delabCode` | def | 0 |  |  | keep· |  |
| 584 | `Sig.delabLevelKnow` | def | 0 |  |  | keep· |  |
| 588 | `Sig.delabLevelClaim` | def | 0 |  |  | keep· |  |
| 592 | `Sig.delabLevelBound` | def | 0 |  |  | keep· |  |
| 596 | `Sig.delabHeapSig` | def | 0 |  |  | keep· |  |
| 617 | `Sig.sigOfBaseGF?` | def | 2 (sig 2) | I |  | keep· | no case study or library reaches it |
| 633 | `Sig.delabIProp` | def | 0 |  |  | keep· |  |
| 642 | `Sig.delabIProp'` | def | 0 |  |  | keep· |  |

## `HeapLang/Sig/Standard.lean` — 43 lines, 1 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 23 | `heapSig` | abbrev | 29 (hllib 1, examples 25, tests 3) | C | D | keep· |  |

## `HeapLang/Sig/Triple.lean` — 267 lines, 22 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 35 | `Sig.triple_intro` | theorem | 108 (hllib 62, examples 39, tests 7) | C | D | keep· |  |
| 41 | `Sig.triple_adequacy` | theorem | 31 (examples 30, tests 1) | C | D | keep· |  |
| 51 | `Sig.total_triple_adequacy` | theorem | 2 (examples 2) | C | D | keep· |  |
| 71 | `Sig.gwp_of_wp` | theorem | 1 (hllib 1) | C | D | merge | a one-line restatement under Iris-Lean's name; `Sig.twp_wand` and `NoStepIndex.twp_wand` are two statements (H5) |
| 74 | `Sig.wp_wand` | theorem | 4 (hllib 4) | C | D | merge | a one-line restatement under Iris-Lean's name; `Sig.twp_wand` and `NoStepIndex.twp_wand` are two statements (H5) |
| 77 | `Sig.wp_mono` | theorem | 0 | – | D | merge | a one-line restatement under Iris-Lean's name; `Sig.twp_wand` and `NoStepIndex.twp_wand` are two statements (H5) |
| 80 | `Sig.wp_fupd` | theorem | 1 (hllib 1) | C | D | merge | a one-line restatement under Iris-Lean's name; `Sig.twp_wand` and `NoStepIndex.twp_wand` are two statements (H5) |
| 83 | `Sig.fupd_wp` | theorem | 0 | – | D | merge | a one-line restatement under Iris-Lean's name; `Sig.twp_wand` and `NoStepIndex.twp_wand` are two statements (H5) |
| 86 | `Sig.twp_wand` | theorem | 1 (hllib 1) | C | D | merge | a one-line restatement under Iris-Lean's name; `Sig.twp_wand` and `NoStepIndex.twp_wand` are two statements (H5) |
| 89 | `Sig.twp_mono` | theorem | 0 | – |  | merge | a one-line restatement under Iris-Lean's name; `Sig.twp_wand` and `NoStepIndex.twp_wand` are two statements (H5) |
| 92 | `Sig.twp_fupd` | theorem | 0 | – |  | merge | a one-line restatement under Iris-Lean's name; `Sig.twp_wand` and `NoStepIndex.twp_wand` are two statements (H5) |
| 95 | `Sig.fupd_twp` | theorem | 0 | – | D | merge | a one-line restatement under Iris-Lean's name; `Sig.twp_wand` and `NoStepIndex.twp_wand` are two statements (H5) |
| 103 | `Sig.tacticWp_start` | def | 0 |  |  | keep· |  |
| 132 | `Sig.TripleBinder` | abbrev | 3 (sig 3) | I |  | keep· | no case study or library reaches it |
| 135 | `Sig.delabTripleCont` | opaque | 2 (sig 2) |  |  | keep· |  |
| 151 | `Sig.isTripleCont` | opaque | 1 (sig 1) | I |  | keep· | no case study or library reaches it |
| 161 | `Sig.isTripleBody` | def | 2 (sig 2) | I |  | keep· | no case study or library reaches it |
| 171 | `Sig.delabTripleBody` | def | 3 (sig 3) |  |  | keep· |  |
| 214 | `Sig.delabTripleBinders` | opaque | 1 (sig 1) |  |  | keep· |  |
| 223 | `Sig.delabTriple` | def | 0 |  |  | keep· |  |
| 231 | `Sig.delabTotalTriple` | def | 0 |  |  | keep· |  |
| 236 | `Sig.delabTripleProp` | def | 0 |  |  | keep· |  |

## `HeapLang/TacticLemmas.lean` — 448 lines, 67 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 39 | `HeapLangSimp.subst_anon` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 40 | `HeapLangSimp.subst_ofVal` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 41 | `HeapLangSimp.subst_var_eq` | theorem | 145 (hllib 45, examples 49, tests 51) | C |  | keep· |  |
| 43 | `HeapLangSimp.subst_var_neq` | theorem | 80 (hllib 34, examples 30, tests 16) | C |  | keep· |  |
| 46 | `HeapLangSimp.subst_rec_eq` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 50 | `HeapLangSimp.subst_rec_neq` | theorem | 97 (hllib 33, examples 37, tests 27) | C |  | keep· |  |
| 56 | `HeapLangSimp.subst_app` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 58 | `HeapLangSimp.subst_unop` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 60 | `HeapLangSimp.subst_binop` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 62 | `HeapLangSimp.subst_if` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 64 | `HeapLangSimp.subst_pair` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 66 | `HeapLangSimp.subst_fst` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 68 | `HeapLangSimp.subst_snd` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 70 | `HeapLangSimp.subst_injL` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 72 | `HeapLangSimp.subst_injR` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 74 | `HeapLangSimp.subst_case` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 76 | `HeapLangSimp.subst_allocN` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 78 | `HeapLangSimp.subst_free` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 80 | `HeapLangSimp.subst_load` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 82 | `HeapLangSimp.subst_store` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 84 | `HeapLangSimp.subst_cmpXchg` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 86 | `HeapLangSimp.subst_xchg` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 88 | `HeapLangSimp.subst_faa` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 90 | `HeapLangSimp.subst_fork` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 92 | `HeapLangSimp.subst_newProph` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 93 | `HeapLangSimp.subst_resolve` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 98 | `HeapLangSimp.subst_assert` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 100 | `HeapLangSimp.subst_stuck` | theorem | 0 | – |  | keep | a lemma of a simp set, closed by `rfl`: its use leaves no kernel reference |
| 102 | `HeapLangSimp.getD_eval_int` | theorem | 74 (hllib 12, examples 17, tests 45) | C |  | keep· |  |
| 119 | `wpReduceAdd` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 121 | `wpReduceSub` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 123 | `wpReduceMul` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 125 | `wpReduceLE` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 127 | `wpReduceLT` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 129 | `wpReduceEq` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 131 | `wpReduceNe` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 133 | `wpReduceStringEq` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 135 | `wpReduceCtorEq` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 141 | `wpDecideOmega` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 162 | `tac_wp_expr_eq` | theorem | 187 (hllib 55, examples 48, tests 84) | C |  | keep· |  |
| 166 | `entails_wand_sep_of_split` | theorem | 2 (hl 2) | C |  | keep· |  |
| 182 | `pureExec_binop` | instance | 77 (hllib 12, examples 17, tests 48) | C |  | keep· |  |
| 192 | `tac_pure_step` | theorem | 23 (hllib 2, examples 16, tests 5) | C |  | keep· |  |
| 199 | `pure_step_app2` | theorem | 1 (tests 1) | T |  | keep· | tests only |
| 213 | `tac_gwp_bind` | theorem | 31 (hllib 14, examples 1, tests 16) | C |  | keep· |  |
| 219 | `tac_gwp_bind_guarded` | theorem | 84 (hllib 19, examples 35, tests 30) | C | D | keep· |  |
| 233 | `tac_gwp_pure` | theorem | 163 (hllib 53, examples 45, tests 65) | C |  | keep· |  |
| 239 | `tac_gwp_of_pwp` | theorem | 1 (tests 1) | T |  | keep· | tests only |
| 243 | `tac_gwp_of_pwp_bot` | theorem | 2 (tests 2) | T |  | keep· | tests only |
| 247 | `tac_gwp_value` | theorem | 109 (hllib 37, examples 24, tests 48) | C |  | keep· |  |
| 251 | `tac_gwp_value_nofupd` | theorem | 40 (hllib 18, examples 11, tests 11) | C |  | keep· |  |
| 256 | `tac_gwp_atomic` | theorem | 48 (hl 2, hllib 16, examples 18, tests 12) | C |  | keep· |  |
| 278 | `tac_gwp_read` | theorem | 60 (hllib 18, examples 21, tests 21) | C | D | keep· |  |
| 287 | `tac_gwp_alloc` | theorem | 37 (hllib 12, examples 18, tests 7) | C |  | keep· |  |
| 307 | `tac_gwp_cmpXchg` | theorem | 5 (hllib 4, tests 1) | C |  | keep· |  |
| 319 | `gwp_fork_guarded` | theorem | 18 (hllib 3, examples 11, tests 4) | C |  | keep· |  |
| 335 | `tac_twp_bind` | theorem | 15 (hl 3, hllib 2, examples 3, tests 7) | C |  | keep· |  |
| 341 | `tac_twp_pure` | theorem | 23 (hllib 2, examples 3, tests 18) | C |  | keep· |  |
| 346 | `tac_twp_value` | theorem | 21 (hllib 1, examples 2, tests 18) | C |  | keep· |  |
| 350 | `tac_twp_value_nofupd` | theorem | 4 (hllib 1, examples 2, tests 1) | C |  | keep· |  |
| 353 | `tac_twp_atomic` | theorem | 10 (hl 2, hllib 1, examples 1, tests 6) | C |  | keep· |  |
| 364 | `tac_twp_read` | theorem | 12 (hllib 1, examples 2, tests 9) | C |  | keep· |  |
| 370 | `tac_twp_alloc` | theorem | 4 (hllib 1, examples 1, tests 2) | C |  | keep· |  |
| 381 | `tac_twp_cmpXchg` | theorem | 1 (tests 1) | T |  | keep· | tests only |
| 401 | `HeapLangSimp.getD_eval_offset` | theorem | 6 (hllib 3, examples 1, tests 2) | C |  | keep· |  |
| 412 | `tac_gwp_allocN` | theorem | 5 (hllib 2, tests 3) | C | D | keep· |  |
| 433 | `tac_twp_allocN` | theorem | 0 | – |  | test | named by the tactic `wp_alloc` (`Tactics.lean` l. 1198); no proof of the package runs that arm, not even a test (H13) |

## `HeapLang/Tactics.lean` — 1245 lines, 97 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 52 | `HeapLangTactics.WpKind` | inductive | 23 (hl 23) | I |  | keep· | no case study or library reaches it |
| 60 | `HeapLangTactics.Wp` | structure | 38 (hl 38) | I |  | keep· | no case study or library reaches it |
| 77 | `HeapLangTactics.Wp.toExpr` | def | 20 (hl 20) | I |  | keep· | no case study or library reaches it |
| 84 | `HeapLangTactics.Wp.withExp` | def | 4 (hl 4) | I |  | keep· | no case study or library reaches it |
| 87 | `HeapLangTactics.reduceProj` | opaque | 24 (hl 24) | I |  | keep· | no case study or library reaches it |
| 101 | `HeapLangTactics.Wp.reduce` | def | 1 (hl 1) | I | D | keep· | no case study or library reaches it |
| 105 | `HeapLangTactics.parseWp?` | def | 2 (hl 2) | I |  | keep· | no case study or library reaches it |
| 119 | `HeapLangTactics.WpGoal` | structure | 30 (hl 30) | I |  | keep· | no case study or library reaches it |
| 155 | `HeapLangTactics.WpGoal.with` | def | 1 (hl 1) | I | D | keep· | no case study or library reaches it |
| 160 | `HeapLangTactics.runTacticWp` | def | 10 (hl 10) | I |  | keep· | no case study or library reaches it |
| 175 | `HeapLangTactics.simpExp` | def | 5 (hl 5) | I |  | keep· | no case study or library reaches it |
| 187 | `HeapLangTactics.wrapExprEq` | def | 4 (hl 4) | I |  | keep· | no case study or library reaches it |
| 201 | `HeapLangTactics.isNil` | def | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 207 | `HeapLangTactics.isNoHyp` | def | 2 (hl 2) | I |  | keep· | no case study or library reaches it |
| 213 | `HeapLangTactics.elimsFUpd` | def | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 229 | `HeapLangTactics.asVal?` | def | 9 (hl 9) | I |  | keep· | no case study or library reaches it |
| 237 | `HeapLangTactics.valueHead?` | def | 14 (hl 14) | I |  | keep· | no case study or library reaches it |
| 262 | `HeapLangTactics.wpFinish` | def | 8 (hl 8) | I |  | keep· | no case study or library reaches it |
| 275 | `HeapLangTactics.tacticWp_expr_simp` | def | 0 |  |  | keep· |  |
| 282 | `HeapLangTactics.tacticWp_finish` | def | 0 |  |  | keep· |  |
| 288 | `HeapLangTactics.tacticWp_value` | def | 0 |  |  | keep· |  |
| 302 | `HeapLangTactics.notValue?` | def | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 307 | `HeapLangTactics.wpBind` | def | 3 (hl 3) | I |  | keep· | no case study or library reaches it |
| 337 | `HeapLangTactics.tacticWp_bind___` | def | 0 |  |  | keep· |  |
| 347 | `HeapLangTactics.headRedex?` | def | 1 (hl 1) | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 355 | `HeapLangTactics.headRedex?.extend` | opaque | 1 (hl 1) | I | D | keep· | no case study or library reaches it |
| 361 | `HeapLangTactics.tacticWp_bind` | def | 0 |  |  | keep· |  |
| 371 | `HeapLangTactics.PureStep` | abbrev | 6 (hl 6) | I |  | keep· | no case study or library reaches it |
| 376 | `HeapLangTactics.findAnyPureExec` | def | 3 (hl 3) | I |  | keep· | no case study or library reaches it |
| 384 | `HeapLangTactics.wpPureStep` | def | 3 (hl 3) | I |  | keep· | no case study or library reaches it |
| 409 | `HeapLangTactics.wpPure` | def | 2 (hl 2) | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 414 | `HeapLangTactics.«tacticWp_pure+!failOnUnsolved___»` | def | 0 |  |  | keep· |  |
| 424 | `HeapLangTactics.tacticWp_pure` | def | 0 |  |  | keep· |  |
| 427 | `HeapLangTactics.«tacticWp_pure+!failOnUnsolved»` | def | 0 |  |  | keep· |  |
| 432 | `HeapLangTactics.tacticWp_pures` | def | 0 |  |  | keep· |  |
| 437 | `HeapLangTactics.recStep` | def | 2 (hl 2) | I |  | keep· | no case study or library reaches it |
| 447 | `HeapLangTactics.tacticWp_rec` | def | 0 |  |  | keep· |  |
| 453 | `HeapLangTactics.pureStep` | def | 1 (hl 1) | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 469 | `HeapLangTactics.tacticPure_step` | def | 0 |  |  | keep· |  |
| 485 | `HeapLangTactics.tacticWp_if` | def | 0 |  |  | keep· |  |
| 487 | `HeapLangTactics.tacticWp_if_true` | def | 0 |  |  | keep· |  |
| 489 | `HeapLangTactics.tacticWp_if_false` | def | 0 |  |  | keep· |  |
| 491 | `HeapLangTactics.tacticWp_unop` | def | 0 |  |  | keep· |  |
| 493 | `HeapLangTactics.tacticWp_binop` | def | 0 |  |  | keep· |  |
| 495 | `HeapLangTactics.tacticWp_op` | def | 0 |  |  | keep· |  |
| 497 | `HeapLangTactics.tacticWp_lam` | def | 0 |  |  | keep· |  |
| 499 | `HeapLangTactics.tacticWp_let` | def | 0 |  |  | keep· |  |
| 501 | `HeapLangTactics.tacticWp_seq` | def | 0 |  |  | keep· |  |
| 503 | `HeapLangTactics.tacticWp_proj` | def | 0 |  |  | keep· |  |
| 505 | `HeapLangTactics.tacticWp_case` | def | 0 |  |  | keep· |  |
| 507 | `HeapLangTactics.tacticWp_inj` | def | 0 |  |  | keep· |  |
| 509 | `HeapLangTactics.tacticWp_pair` | def | 0 |  |  | keep· |  |
| 511 | `HeapLangTactics.tacticWp_closure` | def | 0 |  |  | keep· |  |
| 513 | `HeapLangTactics.tacticWp_match` | def | 0 |  |  | keep· |  |
| 517 | `HeapLangTactics.SideConditions` | structure | 4 (hl 4) | I |  | keep· | no case study or library reaches it |
| 527 | `HeapLangTactics.SideConditions.close` | def | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 550 | `HeapLangTactics.instInputsKnown` | def | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 558 | `HeapLangTactics.synthKnownInsts` | def | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 567 | `HeapLangTactics.ruleConclusion` | opaque | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 578 | `HeapLangTactics.unifyKnowledge` | def | 2 (hl 2) | I |  | keep· | no case study or library reaches it |
| 590 | `HeapLangTactics.assertRule` | def | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 638 | `HeapLangTactics.applyAtHyps` | def | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 664 | `HeapLangTactics.trivialProof?` | def | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 678 | `HeapLangTactics.closeTrivialGoals` | def | 2 (hl 2) | I |  | keep· | no case study or library reaches it |
| 690 | `HeapLangTactics.wpPuresUntil` | opaque | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 710 | `HeapLangTactics.wpApplyCore` | def | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 737 | `HeapLangTactics.wpApplyRaw` | def | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 748 | `HeapLangTactics.wpApplyTactic` | def | 2 (hl 2) | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 758 | `HeapLangTactics.wpApply` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 766 | `HeapLangTactics.wpSmartApply` | def | 0 | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 775 | `HeapLangTactics.«tacticWp_fork$$___»` | def | 0 |  |  | keep· |  |
| 787 | `HeapLangTactics.runTacticHeap` | def | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 803 | `HeapLangTactics.findRedex` | def | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 812 | `HeapLangTactics.expLoc?` | def | 6 (hl 6) | I |  | keep· | no case study or library reaches it |
| 818 | `HeapLangTactics.PointsTo` | structure | 9 (hl 9) | I |  | keep· | no case study or library reaches it |
| 835 | `HeapLangTactics.fracOfPointsTo?` | def | 2 (hl 2) | I |  | keep· | no case study or library reaches it |
| 843 | `HeapLangTactics.isPointsTo` | def | 2 (hl 2) | I |  | keep· | no case study or library reaches it |
| 848 | `HeapLangTactics.pointsToOf?` | def | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 858 | `HeapLangTactics.takePointsTo` | def | 6 (hl 6) | I |  | keep· | no case study or library reaches it |
| 872 | `HeapLangTactics.findPointsTo` | def | 2 (hl 2) | I |  | keep· | no case study or library reaches it |
| 883 | `HeapLangTactics.heapCont` | def | 7 (hl 7) | I |  | keep· | no case study or library reaches it |
| 899 | `HeapLangTactics.readCont` | def | 2 (hl 2) | I |  | keep· | no case study or library reaches it |
| 907 | `HeapLangTactics.heapStep` | def | 9 (hl 9) | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 914 | `HeapLangTactics.tacticWp_load` | def | 0 |  |  | keep· |  |
| 939 | `HeapLangTactics.tacticWp_store` | def | 0 |  |  | keep· |  |
| 969 | `HeapLangTactics.tacticWp_xchg` | def | 0 |  |  | keep· |  |
| 998 | `HeapLangTactics.tacticWp_faa` | def | 0 |  |  | keep· |  |
| 1029 | `HeapLangTactics.tacticWp_free` | def | 0 |  |  | keep· |  |
| 1055 | `HeapLangTactics.cmpXchgRedex` | def | 3 (hl 3) | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 1063 | `HeapLangTactics.cmpXchgStep` | def | 3 (hl 3) | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 1113 | `HeapLangTactics.tacticWp_cmpxchg_suc` | def | 0 |  |  | keep· |  |
| 1118 | `HeapLangTactics.tacticWp_cmpxchg_fail` | def | 0 |  |  | keep· |  |
| 1123 | `HeapLangTactics.tacticWp_cmpxchgWith______` | def | 0 |  |  | keep· |  |
| 1158 | `HeapLangTactics.positiveCount` | def | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 1170 | `HeapLangTactics.allocNStep` | def | 1 (hl 1) | – |  | keep | a metaprogram: its use leaves no kernel reference (chapters 4 and 5) |
| 1202 | `HeapLangTactics.tacticWp_alloc___With___` | def | 0 |  |  | keep· |  |
| 1238 | `HeapLangTactics.tacticWp_alloc___` | def | 0 |  |  | keep· |  |

## `HeapLang/Total.lean` — 167 lines, 23 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 31 | `twp_alloc` | theorem | 3 (hl 1, tests 2) | C | D | keep· |  |
| 36 | `twp_load` | theorem | 14 (hllib 1, examples 2, tests 11) | C | D | keep· |  |
| 41 | `twp_store` | theorem | 9 (hllib 1, examples 1, tests 7) | C |  | keep· |  |
| 46 | `twp_free` | theorem | 1 (tests 1) | T |  | keep | one of three statements of a law (`wpPre_fold_X`, `gwp_X`, `twp_X`): generate them (H2) |
| 51 | `twp_xchg` | theorem | 1 (tests 1) | T |  | keep | one of three statements of a law (`wpPre_fold_X`, `gwp_X`, `twp_X`): generate them (H2) |
| 56 | `twp_faa` | theorem | 1 (tests 1) | T |  | keep | one of three statements of a law (`wpPre_fold_X`, `gwp_X`, `twp_X`): generate them (H2) |
| 61 | `twp_cmpXchg_fail` | theorem | 2 (hl 1, tests 1) | I |  | keep· | no case study or library reaches it |
| 66 | `twp_cmpXchg_suc` | theorem | 2 (hl 1, tests 1) | I |  | keep· | no case study or library reaches it |
| 71 | `twp_fork` | theorem | 1 (tests 1) | T |  | keep | one of three statements of a law (`wpPre_fold_X`, `gwp_X`, `twp_X`): generate them (H2) |
| 83 | `twp_allocN` | theorem | 2 (hl 2) | I | D | keep· | no case study or library reaches it |
| 88 | `twp_load_offset` | theorem | 2 (hl 1, tests 1) | I |  | keep· | no case study or library reaches it |
| 92 | `twp_store_offset` | theorem | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 97 | `twp_xchg_offset` | theorem | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 101 | `twp_faa_offset` | theorem | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 106 | `twp_cmpXchg_fail_offset` | theorem | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 112 | `twp_cmpXchg_suc_offset` | theorem | 1 (hl 1) | I |  | keep· | no case study or library reaches it |
| 123 | `twp_allocN_vec` | theorem | 0 | – |  | keep | one of three statements of a law (`wpPre_fold_X`, `gwp_X`, `twp_X`): generate them (H2) |
| 128 | `twp_load_offset_vec` | theorem | 5 (hl 5) | I |  | keep· | no case study or library reaches it |
| 133 | `twp_store_offset_vec` | theorem | 0 | – |  | keep | one of three statements of a law (`wpPre_fold_X`, `gwp_X`, `twp_X`): generate them (H2) |
| 139 | `twp_xchg_offset_vec` | theorem | 0 | – |  | keep | one of three statements of a law (`wpPre_fold_X`, `gwp_X`, `twp_X`): generate them (H2) |
| 145 | `twp_faa_offset_vec` | theorem | 0 | – |  | keep | one of three statements of a law (`wpPre_fold_X`, `gwp_X`, `twp_X`): generate them (H2) |
| 151 | `twp_cmpXchg_fail_offset_vec` | theorem | 0 | – |  | keep | one of three statements of a law (`wpPre_fold_X`, `gwp_X`, `twp_X`): generate them (H2) |
| 156 | `twp_cmpXchg_suc_offset_vec` | theorem | 0 | – |  | keep | one of three statements of a law (`wpPre_fold_X`, `gwp_X`, `twp_X`): generate them (H2) |

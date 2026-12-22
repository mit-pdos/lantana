# Declarations: `Limits/`

Columns: **Users** = declarations that mention it, by part (kernel level, `example`s included). **Reach**: `C` in the closure of the case studies and libraries (`Examples/`, `HeapLang/Lib/`); `I` only in the closure of the interface (`HeapLang/Sig/`, `HeapLang/`, `ProofMode/`); `E` only of `Lib/` or `Extensions/`; `L` only of `Limits/`; `T` only of `Tests/`; `–` of nothing. **D** = cited in a document. **Verdict**: `keep`, `move`, `merge`, `drop`, `rename`, `test` (keep, but nothing exercises it), `decide` (depends on a finding of the report); a trailing `·` marks a verdict that is the default for the row's Reach and not a rule that names the declaration.


## `Limits/Model/Diagonal.lean` — 49 lines, 3 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 22 | `Limits.Model.Diagonal.diagonal` | def | 2 (limits 2) | D | keep· |  |
| 27 | `Limits.Model.Diagonal.ne_diagonal` | theorem | 1 (limits 1) | D | keep· |  |
| 41 | `Limits.Model.Diagonal.not_fits_diagonal` | theorem | 0 | D | keep· |  |

## `Limits/Model/FloorHandle.lean` — 44 lines, 2 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 25 | `Limits.Model.FloorHandle.floor_of_entails_exists_tag` | theorem | 1 (limits 1) |  | keep· |  |
| 33 | `Limits.Model.FloorHandle.floor_invAt` | theorem | 1 (tests 1) | D | keep· |  |

## `Limits/Model/NegativeFixpoint.lean` — 39 lines, 2 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 21 | `Limits.Model.NegativeFixpoint.curry` | theorem | 1 (limits 1) |  | move | holds in any consistent affine BI: propose upstream (E12, C8) |
| 31 | `Limits.Model.NegativeFixpoint.no_negative_fixpoint` | theorem | 0 | D | move | holds in any consistent affine BI: propose upstream (E12, C8) |

## `Limits/Model/NoRewriteUnderHandle.lean` — 88 lines, 6 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 31 | `Limits.Model.NoRewriteUnderHandle.equal_reading_distinct_tags` | theorem | 0 | D | keep· |  |
| 53 | `Limits.Model.NoRewriteUnderHandle.wandCode` | def | 4 (limits 4) |  | keep· |  |
| 58 | `Limits.Model.NoRewriteUnderHandle.eval_wandCode` | theorem | 1 (limits 1) |  | keep· |  |
| 63 | `Limits.Model.NoRewriteUnderHandle.eval_wandCode_ne` | theorem | 0 |  | keep· |  |
| 72 | `Limits.Model.NoRewriteUnderHandle.wandCode_handle_alloc` | theorem | 0 |  | keep· |  |
| 79 | `Limits.Model.NoRewriteUnderHandle.eval_inv_wandCode` | theorem | 0 | D | keep· |  |

## `Limits/Model/UpdateLimit.lean` — 94 lines, 8 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 28 | `Limits.Model.UpdateLimit.falseCode` | abbrev | 4 (tests 2, limits 2) |  | keep· |  |
| 31 | `Limits.Model.UpdateLimit.not_storedUpdate_elim_generated` | theorem | 2 (tests 1, limits 1) | D | keep· |  |
| 40 | `Limits.Model.UpdateLimit.up` | def | 5 (limits 5) |  | keep· |  |
| 44 | `Limits.Model.UpdateLimit.down` | def | 2 (limits 2) |  | keep· |  |
| 49 | `Limits.Model.UpdateLimit.ownE_known_up` | theorem | 2 (limits 2) |  | keep· |  |
| 53 | `Limits.Model.UpdateLimit.known_down` | theorem | 1 (limits 1) |  | keep· |  |
| 58 | `Limits.Model.UpdateLimit.known_down_run` | theorem | 1 (limits 1) | D | keep· |  |
| 77 | `Limits.Model.UpdateLimit.outside` | abbrev | 2 (limits 2) |  | keep· |  |

## `Limits/Model/WorldUpdate.lean` — 103 lines, 12 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 26 | `Limits.Model.WorldUpdate.worldUpd` | def | 5 (limits 5) |  | keep· |  |
| 30 | `Limits.Model.WorldUpdate.ownPending` | def | 7 (limits 7) |  | keep· |  |
| 33 | `Limits.Model.WorldUpdate.ownShot` | def | 8 (limits 8) |  | keep· |  |
| 36 | `Limits.Model.WorldUpdate.ownPending_holds_iff` | theorem | 2 (limits 2) |  | keep· |  |
| 39 | `Limits.Model.WorldUpdate.ownShot_holds_iff` | theorem | 2 (limits 2) |  | keep· |  |
| 42 | `Limits.Model.WorldUpdate.ownM_pending_shot` | theorem | 0 |  | keep· |  |
| 46 | `Limits.Model.WorldUpdate.ownPending_sep_ownShot` | theorem | 1 (limits 1) |  | keep· |  |
| 51 | `Limits.Model.WorldUpdate.not_valid_worldUpd_ownPending` | theorem | 1 (limits 1) |  | keep· |  |
| 60 | `Limits.Model.WorldUpdate.valid_worldUpd_ownPending_or_ownShot` | theorem | 2 (limits 2) |  | keep· |  |
| 76 | `Limits.Model.WorldUpdate.not_valid_worldUpd_True` | theorem | 1 (limits 1) |  | keep· |  |
| 90 | `Limits.Model.WorldUpdate.not_monotone_worldUpd` | theorem | 0 | D | keep· |  |
| 95 | `Limits.Model.WorldUpdate.not_antitone_worldUpd` | theorem | 0 | D | keep· |  |

## `Limits/ProgramLogic/LinkingLimit.lean` — 110 lines, 8 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 24 | `Limits.ProgramLogic.LinkingLimit.WProp` | abbrev | 5 (limits 5) |  | keep· |  |
| 27 | `Limits.ProgramLogic.LinkingLimit.call` | abbrev | 3 (limits 3) | D | keep· |  |
| 30 | `Limits.ProgramLogic.LinkingLimit.family` | abbrev | 5 (limits 5) | D | keep· |  |
| 39 | `Limits.ProgramLogic.LinkingLimit.known` | abbrev | 4 (limits 4) | D | keep· |  |
| 42 | `Limits.ProgramLogic.LinkingLimit.known_call` | theorem | 1 (limits 1) |  | keep· |  |
| 53 | `Limits.ProgramLogic.LinkingLimit.not_known_unit` | theorem | 1 (limits 1) |  | keep· |  |
| 59 | `Limits.ProgramLogic.LinkingLimit.licence_closed` | theorem | 0 | D | keep· |  |
| 65 | `Limits.ProgramLogic.LinkingLimit.not_licence_le` | theorem | 0 | D | keep· |  |

## `Limits/ProgramLogic/NoSameRankImport.lean` — 83 lines, 6 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 28 | `Limits.ProgramLogic.NoSameRankImport.falseClaim` | abbrev | 4 (limits 4) |  | keep· |  |
| 31 | `Limits.ProgramLogic.NoSameRankImport.boxCode` | abbrev | 2 (limits 2) |  | keep· |  |
| 35 | `Limits.ProgramLogic.NoSameRankImport.not_pwp_false` | theorem | 2 (limits 2) |  | keep· |  |
| 39 | `Limits.ProgramLogic.NoSameRankImport.dec_boxCode` | theorem | 1 (limits 1) |  | keep· |  |
| 45 | `Limits.ProgramLogic.NoSameRankImport.not_decAgree_top` | theorem | 0 | D | keep· |  |
| 55 | `Limits.ProgramLogic.NoSameRankImport.not_fupdLe_top` | theorem | 0 | D | keep· |  |

## `Limits/ProgramLogic/PlainNotKnown.lean` — 172 lines, 22 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 29 | `Limits.ProgramLogic.PlainNotKnown.generated_top` | theorem | 1 (limits 1) | D | keep· |  |
| 32 | `Limits.ProgramLogic.PlainNotKnown.hole` | abbrev | 5 (limits 5) |  | keep· |  |
| 36 | `Limits.ProgramLogic.PlainNotKnown.cellClaim` | abbrev | 7 (limits 7) |  | keep· |  |
| 40 | `Limits.ProgramLogic.PlainNotKnown.cellInv` | abbrev | 6 (limits 6) |  | keep· |  |
| 43 | `Limits.ProgramLogic.PlainNotKnown.loadClaim` | abbrev | 7 (limits 7) |  | keep· |  |
| 48 | `Limits.ProgramLogic.PlainNotKnown.cellClaim_post` | theorem | 0 |  | keep· |  |
| 52 | `Limits.ProgramLogic.PlainNotKnown.cellClaim_known` | theorem | 2 (limits 2) |  | keep· |  |
| 56 | `Limits.ProgramLogic.PlainNotKnown.cellClaim_run` | theorem | 1 (limits 1) |  | keep· |  |
| 61 | `Limits.ProgramLogic.PlainNotKnown.cellInv_alloc` | theorem | 0 |  | keep· |  |
| 65 | `Limits.ProgramLogic.PlainNotKnown.plain_of_cellInv` | theorem | 2 (limits 2) |  | keep· |  |
| 79 | `Limits.ProgramLogic.PlainNotKnown.cellInv_alloc_top` | theorem | 1 (limits 1) |  | keep· |  |
| 82 | `Limits.ProgramLogic.PlainNotKnown.load_stuck` | theorem | 2 (limits 2) |  | keep· |  |
| 94 | `Limits.ProgramLogic.PlainNotKnown.not_known_of_cellInv` | theorem | 2 (limits 2) |  | keep· |  |
| 118 | `Limits.ProgramLogic.PlainNotKnown.not_known_of_plain` | theorem | 1 (limits 1) | D | keep· |  |
| 121 | `Limits.ProgramLogic.PlainNotKnown.known_of_cell` | theorem | 1 (limits 1) |  | keep· |  |
| 129 | `Limits.ProgramLogic.PlainNotKnown.cellState` | def | 3 (limits 3) |  | keep· |  |
| 132 | `Limits.ProgramLogic.PlainNotKnown.get?_cellState` | theorem | 2 (limits 2) |  | keep· |  |
| 136 | `Limits.ProgramLogic.PlainNotKnown.known_inhabited` | theorem | 0 |  | keep· |  |
| 144 | `Limits.ProgramLogic.PlainNotKnown.not_negative_elim_plain` | theorem | 0 | D | keep· |  |
| 151 | `Limits.ProgramLogic.PlainNotKnown.skipClaim` | abbrev | 2 (limits 2) |  | keep· |  |
| 154 | `Limits.ProgramLogic.PlainNotKnown.skip_known` | theorem | 1 (limits 1) |  | keep· |  |
| 159 | `Limits.ProgramLogic.PlainNotKnown.not_known_wand_of_plain_wand` | theorem | 0 | D | keep· |  |

## `Limits/ProgramLogic/PlainNotKnownTask.lean` — 202 lines, 23 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 37 | `Limits.ProgramLogic.PlainNotKnownTask.plain_of_inv` | theorem | 3 (limits 3) |  | keep· |  |
| 49 | `Limits.ProgramLogic.PlainNotKnownTask.free_of_inv` | theorem | 2 (limits 2) |  | keep· |  |
| 63 | `Limits.ProgramLogic.PlainNotKnownTask.plain_entails_iff` | theorem | 2 (limits 2) | D | keep· |  |
| 77 | `Limits.ProgramLogic.PlainNotKnownTask.boxCode` | abbrev | 7 (limits 7) |  | keep· |  |
| 81 | `Limits.ProgramLogic.PlainNotKnownTask.boxInv` | abbrev | 5 (limits 5) |  | keep· |  |
| 84 | `Limits.ProgramLogic.PlainNotKnownTask.task_entails_iff` | theorem | 0 |  | keep· |  |
| 89 | `Limits.ProgramLogic.PlainNotKnownTask.known_of_boxInv_fupd` | theorem | 0 |  | keep· |  |
| 102 | `Limits.ProgramLogic.PlainNotKnownTask.reader` | abbrev | 5 (limits 5) |  | keep· |  |
| 105 | `Limits.ProgramLogic.PlainNotKnownTask.readTask` | abbrev | 11 (limits 11) |  | keep· |  |
| 108 | `Limits.ProgramLogic.PlainNotKnownTask.readCall` | abbrev | 2 (limits 2) |  | keep· |  |
| 111 | `Limits.ProgramLogic.PlainNotKnownTask.readCall_pure_step` | theorem | 2 (limits 2) |  | keep· |  |
| 114 | `Limits.ProgramLogic.PlainNotKnownTask.not_plain_of_emp` | theorem | 2 (limits 2) |  | keep· |  |
| 126 | `Limits.ProgramLogic.PlainNotKnownTask.not_plain_entails` | theorem | 3 (limits 3) |  | keep· |  |
| 131 | `Limits.ProgramLogic.PlainNotKnownTask.plain_of_boxInv` | theorem | 0 |  | keep· |  |
| 135 | `Limits.ProgramLogic.PlainNotKnownTask.not_known_of_boxInv` | theorem | 0 |  | keep· |  |
| 140 | `Limits.ProgramLogic.PlainNotKnownTask.not_known_of_plain` | theorem | 1 (limits 1) | D | keep· |  |
| 143 | `Limits.ProgramLogic.PlainNotKnownTask.not_negative_elim_plain` | theorem | 0 | D | keep· |  |
| 150 | `Limits.ProgramLogic.PlainNotKnownTask.cellCode` | abbrev | 2 (limits 2) |  | keep· |  |
| 153 | `Limits.ProgramLogic.PlainNotKnownTask.readTask_known` | theorem | 1 (limits 1) | D | keep· |  |
| 166 | `Limits.ProgramLogic.PlainNotKnownTask.boxInv_alloc` | theorem | 1 (limits 1) |  | keep· |  |
| 174 | `Limits.ProgramLogic.PlainNotKnownTask.boxInv_inhabited` | theorem | 0 |  | keep· |  |
| 184 | `Limits.ProgramLogic.PlainNotKnownTask.ne_plain` | theorem | 0 | D | keep· |  |
| 189 | `Limits.ProgramLogic.PlainNotKnownTask.ne_valid` | theorem | 0 | D | keep | the validity of the calls has no fixed point: a headline of the theory (E11) |

## `Limits/ProgramLogic/UnguardedImport.lean` — 102 lines, 6 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 32 | `Limits.ProgramLogic.UnguardedImport.callbackSpec` | abbrev | 1 (limits 1) | D | keep· |  |
| 38 | `Limits.ProgramLogic.UnguardedImport.calls` | abbrev | 2 (limits 2) | D | keep· |  |
| 49 | `Limits.ProgramLogic.UnguardedImport.Unguarded` | def | 2 (limits 2) |  | keep· |  |
| 57 | `Limits.ProgramLogic.UnguardedImport.known_of_unguarded` | theorem | 1 (limits 1) | D | keep· |  |
| 77 | `Limits.ProgramLogic.UnguardedImport.call_stuck` | theorem | 1 (limits 1) |  | keep· |  |
| 86 | `Limits.ProgramLogic.UnguardedImport.not_unguarded` | theorem | 0 | D | keep· |  |

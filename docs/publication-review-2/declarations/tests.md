# Declarations: `Tests/`

Columns: **Users** = declarations that mention it, by part (kernel level, `example`s included). **Reach**: `C` in the closure of the case studies and libraries (`Examples/`, `HeapLang/Lib/`); `I` only in the closure of the interface (`HeapLang/Sig/`, `HeapLang/`, `ProofMode/`); `E` only of `Lib/` or `Extensions/`; `L` only of `Limits/`; `T` only of `Tests/`; `–` of nothing. **D** = cited in a document. **Verdict**: `keep`, `move`, `merge`, `drop`, `rename`, `test` (keep, but nothing exercises it), `decide` (depends on a finding of the report); a trailing `·` marks a verdict that is the default for the row's Reach and not a rule that names the declaration.


## `Tests/HeapLang/ProofMode.lean` — 854 lines, 17 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 28 | `Tests.HeapLang.ProofMode.succ` | def | 2 (tests 2) | D | keep· |  |
| 374 | `Tests.HeapLang.ProofMode.incr` | def | 9 (tests 9) |  | keep· |  |
| 377 | `Tests.HeapLang.ProofMode.incr_spec` | theorem | 3 (tests 3) |  | keep· |  |
| 440 | `Tests.HeapLang.ProofMode.add` | def | 1 (tests 1) |  | keep· |  |
| 450 | `Tests.HeapLang.ProofMode.incr_twp` | theorem | 2 (tests 2) |  | keep· |  |
| 486 | `Tests.HeapLang.ProofMode.incr_pwp` | theorem | 2 (tests 2) |  | keep· |  |
| 508 | `Tests.HeapLang.ProofMode.masked_spec` | theorem | 2 (tests 2) |  | keep· |  |
| 530 | `Tests.HeapLang.ProofMode.split_spec` | theorem | 1 (tests 1) |  | keep· |  |
| 547 | `Tests.HeapLang.ProofMode.gwp_mask_mono_pure` | theorem | 2 (tests 2) |  | keep· |  |
| 579 | `Tests.HeapLang.ProofMode.exchange_spec` | theorem | 2 (tests 2) |  | keep· |  |
| 620 | `Tests.HeapLang.ProofMode.true_spec` | theorem | 1 (tests 1) |  | merge | three tests of one thing (a triple with the precondition `True`) (E19) |
| 637 | `Tests.HeapLang.ProofMode.emp_spec` | theorem | 1 (tests 1) |  | merge | three tests of one thing (a triple with the precondition `True`) (E19) |
| 654 | `Tests.HeapLang.ProofMode.trueByDef` | abbrev | 2 (tests 2) |  | merge | three tests of one thing (a triple with the precondition `True`) (E19) |
| 657 | `Tests.HeapLang.ProofMode.trueByDef_spec` | theorem | 1 (tests 1) |  | merge | three tests of one thing (a triple with the precondition `True`) (E19) |
| 677 | `Tests.HeapLang.ProofMode.gwp_pure_step_reduct` | theorem | 2 (tests 2) |  | keep· |  |
| 699 | `Tests.HeapLang.ProofMode.count` | def | 4 (tests 4) |  | keep· |  |
| 808 | `Tests.HeapLang.ProofMode.cellN` | abbrev | 1 (tests 1) |  | keep· |  |

## `Tests/Interface/Adequacy.lean` — 95 lines, 11 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 25 | `Tests.Interface.Adequacy.load` | def | 4 (tests 4) |  | keep· |  |
| 28 | `Tests.Interface.Adequacy.load_wpAt` | theorem | 1 (tests 1) |  | keep· |  |
| 35 | `Tests.Interface.Adequacy.load_twpAt` | theorem | 1 (tests 1) |  | keep· |  |
| 42 | `Tests.Interface.Adequacy.initial_pointsTo` | theorem | 3 (tests 3) |  | move | what a user of `Sig.wp_adequacy_pointsTo` needs: beside the statement, for a list of locations (E18) |
| 52 | `Tests.Interface.Adequacy.initial_nodup` | theorem | 3 (tests 3) |  | move | what a user of `Sig.wp_adequacy_pointsTo` needs: beside the statement, for a list of locations (E18) |
| 54 | `Tests.Interface.Adequacy.initial_allocated` | theorem | 3 (tests 3) |  | move | what a user of `Sig.wp_adequacy_pointsTo` needs: beside the statement, for a list of locations (E18) |
| 58 | `Tests.Interface.Adequacy.load_adequate` | theorem | 0 | D | keep· |  |
| 63 | `Tests.Interface.Adequacy.load_terminates` | theorem | 0 | D | keep· |  |
| 68 | `Tests.Interface.Adequacy.countdown_terminatesAt` | theorem | 0 | D | keep· |  |
| 80 | `Tests.Interface.Adequacy.allocLoad` | def | 1 (tests 1) |  | keep· |  |
| 83 | `Tests.Interface.Adequacy.allocLoad_terminatesAt` | theorem | 0 |  | keep· |  |

## `Tests/Interface/ClaimFamily.lean` — 67 lines, 5 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 22 | `Tests.Interface.ClaimFamily.member` | def | 4 (tests 4) |  | keep· |  |
| 27 | `Tests.Interface.ClaimFamily.memberBody` | def | 2 (tests 2) |  | keep· |  |
| 34 | `Tests.Interface.ClaimFamily.member_beta` | theorem | 1 (tests 1) |  | keep· |  |
| 37 | `Tests.Interface.ClaimFamily.pairArg` | abbrev | 1 (tests 1) |  | keep· |  |
| 43 | `Tests.Interface.ClaimFamily.member_known` | theorem | 0 | D | keep· |  |

## `Tests/Interface/Codes.lean` — 1086 lines, 20 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 238 | `Tests.Interface.Codes.pointsToZero` | abbrev | 18 (tests 18) |  | keep· |  |
| 260 | `Tests.Interface.Codes.isLock` | def | 4 (tests 4) | D | drop | a second definition of the handle of `HeapLang/Lib/SpinLock.lean` (E19); used only by 4 `example`s of `Tests/Interface/Codes.lean` |
| 585 | `Tests.Interface.Codes.again` | abbrev | 0 |  | merge | fixtures of 48 pins of one mechanism: six cases do (E19) |
| 588 | `Tests.Interface.Codes.nativeCode` | abbrev | 0 |  | merge | fixtures of 48 pins of one mechanism: six cases do (E19) |
| 591 | `Tests.Interface.Codes.pureCode` | abbrev | 0 |  | merge | fixtures of 48 pins of one mechanism: six cases do (E19) |
| 594 | `Tests.Interface.Codes.claimCode` | abbrev | 0 |  | merge | fixtures of 48 pins of one mechanism: six cases do (E19) |
| 597 | `Tests.Interface.Codes.invCode` | abbrev | 0 |  | merge | fixtures of 48 pins of one mechanism: six cases do (E19) |
| 600 | `Tests.Interface.Codes.sepCode` | abbrev | 0 | D | merge | fixtures of 48 pins of one mechanism: six cases do (E19) |
| 603 | `Tests.Interface.Codes.wandCode` | abbrev | 0 |  | merge | fixtures of 48 pins of one mechanism: six cases do (E19) |
| 606 | `Tests.Interface.Codes.orCode` | abbrev | 0 |  | merge | fixtures of 48 pins of one mechanism: six cases do (E19) |
| 609 | `Tests.Interface.Codes.boxCode` | abbrev | 0 |  | merge | fixtures of 48 pins of one mechanism: six cases do (E19) |
| 612 | `Tests.Interface.Codes.existsCode` | abbrev | 0 |  | merge | fixtures of 48 pins of one mechanism: six cases do (E19) |
| 616 | `Tests.Interface.Codes.forallCode` | abbrev | 0 |  | merge | fixtures of 48 pins of one mechanism: six cases do (E19) |
| 620 | `Tests.Interface.Codes.existsTyCode` | abbrev | 0 |  | merge | fixtures of 48 pins of one mechanism: six cases do (E19) |
| 624 | `Tests.Interface.Codes.forallTyCode` | abbrev | 0 |  | merge | fixtures of 48 pins of one mechanism: six cases do (E19) |
| 628 | `Tests.Interface.Codes.listCode` | abbrev | 0 |  | merge | fixtures of 48 pins of one mechanism: six cases do (E19) |
| 631 | `Tests.Interface.Codes.iteCode` | abbrev | 0 |  | merge | fixtures of 48 pins of one mechanism: six cases do (E19) |
| 635 | `Tests.Interface.Codes.diteCode` | abbrev | 0 |  | merge | fixtures of 48 pins of one mechanism: six cases do (E19) |
| 639 | `Tests.Interface.Codes.counterCode` | abbrev | 1 (tests 1) | D | keep· |  |
| 643 | `Tests.Interface.Codes.boundCode` | abbrev | 0 |  | keep· |  |

## `Tests/Interface/Extended.lean` — 195 lines, 13 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 51 | `Tests.Interface.Extended.mailSig` | abbrev | 11 (tests 11) | D | keep· |  |
| 74 | `Tests.Interface.Extended.varClient_adequate` | theorem | 0 | D | keep· |  |
| 84 | `Tests.Interface.Extended.factSig` | abbrev | 3 (tests 3) | D | keep· |  |
| 96 | `Tests.Interface.Extended.factClaim` | abbrev | 4 (tests 4) |  | decide | the rules of an ask of the user, stated with `Claim.inject` and `S.theory.known_inject_*`: the interface has no word for the claim of an ask (E18) |
| 99 | `Tests.Interface.Extended.known_fact` | theorem | 1 (tests 1) |  | decide | the rules of an ask of the user, stated with `Claim.inject` and `S.theory.known_inject_*`: the interface has no word for the claim of an ask (E18) |
| 102 | `Tests.Interface.Extended.fact_of_known` | theorem | 1 (tests 1) |  | decide | the rules of an ask of the user, stated with `Claim.inject` and `S.theory.known_inject_*`: the interface has no word for the claim of an ask (E18) |
| 105 | `Tests.Interface.Extended.evenN` | abbrev | 1 (tests 1) |  | keep· |  |
| 108 | `Tests.Interface.Extended.evenCell` | abbrev | 1 (tests 1) |  | decide | written with raw constructors and a universe; `code(…)` gives the same term by `rfl` (E18, check C20) |
| 113 | `Tests.Interface.Extended.evenClient` | def | 2 (tests 2) |  | keep· |  |
| 116 | `Tests.Interface.Extended.evenClient_wp` | theorem | 1 (tests 1) |  | keep· |  |
| 148 | `Tests.Interface.Extended.evenClient_adequate` | theorem | 0 | D | keep· |  |
| 159 | `Tests.Interface.Extended.omegaSig` | abbrev | 2 (tests 2) | D | keep· |  |
| 164 | `Tests.Interface.Extended.varClient_omega_wp` | theorem | 0 |  | decide | the docstring and the guide say this client is closed; the closing is one line and is not there (E18, check C20) |

## `Tests/Interface/Iterate.lean` — 66 lines, 2 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 25 | `Tests.Interface.Iterate.iter` | def | 1 (tests 1) |  | keep· |  |
| 28 | `Tests.Interface.Iterate.iter_spec` | theorem | 0 | D | keep· |  |

## `Tests/Interface/Linking.lean` — 82 lines, 4 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 27 | `Tests.Interface.Linking.incrSpec` | abbrev | 3 (tests 3) |  | decide | the only worked case of linking, in the words of the model (`S.level.gwpAt`, `CallSpec.*`); the model's test again at the base of a signature (E18) |
| 31 | `Tests.Interface.Linking.twice_wp` | theorem | 1 (tests 1) | D | decide | the only worked case of linking, in the words of the model (`S.level.gwpAt`, `CallSpec.*`); the model's test again at the base of a signature (E18) |
| 57 | `Tests.Interface.Linking.client_wp` | theorem | 1 (tests 1) | D | decide | the only worked case of linking, in the words of the model (`S.level.gwpAt`, `CallSpec.*`); the model's test again at the base of a signature (E18) |
| 73 | `Tests.Interface.Linking.client_closed` | theorem | 0 | D | decide | the only worked case of linking, in the words of the model (`S.level.gwpAt`, `CallSpec.*`); the model's test again at the base of a signature (E18) |

## `Tests/Interface/Lock.lean` — 46 lines, 2 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 23 | `Tests.Interface.Lock.acquire_spec_wand` | theorem | 0 | D | decide | two weakenings of the lock's rules with no user: into `HeapLang/Lib/Lock.lean` with the equivalence of H19, or remove |
| 33 | `Tests.Interface.Lock.release_spec_wand` | theorem | 0 | D | decide | two weakenings of the lock's rules with no user: into `HeapLang/Lib/Lock.lean` with the equivalence of H19, or remove |

## `Tests/Interface/Par.lean` — 79 lines, 4 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 22 | `Tests.Interface.Par.par` | def | 2 (tests 2) |  | keep· |  |
| 25 | `Tests.Interface.Par.parN` | abbrev | 3 (tests 3) |  | keep· |  |
| 30 | `Tests.Interface.Par.parBody` | abbrev | 3 (tests 3) |  | keep· |  |
| 34 | `Tests.Interface.Par.par_wp` | theorem | 0 | D | keep· |  |

## `Tests/Interface/Saved.lean` — 102 lines, 11 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 27 | `Tests.Interface.Saved.saved_pointsTo` | theorem | 0 | D | keep· |  |
| 31 | `Tests.Interface.Saved.runs` | abbrev | 5 (tests 5) | D | merge | the claim "this closure runs", defined four times (here and in three examples) (E2, E19) |
| 35 | `Tests.Interface.Saved.saved_runs` | theorem | 0 | D | keep· |  |
| 44 | `Tests.Interface.Saved.saved_write` | theorem | 0 | D | keep· |  |
| 55 | `Tests.Interface.Saved.saved_halves` | theorem | 0 | D | keep· |  |
| 64 | `Tests.Interface.Saved.cellN` | abbrev | 4 (tests 4) |  | keep· |  |
| 67 | `Tests.Interface.Saved.storedInv` | abbrev | 3 (tests 3) |  | keep· |  |
| 71 | `Tests.Interface.Saved.storedInv_known` | theorem | 0 |  | keep· |  |
| 74 | `Tests.Interface.Saved.storedInv_run` | theorem | 1 (tests 1) |  | keep· |  |
| 78 | `Tests.Interface.Saved.load_wp` | theorem | 0 |  | keep· |  |
| 90 | `Tests.Interface.Saved.stored_handle` | theorem | 0 |  | keep· |  |

## `Tests/Interface/Total.lean` — 54 lines, 2 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 26 | `Tests.Interface.Total.countdown` | def | 2 (tests 2) |  | move | the guide's example of a total triple: `Examples/` (E18) |
| 30 | `Tests.Interface.Total.countdown_spec` | theorem | 1 (tests 1) | D | move | the guide's example of a total triple: `Examples/` (E18) |

## `Tests/Interface/Var.lean` — 131 lines, 15 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 26 | `Tests.Interface.Var.VarF` | abbrev | 18 (tests 18) | D | move | a library of a ghost variable, the only worked ghost constructor of a user: `Examples/` or `Lib/` (E18) |
| 29 | `Tests.Interface.Var.VarF.instUCMRA` | instance | 7 (tests 7) |  | drop | a workaround that is not needed: the files elaborate without it (E18, check C20); the seven declarations that select it elaborate without it |
| 38 | `Tests.Interface.Var.auth` | def | 7 (tests 7) |  | move | a library of a ghost variable, the only worked ghost constructor of a user: `Examples/` or `Lib/` (E18) |
| 42 | `Tests.Interface.Var.frag` | def | 5 (tests 5) |  | move | a library of a ghost variable, the only worked ghost constructor of a user: `Examples/` or `Lib/` (E18) |
| 46 | `Tests.Interface.Var.auth_hasRank` | instance | 1 (tests 1) |  | move | a library of a ghost variable, the only worked ghost constructor of a user: `Examples/` or `Lib/` (E18) |
| 49 | `Tests.Interface.Var.frag_hasRank` | instance | 0 |  | move | a library of a ghost variable, the only worked ghost constructor of a user: `Examples/` or `Lib/` (E18) |
| 52 | `Tests.Interface.Var.alloc` | theorem | 1 (tests 1) | D | move | a library of a ghost variable, the only worked ghost constructor of a user: `Examples/` or `Lib/` (E18) |
| 57 | `Tests.Interface.Var.agree` | theorem | 1 (tests 1) | D | move | a library of a ghost variable, the only worked ghost constructor of a user: `Examples/` or `Lib/` (E18) |
| 61 | `Tests.Interface.Var.update` | theorem | 1 (tests 1) | D | move | a library of a ghost variable, the only worked ghost constructor of a user: `Examples/` or `Lib/` (E18) |
| 69 | `Tests.Interface.Var.varClient` | def | 4 (tests 4) |  | decide | the client is written in the words of the model (`Carrier`, `lift`, `repr`, `lift_repr`): an example once the interface has the words (E18) |
| 72 | `Tests.Interface.Var.varN` | abbrev | 1 (tests 1) |  | decide | the client is written in the words of the model (`Carrier`, `lift`, `repr`, `lift_repr`): an example once the interface has the words (E18) |
| 77 | `Tests.Interface.Var.varBody` | abbrev | 1 (tests 1) |  | decide | the client is written in the words of the model (`Carrier`, `lift`, `repr`, `lift_repr`): an example once the interface has the words (E18) |
| 81 | `Tests.Interface.Var.cell` | abbrev | 1 (tests 1) |  | decide | the client is written in the words of the model (`Carrier`, `lift`, `repr`, `lift_repr`): an example once the interface has the words (E18) |
| 85 | `Tests.Interface.Var.varClient_wpAt` | theorem | 2 (tests 2) |  | decide | the client is written in the words of the model (`Carrier`, `lift`, `repr`, `lift_repr`): an example once the interface has the words (E18) |
| 124 | `Tests.Interface.Var.varClient_wp` | theorem | 1 (tests 1) | D | decide | the client is written in the words of the model (`Carrier`, `lift`, `repr`, `lift_repr`): an example once the interface has the words (E18) |

## `Tests/Model/Formula/SmallWorlds.lean` — 181 lines, 18 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 27 | `Tests.Model.Formula.SmallWorlds.noSlots` | abbrev | 8 (tests 8) |  | keep· |  |
| 35 | `Tests.Model.Formula.SmallWorlds.bigFrag` | abbrev | 1 (tests 1) |  | keep· |  |
| 39 | `Tests.Model.Formula.SmallWorlds.bigAsks` | abbrev | 4 (tests 4) |  | keep· |  |
| 42 | `Tests.Model.Formula.SmallWorlds.BigGF` | abbrev | 2 (tests 2) |  | keep· |  |
| 55 | `Tests.Model.Formula.SmallWorlds.flag` | abbrev | 7 (tests 7) |  | keep· |  |
| 58 | `Tests.Model.Formula.SmallWorlds.twice` | abbrev | 6 (tests 6) | D | keep· |  |
| 61 | `Tests.Model.Formula.SmallWorlds.flagAt` | abbrev | 5 (tests 5) |  | keep· |  |
| 90 | `Tests.Model.Formula.SmallWorlds.factFrag` | abbrev | 8 (tests 8) |  | keep· |  |
| 93 | `Tests.Model.Formula.SmallWorlds.ToySlot` | inductive | 8 (tests 8) |  | keep· |  |
| 100 | `Tests.Model.Formula.SmallWorlds.toyAsks` | abbrev | 16 (tests 16) |  | keep· |  |
| 103 | `Tests.Model.Formula.SmallWorlds.instFragmentInTruthToyAsks` | instance | 3 (tests 3) |  | keep· |  |
| 105 | `Tests.Model.Formula.SmallWorlds.instFragmentInFactFragToyAsks` | instance | 5 (tests 5) |  | keep· |  |
| 111 | `Tests.Model.Formula.SmallWorlds.factValidity` | def | 4 (tests 4) |  | keep· |  |
| 115 | `Tests.Model.Formula.SmallWorlds.toyTheory` | def | 10 (tests 10) | D | keep· |  |
| 121 | `Tests.Model.Formula.SmallWorlds.instTruthToyTheory` | instance | 1 (tests 1) |  | keep· |  |
| 123 | `Tests.Model.Formula.SmallWorlds.instValidityInToyTheoryFactValidity` | instance | 2 (tests 2) |  | keep· |  |
| 125 | `Tests.Model.Formula.SmallWorlds.instPreservesFitsToyTheory` | instance | 3 (tests 3) |  | keep· |  |
| 130 | `Tests.Model.Formula.SmallWorlds.factCode` | abbrev | 2 (tests 2) |  | keep· |  |

## `Tests/Model/Formula/Sums.lean` — 248 lines, 29 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 26 | `Tests.Model.Formula.Sums.GuardOp` | structure | 6 (tests 6) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 31 | `Tests.Model.Formula.Sums.FactOp` | structure | 11 (tests 11) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 36 | `Tests.Model.Formula.Sums.RefutationOp` | structure | 5 (tests 5) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 41 | `Tests.Model.Formula.Sums.guard` | abbrev | 23 (tests 23) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 44 | `Tests.Model.Formula.Sums.facts` | abbrev | 34 (tests 34) | D | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 47 | `Tests.Model.Formula.Sums.refutations` | abbrev | 21 (tests 21) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 54 | `Tests.Model.Formula.Sums.guardAlgebra` | def | 17 (tests 17) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 59 | `Tests.Model.Formula.Sums.factsValidity` | def | 25 (tests 25) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 63 | `Tests.Model.Formula.Sums.refutationsValidity` | def | 16 (tests 16) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 69 | `Tests.Model.Formula.Sums.guard_algebraFor` | instance | 2 (tests 2) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 72 | `Tests.Model.Formula.Sums.facts_validityFor` | instance | 2 (tests 2) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 75 | `Tests.Model.Formula.Sums.refutations_validityFor` | instance | 1 (tests 1) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 79 | `Tests.Model.Formula.Sums.factsValidity_preservesFitsAll` | instance | 9 (tests 9) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 83 | `Tests.Model.Formula.Sums.refutationsValidity_preservesFitsAll` | instance | 7 (tests 7) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 91 | `Tests.Model.Formula.Sums.guardCode` | abbrev | 2 (tests 2) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 96 | `Tests.Model.Formula.Sums.factCode` | abbrev | 3 (tests 3) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 102 | `Tests.Model.Formula.Sums.guard_fact` | theorem | 1 (tests 1) | D | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 114 | `Tests.Model.Formula.Sums.El` | abbrev | 18 (tests 18) | D | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 117 | `Tests.Model.Formula.Sums.nodes` | abbrev | 37 (tests 37) | D | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 121 | `Tests.Model.Formula.Sums.asks` | abbrev | 35 (tests 35) | D | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 124 | `Tests.Model.Formula.Sums.GF` | abbrev | 33 (tests 33) | D | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 127 | `Tests.Model.Formula.Sums.algebras` | abbrev | 9 (tests 9) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 132 | `Tests.Model.Formula.Sums.level` | abbrev | 20 (tests 20) | D | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 136 | `Tests.Model.Formula.Sums.theory` | abbrev | 11 (tests 11) | D | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 154 | `Tests.Model.Formula.Sums.instConnectivesOrdinalUnitGFLevelTyNoneEl` | instance | 1 (tests 1) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 199 | `Tests.Model.Formula.Sums.declaredLevel` | abbrev | 8 (tests 8) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 203 | `Tests.Model.Formula.Sums.declaredTheory` | abbrev | 3 (tests 3) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 211 | `Tests.Model.Formula.Sums.instConnectivesOrdinalUnitGFDeclaredLevelTyNoneEl` | instance | 0 |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |
| 236 | `Tests.Model.Formula.Sums.flag` | abbrev | 1 (tests 1) |  | decide | a fixture that `Tests/Interface/Extended.lean` imports: name it as one (E3) |

## `Tests/Model/Formula/ThirdParty.lean` — 127 lines, 13 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 27 | `Tests.Model.Formula.ThirdParty.storedUpdate_seq` | theorem | 2 (tests 2) | D | move | general in the level: `Theory.storedUpdate_seq` in `Model/Formula/Updates.lean` (E3) |
| 51 | `Tests.Model.Formula.ThirdParty.AskSlot` | inductive | 9 (tests 9) |  | keep· |  |
| 58 | `Tests.Model.Formula.ThirdParty.askParts` | def | 2 (tests 2) |  | keep· |  |
| 63 | `Tests.Model.Formula.ThirdParty.asks` | abbrev | 14 (tests 14) | D | keep· |  |
| 66 | `Tests.Model.Formula.ThirdParty.nodes` | abbrev | 11 (tests 11) | D | keep· |  |
| 69 | `Tests.Model.Formula.ThirdParty.GF` | abbrev | 10 (tests 10) | D | keep· |  |
| 72 | `Tests.Model.Formula.ThirdParty.instFragmentInUpdatesAsks` | instance | 5 (tests 5) |  | keep· |  |
| 74 | `Tests.Model.Formula.ThirdParty.instFragmentInTruthAsks` | instance | 5 (tests 5) |  | keep· |  |
| 78 | `Tests.Model.Formula.ThirdParty.validity` | def | 1 (tests 1) |  | keep· |  |
| 83 | `Tests.Model.Formula.ThirdParty.theory` | def | 8 (tests 8) | D | keep· |  |
| 86 | `Tests.Model.Formula.ThirdParty.instUpdatesOrdinalUnitGFTheory` | instance | 4 (tests 4) |  | keep· |  |
| 88 | `Tests.Model.Formula.ThirdParty.instTruthOrdinalUnitGFTheory` | instance | 3 (tests 3) |  | keep· |  |
| 90 | `Tests.Model.Formula.ThirdParty.instPreservesFitsOrdinalUnitGFTheory` | instance | 1 (tests 1) |  | keep· |  |

## `Tests/Model/Formula/TruthLibrary.lean` — 67 lines, 9 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 21 | `Tests.Model.Formula.TruthLibrary.TruthOp` | inductive | 4 (tests 4) |  | move | the documented template of a library of claims: an example, not a test (E3) |
| 26 | `Tests.Model.Formula.TruthLibrary.truth` | abbrev | 18 (tests 18) | D | move | the documented template of a library of claims: an example, not a test (E3) |
| 32 | `Tests.Model.Formula.TruthLibrary.truthValidity` | def | 8 (tests 8) | D | move | the documented template of a library of claims: an example, not a test (E3) |
| 36 | `Tests.Model.Formula.TruthLibrary.truthValidity_preservesFits` | theorem | 2 (tests 2) | D | move | the documented template of a library of claims: an example, not a test (E3) |
| 40 | `Tests.Model.Formula.TruthLibrary.Truth` | abbrev | 4 (tests 4) | D | move | the documented template of a library of claims: an example, not a test (E3) |
| 44 | `Tests.Model.Formula.TruthLibrary.truthClaim` | abbrev | 7 (tests 7) | D | move | the documented template of a library of claims: an example, not a test (E3) |
| 47 | `Tests.Model.Formula.TruthLibrary.truthCode` | abbrev | 5 (tests 5) | D | move | the documented template of a library of claims: an example, not a test (E3) |
| 53 | `Tests.Model.Formula.TruthLibrary.truth_intro` | theorem | 1 (tests 1) | D | move | the documented template of a library of claims: an example, not a test (E3) |
| 60 | `Tests.Model.Formula.TruthLibrary.truth_elim` | theorem | 3 (tests 3) | D | move | the documented template of a library of claims: an example, not a test (E3) |

## `Tests/Model/Formula/UpdateWorld.lean` — 121 lines, 11 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 26 | `Tests.Model.Formula.UpdateWorld.nodes` | abbrev | 21 (tests 18, limits 3) | D | decide | a fixture that `Limits/Model/UpdateLimit.lean` and another test import: name it as one (E3) |
| 29 | `Tests.Model.Formula.UpdateWorld.asks` | abbrev | 21 (tests 18, limits 3) | D | decide | a fixture that `Limits/Model/UpdateLimit.lean` and another test import: name it as one (E3) |
| 32 | `Tests.Model.Formula.UpdateWorld.GF` | abbrev | 20 (tests 17, limits 3) | D | decide | a fixture that `Limits/Model/UpdateLimit.lean` and another test import: name it as one (E3) |
| 35 | `Tests.Model.Formula.UpdateWorld.WProp` | abbrev | 2 (tests 2) |  | decide | a fixture that `Limits/Model/UpdateLimit.lean` and another test import: name it as one (E3) |
| 40 | `Tests.Model.Formula.UpdateWorld.theory` | abbrev | 14 (tests 11, limits 3) | D | decide | a fixture that `Limits/Model/UpdateLimit.lean` and another test import: name it as one (E3) |
| 70 | `Tests.Model.Formula.UpdateWorld.cell` | abbrev | 4 (tests 4) |  | decide | a fixture that `Limits/Model/UpdateLimit.lean` and another test import: name it as one (E3) |
| 75 | `Tests.Model.Formula.UpdateWorld.allocCell` | def | 3 (tests 3) |  | decide | a fixture that `Limits/Model/UpdateLimit.lean` and another test import: name it as one (E3) |
| 78 | `Tests.Model.Formula.UpdateWorld.allocCell_known` | theorem | 1 (tests 1) | D | decide | a fixture that `Limits/Model/UpdateLimit.lean` and another test import: name it as one (E3) |
| 82 | `Tests.Model.Formula.UpdateWorld.allocCell_run` | theorem | 1 (tests 1) | D | decide | a fixture that `Limits/Model/UpdateLimit.lean` and another test import: name it as one (E3) |
| 107 | `Tests.Model.Formula.UpdateWorld.level` | abbrev | 2 (tests 2) | D | decide | a fixture that `Limits/Model/UpdateLimit.lean` and another test import: name it as one (E3) |
| 111 | `Tests.Model.Formula.UpdateWorld.instHandlesOrdinalOneShotGFLevel` | instance | 1 (tests 1) |  | decide | a fixture that `Limits/Model/UpdateLimit.lean` and another test import: name it as one (E3) |

## `Tests/Model/Foundations/Storage.lean` — 110 lines, 11 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 25 | `Tests.Model.Foundations.Storage.receipt_rank` | theorem | 0 | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 32 | `Tests.Model.Foundations.Storage.save_twice` | theorem | 0 | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 53 | `Tests.Model.Foundations.Storage.SelfU` | abbrev | 5 (tests 5) | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 58 | `Tests.Model.Foundations.Storage.selfInterp` | def | 4 (tests 4) |  | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 62 | `Tests.Model.Foundations.Storage.selfInterp_stratified` | instance | 0 |  | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 65 | `Tests.Model.Foundations.Storage.exists_savedProp_self` | theorem | 0 | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 77 | `Tests.Model.Foundations.Storage.not_fits_selfInterp` | theorem | 0 | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 88 | `Tests.Model.Foundations.Storage.EmptyU` | abbrev | 7 (tests 7) |  | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 91 | `Tests.Model.Foundations.Storage.emptyInterp` | def | 5 (tests 5) |  | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 94 | `Tests.Model.Foundations.Storage.emptyInterp_stratified` | instance | 0 |  | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 97 | `Tests.Model.Foundations.Storage.not_storable_emptyInterp` | theorem | 1 (tests 1) | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |

## `Tests/Model/Foundations/StoredUpdate.lean` — 210 lines, 30 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 27 | `Tests.Model.Foundations.StoredUpdate.Claim` | inductive | 28 (tests 28) | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 34 | `Tests.Model.Foundations.StoredUpdate.CellU` | inductive | 29 (tests 29) | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 39 | `Tests.Model.Foundations.StoredUpdate.WProp` | abbrev | 22 (tests 22) |  | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 44 | `Tests.Model.Foundations.StoredUpdate.cellInv` | abbrev | 12 (tests 12) |  | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 47 | `Tests.Model.Foundations.StoredUpdate.post` | def | 9 (tests 9) |  | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 53 | `Tests.Model.Foundations.StoredUpdate.cellInterp` | def | 16 (tests 16) | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 58 | `Tests.Model.Foundations.StoredUpdate.valid` | def | 12 (tests 12) | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 62 | `Tests.Model.Foundations.StoredUpdate.update` | def | 8 (tests 8) | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 68 | `Tests.Model.Foundations.StoredUpdate.cellInterp_cell` | theorem | 2 (tests 2) |  | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 71 | `Tests.Model.Foundations.StoredUpdate.cellInterp_self` | theorem | 3 (tests 3) | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 76 | `Tests.Model.Foundations.StoredUpdate.fits_tokState` | theorem | 1 (tests 1) |  | decide | the fitting of what is known is proved and nothing consumes it: the file compiles without it (E13, T2, check C18) |
| 79 | `Tests.Model.Foundations.StoredUpdate.fits_post` | theorem | 1 (tests 1) |  | decide | the fitting of what is known is proved and nothing consumes it: the file compiles without it (E13, T2, check C18) |
| 84 | `Tests.Model.Foundations.StoredUpdate.cellInterp_stratified` | theorem | 2 (tests 2) | D | decide | the fitting of what is known is proved and nothing consumes it: the file compiles without it (E13, T2, check C18) |
| 93 | `Tests.Model.Foundations.StoredUpdate.fits_valid` | theorem | 2 (tests 2) | D | decide | the fitting of what is known is proved and nothing consumes it: the file compiles without it (E13, T2, check C18) |
| 98 | `Tests.Model.Foundations.StoredUpdate.fits_update` | theorem | 1 (tests 1) | D | decide | the fitting of what is known is proved and nothing consumes it: the file compiles without it (E13, T2, check C18) |
| 101 | `Tests.Model.Foundations.StoredUpdate.cellInterp_update_stratified` | instance | 0 |  | decide | the fitting of what is known is proved and nothing consumes it: the file compiles without it (E13, T2, check C18) |
| 106 | `Tests.Model.Foundations.StoredUpdate.cellInv_acc` | theorem | 3 (tests 3) |  | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 112 | `Tests.Model.Foundations.StoredUpdate.cellInv_alloc` | theorem | 1 (tests 1) |  | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 117 | `Tests.Model.Foundations.StoredUpdate.cellInv_alloc_self` | theorem | 1 (tests 1) |  | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 124 | `Tests.Model.Foundations.StoredUpdate.cell_run_of` | theorem | 2 (tests 2) |  | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 132 | `Tests.Model.Foundations.StoredUpdate.cell_run` | theorem | 1 (tests 1) | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 140 | `Tests.Model.Foundations.StoredUpdate.finish_valid` | theorem | 1 (tests 1) |  | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 150 | `Tests.Model.Foundations.StoredUpdate.finish_update` | theorem | 1 (tests 1) | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 154 | `Tests.Model.Foundations.StoredUpdate.copy_valid` | theorem | 1 (tests 1) |  | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 166 | `Tests.Model.Foundations.StoredUpdate.copy_update` | theorem | 0 | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 173 | `Tests.Model.Foundations.StoredUpdate.finish_run` | theorem | 1 (tests 1) | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 187 | `Tests.Model.Foundations.StoredUpdate.finish_adequate` | theorem | 0 | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 192 | `Tests.Model.Foundations.StoredUpdate.update_valid_true` | theorem | 0 | D | drop | restates `Lattice.known_elim_true` under the heading "What cannot be had" (E13) |
| 198 | `Tests.Model.Foundations.StoredUpdate.fits_updateAt` | theorem | 0 | D | decide | the fitting of what is known is proved and nothing consumes it: the file compiles without it (E13, T2, check C18) |
| 202 | `Tests.Model.Foundations.StoredUpdate.cell_runAt` | theorem | 0 | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |

## `Tests/Model/Foundations/TwoClaims.lean` — 37 lines, 4 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 17 | `Tests.Model.Foundations.TwoClaims.valid` | def | 3 (tests 3) | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 22 | `Tests.Model.Foundations.TwoClaims.first_known` | theorem | 0 | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 26 | `Tests.Model.Foundations.TwoClaims.second_not_known` | theorem | 0 | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |
| 29 | `Tests.Model.Foundations.TwoClaims.no_solution` | theorem | 0 | D | move | a demonstration that the documents cite as the theory: an example of the model, not a test (E3) |

## `Tests/Model/Ghost/BaseNames.lean` — 96 lines, 8 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 23 | `Tests.Model.Ghost.BaseNames.Tok` | abbrev | 15 (tests 15) |  | merge | `Lib/Token` again, over every rank order: generalize the library and use it (E3, E16) |
| 32 | `Tests.Model.Ghost.BaseNames.tok` | def | 10 (tests 10) | D | merge | `Lib/Token` again, over every rank order: generalize the library and use it (E3, E16) |
| 35 | `Tests.Model.Ghost.BaseNames.tok_alloc` | theorem | 1 (tests 1) |  | merge | `Lib/Token` again, over every rank order: generalize the library and use it (E3, E16) |
| 38 | `Tests.Model.Ghost.BaseNames.tok_exclusive` | theorem | 2 (tests 2) |  | merge | `Lib/Token` again, over every rank order: generalize the library and use it (E3, E16) |
| 43 | `Tests.Model.Ghost.BaseNames.tok_update` | theorem | 1 (tests 1) |  | merge | `Lib/Token` again, over every rank order: generalize the library and use it (E3, E16) |
| 46 | `Tests.Model.Ghost.BaseNames.fits_tok` | theorem | 1 (tests 1) | D | merge | `Lib/Token` again, over every rank order: generalize the library and use it (E3, E16) |
| 49 | `Tests.Model.Ghost.BaseNames.hasRank_tok` | instance | 2 (tests 2) |  | merge | `Lib/Token` again, over every rank order: generalize the library and use it (E3, E16) |
| 62 | `Tests.Model.Ghost.BaseNames.TBase` | abbrev | 5 (tests 5) |  | keep· |  |

## `Tests/Model/Ghost/Libraries.lean` — 169 lines, 12 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 25 | `Tests.Model.Ghost.Libraries.NatMap` | abbrev | 17 (tests 17) |  | keep· |  |
| 28 | `Tests.Model.Ghost.Libraries.Base` | abbrev | 16 (tests 16) | D | keep· |  |
| 51 | `Tests.Model.Ghost.Libraries.flag` | abbrev | 2 (tests 2) |  | keep· |  |
| 55 | `Tests.Model.Ghost.Libraries.flag_alloc` | theorem | 0 |  | keep· |  |
| 68 | `Tests.Model.Ghost.Libraries.flag_set` | theorem | 0 | D | keep· |  |
| 85 | `Tests.Model.Ghost.Libraries.tokens_distinct` | theorem | 0 |  | keep· |  |
| 96 | `Tests.Model.Ghost.Libraries.counter` | abbrev | 2 (tests 2) |  | keep· |  |
| 99 | `Tests.Model.Ghost.Libraries.counter_alloc` | theorem | 0 |  | keep· |  |
| 109 | `Tests.Model.Ghost.Libraries.counter_tick` | theorem | 0 | D | keep· |  |
| 126 | `Tests.Model.Ghost.Libraries.ghostMap_lookup_update` | theorem | 0 |  | keep· |  |
| 142 | `Tests.Model.Ghost.Libraries.ghostMap_alloc_delete_big` | theorem | 0 |  | keep· |  |
| 156 | `Tests.Model.Ghost.Libraries.pointsTo_halves` | theorem | 0 |  | keep· |  |

## `Tests/Model/Ghost/OneShot.lean` — 90 lines, 15 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 21 | `Tests.Model.Ghost.OneShot` | def | 74 (tests 60, limits 14) | D | move | a resource algebra that Iris-Lean does not have, imported by a limit and two tests: `Lib/OneShot.lean` (E3) |
| 26 | `Tests.Model.Ghost.OneShot.instUCMRA` | instance | 70 (tests 56, limits 14) |  | move | a resource algebra that Iris-Lean does not have, imported by a limit and two tests: `Lib/OneShot.lean` (E3) |
| 29 | `Tests.Model.Ghost.OneShot.instIsInc` | instance | 9 (tests 8, limits 1) |  | move | a resource algebra that Iris-Lean does not have, imported by a limit and two tests: `Lib/OneShot.lean` (E3) |
| 32 | `Tests.Model.Ghost.OneShot.empty` | def | 6 (tests 3, limits 3) | D | move | a resource algebra that Iris-Lean does not have, imported by a limit and two tests: `Lib/OneShot.lean` (E3) |
| 35 | `Tests.Model.Ghost.OneShot.pending` | def | 23 (tests 16, limits 7) |  | move | a resource algebra that Iris-Lean does not have, imported by a limit and two tests: `Lib/OneShot.lean` (E3) |
| 38 | `Tests.Model.Ghost.OneShot.shot` | def | 24 (tests 18, limits 6) |  | move | a resource algebra that Iris-Lean does not have, imported by a limit and two tests: `Lib/OneShot.lean` (E3) |
| 43 | `Tests.Model.Ghost.OneShot.shot_coreId` | instance | 4 (tests 4) |  | move | a resource algebra that Iris-Lean does not have, imported by a limit and two tests: `Lib/OneShot.lean` (E3) |
| 45 | `Tests.Model.Ghost.OneShot.not_valid_pending_op_shot` | theorem | 1 (limits 1) |  | move | a resource algebra that Iris-Lean does not have, imported by a limit and two tests: `Lib/OneShot.lean` (E3) |
| 47 | `Tests.Model.Ghost.OneShot.valid_shot_op_of_valid_op` | theorem | 1 (tests 1) |  | move | a resource algebra that Iris-Lean does not have, imported by a limit and two tests: `Lib/OneShot.lean` (E3) |
| 51 | `Tests.Model.Ghost.OneShot.pending_shot` | theorem | 2 (tests 1, limits 1) | D | move | a resource algebra that Iris-Lean does not have, imported by a limit and two tests: `Lib/OneShot.lean` (E3) |
| 57 | `Tests.Model.Ghost.OneShot.eq_empty_of_valid_pending_op` | theorem | 2 (tests 1, limits 1) |  | move | a resource algebra that Iris-Lean does not have, imported by a limit and two tests: `Lib/OneShot.lean` (E3) |
| 62 | `Tests.Model.Ghost.OneShot.eq_pending_of_ord` | theorem | 1 (limits 1) |  | move | a resource algebra that Iris-Lean does not have, imported by a limit and two tests: `Lib/OneShot.lean` (E3) |
| 67 | `Tests.Model.Ghost.OneShot.eq_shot_of_ord` | theorem | 1 (limits 1) |  | move | a resource algebra that Iris-Lean does not have, imported by a limit and two tests: `Lib/OneShot.lean` (E3) |
| 76 | `Tests.Model.Ghost.OneShot.tokState` | abbrev | 15 (tests 15) |  | move | a resource algebra that Iris-Lean does not have, imported by a limit and two tests: `Lib/OneShot.lean` (E3) |
| 79 | `Tests.Model.Ghost.OneShot.tokState_shot` | theorem | 3 (tests 3) |  | move | a resource algebra that Iris-Lean does not have, imported by a limit and two tests: `Lib/OneShot.lean` (E3) |

## `Tests/Model/Ghost/Saved.lean` — 173 lines, 16 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 58 | `Tests.Model.Ghost.Saved.AuthPtr.Ptr` | abbrev | 17 (tests 17) |  | decide | theory that no document and no other file mentions (a saved proposition that an authority replaces): an example, or remove (E3) |
| 61 | `Tests.Model.Ghost.Saved.AuthPtr.WProp` | abbrev | 16 (tests 16) |  | decide | theory that no document and no other file mentions (a saved proposition that an authority replaces): an example, or remove (E3) |
| 64 | `Tests.Model.Ghost.Saved.AuthPtr.ptrAuth` | def | 9 (tests 9) |  | decide | theory that no document and no other file mentions (a saved proposition that an authority replaces): an example, or remove (E3) |
| 67 | `Tests.Model.Ghost.Saved.AuthPtr.ptrFrag` | def | 7 (tests 7) |  | decide | theory that no document and no other file mentions (a saved proposition that an authority replaces): an example, or remove (E3) |
| 70 | `Tests.Model.Ghost.Saved.AuthPtr.hasRank_ptrAuth` | instance | 1 (tests 1) |  | decide | theory that no document and no other file mentions (a saved proposition that an authority replaces): an example, or remove (E3) |
| 73 | `Tests.Model.Ghost.Saved.AuthPtr.ptrNone` | abbrev | 2 (tests 2) |  | decide | theory that no document and no other file mentions (a saved proposition that an authority replaces): an example, or remove (E3) |
| 76 | `Tests.Model.Ghost.Saved.AuthPtr.ptr_alloc` | theorem | 1 (tests 1) |  | decide | theory that no document and no other file mentions (a saved proposition that an authority replaces): an example, or remove (E3) |
| 80 | `Tests.Model.Ghost.Saved.AuthPtr.ptr_agree` | theorem | 2 (tests 2) |  | decide | theory that no document and no other file mentions (a saved proposition that an authority replaces): an example, or remove (E3) |
| 84 | `Tests.Model.Ghost.Saved.AuthPtr.ptr_update` | theorem | 1 (tests 1) |  | decide | theory that no document and no other file mentions (a saved proposition that an authority replaces): an example, or remove (E3) |
| 88 | `Tests.Model.Ghost.Saved.AuthPtr.mutablePropAuth` | def | 8 (tests 8) |  | decide | theory that no document and no other file mentions (a saved proposition that an authority replaces): an example, or remove (E3) |
| 92 | `Tests.Model.Ghost.Saved.AuthPtr.mutableProp` | def | 4 (tests 4) |  | decide | theory that no document and no other file mentions (a saved proposition that an authority replaces): an example, or remove (E3) |
| 98 | `Tests.Model.Ghost.Saved.AuthPtr.fits_mutablePropAuth` | theorem | 1 (tests 1) |  | decide | theory that no document and no other file mentions (a saved proposition that an authority replaces): an example, or remove (E3) |
| 102 | `Tests.Model.Ghost.Saved.AuthPtr.hasRank_mutablePropAuth` | instance | 2 (tests 2) |  | decide | theory that no document and no other file mentions (a saved proposition that an authority replaces): an example, or remove (E3) |
| 106 | `Tests.Model.Ghost.Saved.AuthPtr.mutableProp_alloc` | theorem | 0 |  | decide | theory that no document and no other file mentions (a saved proposition that an authority replaces): an example, or remove (E3) |
| 119 | `Tests.Model.Ghost.Saved.AuthPtr.mutableProp_agree` | theorem | 1 (tests 1) |  | decide | theory that no document and no other file mentions (a saved proposition that an authority replaces): an example, or remove (E3) |
| 128 | `Tests.Model.Ghost.Saved.AuthPtr.mutableProp_update` | theorem | 1 (tests 1) | D | decide | theory that no document and no other file mentions (a saved proposition that an authority replaces): an example, or remove (E3) |

## `Tests/Model/Ghost/Worlds.lean` — 194 lines, 12 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 23 | `Tests.Model.Ghost.Worlds.even` | def | 5 (tests 5) |  | keep· |  |
| 26 | `Tests.Model.Ghost.Worlds.even_infiniteNames` | instance | 4 (tests 4) |  | keep· |  |
| 42 | `Tests.Model.Ghost.Worlds.TwoGF` | abbrev | 23 (tests 23) | D | keep· |  |
| 45 | `Tests.Model.Ghost.Worlds.TwoProp` | abbrev | 2 (tests 2) |  | keep· |  |
| 78 | `Tests.Model.Ghost.Worlds.ThreeGF` | abbrev | 6 (tests 6) | D | keep· |  |
| 83 | `Tests.Model.Ghost.Worlds.ThreeProp` | abbrev | 5 (tests 5) |  | keep· |  |
| 125 | `Tests.Model.Ghost.Worlds.BoolU` | abbrev | 12 (tests 12) |  | keep· |  |
| 128 | `Tests.Model.Ghost.Worlds.SumGF` | abbrev | 11 (tests 11) |  | keep· |  |
| 132 | `Tests.Model.Ghost.Worlds.SumProp` | abbrev | 8 (tests 8) |  | keep· |  |
| 138 | `Tests.Model.Ghost.Worlds.boolInterp` | def | 7 (tests 7) |  | keep· |  |
| 141 | `Tests.Model.Ghost.Worlds.boolInterp_stratified` | instance | 1 (tests 1) |  | keep· |  |
| 170 | `Tests.Model.Ghost.Worlds.savedInterp` | def | 1 (tests 1) |  | keep· |  |

## `Tests/Model/Inv/Tower.lean` — 175 lines, 2 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 102 | `Tests.Model.Inv.Tower.flag` | abbrev | 3 (tests 3) |  | merge | the same fixture in two files (E16) |
| 106 | `Tests.Model.Inv.Tower.hasRank_exists_flag` | theorem | 2 (tests 2) |  | merge | the same fixture in two files (E16) |

## `Tests/Model/Knowledge/Strata.lean` — 44 lines, 7 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 17 | `Tests.Model.Knowledge.Strata.Below` | def | 6 (tests 6) |  | keep· |  |
| 20 | `Tests.Model.Knowledge.Strata.acc_false` | theorem | 1 (tests 1) |  | keep· |  |
| 22 | `Tests.Model.Knowledge.Strata.below_wf` | theorem | 3 (tests 3) |  | keep· |  |
| 25 | `Tests.Model.Knowledge.Strata.valid` | def | 3 (tests 3) | D | keep· |  |
| 30 | `Tests.Model.Knowledge.Strata.Known` | abbrev | 2 (tests 2) |  | keep· |  |
| 34 | `Tests.Model.Knowledge.Strata.upper_eq` | theorem | 0 | D | keep· |  |
| 37 | `Tests.Model.Knowledge.Strata.upper_zero` | theorem | 0 | D | decide | vacuous: nothing is known at the upper stratum (E13, check C16) |

## `Tests/Model/Ranks/Naturals.lean` — 34 lines, 3 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 15 | `instRankNat` | instance | 58 (tests 58) |  | move | library content: the only rank order besides the ordinals, as a global instance in a test (E3, E14) |
| 25 | `RankLe.nat_zero` | instance | 18 (tests 18) | D | move | library content: the only rank order besides the ordinals, as a global instance in a test (E3, E14) |
| 27 | `RankLe.nat_succ` | instance | 19 (tests 19) | D | move | library content: the only rank order besides the ordinals, as a global instance in a test (E3, E14) |

## `Tests/Model/Ranks/Omega.lean` — 33 lines, 2 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 20 | `Tests.Model.Ranks.Omega.ofNat_lt_succ_omega` | theorem | 1 (tests 1) |  | keep· |  |
| 26 | `Tests.Model.Ranks.Omega.hasRank_exists` | theorem | 3 (tests 3) | D | move | a library lemma in a special form: `HasRank.exists_of_le` at every rank order, in `Model/Tower/HasRank.lean` (E3; checked) |

## `Tests/Model/Ranks/RankInference.lean` — 364 lines, 9 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 74 | `Tests.Model.Ranks.RankInference.ownZero` | def | 2 (tests 2) |  | keep· |  |
| 84 | `Tests.Model.Ranks.RankInference.instHasRankNatOwnZeroOfNat` | theorem | 1 (tests 1) |  | keep· |  |
| 106 | `Tests.Model.Ranks.RankInference.defaultHandle` | def | 2 (tests 2) |  | move | a negative result (an invariant at two ranks is two invariants): state it generally in `Limits/Model/` (E3) |
| 109 | `Tests.Model.Ranks.RankInference.weakenedHandle` | def | 2 (tests 2) |  | move | a negative result (an invariant at two ranks is two invariants): state it generally in `Limits/Model/` (E3) |
| 114 | `Tests.Model.Ranks.RankInference.fits_defaultHandle` | theorem | 1 (tests 1) |  | move | a negative result (an invariant at two ranks is two invariants): state it generally in `Limits/Model/` (E3) |
| 118 | `Tests.Model.Ranks.RankInference.not_fits_weakenedHandle` | theorem | 1 (tests 1) |  | move | a negative result (an invariant at two ranks is two invariants): state it generally in `Limits/Model/` (E3) |
| 122 | `Tests.Model.Ranks.RankInference.defaultHandle_ne_weakenedHandle` | theorem | 0 | D | move | a negative result (an invariant at two ranks is two invariants): state it generally in `Limits/Model/` (E3) |
| 151 | `Tests.Model.Ranks.RankInference.flag` | abbrev | 6 (tests 6) |  | merge | the same fixture in two files (E16) |
| 165 | `Tests.Model.Ranks.RankInference.hasRank_exists_flag` | theorem | 3 (tests 3) |  | merge | the same fixture in two files (E16) |

## `Tests/ProgramLogic/Formula/Ambient.lean` — 168 lines, 20 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 29 | `Tests.ProgramLogic.Formula.Ambient.ambient` | abbrev | 15 (tests 15) |  | keep· |  |
| 32 | `Tests.ProgramLogic.Formula.Ambient.ambient_preservesFits` | instance | 12 (tests 12) |  | move | the instance at one specification of a lemma the library lacks: `CallSpec.PreservesFits` for `triples` (E22, check C25) |
| 36 | `Tests.ProgramLogic.Formula.Ambient.plusTwo` | abbrev | 5 (tests 5) |  | keep· |  |
| 39 | `Tests.ProgramLogic.Formula.Ambient.addTwo` | abbrev | 6 (tests 6) |  | keep· |  |
| 42 | `Tests.ProgramLogic.Formula.Ambient.twice_known` | theorem | 2 (tests 2) | D | keep· |  |
| 46 | `Tests.ProgramLogic.Formula.Ambient.cell` | abbrev | 4 (tests 4) |  | keep· |  |
| 49 | `Tests.ProgramLogic.Formula.Ambient.read_wp` | theorem | 1 (tests 1) |  | keep· |  |
| 69 | `Tests.ProgramLogic.Formula.Ambient.call_above` | theorem | 1 (tests 1) | D | keep· |  |
| 76 | `Tests.ProgramLogic.Formula.Ambient.cell_alloc_above` | theorem | 1 (tests 1) |  | keep· |  |
| 91 | `Tests.ProgramLogic.Formula.Ambient.main` | def | 3 (tests 3) |  | keep· |  |
| 94 | `Tests.ProgramLogic.Formula.Ambient.main_wp` | theorem | 1 (tests 1) |  | keep· |  |
| 110 | `Tests.ProgramLogic.Formula.Ambient.main_closed` | theorem | 1 (tests 1) | D | keep· |  |
| 116 | `Tests.ProgramLogic.Formula.Ambient.main_safe` | theorem | 0 | D | keep· |  |
| 121 | `Tests.ProgramLogic.Formula.Ambient.closedTheory` | abbrev | 6 (tests 6) |  | keep· |  |
| 125 | `Tests.ProgramLogic.Formula.Ambient.incrClaim` | abbrev | 2 (tests 2) |  | keep· |  |
| 130 | `Tests.ProgramLogic.Formula.Ambient.incr_known` | theorem | 1 (tests 1) |  | keep· |  |
| 133 | `Tests.ProgramLogic.Formula.Ambient.ambient_le` | theorem | 1 (tests 1) |  | keep· |  |
| 148 | `Tests.ProgramLogic.Formula.Ambient.twice_known_above` | theorem | 1 (tests 1) | D | keep· |  |
| 155 | `Tests.ProgramLogic.Formula.Ambient.twice_above` | theorem | 1 (tests 1) |  | keep· |  |
| 160 | `Tests.ProgramLogic.Formula.Ambient.twice_safe` | theorem | 0 | D | keep· |  |

## `Tests/ProgramLogic/Formula/CellList.lean` — 59 lines, 8 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 25 | `Tests.ProgramLogic.Formula.CellList.cells` | def | 6 (tests 6) | D | keep· |  |
| 29 | `Tests.ProgramLogic.Formula.CellList.cells_nil` | theorem | 0 |  | keep· |  |
| 32 | `Tests.ProgramLogic.Formula.CellList.cells_cons` | theorem | 0 | D | keep· |  |
| 37 | `Tests.ProgramLogic.Formula.CellList.cells_read` | theorem | 0 |  | keep· |  |
| 41 | `Tests.ProgramLogic.Formula.CellList.allPositive` | def | 3 (tests 3) |  | keep· |  |
| 44 | `Tests.ProgramLogic.Formula.CellList.moves_cells` | theorem | 2 (tests 2) |  | keep· |  |
| 48 | `Tests.ProgramLogic.Formula.CellList.withdraw_cells` | theorem | 0 | D | keep· |  |
| 52 | `Tests.ProgramLogic.Formula.CellList.cells_generated` | theorem | 0 | D | keep· |  |

## `Tests/ProgramLogic/Formula/Client.lean` — 135 lines, 9 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 32 | `Tests.ProgramLogic.Formula.Client.pt` | abbrev | 4 (tests 4) |  | merge | `World.pt`, `World.task`, `World.makeCell` at an abstract level; `Examples.Callback` at the interface (E21) |
| 36 | `Tests.ProgramLogic.Formula.Client.unitClaim` | abbrev | 7 (tests 7) |  | merge | `World.pt`, `World.task`, `World.makeCell` at an abstract level; `Examples.Callback` at the interface (E21) |
| 40 | `Tests.ProgramLogic.Formula.Client.taskCell` | abbrev | 5 (tests 5) |  | merge | `World.pt`, `World.task`, `World.makeCell` at an abstract level; `Examples.Callback` at the interface (E21) |
| 47 | `Tests.ProgramLogic.Formula.Client.exchange_known` | theorem | 3 (tests 3) | D | decide | `Examples/Callback.lean` one layer down: keep for what it adds (every theory with the calls, rank 0) and say so, or drop (E21) |
| 70 | `Tests.ProgramLogic.Formula.Client.exchange_run` | theorem | 1 (tests 1) |  | decide | `Examples/Callback.lean` one layer down: keep for what it adds (every theory with the calls, rank 0) and say so, or drop (E21) |
| 75 | `Tests.ProgramLogic.Formula.Client.skip_known` | theorem | 1 (tests 1) |  | decide | `Examples/Callback.lean` one layer down: keep for what it adds (every theory with the calls, rank 0) and say so, or drop (E21) |
| 80 | `Tests.ProgramLogic.Formula.Client.run_cell` | theorem | 1 (tests 1) |  | decide | `Examples/Callback.lean` one layer down: keep for what it adds (every theory with the calls, rank 0) and say so, or drop (E21) |
| 99 | `Tests.ProgramLogic.Formula.Client.demo_closed` | theorem | 1 (tests 1) |  | decide | `Examples/Callback.lean` one layer down: keep for what it adds (every theory with the calls, rank 0) and say so, or drop (E21) |
| 125 | `Tests.ProgramLogic.Formula.Client.exchange_safe` | theorem | 3 (tests 3) | D | rename | the safety of `demo` (E23) |

## `Tests/ProgramLogic/Formula/Decorator.lean` — 189 lines, 28 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 26 | `Tests.ProgramLogic.Formula.Decorator.input` | abbrev | 18 (tests 18) |  | keep· |  |
| 29 | `Tests.ProgramLogic.Formula.Decorator.returned` | abbrev | 7 (tests 7) |  | keep· |  |
| 33 | `Tests.ProgramLogic.Formula.Decorator.decorated` | abbrev | 13 (tests 13) |  | keep· |  |
| 37 | `Tests.ProgramLogic.Formula.Decorator.contract` | abbrev | 8 (tests 8) |  | keep· |  |
| 41 | `Tests.ProgramLogic.Formula.Decorator.contractCode` | abbrev | 2 (tests 2) |  | keep· |  |
| 48 | `Tests.ProgramLogic.Formula.Decorator.polarity` | def | 8 (tests 8) |  | keep· |  |
| 52 | `Tests.ProgramLogic.Formula.Decorator.moves_contract` | theorem | 3 (tests 3) | D | keep· |  |
| 57 | `Tests.ProgramLogic.Formula.Decorator.input_ne_decorated` | theorem | 1 (tests 1) |  | keep· |  |
| 66 | `Tests.ProgramLogic.Formula.Decorator.inputWp` | abbrev | 4 (tests 4) |  | keep· |  |
| 69 | `Tests.ProgramLogic.Formula.Decorator.decoratedWp` | abbrev | 7 (tests 7) |  | keep· |  |
| 73 | `Tests.ProgramLogic.Formula.Decorator.returnedWp` | abbrev | 3 (tests 3) |  | keep· |  |
| 77 | `Tests.ProgramLogic.Formula.Decorator.contractWp` | abbrev | 3 (tests 3) |  | keep· |  |
| 80 | `Tests.ProgramLogic.Formula.Decorator.plain_input` | theorem | 2 (tests 2) |  | keep· |  |
| 83 | `Tests.ProgramLogic.Formula.Decorator.plain_decorated` | theorem | 3 (tests 3) |  | keep· |  |
| 86 | `Tests.ProgramLogic.Formula.Decorator.contract_plain` | theorem | 2 (tests 2) |  | keep· |  |
| 90 | `Tests.ProgramLogic.Formula.Decorator.withdraw_wp` | theorem | 0 |  | drop | the bridge of the first is refuted by a limit, the bridge of the second makes the conclusion trivial (E20, check C21) |
| 98 | `Tests.ProgramLogic.Formula.Decorator.deposit_wp` | theorem | 0 |  | drop | the bridge of the first is refuted by a limit, the bridge of the second makes the conclusion trivial (E20, check C21) |
| 111 | `Tests.ProgramLogic.Formula.Decorator.outputsWp` | def | 1 (tests 1) |  | decide | `known_plain` under a wand, proved through a classical case split to exercise `Moves.to_replaceLocal`: say so (E20) |
| 115 | `Tests.ProgramLogic.Formula.Decorator.contractKnownInput` | abbrev | 2 (tests 2) |  | keep· |  |
| 119 | `Tests.ProgramLogic.Formula.Decorator.withdraw_known_input` | theorem | 1 (tests 1) |  | decide | `known_plain` under a wand, proved through a classical case split to exercise `Moves.to_replaceLocal`: say so (E20) |
| 133 | `Tests.ProgramLogic.Formula.Decorator.contractRun` | abbrev | 2 (tests 2) |  | keep· |  |
| 137 | `Tests.ProgramLogic.Formula.Decorator.withdraw_run` | theorem | 1 (tests 1) | D | keep· |  |
| 144 | `Tests.ProgramLogic.Formula.Decorator.decorate` | def | 3 (tests 3) |  | keep· |  |
| 147 | `Tests.ProgramLogic.Formula.Decorator.wrapped` | abbrev | 2 (tests 2) |  | keep· |  |
| 150 | `Tests.ProgramLogic.Formula.Decorator.returned_known` | theorem | 1 (tests 1) |  | keep· |  |
| 164 | `Tests.ProgramLogic.Formula.Decorator.decorated_known` | theorem | 1 (tests 1) |  | keep· |  |
| 172 | `Tests.ProgramLogic.Formula.Decorator.contract_decorate` | theorem | 1 (tests 1) |  | keep· |  |
| 177 | `Tests.ProgramLogic.Formula.Decorator.decorate_client` | theorem | 0 |  | keep· |  |

## `Tests/ProgramLogic/Formula/ImportReader.lean` — 140 lines, 17 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 27 | `Tests.ProgramLogic.Formula.ImportReader.ok` | abbrev | 3 (tests 3) |  | keep· |  |
| 30 | `Tests.ProgramLogic.Formula.ImportReader.readClaim` | abbrev | 4 (tests 4) |  | keep· |  |
| 34 | `Tests.ProgramLogic.Formula.ImportReader.known_of_cellInv` | theorem | 0 |  | keep· |  |
| 40 | `Tests.ProgramLogic.Formula.ImportReader.theoryAt` | abbrev | 16 (tests 16) |  | move | a fixture (the level above the world), used by `Formula/Ambient.lean` too (E22) |
| 44 | `Tests.ProgramLogic.Formula.ImportReader.level1` | abbrev | 23 (tests 23) |  | move | a fixture (the level above the world), used by `Formula/Ambient.lean` too (E22) |
| 49 | `Tests.ProgramLogic.Formula.ImportReader.instConnectivesOrdinalBaseGFLevel1TyNoneEl` | instance | 6 (tests 6) |  | move | a fixture (the level above the world), used by `Formula/Ambient.lean` too (E22) |
| 53 | `Tests.ProgramLogic.Formula.ImportReader.above` | theorem | 6 (tests 6) | D | move | a fixture (the level above the world), used by `Formula/Ambient.lean` too (E22) |
| 57 | `Tests.ProgramLogic.Formula.ImportReader.theory1` | abbrev | 11 (tests 11) |  | move | a fixture (the level above the world), used by `Formula/Ambient.lean` too (E22) |
| 62 | `Tests.ProgramLogic.Formula.ImportReader.wp1` | abbrev | 6 (tests 6) |  | move | a fixture (the level above the world), used by `Formula/Ambient.lean` too (E22) |
| 67 | `Tests.ProgramLogic.Formula.ImportReader.readerCellCode` | abbrev | 4 (tests 4) |  | keep· |  |
| 73 | `Tests.ProgramLogic.Formula.ImportReader.readerCellInv` | abbrev | 3 (tests 3) |  | keep· |  |
| 76 | `Tests.ProgramLogic.Formula.ImportReader.readerCellInv_alloc` | theorem | 1 (tests 1) |  | keep· |  |
| 89 | `Tests.ProgramLogic.Formula.ImportReader.readerCellInv_wp` | theorem | 1 (tests 1) |  | keep· |  |
| 104 | `Tests.ProgramLogic.Formula.ImportReader.cellInv_alloc_above` | theorem | 1 (tests 1) |  | keep· |  |
| 112 | `Tests.ProgramLogic.Formula.ImportReader.main` | def | 2 (tests 2) |  | keep· |  |
| 115 | `Tests.ProgramLogic.Formula.ImportReader.main_wp` | theorem | 1 (tests 1) |  | keep· |  |
| 134 | `Tests.ProgramLogic.Formula.ImportReader.main_safe` | theorem | 0 | D | keep· |  |

## `Tests/ProgramLogic/Formula/Integration.lean` — 137 lines, 14 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 30 | `Tests.ProgramLogic.Formula.Integration.reader` | def | 3 (tests 3) |  | keep· |  |
| 33 | `Tests.ProgramLogic.Formula.Integration.client` | def | 2 (tests 2) |  | keep· |  |
| 36 | `Tests.ProgramLogic.Formula.Integration.cellCode` | abbrev | 3 (tests 3) |  | keep· |  |
| 40 | `Tests.ProgramLogic.Formula.Integration.isZero` | abbrev | 5 (tests 5) |  | keep· |  |
| 44 | `Tests.ProgramLogic.Formula.Integration.loadClaim` | abbrev | 2 (tests 2) |  | keep· |  |
| 47 | `Tests.ProgramLogic.Formula.Integration.wrapperClaim` | abbrev | 5 (tests 5) |  | keep· |  |
| 51 | `Tests.ProgramLogic.Formula.Integration.wrapperUpdate` | abbrev | 4 (tests 4) |  | keep· |  |
| 55 | `Tests.ProgramLogic.Formula.Integration.allocator` | abbrev | 2 (tests 2) |  | keep· |  |
| 62 | `Tests.ProgramLogic.Formula.Integration.load_known` | theorem | 1 (tests 1) | D | keep· |  |
| 73 | `Tests.ProgramLogic.Formula.Integration.wrapper_known` | theorem | 1 (tests 1) | D | keep· |  |
| 80 | `Tests.ProgramLogic.Formula.Integration.wrapperUpdate_known` | theorem | 1 (tests 1) | D | keep· |  |
| 85 | `Tests.ProgramLogic.Formula.Integration.allocator_known` | theorem | 1 (tests 1) | D | keep· |  |
| 100 | `Tests.ProgramLogic.Formula.Integration.client_wp` | theorem | 1 (tests 1) | D | keep· |  |
| 115 | `Tests.ProgramLogic.Formula.Integration.client_safe` | theorem | 0 | D | keep· |  |

## `Tests/ProgramLogic/Formula/Link.lean` — 196 lines, 31 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 25 | `Tests.ProgramLogic.Formula.Link.conjunction` | abbrev | 7 (tests 7) |  | keep· |  |
| 32 | `Tests.ProgramLogic.Formula.Link.conjunctionAlgebra` | def | 4 (tests 4) |  | keep· |  |
| 37 | `Tests.ProgramLogic.Formula.Link.Conjunction` | abbrev | 3 (tests 3) |  | keep· |  |
| 52 | `Formula.Code.and` | abbrev | 2 (tests 2) | D | rename | a test declares into the library's namespace: `Link.and` in its own (E22) |
| 56 | `Formula.Code.read_and` | theorem | 0 |  | rename | a test declares into the library's namespace: `Link.and` in its own (E22) |
| 68 | `Tests.ProgramLogic.Formula.Link.optionOps` | def | 11 (tests 11) |  | keep· |  |
| 74 | `Tests.ProgramLogic.Formula.Link.option` | abbrev | 2 (tests 2) |  | keep· |  |
| 77 | `Tests.ProgramLogic.Formula.Link.El` | abbrev | 8 (tests 8) | D | keep· |  |
| 80 | `Tests.ProgramLogic.Formula.Link.NodeSlot` | inductive | 9 (tests 9) |  | merge | the third world assembled by hand: a sum with one more summand makes the file's point (E22) |
| 89 | `Tests.ProgramLogic.Formula.Link.nodeParts` | def | 2 (tests 2) |  | merge | the third world assembled by hand: a sum with one more summand makes the file's point (E22) |
| 95 | `Tests.ProgramLogic.Formula.Link.nodes` | abbrev | 19 (tests 19) | D | merge | the third world assembled by hand: a sum with one more summand makes the file's point (E22) |
| 98 | `Tests.ProgramLogic.Formula.Link.asks` | abbrev | 16 (tests 16) | D | keep· |  |
| 101 | `Tests.ProgramLogic.Formula.Link.Base` | abbrev | 14 (tests 14) | D | keep· |  |
| 104 | `Tests.ProgramLogic.Formula.Link.GF` | abbrev | 14 (tests 14) | D | keep· |  |
| 107 | `Tests.ProgramLogic.Formula.Link.Raw` | abbrev | 5 (tests 5) |  | keep· |  |
| 110 | `Tests.ProgramLogic.Formula.Link.CallClaim` | abbrev | 2 (tests 2) |  | keep· |  |
| 113 | `Tests.ProgramLogic.Formula.Link.Know` | abbrev | 4 (tests 4) | D | keep· |  |
| 116 | `Tests.ProgramLogic.Formula.Link.instFragmentInConnectivesTyOptionOpsElNodes` | instance | 1 (tests 1) |  | merge | the third world assembled by hand: a sum with one more summand makes the file's point (E22) |
| 118 | `Tests.ProgramLogic.Formula.Link.instFragmentInHandlesNodes` | instance | 2 (tests 2) |  | merge | the third world assembled by hand: a sum with one more summand makes the file's point (E22) |
| 120 | `Tests.ProgramLogic.Formula.Link.instFragmentInConjunctionNodes` | instance | 2 (tests 2) |  | merge | the third world assembled by hand: a sum with one more summand makes the file's point (E22) |
| 122 | `Tests.ProgramLogic.Formula.Link.algebras` | def | 1 (tests 1) |  | merge | the third world assembled by hand: a sum with one more summand makes the file's point (E22) |
| 128 | `Tests.ProgramLogic.Formula.Link.level` | abbrev | 10 (tests 10) | D | keep· |  |
| 131 | `Tests.ProgramLogic.Formula.Link.instConnectivesOrdinalBaseGFLevelTyOptionOpsEl` | instance | 5 (tests 5) |  | merge | the third world assembled by hand: a sum with one more summand makes the file's point (E22) |
| 133 | `Tests.ProgramLogic.Formula.Link.instHandlesOrdinalBaseGFLevel` | instance | 1 (tests 1) |  | merge | the third world assembled by hand: a sum with one more summand makes the file's point (E22) |
| 135 | `Tests.ProgramLogic.Formula.Link.instConjunctionBaseGFLevel` | instance | 1 (tests 1) |  | merge | the third world assembled by hand: a sum with one more summand makes the file's point (E22) |
| 137 | `Tests.ProgramLogic.Formula.Link.theory` | abbrev | 1 (tests 1) | D | keep· |  |
| 146 | `Tests.ProgramLogic.Formula.Link.taskCell` | abbrev | 1 (tests 1) |  | keep· |  |
| 150 | `Tests.ProgramLogic.Formula.Link.exchange_known` | theorem | 0 | D | keep· |  |
| 159 | `Tests.ProgramLogic.Formula.Link.exchange_safe` | theorem | 0 | D | rename | the safety of `demo`; one of four declarations of one statement: an `example` (E21, E23) |
| 184 | `Tests.ProgramLogic.Formula.Link.handleAndClaim` | def | 1 (tests 1) |  | keep· |  |
| 188 | `Tests.ProgramLogic.Formula.Link.read_handleAndClaim` | theorem | 0 |  | keep· |  |

## `Tests/ProgramLogic/Formula/MixedWorld.lean` — 124 lines, 23 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 24 | `Tests.ProgramLogic.Formula.MixedWorld.AskSlot` | inductive | 9 (tests 9) |  | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 31 | `Tests.ProgramLogic.Formula.MixedWorld.askParts` | def | 2 (tests 2) |  | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 36 | `Tests.ProgramLogic.Formula.MixedWorld.asks` | abbrev | 36 (tests 36) | D | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 39 | `Tests.ProgramLogic.Formula.MixedWorld.instFragmentInCallsExpValAsks` | instance | 11 (tests 11) |  | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 41 | `Tests.ProgramLogic.Formula.MixedWorld.instFragmentInUpdatesAsks` | instance | 8 (tests 8) |  | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 43 | `Tests.ProgramLogic.Formula.MixedWorld.U` | abbrev | 35 (tests 35) | D | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 46 | `Tests.ProgramLogic.Formula.MixedWorld.GF` | abbrev | 33 (tests 33) | D | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 49 | `Tests.ProgramLogic.Formula.MixedWorld.WProp` | abbrev | 6 (tests 6) |  | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 52 | `Tests.ProgramLogic.Formula.MixedWorld.Raw` | abbrev | 9 (tests 9) |  | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 55 | `Tests.ProgramLogic.Formula.MixedWorld.Claim` | abbrev | 1 (tests 1) | D | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 58 | `Tests.ProgramLogic.Formula.MixedWorld.CallClaim` | abbrev | 4 (tests 4) |  | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 61 | `Tests.ProgramLogic.Formula.MixedWorld.Know` | abbrev | 3 (tests 3) | D | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 64 | `Tests.ProgramLogic.Formula.MixedWorld.algebras` | def | 1 (tests 1) |  | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 69 | `Tests.ProgramLogic.Formula.MixedWorld.level` | abbrev | 29 (tests 29) | D | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 72 | `Tests.ProgramLogic.Formula.MixedWorld.instHandlesOrdinalBaseGFLevel` | instance | 0 |  | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 74 | `Tests.ProgramLogic.Formula.MixedWorld.instConnectivesOrdinalBaseGFLevelTyNoneEl` | instance | 6 (tests 6) |  | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 76 | `Tests.ProgramLogic.Formula.MixedWorld.validity` | def | 4 (tests 4) |  | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 81 | `Tests.ProgramLogic.Formula.MixedWorld.theory` | def | 19 (tests 19) | D | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 84 | `Tests.ProgramLogic.Formula.MixedWorld.instCallsBaseGFTheoryExpValStateObservationEmptyCollectionCallSpec` | instance | 7 (tests 7) |  | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 86 | `Tests.ProgramLogic.Formula.MixedWorld.instUpdatesOrdinalBaseGFTheory` | instance | 3 (tests 3) |  | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 88 | `Tests.ProgramLogic.Formula.MixedWorld.instPreservesFitsOrdinalBaseGFTheory` | instance | 2 (tests 2) |  | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 93 | `Tests.ProgramLogic.Formula.MixedWorld.known` | abbrev | 8 (tests 8) | D | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |
| 96 | `Tests.ProgramLogic.Formula.MixedWorld.wp` | abbrev | 2 (tests 2) | D | move | a fixture; may stay as the one world assembled by hand that the document quotes (E22) |

## `Tests/ProgramLogic/Formula/NativeLeaves.lean` — 166 lines, 15 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 44 | `Tests.ProgramLogic.Formula.NativeLeaves.bigSig` | abbrev | 3 (tests 3) |  | drop | `Signature.none` under a name that says the opposite; its users write `Signature.none` |
| 50 | `Tests.ProgramLogic.Formula.NativeLeaves.FormU` | abbrev | 3 (tests 3) |  | move | a test of the model (readings of a level), no program: `Tests/Model/Formula/` (E22) |
| 53 | `Tests.ProgramLogic.Formula.NativeLeaves.FormGF` | abbrev | 1 (tests 1) |  | move | a test of the model (readings of a level), no program: `Tests/Model/Formula/` (E22) |
| 87 | `Tests.ProgramLogic.Formula.NativeLeaves.level_interp_native_true` | theorem | 0 | D | move | a test of the model (readings of a level), no program: `Tests/Model/Formula/` (E22) |
| 102 | `Tests.ProgramLogic.Formula.NativeLeaves.ground_interp_native_true` | theorem | 0 | D | move | a test of the model (readings of a level), no program: `Tests/Model/Formula/` (E22) |
| 107 | `Tests.ProgramLogic.Formula.NativeLeaves.ground_interp_call` | theorem | 0 | D | move | a test of the model (readings of a level), no program: `Tests/Model/Formula/` (E22) |
| 114 | `Tests.ProgramLogic.Formula.NativeLeaves.ground_interp_node` | theorem | 0 | D | move | a test of the model (readings of a level), no program: `Tests/Model/Formula/` (E22) |
| 129 | `Tests.ProgramLogic.Formula.NativeLeaves.one` | abbrev | 4 (tests 4) |  | move | a test of the model (readings of a level), no program: `Tests/Model/Formula/` (E22) |
| 132 | `Tests.ProgramLogic.Formula.NativeLeaves.two` | abbrev | 6 (tests 6) | D | move | a test of the model (readings of a level), no program: `Tests/Model/Formula/` (E22) |
| 135 | `Tests.ProgramLogic.Formula.NativeLeaves.zero_lt_two` | theorem | 1 (tests 1) |  | move | a test of the model (readings of a level), no program: `Tests/Model/Formula/` (E22) |
| 137 | `Tests.ProgramLogic.Formula.NativeLeaves.levelTwo` | abbrev | 4 (tests 4) |  | move | a test of the model (readings of a level), no program: `Tests/Model/Formula/` (E22) |
| 143 | `Tests.ProgramLogic.Formula.NativeLeaves.above_interp_native_true` | theorem | 0 | D | move | a test of the model (readings of a level), no program: `Tests/Model/Formula/` (E22) |
| 147 | `Tests.ProgramLogic.Formula.NativeLeaves.above_interp_call` | theorem | 0 | D | move | a test of the model (readings of a level), no program: `Tests/Model/Formula/` (E22) |
| 153 | `Tests.ProgramLogic.Formula.NativeLeaves.above_interp_below` | theorem | 1 (tests 1) |  | move | a test of the model (readings of a level), no program: `Tests/Model/Formula/` (E22) |
| 157 | `Tests.ProgramLogic.Formula.NativeLeaves.above_interp_below_call` | theorem | 0 | D | move | a test of the model (readings of a level), no program: `Tests/Model/Formula/` (E22) |

## `Tests/ProgramLogic/Formula/Positions.lean` — 105 lines, 14 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 24 | `Tests.ProgramLogic.Formula.Positions.wandCode` | abbrev | 1 (tests 1) |  | keep· |  |
| 28 | `Tests.ProgramLogic.Formula.Positions.callbackClaim` | abbrev | 9 (tests 9) |  | keep· |  |
| 32 | `Tests.ProgramLogic.Formula.Positions.indirect` | def | 3 (tests 3) |  | keep· |  |
| 35 | `Tests.ProgramLogic.Formula.Positions.wrapperClaim` | abbrev | 7 (tests 7) |  | keep· |  |
| 38 | `Tests.ProgramLogic.Formula.Positions.success` | abbrev | 2 (tests 2) |  | keep· |  |
| 41 | `Tests.ProgramLogic.Formula.Positions.isolated` | abbrev | 2 (tests 2) |  | keep· |  |
| 48 | `Tests.ProgramLogic.Formula.Positions.wrapper_known` | theorem | 3 (tests 3) | D | keep· |  |
| 59 | `Tests.ProgramLogic.Formula.Positions.wrapper_wp` | theorem | 2 (tests 2) | D | keep· |  |
| 68 | `Tests.ProgramLogic.Formula.Positions.wrapper_run_plain` | theorem | 0 |  | merge | two names for one statement, kept by two entries of the naming allow-list: two `example`s (E23) |
| 72 | `Tests.ProgramLogic.Formula.Positions.wrapper_run_known` | theorem | 0 |  | merge | two names for one statement, kept by two entries of the naming allow-list: two `example`s (E23) |
| 77 | `Tests.ProgramLogic.Formula.Positions.known_of_isolated` | theorem | 1 (tests 1) | D | keep· |  |
| 84 | `Tests.ProgramLogic.Formula.Positions.wrapper_run_isolated` | theorem | 0 |  | keep· |  |
| 89 | `Tests.ProgramLogic.Formula.Positions.wandCode_alloc` | theorem | 0 |  | keep· |  |
| 95 | `Tests.ProgramLogic.Formula.Positions.wands_of_pt` | theorem | 0 |  | drop | the conjunction of `wrapper_known` and `wrapper_wp` behind a reading that `NativeLeaves` tests |

## `Tests/ProgramLogic/Formula/PrivateReader.lean` — 78 lines, 9 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 25 | `Tests.ProgramLogic.Formula.PrivateReader.WProp` | abbrev | 8 (tests 8) |  | keep· |  |
| 29 | `Tests.ProgramLogic.Formula.PrivateReader.Interp` | abbrev | 2 (tests 2) |  | keep· |  |
| 33 | `Tests.ProgramLogic.Formula.PrivateReader.reader` | def | 3 (tests 3) |  | keep· |  |
| 36 | `Tests.ProgramLogic.Formula.PrivateReader.readCall` | abbrev | 1 (tests 1) |  | keep· |  |
| 39 | `Tests.ProgramLogic.Formula.PrivateReader.Answer` | def | 7 (tests 7) |  | keep· |  |
| 45 | `Tests.ProgramLogic.Formula.PrivateReader.body` | abbrev | 5 (tests 5) |  | keep· |  |
| 48 | `Tests.ProgramLogic.Formula.PrivateReader.cellInv` | abbrev | 5 (tests 5) |  | keep· |  |
| 55 | `Tests.ProgramLogic.Formula.PrivateReader.cellInv_alloc` | theorem | 1 (tests 1) |  | keep· |  |
| 59 | `Tests.ProgramLogic.Formula.PrivateReader.read` | theorem | 2 (tests 2) | D | keep· |  |

## `Tests/ProgramLogic/Formula/World.lean` — 140 lines, 30 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 27 | `Tests.ProgramLogic.Formula.World.Base` | abbrev | 183 (tests 145, limits 38) | D | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 30 | `Tests.ProgramLogic.Formula.World.El` | abbrev | 47 (tests 34, limits 13) | D | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 33 | `Tests.ProgramLogic.Formula.World.nodeParts` | def | 2 (tests 2) |  | merge | assembled by hand where the library's sums write none of these lines (E22, check C27) |
| 38 | `Tests.ProgramLogic.Formula.World.nodes` | abbrev | 181 (tests 143, limits 38) | D | merge | assembled by hand where the library's sums write none of these lines (E22, check C27) |
| 41 | `Tests.ProgramLogic.Formula.World.asks` | abbrev | 146 (tests 108, limits 38) | D | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 44 | `Tests.ProgramLogic.Formula.World.U` | abbrev | 153 (tests 115, limits 38) | D | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 47 | `Tests.ProgramLogic.Formula.World.GF` | abbrev | 151 (tests 113, limits 38) | D | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 50 | `Tests.ProgramLogic.Formula.World.WProp` | abbrev | 57 (tests 36, limits 21) |  | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 53 | `Tests.ProgramLogic.Formula.World.Raw` | abbrev | 58 (tests 34, limits 24) |  | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 56 | `Tests.ProgramLogic.Formula.World.Claim` | abbrev | 5 (tests 4, limits 1) | D | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 59 | `Tests.ProgramLogic.Formula.World.CallClaim` | abbrev | 40 (tests 31, limits 9) |  | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 62 | `Tests.ProgramLogic.Formula.World.Know` | abbrev | 18 (tests 12, limits 6) | D | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 65 | `Tests.ProgramLogic.Formula.World.instFragmentInHandlesNodes` | instance | 2 (tests 2) |  | merge | assembled by hand where the library's sums write none of these lines (E22, check C27) |
| 67 | `Tests.ProgramLogic.Formula.World.instFragmentInConnectivesTyNoneElNodes` | instance | 3 (tests 3) |  | merge | assembled by hand where the library's sums write none of these lines (E22, check C27) |
| 69 | `Tests.ProgramLogic.Formula.World.algebrasAt` | def | 6 (tests 6) |  | merge | assembled by hand where the library's sums write none of these lines (E22, check C27) |
| 74 | `Tests.ProgramLogic.Formula.World.level` | abbrev | 115 (tests 82, limits 33) | D | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 77 | `Tests.ProgramLogic.Formula.World.instHandlesOrdinalBaseGFLevel` | instance | 0 |  | merge | assembled by hand where the library's sums write none of these lines (E22, check C27) |
| 79 | `Tests.ProgramLogic.Formula.World.instConnectivesOrdinalBaseGFLevelTyNoneEl` | instance | 34 (tests 21, limits 13) |  | merge | assembled by hand where the library's sums write none of these lines (E22, check C27) |
| 81 | `Tests.ProgramLogic.Formula.World.theory` | abbrev | 52 (tests 34, limits 18) | D | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 84 | `Tests.ProgramLogic.Formula.World.Generated` | abbrev | 2 (tests 1, limits 1) | D | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 87 | `Tests.ProgramLogic.Formula.World.known` | abbrev | 52 (tests 31, limits 21) | D | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 90 | `Tests.ProgramLogic.Formula.World.wp` | abbrev | 14 (tests 13, limits 1) | D | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 93 | `Tests.ProgramLogic.Formula.World.plain` | abbrev | 17 (tests 9, limits 8) | D | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 96 | `Tests.ProgramLogic.Formula.World.plainKnown` | abbrev | 4 (tests 4) | D | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 99 | `Tests.ProgramLogic.Formula.World.top` | abbrev | 5 (limits 5) | D | move | used by two limits only: beside `generated_top` in `Limits/ProgramLogic/` (E3) |
| 102 | `Tests.ProgramLogic.Formula.World.tripleClaim` | abbrev | 1 (tests 1) | D | merge | `Code.tripleClaim` and `Code.callClaim` again; other tests at the same level use the library's (E22) |
| 107 | `Tests.ProgramLogic.Formula.World.callClaim` | abbrev | 8 (tests 5, limits 3) | D | merge | `Code.tripleClaim` and `Code.callClaim` again; other tests at the same level use the library's (E22) |
| 111 | `Tests.ProgramLogic.Formula.World.task` | abbrev | 6 (tests 3, limits 3) | D | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 115 | `Tests.ProgramLogic.Formula.World.pt` | abbrev | 10 (tests 5, limits 5) |  | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |
| 119 | `Tests.ProgramLogic.Formula.World.makeCell` | abbrev | 4 (tests 4) |  | move | a fixture that seven tests and three limits import: a file named as one (E3, E22) |

## `Tests/ProgramLogic/Knowledge/Ambient.lean` — 139 lines, 12 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 28 | `Tests.ProgramLogic.Knowledge.Ambient.incrSpec` | abbrev | 9 (tests 9) |  | keep· |  |
| 33 | `Tests.ProgramLogic.Knowledge.Ambient.twice` | def | 15 (tests 15) | D | keep· |  |
| 36 | `Tests.ProgramLogic.Knowledge.Ambient.claims` | abbrev | 4 (tests 4) |  | keep· |  |
| 45 | `Tests.ProgramLogic.Knowledge.Ambient.twice_spec_of` | theorem | 2 (tests 2) |  | keep· |  |
| 73 | `Tests.ProgramLogic.Knowledge.Ambient.twice_spec` | theorem | 2 (tests 2) | D | keep· |  |
| 78 | `Tests.ProgramLogic.Knowledge.Ambient.twice_known` | theorem | 1 (tests 1) | D | keep· |  |
| 83 | `Tests.ProgramLogic.Knowledge.Ambient.client` | def | 4 (tests 4) |  | keep· |  |
| 86 | `Tests.ProgramLogic.Knowledge.Ambient.client_spec` | theorem | 1 (tests 1) | D | keep· |  |
| 108 | `Tests.ProgramLogic.Knowledge.Ambient.incr` | def | 13 (tests 13) |  | keep· |  |
| 111 | `Tests.ProgramLogic.Knowledge.Ambient.incr_wp` | theorem | 1 (tests 1) |  | keep· |  |
| 118 | `Tests.ProgramLogic.Knowledge.Ambient.incr_step` | theorem | 3 (tests 3) | D | keep· |  |
| 131 | `Tests.ProgramLogic.Knowledge.Ambient.client_closed` | theorem | 0 | D | keep· |  |

## `Tests/ProgramLogic/Knowledge/Callback.lean` — 185 lines, 26 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 25 | `Tests.ProgramLogic.Knowledge.Callback.exchange` | def | 6 (tests 6) | D | keep· |  |
| 28 | `Tests.ProgramLogic.Knowledge.Callback.skip` | def | 3 (tests 3) |  | merge | declared here, used by `Formula/Client.lean` only, declared again in `Examples/Callback.lean`: one declaration (E21) |
| 31 | `Tests.ProgramLogic.Knowledge.Callback.demo` | def | 5 (tests 5) |  | merge | declared here, used by `Formula/Client.lean` only, declared again in `Examples/Callback.lean`: one declaration (E21) |
| 37 | `Tests.ProgramLogic.Knowledge.Callback.CellU` | abbrev | 28 (tests 28) | D | keep· |  |
| 40 | `Tests.ProgramLogic.Knowledge.Callback.CellGF` | abbrev | 27 (tests 27) |  | keep· |  |
| 44 | `Tests.ProgramLogic.Knowledge.Callback.WProp` | abbrev | 24 (tests 24) |  | keep· |  |
| 49 | `Tests.ProgramLogic.Knowledge.Callback.body` | abbrev | 7 (tests 7) |  | keep· |  |
| 52 | `Tests.ProgramLogic.Knowledge.Callback.cellInterp` | abbrev | 8 (tests 8) | D | keep· |  |
| 56 | `Tests.ProgramLogic.Knowledge.Callback.worldInterp` | abbrev | 6 (tests 6) | D | keep· |  |
| 61 | `Tests.ProgramLogic.Knowledge.Callback.worldInterp_decBelow` | theorem | 1 (tests 1) | D | keep· |  |
| 66 | `Tests.ProgramLogic.Knowledge.Callback.tasks` | abbrev | 9 (tests 9) |  | keep· |  |
| 74 | `Tests.ProgramLogic.Knowledge.Callback.tasks_atRank` | theorem | 4 (tests 4) | D | keep· |  |
| 81 | `Tests.ProgramLogic.Knowledge.Callback.isTask` | def | 13 (tests 13) | D | keep· |  |
| 84 | `Tests.ProgramLogic.Knowledge.Callback.taskInterp` | abbrev | 5 (tests 5) |  | keep· |  |
| 89 | `Tests.ProgramLogic.Knowledge.Callback.handle` | abbrev | 2 (tests 2) | D | decide | the story of `Examples/Callback.lean` at the claims layer, not closed here: close it or keep the two routes of storage only (E21) |
| 94 | `Tests.ProgramLogic.Knowledge.Callback.handle_acc` | theorem | 1 (tests 1) | D | decide | the story of `Examples/Callback.lean` at the claims layer, not closed here: close it or keep the two routes of storage only (E21) |
| 100 | `Tests.ProgramLogic.Knowledge.Callback.isTask_pwp` | theorem | 1 (tests 1) |  | decide | the story of `Examples/Callback.lean` at the claims layer, not closed here: close it or keep the two routes of storage only (E21) |
| 105 | `Tests.ProgramLogic.Knowledge.Callback.exchange_isTask` | theorem | 0 | D | decide | the story of `Examples/Callback.lean` at the claims layer, not closed here: close it or keep the two routes of storage only (E21) |
| 125 | `Tests.ProgramLogic.Knowledge.Callback.both_routes` | theorem | 1 (tests 1) | D | keep· |  |
| 134 | `Tests.ProgramLogic.Knowledge.Callback.package` | abbrev | 6 (tests 6) |  | keep· |  |
| 137 | `Tests.ProgramLogic.Knowledge.Callback.fits_package` | theorem | 2 (tests 2) |  | keep· |  |
| 141 | `Tests.ProgramLogic.Knowledge.Callback.save_both` | theorem | 0 | D | keep· |  |
| 153 | `Tests.ProgramLogic.Knowledge.Callback.hasRank_package` | instance | 3 (tests 3) |  | keep· |  |
| 158 | `Tests.ProgramLogic.Knowledge.Callback.outer` | abbrev | 2 (tests 2) |  | keep· |  |
| 164 | `Tests.ProgramLogic.Knowledge.Callback.outer_alloc` | theorem | 0 | D | keep· |  |
| 168 | `Tests.ProgramLogic.Knowledge.Callback.outer_run` | theorem | 0 | D | keep· |  |

## `Tests/ProgramLogic/Knowledge/CallbackDecoder.lean` — 64 lines, 6 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 23 | `Tests.ProgramLogic.Knowledge.CallbackDecoder.flooredInterp` | abbrev | 5 (tests 5) | D | move | a test of the combination (the only application of `same_known_of_fitsAll`), no program: `Tests/Model/` (E22, T2) |
| 28 | `Tests.ProgramLogic.Knowledge.CallbackDecoder.flooredInterp_stratified` | instance | 1 (tests 1) | D | move | a test of the combination (the only application of `same_known_of_fitsAll`), no program: `Tests/Model/` (E22, T2) |
| 31 | `Tests.ProgramLogic.Knowledge.CallbackDecoder.flooredTasks` | abbrev | 1 (tests 1) |  | move | a test of the combination (the only application of `same_known_of_fitsAll`), no program: `Tests/Model/` (E22, T2) |
| 35 | `Tests.ProgramLogic.Knowledge.CallbackDecoder.flooredInterp_eq_cellInterp` | theorem | 2 (tests 2) | D | move | a test of the combination (the only application of `same_known_of_fitsAll`), no program: `Tests/Model/` (E22, T2) |
| 44 | `Tests.ProgramLogic.Knowledge.CallbackDecoder.same_tasks` | theorem | 0 | D | move | a test of the combination (the only application of `same_known_of_fitsAll`), no program: `Tests/Model/` (E22, T2) |
| 55 | `Tests.ProgramLogic.Knowledge.CallbackDecoder.cellInterp_stratified` | theorem | 0 | D | move | a test of the combination (the only application of `same_known_of_fitsAll`), no program: `Tests/Model/` (E22, T2) |

## `Tests/ProgramLogic/Knowledge/KnotFactorial.lean` — 191 lines, 21 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 24 | `Tests.ProgramLogic.Knowledge.KnotFactorial.factorial` | def | 6 (tests 6) | D | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 29 | `Tests.ProgramLogic.Knowledge.KnotFactorial.factorial_succ` | theorem | 1 (tests 1) |  | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 33 | `Tests.ProgramLogic.Knowledge.KnotFactorial.cellInterp` | abbrev | 9 (tests 9) | D | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 37 | `Tests.ProgramLogic.Knowledge.KnotFactorial.cellInterp_decBelow` | theorem | 1 (tests 1) | D | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 46 | `Tests.ProgramLogic.Knowledge.KnotFactorial.cellInv_alloc_self` | theorem | 1 (tests 1) |  | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 59 | `Tests.ProgramLogic.Knowledge.KnotFactorial.factClaims` | abbrev | 5 (tests 5) |  | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 67 | `Tests.ProgramLogic.Knowledge.KnotFactorial.factClaims_atRank` | theorem | 1 (tests 1) |  | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 76 | `Tests.ProgramLogic.Knowledge.KnotFactorial.fact` | def | 3 (tests 3) |  | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 79 | `Tests.ProgramLogic.Knowledge.KnotFactorial.fact_def` | theorem | 1 (tests 1) |  | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 81 | `Tests.ProgramLogic.Knowledge.KnotFactorial.main` | def | 2 (tests 2) |  | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 87 | `Tests.ProgramLogic.Knowledge.KnotFactorial.factLt` | def | 5 (tests 5) |  | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 90 | `Tests.ProgramLogic.Knowledge.KnotFactorial.factLt_wf` | theorem | 1 (tests 1) |  | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 92 | `Tests.ProgramLogic.Knowledge.KnotFactorial.factKnowT` | def | 3 (tests 3) |  | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 96 | `Tests.ProgramLogic.Knowledge.KnotFactorial.isFactT` | abbrev | 4 (tests 4) |  | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 99 | `Tests.ProgramLogic.Knowledge.KnotFactorial.factDecT` | abbrev | 3 (tests 3) |  | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 103 | `Tests.ProgramLogic.Knowledge.KnotFactorial.fits_isFactT` | theorem | 0 |  | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 106 | `Tests.ProgramLogic.Knowledge.KnotFactorial.isFactT_twp` | theorem | 1 (tests 1) |  | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 111 | `Tests.ProgramLogic.Knowledge.KnotFactorial.twp_load_cell` | theorem | 2 (tests 2) |  | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 124 | `Tests.ProgramLogic.Knowledge.KnotFactorial.fact_isFactT` | theorem | 1 (tests 1) | D | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 153 | `Tests.ProgramLogic.Knowledge.KnotFactorial.main_twp` | theorem | 1 (tests 1) | D | decide | the whole evidence for total claims at the claims layer (`Claims.tknown…`): goes or stays with that layer (E21, T4, T6) |
| 185 | `Tests.ProgramLogic.Knowledge.KnotFactorial.main_total` | theorem | 0 | D | decide | proves `#120` and concludes termination only (E21) |

## `Tests/ProgramLogic/Knowledge/Linking.lean` — 101 lines, 7 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 28 | `Tests.ProgramLogic.Knowledge.Linking.callbackSpec` | abbrev | 3 (tests 3) | D | keep· |  |
| 34 | `Tests.ProgramLogic.Knowledge.Linking.lower_known` | theorem | 1 (tests 1) | D | keep· |  |
| 41 | `Tests.ProgramLogic.Knowledge.Linking.Claim` | inductive | 7 (tests 7) | D | keep· |  |
| 50 | `Tests.ProgramLogic.Knowledge.Linking.upper` | abbrev | 3 (tests 3) | D | keep· |  |
| 68 | `Tests.ProgramLogic.Knowledge.Linking.callback_le` | theorem | 1 (tests 1) | D | keep· |  |
| 77 | `Tests.ProgramLogic.Knowledge.Linking.upper_twice` | theorem | 0 | D | decide | the only applications of `Claims.known_le_known` and `Claims.known_consequence`, from claims that are assumed: start the chain and close (E21) |
| 85 | `Tests.ProgramLogic.Knowledge.Linking.upper_above` | theorem | 0 | D | decide | the only applications of `Claims.known_le_known` and `Claims.known_consequence`, from claims that are assumed: start the chain and close (E21) |

## `Tests/ProgramLogic/Knowledge/Mutual.lean` — 187 lines, 17 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 28 | `Tests.ProgramLogic.Knowledge.Mutual.isEven` | def | 7 (tests 7) |  | keep· |  |
| 31 | `Tests.ProgramLogic.Knowledge.Mutual.isOdd` | def | 7 (tests 7) |  | keep· |  |
| 34 | `Tests.ProgramLogic.Knowledge.Mutual.even` | def | 7 (tests 7) |  | keep· |  |
| 37 | `Tests.ProgramLogic.Knowledge.Mutual.odd` | def | 7 (tests 7) |  | keep· |  |
| 40 | `Tests.ProgramLogic.Knowledge.Mutual.partSpec` | abbrev | 7 (tests 7) |  | keep· |  |
| 46 | `Tests.ProgramLogic.Knowledge.Mutual.part_spec` | theorem | 2 (tests 2) |  | keep· |  |
| 79 | `Tests.ProgramLogic.Knowledge.Mutual.even_spec` | theorem | 2 (tests 2) | D | keep· |  |
| 85 | `Tests.ProgramLogic.Knowledge.Mutual.odd_spec` | theorem | 2 (tests 2) |  | keep· |  |
| 93 | `Tests.ProgramLogic.Knowledge.Mutual.evenSpec` | abbrev | 1 (tests 1) |  | keep· |  |
| 96 | `Tests.ProgramLogic.Knowledge.Mutual.oddSpec` | abbrev | 1 (tests 1) |  | keep· |  |
| 99 | `Tests.ProgramLogic.Knowledge.Mutual.parity_close` | theorem | 0 | D | decide | the only application of `CallSpec.pwp_close_union`, and `CallSpec.pwp_close` proves it: a second part that calls the first, or the plain rule (E20, check C22) |
| 122 | `Tests.ProgramLogic.Knowledge.Mutual.Claim` | inductive | 8 (tests 8) | D | keep· |  |
| 129 | `Tests.ProgramLogic.Knowledge.Mutual.parity` | abbrev | 4 (tests 4) |  | keep· |  |
| 142 | `Tests.ProgramLogic.Knowledge.Mutual.partSpec_le_relative` | theorem | 2 (tests 2) |  | keep· |  |
| 160 | `Tests.ProgramLogic.Knowledge.Mutual.even_valid` | theorem | 1 (tests 1) | D | decide | the document's example of `Claims.valid_of_fupdLe`; monotonicity proves it (E20, check C22) |
| 169 | `Tests.ProgramLogic.Knowledge.Mutual.odd_valid` | theorem | 1 (tests 1) |  | decide | the document's example of `Claims.valid_of_fupdLe`; monotonicity proves it (E20, check C22) |
| 178 | `Tests.ProgramLogic.Knowledge.Mutual.parity_known` | theorem | 0 | D | keep· |  |

## `Tests/ProgramLogic/Knowledge/StoredTask.lean` — 145 lines, 19 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 25 | `Tests.ProgramLogic.Knowledge.StoredTask.CellU` | inductive | 29 (tests 29) | D | keep· |  |
| 30 | `Tests.ProgramLogic.Knowledge.StoredTask.CellGF` | abbrev | 27 (tests 27) |  | keep· |  |
| 33 | `Tests.ProgramLogic.Knowledge.StoredTask.Base` | abbrev | 27 (tests 27) | D | keep· |  |
| 36 | `Tests.ProgramLogic.Knowledge.StoredTask.WProp` | abbrev | 19 (tests 19) |  | keep· |  |
| 39 | `Tests.ProgramLogic.Knowledge.StoredTask.cellInterp` | abbrev | 6 (tests 6) | D | keep· |  |
| 43 | `Tests.ProgramLogic.Knowledge.StoredTask.cellInterp_decBelow` | theorem | 1 (tests 1) | D | keep· |  |
| 49 | `Tests.ProgramLogic.Knowledge.StoredTask.cellInv` | abbrev | 10 (tests 10) |  | keep· |  |
| 55 | `Tests.ProgramLogic.Knowledge.StoredTask.cellInv_acc` | theorem | 3 (tests 3) |  | keep· |  |
| 61 | `Tests.ProgramLogic.Knowledge.StoredTask.floor_cellInv` | theorem | 0 | D | drop | a limit restated, for which the test imports `Limits/` (E12) |
| 66 | `Tests.ProgramLogic.Knowledge.StoredTask.tasks` | abbrev | 6 (tests 6) |  | keep· |  |
| 74 | `Tests.ProgramLogic.Knowledge.StoredTask.tasks_atRank` | theorem | 1 (tests 1) | D | keep· |  |
| 81 | `Tests.ProgramLogic.Knowledge.StoredTask.isTask` | def | 3 (tests 3) | D | keep· |  |
| 84 | `Tests.ProgramLogic.Knowledge.StoredTask.fits_isTask` | theorem | 0 | D | keep· |  |
| 89 | `Tests.ProgramLogic.Knowledge.StoredTask.gwp_run_cell_of` | theorem | 1 (tests 1) |  | keep· |  |
| 106 | `Tests.ProgramLogic.Knowledge.StoredTask.gwp_run_cell` | theorem | 1 (tests 1) |  | keep· |  |
| 115 | `Tests.ProgramLogic.Knowledge.StoredTask.knot` | def | 1 (tests 1) |  | keep· |  |
| 118 | `Tests.ProgramLogic.Knowledge.StoredTask.storeSelf` | def | 1 (tests 1) |  | keep· |  |
| 121 | `Tests.ProgramLogic.Knowledge.StoredTask.knot_isTask` | theorem | 0 | D | decide | both assume the handle of the cell and the file never allocates it: allocate and close, or point to `Examples/StoredTask.lean` (E21) |
| 126 | `Tests.ProgramLogic.Knowledge.StoredTask.storeSelf_isTask` | theorem | 0 | D | decide | both assume the handle of the cell and the file never allocates it: allocate and close, or point to `Examples/StoredTask.lean` (E21) |

## `Tests/ProgramLogic/WeakestPre/BackEdge.lean` — 49 lines, 1 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 27 | `Tests.ProgramLogic.WeakestPre.BackEdge.loop_pwp` | theorem | 0 | D | drop | at an injective context its hypothesis says the program never returns, and the plain bind proves it (E20, check C26); the only user of `pwp_pcoind` |

## `Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean` — 247 lines, 17 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 29 | `Tests.ProgramLogic.WeakestPre.HeapLangBasic.seq` | def | 2 (tests 2) |  | keep· |  |
| 32 | `Tests.ProgramLogic.WeakestPre.HeapLangBasic.seq_pwp` | theorem | 0 |  | keep· |  |
| 47 | `Tests.ProgramLogic.WeakestPre.HeapLangBasic.seq_twp` | theorem | 0 |  | keep· |  |
| 64 | `Tests.ProgramLogic.WeakestPre.HeapLangBasic.loop` | def | 1 (tests 1) |  | keep· |  |
| 67 | `Tests.ProgramLogic.WeakestPre.HeapLangBasic.loopProg` | def | 3 (tests 3) | D | keep· |  |
| 70 | `Tests.ProgramLogic.WeakestPre.HeapLangBasic.loopProg_step` | theorem | 2 (tests 2) |  | keep· |  |
| 73 | `Tests.ProgramLogic.WeakestPre.HeapLangBasic.loop_pwp` | theorem | 0 | D | keep· |  |
| 76 | `Tests.ProgramLogic.WeakestPre.HeapLangBasic.countUp` | def | 1 (tests 1) |  | keep· |  |
| 79 | `Tests.ProgramLogic.WeakestPre.HeapLangBasic.countUp_pwp` | theorem | 0 |  | keep· |  |
| 91 | `Tests.ProgramLogic.WeakestPre.HeapLangBasic.loop_twp_false` | theorem | 0 | D | keep· |  |
| 112 | `Tests.ProgramLogic.WeakestPre.HeapLangBasic.countdown` | def | 1 (tests 1) |  | merge | the same program and proof as `Tests/Interface/Total.lean` (E21) |
| 116 | `Tests.ProgramLogic.WeakestPre.HeapLangBasic.countdown_twp` | theorem | 0 |  | merge | the same program and proof as `Tests/Interface/Total.lean` (E21) |
| 146 | `Tests.ProgramLogic.WeakestPre.HeapLangBasic.par` | def | 1 (tests 1) |  | merge | conditional on a world no file provides; `Tests/Interface/Par.lean` closes the same program (E20, E21) |
| 149 | `Tests.ProgramLogic.WeakestPre.HeapLangBasic.par_pwp` | theorem | 0 |  | merge | conditional on a world no file provides; `Tests/Interface/Par.lean` closes the same program (E20, E21) |
| 199 | `Tests.ProgramLogic.WeakestPre.HeapLangBasic.stored_update_run` | theorem | 0 | D | move | a test of the model (`invAt_alloc_dep`, `invAt_of_tagAt`), no program: `Tests/Model/Inv/` (E22) |
| 225 | `Tests.ProgramLogic.WeakestPre.HeapLangBasic.load` | def | 1 (tests 1) |  | merge | quantified over a world its conclusion does not mention; `Tests/Interface/Adequacy.lean` has the closed form (E20, E21) |
| 228 | `Tests.ProgramLogic.WeakestPre.HeapLangBasic.load_safe` | theorem | 0 |  | merge | quantified over a world its conclusion does not mention; `Tests/Interface/Adequacy.lean` has the closed form (E20, E21) |

## `Tests/ProgramLogic/WeakestPre/HiddenLibrary.lean` — 185 lines, 17 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 26 | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.incr` | def | 4 (tests 4) |  | keep· |  |
| 29 | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.read` | def | 4 (tests 4) | D | keep· |  |
| 32 | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.client` | def | 3 (tests 3) |  | keep· |  |
| 40 | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.incrSpec` | abbrev | 3 (tests 3) |  | decide | call specifications written field by field where `CallSpec.triples` at `Unit` gives them: say why, or use it |
| 53 | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.readSpec` | abbrev | 3 (tests 3) |  | decide | call specifications written field by field where `CallSpec.triples` at `Unit` gives them: say why, or use it |
| 68 | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.counterSpec` | abbrev | 3 (tests 3) |  | keep· |  |
| 71 | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.client_spec` | theorem | 1 (tests 1) | D | keep· |  |
| 97 | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.WProp` | abbrev | 3 (tests 3) |  | keep· |  |
| 100 | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.libNames` | abbrev | 5 (tests 5) |  | merge | the even names and their infinity, proved a second time (`Tests/Model/Ghost/Worlds.lean`); a `Namespace` has the instance |
| 103 | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.clientNames` | abbrev | 1 (tests 1) |  | merge | the even names and their infinity, proved a second time (`Tests/Model/Ghost/Worlds.lean`); a `Namespace` has the instance |
| 106 | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.libNames_infiniteNames` | instance | 1 (tests 1) |  | merge | the even names and their infinity, proved a second time (`Tests/Model/Ghost/Worlds.lean`); a `Namespace` has the instance |
| 111 | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.counterBody` | abbrev | 3 (tests 3) |  | keep· |  |
| 114 | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.counterInv` | abbrev | 2 (tests 2) |  | keep· |  |
| 119 | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.counter_step` | theorem | 1 (tests 1) | D | keep· |  |
| 160 | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.main` | def | 2 (tests 2) |  | keep· |  |
| 163 | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.main_closed` | theorem | 1 (tests 1) | D | keep· |  |
| 179 | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.main_safe` | theorem | 0 | D | keep· |  |

## `Tests/ProgramLogic/WeakestPre/Nested.lean` — 97 lines, 1 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 37 | `Tests.ProgramLogic.WeakestPre.Nested.nested` | theorem | 2 (tests 2) | D | keep· |  |

## `Tests/ProgramLogic/WeakestPre/OrdinalHeap.lean` — 114 lines, 11 declarations

| Line | Declaration | Kind | Users | D | Verdict | Note |
|---:|---|---|---|---|---|---|
| 25 | `Tests.ProgramLogic.WeakestPre.OrdinalHeap.WProp` | abbrev | 7 (tests 7) |  | keep· |  |
| 33 | `Tests.ProgramLogic.WeakestPre.OrdinalHeap.hasRank_emp_ofNat` | theorem | 4 (tests 4) |  | keep· |  |
| 36 | `Tests.ProgramLogic.WeakestPre.OrdinalHeap.mark` | def | 6 (tests 6) |  | keep· |  |
| 41 | `Tests.ProgramLogic.WeakestPre.OrdinalHeap.mark_persistent` | instance | 1 (tests 1) |  | keep· |  |
| 44 | `Tests.ProgramLogic.WeakestPre.OrdinalHeap.hasRank_mark` | instance | 1 (tests 1) |  | keep· |  |
| 48 | `Tests.ProgramLogic.WeakestPre.OrdinalHeap.counterBody` | abbrev | 2 (tests 2) |  | keep· |  |
| 52 | `Tests.ProgramLogic.WeakestPre.OrdinalHeap.hasRank_counterBody` | instance | 1 (tests 1) |  | keep | by `hasRank_exists` of `Tests/Model/Ranks/Omega.lean`, which belongs in the library (E3) |
| 60 | `Tests.ProgramLogic.WeakestPre.OrdinalHeap.counter` | def | 2 (tests 2) |  | keep· |  |
| 63 | `Tests.ProgramLogic.WeakestPre.OrdinalHeap.mark_alloc` | theorem | 1 (tests 1) |  | keep· |  |
| 69 | `Tests.ProgramLogic.WeakestPre.OrdinalHeap.counter_spec` | theorem | 1 (tests 1) | D | keep· |  |
| 105 | `Tests.ProgramLogic.WeakestPre.OrdinalHeap.counter_safe` | theorem | 0 | D | keep· |  |

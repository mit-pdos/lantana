# Declarations: `Prelude/`, `Model/`, `IProp.lean`

Columns: **Users** = declarations that mention it, by part (kernel level, `example`s included). **Reach**: `C` in the closure of the case studies and libraries (`Examples/`, `HeapLang/Lib/`); `I` only in the closure of the interface (`HeapLang/Sig/`, `HeapLang/`, `ProofMode/`); `E` only of `Lib/` or `Extensions/`; `L` only of `Limits/`; `T` only of `Tests/`; `–` of nothing. **D** = cited in a document. **Verdict**: `keep`, `move`, `merge`, `drop`, `rename`, `test` (keep, but nothing exercises it), `decide` (depends on a finding of the report); a trailing `·` marks a verdict that is the default for the row's Reach and not a rule that names the declaration.


## `IProp.lean` — 26 lines, 1 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 19 | `iProp` | abbrev | 1004 (path 337, pm 6, ext 38, lib 110, hl 106, sig 15, hllib 59, examples 52, tests 253, limits 28) | C | D | keep· |  |

## `Model/Combined/KnownFits.lean` — 98 lines, 9 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 33 | `FitsAll` | def | 48 (path 25, ext 6, tests 17) | C | D | decide | the combination has no consumer on the user's side (T2) |
| 36 | `FitsAll.sInf` | theorem | 2 (path 2) | E | D | decide | the combination has no consumer on the user's side (T2) |
| 42 | `fits_generated` | theorem | 5 (path 5) | E | D | decide | the combination has no consumer on the user's side (T2) |
| 46 | `fits_known` | theorem | 3 (path 2, tests 1) | T | D | decide | the combination has no consumer on the user's side (T2) |
| 56 | `FitsAll.inf` | theorem | 1 (path 1) | T | D | decide | the combination has no consumer on the user's side (T2) |
| 60 | `fits_knownAt` | theorem | 1 (tests 1) | T | D | move | the combination at a cut: it uses `knownAt` and goes with `Cut.lean`, to `Extensions/Model/Combined/` (T10); one test uses it (T2) |
| 68 | `fits_pureImp` | theorem | 1 (path 1) | I | D | decide | the combination has no consumer on the user's side (T2) |
| 77 | `same_known_of_fitsAll` | theorem | 1 (tests 1) | T | D | decide | the combination has no consumer on the user's side (T2) |
| 81 | `storable_and_fits_known` | theorem | 1 (tests 1) | T | D | drop | a pair of its own hypotheses; its one user, the test `both_routes`, states the two facts itself |

## `Model/Formula/Binders.lean` — 106 lines, 8 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 22 | `Formula.TyOps` | structure | 27 (path 16, tests 11) | C | D | keep· |  |
| 31 | `Formula.TyOps.none` | def | 237 (sig 6, hllib 51, examples 74, tests 93, limits 13) | C |  | keep· |  |
| 34 | `Formula.Ty` | inductive | 262 (path 13, sig 6, hllib 50, examples 74, tests 106, limits 13) | C | D | keep· |  |
| 49 | `Formula.Ty.El` | def | 23 (path 6, sig 1, examples 4, tests 12) | C | D | keep· |  |
| 69 | `Formula.exists_uLift` | private theorem | 1 (path 1) | C |  | keep· |  |
| 75 | `Formula.forall_uLift` | private theorem | 1 (path 1) | C |  | keep· |  |
| 84 | `Formula.Code.existsData` | abbrev | 64 (path 2, hllib 29, examples 19, tests 14) | C | D | keep· |  |
| 92 | `Formula.Code.forallData` | abbrev | 25 (path 2, hllib 5, examples 5, tests 13) | C | D | keep· |  |

## `Model/Formula/Code.lean` — 83 lines, 7 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 24 | `Formula.Code` | structure | 280 (path 123, pm 2, ext 6, sig 19, hllib 3, examples 7, tests 88, limits 32) | C | D | keep· |  |
| 38 | `Formula.Code.ofForm` | abbrev | 2 (sig 1, examples 1) | C | D | keep· |  |
| 44 | `Formula.Code.native` | abbrev | 43 (path 24, ext 4, examples 1, tests 9, limits 5) | C | D | keep· |  |
| 50 | `Formula.Code.ofClaim` | abbrev | 46 (path 6, hllib 10, examples 20, tests 9, limits 1) | C | D | keep· |  |
| 56 | `Formula.Code.ask` | abbrev | 2 (tests 2) | T | D | keep· | tests only |
| 62 | `Formula.Code.node` | abbrev | 14 (path 8, examples 4, tests 2) | C | D | keep· |  |
| 71 | `Formula.Code.stated` | abbrev | 15 (path 12, examples 2, tests 1) | C | D | keep· |  |

## `Model/Formula/Connectives.lean` — 159 lines, 15 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 24 | `Formula.Side` | inductive | 13 (path 7, examples 3, tests 3) | C |  | keep· |  |
| 31 | `Formula.Connective` | inductive | 28 (path 17, examples 9, tests 1, limits 1) | C |  | keep· |  |
| 48 | `Formula.Connective.Pos` | def | 5 (path 1, examples 4) | C |  | keep· |  |
| 59 | `Formula.connectives` | abbrev | 49 (path 11, sig 5, examples 5, tests 27, limits 1) | C | D | keep· |  |
| 68 | `Formula.connectivesAlgebra` | def | 37 (path 10, sig 2, examples 4, tests 20, limits 1) | C | D | keep· |  |
| 88 | `Formula.Connectives` | class | 58 (path 30, sig 1, examples 4, tests 17, limits 6) | C | D | keep· |  |
| 100 | `Formula.connectives_algebraFor` | instance | 1 (tests 1) | T |  | move | goes with the declared families: `Extensions/` or drop (T8) |
| 110 | `Formula.Code.pure` | abbrev | 126 (path 2, hllib 17, examples 55, tests 40, limits 12) | C | D | keep· |  |
| 114 | `Formula.Code.sep` | abbrev | 128 (path 4, hllib 42, examples 47, tests 35) | C | D | keep· |  |
| 119 | `Formula.Code.wand` | abbrev | 6 (path 2, tests 3, limits 1) | L | D | keep· | limits only |
| 124 | `Formula.Code.or` | abbrev | 25 (path 2, hllib 17, tests 6) | C | D | keep· |  |
| 129 | `Formula.Code.box` | abbrev | 45 (path 2, hllib 5, examples 18, tests 18, limits 2) | C | D | keep· |  |
| 133 | `Formula.Code.forall` | abbrev | 4 (path 2, tests 2) | C | D | keep· |  |
| 137 | `Formula.Code.exists` | abbrev | 5 (path 2, tests 3) | C | D | keep· |  |
| 143 | `Formula.Code.bigSepL` | abbrev | 8 (path 2, hllib 4, tests 2) | C | D | keep· |  |

## `Model/Formula/Invariants.lean` — 126 lines, 16 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 37 | `Formula.Level.inv_acc` | theorem | 2 (path 1, limits 1) | C | D | keep· |  |
| 42 | `Formula.Level.inv_alloc_self` | theorem | 2 (path 1, limits 1) | C | D | keep· |  |
| 46 | `Formula.Level.inv_alloc` | theorem | 1 (path 1) | C | D | keep· |  |
| 57 | `Formula.Code.handle` | def | 48 (path 10, pm 2, sig 2, hllib 1, tests 23, limits 10) | C | D | keep· |  |
| 63 | `Formula.Code.handle_eq` | theorem | 13 (path 7, sig 2, tests 1, limits 3) | C |  | keep· |  |
| 67 | `Formula.Code.handle_persistent` | instance | 82 (pm 1, hllib 34, examples 18, tests 24, limits 5) | C |  | keep· |  |
| 70 | `HasRank.handle` | instance | 0 | – | D | test | instance that nothing selects |
| 74 | `Formula.Code.handle_acc` | theorem | 11 (pm 1, sig 1, tests 6, limits 3) | C | D | keep· |  |
| 78 | `Formula.Code.handle_alloc` | theorem | 12 (sig 1, tests 6, limits 5) | C | D | keep· |  |
| 82 | `Formula.Code.handle_alloc_self` | theorem | 1 (sig 1) | C | D | keep· |  |
| 86 | `Formula.Code.native_handle` | theorem | 0 | – | D | drop | no user |
| 94 | `Formula.handles` | abbrev | 44 (path 6, sig 5, tests 32, limits 1) | C | D | keep· |  |
| 99 | `Formula.handlesAlgebra` | def | 26 (path 3, sig 2, tests 21) | C | D | keep· |  |
| 104 | `Formula.Handles` | abbrev | 26 (path 3, sig 1, hllib 5, tests 16, limits 1) | C | D | keep· |  |
| 109 | `Formula.handles_algebraFor` | instance | 1 (tests 1) | T |  | move | goes with the declared families: `Extensions/` or drop (T8) |
| 114 | `Formula.Code.inv` | abbrev | 15 (path 2, tests 12, limits 1) | C | D | keep· |  |

## `Model/Formula/Meaning.lean` — 240 lines, 35 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 31 | `Formula.Code.ofProp` | abbrev | 134 (path 3, hllib 38, examples 45, tests 48) | C | D | keep· |  |
| 36 | `Formula.Code.coeDep_ofProp` | instance | 0 | – |  | keep | a coercion: its use is unfolded and leaves no kernel reference |
| 42 | `Formula.Code.Means` | class | 98 (path 19, pm 1, sig 27, hllib 36, examples 2, tests 13) | C | D | keep· |  |
| 48 | `Formula.Code.Means.pred` | instance | 6 (hllib 2, examples 2, tests 2) | C | D | keep· |  |
| 52 | `Formula.Code.Means.native` | instance | 0 | – | D | test | instance that no elaboration in the package selects |
| 55 | `Formula.Code.Means.ofProp` | instance | 77 (hllib 29, examples 27, tests 21) | C | D | keep· |  |
| 61 | `Formula.Code.Means.ofClaim` | instance | 26 (hllib 7, examples 14, tests 5) | C | D | keep· |  |
| 66 | `Formula.Code.Means.inv` | instance | 3 (tests 3) | T | D | keep· | tests only |
| 70 | `Formula.Code.Means.ite` | instance | 0 | – |  | test | instance that no elaboration in the package selects |
| 74 | `Formula.Code.Means.dite` | instance | 0 | – |  | test | instance that no elaboration in the package selects |
| 84 | `Formula.Code.Means.pure` | instance | 61 (hllib 13, examples 44, tests 4) | C | D | keep· |  |
| 87 | `Formula.Code.Means.sep` | instance | 72 (hllib 32, examples 29, tests 11) | C | D | keep· |  |
| 90 | `Formula.Code.Means.wand` | instance | 0 | – | D | test | instance that no elaboration in the package selects |
| 94 | `Formula.Code.Means.or` | instance | 23 (hllib 18, tests 5) | C | D | keep· |  |
| 97 | `Formula.Code.Means.box` | instance | 19 (hllib 3, examples 13, tests 3) | C | D | keep· |  |
| 102 | `Formula.Code.Means.forall` | instance | 0 | – | D | test | instance that no elaboration in the package selects |
| 106 | `Formula.Code.Means.exists` | instance | 0 | – | D | test | instance that no elaboration in the package selects |
| 110 | `Formula.Code.Means.bigSepL` | instance | 3 (hllib 3) | C | D | keep· |  |
| 129 | `Formula.Code.Means.existsData` | instance | 56 (hllib 30, examples 21, tests 5) | C | D | keep· |  |
| 133 | `Formula.Code.Means.forallData` | instance | 7 (hllib 3, examples 3, tests 1) | C | D | keep· |  |
| 150 | `Formula.HasCode` | class | 36 (path 15, hllib 12, tests 9) | C | D | keep· |  |
| 161 | `Formula.Code.ofHasCode` | def | 24 (path 10, examples 12, tests 2) | C | D | keep· |  |
| 166 | `Formula.Code.Means.ofHasCode` | instance | 10 (examples 8, tests 2) | C | D | keep· |  |
| 170 | `Formula.Code.coeDep_ofHasCode` | instance | 0 | – |  | keep | a coercion: its use is unfolded and leaves no kernel reference |
| 180 | `Formula.HasCode.ofRank` | instance | 1 (hllib 1) | C |  | keep· |  |
| 184 | `Formula.HasCode.handle` | instance | 5 (hllib 5) | C | D | keep· |  |
| 192 | `Formula.HasCode.pure` | instance | 5 (hllib 5) | C | D | keep· |  |
| 195 | `Formula.HasCode.sep` | instance | 5 (hllib 5) | C | D | keep· |  |
| 198 | `Formula.HasCode.and` | instance | 1 (hllib 1) | C | D | keep· |  |
| 204 | `Formula.HasCode.or` | instance | 0 | – | D | test | instance that no elaboration in the package selects |
| 207 | `Formula.HasCode.wand` | instance | 0 | – | D | test | instance that no elaboration in the package selects |
| 210 | `Formula.HasCode.box` | instance | 0 | – | D | test | instance that no elaboration in the package selects |
| 213 | `Formula.HasCode.bigSepL` | instance | 0 | – | D | test | instance that no elaboration in the package selects |
| 229 | `Formula.HasCode.exists` | instance | 6 (hllib 6) | C | D | keep· |  |
| 232 | `Formula.HasCode.forall` | instance | 0 | – | D | test | instance that no elaboration in the package selects |

## `Model/Formula/Single.lean` — 113 lines, 14 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 21 | `Formula.Signature.single` | abbrev | 65 (path 9, sig 10, examples 2, tests 44) | C | D | keep· |  |
| 25 | `Formula.FragmentIn.single` | instance | 140 (path 3, sig 5, examples 2, tests 97, limits 33) | C | D | keep· |  |
| 34 | `Formula.Claim.project` | def | 7 (path 7) | T | D | move | the one-fragment view of a theory: tests only: `Extensions/` (T8) |
| 40 | `Formula.Claim.project_inject` | theorem | 2 (path 2) | T |  | move | the one-fragment view of a theory: tests only: `Extensions/` (T8) |
| 45 | `Formula.Claim.inject_project` | theorem | 2 (path 2) | T |  | move | the one-fragment view of a theory: tests only: `Extensions/` (T8) |
| 53 | `Formula.extendLocal` | abbrev | 8 (path 8) | T | D | move | the one-fragment view of a theory: tests only: `Extensions/` (T8) |
| 58 | `Formula.extendLocal_inject` | theorem | 1 (path 1) | – |  | move | used by `restrictLocal_extendLocal` only: with it, to `Extensions/` (E21) |
| 62 | `Formula.restrictLocal_extendLocal` | theorem | 2 (path 2) | – | D | move | used by the bridge `callsView_valid` of `ProgramLogic/Formula/CallsAlone.lean` and by a dropped lemma: with the bridge, to `Extensions/` (E21) |
| 66 | `Formula.extendLocal_restrictLocal` | theorem | 2 (path 2) | T | D | move | the one-fragment view of a theory: tests only: `Extensions/` (T8) |
| 80 | `Formula.Validity.onLocal` | def | 7 (path 6, tests 1) | T | D | move | the one-fragment view of a theory: tests only: `Extensions/` (T8) |
| 88 | `Formula.Theory.restrictLocal_valid` | theorem | 3 (path 3) | T | D | move | the one-fragment view of a theory: tests only: `Extensions/` (T8) |
| 94 | `Formula.Theory.generated_restrictLocal` | theorem | 0 | – | D | drop | no user |
| 98 | `Formula.Theory.generated_extendLocal` | theorem | 0 | – | D | drop | no user |
| 105 | `Formula.Theory.restrictLocal_known` | theorem | 2 (path 1, tests 1) | T | D | move | the one-fragment view of a theory: tests only: `Extensions/` (T8) |

## `Model/Formula/Sum.lean` — 252 lines, 42 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 26 | `Formula.Signature.sum` | def | 45 (path 12, sig 11, tests 22) | C | D | keep· |  |
| 31 | `Formula.«term_⊕ₛ_»` | def | 0 |  |  | keep· |  |
| 33 | `Formula.FragmentIn.left` | instance | 20 (path 2, sig 5, tests 13) | C | D | keep· |  |
| 40 | `Formula.FragmentIn.right` | instance | 21 (path 2, sig 5, tests 14) | C | D | keep· |  |
| 44 | `Formula.Signature.none` | abbrev | 42 (path 6, sig 1, hllib 1, examples 26, tests 8) | C |  | keep· |  |
| 55 | `Formula.Algebras` | abbrev | 27 (path 12, sig 14, tests 1) | C |  | keep· |  |
| 61 | `Formula.Algebras.sum` | def | 20 (path 4, sig 2, tests 14) | C | D | keep· |  |
| 67 | `Formula.Algebras.single` | abbrev | 19 (path 2, sig 1, examples 1, tests 15) | C | D | keep· |  |
| 71 | `Formula.Algebras.none` | abbrev | 32 (path 2, hllib 1, examples 24, tests 5) | C |  | keep· |  |
| 75 | `Formula.AlgebraOf` | class | 7 (path 5, ext 1, sig 1) | C |  | keep· |  |
| 81 | `Formula.AlgebraOf.single` | instance | 13 (examples 1, tests 12) | C | D | keep· |  |
| 85 | `Formula.AlgebraOf.left` | instance | 8 (tests 8) | T | D | keep· | tests only |
| 90 | `Formula.AlgebraOf.right` | instance | 7 (tests 7) | T | D | keep· | tests only |
| 95 | `Formula.Level.ground_algebraIn` | instance | 9 (tests 9) | T | D | keep· | tests only |
| 108 | `Formula.Validities` | abbrev | 27 (path 17, sig 10) | C |  | keep· |  |
| 112 | `Formula.Validities.sum` | def | 21 (path 4, sig 3, tests 14) | C | D | keep· |  |
| 118 | `Formula.Validities.single` | abbrev | 44 (path 5, sig 2, tests 35, limits 2) | C | D | keep· |  |
| 122 | `Formula.Validities.none` | abbrev | 31 (path 2, hllib 1, examples 25, tests 3) | C |  | keep· |  |
| 126 | `Formula.Validities.theory` | abbrev | 11 (path 4, sig 1, tests 6) | C | D | keep· |  |
| 130 | `Formula.ValidityOf` | class | 6 (path 5, sig 1) | I |  | keep· | no case study or library reaches it |
| 135 | `Formula.ValidityOf.single` | instance | 17 (path 1, tests 14, limits 2) | L | D | keep· | limits only |
| 138 | `Formula.ValidityOf.left` | instance | 3 (tests 3) | T | D | keep· | tests only |
| 142 | `Formula.ValidityOf.right` | instance | 2 (tests 2) | T | D | keep· | tests only |
| 146 | `Formula.Validities.theory_validityIn` | instance | 15 (path 1, tests 12, limits 2) | L | D | keep· | limits only |
| 152 | `Formula.Validity.PreservesFitsAll` | class | 13 (path 10, sig 1, tests 2) | C |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 158 | `Formula.Validities.PreservesFitsAll` | class | 22 (path 5, sig 4, examples 10, tests 3) | C |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 164 | `Formula.Validities.PreservesFitsAll.single` | instance | 21 (sig 1, tests 20) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 168 | `Formula.Validities.PreservesFitsAll.none` | instance | 30 (hllib 1, examples 25, tests 4) | C |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 171 | `Formula.Validities.PreservesFitsAll.sum` | instance | 8 (sig 1, tests 7) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 178 | `Formula.Validities.theory_preservesFits` | instance | 20 (tests 20) | T | D | keep· | tests only |
| 194 | `Formula.AlgebraFor` | class | 6 (path 4, examples 1, tests 1) | C |  | move | the declared families: one test uses them: `Extensions/` or drop (T8) |
| 199 | `Formula.AlgebrasFor` | class | 21 (path 5, sig 1, examples 10, tests 5) | C |  | move | the declared families: one test uses them: `Extensions/` or drop (T8) |
| 204 | `Formula.AlgebrasFor.single` | instance | 4 (examples 1, tests 3) | C | D | move | the declared families: one test uses them: `Extensions/` or drop (T8) |
| 208 | `Formula.AlgebrasFor.none` | instance | 28 (hllib 1, examples 24, tests 3) | C |  | move | the declared families: one test uses them: `Extensions/` or drop (T8) |
| 211 | `Formula.AlgebrasFor.sum` | instance | 2 (tests 2) | T | D | move | the declared families: one test uses them: `Extensions/` or drop (T8) |
| 216 | `Formula.ValidityFor` | class | 6 (path 4, tests 2) | T |  | move | the declared families: one test uses them: `Extensions/` or drop (T8) |
| 220 | `Formula.ValiditiesFor` | class | 20 (path 5, sig 1, examples 10, tests 4) | C |  | move | the declared families: one test uses them: `Extensions/` or drop (T8) |
| 224 | `Formula.ValiditiesFor.single` | instance | 2 (tests 2) | T | D | move | the declared families: one test uses them: `Extensions/` or drop (T8) |
| 228 | `Formula.ValiditiesFor.none` | instance | 29 (hllib 1, examples 25, tests 3) | C |  | move | the declared families: one test uses them: `Extensions/` or drop (T8) |
| 231 | `Formula.ValiditiesFor.sum` | instance | 1 (tests 1) | T | D | move | the declared families: one test uses them: `Extensions/` or drop (T8) |
| 236 | `Formula.Level.declared` | abbrev | 1 (tests 1) | T | D | move | the declared families: one test uses them: `Extensions/` or drop (T8) |
| 242 | `Formula.Theory.declared` | abbrev | 2 (tests 2) | T | D | move | the declared families: one test uses them: `Extensions/` or drop (T8) |

## `Model/Formula/Syntax.lean` — 294 lines, 40 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 26 | `Formula.Fragment` | structure | 211 (path 100, ext 14, sig 9, examples 23, tests 64, limits 1) | C | D | keep· |  |
| 33 | `Formula.Signature` | structure | 546 (path 328, pm 2, ext 51, sig 33, examples 11, tests 105, limits 16) | C | D | keep· |  |
| 40 | `Formula.Form` | inductive | 585 (path 166, pm 2, ext 42, sig 34, hllib 68, examples 76, tests 176, limits 21) | C | D | keep· |  |
| 49 | `Formula.Args` | structure | 117 (path 50, ext 26, sig 1, examples 8, tests 31, limits 1) | C | D | keep· |  |
| 56 | `Formula.Claim` | abbrev | 45 (path 14, ext 19, tests 12) | C | D | keep· |  |
| 60 | `Formula.FragmentIn` | class | 261 (path 132, ext 35, sig 14, examples 10, tests 60, limits 10) | C | D | keep· |  |
| 70 | `Formula.Form.put` | def | 14 (path 5, examples 6, tests 2, limits 1) | C | D | keep· |  |
| 76 | `Formula.Form.native_ne_put` | theorem | 1 (limits 1) | L |  | keep· | limits only |
| 82 | `Formula.Claim.inject` | def | 225 (path 80, ext 30, sig 13, tests 75, limits 27) | C | D | keep· |  |
| 88 | `Formula.instCoeOutArgsFormClaimOfFragmentIn` | instance | 0 | – |  | keep | a coercion: its use is unfolded and leaves no kernel reference |
| 90 | `Formula.Claim.fst_inject` | theorem | 1 (path 1) | T |  | keep· | tests only |
| 96 | `Formula.Claim.inject_injective` | theorem | 3 (ext 2, tests 1) | E | D | keep· | Lib/Extensions only |
| 103 | `Formula.Claim.inject_ne` | theorem | 1 (tests 1) | T | D | keep· | tests only |
| 108 | `Formula.Form.ofClaim` | def | 6 (path 2, ext 1, tests 3) | C | D | keep· |  |
| 119 | `Formula.restrictLocal` | abbrev | 11 (path 8, tests 1, limits 2) | L | D | keep· | limits only |
| 125 | `Formula.Form.nativeLabel` | instance | 12 (path 2, tests 10) | T | D | keep· | tests only |
| 132 | `Formula.Algebra` | structure | 59 (path 25, ext 7, sig 3, examples 6, tests 18) | C | D | keep· |  |
| 143 | `Formula.Level` | structure | 411 (path 268, pm 2, ext 38, sig 3, tests 81, limits 19) | C | D | keep· |  |
| 163 | `Formula.Level.Fm` | abbrev | 90 (path 53, ext 7, sig 1, tests 19, limits 10) | C |  | keep· |  |
| 167 | `Formula.Level.Claim` | abbrev | 74 (path 36, ext 20, sig 1, tests 11, limits 6) | C | D | keep· |  |
| 171 | `Formula.Level.Know` | abbrev | 344 (path 141, pm 1, ext 23, sig 13, hllib 34, examples 51, tests 66, limits 15) | C | D | keep· |  |
| 175 | `Formula.Level.PredK` | abbrev | 64 (path 44, pm 1, ext 10, sig 7, hllib 1, tests 1) | C |  | keep· |  |
| 179 | `Formula.Level.Local` | abbrev | 99 (path 63, ext 9, sig 1, tests 21, limits 5) | C | D | keep· |  |
| 185 | `Formula.Level.eval` | def | 89 (path 50, ext 8, sig 2, examples 5, tests 13, limits 11) | C | D | keep· |  |
| 192 | `Formula.Level.eval_ofClaim` | theorem | 3 (path 1, ext 1, tests 1) | C | D | keep· |  |
| 195 | `Formula.Level.fits_eval` | theorem | 5 (path 3, ext 1, tests 1) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 202 | `Formula.AlgebraIn` | class | 36 (path 7, ext 1, sig 3, examples 5, tests 20) | C | D | keep· |  |
| 208 | `Formula.Level.reduce` | theorem | 3 (path 1, examples 1, limits 1) | C | D | keep· |  |
| 222 | `Formula.Level.interp` | def | 59 (path 12, ext 8, sig 6, tests 30, limits 3) | C | D | keep· |  |
| 228 | `Formula.Level.interp_self` | theorem | 11 (path 5, ext 1, sig 2, tests 1, limits 2) | C |  | keep· |  |
| 231 | `Formula.Level.interp_of_ne` | theorem | 7 (path 2, ext 1, tests 4) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 235 | `Formula.Level.stratified` | theorem | 4 (path 3, ext 1) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 242 | `Formula.Level.interp_native` | theorem | 5 (path 1, ext 1, tests 3) | E | D | keep· | Lib/Extensions only |
| 249 | `Formula.Level.interp_readsNative` | instance | 5 (tests 5) | T | D | keep· | tests only |
| 252 | `Formula.Level.dec` | abbrev | 274 (path 18, pm 1, ext 4, sig 19, hllib 68, examples 64, tests 81, limits 19) | C | D | keep· |  |
| 257 | `Formula.Level.bound` | abbrev | 283 (path 35, pm 1, ext 4, sig 20, hllib 68, examples 64, tests 71, limits 20) | C | D | keep· |  |
| 262 | `Formula.Level.fupdAt` | abbrev | 108 (path 14, pm 1, sig 3, hllib 19, examples 14, tests 38, limits 19) | C | D | keep· |  |
| 269 | `Formula.defaultRest` | def | 5 (path 2, ext 3) | C | D | keep· |  |
| 275 | `Formula.fits_defaultRest` | theorem | 2 (path 1, ext 1) | C |  | keep· |  |
| 284 | `Formula.Level.ground` | abbrev | 12 (path 2, sig 1, tests 9) | C | D | keep· |  |

## `Model/Formula/Theory.lean` — 178 lines, 27 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 29 | `Formula.Validity` | structure | 59 (path 40, sig 4, tests 15) | C | D | keep· |  |
| 34 | `Formula.Theory` | structure | 154 (path 95, ext 25, sig 2, tests 25, limits 7) | C | D | keep· |  |
| 41 | `Formula.Theory.valid` | def | 48 (path 35, ext 1, sig 2, tests 8, limits 2) | C | D | keep· |  |
| 45 | `Formula.Theory.Generated` | abbrev | 80 (path 34, ext 4, sig 10, tests 24, limits 8) | C | D | keep· |  |
| 49 | `Formula.Theory.known` | def | 172 (path 62, ext 25, sig 5, tests 68, limits 12) | C | D | keep· |  |
| 53 | `Formula.ValidityIn` | class | 38 (path 18, sig 4, tests 16) | C | D | keep· |  |
| 58 | `Formula.Theory.valid_inject` | theorem | 8 (path 8) | C | D | keep· |  |
| 74 | `Formula.Theory.generated_known` | theorem | 3 (path 2, sig 1) | C | D | keep· |  |
| 77 | `Formula.Theory.generated_true` | theorem | 3 (tests 1, limits 2) | L | D | merge | the rule at one more layer (T6) |
| 80 | `Formula.Theory.Generated.known_le` | theorem | 12 (path 3, ext 2, sig 1, tests 5, limits 1) | C | D | keep· |  |
| 84 | `Formula.Theory.Generated.known_le_valid` | theorem | 3 (path 2, limits 1) | C | D | keep· |  |
| 88 | `Formula.Theory.known_consistent` | theorem | 1 (path 1) | C | D | keep· |  |
| 91 | `Formula.Theory.known_cofix_map` | theorem | 3 (path 1, sig 2) | C | D | merge | the rule at one more layer (T6) |
| 97 | `Formula.Theory.known_intro` | theorem | 7 (path 6, ext 1) | C | D | merge | the rule at one more layer (T6) |
| 101 | `Formula.Theory.known_cofix` | theorem | 2 (path 2) | T | D | merge | the rule at one more layer (T6) |
| 105 | `Formula.Theory.mixed_intro` | theorem | 1 (tests 1) | T | D | merge | the rule at one more layer (T6) |
| 113 | `Formula.Theory.known_inject_cofix_map` | theorem | 0 | – | D | drop | no user; one of 17 statements of the rule (T6) |
| 121 | `Formula.Theory.known_inject_intro` | theorem | 7 (path 3, tests 4) | C | D | keep· |  |
| 127 | `Formula.Theory.known_inject_cofix` | theorem | 0 | – | D | drop | no user; one of 17 statements of the rule (T6) |
| 134 | `Formula.Theory.known_inject_elim` | theorem | 7 (path 3, tests 4) | C | D | keep· |  |
| 138 | `Formula.Theory.Generated.known_inject_le_valid` | theorem | 3 (path 3) | C | D | keep· |  |
| 147 | `Formula.Validity.PreservesFits` | def | 11 (path 7, tests 4) | C | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 151 | `Formula.Theory.PreservesFits` | class | 22 (path 6, ext 2, sig 1, tests 13) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 159 | `Formula.Theory.fits_valid` | theorem | 1 (path 1) | E | D | decide | the combination at a theory: Extensions and tests only (T2) |
| 163 | `Formula.Theory.fits_generated` | theorem | 1 (path 1) | E | D | decide | the combination at a theory: Extensions and tests only (T2) |
| 166 | `Formula.Theory.fits_known` | theorem | 7 (path 1, ext 2, tests 4) | E | D | decide | the combination at a theory: Extensions and tests only (T2) |
| 169 | `Formula.Theory.interp_known_stratified` | instance | 14 (tests 14) | T | D | decide | the combination at a theory: Extensions and tests only (T2) |

## `Model/Formula/Updates.lean` — 126 lines, 15 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 26 | `Formula.UpdateOp` | structure | 5 (path 5) | C | D | keep· |  |
| 34 | `Formula.updates` | abbrev | 56 (path 13, sig 10, tests 24, limits 9) | C | D | keep· |  |
| 37 | `Formula.storedUpdateClaim` | abbrev | 4 (path 2, tests 2) | I | D | decide | the stored update has no library and no case study (T8) |
| 49 | `Formula.Code.storedUpdateClaim` | abbrev | 15 (path 5, sig 3, tests 5, limits 2) | I | D | decide | the stored update has no library and no case study (T8) |
| 55 | `Formula.Code.storedUpdate` | abbrev | 14 (tests 10, limits 4) | L | D | decide | the stored update has no library and no case study (T8) |
| 65 | `Formula.updatesValidity` | def | 27 (path 8, sig 3, tests 14, limits 2) | C | D | keep· |  |
| 70 | `Formula.updatesValidity_preservesFits` | theorem | 3 (path 1, tests 2) | I | D | decide | the stored update has no library and no case study (T8) |
| 75 | `Formula.updatesValidity_preservesFitsAll` | instance | 4 (sig 1, tests 3) | I |  | decide | the stored update has no library and no case study (T8) |
| 79 | `Formula.updates_validityFor` | instance | 0 | – |  | move | goes with the declared families: `Extensions/` or drop (T8) |
| 82 | `Formula.Updates` | abbrev | 15 (path 5, sig 1, tests 6, limits 3) | I | D | decide | the stored update has no library and no case study (T8) |
| 92 | `Formula.Theory.valid_storedUpdate` | theorem | 0 | – | D | decide | the stored update has no library and no case study (T8) |
| 96 | `Formula.Theory.storedUpdate_intro` | theorem | 7 (path 1, sig 1, tests 3, limits 2) | I | D | decide | the stored update has no library and no case study (T8) |
| 104 | `Formula.Theory.storedUpdate_elim` | theorem | 7 (sig 1, tests 5, limits 1) | I | D | decide | the stored update has no library and no case study (T8) |
| 110 | `Formula.Theory.storedUpdate_of_known` | theorem | 2 (tests 2) | T | D | decide | the stored update has no library and no case study (T8) |
| 116 | `Formula.Theory.Generated.storedUpdate_le_valid` | theorem | 1 (tests 1) | T | D | decide | the stored update has no library and no case study (T8) |

## `Model/Ghost/Base.lean` — 65 lines, 8 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 22 | `Component.base` | def | 86 (path 8, lib 52, hllib 15, tests 11) | C | D | keep· |  |
| 25 | `ownBase` | abbrev | 114 (path 11, lib 54, hl 3, hllib 15, tests 27, limits 4) | C | D | keep | one of nine ownership predicates (T9) |
| 28 | `fits_ownBase` | theorem | 2 (tests 2) | T | D | keep | law of an ownership predicate that only tests or extensions use (T9) |
| 31 | `HasRank.ownBase` | instance | 2 (tests 2) | T | D | keep | law of an ownership predicate that only tests or extensions use (T9) |
| 36 | `ownBaseIn` | abbrev | 13 (path 4, lib 8, hl 1) | C | D | keep | one of nine ownership predicates (T9) |
| 39 | `fits_ownBaseIn` | theorem | 3 (path 1, lib 2) | C | D | keep | one of nine ownership predicates (T9) |
| 42 | `HasRank.ownBaseIn` | instance | 3 (path 1, lib 2) | C | D | keep | one of nine ownership predicates (T9) |
| 53 | `ownBase_pair` | theorem | 1 (lib 1) | C |  | keep | one of nine ownership predicates (T9) |

## `Model/Ghost/In.lean` — 167 lines, 20 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 25 | `Component.point` | def | 31 (path 28, tests 3) | C | D | keep· |  |
| 49 | `GProd` | abbrev | 19 (path 2, sig 5, tests 12) | C | D | keep· |  |
| 52 | `GhostIn` | abbrev | 113 (path 84, sig 2, tests 27) | C | D | keep· |  |
| 62 | `ownIn` | abbrev | 16 (path 16) | C | D | keep | one of nine ownership predicates (T9) |
| 68 | `fits_ownIn` | theorem | 4 (path 4) | C | D | keep | one of nine ownership predicates (T9) |
| 71 | `not_fits_ownIn` | theorem | 1 (path 1) | T | D | move | a negative result: `Limits/Model/` (M2) |
| 74 | `ord_unit_of_ownIn_holds_sect` | theorem | 1 (path 1) | L |  | keep | law of an ownership predicate that only tests or extensions use (T9) |
| 82 | `HasRank.ownIn` | instance | 1 (path 1) | T | D | keep | law of an ownership predicate that only tests or extensions use (T9) |
| 90 | `World.ghostIn` | def | 14 (path 14) | C | D | keep· |  |
| 94 | `World.ghostIn_op` | theorem | 1 (path 1) | E |  | keep | law of an ownership predicate that only tests or extensions use (T9) |
| 99 | `World.ghostIn_valid_iff` | theorem | 1 (path 1) | – |  | drop | used only by `ownGhostIn_valid`, dropped too |
| 103 | `World.base_op_ghostIn_valid_iff` | theorem | 1 (path 1) | C |  | keep· |  |
| 108 | `World.ghostIn_eq_op_point` | theorem | 2 (path 2) | C |  | keep· |  |
| 124 | `World.valid_of_ghostIn_op_point` | theorem | 1 (path 1) | C |  | keep· |  |
| 134 | `ownGhostIn` | def | 10 (path 10) | C |  | keep | one of nine ownership predicates (T9) |
| 137 | `ownGhostIn_op` | theorem | 1 (path 1) | E |  | keep | law of an ownership predicate that only tests or extensions use (T9) |
| 143 | `ownGhostIn_valid` | theorem | 0 | – |  | drop | no user |
| 147 | `ownGhostIn_split` | theorem | 1 (path 1) | C |  | keep | one of nine ownership predicates (T9) |
| 154 | `ownGhostIn_ownIn_valid` | theorem | 2 (path 2) | C |  | keep | one of nine ownership predicates (T9) |
| 158 | `fits_ownGhostIn` | theorem | 1 (path 1) | I |  | keep | one of nine ownership predicates (T9) |

## `Model/Ghost/Labels.lean` — 191 lines, 32 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 24 | `Over` | abbrev | 254 (path 93, sig 5, tests 149, limits 7) | C | D | keep· |  |
| 31 | `LabelAt` | abbrev | 242 (path 155, pm 3, ext 1, sig 1, tests 73, limits 9) | C | D | keep· |  |
| 35 | `Label` | abbrev | 495 (path 267, pm 6, ext 5, hl 90, tests 121, limits 6) | C |  | keep· |  |
| 44 | `dec` | def | 100 (path 18, pm 2, sig 1, tests 76, limits 3) | C | D | keep· |  |
| 48 | `Stratified` | class | 33 (path 8, ext 1, tests 24) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 55 | `dec_mk` | theorem | 0 | – |  | drop | no user |
| 57 | `fits_dec` | theorem | 2 (path 2) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 61 | `DecBelow` | class | 27 (path 18, tests 9) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 67 | `DecBelow.dec_of_fits` | theorem | 3 (path 1, tests 2) | T | D | keep· | tests only |
| 70 | `DecBelow.of_stratified` | instance | 23 (path 2, tests 21) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 73 | `Storable` | def | 31 (path 21, sig 1, tests 9) | I | D | keep· | no case study or library reaches it |
| 78 | `storable_label` | theorem | 0 | – | D | drop | no user |
| 80 | `fits_of_storable` | theorem | 0 | – | D | drop | no user |
| 88 | `NativeLabel` | class | 68 (path 14, pm 1, tests 52, limits 1) | I | D | keep· | no case study or library reaches it |
| 99 | `ReadsNative` | class | 40 (path 9, pm 1, tests 29, limits 1) | I | D | keep· | no case study or library reaches it |
| 107 | `ReadsNative.read_repr` | theorem | 5 (path 3, tests 1, limits 1) | I | D | keep· | no case study or library reaches it |
| 110 | `storable_of_fits` | theorem | 8 (path 3, tests 5) | T | D | keep· | tests only |
| 116 | `NativeOnly` | abbrev | 59 (path 6, tests 46, limits 7) | L | D | move | a toy label type: used by tests and limits only; a fixture, not theory (M4) |
| 119 | `NativeOnly.nativeLabel` | instance | 18 (path 2, tests 16) | T | D | move | a toy label type: used by tests and limits only; a fixture, not theory (M4) |
| 125 | `nativeOnlyInterp` | def | 21 (path 4, tests 15, limits 2) | L |  | move | a toy label type: used by tests and limits only; a fixture, not theory (M4) |
| 128 | `nativeOnlyInterp_readsNative` | instance | 11 (path 1, tests 10) | T |  | move | a toy label type: used by tests and limits only; a fixture, not theory (M4) |
| 132 | `nativeOnlyInterp_stratified` | instance | 0 | – |  | move | a toy label type: used by tests and limits only; a fixture, not theory (M4) |
| 136 | `storable_nativeOnlyInterp_iff` | theorem | 2 (tests 2) | T | D | move | a toy label type: used by tests and limits only; a fixture, not theory (M4) |
| 143 | `WithNative` | abbrev | 49 (path 7, tests 42) | T | D | move | a toy label type: used by tests and limits only; a fixture, not theory (M4) |
| 146 | `WithNative.nativeLabel` | instance | 9 (path 2, tests 7) | T | D | move | a toy label type: used by tests and limits only; a fixture, not theory (M4) |
| 153 | `WithNative.extend` | def | 15 (path 6, tests 9) | T | D | move | a toy label type: used by tests and limits only; a fixture, not theory (M4) |
| 161 | `WithNative.extend_inl` | theorem | 0 | – |  | move | a toy label type: used by tests and limits only; a fixture, not theory (M4) |
| 164 | `WithNative.extend_inr` | theorem | 2 (tests 2) | T | D | move | a toy label type: used by tests and limits only; a fixture, not theory (M4) |
| 167 | `WithNative.extend_readsNative` | instance | 7 (path 1, tests 6) | T |  | move | a toy label type: used by tests and limits only; a fixture, not theory (M4) |
| 169 | `WithNative.extend_stratified` | instance | 1 (tests 1) | T |  | move | a toy label type: used by tests and limits only; a fixture, not theory (M4) |
| 174 | `DecBelow.extend_of_fits` | theorem | 2 (tests 2) | T | D | move | a toy label type: used by tests and limits only; a fixture, not theory (M4) |
| 180 | `WithNative.storable_extend_iff` | theorem | 0 | – | D | move | a toy label type: used by tests and limits only; a fixture, not theory (M4) |

## `Model/Ghost/Named.lean` — 86 lines, 11 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 21 | `GNamed` | abbrev | 171 (path 65, sig 5, tests 101) | C | D | keep· |  |
| 29 | `own` | abbrev | 22 (path 15, tests 7) | I | D | keep | one of nine ownership predicates (T9) |
| 35 | `fits_own` | theorem | 1 (path 1) | T | D | keep | law of an ownership predicate that only tests or extensions use (T9) |
| 39 | `not_fits_own` | theorem | 1 (path 1) | T | D | move | a negative result: `Limits/Model/` (M2) |
| 43 | `HasRank.own` | instance | 2 (tests 2) | T | D | keep | law of an ownership predicate that only tests or extensions use (T9) |
| 55 | `ownBaseNamed` | abbrev | 78 (path 5, lib 46, hllib 23, tests 4) | C | D | keep | one of nine ownership predicates (T9) |
| 59 | `fits_ownBaseNamed` | theorem | 1 (tests 1) | T | D | keep | law of an ownership predicate that only tests or extensions use (T9) |
| 63 | `HasRank.ownBaseNamed` | instance | 25 (lib 6, hllib 17, examples 1, tests 1) | C | D | keep | one of nine ownership predicates (T9) |
| 67 | `ownBaseNamed_alloc_strong` | theorem | 5 (path 1, lib 4) | E |  | keep | law of an ownership predicate that only tests or extensions use (T9) |
| 73 | `ownBaseNamed_alloc_cofinite` | theorem | 0 | – |  | drop | no user |
| 78 | `ownBaseNamed_alloc` | theorem | 7 (lib 4, hllib 3) | C |  | keep | one of nine ownership predicates (T9) |

## `Model/Ghost/Saved.lean` — 420 lines, 64 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 26 | `SavedF` | abbrev | 153 (path 62, sig 5, tests 86) | C |  | keep· |  |
| 36 | `saved` | def | 50 (path 47, tests 3) | I |  | move | reached only through `Sig.savedProp…`, which no library or example uses: `Extensions/` (M3) |
| 44 | `saved_persistent` | instance | 2 (path 2) | T |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 47 | `saved_op` | theorem | 4 (path 4) | T |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 52 | `saved_fractional` | instance | 1 (path 1) | – |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 56 | `asFractional_saved` | instance | 0 | – |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 63 | `saved_alloc_strong` | theorem | 3 (path 3) | – |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 69 | `saved_alloc_cofinite` | theorem | 0 | – |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 73 | `saved_alloc_dep` | theorem | 2 (path 1, tests 1) | I |  | move | reached only through `Sig.savedProp…`, which no library or example uses: `Extensions/` (M3) |
| 77 | `saved_alloc` | theorem | 2 (path 2) | I |  | move | reached only through `Sig.savedProp…`, which no library or example uses: `Extensions/` (M3) |
| 81 | `saved_valid` | theorem | 2 (path 2) | – |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 84 | `saved_valid_2` | theorem | 2 (path 2) | T |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 90 | `saved_agree` | theorem | 1 (path 1) | – |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 93 | `combineSepGives_saved` | instance | 4 (path 4) | T |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 98 | `combineSepAs_saved` | instance | 0 | – |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 105 | `saved_persist` | theorem | 2 (path 2) | T |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 108 | `saved_unpersist` | theorem | 2 (path 2) | – |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 114 | `saved_update` | theorem | 2 (path 2) | I |  | move | reached only through `Sig.savedProp…`, which no library or example uses: `Extensions/` (M3) |
| 118 | `saved_update_2` | theorem | 3 (path 3) | I |  | move | reached only through `Sig.savedProp…`, which no library or example uses: `Extensions/` (M3) |
| 124 | `saved_update_halves` | theorem | 0 | – |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 129 | `fits_saved` | theorem | 4 (path 2, tests 2) | T |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 133 | `not_fits_saved` | theorem | 2 (tests 2) | T |  | move | a negative result: `Limits/Model/` (M2) |
| 141 | `savedProp` | def | 39 (path 20, sig 1, tests 18) | I | D | move | reached only through `Sig.savedProp…`, which no library or example uses: `Extensions/` (M3) |
| 147 | `savedProp_intro` | private theorem | 6 (path 6) | I |  | move | reached only through `Sig.savedProp…`, which no library or example uses: `Extensions/` (M3) |
| 150 | `savedProp_persistent` | instance | 6 (tests 6) | T |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 153 | `savedProp_op` | theorem | 1 (path 1) | T |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 171 | `savedProp_fractional` | instance | 1 (path 1) | T |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 176 | `asFractional_savedProp` | instance | 1 (tests 1) | T |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 182 | `savedProp_alloc_strong` | theorem | 1 (path 1) | – |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 188 | `savedProp_alloc_cofinite` | theorem | 0 | – |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 192 | `savedProp_alloc` | theorem | 4 (path 1, sig 1, tests 2) | I | D | move | reached only through `Sig.savedProp…`, which no library or example uses: `Extensions/` (M3) |
| 197 | `savedProp_alloc_native` | theorem | 5 (tests 5) | T | D | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 201 | `savedProp_valid` | theorem | 0 | – |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 204 | `savedProp_valid_2` | theorem | 1 (path 1) | T |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 213 | `savedProp_agree` | theorem | 6 (tests 6) | T | D | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 216 | `savedProp_persist` | theorem | 1 (tests 1) | T |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 219 | `savedProp_unpersist` | theorem | 0 | – |  | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 223 | `savedProp_update` | theorem | 2 (sig 1, tests 1) | I | D | move | reached only through `Sig.savedProp…`, which no library or example uses: `Extensions/` (M3) |
| 229 | `savedProp_update_2` | theorem | 1 (path 1) | I |  | move | reached only through `Sig.savedProp…`, which no library or example uses: `Extensions/` (M3) |
| 252 | `savedProp_update_halves` | theorem | 1 (sig 1) | I |  | move | reached only through `Sig.savedProp…`, which no library or example uses: `Extensions/` (M3) |
| 257 | `fits_savedProp` | theorem | 2 (path 1, tests 1) | T | D | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 260 | `HasRank.savedProp` | instance | 4 (tests 4) | T | D | move | saved propositions have no library and no case study: `Extensions/` (M3) |
| 264 | `not_fits_savedProp` | theorem | 0 | – | D | move | a negative result: `Limits/Model/` (M2) |
| 280 | `FunLabels` | abbrev | 27 (path 20, tests 7) | T |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3); the world `ThreeGF` of that test loses the component |
| 291 | `savedPred` | def | 19 (path 18, tests 1) | T | D | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3); used only by `HasRank.savedPred`, `asFractional_savedPred`, `fits_savedPred` and 15 more, dropped too, and by 1 `example` of `Tests/Model/Ghost/Worlds.lean` |
| 297 | `savedPred_intro` | private theorem | 6 (path 6) | T |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3); used only by `savedPred_alloc`, `savedPred_alloc_strong`, `savedPred_op` and 3 more, dropped too |
| 302 | `exists_funLabel` | private theorem | 4 (path 4) | T |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3); used only by `savedPred_alloc`, `savedPred_alloc_strong`, `savedPred_update` and 1 more, dropped too |
| 306 | `savedPred_persistent` | instance | 1 (tests 1) | T |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3); used only by 1 `example` of `Tests/Model/Ghost/Worlds.lean` |
| 309 | `savedPred_op` | theorem | 1 (path 1) | – |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3); used only by `savedPred_fractional`, dropped too |
| 327 | `savedPred_fractional` | instance | 1 (path 1) | – |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3); used only by `asFractional_savedPred`, dropped too |
| 332 | `asFractional_savedPred` | instance | 0 | – |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3) |
| 338 | `savedPred_alloc_strong` | theorem | 1 (path 1) | – |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3); used only by `savedPred_alloc_cofinite`, dropped too |
| 344 | `savedPred_alloc_cofinite` | theorem | 0 | – |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3) |
| 348 | `savedPred_alloc` | theorem | 1 (tests 1) | T |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3); used only by 1 `example` of `Tests/Model/Ghost/Worlds.lean` |
| 353 | `savedPred_valid` | theorem | 0 | – |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3) |
| 356 | `savedPred_valid_2` | theorem | 1 (path 1) | T |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3); used only by `savedPred_agree`, dropped too |
| 365 | `savedPred_agree` | theorem | 1 (tests 1) | T | D | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3); used only by 1 `example` of `Tests/Model/Ghost/Worlds.lean` |
| 368 | `savedPred_persist` | theorem | 0 | – |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3) |
| 371 | `savedPred_unpersist` | theorem | 0 | – |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3) |
| 375 | `savedPred_update` | theorem | 0 | – |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3) |
| 381 | `savedPred_update_2` | theorem | 1 (path 1) | – |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3); used only by `savedPred_update_halves`, dropped too |
| 404 | `savedPred_update_halves` | theorem | 0 | – |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3) |
| 409 | `fits_savedPred` | theorem | 1 (path 1) | T |  | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3); used only by `HasRank.savedPred`, dropped too |
| 412 | `HasRank.savedPred` | instance | 1 (tests 1) | T | D | drop | saved predicates: one `example` in one test uses them; a copy of the saved-proposition laws (M3); used only by 1 `example` of `Tests/Model/Ghost/Worlds.lean` |

## `Model/Inv/Bound.lean` — 186 lines, 30 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 23 | `NSet` | def | 1228 (path 472, pm 14, ext 23, hl 91, sig 54, hllib 80, examples 79, tests 365, limits 50) | C | D | keep· |  |
| 31 | `NSet.instLawfulSet` | instance | 367 (path 188, pm 10, ext 15, hl 1, sig 5, hllib 19, examples 14, tests 96, limits 19) | C |  | keep· |  |
| 45 | `NSet.univ` | def | 1 (path 1) | C | D | keep· |  |
| 48 | `NSet.instTop` | instance | 421 (path 60, pm 1, ext 1, hl 20, sig 8, hllib 67, examples 65, tests 164, limits 35) | C |  | keep· |  |
| 51 | `NSet.mem_univ` | theorem | 5 (path 3, pm 1, tests 1) | C |  | keep· |  |
| 54 | `NSet.subset_univ` | theorem | 99 (path 2, ext 1, hllib 20, examples 25, tests 46, limits 5) | C |  | keep· |  |
| 57 | `NSet.singleton_subset` | theorem | 4 (path 3, tests 1) | C |  | keep· |  |
| 60 | `NSet.subset_diff_of_disjoint` | theorem | 6 (tests 6) | T |  | keep· | tests only |
| 67 | `Name` | abbrev | 1295 (path 471, pm 14, ext 23, hl 91, sig 58, hllib 80, examples 79, tests 424, limits 55) | C | D | keep· |  |
| 70 | `InfiniteNames` | class | 32 (path 12, pm 1, tests 18, limits 1) | C | D | keep· |  |
| 75 | `InfiniteNames.univ` | instance | 17 (tests 12, limits 5) | L | D | keep· | limits only |
| 78 | `IName` | abbrev | 66 (path 62, tests 4) | C | D | keep· |  |
| 81 | `Bound` | inductive | 693 (path 333, pm 8, ext 15, hl 90, sig 1, hllib 8, examples 8, tests 221, limits 9) | C | D | keep· |  |
| 88 | `instTopBound` | instance | 24 (path 4, tests 15, limits 5) | E |  | keep· | Lib/Extensions only |
| 93 | `below` | def | 38 (path 38) | C | D | keep· |  |
| 101 | `mem_below_rank` | theorem | 7 (path 7) | C |  | keep· |  |
| 104 | `below_top` | theorem | 0 | – |  | drop | no user |
| 107 | `below_mono` | theorem | 3 (path 3) | E |  | keep | support of `fupd_mono_bound`, whose clients are in `Extensions/` and tests (M5) |
| 117 | `RankIn` | class | 107 (path 27, pm 2, hllib 8, examples 8, tests 61, limits 1) | C | D | keep· |  |
| 124 | `RankIn.top` | instance | 14 (path 3, tests 11) | E | D | keep· | Lib/Extensions only |
| 126 | `RankIn.rank` | instance | 124 (path 3, sig 1, hllib 34, examples 31, tests 54, limits 1) | C | D | keep· |  |
| 129 | `RankIn.lt` | theorem | 8 (path 5, tests 3) | C | D | keep· |  |
| 132 | `RankIn.of_le` | theorem | 1 (path 1) | T | D | keep· | tests only |
| 137 | `RankIn.of_mem` | theorem | 1 (path 1) | E |  | keep· | Lib/Extensions only |
| 151 | `BoundLe` | class | 24 (path 16, tests 8) | E | D | keep | support of `fupd_mono_bound`, whose clients are in `Extensions/` and tests (M5) |
| 158 | `BoundLe.refl` | instance | 2 (path 2) | E |  | keep | support of `fupd_mono_bound`, whose clients are in `Extensions/` and tests (M5) |
| 160 | `BoundLe.top` | instance | 5 (path 2, tests 3) | T | D | keep | support of `fupd_mono_bound`, whose clients are in `Extensions/` and tests (M5) |
| 162 | `BoundLe.rank` | instance | 2 (tests 2) | T | D | keep | support of `fupd_mono_bound`, whose clients are in `Extensions/` and tests (M5) |
| 165 | `BoundLe.of_rankIn` | instance | 5 (tests 5) | T | D | keep | support of `fupd_mono_bound`, whose clients are in `Extensions/` and tests (M5) |
| 173 | `BoundLe.succ_of_rankIn` | instance | 2 (tests 2) | T |  | keep | support of `fupd_mono_bound`, whose clients are in `Extensions/` and tests (M5) |

## `Model/Inv/Cells.lean` — 171 lines, 30 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 26 | `Cell` | abbrev | 161 (path 46, sig 4, tests 101, limits 10) | C | D | keep | the enabled token is stored at every rank and used at rank zero (T10) |
| 34 | `Cell.fresh` | def | 17 (path 17) | C |  | keep· |  |
| 37 | `Cell.tag` | def | 22 (path 22) | C |  | keep· |  |
| 40 | `Cell.dis` | def | 6 (path 6) | C |  | keep· |  |
| 43 | `Cell.en` | def | 8 (path 8) | C | D | keep· |  |
| 46 | `Cell.instCoreIdTag` | instance | 2 (path 2) | C |  | keep· |  |
| 48 | `Cell.tag_op_tag` | theorem | 1 (path 1) | L |  | keep· | limits only |
| 50 | `Cell.tag_agree` | theorem | 2 (path 2) | C |  | keep· |  |
| 54 | `Cell.eq_of_tag_inc_tag` | theorem | 1 (path 1) | L |  | keep· | limits only |
| 60 | `Cell.not_tag_ord_unit` | theorem | 3 (path 3) | L |  | keep· | limits only |
| 63 | `Cell.not_valid_fresh_op_tag` | theorem | 2 (path 2) | C |  | keep· |  |
| 65 | `Cell.not_valid_fresh_op_fresh` | theorem | 1 (path 1) | – |  | keep | used only by `fresh_wsat` of `Model/Inv/Limits.lean`, a negative result: limits only once that file moves (M2) |
| 67 | `Cell.not_valid_dis_op_dis` | theorem | 1 (path 1) | C |  | keep· |  |
| 69 | `Cell.not_valid_en_op_en` | theorem | 1 (path 1) | C |  | keep· |  |
| 71 | `Cell.tag_valid` | theorem | 1 (path 1) | L |  | keep· | limits only |
| 73 | `Cell.fresh_op_en_valid` | theorem | 2 (path 2) | C |  | keep· |  |
| 75 | `Cell.fresh_update_tag` | theorem | 1 (path 1) | C |  | keep· |  |
| 84 | `Cells` | abbrev | 19 (path 19) | C | D | keep· |  |
| 87 | `Cells.instUCMRA` | instance | 417 (path 33, sig 2, tests 334, limits 48) | C |  | keep· |  |
| 96 | `Cells.single` | abbrev | 20 (path 20) | C | D | keep· |  |
| 101 | `Cells.en` | def | 10 (path 10) | C | D | keep· |  |
| 105 | `Cells.pend` | def | 8 (path 8) | C | D | keep· |  |
| 111 | `Cells.en_apply` | theorem | 3 (path 3) | C |  | keep· |  |
| 115 | `Cells.pend_apply` | theorem | 5 (path 5) | C |  | keep· |  |
| 118 | `Cells.en_union` | theorem | 1 (path 1) | C |  | keep· |  |
| 125 | `Cells.disjoint_of_valid_en` | theorem | 1 (path 1) | C |  | keep· |  |
| 131 | `Cells.pend_congr` | theorem | 3 (path 3) | C |  | keep· |  |
| 138 | `Cells.pend_union` | theorem | 1 (path 1) | E |  | keep | support of `fupd_mono_bound`, whose clients are in `Extensions/` and tests (M5) |
| 145 | `Cells.mem_of_valid_pend_op_tag` | theorem | 1 (path 1) | C |  | keep· |  |
| 153 | `Cells.pend_eq_op_single` | theorem | 1 (path 1) | C |  | keep· |  |

## `Model/Inv/FUpd.lean` — 330 lines, 38 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 26 | `fupd` | def | 445 (path 167, pm 3, ext 3, hl 16, sig 1, hllib 50, examples 39, tests 155, limits 11) | C | D | keep· |  |
| 31 | `fupd_eq` | theorem | 0 | – |  | drop | `rfl`; no user |
| 42 | `bupd_fupd` | theorem | 5 (path 5) | C |  | keep· |  |
| 49 | `fupd_intro` | theorem | 17 (path 15, hl 2) | C | D | keep· |  |
| 52 | `fupd_mono` | theorem | 61 (path 51, ext 3, tests 4, limits 3) | C |  | keep· |  |
| 55 | `fupd_trans` | theorem | 12 (path 11, ext 1) | C | D | keep· |  |
| 61 | `fupd_frame_right` | theorem | 15 (path 15) | C | D | keep· |  |
| 68 | `fupd_frame_left` | theorem | 8 (path 4, ext 3, tests 1) | C |  | keep· |  |
| 71 | `fupd_elim` | theorem | 7 (path 4, tests 2, limits 1) | C |  | keep· |  |
| 74 | `fupd_sep` | theorem | 1 (path 1) | C |  | keep· |  |
| 77 | `fupd_or` | theorem | 1 (path 1) | C |  | keep· |  |
| 80 | `fupd_exists` | theorem | 1 (path 1) | C |  | keep· |  |
| 84 | `fupd_mask_intro_subset` | theorem | 1 (path 1) | C |  | keep· |  |
| 95 | `fupd_mask_subset` | theorem | 7 (path 6, hl 1) | C | D | keep· |  |
| 98 | `fupd_ownE_diff` | theorem | 2 (path 1, limits 1) | L |  | keep· | limits only |
| 105 | `ownE_diff_fupd` | theorem | 1 (limits 1) | L |  | keep· | limits only |
| 120 | `fupd_pure_forall` | theorem | 1 (path 1) | C | D | keep· |  |
| 127 | `fupd_pure_keep` | theorem | 0 | – | D | drop | Iris's plain lemmas restricted to pure; no user |
| 134 | `fupd_pure_forall_keep` | theorem | 0 | – |  | drop | Iris's plain lemmas restricted to pure; no user |
| 151 | `fupd_mono_bound` | theorem | 2 (path 2) | E | D | keep | support of `fupd_mono_bound`, whose clients are in `Extensions/` and tests (M5) |
| 171 | `elimModal_fupd_fupd` | instance | 133 (path 28, pm 3, hl 2, hllib 18, examples 15, tests 59, limits 8) | C |  | keep | a proof-mode instance that proofs of the critical path select: it stays below them, in a file or under a heading of its own (M1) |
| 178 | `elimModal_fupd_bound` | instance | 1 (tests 1) | T | D | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |
| 186 | `elimModal_bupd_fupd` | instance | 26 (hl 7, hllib 7, tests 12) | C |  | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |
| 192 | `fromModal_fupd` | instance | 143 (path 26, pm 3, hl 12, hllib 24, examples 15, tests 57, limits 6) | C |  | keep | a proof-mode instance that proofs of the critical path select: it stays below them, in a file or under a heading of its own (M1) |
| 197 | `addModal_fupd` | instance | 0 | – |  | test | proof-mode instance that nothing selects: a test, or drop (M1) |
| 202 | `fromAssumption_fupd` | instance | 55 (hllib 16, examples 1, tests 38) | C |  | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |
| 207 | `fromPure_fupd` | instance | 73 (path 2, hllib 15, examples 26, tests 30) | C |  | keep | a proof-mode instance that proofs of the critical path select: it stays below them, in a file or under a heading of its own (M1) |
| 212 | `fromSep_fupd` | instance | 1 (path 1) | C |  | keep | a proof-mode instance that proofs of the critical path select: it stays below them, in a file or under a heading of its own (M1) |
| 217 | `fromOr_fupd` | instance | 1 (hllib 1) | C |  | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |
| 222 | `fromExists_fupd` | instance | 8 (hllib 6, examples 1, tests 1) | C |  | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |
| 228 | `elimAcc_fupd` | instance | 0 | – |  | test | proof-mode instance that nothing selects: a test, or drop (M1) |
| 253 | `intoWand_fupd_args` | instance | 43 (hllib 19, examples 18, tests 6) | C |  | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |
| 262 | `elimAcc_of_wp` | theorem | 4 (path 4) | C |  | move | the proof shared by the four `elimAcc_…` instances of the weakest preconditions: with them in `ProofMode/` (M1) |
| 290 | `MakeFUpd` | class | 4 (path 4) | C |  | move | the class of `frame_fupd` and its instances, which only the layers above the critical path select: `ProofMode/` (M1) |
| 295 | `makeFUpd_true` | instance | 9 (hllib 8, tests 1) | C |  | move | the class of `frame_fupd` and its instances, which only the layers above the critical path select: `ProofMode/` (M1) |
| 298 | `makeFUpd_default` | instance | 17 (hllib 14, examples 2, tests 1) | C |  | move | the class of `frame_fupd` and its instances, which only the layers above the critical path select: `ProofMode/` (M1) |
| 302 | `frame_fupd` | instance | 19 (hllib 15, examples 2, tests 2) | C |  | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |
| 318 | `fupd_mask_mono` | theorem | 8 (path 5, ext 3) | C |  | keep· |  |

## `Model/Inv/FUpdLe.lean` — 101 lines, 10 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 28 | `DecAgree` | def | 4 (path 3, limits 1) | E |  | move | the comparison of updates has no client on the user's side: `Extensions/` with `Above` (M5) |
| 35 | `fupd_congr_on` | theorem | 1 (path 1) | E | D | move | the comparison of updates has no client on the user's side: `Extensions/` with `Above` (M5) |
| 43 | `decAgree_dec` | theorem | 1 (path 1) | E |  | move | the comparison of updates has no client on the user's side: `Extensions/` with `Above` (M5) |
| 53 | `FUpdLe` | structure | 25 (path 22, ext 1, tests 1, limits 1) | E | D | move | the comparison of updates has no client on the user's side: `Extensions/` with `Above` (M5) |
| 67 | `FUpdLe.refl` | theorem | 4 (path 1, tests 3) | T |  | move | the comparison of updates has no client on the user's side: `Extensions/` with `Above` (M5) |
| 70 | `FUpdLe.trans` | theorem | 1 (path 1) | E | D | move | the comparison of updates has no client on the user's side: `Extensions/` with `Above` (M5) |
| 74 | `FUpdLe.of_decAgree` | theorem | 1 (path 1) | E |  | move | the comparison of updates has no client on the user's side: `Extensions/` with `Above` (M5) |
| 77 | `FUpdLe.invAt_acc` | theorem | 1 (limits 1) | L | D | move | the comparison of updates has no client on the user's side: `Extensions/` with `Above` (M5) |
| 90 | `fupdLe_below` | theorem | 4 (path 4) | E |  | move | the comparison of updates has no client on the user's side: `Extensions/` with `Above` (M5) |
| 93 | `fupdLe_below_dec` | theorem | 2 (ext 1, tests 1) | E | D | move | the comparison of updates has no client on the user's side: `Extensions/` with `Above` (M5) |

## `Model/Inv/Fits.lean` — 88 lines, 9 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 31 | `fits_tagAt` | theorem | 2 (path 2) | C |  | keep· |  |
| 34 | `fits_ownE` | theorem | 2 (path 2) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 37 | `fits_ownD` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 40 | `fits_pend` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 53 | `fits_wsatEntry` | private theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 57 | `fits_wsat` | theorem | 1 (path 1) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 62 | `fits_fupd_of_le` | theorem | 4 (path 4) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 67 | `fits_fupd` | theorem | 2 (path 1, tests 1) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 79 | `HasRank.fupd` | instance | 9 (tests 9) | T | D | decide | a native update under an invariant: tests only (T2) |

## `Model/Inv/Invariants.lean` — 198 lines, 16 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 28 | `invAt` | def | 58 (path 29, pm 2, sig 2, examples 2, tests 16, limits 7) | C | D | keep· |  |
| 37 | `invAt_persistent` | instance | 47 (path 1, pm 2, tests 42, limits 2) | C |  | keep· |  |
| 40 | `fits_invAt` | theorem | 2 (path 1, tests 1) | C |  | keep· |  |
| 43 | `HasRank.invAt` | instance | 12 (path 2, examples 1, tests 9) | C | D | keep· |  |
| 47 | `invAt_of_tagAt` | theorem | 4 (path 3, tests 1) | C |  | keep· |  |
| 55 | `invAt_name` | theorem | 4 (tests 4) | T | D | keep· | tests only |
| 64 | `tagAt_acc` | private theorem | 1 (path 1) | C |  | keep· |  |
| 89 | `invAt_alloc_dep` | theorem | 2 (path 1, tests 1) | C | D | keep· |  |
| 106 | `invAt_alloc_self` | theorem | 4 (path 2, tests 2) | C | D | keep· |  |
| 115 | `invAt_alloc` | theorem | 6 (path 2, tests 4) | C | D | keep· |  |
| 119 | `invAt_acc` | theorem | 13 (path 3, pm 1, tests 9) | C | D | keep· |  |
| 134 | `invAt_alloc_open_dep` | theorem | 1 (path 1) | I | D | keep· | no case study or library reaches it |
| 162 | `invAt_alloc_open` | theorem | 1 (sig 1) | I | D | keep· | no case study or library reaches it |
| 176 | `invP` | abbrev | 43 (path 3, pm 1, tests 39) | I | D | keep | the invariant of a native proposition: the rule of the first foundation; tests and one instance use it |
| 183 | `invP_alloc` | theorem | 14 (tests 14) | T | D | keep | the invariant of a native proposition: the rule of the first foundation; tests and one instance use it |
| 188 | `invP_acc` | theorem | 17 (pm 1, tests 16) | I | D | keep | the invariant of a native proposition: the rule of the first foundation; tests and one instance use it |

## `Model/Inv/Limits.lean` — 137 lines, 10 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 31 | `World.tagPoint` | def | 6 (path 3, limits 3) | L |  | move | the file holds negative results only: `Limits/Model/` (M2) |
| 35 | `tagAt_holds_point` | theorem | 3 (path 1, limits 2) | L |  | move | the file holds negative results only: `Limits/Model/` (M2) |
| 38 | `tagAt_not_holds_unit` | theorem | 1 (path 1) | T |  | move | the file holds negative results only: `Limits/Model/` (M2) |
| 43 | `tagAt_not_holds_sect` | theorem | 1 (limits 1) | L |  | move | the file holds negative results only: `Limits/Model/` (M2) |
| 49 | `eq_of_tagAt_holds_point` | theorem | 2 (limits 2) | L |  | move | the file holds negative results only: `Limits/Model/` (M2) |
| 68 | `invAt_holds_cell` | theorem | 1 (path 1) | T |  | move | the file holds negative results only: `Limits/Model/` (M2) |
| 71 | `not_fits_invAt` | theorem | 2 (tests 2) | T | D | move | the file holds negative results only: `Limits/Model/` (M2) |
| 86 | `fresh_wsat` | private theorem | 1 (path 1) | – |  | move | the file holds negative results only: `Limits/Model/` (M2) |
| 109 | `not_fits_fupd_of_rankIn` | theorem | 1 (path 1) | – | D | move | the file holds negative results only: `Limits/Model/` (M2) |
| 130 | `not_fits_fupd_top` | theorem | 0 | – | D | move | the file holds negative results only: `Limits/Model/` (M2) |

## `Model/Inv/Ordinals.lean` — 93 lines, 13 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 26 | `instRankOrdinal` | instance | 1666 (path 384, pm 6, ext 48, lib 123, hl 107, sig 84, hllib 132, examples 131, tests 590, limits 61) | C |  | move | the rank instance of the ordinals and numeral reading: `Model/Tower/` (M8) |
| 36 | `NatLe` | class | 4 (path 4) | T | D | move | the rank instance of the ordinals and numeral reading: `Model/Tower/` (M8) |
| 43 | `NatLe.zero` | instance | 7 (tests 7) | T | D | move | the rank instance of the ordinals and numeral reading: `Model/Tower/` (M8) |
| 45 | `NatLe.succ` | instance | 7 (tests 7) | T | D | move | the rank instance of the ordinals and numeral reading: `Model/Tower/` (M8) |
| 50 | `OrdNat` | class | 9 (path 9) | T | D | move | the rank instance of the ordinals and numeral reading: `Model/Tower/` (M8) |
| 57 | `OrdNat.numeral` | instance | 15 (tests 15) | T |  | move | the rank instance of the ordinals and numeral reading: `Model/Tower/` (M8) |
| 61 | `OrdNat.ofNat` | instance | 7 (tests 7) | T |  | move | the rank instance of the ordinals and numeral reading: `Model/Tower/` (M8) |
| 63 | `OrdNat.zero` | instance | 11 (tests 11) | T | D | move | the rank instance of the ordinals and numeral reading: `Model/Tower/` (M8) |
| 65 | `OrdNat.succ` | instance | 18 (tests 18) | T | D | move | the rank instance of the ordinals and numeral reading: `Model/Tower/` (M8) |
| 72 | `RankLe.of_ordNat` | instance | 7 (tests 7) | T | D | move | the rank instance of the ordinals and numeral reading: `Model/Tower/` (M8) |
| 77 | `RankLe.le_omega` | instance | 11 (tests 11) | T |  | move | the rank instance of the ordinals and numeral reading: `Model/Tower/` (M8) |
| 80 | `RankIn.of_omega` | instance | 3 (tests 3) | T | D | move | the rank instance of the ordinals and numeral reading: `Model/Tower/` (M8) |
| 85 | `RankEq.of_ordNat` | instance | 6 (tests 6) | T | D | move | the rank instance of the ordinals and numeral reading: `Model/Tower/` (M8) |

## `Model/Inv/Soundness.lean` — 109 lines, 8 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 24 | `Pred.bupd_pure` | theorem | 1 (path 1) | C |  | move | a law of the basic update: `Model/Logic/BI.lean` (M9) |
| 33 | `Initial` | def | 7 (path 7) | C | D | keep· |  |
| 40 | `fupd_soundness_of_holds` | theorem | 5 (path 4, tests 1) | C | D | keep· |  |
| 58 | `initW` | private def | 2 (path 2) | C |  | keep· |  |
| 65 | `initW_valid` | private theorem | 1 (path 1) | C |  | keep· |  |
| 95 | `initial_ownBase` | theorem | 4 (path 1, hl 2, tests 1) | C | D | keep· |  |
| 99 | `fupd_soundness_mask` | theorem | 3 (path 2, limits 1) | L |  | keep | the soundness statement of the first foundation; the program logic uses `fupd_soundness_of_holds` |
| 103 | `fupd_soundness` | theorem | 7 (tests 6, limits 1) | L | D | keep | the soundness statement of the first foundation; the program logic uses `fupd_soundness_of_holds` |

## `Model/Inv/WSat.lean` — 381 lines, 40 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 28 | `RegF` | abbrev | 184 (path 36, sig 5, tests 136, limits 7) | C |  | merge | a second name for `Cells` |
| 31 | `InvIn` | class | 793 (path 457, pm 11, ext 37, hl 90, sig 3, examples 2, tests 175, limits 18) | C | D | keep· |  |
| 43 | `InvIn.refl` | instance | 223 (sig 1, tests 189, limits 33) | C |  | keep· |  |
| 45 | `InvIn.left` | instance | 23 (path 1, sig 1, tests 21) | C | D | keep· |  |
| 47 | `InvIn.right` | instance | 1 (tests 1) | T | D | keep· | tests only |
| 55 | `namesAt` | def | 12 (path 12) | C |  | keep· |  |
| 58 | `mem_namesAt` | theorem | 3 (path 3) | C |  | keep· |  |
| 66 | `pendAt` | def | 15 (path 15) | C |  | keep· |  |
| 72 | `pendAt_congr` | theorem | 1 (path 1) | C |  | keep· |  |
| 76 | `pendAt_union` | theorem | 1 (path 1) | E |  | keep | support of `fupd_mono_bound`, whose clients are in `Extensions/` and tests (M5) |
| 81 | `pendAt_eq_op_single` | theorem | 1 (path 1) | C |  | keep· |  |
| 90 | `pendAt_apply_fresh` | theorem | 1 (path 1) | – |  | keep | used only by `fresh_wsat` of `Model/Inv/Limits.lean`, a negative result: limits only once that file moves (M2) |
| 94 | `pendAt_of_ne` | theorem | 1 (path 1) | C |  | keep· |  |
| 107 | `tagAt` | def | 35 (path 29, tests 1, limits 5) | C | D | keep· |  |
| 111 | `ownE` | def | 34 (path 31, limits 3) | C | D | keep· |  |
| 116 | `ownD` | def | 13 (path 13) | C | D | keep· |  |
| 120 | `pend` | def | 20 (path 20) | C | D | keep· |  |
| 125 | `tagAt_persistent` | instance | 15 (path 13, tests 1, limits 1) | C |  | keep· |  |
| 131 | `tagAt_agree` | theorem | 2 (path 2) | C |  | keep· |  |
| 137 | `ownE_union` | theorem | 1 (path 1) | C |  | keep· |  |
| 142 | `ownE_disjoint` | theorem | 1 (path 1) | C |  | keep· |  |
| 145 | `ownE_diff_sep` | theorem | 5 (path 5) | C |  | keep· |  |
| 150 | `ownD_exclusive` | theorem | 1 (path 1) | C |  | keep· |  |
| 155 | `pend_congr` | theorem | 2 (path 2) | C |  | keep· |  |
| 159 | `pend_union` | theorem | 1 (path 1) | E |  | keep | support of `fupd_mono_bound`, whose clients are in `Extensions/` and tests (M5) |
| 165 | `pend_tag` | theorem | 2 (path 2) | C |  | keep· |  |
| 170 | `pend_alloc` | theorem | 2 (path 2) | C |  | keep· |  |
| 190 | `exists_fresh` | private theorem | 2 (path 2) | C |  | keep· |  |
| 199 | `wsatEntry` | abbrev | 13 (path 13) | C | D | keep· |  |
| 204 | `wsat` | def | 29 (path 29) | C | D | keep· |  |
| 212 | `wsat_intro` | theorem | 5 (path 5) | C |  | keep· |  |
| 224 | `wsat_of_pend` | theorem | 1 (path 1) | C |  | keep· |  |
| 232 | `tagAt_open` | theorem | 1 (path 1) | C |  | keep· |  |
| 252 | `tagAt_close` | theorem | 2 (path 2) | C |  | keep· |  |
| 272 | `wsat_cons` | private theorem | 2 (path 2) | C |  | keep· |  |
| 282 | `tagAt_alloc_dep` | theorem | 1 (path 1) | C | D | keep· |  |
| 301 | `tagAt_alloc_open` | theorem | 1 (path 1) | I |  | keep· | no case study or library reaches it |
| 322 | `wsat_mono_on` | theorem | 1 (path 1) | E |  | keep | support of `fupd_mono_bound`, whose clients are in `Extensions/` and tests (M5) |
| 331 | `wsat_congr_on` | theorem | 1 (path 1) | E |  | keep | support of `fupd_mono_bound`, whose clients are in `Extensions/` and tests (M5) |
| 336 | `wsat_union` | theorem | 1 (path 1) | E | D | keep | support of `fupd_mono_bound`, whose clients are in `Extensions/` and tests (M5) |

## `Model/Knowledge/BIKnowledge.lean` — 52 lines, 6 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 22 | `Lattice.generated_true` | theorem | 3 (path 2, limits 1) | L | D | keep· | limits only |
| 25 | `Lattice.known_elim_true` | theorem | 1 (tests 1) | T | D | keep· | tests only |
| 28 | `Lattice.known_cofix_map` | theorem | 4 (path 4) | C | D | merge | the rule at one more layer (T6) |
| 36 | `Lattice.known_intro` | theorem | 6 (path 4, tests 2) | C | D | merge | the rule at one more layer (T6) |
| 40 | `Lattice.known_cofix` | theorem | 3 (path 3) | L | D | merge | the rule at one more layer (T6) |
| 45 | `Lattice.known_equiv_forall` | theorem | 0 | – | D | drop | no user |

## `Model/Knowledge/Cut.lean` — 68 lines, 10 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 22 | `Lattice.cutAt` | def | 9 (path 8, ext 1) | E | D | move | no client on the user's side: `Extensions/Model/Knowledge/` (T10) |
| 25 | `Lattice.knownAt` | def | 16 (path 10, ext 4, tests 2) | E | D | move | no client on the user's side: `Extensions/Model/Knowledge/` (T10) |
| 30 | `Lattice.knownAt_le` | theorem | 3 (path 2, ext 1) | E | D | move | no client on the user's side: `Extensions/Model/Knowledge/` (T10) |
| 34 | `Lattice.knownAt_consistent` | theorem | 5 (path 3, ext 1, tests 1) | E | D | move | no client on the user's side: `Extensions/Model/Knowledge/` (T10) |
| 40 | `Lattice.le_knownAt` | theorem | 2 (path 1, ext 1) | E | D | move | no client on the user's side: `Extensions/Model/Knowledge/` (T10) |
| 44 | `Lattice.knownAt_self` | theorem | 2 (path 1, ext 1) | E | D | move | no client on the user's side: `Extensions/Model/Knowledge/` (T10) |
| 50 | `Lattice.consistent_iff_exists_knownAt` | theorem | 0 | – | D | move | no client on the user's side: `Extensions/Model/Knowledge/` (T10) |
| 53 | `Lattice.cutAt_top` | theorem | 1 (path 1) | – | D | move | no client on the user's side: `Extensions/Model/Knowledge/` (T10) |
| 58 | `Lattice.knownAt_top` | theorem | 0 | – | D | move | no client on the user's side: `Extensions/Model/Knowledge/` (T10) |
| 61 | `Lattice.knownAt_eq_apply` | theorem | 1 (ext 1) | E | D | move | no client on the user's side: `Extensions/Model/Knowledge/` (T10) |

## `Model/Knowledge/Knowledge.lean` — 133 lines, 19 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 27 | `Lattice.Consistent` | def | 10 (path 6, ext 4) | C | D | keep· |  |
| 31 | `Lattice.Generated` | inductive | 45 (path 33, ext 6, tests 6) | C | D | decide | the class of knowledges (T1) |
| 39 | `Lattice.known` | def | 41 (path 31, ext 5, tests 5) | C | D | decide | the class of knowledges (T1) |
| 42 | `Lattice.generated_known` | theorem | 7 (path 6, ext 1) | C | D | keep· |  |
| 44 | `Lattice.Generated.known_le` | theorem | 7 (path 5, ext 2) | C | D | keep· |  |
| 46 | `Lattice.Generated.known_le_apply` | theorem | 8 (path 7, ext 1) | C | D | keep· |  |
| 48 | `Lattice.known_consistent` | theorem | 10 (path 6, ext 1, tests 2, limits 1) | E | D | keep | the headline; the user's side reaches the fact through `Generated.known_le_apply` |
| 50 | `Lattice.Generated.mem` | theorem | 3 (path 2, ext 1) | E | D | rename | the induction principle of the class: `Generated.induction` (T1) |
| 56 | `Lattice.generated_top` | theorem | 1 (path 1) | L | D | keep· | limits only |
| 58 | `Lattice.known_coind` | theorem | 5 (path 3, ext 2) | C | D | keep· |  |
| 64 | `Lattice.le_known` | theorem | 2 (path 2) | T | D | keep | a part of Theorem 1 of the note; tests only |
| 67 | `Lattice.known_eq_sInf` | theorem | 1 (path 1) | T | D | keep | a part of Theorem 1 of the note; tests only |
| 71 | `Lattice.known_mem` | theorem | 1 (tests 1) | T | D | rename | the induction principle of the class: `Generated.induction` (T1) |
| 75 | `Lattice.known_eq_apply` | theorem | 0 | – | D | keep | no user; a statement of the note (Theorem 1, §1.1) |
| 78 | `Lattice.same_generated` | theorem | 1 (path 1) | T | D | keep | a part of Theorem 1 of the note; tests only |
| 91 | `Lattice.same_known` | theorem | 1 (path 1) | T | D | keep | a part of Theorem 1 of the note; tests only |
| 96 | `Lattice.Generated.comp` | theorem | 3 (path 3) | T | D | keep | a part of Theorem 1 of the note; tests only |
| 106 | `Lattice.known_comp` | theorem | 1 (path 1) | T | D | keep | a part of Theorem 1 of the note; tests only |
| 121 | `Lattice.exists_consistent_no_upper_bound` | theorem | 0 | – | D | keep | no user; a statement of the note (Theorem 1, §1.1) |

## `Model/Knowledge/Measure.lean` — 60 lines, 6 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 23 | `Lattice.pureImp` | def | 4 (path 4) | C | D | keep· |  |
| 26 | `Lattice.pureImp_le` | theorem | 2 (path 2) | C |  | keep· |  |
| 28 | `Lattice.le_pureImp` | theorem | 1 (path 1) | C |  | keep· |  |
| 38 | `Lattice.measured` | def | 3 (path 3) | C | D | keep· |  |
| 44 | `Lattice.le_of_le_measured` | theorem | 2 (path 2) | C | D | keep· |  |
| 51 | `Lattice.knownAt_measured_le` | theorem | 0 | – | D | move | no user; goes with `Cut.lean`: `Extensions/Model/Knowledge/` (T10) |

## `Model/Logic/BI.lean` — 175 lines, 14 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 21 | `Pred.instCOFE` | instance | 2 (path 2) | C |  | keep· |  |
| 23 | `Pred.emp_holds_core` | theorem | 1 (path 1) | C |  | keep· |  |
| 26 | `Pred.instBI` | instance | 1145 (path 432, pm 9, ext 48, lib 82, hl 63, sig 23, hllib 96, examples 65, tests 283, limits 44) | C | D | keep· |  |
| 118 | `Pred.instAffineOfIncOrd` | instance | 1 (path 1) | C |  | keep· |  |
| 121 | `Pred.instBIAffineOfIncOrd` | instance | 334 (path 110, pm 7, ext 12, lib 7, hl 29, sig 1, hllib 1, tests 152, limits 15) | C |  | keep· |  |
| 123 | `Pred.instBIPersistentlyForall` | instance | 0 | – |  | test | instance that nothing selects |
| 127 | `Pred.instBIPersistentlyExist` | instance | 186 (path 45, pm 1, ext 5, lib 1, hl 4, hllib 44, examples 28, tests 54, limits 4) | C |  | keep· |  |
| 133 | `Pred.instNonExpansiveBupd` | instance | 1 (path 1) | C |  | keep· |  |
| 136 | `Pred.instBIUpdate` | instance | 146 (path 45, lib 21, hl 2, hllib 21, examples 1, tests 55, limits 1) | C |  | keep· |  |
| 155 | `Pred.emp_entails_iff` | theorem | 6 (path 3, limits 3) | L |  | keep· | limits only |
| 158 | `Pred.exists_holds_of_bupd` | theorem | 1 (path 1) | – |  | merge | no user; `Pred.bupd_pure` of `Model/Inv/Soundness.lean` is the form that is used: one of the two, here (M9) |
| 163 | `Pred.pure_soundness` | theorem | 1 (path 1) | L |  | keep· | limits only |
| 166 | `Pred.bupd_soundness` | theorem | 0 | – |  | merge | no user; `Pred.bupd_pure` of `Model/Inv/Soundness.lean` is the form that is used: one of the two, here (M9) |
| 169 | `Pred.consistency` | theorem | 1 (limits 1) | L | D | keep· | limits only |

## `Model/Logic/Own.lean` — 376 lines, 52 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 24 | `UpdateV` | def | 16 (path 14, lib 2) | C | D | rename | `UpdateV` is `UpdateP` for validity with no index: say so in the name |
| 28 | `UpdateV.of_update` | theorem | 2 (path 1, limits 1) | C | D | rename | `UpdateV` is `UpdateP` for validity with no index: say so in the name |
| 31 | `UpdateV.of_updateP` | theorem | 1 (path 1) | E |  | keep· | Lib/Extensions only |
| 40 | `Pred.ownM_mono` | theorem | 1 (path 1) | C |  | keep | one of nine ownership predicates (T9) |
| 43 | `Pred.ownM_op` | theorem | 6 (path 5, limits 1) | C |  | keep | one of nine ownership predicates (T9) |
| 51 | `Pred.ownM_valid` | theorem | 4 (path 4) | C |  | keep | one of nine ownership predicates (T9) |
| 53 | `Pred.ownM_invalid` | theorem | 1 (limits 1) | L |  | keep | one of nine ownership predicates (T9) |
| 56 | `Pred.ownM_unit_emp` | theorem | 1 (path 1) | C |  | keep | one of nine ownership predicates (T9) |
| 58 | `Pred.persistently_ownM_core` | theorem | 1 (path 1) | C |  | keep· |  |
| 61 | `Pred.ownM_persistent` | instance | 1 (path 1) | C |  | keep | one of nine ownership predicates (T9) |
| 68 | `Pred.bupd_ownM_updateV` | theorem | 2 (path 1, limits 1) | C |  | keep· |  |
| 82 | `Component` | class | 309 (path 94, lib 90, sig 1, hllib 75, examples 8, tests 41) | C | D | keep | seven semantic fields; every instance is a product injection (T10) |
| 106 | `Component.refl` | instance | 60 (path 5, lib 5, hl 1, sig 1, examples 12, tests 36) | C |  | keep· |  |
| 115 | `Component.left` | instance | 27 (path 4, lib 3, sig 1, examples 5, tests 14) | C | D | keep· |  |
| 126 | `Component.right` | instance | 46 (path 2, lib 5, hl 1, sig 3, examples 5, tests 30) | C | D | keep· |  |
| 137 | `Component.comp` | def | 106 (path 32, lib 52, hllib 15, tests 7) | C | D | keep· |  |
| 150 | `Component.inj_ord_mono` | theorem | 1 (path 1) | C |  | keep· |  |
| 161 | `ownOf` | def | 41 (path 28, lib 9, tests 4) | C | D | keep | one of nine ownership predicates (T9) |
| 164 | `ownOf_mono` | theorem | 2 (path 2) | C | D | keep | one of nine ownership predicates (T9) |
| 166 | `ownOf_op` | theorem | 20 (path 9, lib 8, tests 3) | C | D | keep | one of nine ownership predicates (T9) |
| 171 | `ownOf_valid` | theorem | 9 (path 5, lib 3, tests 1) | C | D | keep | one of nine ownership predicates (T9) |
| 174 | `ownOf_updateV` | theorem | 4 (path 4) | C | D | keep | one of nine ownership predicates (T9) |
| 181 | `ownOf_updateV_eq` | theorem | 1 (path 1) | C |  | keep | one of nine ownership predicates (T9) |
| 184 | `ownOf_update` | theorem | 10 (path 3, lib 4, tests 3) | C |  | keep | one of nine ownership predicates (T9) |
| 187 | `ownOf_updateP` | theorem | 1 (lib 1) | E |  | keep | one of nine ownership predicates (T9) |
| 191 | `ownOf_persistent` | instance | 12 (path 2, lib 6, tests 4) | C |  | keep | one of nine ownership predicates (T9) |
| 193 | `ownOf_unit` | theorem | 5 (path 4, lib 1) | C |  | keep | one of nine ownership predicates (T9) |
| 198 | `ownOf_holds_inj` | theorem | 4 (path 4) | L |  | keep | one of nine ownership predicates (T9) |
| 201 | `ord_of_ownOf_holds` | theorem | 2 (path 2) | L |  | keep | one of nine ownership predicates (T9) |
| 204 | `ord_unit_of_ownOf_holds` | theorem | 3 (path 3) | T |  | keep | one of nine ownership predicates (T9) |
| 211 | `UpdateV.genMap_alloc` | theorem | 1 (path 1) | C |  | rename | `UpdateV` is `UpdateP` for validity with no index: say so in the name |
| 220 | `UpdateV.genMap_singleton` | theorem | 1 (path 1) | E |  | keep· | Lib/Extensions only |
| 243 | `ownNamed` | abbrev | 62 (path 24, lib 22, hllib 12, tests 4) | C | D | keep | one of nine ownership predicates (T9) |
| 247 | `ownNamed_mono` | theorem | 2 (lib 2) | C | D | keep | one of nine ownership predicates (T9) |
| 250 | `ownNamed_op` | theorem | 25 (path 11, lib 10, hllib 1, tests 3) | C |  | keep | one of nine ownership predicates (T9) |
| 255 | `ownNamed_valid` | theorem | 6 (path 3, lib 2, tests 1) | C |  | keep | one of nine ownership predicates (T9) |
| 258 | `ownNamed_valid_op` | theorem | 14 (path 1, lib 8, hllib 4, tests 1) | C | D | keep | one of nine ownership predicates (T9) |
| 262 | `ownNamed_alloc_strong` | theorem | 4 (path 4) | C |  | keep | one of nine ownership predicates (T9) |
| 271 | `ownNamed_alloc_cofinite` | theorem | 0 | – |  | drop | no user |
| 276 | `ownNamed_alloc` | theorem | 4 (path 2, tests 2) | C | D | keep | one of nine ownership predicates (T9) |
| 281 | `ownNamed_update` | theorem | 16 (path 4, lib 8, hllib 3, tests 1) | C |  | keep | one of nine ownership predicates (T9) |
| 284 | `ownNamed_update_op` | theorem | 6 (lib 4, hllib 1, tests 1) | C | D | keep | one of nine ownership predicates (T9) |
| 289 | `ownNamed_updateP` | theorem | 5 (path 1, lib 4) | E |  | keep | one of nine ownership predicates (T9) |
| 297 | `ownNamed_unit` | theorem | 2 (path 1, lib 1) | E |  | keep | one of nine ownership predicates (T9) |
| 308 | `intoSep_ownNamed` | instance | 6 (hllib 6) | C |  | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |
| 314 | `intoAnd_ownNamed` | instance | 0 | – |  | test | proof-mode instance that nothing selects: a test, or drop (M1) |
| 320 | `fromSep_ownNamed` | instance | 0 | – |  | test | proof-mode instance that nothing selects: a test, or drop (M1) |
| 326 | `combineSepAs_ownNamed` | instance | 2 (hllib 2) | C |  | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |
| 331 | `combineSepGives_ownNamed` | instance | 2 (hllib 2) | C |  | move | proof-mode instance that only the layers above the critical path select: `ProofMode/` (M1) |
| 345 | `ownOf_bigOpM` | theorem | 1 (lib 1) | C |  | keep | one of nine ownership predicates (T9) |
| 354 | `ownNamed_bigOpM` | theorem | 2 (lib 2) | E |  | keep | one of nine ownership predicates (T9) |
| 362 | `bigSepM_ownNamed` | theorem | 2 (lib 2) | E |  | keep | one of nine ownership predicates (T9) |

## `Model/Logic/Pred.lean` — 209 lines, 40 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 17 | `Pred` | structure | 451 (path 205, pm 3, ext 3, lib 31, hl 12, sig 1, hllib 45, examples 24, tests 105, limits 22) | C | D | keep· |  |
| 30 | `Pred.ext` | theorem | 7 (path 6, limits 1) | C |  | keep· |  |
| 30 | `Pred.ext_iff` | theorem | 0 | – |  | keep | generated by `@[ext]` |
| 39 | `Pred.Entails` | def | 1 (path 1) | C |  | keep· |  |
| 42 | `Pred.pure` | def | 2 (path 2) | C | D | keep· |  |
| 48 | `Pred.and` | def | 1 (path 1) | C | D | keep· |  |
| 54 | `Pred.or` | def | 1 (path 1) | C | D | keep· |  |
| 64 | `Pred.imp` | def | 1 (path 1) | C |  | keep· |  |
| 70 | `Pred.sForall` | def | 1 (path 1) | C |  | keep· |  |
| 76 | `Pred.sExists` | def | 1 (path 1) | C |  | keep· |  |
| 82 | `Pred.sep` | def | 1 (path 1) | C | D | keep· |  |
| 88 | `Pred.wand` | def | 1 (path 1) | C | D | keep· |  |
| 95 | `Pred.persistently` | def | 1 (path 1) | C |  | keep· |  |
| 101 | `Pred.later` | def | 1 (path 1) | C |  | keep | the later is `True` (T7) |
| 104 | `Pred.ownM` | def | 51 (path 33, tests 14, limits 4) | C |  | keep· |  |
| 110 | `Pred.emp` | def | 1 (path 1) | C | D | keep· |  |
| 113 | `Pred.bupd` | def | 1 (path 1) | C | D | keep· |  |
| 121 | `Pred.instBIBase` | instance | 1581 (path 589, pm 9, ext 52, lib 87, hl 102, sig 47, hllib 111, examples 74, tests 446, limits 64) | C |  | keep· |  |
| 135 | `Pred.instBUpd` | instance | 193 (path 79, lib 40, hl 7, sig 3, hllib 16, examples 1, tests 41, limits 6) | C |  | keep· |  |
| 139 | `Pred.entails_iff` | theorem | 0 | – |  | drop | no user |
| 141 | `Pred.bientails_iff` | theorem | 0 | – |  | drop | no user |
| 144 | `Pred.pure_holds` | theorem | 6 (path 5, limits 1) | C |  | keep· |  |
| 146 | `Pred.true_holds` | theorem | 2 (path 1, limits 1) | L |  | keep· | limits only |
| 149 | `Pred.false_holds` | theorem | 1 (limits 1) | L |  | keep· | limits only |
| 151 | `Pred.ownM_holds` | theorem | 5 (path 4, tests 1) | C |  | keep· |  |
| 153 | `Pred.emp_holds` | theorem | 1 (path 1) | C |  | keep· |  |
| 155 | `Pred.and_holds` | theorem | 4 (path 3, limits 1) | L |  | keep· | limits only |
| 158 | `Pred.or_holds` | theorem | 2 (path 1, limits 1) | C |  | keep· |  |
| 161 | `Pred.imp_holds` | theorem | 1 (path 1) | T |  | keep· | tests only |
| 164 | `Pred.sForall_holds` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 167 | `Pred.sExists_holds` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 170 | `Pred.forall_holds` | theorem | 2 (path 2) | C |  | keep· |  |
| 175 | `Pred.exists_holds` | theorem | 8 (path 5, tests 1, limits 2) | C |  | keep· |  |
| 179 | `Pred.sep_holds` | theorem | 4 (path 2, limits 2) | C | D | keep· |  |
| 183 | `Pred.wand_holds` | theorem | 4 (path 1, limits 3) | C |  | keep· |  |
| 187 | `Pred.persistently_holds` | theorem | 1 (path 1) | C |  | keep· |  |
| 190 | `Pred.affinely_holds` | theorem | 1 (path 1) | C |  | keep· |  |
| 194 | `Pred.intuitionistically_holds` | theorem | 0 | – |  | drop | no user |
| 198 | `Pred.later_holds` | theorem | 1 (path 1) | T | D | keep | the later is `True` (T7) |
| 201 | `Pred.bupd_holds` | theorem | 5 (path 2, limits 3) | C |  | keep· |  |

## `Model/Order/GPaco.lean` — 359 lines, 55 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 29 | `Lattice.pgfp` | def | 24 (path 24) | C |  | keep· |  |
| 32 | `Lattice.monotone_apply_sup` | theorem | 1 (path 1) | C |  | keep· |  |
| 35 | `Lattice.pgfp_coind` | theorem | 3 (path 3) | C |  | keep· |  |
| 37 | `Lattice.pgfp_bot` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 41 | `Lattice.pgfp_unfold` | theorem | 8 (path 8) | C |  | keep· |  |
| 44 | `Lattice.pgfp_monotone` | theorem | 2 (path 2) | C |  | keep· |  |
| 47 | `Lattice.pgfp_mono` | theorem | 2 (path 2) | C |  | keep· |  |
| 57 | `Lattice.rclo` | def | 34 (path 34) | C |  | keep· |  |
| 60 | `Lattice.le_rclo` | theorem | 7 (path 7) | C |  | keep· |  |
| 62 | `Lattice.rclo_ind` | theorem | 6 (path 6) | C |  | keep· |  |
| 64 | `Lattice.rclo_monotone` | theorem | 13 (path 13) | C |  | keep· |  |
| 67 | `Lattice.clo_rclo_le` | theorem | 3 (path 3) | C |  | keep· |  |
| 70 | `Lattice.rclo_rclo` | theorem | 3 (path 3) | C |  | keep· |  |
| 73 | `Lattice.clo_le_rclo` | theorem | 2 (path 2) | C |  | keep· |  |
| 76 | `Lattice.rclo_mono` | theorem | 1 (path 1) | – |  | drop | part of the ported API of paco with no user (M6); used only by `Lattice.gpaco_mono_clo`, dropped too |
| 87 | `Lattice.gpaco` | def | 48 (path 47, ext 1) | C | D | keep· |  |
| 91 | `Lattice.gupaco` | def | 25 (path 25) | C | D | keep· |  |
| 94 | `Lattice.monotone_apply_rclo` | theorem | 8 (path 8) | C |  | keep· |  |
| 97 | `Lattice.pgfp_le_gpaco` | theorem | 4 (path 4) | C |  | keep· |  |
| 100 | `Lattice.gupaco_eq_rclo` | theorem | 2 (path 2) | C |  | keep· |  |
| 105 | `Lattice.gpaco_monotone` | theorem | 7 (path 7) | C |  | keep· |  |
| 109 | `Lattice.gupaco_monotone` | theorem | 5 (path 5) | C |  | keep· |  |
| 112 | `Lattice.gpaco_mono` | theorem | 1 (path 1) | C |  | keep· |  |
| 115 | `Lattice.gpaco_mono_clo` | theorem | 0 | – |  | drop | part of the ported API of paco with no user (M6) |
| 120 | `Lattice.gpaco_base` | theorem | 11 (path 11) | C |  | keep· |  |
| 122 | `Lattice.gpaco_rclo` | theorem | 1 (path 1) | – |  | drop | part of the ported API of paco with no user (M6); used only by `Lattice.gpaco_clo`, dropped too |
| 124 | `Lattice.gpaco_clo` | theorem | 0 | – |  | drop | part of the ported API of paco with no user (M6) |
| 127 | `Lattice.gpaco_step_gen` | theorem | 4 (path 4) | C |  | keep· |  |
| 134 | `Lattice.gpaco_step` | theorem | 5 (path 5) | C |  | keep· |  |
| 137 | `Lattice.gpaco_gen_guard` | theorem | 0 | – |  | drop | part of the ported API of paco with no user (M6) |
| 140 | `Lattice.gpaco_final` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 145 | `Lattice.gfp_le_gpaco` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 149 | `Lattice.gpaco_unfold` | theorem | 3 (path 3) | C |  | keep· |  |
| 156 | `Lattice.gpaco_cofix` | theorem | 5 (path 5) | C | D | keep· |  |
| 169 | `Lattice.rclo_gpaco_le` | theorem | 3 (path 3) | C |  | keep· |  |
| 172 | `Lattice.clo_gpaco_le` | theorem | 7 (path 7) | C |  | keep· |  |
| 175 | `Lattice.gpaco_gupaco` | theorem | 6 (path 6) | C |  | keep· |  |
| 192 | `Lattice.gpaco_uclo` | theorem | 0 | – | D | drop | part of the ported API of paco with no user (M6) |
| 197 | `Lattice.gpaco_gpaco` | theorem | 1 (path 1) | E |  | keep· | Lib/Extensions only |
| 205 | `Lattice.gpaco_weaken` | theorem | 0 | – | D | drop | part of the ported API of paco with no user (M6) |
| 224 | `Lattice.gpaco_cofix_map` | theorem | 1 (path 1) | T | D | keep· | tests only |
| 237 | `Lattice.WCompatible` | structure | 9 (path 9) | C |  | keep· |  |
| 242 | `Lattice.wcompatible_sup` | theorem | 0 | – | D | drop | part of the ported API of paco with no user (M6) |
| 248 | `Lattice.rclo_compatible` | theorem | 2 (path 2) | C |  | keep· |  |
| 252 | `Lattice.gupaco_compatible` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 259 | `Lattice.gpaco_init` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 262 | `Lattice.gpaco_bot` | theorem | 2 (path 2) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 265 | `Lattice.gpaco_bot_unfold` | theorem | 0 | – | D | drop | part of the ported API of paco with no user (M6) |
| 270 | `Lattice.gpaco_bot_eq_step` | theorem | 1 (path 1) | C |  | keep· |  |
| 291 | `Lattice.rclo_le_of_adjoint` | theorem | 2 (path 2) | C | D | keep· |  |
| 297 | `Lattice.gpaco_sim` | theorem | 2 (path 2) | E | D | keep· | Lib/Extensions only |
| 318 | `Lattice.gpaco_bot_le_rclo_step` | theorem | 1 (path 1) | C | D | keep· |  |
| 323 | `Lattice.gpaco_bot_sim` | theorem | 2 (path 1, ext 1) | C | D | keep· |  |
| 340 | `Lattice.gpaco_le_gpaco` | theorem | 1 (path 1) | E | D | keep· | Lib/Extensions only |
| 345 | `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le` | theorem | 1 (path 1) | C | D | keep· |  |

## `Model/Order/Lattice.lean` — 272 lines, 55 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 18 | `Lattice.CompleteLattice` | class | 216 (path 174, ext 37, tests 3, limits 2) | C |  | keep· |  |
| 35 | `Lattice.Monotone` | def | 70 (path 62, ext 8) | C |  | keep· |  |
| 42 | `Lattice.bot` | def | 18 (path 17, ext 1) | C |  | keep | a second `⊥` is declared by `noHyp` in the program logic (P4) |
| 45 | `Lattice.instTop` | instance | 7 (path 6, ext 1) | E |  | keep· | Lib/Extensions only |
| 48 | `Lattice.sup` | def | 48 (path 48) | C |  | keep· |  |
| 51 | `Lattice.inf` | def | 18 (path 17, ext 1) | C | D | keep· |  |
| 54 | `Lattice.«term⊥»` | def | 0 |  |  | keep | a second `⊥` is declared by `noHyp` in the program logic (P4) |
| 55 | `Lattice.«term_⊔_»` | def | 0 |  |  | keep· |  |
| 56 | `Lattice.«term_⊓_»` | def | 0 |  |  | keep· |  |
| 58 | `Lattice.bot_le` | theorem | 6 (path 6) | C |  | keep· |  |
| 60 | `Lattice.le_top` | theorem | 3 (path 2, ext 1) | E |  | keep· | Lib/Extensions only |
| 62 | `Lattice.le_sup_left` | theorem | 16 (path 16) | C |  | keep· |  |
| 64 | `Lattice.le_sup_right` | theorem | 16 (path 16) | C |  | keep· |  |
| 66 | `Lattice.sup_le` | theorem | 18 (path 18) | C |  | keep· |  |
| 69 | `Lattice.sup_le_sup` | theorem | 4 (path 4) | C |  | keep· |  |
| 72 | `Lattice.sup_le_sup_left` | theorem | 2 (path 2) | C |  | keep· |  |
| 74 | `Lattice.sup_le_sup_right` | theorem | 8 (path 8) | C |  | keep· |  |
| 76 | `Lattice.bot_sup_eq` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 79 | `Lattice.sup_of_le_left` | theorem | 2 (path 2) | C |  | keep· |  |
| 82 | `Lattice.sup_idem` | theorem | 2 (path 2) | C |  | keep· |  |
| 84 | `Lattice.inf_le_left` | theorem | 4 (path 4) | C |  | keep· |  |
| 86 | `Lattice.inf_le_right` | theorem | 4 (path 4) | C |  | keep· |  |
| 88 | `Lattice.le_inf` | theorem | 6 (path 5, ext 1) | C |  | keep· |  |
| 91 | `Lattice.inf_of_le_left` | theorem | 2 (path 2) | E |  | keep· | Lib/Extensions only |
| 94 | `Lattice.inf_of_le_right` | theorem | 1 (path 1) | E |  | keep· | Lib/Extensions only |
| 101 | `Lattice.instProp` | instance | 11 (path 3, ext 3, tests 5) | E |  | keep· | Lib/Extensions only |
| 113 | `Lattice.prop_sInf_iff` | theorem | 1 (tests 1) | T |  | keep | tests only; unfolding lemmas of the two instances |
| 115 | `Lattice.instPi` | instance | 124 (path 101, ext 4, hl 6, tests 12, limits 1) | C |  | keep· |  |
| 127 | `Lattice.set_le_iff` | theorem | 2 (tests 2) | T |  | keep | tests only; unfolding lemmas of the two instances |
| 129 | `Lattice.sInf_comp` | theorem | 1 (path 1) | T |  | keep· | tests only |
| 140 | `Lattice.image` | def | 4 (path 4) | C |  | keep· |  |
| 146 | `Lattice.le_image` | theorem | 1 (path 1) | C |  | keep· |  |
| 148 | `Lattice.image_le_iff` | theorem | 2 (path 2) | C | D | keep· |  |
| 154 | `Lattice.instBI` | instance | 121 (path 101, ext 4, hl 6, tests 7, limits 3) | C | D | move | the part of the file that needs Iris: a file of its own (M6) |
| 173 | `Lattice.lfp` | def | 23 (path 15, ext 2, hl 6) | C | D | keep· |  |
| 176 | `Lattice.gfp` | def | 21 (path 17, ext 4) | C | D | keep· |  |
| 179 | `Lattice.lfp_ind` | theorem | 10 (path 9, ext 1) | C |  | keep· |  |
| 181 | `Lattice.gfp_coind` | theorem | 10 (path 8, ext 2) | C |  | keep· |  |
| 183 | `Lattice.lfp_fold` | theorem | 3 (path 3) | C |  | keep· |  |
| 186 | `Lattice.gfp_unfold_le` | theorem | 4 (path 3, ext 1) | C |  | keep· |  |
| 189 | `Lattice.lfp_unfold` | theorem | 3 (path 2, ext 1) | C |  | keep· |  |
| 192 | `Lattice.gfp_unfold` | theorem | 3 (path 2, ext 1) | C |  | keep· |  |
| 195 | `Lattice.lfp_ind_strong` | theorem | 2 (path 2) | C |  | keep· |  |
| 199 | `Lattice.gfp_coind_strong` | theorem | 0 | – |  | drop | a dual kept for symmetry; no user (M6) |
| 203 | `Lattice.lfp_mono` | theorem | 0 | – | D | drop | a dual kept for symmetry; no user (M6) |
| 206 | `Lattice.gfp_mono` | theorem | 1 (path 1) | C |  | keep· |  |
| 209 | `Lattice.gfp_const` | theorem | 1 (ext 1) | E |  | keep· | Lib/Extensions only |
| 219 | `Lattice.gfp_mem_of_sInf_closed` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 228 | `Lattice.lfp_mem_of_sSup_closed` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 245 | `Lattice.pi_le_iff_entails` | theorem | 3 (path 1, ext 2) | E |  | move | the part of the file that needs Iris: a file of its own (M6) |
| 247 | `Lattice.asEmpValid_le` | instance | 2 (path 1, ext 1) | C |  | move | the part of the file that needs Iris: a file of its own (M6) |
| 252 | `Lattice.pi_bot_eq` | theorem | 1 (path 1) | C |  | move | the part of the file that needs Iris: a file of its own (M6) |
| 255 | `Lattice.pi_top_eq` | theorem | 1 (path 1) | L |  | move | the part of the file that needs Iris: a file of its own (M6) |
| 258 | `Lattice.pi_sup_eq` | theorem | 0 | – |  | drop | a dual kept for symmetry; no user (M6) |
| 262 | `Lattice.pi_inf_eq` | theorem | 2 (path 2) | C |  | move | the part of the file that needs Iris: a file of its own (M6) |

## `Model/Tower/Fits.lean` — 307 lines, 50 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 24 | `IProp` | abbrev | 1115 (path 571, pm 5, ext 47, lib 11, hl 15, sig 17, hllib 46, examples 69, tests 296, limits 38) | C | D | keep· |  |
| 32 | `LivesBelow` | def | 5 (path 5) | C |  | keep· |  |
| 38 | `Fits` | def | 176 (path 130, ext 7, lib 2, examples 1, tests 35, limits 1) | C | D | keep | the hypothesis `✓ w` is redundant (T10) |
| 42 | `repr` | def | 69 (path 12, pm 1, ext 4, examples 8, tests 42, limits 2) | C | D | rename | generic name in the root namespace; `lift` shadows `repr`-style names of Lean (M7) |
| 48 | `lift` | def | 40 (path 20, ext 3, examples 4, tests 13) | C | D | rename | generic name in the root namespace; `lift` shadows `repr`-style names of Lean (M7) |
| 56 | `lift_holds` | theorem | 3 (path 2, ext 1) | C |  | keep· |  |
| 59 | `toPred_repr` | theorem | 3 (path 2, ext 1) | C |  | keep· |  |
| 63 | `Fits.holds_iff` | theorem | 1 (path 1) | C |  | keep· |  |
| 67 | `fits_iff_holds_sect_proj` | theorem | 1 (path 1) | C |  | keep· |  |
| 74 | `fits_lift` | theorem | 10 (path 9, ext 1) | C |  | keep· |  |
| 77 | `lift_repr` | theorem | 20 (path 4, ext 3, examples 8, tests 4, limits 1) | C | D | keep· |  |
| 83 | `repr_lift` | theorem | 1 (path 1) | – | D | keep | the characterization of `Fits`; no user: a statement of the theory, to be listed as one |
| 90 | `lift_inj` | theorem | 0 | – | D | keep | the characterization of `Fits`; no user: a statement of the theory, to be listed as one |
| 93 | `fits_iff_exists_lift` | theorem | 0 | – | D | keep | the characterization of `Fits`; no user: a statement of the theory, to be listed as one |
| 96 | `Fits.mono` | theorem | 13 (path 11, ext 1, tests 1) | C | D | keep· |  |
| 101 | `fits_pure` | theorem | 21 (path 11, examples 1, tests 9) | C |  | keep· |  |
| 104 | `fits_true` | theorem | 38 (path 20, ext 3, hl 1, examples 1, tests 9, limits 4) | C |  | keep· |  |
| 106 | `fits_false` | theorem | 3 (path 2, limits 1) | C |  | keep· |  |
| 108 | `fits_emp` | theorem | 5 (path 3, tests 1, limits 1) | C |  | keep· |  |
| 111 | `Fits.and` | theorem | 7 (path 6, tests 1) | T | D | keep· | tests only |
| 115 | `Fits.or` | theorem | 7 (path 5, examples 1, tests 1) | C | D | keep· |  |
| 119 | `Fits.imp` | theorem | 3 (path 2, tests 1) | T |  | keep· | tests only |
| 131 | `Fits.iff` | theorem | 1 (path 1) | T |  | keep· | tests only |
| 134 | `Fits.forall` | theorem | 6 (path 4, tests 2) | C | D | keep· |  |
| 138 | `Fits.exists` | theorem | 17 (path 9, examples 1, tests 7) | C | D | keep· |  |
| 143 | `Fits.sForall` | theorem | 3 (path 3) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 148 | `Fits.sExists` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 153 | `Fits.sep` | theorem | 19 (path 10, examples 1, tests 8) | C | D | keep· |  |
| 166 | `Fits.wand` | theorem | 8 (path 7, tests 1) | C | D | keep· |  |
| 180 | `Fits.wandIff` | theorem | 1 (path 1) | T |  | keep· | tests only |
| 183 | `Fits.persistently` | theorem | 2 (path 2) | C |  | keep· |  |
| 189 | `Fits.affinely` | theorem | 2 (path 2) | C |  | keep· |  |
| 192 | `Fits.intuitionistically` | theorem | 10 (path 3, tests 7) | C | D | keep· |  |
| 195 | `Fits.intuitionisticallyIf` | theorem | 0 | – |  | drop | no user |
| 200 | `fits_later` | theorem | 1 (path 1) | T |  | keep· | tests only |
| 203 | `Fits.bupd` | theorem | 2 (path 2) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 219 | `Fits.bigSepL_mem` | theorem | 2 (path 2) | C |  | keep· |  |
| 227 | `Fits.bigSepL` | theorem | 4 (path 4) | C | D | keep· |  |
| 231 | `Fits.bigSepM` | theorem | 1 (path 1) | – |  | test | no user, not even a test |
| 236 | `Fits.bigSepS` | theorem | 1 (path 1) | – |  | test | no user, not even a test |
| 246 | `fits_of_forall_not_holds` | theorem | 2 (path 2) | C |  | keep· |  |
| 249 | `sep_not_holds_of_left` | theorem | 1 (path 1) | C |  | keep· |  |
| 254 | `fits_pure_sep` | theorem | 2 (path 2) | C |  | keep· |  |
| 260 | `fits_pure_and` | theorem | 0 | – |  | drop | no user |
| 270 | `livesBelow_iff` | theorem | 3 (path 3) | C |  | keep· |  |
| 281 | `livesBelow_base` | theorem | 3 (path 3) | C |  | keep· |  |
| 284 | `livesBelow_point` | theorem | 2 (path 2) | C |  | keep· |  |
| 288 | `livesBelow_ghost` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 292 | `fits_ownM` | theorem | 6 (path 6) | C | D | keep· |  |
| 300 | `not_fits_of_point` | theorem | 5 (path 4, tests 1) | T | D | move | a negative result: `Limits/Model/` (M2) |

## `Model/Tower/FitsFix.lean` — 62 lines, 6 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 26 | `fits_sInf_apply` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 31 | `fits_sSup_apply` | theorem | 1 (path 1) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 40 | `fits_gfp_on` | theorem | 2 (path 2) | I | D | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 46 | `fits_lfp_on` | theorem | 2 (path 2) | I |  | decide | reached by the user's side only through the `PreservesFits` obligation (T2) |
| 52 | `fits_gfp` | theorem | 0 | – | D | drop | wrappers of the `_on` forms with no user |
| 56 | `fits_lfp` | theorem | 0 | – | D | drop | wrappers of the `_on` forms with no user |

## `Model/Tower/HasRank.lean` — 197 lines, 42 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 24 | `HasRank` | class | 195 (path 52, pm 1, lib 8, hl 1, hllib 20, examples 12, tests 101) | C | D | keep· |  |
| 31 | `RankLe` | class | 48 (path 28, sig 3, tests 17) | C | D | keep· |  |
| 39 | `RankLe.refl` | instance | 62 (path 3, sig 1, hllib 1, examples 25, tests 31, limits 1) | C |  | keep· |  |
| 41 | `RankLe.zero` | instance | 144 (path 2, sig 1, hllib 34, examples 31, tests 76) | C | D | keep· |  |
| 43 | `RankLe.succ_right` | instance | 12 (tests 12) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 46 | `RankLe.succ_succ` | instance | 132 (path 5, sig 1, hllib 34, examples 31, tests 60, limits 1) | C |  | keep· |  |
| 49 | `RankLe.max_left` | instance | 4 (tests 4) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 52 | `RankLe.le_max_left` | instance | 1 (tests 1) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 56 | `RankLe.le_max_right` | instance | 2 (tests 2) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 64 | `RankEq` | class | 27 (path 25, tests 2) | C | D | keep· |  |
| 74 | `RankEq.refl` | instance | 28 (path 1, examples 1, tests 26) | C |  | keep· |  |
| 76 | `RankEq.max_eq_right` | instance | 20 (tests 20) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 79 | `RankEq.max_eq_left` | instance | 40 (tests 40) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 84 | `RankEq.max_succ_succ` | instance | 3 (tests 3) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 94 | `HasRank.fits_of_le` | theorem | 8 (path 6, tests 2) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 96 | `HasRank.mono` | theorem | 3 (tests 3) | T | D | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 98 | `HasRank.of_eq` | theorem | 1 (tests 1) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 100 | `HasRank.lift_repr_of_le` | theorem | 2 (tests 2) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 103 | `HasRank.fits_max` | theorem | 7 (path 7) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 109 | `HasRank.pure` | instance | 15 (examples 1, tests 14) | C | D | keep· |  |
| 111 | `HasRank.emp` | instance | 5 (tests 5) | T | D | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 113 | `HasRank.later` | instance | 2 (tests 2) | T |  | keep | `▷ P` has rank zero for every `P`, as the later is `True` (T7) |
| 115 | `HasRank.ownM_base` | instance | 8 (path 2, tests 6) | C |  | keep· |  |
| 120 | `HasRank.and` | instance | 2 (tests 2) | T | D | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 124 | `HasRank.or` | instance | 10 (tests 10) | T | D | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 128 | `HasRank.imp` | instance | 3 (tests 3) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 132 | `HasRank.iff` | instance | 1 (tests 1) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 136 | `HasRank.sep` | instance | 31 (tests 31) | T | D | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 140 | `HasRank.wand` | instance | 6 (tests 6) | T | D | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 144 | `HasRank.wandIff` | instance | 1 (tests 1) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 150 | `HasRank.forall` | instance | 7 (tests 7) | T | D | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 154 | `HasRank.exists` | instance | 15 (tests 15) | T | D | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 158 | `HasRank.bigSepL` | instance | 2 (hl 1, tests 1) | C | D | keep· |  |
| 162 | `HasRank.bigSepM` | instance | 0 | – |  | test | instance that nothing selects |
| 167 | `HasRank.bigSepS` | instance | 0 | – |  | test | instance that nothing selects |
| 173 | `HasRank.persistently` | instance | 2 (tests 2) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 175 | `HasRank.affinely` | instance | 1 (tests 1) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 177 | `HasRank.intuitionistically` | instance | 4 (tests 4) | T | D | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 179 | `HasRank.bupd` | instance | 6 (tests 6) | T | D | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 183 | `HasRank.ownM_point` | instance | 13 (path 1, tests 12) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 187 | `HasRank.lift` | instance | 7 (tests 7) | T | D | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |
| 190 | `HasRank.val` | instance | 3 (tests 3) | T |  | keep | rank inference for a native leaf built with connectives; exercised by `Tests/Model/Ranks` only |

## `Model/Tower/Rank.lean` — 64 lines, 9 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 15 | `Rank` | class | 1167 (path 681, pm 5, ext 25, lib 8, hl 2, sig 2, hllib 49, examples 52, tests 331, limits 12) | C | D | keep· |  |
| 33 | `Rank.le_succ` | theorem | 5 (path 5) | C |  | keep· |  |
| 35 | `Rank.lt_succ_iff` | theorem | 3 (path 2, ext 1) | C |  | keep· |  |
| 39 | `Rank.succ_le_iff` | theorem | 9 (path 8, ext 1) | C |  | keep· |  |
| 42 | `Rank.succ_le_succ_iff` | theorem | 4 (path 2, ext 1, tests 1) | C |  | keep· |  |
| 44 | `Rank.max_zero_left` | theorem | 0 | – |  | drop | no user |
| 47 | `Rank.max_zero_right` | theorem | 0 | – |  | drop | no user |
| 50 | `Rank.max_lt` | theorem | 0 | – |  | drop | no user |
| 53 | `Rank.max_succ_succ` | theorem | 1 (path 1) | T |  | keep· | tests only |

## `Model/Tower/World.lean` — 326 lines, 62 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 28 | `core_unit` | theorem | 2 (path 2) | C |  | move | a fact about any algebra: Prelude / upstream (M7, M10) |
| 36 | `PiBelow` | abbrev | 51 (path 50, ext 1) | C |  | keep· |  |
| 42 | `Carrier` | def | 1895 (path 800, pm 11, ext 65, lib 105, hl 106, sig 55, hllib 111, examples 87, tests 495, limits 60) | C | D | keep· |  |
| 47 | `WorldBelow` | abbrev | 69 (path 67, ext 2) | C | D | keep· |  |
| 50 | `carrier_eq` | theorem | 4 (path 4) | C | D | keep· |  |
| 55 | `toPred` | def | 9 (path 8, ext 1) | C |  | keep· |  |
| 58 | `ofPred` | def | 5 (path 5) | C |  | keep· |  |
| 62 | `toPred_ofPred` | theorem | 1 (path 1) | C |  | keep· |  |
| 65 | `ofPred_toPred` | theorem | 1 (path 1) | – |  | keep | used by `repr_lift` only, half of the characterization of `Fits` |
| 69 | `World` | abbrev | 1714 (path 691, pm 11, ext 56, lib 105, hl 106, sig 49, hllib 111, examples 72, tests 454, limits 59) | C | D | keep· |  |
| 81 | `proj` | def | 49 (path 45, ext 3, limits 1) | C |  | rename | generic name in the root namespace of the package: `World.proj` … (M7) |
| 85 | `glue` | def | 22 (path 22) | C |  | rename | generic name in the root namespace of the package: `World.proj` … (M7) |
| 92 | `proj_snd` | theorem | 1 (path 1) | C |  | keep· |  |
| 95 | `glue_snd_of_lt` | theorem | 7 (path 7) | C |  | keep· |  |
| 98 | `glue_snd_of_not_lt` | theorem | 7 (path 7) | C |  | keep· |  |
| 101 | `proj_eq_proj_iff` | theorem | 1 (path 1) | C |  | keep· |  |
| 111 | `proj_eq_of_le` | theorem | 1 (path 1) | C |  | keep· |  |
| 115 | `glue_proj` | theorem | 6 (path 6) | C |  | keep· |  |
| 121 | `proj_glue` | theorem | 5 (path 5) | C |  | keep· |  |
| 137 | `World.op_snd` | theorem | 3 (path 3) | C |  | keep· |  |
| 139 | `World.unit_snd` | theorem | 2 (path 1, tests 1) | C |  | keep· |  |
| 141 | `World.core_eq` | theorem | 4 (path 4) | C |  | keep· |  |
| 144 | `World.core_fst` | theorem | 1 (path 1) | C |  | keep· |  |
| 146 | `World.core_snd` | theorem | 1 (path 1) | C |  | keep· |  |
| 148 | `World.pcore_eq` | theorem | 1 (path 1) | C |  | keep· |  |
| 150 | `World.ord_iff` | theorem | 2 (path 1, tests 1) | L |  | keep· | limits only |
| 153 | `World.unit_ord` | theorem | 4 (path 4) | C |  | keep· |  |
| 159 | `WorldBelow.core_eq` | theorem | 2 (path 2) | C |  | keep· |  |
| 166 | `sect` | def | 26 (path 22, ext 3, limits 1) | C |  | rename | generic name in the root namespace of the package: `World.proj` … (M7) |
| 171 | `sect_eq_glue` | theorem | 6 (path 6) | C |  | keep· |  |
| 175 | `proj_op` | theorem | 3 (path 3) | C |  | keep· |  |
| 177 | `proj_unit` | theorem | 1 (path 1) | T |  | keep· | tests only |
| 179 | `proj_core` | theorem | 1 (path 1) | C |  | keep· |  |
| 183 | `proj_valid` | theorem | 8 (path 7, ext 1) | C |  | keep· |  |
| 185 | `proj_mono_ord` | theorem | 4 (path 4) | C |  | keep· |  |
| 189 | `glue_op` | theorem | 3 (path 3) | C |  | keep· |  |
| 197 | `glue_core` | theorem | 1 (path 1) | – |  | drop | used only by `sect_core`, dropped too |
| 206 | `glue_valid_iff` | theorem | 2 (path 2) | C |  | keep· |  |
| 215 | `glue_valid` | theorem | 5 (path 5) | C |  | keep· |  |
| 218 | `valid_of_glue_valid` | theorem | 1 (path 1) | C |  | keep· |  |
| 220 | `glue_mono_ord` | theorem | 5 (path 5) | C |  | keep· |  |
| 226 | `op_sect` | theorem | 2 (path 2) | C |  | keep· |  |
| 233 | `proj_sect` | theorem | 4 (path 4) | C |  | keep· |  |
| 235 | `proj_sect_proj` | theorem | 4 (path 3, ext 1) | C |  | keep· |  |
| 238 | `sect_core` | theorem | 0 | – |  | drop | no user |
| 241 | `sect_valid_iff` | theorem | 3 (path 3) | C |  | keep· |  |
| 244 | `sect_valid` | theorem | 5 (path 4, ext 1) | C |  | keep· |  |
| 246 | `sect_mono_ord` | theorem | 1 (path 1) | C |  | keep· |  |
| 249 | `sect_proj_ord` | theorem | 1 (ext 1) | E |  | keep· | Lib/Extensions only |
| 257 | `World.base` | def | 12 (path 6, tests 6) | C | D | keep· |  |
| 260 | `World.ghost` | def | 9 (path 9) | C |  | keep· |  |
| 263 | `World.ghost_op` | theorem | 1 (path 1) | E |  | keep· | Lib/Extensions only |
| 266 | `World.ghost_valid_iff` | theorem | 1 (path 1) | – |  | drop | used only by `World.ghostIn_valid_iff`, dropped too |
| 269 | `World.base_op_ghost` | theorem | 1 (path 1) | C |  | keep· |  |
| 274 | `World.point` | def | 32 (path 20, tests 12) | C | D | keep· |  |
| 280 | `World.point_snd_self` | theorem | 9 (path 8, tests 1) | C |  | keep· |  |
| 283 | `World.point_snd_of_ne` | theorem | 8 (path 8) | C |  | keep· |  |
| 287 | `World.point_op` | theorem | 1 (path 1) | C |  | keep· |  |
| 296 | `World.point_unit` | theorem | 1 (path 1) | C |  | keep· |  |
| 302 | `World.point_core` | theorem | 1 (path 1) | C |  | keep· |  |
| 310 | `World.point_valid_iff` | theorem | 2 (path 1, tests 1) | C |  | keep· |  |
| 316 | `World.proj_point_of_not_lt` | theorem | 1 (path 1) | T |  | keep· | tests only |

## `Prelude/Iris.lean` — 140 lines, 16 declarations

| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |
|---:|---|---|---|:-:|:-:|---|---|
| 18 | `Pos.ofNat_toNat_sub_one` | theorem | 1 (pm 1) | C | D | move | general fact about Iris-Lean: propose upstream (M10) |
| 23 | `Iris.ORA.ord_of_eq` | theorem | 1 (path 1) | C |  | move | general fact about Iris-Lean: propose upstream (M10) |
| 30 | `Iris.GenMap.singleton_valid_iff` | theorem | 3 (path 3) | C |  | move | general fact about Iris-Lean: propose upstream (M10) |
| 40 | `Iris.GenMap.singleton_coreId` | instance | 6 (path 1, lib 5) | C |  | move | general fact about Iris-Lean: propose upstream (M10) |
| 54 | `Iris.GenMap.not_singleton_ord_unit` | theorem | 2 (path 2) | T |  | move | general fact about Iris-Lean: propose upstream (M10) |
| 60 | `Iris.GenMap.singleton_update` | theorem | 1 (path 1) | C | D | move | general fact about Iris-Lean: propose upstream (M10) |
| 71 | `Iris.GenMap.unit_update_singleton` | theorem | 1 (path 1) | E |  | move | general fact about Iris-Lean: propose upstream (M10) |
| 88 | `Iris.GenMap.unit_ord_singleton` | theorem | 1 (path 1) | E |  | move | general fact about Iris-Lean: propose upstream (M10) |
| 99 | `Iris.HeapView.auth_discard_coreId` | instance | 1 (lib 1) | E | D | move | general fact about Iris-Lean: propose upstream (M10) |
| 104 | `Iris.bupd_exists_intro_trans` | theorem | 3 (path 1, hl 2) | C | D | move | general fact about Iris-Lean: propose upstream (M10) |
| 110 | `Iris.BI.BigSepL.bigSepL_filter_split` | theorem | 1 (path 1) | E |  | move | general fact about Iris-Lean: propose upstream (M10) |
| 128 | `Nat.instCOFE` | instance | 5 (prelude 3, hllib 2) | C |  | decide | global instance on `Nat` that Iris-Lean declares scoped (M10) |
| 130 | `Nat.instOFEDiscrete` | instance | 4 (prelude 2, hllib 2) | C |  | decide | global instance on `Nat` that Iris-Lean declares scoped (M10) |
| 132 | `Nat.instLeftCancelAdd` | instance | 1 (hllib 1) | C |  | decide | global instance on `Nat` that Iris-Lean declares scoped (M10) |
| 134 | `Nat.instUCMRA` | instance | 15 (prelude 1, hllib 9, examples 5) | C |  | decide | global instance on `Nat` that Iris-Lean declares scoped (M10) |
| 136 | `Nat.instORADiscrete` | instance | 1 (hllib 1) | C |  | decide | global instance on `Nat` that Iris-Lean declares scoped (M10) |

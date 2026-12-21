# Lead's reading notes (core) — raw

## Model/Logic/Pred.lean (209)
- `Pred M` [UORA M]: holds, holds_valid, mono (upward closed among valid, order ≼ₒ). Validity baked in.
- later := pure True. Docstring reason: `later_false_impl_sExists` false with ▷P:=P (empty sExists). OK (checked by hand).
  * FINDING (theory/usability): ▷ is `True` — every Iris-Lean lemma/tactic that introduces ▷ silently yields True.
    Artifact of Iris-Lean's `BI` bundling later. Recommend: say it once prominently + (ideally) upstream a BI
    without later / or provide `later_eq_true` simp lemma so that ▷ never survives. Check if such lemma exists.
- connectives protected defs; `ownM` not protected (namespace Pred.ownM). emp := ownM unit (linear unless IncOrd).
- `*_holds` characterization lemmas: names `and_holds` etc. (Mathlib would say `holds_and`); check naming.md.
  census: entails_iff u=0, bientails_iff u=0, intuitionistically_holds u=0; others used 1-7 times.
- `Pred.ext` @[ext] generates ext_iff (u=0, fine).
## Prelude/Iris.lean (140)
- Root-namespace `Pos.ofNat_toNat_sub_one` (used once, in pm); `Iris.ORA.ord_of_eq`; GenMap singleton lemmas (γ : Nat);
  `HeapView.auth_discard_coreId`; `bupd_exists_intro_trans`; `BI.BigSepL.bigSepL_filter_split` (name stutters);
  global `Nat` instances COFE/Discrete/LeftCancelAdd/UCMRA/ORADiscrete — Iris-Lean declares them *scoped*;
  here global => FINDING: a library should not install global CMRA on Nat that upstream deliberately scoped
  (users: hllib=9, examples=5 only -> can be `open scoped` in those files). Not used by the path at all.
- All 16 used; all are upstream candidates => say "to upstream" list.
## Model/Logic/BI.lean (175)
- COFE discrete => ≡ is =. instBI; five identical `_ne` proofs (helper would do). BIAffine under IncOrd.
- BIPersistentlyForall (u=0), BIPersistentlyExist. Check BIPureForall / Plainly availability upstream.
- Soundness: emp_entails_iff, exists_holds_of_bupd, pure_soundness, bupd_soundness (u=0), consistency (u=1 tests).
## Model/Logic/Own.lean (376)
- `UpdateV x P` (index-free frame-preserving update); name "V" opaque -> it is UpdateP for ✓ w/o index. of_update, of_updateP [Discrete].
- Pred.ownM_* laws; `ownM_invalid` used only in Limits.
- `class Component A B` [UCMRA]: inj, inj_op, inj_unit, valid_inj_iff, ord_of_inj_ord, inj_updateV, coreId_inj (+attribute instance).
  instances refl/left/right; `comp` is a def @[instance_reducible] (u=106!). All real instances are product injections:
  QUESTION (generality/shape): 7 semantic fields vs "B ≅ A × C"; `inj_updateV` is a semantic field; is every field needed? is
  `ord_of_inj_ord` derivable? (for UCMRA ≼ₒ is inclusion: inj a ≼ inj b => ∃z, inj b = inj a • z — z need not be in image. So not derivable w/o projection.)
  A retraction `proj : B → A` (homomorphism, proj ∘ inj = id, and inj a • z valid => ... ) would derive ord/valid/update. Evaluate.
- `ownOf c a := ownM (c.inj a)`; laws; `ownOf_holds_inj`, `ord_of_ownOf_holds`, `ord_unit_of_ownOf_holds` are model-level (holds) lemmas.
- `UpdateV.genMap_alloc`, `UpdateV.genMap_singleton [Discrete β]`.
- `ownNamed c γ a` abbrev; Iris-Lean iOwn laws; only `_dep` forms of alloc under non-dep names; `ownNamed_alloc_cofinite` u=0;
  PM instances: intoAnd_ownNamed u=0, fromSep_ownNamed u=0 (kept for parity w/ Iris-Lean).
  docstrings are just "Iris-Lean's `iOwn_…`" cross refs.
- BigOp lemmas used only by Lib (GhostMap?).
- file mixes 4 things: UpdateV, ownM laws, Component, ownOf, genmap updates, ownNamed + PM instances, bigops. 376 lines OK but
  PM instances on critical path (inconsistent with ProofMode/ boundary).
## Model/Order/Lattice.lean (272)
- own CompleteLattice (no Mathlib) — justified; `Monotone`; bot via def+scoped notation, top via Iris.Std.Top instance (asymmetric).
- instProp, instPi, instBI (low prio; antisymmetry since ≡ is = in this fork).
- image/le_image/image_le_iff (direct image of a family), sInf_comp.
- KT: lfp/gfp + ind/coind/fold/unfold/strong/mono/const; closure forms gfp_mem_of_sInf_closed / lfp_mem_of_sSup_closed (nice).
- Families: pi_le_iff_entails, asEmpValid_le (PM instance on path!), pi_bot_eq/top/sup(u=0)/inf.
- u=0: gfp_coind_strong, lfp_mono, pi_sup_eq. tests-only: prop_sInf_iff, set_le_iff. API asymmetric (what was needed + some duals).
- STRUCTURE: file imports Iris.BI + ProofMode.Classes for instBI/Families => split pure order from BI-as-lattice.
## Model/Order/GPaco.lean (359)
- port of paco's gpaco to complete lattices: pgfp, rclo, gpaco, gupaco, WCompatible, gpaco_cofix(_map), gpaco_bot, sim along adjunction.
- u=0: gpaco_mono_clo, gpaco_clo, gpaco_gen_guard, gpaco_uclo, gpaco_weaken, wcompatible_sup, gpaco_bot_unfold.
- adjunction hypothesis inline `∀ x y, ρ x ≤ y ↔ x ≤ ρ' y` (no GaloisConnection structure).
- NOTICE does not credit paco (BSD-3) although file says "after gpacoN.v". Source files have no license header (scripts do).
- `gpaco_bot_le_gpaco_bot_of_apply_le`: "the closing theorem".
## CENSUS CAVEAT: `example`s are not in the environment => u=0 means "no *named* declaration uses it". grep for examples.
## Model/Tower/Rank.lean (64)
- class Rank: wf linear order + Max + succ + zero, on core Std order classes. u=0: max_zero_left/right, max_lt. (Nat instance lives in Tests!, ordinals in Model/Inv/Ordinals.)
- Q: is linearity / succ / zero needed by the tower itself? (tower needs only wf; succ for "fits one rank up"; max for HasRank.) Statement "model at every rank order, PL at ordinals".
## Model/Tower/World.lean (326)
- PiBelow, Carrier (wf-fix, only recursion), WorldBelow, carrier_eq, toPred/ofPred (casts), World (abbrev product: w.1 / w.2 r everywhere; no named fields).
- root-namespace generic names: `proj`, `glue`, `sect`, `core_unit` (general ORA fact -> Prelude), later `repr`, `lift` (shadow `repr`!).
- module doc: "The base holds what no stored proposition mentions, such as the heap" — reads wrong: base is in every WorldBelow, stored props DO mention heap. Probably means "holds what mentions no stored proposition". CHECK two-foundations §2 wording.
- `GF` same at each rank; needs only ∀ X, UCMRA (GF X): no functor/positivity. (nice; state it as theorem? it's the selling point.)
- u=0: sect_core. many u=1 (support lemmas).
## Model/Tower/Fits.lean (307)
- IProp I B GF := Pred (World) abbrev (name clash w/ root `IProp.lean` file = "the propositions of the program logic"? check).
- LivesBelow, Fits (redundant ✓ w hypothesis in def: P.holds w ⇒ ✓ w), repr, lift, fits_iff_exists_lift (main; u=0), lift_inj (u=0),
  closure under all connectives incl. wand/bupd via glue. fits_pure_and u=0, Fits.intuitionisticallyIf u=0.
- naming: fits_X vs Fits.X (Mathlib style) good.
## Model/Tower/HasRank.lean (197)
- HasRank P (r outParam), RankLe, RankEq (outParam): 3 classes of instance search.
- connective instances (and/imp/iff/wand/wandIff/forall/bigSepM/S/persistently/affinely/intuitionistically/bupd/later/val) have no named user:
  only `example`s in Tests/Model/Ranks/RankInference. Libraries declare HasRank for their atoms (hllib=20, ex=12).
  => QUESTION: with codes (formula layer) as the storage syntax, what is HasRank on connectives for? (native leaves). Evaluate at Meaning.lean.
- HasRank.later: ▷P at zero for any P (since ▷P=True).
## Model/Tower/FitsFix.lean (62)
- fits_gfp_on/lfp_on via closure KT; fits_gfp/fits_lfp (u=0 wrappers). clean.
## Model/Ghost/Labels.lean (191)
- Over U F X := F (U X); LabelAt, Label (sigma), dec, class Stratified, class DecBelow (not monotone in b), Storable, NativeLabel (2 universes), ReadsNative,
  NativeOnly/nativeOnlyInterp, WithNative/extend. main: read_repr, storable_nativeOnlyInterp_iff, WithNative.storable_extend_iff (u=0).
- u=0: dec_mk, storable_label, fits_of_storable, nativeOnlyInterp_stratified, extend_inl/inr (simp), extend_stratified, storable_extend_iff.
- concept = codes à la Tarski / Nola's syntactic approach => RELATED WORK: check docs mention Nola (derivability ~ consistent knowledge), CRIS credited.
## Model/Ghost/In.lean (167)
- Component.point r (def), GProd, GhostIn F GF := ∀ X, Component (F X) (GF X) (abbrev used as instance arg), ownIn r a, fits_ownIn, not_fits_ownIn (main),
  World.ghostIn family + ownGhostIn (all ranks at once) + split lemmas. u=0: ownGhostIn_valid.
- ownership zoo so far: ownM / ownOf c / ownNamed c γ / ownIn r / ownGhostIn f  (+ ownBase, ownNamedIn? later) => naming table.
## Model/Ghost/Base.lean (65), Named.lean (86)
- Component.base := Component.left (def), ownBase, ownBaseIn [Component A B], ownBase_pair; fits/HasRank at zero.
- GNamed F X := GenMap (F X); `own r γ a` (rank-level named!), fits_own/not_fits_own/HasRank.own; ownBaseNamed + alloc(_strong/_cofinite u=0).
- OWNERSHIP ZOO (9): ownM | ownOf c | ownNamed c γ | ownBase | ownBaseIn | ownBaseNamed γ | ownIn r | own r γ | ownGhostIn f.
  2 places (base/rank r) × 3 shapes (whole/component/named) + 2 generic + 1 family. Names not parallel (own vs ownBaseNamed; ownIn vs ownBaseIn).
  alloc: base has ownBaseNamed_alloc (∗ form), generic ownNamed_alloc_strong (∧ form, dep), rank has none (own_alloc missing; only via saved).
  users: own: path 15 + tests 7 only; ownIn: path only; ownBaseNamed: lib 46, hllib 23 (the real user API); ownBase: lib 54 (heap).
## Model/Ghost/Saved.lean (420)
- SavedF K := DFracAgreeR (DiscreteO K); saved (label), savedProp D (∃ x, ⌜D r x = P⌝ ∧ saved), savedPred D (FunLabels).
- TRIPLICATION: 3 × ~17 laws; savedProp/savedPred proofs are copies (update_2: 20 identical lines; op). One generic `∃ x, ⌜read x = t⌝ ∧ saved …`
  would give both (Prop: T=IProp, read=D r; Pred: T=A→IProp). ~130 lines saved.
- savedPred: NO user outside file except one `example` in Tests/Model/Ghost/Worlds.lean; 9 of its laws unused anywhere.
- savedProp used by Sig/Invariants (16 refs) + tests.
- private theorems here (README says every declaration public).
- savedProp_alloc_native uses HasRank; no savedPred_alloc_native.
- agree gives P = Q (Leibniz) w/o later: headline property; main thms savedProp_alloc/agree, savedPred_agree.
## Model/Inv (10 files) — read 2026-12-21
### Bound.lean (186)
- NSet α := α → Prop (def, LawfulSet instance; reason given). NSet.univ + Top. Name := Nat (abbrev). InfiniteNames class. IName I := I × Name.
- Bound I (rank b | top) ≅ WithTop I. below : Bound I → NSet (IName I) (not reducible; reason given). RankIn r β, BoundLe β β' classes.
- u=0: NSet.subset_diff_of_disjoint, below_top, BoundLe.rank (instance), BoundLe.succ_of_rankIn (instance) -> check examples.
- BoundLe defined by subset of `below`, not by order on bounds: fine. `RankIn.lt` reads h.mem 0.
- "A name guards its cell at every rank": opening (r,i) disables every (r',i).
### Cells.lean (171)
- Cell K := Option (Csum (Excl Unit) (Agree (DiscreteO K))) × Option (Excl Unit) × Option (Excl Unit). fresh/tag/dis/en.
- DESIGN WART: the enabled token of a *name* is stored in the cell RA of every rank but used only at rank zero (ownE at Rank.zero).
  Costs `Rank.zero < b` side conditions (fits_ownE, fits_fupd, HasRank.fupd needs RankLe (succ zero) b). Alternative: tokens in a separate
  component (base-like). Evaluate: probably minor/justify in doc.
- Cells K := Name → Cell K; high-priority UCMRA instance for search performance (documented).
- All used. Clean, small. `RegF K := Cells K` in WSat = second name for same type (alias; minor).
### WSat.lean (381)
- InvIn GF U (outParam U) wraps GhostIn (Over U RegF) GF; refl/left/right (right u=0, keep for symmetry).
- namesAt/pendAt "Internal"; tagAt (ownI), ownE, ownD, pend S A; wsatEntry (abbrev), wsat S d.
- KEY IDEA: wsat over a SET of cells with `pend S A` (unregistered cells are owned as fresh one-shots) -> wsat_union (splits along disjoint union)
  -> fupd_mono_bound by framing. No later: tagAt_open yields d ⟨r,x⟩.
- private: exists_fresh, wsat_cons.
- tagAt_alloc_dep / tagAt_alloc_open: φ : Name → Prop w/ PredInfinite (not NSet / InfiniteNames) — two vocabularies for "infinite set of names"
  (PredInfinite φ here, InfiniteNames N in Invariants). minor.
### FUpd.lean (330)
- fupd β d E₁ E₂ P := wsat (below β) d ∗ ownE E₁ -∗ |==> (wsat (below β) d ∗ ownE E₂ ∗ P).
- fupd_eq u=0 (rfl). ~15 laws = generic consequences of 5 basic ones. NOT a BIFUpdate instance (indexed by β, d) => every Iris-Lean derived
  law + PM instance restated: 12 instances + MakeFUpd class + elimAcc_of_wp. GENERALITY: an abstract `FUpd`-laws structure over a family
  would give them once (upstream BIFUpdate is one-per-PROP).
- fupd_pure_forall / fupd_pure_keep(u=0) / fupd_pure_forall_keep(u=0): Iris's plain-lemmas restricted to pure; proofs are by classical case
  split and never use fupd specifics beyond mono/intro (trivial in a classical discrete model). Value low; `_keep` ones unused.
- fupd_mono_bound [BoundLe β β'] main statement.
- PM instances ON THE PATH (README says PM instances of general layer are in ProofMode/). u=0: elimModal_fupd_bound (listed Main statement!),
  addModal_fupd, elimAcc_fupd.
- fupd_mask_mono placed after instances (uses imod).
### Fits.lean (88) — clean. HasRank.fupd u=0 (tests' examples only?).
### Invariants.lean (198)
- invAt N r x := ∃ i, ⌜i ∈ N⌝ ∗ tagAt r i x. HasRank at succ r. invAt_name u=0. private tagAt_acc.
- invAt_alloc_dep, _alloc_self, _alloc, _acc, _alloc_open_dep, _alloc_open. invP (abbrev, native label + HasRank), invP_alloc, invP_acc.
- invP users: tests 18 + pm 1 only (no lib/HeapLang user): the native route is exercised only by tests.
- statements parametric in D with decoder `dec D`: good generality.
### Soundness.lean (109)
- Pred.bupd_pure here but belongs in Model/Logic/BI.lean (which has bupd_soundness u=0!) — duplication/misplacement.
- Initial β P; fupd_soundness_of_holds (decoder chosen after bupd — nice); private initW, initW_valid; initial_ownBase; fupd_soundness_mask; fupd_soundness.
### Limits.lean (137) — "What fits at no rank"
- World.tagPoint, tagAt_holds_point, tagAt_not_holds_unit, tagAt_not_holds_sect, eq_of_tagAt_holds_point, invAt_holds_cell, not_fits_invAt,
  private fresh_wsat, not_fits_fupd_of_rankIn, not_fits_fupd_top (u=0, main).
- PLACEMENT: imported by Model/Formula/Syntax.lean (why? check), Limits/Model/{Diagonal,FloorHandle}, Tests, Core. Name clashes w/ top-level Limits/.
### FUpdLe.lean (101)
- DecAgree, fupd_congr_on, decAgree_dec, FUpdLe (structure: boundLe + fupd_le ∀E₁E₂P), refl/trans/of_decAgree, FUpdLe.invAt_acc, fupdLe_below, fupdLe_below_dec.
- imported only by ProgramLogic/WeakestPre/Simulation, Extensions/Model/Formula/Above, Core. FUpdLe is "semantic" (defined by its consequence).
### Ordinals.lean (93)
- imports external lib `Ordinals` (where from? check). Rank Ordinal instance; NatLe, OrdNat (syntax-reading classes), RankLe.of_ordNat,
  RankLe.le_omega (u=0), RankIn.of_omega, RankEq.of_ordNat.
- PLACEMENT: in Model/Inv/ only because of RankIn.of_omega; the Rank instance is a Tower matter. Imported by IProp.lean.
## Model/Knowledge (4 files) + Combined/KnownFits — read 2026-12-21
### Knowledge.lean (133)
- Consistent V x := x ≤ V x; inductive Generated V (closed under V, arbitrary sInf); known V := sInf (Generated V).
- known_consistent (2-line proof), known_coind, le_known, known_eq_sInf, known_mem (tests only), known_eq_apply (u=0), same_generated, same_known,
  Generated.comp, known_comp, exists_consistent_no_upper_bound (u=0, main stmt; fine as a remark).
- MATH: for monotone V, known V = gfp V (generated = transfinite iterates from ⊤). Where is this theorem? (Extensions/…/Monotone?) It is THE
  sanity theorem relating to standard coinduction => should be on the path / in the headline list.
- MATH: known V ≤ deflationary fixed point (iterate x ↦ x ⊓ V x); can be strictly below (counterexample found by hand, 3-element powerset).
  The docs should position `known` against inflationary/deflationary fixed points and against Nola's derivability (`der` = ⋂ of an inductively
  generated class of derivabilities; der_sound : der J ⊢ ⟦J⟧(der) is exactly known_consistent). CHECK docs for Nola citation.
- Naming: `Generated.mem` (it is the induction/closure principle: every generated element is in any class closed under V and sInf) — opaque;
  suggest `Generated.closed_induction` / `Generated.rec_on`-style; `known_mem` likewise.
- `Generated.comp`/`known_comp`: reindexing along a bijection ι/κ; uses function-equality hypothesis.
### Cut.lean (68)
- cutAt u V y := V (y ⊓ u) ⊓ u; knownAt u V := known (cutAt u V). knownAt_le, knownAt_consistent, le_knownAt, knownAt_self,
  consistent_iff_exists_knownAt (u=0; main stmt; near-trivial via knownAt_self), cutAt_top, knownAt_top (u=0), knownAt_eq_apply (ext only).
- who uses knownAt on the path (10)? -> see ProgramLogic/Knowledge.
### Measure.lean (60)
- pureImp φ x := sInf {z | φ ∧ z = x} (lattice "φ → x"); measured lt V G c := pureImp (∀ c', lt c' c → G c' ≤ V G c') (V G c);
  le_of_le_measured (wf induction); knownAt_measured_le (u=0).
- docstring prose cryptic: "A well-founded order on the claims is the closing that the model has, with no step".
### BIKnowledge.lean (52)
- generated_true, known_elim_true (tests only), known_cofix_map, known_intro, known_cofix, known_equiv_forall (u=0).
- names written `theorem Lattice.known_…` in namespace NoStepIndex.
### Combined/KnownFits.lean (98)
- FitsAll b G; FitsAll.sInf; fits_generated; fits_known; FitsAll.inf; fits_knownAt (tests only); fits_pureImp; same_known_of_fitsAll (tests only);
  storable_and_fits_known (tests only; proof is ⟨⟨x, hD _ h⟩, hP _ h⟩ — a packaging of its own hypotheses; listed as Main statement) -> low value.
- The whole "combination" is one fact: Fits b is closed under sInf, hence (V preserves FitsAll b) ⇒ FitsAll b (known V). 98 lines, 1 directory.
  Is a directory `Combined/` with one file justified? (owner decided "Combined/" earlier; evaluate honestly: fine as a signpost, thin as theory.)
## Model/Formula — Syntax, Theory, Single, Sum, Code read 2026-12-21 (Connectives, Binders, Invariants, Meaning, Updates NOT yet read)
### Syntax.lean (294)
- Fragment (Op, Pos : Op → Type → Type), Signature (Slot, part), Form S A X (native | ask | node), Args, Claim, FragmentIn (slot + eq_part : F = S.part slot;
  type-equality + subst/cast), Form.put, Claim.inject (@[coe]), restrictLocal, Algebra (eval gets children formulas AND meanings; fits), Level (algebra, rest,
  fits_rest, rest_native: a level is at ONE rank r, other ranks read by `rest`), Level.{Fm,Claim,Know,PredK,Local} abbrevs (cryptic short names),
  Level.eval, fits_eval, AlgebraIn, Level.reduce, Level.interp (dite on s = r), stratified, interp_native, dec, bound := .rank (succ r), fupdAt, defaultRest, Level.ground.
- IMPORT HYGIENE: imports Model.Inv.Limits ("what fits at no rank") apparently only as an umbrella for Inv.Invariants/FUpd — verify with edges.tsv
  (no declaration of Syntax.lean should mention a declaration of Inv/Limits.lean); if so import Inv.FUpd instead.
- Name clash to evaluate: Formula.Form / Formula.Claim / Level.Claim / Claims (program logic) / "claims" (knowledge).
### Theory.lean (178)
- Validity (one-field structure: valid ι G a), Theory (one-field structure), Theory.valid, Generated (abbrev), known, ValidityIn, valid_inject,
  then RESTATEMENTS of the Lattice.* rules at a Theory (generated_known, generated_true, known_le, known_le_valid, known_consistent, known_cofix_map,
  known_intro, known_cofix, mixed_intro) and again at an installed validity (known_inject_cofix_map/_intro/_cofix/_elim, Generated.known_inject_le_valid).
  => the knowledge rule family {intro, cofix, cofix_map, elim} exists at Lattice (order), Lattice (BI), Theory, Theory.inject, and (to check) Claims and
  ProgramLogic/Formula/Calls: count the copies and judge.
- Validity.PreservesFits, Theory.PreservesFits (class), fits_valid, fits_generated, fits_known, interp_known_stratified (instance).
### Single.lean (113): Signature.single, Claim.project (inverse of inject under Subsingleton A.Slot), extendLocal, Validity.onLocal, restrictLocal_known
  (what a one-slot theory knows = Lattice.known of the local validity). Users to check (CallsAlone?).
### Sum.lean (252): Signature.sum (⊕ₛ), FragmentIn.left/right (right tried first), Signature.none, Algebras/.sum/.single/.none, AlgebraOf, Validities/…,
  ValidityOf, PreservesFitsAll classes, AlgebraFor/AlgebrasFor/ValidityFor/ValiditiesFor (outParam "declared" families), Level.declared, Theory.declared.
  The Algebras and Validities halves are line-for-line parallel (two copies of the same family-over-a-signature pattern) -> one generic
  `Family (T : Fragment → Type) (P : Signature)` with sum/single/none/Of/For would halve the file. To weigh.
### Code.lean (83): Code L (form, pred, read), ofForm, native, ofClaim, ask, node, stated. Clean and small.
## Cross-cutting found so far (to carry into the report)
- Cut.lean (knownAt/cutAt) has NO user on the path outside itself: only Extensions/…/Monotone, tests, fits_knownAt (tests only), knownAt_measured_le (u=0).
  By the package's own rule it belongs in Extensions/.
- invP (native route) used only by tests + 1 PM instance; savedPred used only by one `example`.
- README says "every declaration is public" but 36 `private` occurrences exist.
- The census edge list (edges.tsv, who.sh) now gives full user sets.
## Model/Formula (rest) + IProp — read 2026-12-21
### Connectives.lean (159)
- Side (universe-polymorphic 2-elt type), Connective TyCode (pure, sep, wand, or, box, forall t, exists t), Connective.Pos El, connectives El (Fragment),
  connectivesAlgebra, class Connectives L El (extends FragmentIn; outParam El), Code.{pure,sep,wand,or,box,forall,exists} (abbrev + .stated), Code.bigSepL.
- GENERALITY: NO conjunction ∧ (nor →, emp-as-node, bupd, persistently, affinely) although Fits is closed under them. HasCode.and (Meaning.lean) codes
  P ∧ Q only when one side is persistent (as ∗). Either add ∧ (1 constructor) or state why not. (see Polarity/Moves later.)
### Binders.lean (106) — title says "Open type codes": file name does not match (suggest TypeCodes.lean).
- TyOps (Op, Pos, act), TyOps.none, Ty Ops (data | types | carrier | arr | list | app), Ty.El, private exists_uLift/forall_uLift, Code.existsData/forallData.
- Ty.types, Ty.arr, Ty.list, Ty.app/TyOps: used ONLY in tests (Tests/ProgramLogic/Formula/{Link,Client}). Libraries use data + carrier.
- usability wart: universe annotation `Code.existsData.{1}` needed at some uses (2 occurrences in package) — documented in the file.
### Invariants.lean (126)
- Level.inv_acc/_alloc_self/_alloc; Code.handle (@[irreducible] def; sealed), handle_eq, handle_persistent, HasRank.handle (u=0), handle_acc, handle_alloc,
  handle_alloc_self, native_handle (u=0); handles fragment, handlesAlgebra, Handles (abbrev Prop), handles_algebraFor, Code.inv.
- NAMING family for "invariant": invAt (label) / invP (native body) / Code.handle (prop of a code) / Code.inv (code of the handle) / Level.inv_* (rules about invAt)
  / Sig's `inv` notation (to check). Tabulate in report.
### Meaning.lean (240)
- Code.ofProp (@[coe]), class Means p P (outParam), 17 instances; class HasCode L P (data-carrying), Code.ofHasCode, 11 instances.
  Two instance-search translations in opposite directions (code → shown meaning; proposition → code). u=0 instances: many (only exercised in examples/tests?).
### Updates.lean (126)
- UpdateOp, updates (Fragment), storedUpdateClaim (×2: Formula. and Code.), Code.storedUpdate, updatesValidity, preservesFits, Updates T (abbrev Prop),
  Theory.valid_storedUpdate (u=0), storedUpdate_intro, storedUpdate_elim, storedUpdate_of_known (u=0), Generated.storedUpdate_le_valid (u=0).
- This is THE first validity: a claim of a masked update at the knowledge-dependent decoder. Self-reference through the decoder.
### Sum.lean addendum: Level.declared / Theory.declared / AlgebraFor(s) / ValidityFor(s) (≈60 lines, 4 classes) — only user is Tests/Model/Formula/Sums
  (+ instances declared in Connectives/Invariants/Updates/TotalCalls/Examples.RecursiveMailbox). HeapLang.Sig.Basic builds with Level.ground + Validities.theory.
### IProp.lean (26): `iProp B GF := IProp Ordinal.{0} B GF`. NAMING: `IProp` (general tower) vs `iProp` (ordinals) differ by case only; and
  Iris-Lean's own `Iris.IProp GF` exists upstream (not imported here). Major naming hazard.
## ProgramLogic/WeakestPre (10 files) — read 2026-12-21
- ALL of ProgramLogic is fixed at Ordinal.{0} ranks, B : Type, GF : Type 1 → Type 1 (iProp B GF), whereas Model/ is general in [Rank I] and universes.
  Owner decision (user interface at one world). To check: does any ProgramLogic proof use an ordinal-specific fact? If none, the restriction is purely
  for universe/usability; say so in the docs (IProp.lean says it).
### Core.lean (343)
- class ProgramG (stateInterp : State → iProp, forkPost): no observations/prophecy, no fork count, no step counter. Conf := NSet Name × Expr × (Val → iProp).
- wpPre β d W (step functional; Iris's with laters dropped); rules for ANY fixed point (wpPre_fp_*) and ANY pre-fixed point (wpPre_fold_*): good factoring
  (shared by pwp/gwp and twp).
- `instance context_id` re-declares Iris-Lean's instContext_id as an instance; `context_comp` (takes Context as explicit args); `PureExec.one_step`
  (general; root-namespace-ish `NoStepIndex.PureExec.one_step`): upstream/Prelude candidates.
- names `wpPre_mono_fupdLe(_post)`, `wpStep_mono_fupdLe_post`, `wpClo_mono_fupdLe` take the raw hypothesis `hfupd : ∀ E₁ E₂ P, fupd β d .. ⊢ fupd β' d' ..`
  not `FUpdLe` (FUpdLe.lean is not imported there): name/statement mismatch (minor).
### CallSpec.lean (241)
- structure CallSpec (spec W E e Q; mono, wand, not_value, mask_mono); ∅, ∪, ≤ (ad hoc lemmas le_refl/le_trans/empty_le/le_union_*/union_le; no order class),
  mono_post, triples (abbrev), call (def), call_* lemmas, family tok J, family_mono.
- CallSpec ≈ protocol/abstract-call spec (cf. CCR fspecs, Hazel protocols): related work to check in docs.
### Step.lean (325): wpStep β d J W := fupd E E (wpPre W ∨ J.call W); bindClo/weakenClo/fupdClo/wpClo; *_eq rfl lemmas; monotone; wcompatible. Clean.
### WeakestPre.lean (404)
- noHyp + `scoped notation "⊥" => noHyp` (second ⊥ notation besides Lattice.bot's) ; gwp β d J r g E e Φ (8 explicit args) ; pwp (abbrev, r = ⊥);
  gwpConf/pwpConf; rules; gwp_cofix, gwp_cofix_map, gwp_acc (paco "accumulate": name collides with Iris `_acc` = accessor: invAt_acc/handle_acc);
  pwp_eq_gfp, pwp_unfold, gwp_bind_guarded, pwp_empty_fp, gwp_atomic (inner wp against ∅ at ⊥); 6 PM instances on the path.
- naming asymmetry partial/total: gwp_weaken vs twp_strong_mono; gwp_value_fupd (⊢) vs twp_value_fupd (⊣⊢).
### Call.lean (117): gwp_call_le, wpStep_union, wpStep_close, pwp_close (closing theorem), pwp_close_union, pwp_close_family.
### TotalWeakestPre.lean (222): twp := lfp (wpPre β d); twp_ind(_strong); rules via wpPre_fp_*; 6 PM instances; twp_gwp. No call spec for twp.
### Simulation.lean (191): gwp_sim (only user: gwp_mono_callSpec_persistent; docstring advertises compilers), gwp_mono_fupdLe, pwp_mono_fupdLe, pwp_wand_fupdLe,
  twp_mono_fupdLe, *_mono_bound, wpPre_sep_persistent, wpClo_sep_persistent, gwp_mono_callSpec_persistent. File is mostly monotonicity (name).
### Fits.lean (158): PostFits, FitsConf, CallSpec.PreservesFits (class), ProgramRank (class, outParam s), fits_wpPre/twp/wpStep/pwp, HasRank.pwp/twp
  (two instance proofs duplicate the max bookkeeping).
### Adequacy.lean (241): wptp, wptp_step(s), pwp_not_stuck, wptp_progress(_steps), wptp_postconditions, structure Adequate (re-definition of Iris-Lean's
  `adequate`, which lives with the step-indexed wp upstream), pwp_strong_adequacy, pwp_invariance_result, pwp_progress, pwp_adequacy.
  nit: line 156-157 `with HΦ` on a mis-indented continuation line.
### TotalAdequacy.lean (245): step_append_inv ("copy of Iris-Lean's private lemma"), not_step_nil, step_singleton_inv (generic thread-pool facts in namespace
  NoStepIndex with generic names -> Prelude/upstream), twptpPre, twptp, twptp_* , twp_twptp, twptp_total, twp_total.
## ProgramLogic/Knowledge (4 files)
### Claims.lean (373)
- structure Claims (dec, mask, expr, pre, post : functions of the knowledge G); runOne, licence := family G (runOne G), relative J G := licence G ∪ J,
  valid β J G c := pre -∗ wpStep β (dec G) J (pwp … (relative J G) ⊥) (…), plain, Consistent β J G := ∀ c, G c ⊢ valid β J G c.
- `Claims.Consistent β J G` IS `Lattice.Consistent (A.valid β J) G` unfolded (proofs pass one for the other): second definition of one notion ->
  make it an abbrev of Lattice.Consistent. Same for TConsistent.
- closing: family_runOne_step, Consistent.licence_step, Consistent.pwp_close, Consistent.plain. known := Lattice.known (valid β J); known_intro/cofix/
  cofix_map/…; known_plain; valid_consequence; known_consequence; known_gwp_fupdLe (u=0); valid_of_fupdLe; Consistent.valid_fupdLe; known_le_known.
- credits relation transition systems (Hur–Dreyer–Neis–Vafeiadis POPL'12) in the module docstring: "consistent" comes from there. Check NOTICE/docs.
- u=0: valid_of_wpPre, pwp_of_claim (explanatory), Consistent.wpStep_relative, known_gwp_fupdLe. tests-only: known_cofix_map (Main stmt), known_consequence
  (Main stmt), known_intro_pure_step, known_cofix_pure_step, known_le_known.
- KEY STRUCTURE FINDING: TWO knowledge interfaces for programs: (a) Claims.known (flat family) — users: tests (6 files), Limits (2), Extensions/…/Replacement,
  Positions, AtRank.fits_known, CallsAlone.callsView_known (u=0); (b) Theory.known + Calls (formula layer) — the HeapLang interface, libs, examples.
  (b) uses from (a) only the structure, valid, Consistent, pwp_close/plain, valid_of_*, gwp_run, valid_consequence, valid_of_fupdLe.
### TotalClaims.lean (91): total, RunsBelow, tvalid := Lattice.measured lt (total β), TConsistent, tvalid_intro/elim(u=0), TConsistent.total, TGenerated,
  tknown, tknown_total (tests), tknown_intro (tests), tknown_cofix (u=0).
### AtRank.lean (94): Claims.AtRank (structure extends ProgramRank), fits_valid, fits_generated, fits_known (tests), fits_tvalid, fits_tgenerated, fits_tknown (tests).
### Positions.lean (83): valid_of_plain, known_of_plain (used); known_of_fupdLe, plain_known_of_fupdLe, negative_elim (= wand_mono_left), mixed_intro,
  mixed_elim ALL u=0 (no named user anywhere). File is on the path only because Calls.lean imports it for valid_of_plain.
## ProgramLogic/Formula (4 files)
### WeakestPre.lean (82): Level.gwpAt, Level.twpAt (abbrev), CallPos (inductive, Type 1), Level.claimsAt, Level.claimsAt_atRank.
### Calls.lean (641) — largest file of the program logic
- CallOp, calls (Fragment), tripleClaim, callMask/Expr/Pre/Post, Code.tripleClaim, Code.callClaim (pre = True), eval_* (4), Code.call, callsClaims,
  callsLicence, callsRelative, triples_le_family_runOne, triples_le_callsRelative (u=0), callsValidity, class Calls T J (outParams), preservesFits,
  Theory.wpAt/wp/plainAt/plain, knownRuns, valid_call, callsClaims_consistent, known_plain, …
- DOUBLING: ~18 rule pairs `X_triple` / `X` (X = the callClaim form, precondition True), the second derived from the first by true_sep boilerplate.
  u=0: triples_le_callsRelative, plain_tripleClaim, triples_le_knownRuns, known_of_knownRuns, known_consequence, known_gwp_fupdLe, pwp_of_tripleClaim,
  pwp_of_tripleClaim_wand. Many of the callClaim forms are tests/limits-only. Sig uses: wp_close, valid_of_pure_step(_triple), known_intro_pure_step(_triple),
  known_consequence_triple, gwp_run(_triple).
### CallsAlone.lean (79): callsOnly, callsTheory, callsTheory_calls (instance; tests 30, limits 16), callsView, callsView_valid, callsView_known (u=0).
### TotalCalls.lean (263): TotalCallOp (mask, expr, measure : Nat), totalCalls, totalTripleClaim, totalCall{Mask,Expr,Pre,Post} (mirror of Calls.lean's
  accessors), TotalCallsLt, totalCallsLt_wf, Code.totalTripleClaim/totalCallClaim, eval_* (3), totalCallsValidity, class TotalCalls T Expr,
  Theory.twp, Level.totalAt, Theory.total, totalCallsClaims_consistent, known_total, known_twp(_triple), known_of_twp(_triple).
- GENERALITY: measure fixed to Nat although Claims.tvalid is general in a well-founded `lt` (and the package has ordinals). Parameterize by a measure type.
- DUPLICATION with Calls.lean: accessors and eval lemmas; `TotalCallOp` could extend `CallOp`.
## Extensions (11 files, 1296 lines) — read 2026-12-21
- Importers of Extensions: ONLY Core.lean (umbrella), Tests (10 files), Limits/Model/FloorHandle. No Example, no Lib, no HeapLang uses any extension.
### Model/Knowledge/Monotone.lean (41): known_generated_eq_gfp (name: no "generated" in statement `known V = gfp V` -> `known_eq_gfp_of_monotone`), u=0 and
  mentioned in no test; le_knownAt_of_monotone, knownAt_eq_apply_of_monotone, knownAt_lfp (u=0), lfp_le_knownAt (u=0).
  VALUE: this is THE theorem that says the construction generalizes coinduction; it should be stated next to `known` (Model/Knowledge) and tested.
### Model/Knowledge/Robust.lean (120): Robust (Prop) vs robust (the form) — names differ by case only; knownAmong := gfp (robust A V); knownAmong_generated
  (known V = greatest robust knowledge among the generated class); knownAmong_le_known (no class closed under V and meets knows more); env (monotone envelope),
  exists_gfp_env_ne (gfp of the envelope need not be a fixed point: why not simply take the envelope). u=0: env_monotone, env_le, le_env_of_monotone,
  exists_gfp_env_ne (a Main statement!). `env F = robust (fun _ => True) F` definitionally-ish: two definitions of one construction (env is the special case).
### Model/Knowledge/Strata.lean (65): knownStrat (well-founded strata, each its own lattice); tests only. eq_knownStrat_of_const u=0 (Main statement).
### Model/Knowledge/Polarity.lean (185): imports ONLY Iris.ProofMode: a BI-generic calculus (Polarity, flip, replaces, Moves, rules per connective, weaken, comp,
  elim). Nothing about knowledge except the directory. u=0: pure, or, and, imp, persistently, bupd, weaken, comp (Main statement). Upstream candidate / own dir.
### Model/Tower/Floor.lean (51): floor r P := lift r (repr r P) — the coreflection onto Fits r; floor_intro/elim/mono/of_fits/fits_iff_floor_eq. Clean.
  u=0: floor_mono, fits_iff_floor_eq (the stated purpose of the file).
### Model/Formula/Above.lean (115): Level.Above (structure, Prop), fitsAll, fits_eval, fupdLe; Level.above (classical if), above_rest_*, above_above,
  above_algebraIn (instance, u=0), Theory.above, Theory.above_above.
### Model/Formula/Replacement.lean (148): replaceLocal (classical, via obtain/subst in a def — tactic-defined data), replaceLocal_inject/of_ne/cases,
  Polarity.inject(+pos/neg), Moves.claim_inject, Polarity.replaces_replaceLocal, Moves.to/of_replaceLocal, Theory.Generated.positive/negative (u=0 for negative).
  nit: `universe u v w x` with x used for signatures; namespace opened/closed twice (Formula) in one file.
### ProgramLogic/Formula/Import.lean (120): Level.promoteCall (native leaves of repr r' of the readings), Above.eval_callPre/Post_promoteCall, known_wp(_triple),
  known_wp_wand(_triple), import_plain(_triple), import_known. Same triple/plain doubling as Calls.lean.
### ProgramLogic/Formula/Replacement.lean (108) and ProgramLogic/Knowledge/Replacement.lean (83): the SAME eight rules twice (flat family / theory):
  replaces_known_plain, replaces_plain_known, withdraw(_persistent), deposit(_persistent), positive, negative (+ Generated.positive/negative at Model/Formula).
  In the flat file 6 of 10 have no named user.
### ProgramLogic/WeakestPre/Link.lean (260): CallSpec.Frames, Frames.of_const/empty/union/family/sep_spec (last three u=0), linkMap, linkMap_intro/galois/wpClo,
  wpStep_linkMap, wpStep_link, pwp_close_frame, pwp_link. One test (HiddenLibrary). Proof via Lattice.gpaco_bot_sim (so the simulation lemma has two users:
  gwp_sim and this).
## Lib (5 files, 1065 lines) — read 2026-12-21
- All five are line-for-line ports of Iris-Lean libraries from `iOwn` in Iris-Lean's IProp to `ownBaseNamed`/`ownBaseIn` in `iProp B GF`; each docstring
  names the upstream file and each declaration its upstream name (good practice, consistently done).
- GENERALITY (upstream): the ports exist because upstream libs are tied to Iris-Lean's `IProp GF`/`iOwn`. One abstract "ghost ownership" interface (a BI with
  an `own γ a` satisfying alloc/op/valid/update/mono/unit laws) would give each library once for both logics. Proposal for the Iris-Lean fork; until then Lib/ is
  ~1000 lines to keep in sync by hand.
- Fixed at `iProp B GF` (ordinal ranks, B : Type) although `ownBaseNamed` is general in the rank type: deliberate (one world for users), costs nothing in practice.
- Two idioms for "the base has X": bare `[Component (GenMap TokenR) B]` (Token, GhostVar, MonoNat) vs classes with outParam and refl/left/right instances
  (`GhostMapIn`, `HeapIn`: 3 instances each, copied). Check whether one generic instance from `Component` suffices.
- Notation is global `notation` and IDENTICAL to upstream's (`γ ↪VAR{dq} a` etc.): importing both libraries overloads every notation.
- USE: GhostMap (350 lines): users only itself + 2 tests. GhostVar (147): itself + tests. MonoNat: HeapLang/Lib (Counter, …). Token: HeapLang/Lib + Examples.
  Heap: HeapLang. So two of the four ghost libraries have no client in the package.
- names: `token_alloc_cofinite (G : List GName)` uses `G` (elsewhere the knowledge). `Lib/Heap/Heap.lean` is a one-file directory.
- Heap.lean: heapInterp, pointsTo, pointsTo_* laws, heap_update/alloc/alloc_big, fits_heapInterp/fits_pointsTo (Fits at any r; duplicates of the HasRank
  instances for explicit use), heapFrags + 4 lemmas, heapInit (heap FIRST component of a product — shape fixed), ownBase_heapInit, exists_heap_init,
  exists_heap_init_one (limits only). u=0: HeapIn.right, pointsTo_valid, pointsTo_ne, pointsTo_unpersist, HasRank.heapInterp.
## HeapLang core (Basic, Array, Laws, Total, Adequacy, HeapLang) — read 2026-12-21
- UPSTREAM FACT (checked): Iris-Lean's `BIFUpdate` has `except0 : (◇ |={E1,E2}=> P) ⊢ |={E1,E2}=> P` and masks `CoPset`. With ▷ := True (forced: the
  transfinite axiom `later_false_impl_sExists` fails for ▷ := id at the empty family), ◇Q = True, so `except0` is false for `fupd β d`: no BIFUpdate instance is
  possible, hence the restated laws/PM instances/`MakeFUpd`. Likewise upstream's `AbstractWP`/`LawfulAbstractWP`/`BindAbstractWP`
  (Iris/ProgramLogic/AbstractWeakestPre.lean) are stated over Iris-Lean's `IProp GF` and `|={E}=>`, so gwp cannot instantiate them and HeapLang's proof mode
  (upstream ProofMode.lean 1157 lines) is re-done (HeapLang/Tactics.lean 1245 + TacticLemmas 448). Root cause: `BI` bundles later. => upstream proposal.
- Upstream ProgramG-equivalent has step count, observations (prophecy), fork count; here `stateInterp : State → iProp` only. Docs say prophecy is not supported
  (two-foundations §…, usage §12, interface §8): OK, documented.
### Basic.lean (78): HeapLangIn (abbrev of HeapIn …), heapLangProgramG (instance), stateInterp_eq, heapLangProgramRank, purePrimStep_beta, scoped points-to
  notation in `NoStepIndex.HeapLangNotation`, `export Iris.HeapLang (BinOp.plus …)` so that upstream's delaborators resolve — workaround for an upstream
  printing defect (short names in delaborators); should be fixed upstream rather than exported here.
### Array.lean (132): `array` (name `NoStepIndex.array`, clashes with `Iris.HeapLang.array` when both namespaces open: the file itself must write
  `unfold NoStepIndex.array`), notation ↦∗, array_nil/singleton/app/cons, frame_array_cons, update_array(_read), private set_getElem?_self (List lemma),
  pointsTo_seq_array, allocCells_toSeq_pointsTo.
### Laws.lean (526) + Total.lean (167): each primitive law has THREE statements: wpPre_fold_X (any pre-fixed point), gwp_X, twp_X; 9 primitives + 7 array laws,
  and 7 `_vec` variants for gwp and twp each: ~70 theorems of which 16 carry a proof. The factoring through pre-fixed points is good (one proof); the statements
  could be generated (a macro/attribute) or stated once for a class "W is a pre-fixed point" with gwp/twp instances. gwp_fork_ctx is the one rule proved by
  unfolding (needs both hypotheses), gwp only. private post_value.
### Adequacy.lean (81): HeapBase M := HeapR … × M (abbrev) + high-priority UCMRA instance (performance workaround, documented), ownBase_heapInit_stateInterp,
  pwp_adequacy_heap(_pointsTo), twp_total_heap(_pointsTo). Statement: any β, any decoder d given by the user, call spec ∅.
## HeapLang/Sig (Basic, Invariants, Standard, Adequacy, Claims, Triple) — read 2026-12-21
- NAMING: `Sig` (a user's whole setting: resources, ghost constructor, nodes, asks, rank, algebras, validities) vs `Signature` (a list of fragments) vs
  `Fragment`; and the variable `S` is a `Signature` of nodes in Model/Formula but a `Sig` here, `A` the asks signature / a `Claims` family / an algebra.
- GENERALITY: `Sig` lives in HeapLang/Sig and is HeapLang-specific only through `BaseOf := HeapBase`, `stdAsks := callsOnly Exp Val ⊕ₛ …`,
  `stdValidities … [HeapLangIn B]`. The one-world user interface (Sig, words, claims rules, triples, adequacy at a signature: ~1400 lines + notation/printing
  ~1000) is therefore unavailable to any other language. Parameterize by a language package (Expr, Val, State, a base with its ProgramG/ProgramRank).
- Basic.lean (339): Sig.El, stdNodes, stdAsks, StdGF, BaseOf/nodesOf/asksOf/GFOf (defs, with "found in one step" instances: performance), stdAlgebras,
  stdValidities, levelOf, theoryOf, instances (levelOf_handles/connectives/algebraIn, theoryOf_calls/totalCalls/updates/validityIn/preservesFits),
  structure Sig (7 data fields + 4 instance fields), words: nodes asks Base GF level theory iProp Claim Know Code bound known Generated(class)
  fupdAt fupd callsAt gwpAt wpAt wp twpAt twp. Pattern `XAt G` / `X` consistent. `rank ≥ ω` required: reason to check in docs.
  Four spellings of the proposition type: Iris.IProp, NoStepIndex.IProp, NoStepIndex.iProp, Sig.iProp.
- Invariants.lean (104): Sig.inv (abbrev of Code.handle ↑N), inv_alloc, inv_alloc_self, inv_alloc_open (u=0), inv_acc (u=0; opened by iinv through instances),
  inv_ofForm, savedProp (abbrev), storable, savedProp_alloc/update/update_halves, storedUpdate_intro/elim. savedProp* and storedUpdate*: tests only.
- Standard.lean (43): heapSig (abbrev with 5 defaulted args + 2 implicit found by instance search): good usability device.
- Adequacy.lean (66): wp_adequacy(_pointsTo), twpAt_total(_pointsTo), twp_total(_pointsTo).
- Claims.lean (352): words tripleClaim/callClaim/totalTripleClaim/totalCallClaim/storedUpdateClaim (third layer of the same names: Formula.tripleClaim (Args),
  Code.tripleClaim (Local), Sig.tripleClaim (Claim)). Rules grid {intro, cofix, cofix_map} × {triple (premise as triple), triple_wand (premise as wand), call}:
  9 rules, all instances of `known_cofix_map_pure_step_triple_wand`; + total: known_twp(_triple), known_of_twp(_triple)(_wand). Users: Examples use
  known_wp (13), known_intro_pure_step (7), known_cofix_pure_step (4), known_cofix_map_pure_step (3); known_cofix_pure_step_triple u=0.
  Naming: `known_intro_pure_step` vs `known_of_twp`/`known_of_wp` (intro vs of). PM instances fromAssumption_known, asEmpValid_emp_entails (generic PM fact
  stated at S.iProp with a priority tweak -> upstream/ProofMode). private wand_of_triple.
- Triple.lean (267): triple_intro, triple_adequacy, total_triple_adequacy; nine one-line restatements under Iris-Lean's names in namespace Sig
  (gwp_of_wp, wp_wand, wp_mono, wp_fupd, fupd_wp, twp_wand, twp_mono, twp_fupd, fupd_twp): `Sig.twp_wand` (curried) shadows `NoStepIndex.twp_wand` (∗ form)
  inside namespace Sig — same short name, two statements; 5 of the 9 have no user. `wp_start` tactic + 6 delaborators live in this theorem file
  (Notation.lean/Printing.lean exist for that).
## Limits (11 files, 1086 lines) + Core.lean + NoStepIndex.lean — read 2026-12-21
- Each file in its own namespace `Limits.<Part>.<File>` (good: local names `call`, `family`, `known`, `up`, `down`, `hole` do not leak).
- LAYERING: Limits imports Tests (World ×2, OneShot, UpdateWorld) and Tests imports Limits (StoredTask → FloorHandle, Integration → UpdateLimit): the two
  directories depend on each other; Tests/ doubles as a fixture library (World imported by 7 tests + 2 limits). Fixtures need their own home.
- Model/Diagonal (49): diagonal d r, ne_diagonal, not_fits_diagonal — the Cantor/Russell argument for why a label of rank r cannot read as a prop at rank r.
- Model/NegativeFixpoint (39): curry, no_negative_fixpoint — BI-generic (imports only Iris), any consistent affine BI.
- Model/FloorHandle (44): floor_of_entails_exists_tag, floor_invAt.
- Model/NoRewriteUnderHandle (88): equal_reading_distinct_tags, wandCode, eval_wandCode(_ne), wandCode_handle_alloc, eval_inv_wandCode.
- Model/UpdateLimit (94): not_storedUpdate_elim_generated, up/down, known_down_run; three `example`s (tests inside Limits).
- Model/WorldUpdate (103): worldUpd neither monotone nor antitone (in Pred OneShot).
- ProgramLogic/UnguardedImport (102): Unguarded, known_of_unguarded, call_stuck, not_unguarded — the guard of `valid` is necessary. Excellent.
- ProgramLogic/LinkingLimit (110): licence_closed vs not_licence_le.
- ProgramLogic/NoSameRankImport (83): not_decAgree_top, not_fupdLe_top.
- ProgramLogic/PlainNotKnown (172): not_known_of_plain, not_negative_elim_plain, not_known_wand_of_plain_wand, known_inhabited (non-vacuity!).
- ProgramLogic/PlainNotKnownTask (202): plain_entails_iff (general criterion), ne_plain, **ne_valid: no knowledge equals its validity** (the validity functional
  of the calls has NO fixed point in this world) — the sharpest motivation for consistent knowledge (post-fixed point, not fixed point). Should be headline.
- VALUE: the Limits are among the best parts for publication: every side condition of the path cites a machine-checked counterexample, with non-vacuity
  witnesses (`known_inhabited`, `boxInv_inhabited`).
- name clash: directory `Limits/` vs file `Model/Inv/Limits.lean` (on the path).
- Core.lean (135): umbrella = everything but Examples/Tests/Limits, i.e. path + Prelude + ProofMode + Extensions + Lib + HeapLang (+Lib). "Core" ≠ "critical
  path" (README) ; second file named Core.lean (ProgramLogic/WeakestPre/Core.lean). NoStepIndex.lean (root) imports Core + all Tests + Limits + Examples:
  `import NoStepIndex` brings tests and examples to a downstream user; one lake library for everything.

## Documents and gate (lead, 2026-12-21 evening)

### Gate run (mine): `scripts/check-all.sh`, LEAN_NUM_THREADS=8, in my worktree at 5936b9ca+docs
- exit 0, "all checks passed". Output saved: tmp/review/gate-output.txt.
- step 1 build: "Build completed successfully (464 jobs)", no warning.
- step 2 layering: 207 files in module form; path 59 modules; table printed.
- step 3 citations: 0 not found. step 4 review guide: 206 files, 37107 lines; path 59 files, 11377 lines.
- step 5 Batteries lint: 13 findings, 13 expected -- all `unusedArguments`, instance arguments that only
  gate instance search: `invP [HasRank P r]`, `Theory.wpAt [Calls T J]`, `Theory.knownRuns [Calls T J]`,
  `Level.declared [AlgebrasFor ..]`, `Theory.declared [ValiditiesFor ..]`, `AlgebrasFor.single/sum`,
  `ValiditiesFor.single/sum`, `heapSig` (2), `RwSpinLock.isRwLock [∀ q, Means ..]`, 2 in Tests/Model/Ghost/Saved.
- step 6 axioms: declared []; sorryAx []; 5941 declarations checked; only propext, Classical.choice, Quot.sound;
  22 closed theorems and 118 main theorems; README list = Axioms.lean list (118).
- step 7 naming: 45 findings, all in the allow-list (scripts/naming-allow.txt), 0 dropped parts.
- step 8: docs/total-correctness-calls/TotalCalls.lean elaborates, 5 theorems print axioms (standard three).
- step 9 statement base: `Sig.triple_adequacy` is *stated with 291 definitions of the package* (243 in 44 files
  of the path, 48 beside it: HeapLang.Adequacy 2, HeapLang.Basic 2, HeapLang.Sig.Basic 38, Lib.Heap.Heap 6);
  `Sig.wp_adequacy` 293; `Sig.twp_total` 282; `Sig.total_triple_adequacy` 282.
  => FINDING (clarity of the headline): the statement of the closing theorem a reader must trust unfolds to
  ~290 definitions in 48 files, incl. the whole formula layer (level, theory, codes, knowledge). Compare with
  `pwp_adequacy_heap` (no formula layer) -- compute its base and offer it as the auditable headline.

### Facts about the package checked for the packaging findings
- 206 files under NoStepIndex/ (211 .lean in the package incl. scripts + root), 37,107 lines:
  Prelude 1/140, Model 40/7158, IProp 1/26, ProgramLogic 18/4193, ProofMode 5/1012, Extensions 11/1296,
  Lib 5/1065, HeapLang 35/7863 (Sig 8/2202, Lib 19/2964), Core 1/135, Examples 19/2728, Tests 59/10405, Limits 11/1086.
- **No Lean file has a copyright/licence header** (0 of 206 contain "Copyright"); scripts/check-all.sh has one.
  Root NOTICE says of Iris-Lean-derived files: "The header of each such file names the Iris-Lean file,
  reproduces its copyright notice and authors, and states that it was modified." That sentence is true of
  Lantana/ (to check) but false of no-step-index/: Lib/{Token,GhostVar,MonoNat,GhostMap,Heap/Heap}.lean,
  HeapLang/Lib/*.lean (ports of Iris-Lean's HeapLang libs), HeapLang/{Tactics,TacticLemmas,...} are adapted
  from Iris-Lean files (their docstrings say so: "Iris-Lean's ...") and carry no header. Upstream files
  carry "Copyright (c) The Iris-Lean Contributors / Released under Apache 2.0 ... / Authors: ...".
  => BLOCKER for publication (Apache-2.0 §4(c): retain attribution notices in derivative works).
- NOTICE's CRIS-lean paragraph locates the formula library at `NoStepIndex/ProgramLogic/Formula/`; the
  fragments/signatures/algebras now live in `NoStepIndex/Model/Formula/` (stale path).
- NOTICE has no entry for paco / gpaco (Model/Order/GPaco.lean follows the Coq paco library's `gpaco`
  -- names gpaco, gupaco, rclo, wcompatible are paco's); docs/consistent-knowledge.md §3 cites the POPL'13
  paper but not the library (and not the gpaco generalization, which is from the paco library / "An
  equational theory for weak bisimulation via generalized parameterized coinduction", Zakowski et al. CPP'20).
  Check GPaco.lean's docstring for the credit.
- lakefile: `linter.missingDocs = false` while README Conventions says "a definition has a docstring of a
  line or two (the linter asks for it)" -- which linter? (LintAll.lean runs Batteries linters: check whether
  docBlame is among the 7.) `weak.linter.iris.style.longLine = false` while R8 checks 100 columns itself.
- README Conventions: "every declaration is public" vs 26 `private` declarations in 16 files (Saved 3,
  RwSpinLock 3, Lib/Array 3, WSat 2, Soundness 2, Binders 2, TicketLock 2, Counter 2, TotalAdequacy 1,
  Adequacy 1, Inv/Limits 1, Invariants 1, Inv/Fits 1, Sig/Claims 1, Laws 1, HeapLang/Array 1).
- README says names follow `docs/naming.md`; that file is the *Lantana main development's* naming note
  (examples: lwp, Obl, TrSpec; lint `scripts/naming/lint.sh`), not the prototype's; it contains the rule
  "One fact has one name: a lemma is not restated under another name, in another layer or with other
  implicit arguments", which the prototype's Sig.* restatements and the flat/Theory rule families break,
  and "Types ... UpperCamelCase", which `iProp`, `Sig.iProp`, `Sig.nodes` ... break (45 allow-listed findings).
- Gate couples to files outside the package: ../docs/*.md (citations, review guide counts) and
  ../docs/total-correctness-calls/TotalCalls.lean (a Lean file in docs/ declaring into `NoStepIndex.*`).
- docs/two-foundations.md line 1600: stray `>>>` (introduced by f35f9456, 2026-12-19).

### docs/two-foundations.md (1933 lines, read in full)
- Accurate against the code wherever I checked (definitions quoted match; rule tables match names).
- It is long because it doubles as reference manual: §5 (formula language) is 940 of 1933 lines, i.e. the
  "one layer above" takes half the theory document. §6 has "what you will not find", an honest list incl.
  11 statements no test uses -- but my census finds far more (see unused2.tsv): on the path 78 theorems are
  referenced by nothing (57 Model + 21 ProgramLogic), 43 of them cited in no document.
- Glossary "Letters" table concedes the overloads (S: set of cells / node signature / interface signature;
  A: asks signature / family of claims; L: level / lattice; u: world below / cut; r: rank / gwp hypothesis;
  a: resource / local claim; c: cell label / claim; i: name / slot; s t: rank / polarity; x y; p q).
- "world" has two meanings (glossary says so): the resource of the tower and "a choice of parameters".
- The doc states the predicative limit and the knowledge limits clearly; credits Nola (magic derivability =
  `Generated`/`known` exactly; "We learned the canonical class from Nola"), RTS, parametric bisimulation,
  paco, CRIS, approximation fixpoint theory in consistent-knowledge.md §3. two-foundations.md itself cites
  only CRIS; Nola is not mentioned in two-foundations.md, README, usage, or any Lean file: the central
  definition `Lattice.Generated`/`known` (Model/Knowledge/Knowledge.lean) carries no credit in the code.
- consistent-knowledge.md §3: stratified storage (the tower: ranks, "ghost state of rank r stores props about
  the world below r") has NO related-work discussion: no comparison with predicative/stratified higher-order
  logics (e.g. iCAP/HOCAP-style stratification, universe-stratified invariants, "Later credits"/"Transfinite
  Iris" as alternatives, Nola's own syntactic stratification, CRIS's staged syntax is mentioned). For
  publication the first foundation needs its related work.

### Unreferenced declarations (tmp/census/unused.py, cited.py -> unused2.tsv)
- 721 primary declarations have no *named* user; 528 of them also occur in no example, macro or gate file.
- theorems used nowhere / of which cited in no document, by part: Model 57/35, ProgramLogic 21/8,
  Extensions 23/3, Lib 27/22, HeapLang 42/37, HeapLang/Lib 9/0, HeapLang/Sig 5/0, ProofMode 1/1,
  Examples 17/3, Tests 97/30, Limits 15/10 (for Examples/Tests/Limits these are mostly end results).

### Corrections to the block above (checked)
- GPaco.lean's module docstring does credit "`gpacoN.v` of the Coq library `paco`" (good). What is missing is
  only a NOTICE entry (paco is BSD-3; the CRIS entry shows the house style "follows the pattern, no file copied").
- "the linter asks for it" (docstrings) = Batteries' `docBlame`, one of the 7 linters of scripts/LintAll.lean
  (`unusedArguments, docBlame, checkType, synTaut, unusedHavesSuffices, impossibleInstance, nonClassInstance`);
  so the README sentence is true; only the wording is ambiguous next to `linter.missingDocs = false`.
- Licence headers: Lantana/ has them in 196 of 196 files; no-step-index/NoStepIndex/ in 0 of 206.

## Session 3 additions (lead, 2026-12-21 late) — findings not yet above

### T-KNOWN. Is `Generated` the right class? (Lean-checked: tmp/checks/Chain.lean, all pass)
- `Chain V` := least class closed under `y ↦ y ⊓ V y` and meets (the deflationary iteration from ⊤, i.e. the classical
  deflationary fixed point / transfinite approximation sequence). `knownC V := sInf (Chain V)`.
- Proved: `knownC_consistent`, `Chain.knownC_le_apply` (elimination), `knownC_coind` (coinduction, same shape),
  `le_knownC` (introduction), `Chain.mem` (induction, weaker closure hyp.), `Chain.generated` (Chain ⊆ Generated, so every
  property of all generated knowledges — Fits, plainness … — holds on the chain), `known_le_knownC`,
  `knownC_eq_gfp` (monotone V), `knownAmong_chain : knownAmong (Chain V) V = knownC V`,
  `knownAmong_le_knownC` (optimality for every class closed under meets and under `y ↦ y ⊓ V y` — weaker hypothesis than
  `knownAmong_le_known`), `knownAmong_generated_le`.
- STRICT example `V₀` on `Fin 3 → Prop` (found by brute force: none on 1 or 2 claims, 16,524 of 200,000 sampled maps on 3):
  V ⊤ = {a}, V {a} = {a,b}, V {a,b} = ∅ (a's validity depends negatively on b; b's on itself). known V₀ = ∅,
  knownC V₀ = {a}; {a} is consistent. `known_lt_knownC`.
- In the whole package the constructor `Generated.apply` is used only in Knowledge.lean (l.46 `known_le_apply`, where
  `y ⊓ V y ≤ V y` would do; l.86/89 `same_generated`; l.101 `Generated.comp`) and Robust.lean l.77. No rule of the program
  logic, no test, no limit uses that the class is closed under `V`.
- docs/consistent-knowledge.md §1.4 says "there are two extreme choices … Optimality says that the second choice loses
  nothing against any class in between" — true only among classes closed under V; that requirement is not motivated.
  No mention of inflationary/deflationary fixed points anywhere (grep) although that is THE classical canonical
  post-fixed point of a non-monotone map. => theory finding of the first order: decide and document.
- Cut.lean relation: every consistent x is `knownAt x V`; so {a} is reachable with the cut u = {a}, but the cut must be
  supplied; knownC is canonical.

### Lean checks (tmp/checks): Check1.lean (C1 Fits ✓-hyp redundant; C2/C2' Claims.Consistent/TConsistent = Lattice.Consistent
  by Iff.rfl), Check2.lean (C3 `GhostMapR K V H = HeapR K V H := rfl` passes; C4 `NoStepIndex.twp_wand` (∗ form) vs
  `Sig.twp_wand` (curried) — one short name two statements; C5 four spellings of the proposition type), Base.lean
  (statement bases), Chain.lean.

### Statement bases (Base.lean): Sig.triple_adequacy 291 defs/48 files; Sig.wp_adequacy 293/48; pwp_adequacy_heap 118/25
  (no Formula, no Knowledge); pwp_adequacy 105/22; twp_total_heap 101/21; fupd_soundness_of_holds 73/13.
  => adequacy does not rest on the second foundation; present the small-base theorem as the soundness headline.

### Declaration-level closure of the interface (census/out/path-closure.tsv): 1,376 path declarations; first reached from
  HeapLang/Sig 738; +HeapLang/HeapLang.Lib/ProofMode 109; +Examples 6; +Lib/Extensions 88; +Limits 62; +Tests 197; never 176.
  523 (38%) used by nothing a user touches. Per-directory table in the summary of the session (kept in census/out).
### Unreferenced: 608 declarations no named declaration mentions (498 also in no remaining example/macro/gate file).

### Other new items
- Publication blocker: 0 of 206 files carry a licence/copyright header; NOTICE asserts adapted files carry one; NOTICE's
  CRIS path stale (`ProgramLogic/Formula/` → `Model/Formula/`); no paco entry.
- Total correctness asymmetry: library twp = lfp (wpPre) has no call spec; general twpJ in docs/total-correctness-calls/
  TotalCalls.lean (721 lines, declares into NoStepIndex.*, gate step 8) — half-way state.
- ProgramLogic fixed at Ordinal.{0}/Type/Type 1 by choice (types only, no ordinal lemma used).
- GhostMapR = HeapR (rfl): Lib/GhostMap (350) and Lib/Heap/Heap (357) restate parallel laws; upstream builds gen_heap on
  ghost_map.
- README "every declaration is public": 26 private declarations in 16 files. README cites the main development's
  docs/naming.md, whose rules the prototype breaks (45 allow-listed).
- docs/no-step-index-interface.md is a stale process record; two-foundations.md l.1600 stray `>>>`.
- No related work for the stratification foundation; Nola credited only in consistent-knowledge.md.

### Examples reader finished (tmp/review/examples.md, 1792 lines) — headline findings to verify and use:
  not minimal (10 files show every capability; 5 files test a law or a ported library); RecursiveMailbox written against the
  model (~20 Model names, `.{1}`); ~275 lines second copies of proof text; `runs` defined 3× (LockClient:81, Callback:49,
  LockedCallback:66); `heapSig (ExtRes := GenMap TokenR)` under three names; no default for `hstep` in the family rule;
  `wp_par` takes one code and one proposition; 7 closing theorems with postcondition True (2 in README Main theorems);
  "three invariants" (README:400, NestedLocks:8) should be two; global anonymous instances pick implementations;
  dead: Twice.tick (docstring false), EvenOdd.odd_known, Callback.keep_run; StoredTask:13 docstring wrong.

## Session 3, part 2 — census corrected, two structural findings

### CENSUS FIX (my own defect): private declarations were dropped on the "used" side (Name.isInternalDetail is true for
  `_private.…` names), so lemmas reached only through a private helper (wptp_step, step_append_inv, twptp_perm, fits_ownD,
  wpPre_fp_step_inv, cell lemmas …) were wrongly "never reached". Fixed in Census.lean (`isDetail` looks through the private
  prefix; private declarations are rows with kind `private …`; edges.tsv is complete). CORRECTED NUMBERS:
  - primary declarations 3,784 = 3,460 of the package (27 private) + 324 named examples.
  - path declarations 1,389: first reached from Sig 761; +HeapLang/HeapLang.Lib/ProofMode 110; +Examples 6;
    Lib/Extensions only 87; Limits only 62; Tests only 197; never 166.  => 878 reached from the user side (63.2%),
    511 (36.8%) not; 628 (45.2%) outside the closure of HeapLang/Sig.
  - per directory (sig / +hl,hllib,pm / +ex / lib,ext / limits / tests / never):
    IProp 1: 1/0/0/0/0/0/0; Model/Combined 9: 2/0/0/2/0/5/0; Model/Formula 218: 102/43/4/5/7/33/24;
    Model/Ghost 135: 41/7/0/3/3/37/44; Model/Inv 204: 114/17/0/21/14/27/11; Model/Knowledge 41: 14/0/0/9/3/8/7;
    Model/Logic 106: 66/11/0/7/9/3/10; Model/Order 107: 78/2/0/10/1/4/12; Model/Tower 169: 106/2/1/2/1/39/18;
    ProgramLogic/Formula 114: 63/0/0/8/14/12/17; ProgramLogic/Knowledge 62: 23/0/0/8/4/16/11;
    ProgramLogic/WeakestPre 223: 151/28/1/12/6/13/12.
  - unreferenced unchanged: 608 (498 in no example/macro/gate file either).

### S-COMBINE. The combination of the two foundations has no consumer on the user's side (kernel-level, census/cut.py)
- `Sig` demands `extValidities.PreservesFitsAll` (field; hypothesis of `heapSig`; every example signature carries it).
  Its only consumer is `Sig.theoryOf_preservesFits` (HeapLang/Sig/Basic.lean:194), used only by Tests/Interface/Extended
  (2 examples). `Theory.PreservesFits` → `Theory.fits_valid` → `fits_generated` → `fits_known` → {Extensions `Theory.above`,
  `above_above`; `Theory.interp_known_stratified` (tests only); tests}.
- `Model/Combined/KnownFits.lean`: fits_known, FitsAll.inf, fits_knownAt, same_known_of_fitsAll, storable_and_fits_known are
  tests-only; FitsAll.sInf, fits_generated Extensions-only; the user side reaches only the definition `FitsAll` (+ fits_pureImp).
- `python3 cut.py out '[Pp]reservesFits'`: of the 878 path declarations reached from the user side, 65 are reached ONLY through
  the PreservesFits obligation: Stratified, DecBelow(+of_stratified), fits_dec, fits_fupd(_of_le), fits_wsat, fits_ownD/E,
  fits_pend, Fits.bupd/sExists/sForall, fits_gfp_on/lfp_on, CallSpec.PreservesFits(+empty, union), PostFits, FitsConf,
  fits_wpPre/wpStep/pwp/twp/call, ProgramRank.mono, Claims.AtRank(+fits_valid, fits_tvalid), Level.claimsAt_atRank,
  Level.fits_eval/stratified, the *_preservesFits(All) instances, six gpaco lemmas, pwp_eq_gfp.
- WHY: the invariant rules of the formula layer (`Level.inv_acc/inv_alloc`, `handle_acc/alloc`) hold at EVERY knowledge `G`
  (no `Generated`, no `FitsAll` hypothesis): a knowledge-dependent body is stored as syntax and re-read; nothing has to fit.
  Fitting of what is known is needed only to store an update/wp natively (rank inference at the decoder of what is known) or
  to put a level above a theory (Extensions `Above`, `Import`) — neither is offered by `Sig`.
- => decide: (a) offer it in the interface and show a case study that needs it, or (b) drop the obligation from `Sig`
  (signatures and user validities get simpler) and move Combined/ + the fitting-of-wp material to Extensions.

### S-HEADLINE. Named headline theorems that the user side does not use (it reaches the same facts by other lemmas)
- `Lattice.known_consistent` (first reached from Lib/Extensions), `Lattice.Generated.mem` (ext), `Lattice.le_known`,
  `known_eq_sInf`, `known_mem`, `same_generated`, `same_known`, `Generated.comp`, `known_comp` (tests only),
  `Theory.known_cofix` (tests), `Claims.known_intro`/`known_cofix` (limits only), `fupd_soundness(_mask)` (limits only).

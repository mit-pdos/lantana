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

import CallStudy.Comparison

/-! Recover the six Call.lean rules and test where their hypotheses are exact. -/

namespace NoStepIndex.CallStudy
open Iris BI Iris.Std.LawfulSet Iris.ProgramLogic Iris.ProgramLogic.Language
open ToVal (ofVal)
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
  {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
  {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {S T J : CallSpec B GF Expr Val}
  {r g u v W : Conf B GF Expr Val → iProp B GF}
  {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF}

/-- Both hypotheses can be used after a call. The operation can be in context. -/
theorem invoke_context (K : Expr → Expr) [hK : Context K] :
    J.spec (gwpConf β d J (Lattice.sup g r) (Lattice.sup g r)) E e
        (fun w => gwp β d J (Lattice.sup g r) (Lattice.sup g r) E (K (ofVal w)) Φ) ⊢
      gwp β d J r g E (K e) Φ := by
  have step : wpStep β d J (gwpConf β d J (Lattice.sup g r) (Lattice.sup g r))
      (E, K e, Φ) ⊢ gwp β d J r g E (K e) Φ :=
    Lattice.gpaco_step_gen wpStep_monotone _
  refine Entails.trans ?_ step
  refine Entails.trans ?_ call_wpStep
  rw [CallSpec.call_eq]
  iintro H
  iexists K, e
  isplitr [H]
  · ipureintro
    exact ⟨hK, rfl⟩
  · iexact H

/-- Only this instance needs to be supplied by J. -/
theorem invoke_at
    (h : S.spec W E e Φ ⊢ J.spec (gwpConf β d J (Lattice.sup g r) (Lattice.sup g r)) E e Φ) :
    S.spec W E e Φ ⊢ gwp β d J r g E e Φ :=
  h.trans <| (J.mono_post fun _ => gwp_value).trans (invoke_context (fun x => x))

theorem gwp_call_le (h : S ≤ J) :
    S.spec (gwpConf β d J g g) E e Φ ⊢ gwp β d J r g E e Φ :=
  invoke_at <| (h _ _ _ _).trans <|
    J.mono (Lattice.gpaco_monotone wpStep_monotone Lattice.le_sup_left Lattice.le_sup_left) _ _ _

/-- At arbitrary W it is the contextual calls that give an exact test. -/
theorem step_iff :
    wpStep β d S W ≤ wpStep β d T W ↔ S.call W ≤ wpStep β d T W := by
  refine ⟨fun h ⟨_, _, _⟩ => call_wpStep.trans (h _), fun h ⟨_, _, _⟩ => ?_⟩
  exact (fupd_mono (or_elim wpPre_wpStep (h _))).trans fupd_trans

theorem step_of_bare
    (bind : ∀ K : Expr → Expr, Context K → ∀ E e Q,
      W (E, e, fun w => W (E, K (ofVal w), Q)) ⊢ W (E, K e, Q))
    (ops : ∀ E e Q, S.spec W E e Q ⊢ wpStep β d T W (E, e, Q)) :
    wpStep β d S W ≤ wpStep β d T W := by
  apply step_iff.2
  rintro ⟨E, e, Φ⟩
  rw [CallSpec.call_eq]
  refine exists_elim fun K => exists_elim fun e' => pure_elim _ sep_elim_left fun h =>
    sep_elim_right.trans (pure_elim _ (S.not_value _ _ _ _) fun hn => ?_)
  obtain ⟨hK, rfl⟩ := h
  exact (ops _ _ _).trans <| sep_emp.2.trans <|
    wpStep_bind K hn subset_refl (fun _ => sep_emp.1.trans (bind K hK _ _ _)) fun _ => .rfl

theorem step_bare_iff
    (bind : ∀ K : Expr → Expr, Context K → ∀ E e Q,
      W (E, e, fun w => W (E, K (ofVal w), Q)) ⊢ W (E, K e, Q))
    (value : ∀ E (w : Val) (Q : Val → iProp B GF), Q w ⊢ W (E, ofVal w, Q)) :
    wpStep β d S W ≤ wpStep β d T W ↔
      ∀ E e Q, S.spec W E e Q ⊢ wpStep β d T W (E, e, Q) :=
  ⟨fun h E _ Q => (S.mono_post fun w => value E w Q).trans
    (CallSpec.call_intro.trans (step_iff.1 h _)), step_of_bare bind⟩

theorem wpStep_union
    (bind : ∀ K : Expr → Expr, Context K → ∀ E e Q,
      W (E, e, fun w => W (E, K (ofVal w), Q)) ⊢ W (E, K e, Q))
    (ops : ∀ E e Q, S.spec W E e Q ⊢ wpStep β d J W (E, e, Q))
    (a : Conf B GF Expr Val) : wpStep β d (S ∪ J) W a ⊢ wpStep β d J W a :=
  step_iff.2 (fun x => (CallSpec.call_union x).1.trans
    (or_elim (step_iff.1 (step_of_bare bind ops) x) (step_iff.1 (Std.le_refl _) x))) a

/-- Exact closing at any shared guard. The callback family includes that guard
immediately. This specializes to the closed test in Call.lean. -/
theorem close_iff :
    pwpConf β d (S ∪ J) g ≤ pwpConf β d J g ↔
      ∀ E e Q, S.spec (gwpConf β d (S ∪ J) g g) E e Q ⊢
        wpStep β d J (gwpConf β d (S ∪ J) g g) (E, e, Q) := by
  constructor
  · intro h E e Q
    exact (gwp_call_le CallSpec.le_union_left).trans <| (h (E, e, Q)).trans <|
      pwp_unfold.1.trans (wpStep_monotone (fun ⟨_, _, _⟩ =>
        gwp_mono_callSpec CallSpec.le_union_right) _)
  · intro ops
    refine compare_guarded (fun _ _ _ => .rfl) Lattice.gpaco_base ?_
    let g' := Lattice.sup g (pwpConf β d (S ∪ J) g)
    have next : gwpConf β d (S ∪ J) g g ≤ gwpConf β d J g' g' :=
      diagonal_le (fun _ _ _ => .rfl) (Std.le_trans Lattice.le_sup_left Lattice.gpaco_base)
        (Std.le_trans Lattice.le_sup_right Lattice.gpaco_base)
    intro E e Q
    exact or_elim ((ops E e Q).trans ((wpStep_monotone next _).trans gwp_step))
      ((J.mono next _ _ _).trans invoke)

/-- The original coverage premise on g is redundant after closing. -/
theorem wpStep_close
    (ops : ∀ E e Q, S.spec (pwpConf β d (S ∪ J) ⊥) E e Q ⊢
      wpStep β d J (pwpConf β d (S ∪ J) ⊥) (E, e, Q))
    (a : Conf B GF Expr Val) :
    wpStep β d (S ∪ J) (pwpConf β d (S ∪ J) ⊥) a ⊢ gwpConf β d J ⊥ g a := by
  obtain ⟨E, e, Q⟩ := a
  exact pwp_unfold.2.trans <| (close_iff.2 ops (E, e, Q)).trans gwp_of_pwp_bot

theorem pwp_close
    (ops : ∀ E e Q, S.spec (pwpConf β d (S ∪ J) ⊥) E e Q ⊢
      wpStep β d J (pwpConf β d (S ∪ J) ⊥) (E, e, Q)) :
    pwp β d (S ∪ J) ⊥ E e Φ ⊢ pwp β d J ⊥ E e Φ :=
  close_iff.2 ops (E, e, Φ)


open CallSpec (family triples)

/-- The intermediate ambient specification in the second premise is optional.
It makes immediate delegation to the first group available. -/
theorem union_iff :
    pwpConf β d (S ∪ T ∪ J) g ≤ pwpConf β d J g ↔
      (∀ E e Q, S.spec (gwpConf β d (S ∪ T ∪ J) g g) E e Q ⊢
        wpStep β d J (gwpConf β d (S ∪ T ∪ J) g g) (E, e, Q)) ∧
      (∀ E e Q, T.spec (gwpConf β d (S ∪ T ∪ J) g g) E e Q ⊢
        wpStep β d (S ∪ J) (gwpConf β d (S ∪ T ∪ J) g g) (E, e, Q)) := by
  rw [close_iff]
  refine ⟨fun h => ⟨fun E e Q => or_intro_l.trans (h E e Q), fun E e Q =>
    or_intro_r.trans ((h E e Q).trans (wpStep_mono_callSpec CallSpec.le_union_right _))⟩, ?_⟩
  exact fun ⟨h₁, h₂⟩ E e Q => or_elim (h₁ E e Q)
    ((h₂ E e Q).trans (wpStep_union (fun K _ _ _ _ => gwp_bind K) h₁ _))

theorem pwp_close_union
    (h₁ : ∀ E e Q, S.spec (pwpConf β d (S ∪ T ∪ J) ⊥) E e Q ⊢
      wpStep β d J (pwpConf β d (S ∪ T ∪ J) ⊥) (E, e, Q))
    (h₂ : ∀ E e Q, T.spec (pwpConf β d (S ∪ T ∪ J) ⊥) E e Q ⊢
      wpStep β d (S ∪ J) (pwpConf β d (S ∪ T ∪ J) ⊥) (E, e, Q)) :
    pwp β d (S ∪ T ∪ J) ⊥ E e Φ ⊢ pwp β d J ⊥ E e Φ :=
  union_iff.2 ⟨h₁, h₂⟩ (E, e, Φ)

variable {α : Type _} {tok : α → iProp B GF} {part : α → CallSpec B GF Expr Val}

theorem family_iff :
    pwpConf β d (family tok part ∪ J) g ≤ pwpConf β d J g ↔
      ∀ i E e Q, tok i ∗ (part i).spec (gwpConf β d (family tok part ∪ J) g g) E e Q ⊢
        wpStep β d J (gwpConf β d (family tok part ∪ J) g g) (E, e, Q) := by
  rw [close_iff]
  exact ⟨fun h i E e Q => (exists_intro i).trans (h E e Q), fun h E e Q =>
    exists_elim fun i => h i E e Q⟩

theorem pwp_close_family
    (h : ∀ i E e Q, tok i ∗ (part i).spec (pwpConf β d (family tok part ∪ J) ⊥) E e Q ⊢
      wpStep β d J (pwpConf β d (family tok part ∪ J) ⊥) (E, e, Q)) :
    pwp β d (family tok part ∪ J) ⊥ E e Φ ⊢ pwp β d J ⊥ E e Φ :=
  family_iff.2 h (E, e, Φ)

/-- Only immediate delegations must decrease. The continuation retains the entire family. -/
theorem staged_iff {R : α → α → Prop} (wf : WellFounded R) :
    pwpConf β d (family tok part ∪ J) g ≤ pwpConf β d J g ↔
      ∀ i E e Q, tok i ∗ (part i).spec (gwpConf β d (family tok part ∪ J) g g) E e Q ⊢
        wpStep β d (family (fun j => iprop(⌜R j i⌝ ∗ tok j)) part ∪ J)
          (gwpConf β d (family tok part ∪ J) g g) (E, e, Q) := by
  rw [family_iff]
  refine ⟨fun h i E e Q =>
    (h i E e Q).trans (wpStep_mono_callSpec CallSpec.le_union_right _), ?_⟩
  intro h i
  induction i using wf.induction with
  | h i ih =>
    intro E e Q
    refine (h i E e Q).trans (wpStep_union (fun K _ _ _ _ => gwp_bind K) ?_ _)
    intro E' e' Q'
    refine exists_elim fun j => sep_assoc.1.trans ?_
    exact pure_elim _ sep_elim_left fun hj => sep_elim_right.trans (ih j hj E' e' Q')

omit [ProgramG B GF State Val] [InvIn GF U] in
/-- The generating occurrence of a declared triple, before any weakening. -/
theorem triple_here {P : α → iProp B GF} {op : α → Expr} {mask : α → NSet Name}
    {post : α → Val → iProp B GF} (i : α) (hn : toVal (op i) = none) :
    P i ⊢ (triples P op mask post).spec W (mask i) (op i) (post i) := by
  iintro H
  iexists i
  iframe H
  isplit
  · ipureintro
    exact ⟨rfl, subset_refl, hn⟩
  · iintro %w H
    iexact H

/-- Clients of the ordinary triple constructor can omit the quantification over
all weakenings. A declaration for a value contributes no call. -/
theorem triples_iff {P : α → iProp B GF} {op : α → Expr} {mask : α → NSet Name}
    {post : α → Val → iProp B GF} :
    pwpConf β d (triples P op mask post ∪ J) g ≤ pwpConf β d J g ↔
      ∀ i, toVal (op i) = none → P i ⊢
        wpStep β d J (gwpConf β d (triples P op mask post ∪ J) g g) (mask i, op i, post i) := by
  rw [close_iff]
  constructor
  · exact fun h i hn => (triple_here i hn).trans (h (mask i) (op i) (post i))
  · intro h E e Q
    iintro ⟨%i, HP, %hi, HK⟩
    obtain ⟨rfl, hm, hn⟩ := hi
    iapply wpStep_weaken (W := gwpConf β d (triples P op mask post ∪ J) g g)
      (W' := gwpConf β d (triples P op mask post ∪ J) g g)
      (Ψ := post i) (Φ := Q) hm (fun _ => gwp_weaken hm) (fun _ => .rfl)
    isplitl [HP]
    · iapply h i hn $$ HP
    · iintro %w H
      imodintro
      iapply HK $$ H

/-- At the target callback family, bare invocability is exactly a local step test.
Here the guard is arbitrary and there is no immediate assumption. -/
theorem invocable_iff :
    (∀ E e Q, S.spec (gwpConf β d J g g) E e Q ⊢ pwp β d J g E e Q) ↔
    wpStep β d S (gwpConf β d J g g) ≤ wpStep β d J (gwpConf β d J g g) := by
  rw [step_bare_iff (W := gwpConf β d J g g) (fun K _ _ _ _ => gwp_bind K) (fun _ _ _ => gwp_value)]
  exact ⟨fun h E e Q => (h E e Q).trans pwp_unfold.1,
    fun h E e Q => (h E e Q).trans pwp_unfold.2⟩

/-- Independence from the callback argument, or just the reverse entailment at this
pair of families, makes target invocability sufficient for elimination. -/
theorem close_at_target_iff
    (back : ∀ E e Q, S.spec (gwpConf β d (S ∪ J) g g) E e Q ⊢
      S.spec (gwpConf β d J g g) E e Q) :
    pwpConf β d (S ∪ J) g ≤ pwpConf β d J g ↔
      ∀ E e Q, S.spec (gwpConf β d J g g) E e Q ⊢ pwp β d J g E e Q := by
  have inc : gwpConf β d J g g ≤ gwpConf β d (S ∪ J) g g :=
    fun ⟨_, _, _⟩ => gwp_mono_callSpec CallSpec.le_union_right
  refine ⟨fun h E e Q => (S.mono inc _ _ _).trans
    ((gwp_call_le CallSpec.le_union_left).trans (h (E, e, Q))), fun h => close_iff.2 ?_⟩
  exact fun E e Q => (back E e Q).trans <| (h E e Q).trans <|
    pwp_unfold.1.trans (wpStep_monotone inc _)

/-- A target-only client API for ordinary triples. The implementation proof need
never mention the joined specification, the one-step functional or a context. -/
theorem triples_target_iff {P : α → iProp B GF} {op : α → Expr} {mask : α → NSet Name}
    {post : α → Val → iProp B GF} :
    pwpConf β d (triples P op mask post ∪ J) g ≤ pwpConf β d J g ↔
      ∀ i, toVal (op i) = none → P i ⊢ pwp β d J g (mask i) (op i) (post i) := by
  have back (X Y : Conf B GF Expr Val → iProp B GF) (E e Q) :
      (triples P op mask post).spec X E e Q ⊢ (triples P op mask post).spec Y E e Q := .rfl
  rw [close_at_target_iff (S := triples P op mask post) (β := β) (d := d)
    (J := J) (g := g) (back _ _)]
  constructor
  · exact fun h i hn => (triple_here i hn).trans (h (mask i) (op i) (post i))
  · intro h E e Q
    iintro ⟨%i, HP, %hi, HK⟩
    obtain ⟨rfl, hm, hn⟩ := hi
    iapply gwp_wand (Φ := post i)
    isplitl [HP]
    · iapply gwp_mask_mono hm
      iapply h i hn $$ HP
    · iexact HK

/-- The old intermediate conclusion, at every sufficiently large guard, is itself
equivalent to universal closing. Sufficiency is parameterized coinduction. -/
theorem auxiliary_iff :
    pwpConf β d (S ∪ J) ⊥ ≤ pwpConf β d J ⊥ ↔
      ∀ g, pwpConf β d (S ∪ J) ⊥ ≤ g →
        wpStep β d (S ∪ J) (pwpConf β d (S ∪ J) ⊥) ≤ pwpConf β d J g := by
  refine ⟨fun h _ _ => wpStep_close (close_iff.1 h), fun h => ?_⟩
  rintro ⟨_, _, _⟩
  exact pwp_pcoind fun ⟨_, _, _⟩ => pwp_unfold.1.trans (h _ (Std.le_refl _) _)

end NoStepIndex.CallStudy

-- Check the entire transitive import graph before the application modules are loaded.
run_cmd do
  let env ← Lean.getEnv
  if env.header.moduleNames.contains `NoStepIndex.ProgramLogic.WeakestPre.Call then
    throwError "Independent derivation imports Call.lean"

import CallStudy.Rules
import NoStepIndex.Limits.ProgramLogic.UnguardedImport

/-! Counterexamples in the actual HeapLang model. The example uses the explicit callback
argument of a CallSpec, in addition to the implicit continuation of a call. -/

noncomputable section
namespace NoStepIndex.CallStudy.Limits
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Exp Val State)
open ToVal (ofVal)
open HeapLangNotation Ordinals

variable {M : Type} [UCMRA M] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] {β : Bound Ordinal.{0}}
  {d : Label Ordinal.{0} (HeapBase M) GF U → iProp (HeapBase M) GF}

abbrev bad : Exp := hl(#(0 : Int) #(0 : Int))
abbrev good : Exp := hl(v(λ _, #()) #())
abbrev ok : Val → iProp (HeapBase M) GF := fun _ => iprop(⌜True⌝)

abbrev one (e : Exp) (P : iProp (HeapBase M) GF) : CallSpec (HeapBase M) GF Exp Val :=
  CallSpec.triples (fun _ : Unit => P) (fun _ => e) (fun _ => ⊤) (fun _ => ok)

/-- An operation requiring the designated callback WP. -/
def forward (op body : Exp) : CallSpec (HeapBase M) GF Exp Val where
  spec W := (one op (W (⊤, body, ok))).spec W
  mono _ _ h _ _ _ := exists_mono fun _ => sep_mono_left (h _)
  wand W := (one op (W (⊤, body, ok))).wand W
  not_value W := (one op (W (⊤, body, ok))).not_value W
  mask_mono W := (one op (W (⊤, body, ok))).mask_mono W

/-- The degenerate case forwards straight to itself. -/
abbrev gate : CallSpec (HeapBase M) GF Exp Val := forward bad bad

omit [InvIn GF U] in
theorem one_intro {P : iProp (HeapBase M) GF} {e : Exp}
    {W : Conf (HeapBase M) GF Exp Val → iProp (HeapBase M) GF} (hne : toVal e = none) :
    P ⊢ (one e P).spec W ⊤ e ok := by
  iintro H
  iexists ()
  iframe H
  isplit
  · ipureintro
    exact ⟨rfl, subset_refl, hne⟩
  · iintro %v H
    iexact H

theorem no_bad (β : Bound Ordinal.{0})
    (d : Label Ordinal.{0} (HeapBase M) GF U → iProp (HeapBase M) GF) :
    ¬ (⊢ pwp β d ∅ ⊥ ⊤ bad ok) := by
  intro h
  have := (pwp_adequacy_heap (σ := default) h).not_stuck .refl _ (List.mem_singleton_self _)
  rcases this with hv | hr
  · exact Bool.false_ne_true hv
  · exact NoStepIndex.Limits.ProgramLogic.UnguardedImport.call_stuck hr

/-- The target-only test succeeds. This is true for every target J. -/
theorem target_test (J : CallSpec (HeapBase M) GF Exp Val) (E : NSet Name) (e : Exp)
    (Q : Val → iProp (HeapBase M) GF) :
    gate.spec (pwpConf β d J ⊥) E e Q ⊢ wpStep β d J (pwpConf β d J ⊥) (E, e, Q) := by
  refine Entails.trans ?_ pwp_unfold.1
  unfold gate forward
  iintro ⟨%i, HW, %h, HK⟩
  obtain ⟨rfl, hm, _⟩ := h
  iapply gwp_wand
  isplitl [HW]
  · iapply gwp_mask_mono hm $$ HW
  · iexact HK

/-- A cycle made solely of calls is allowed by the open semantics. -/
theorem self_enabled : ⊢ pwp β d (gate ∪ ∅) ⊥ ⊤ bad ok := by
  let X : Conf (HeapBase M) GF Exp Val → iProp (HeapBase M) GF :=
    fun a => iprop(⌜a = (⊤, bad, ok)⌝)
  refine (pure_intro (rfl : (⊤, bad, ok) = (⊤, bad, ok))).trans
    (pwp_pcoind (l := X) ?_)
  intro a
  refine pure_elim' fun ha => ?_
  subst a
  refine Entails.trans ?_ (gwp_call_le CallSpec.le_union_left)
  let W := gwpConf β d (gate ∪ ∅) X X
  exact ((pure_intro rfl).trans (gwp_base (r := X))).trans
    (one_intro (W := W) (P := W (⊤, bad, ok)) (e := bad) rfl)

theorem cannot_close (β : Bound Ordinal.{0})
    (d : Label Ordinal.{0} (HeapBase M) GF U → iProp (HeapBase M) GF) :
    ¬ pwpConf β d (gate ∪ ∅) ⊥ ≤ pwpConf β d ∅ ⊥ :=
  fun h => no_bad β d (self_enabled.trans (h (⊤, bad, ok)))

/-- Yet the same interface can always be removed at a particular value. -/
theorem local_transfer {v : Val} {E : NSet Name} {Q : Val → iProp (HeapBase M) GF} :
    pwp β d (gate ∪ ∅) ⊥ E (ofVal v : Exp) Q ⊢ pwp β d ∅ ⊥ E (ofVal v : Exp) Q :=
  pwp_value_inv.trans gwp_value_fupd


/-- Without a return rule for the continuation, all contextual calls of this triple
fail. In particular the two steps compare at the empty family. -/
theorem step_at_empty :
    wpStep β d (one bad iprop(True)) ⊥ ≤ wpStep β d (∅ : CallSpec _ _ Exp Val) ⊥ := by
  apply step_iff.2
  rintro ⟨E, e, Q⟩
  rw [CallSpec.call_eq]
  iintro ⟨%K, %e', -, %i, -, -, H⟩
  iapply false_elim
  iapply H $$ %(hl_val(#()))
  itrivial

/-- The bare test would give safety of a stuck call. -/
theorem bare_at_empty_fails (β : Bound Ordinal.{0})
    (d : Label Ordinal.{0} (HeapBase M) GF U → iProp (HeapBase M) GF) :
    ¬ (∀ E e Q, (one bad iprop(True)).spec ⊥ E e Q ⊢ wpStep β d ∅ ⊥ (E, e, Q)) := by
  intro h
  apply no_bad β d
  refine Entails.trans ?_ (pwp_unfold.2)
  refine Entails.trans ?_ (wpStep_monotone (x := noHyp) (fun _ => false_elim) _)
  exact true_intro.trans <| (one_intro (e := bad) rfl).trans (h _ _ _)

/-- Semantic implementation is weaker than inclusion. A real beta step suffices. -/
theorem real_call {E : NSet Name} {e : Exp} {Q : Val → iProp (HeapBase M) GF}
    {r g : Conf (HeapBase M) GF Exp Val → iProp (HeapBase M) GF} :
    (one good iprop(True)).spec (gwpConf β d ∅ g g) E e Q ⊢ gwp β d ∅ r g E e Q := by
  iintro ⟨%i, -, %h, HK⟩
  obtain ⟨rfl, _⟩ := h
  have beta : hl(v(λ _, #()) #()) -ᵖ-> hl(#()) := purePrimStep_beta
  iapply gwp_pure_step beta
  iapply gwp_value
  iapply HK
  itrivial

theorem no_inclusion (β : Bound Ordinal.{0})
    (d : Label Ordinal.{0} (HeapBase M) GF U → iProp (HeapBase M) GF) :
    ¬ (one good iprop(True) : CallSpec (HeapBase M) GF Exp Val) ≤ ∅ := by
  intro h
  apply no_bad β d
  exact true_intro.trans <| (one_intro (e := good) rfl).trans <|
    (h ⊥ _ _ _).trans false_elim


/-- A genuine implementation. The operation performs a beta step before running
its callback. The same source test now works, even at a nonempty guard. -/
theorem thunk_closes (body : Exp) (J : CallSpec (HeapBase M) GF Exp Val)
    (g : Conf (HeapBase M) GF Exp Val → iProp (HeapBase M) GF) :
    pwpConf β d (forward hl(v(λ _, &body) #()) body ∪ J) g ≤ pwpConf β d J g := by
  apply close_iff.2
  intro E e Q
  unfold forward
  iintro ⟨%i, H, %h, HK⟩
  obtain ⟨rfl, hm, _⟩ := h
  have hp : hl(v(λ _, &body) #()) -ᵖ-> body := purePrimStep_beta
  iapply wpPre_wpStep
  iapply wpPre_pure_step hp
  iapply gwp_wand
  isplitl [H]
  · iapply gwp_mask_mono hm $$ H
  · iexact HK

end NoStepIndex.CallStudy.Limits

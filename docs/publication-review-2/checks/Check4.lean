import NoStepIndex.HeapLang.Lib.Par
import NoStepIndex.HeapLang.Lib.Array
import NoStepIndex.HeapLang.Lib.Assert
import NoStepIndex.HeapLang.Lib.SpinLock
import NoStepIndex.HeapLang.Lib.LandinsKnot

/-!
Lean checks of the review, part 4: the libraries of `HeapLang/Lib/` (findings H18 to H20 of
chapter 5). Not part of the package. Run from `no-step-index/`:
`lake env lean ../docs/publication-review-2/checks/Check4.lean` (expected: no output).

* **C13** (H18). A rule that takes a computation of the user takes it at no hypothesis of
  coinduction (`spawn_spec`, `par_spec`, `wp_par`, `wp_assert`, `arrayInit…`), so the hypothesis of
  `wp_cofix` proves none of their premises. Here: the same rules with the premises at the guarded
  hypotheses, `WP[g, g]`, by the proof texts of the library (`spawn_spec'`, `par_spec'`, `wp_par'`,
  `wp_assert'`, `arrayInitLoop_spec'`); and a function whose recursive calls are under `‖`
  (`pfib`), which the present `wp_par` refuses (`fail_if_success`; the message is
  "iapply: cannot apply WP[g', g'] hl(v(&pfib) #?n) @ G ; ⊤ {{ ?Φ }} to
   WP hl(v(&pfib) #(n - 1)) @ G ; ⊤ {{ v, ⌜∃ k, v = hl_val(#k)⌝ }}") and `wp_par'` proves.
  In `pfib_spec`, after `by_cases h : n < 2`, one `wp_pures` rewrites `decide (n < 2)` and takes
  no step; the second takes the step (H10).
* **C14** (H19). `newlock` of the spin lock with the resource chosen after the call, as
  Iris-Lean states it (`∀ R E` in the postcondition), by the proof text of the library plus one
  introduction; the present statement follows.
* **C15** (H20). Landin's knot with no claim, no code and no invariant, for arbitrary
  propositions at any knowledge: the total one by induction on the measure, the partial one by
  one coinduction when the functional is given the tied function at the guarded hypotheses.
-/

open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic
open Iris.HeapLang (Loc Val Exp)
open NoStepIndex NoStepIndex.Formula NoStepIndex.HeapLang
open HeapLangNotation
open scoped NoStepIndex.Sig

noncomputable section

/-! ## C13 -/

namespace C13
open NoStepIndex.HeapLang.Spawn NoStepIndex.HeapLang.Par
variable {S : Sig} [Component (GenMap TokenR) S.Base] (N : Namespace) {G : S.Know}

/-- `spawn` with the computation of the thread at the guarded hypotheses. -/
theorem spawn_spec' (Ψ : Val → S.Code) {P : Val → S.Know → S.iProp} [∀ v, (Ψ v).Means (P v)]
    (f : Val) {r g : Conf S.Base S.GF Exp Val → S.iProp} (Φ : Val → S.iProp) :
    ⊢ WP[g, g] hl(&f #()) @ G ; ⊤ {{ v, P v G }} -∗
      (∀ l : Loc, joinHandle N l Ψ -∗ Φ hl_val(#l)) -∗
      WP[r, g] hl(&spawn &f) @ G ; ⊤ {{ Φ }} := by
  iintro Hf HΦ
  wp_rec
  wp_alloc l with Hl
  imod token_alloc with ⟨%γ, Hγ⟩
  imod Sig.inv_alloc N (spawnInv γ l Ψ) $$ [Hl] with #Hinv
  · iexists _
    iframe Hl
    ileft; itrivial
  wp_pures
  wp_fork $$ [Hf]
  · wp_apply Sig.wp_wand $$ Hf with %v Hv
    wp_pures
    iinv Hinv with ⟨%lv, Hl, -⟩
    wp_store
    iintro !> {$Hl}
    iright; iexists v; iframe Hv; itrivial
  · wp_pures
    iapply HΦ
    unfold joinHandle
    iexists γ
    iframe Hγ Hinv


/-- `par` with both computations at the guarded hypotheses. -/
theorem par_spec' (Ψ₁ : Val → S.Code) {P₁ : Val → S.Know → S.iProp} [∀ v, (Ψ₁ v).Means (P₁ v)]
    (Ψ₂ : Val → S.iProp) (f₁ f₂ : Val) {r g : Conf S.Base S.GF Exp Val → S.iProp}
    (Φ : Val → S.iProp) :
    ⊢ WP[g, g] hl(&f₁ #()) @ G ; ⊤ {{ v, P₁ v G }} -∗
      WP[g, g] hl(&f₂ #()) @ G ; ⊤ {{ v, Ψ₂ v }} -∗
      (∀ v₁ v₂, P₁ v₁ G ∗ Ψ₂ v₂ -∗ Φ hl_val((&v₁, &v₂))) -∗
      WP[r, g] hl(&par &f₁ &f₂) @ G ; ⊤ {{ Φ }} := by
  iintro Hf₁ Hf₂ HΦ
  unfold par
  wp_smart_apply spawn_spec' parN Ψ₁ $$ Hf₁ with %l Hl
  wp_pures
  wp_apply Sig.wp_wand $$ Hf₂ with %v₂ H₂
  wp_smart_apply join_spec $$ Hl with %v₁ H₁
  ispecialize HΦ $$ [$H₁ $H₂]
  wp_pures
  iexact HΦ

theorem wp_par' (Ψ₁ : Val → S.Code) {P₁ : Val → S.Know → S.iProp} [∀ v, (Ψ₁ v).Means (P₁ v)]
    (Ψ₂ : Val → S.iProp) (e₁ e₂ : Exp) {r g : Conf S.Base S.GF Exp Val → S.iProp}
    (Φ : Val → S.iProp) :
    ⊢ WP[g, g] hl(&e₁) @ G ; ⊤ {{ v, P₁ v G }} -∗
      WP[g, g] hl(&e₂) @ G ; ⊤ {{ v, Ψ₂ v }} -∗
      (∀ v₁ v₂, P₁ v₁ G ∗ Ψ₂ v₂ -∗ Φ hl_val((&v₁, &v₂))) -∗
      WP[r, g] hl(&par v(λ _, &e₁) v(λ _, &e₂)) @ G ; ⊤ {{ Φ }} := by
  iintro H₁ H₂ H
  iapply par_spec' Ψ₁ Ψ₂ $$ [H₁] [H₂] [$]
  · wp_pures; iexact H₁
  · wp_pures; iexact H₂

/-- Fibonacci with the two recursive calls in parallel. -/
def pfib : Val := hl_val(rec pfib n :=
  if n < #2 then n else let p := (pfib (n - #1) ‖ pfib (n - #2)); fst(p) + snd(p))

theorem pfib_spec (n : Int) :
    {{ True }} hl(&pfib #n) @ G ; ⊤ {{ (k : Int), RET hl_val(#k); True }} := by
  wp_start
  iintro %Φ - HΦ
  wp_cofix as IH generalizing %n %Φ
  wp_rec
  wp_pures
  by_cases h : n < 2
  · -- one `wp_pures` rewrites `decide (n < 2)` to `true` and stops before the conditional
    fail_if_success (wp_pures; iapply HΦ; itrivial)
    wp_pures
    wp_pures
    iapply HΦ; itrivial
  · wp_pures
    wp_pures
    -- the present rule: both premises are at no hypothesis, and `IH` proves neither
    fail_if_success
      (wp_smart_apply wp_par (fun v => code(⌜∃ k : Int, v = hl_val(#k)⌝))
        (fun v => iprop(⌜∃ k : Int, v = hl_val(#k)⌝))
       · wp_pures; iapply IH; iintro %k -; ipureintro; exact ⟨k, rfl⟩)
    wp_smart_apply wp_par' (fun v => code(⌜∃ k : Int, v = hl_val(#k)⌝))
      (fun v => iprop(⌜∃ k : Int, v = hl_val(#k)⌝))
    · wp_pures; iapply IH; iintro %k -; ipureintro; exact ⟨k, rfl⟩
    · wp_pures; iapply IH; iintro %k -; ipureintro; exact ⟨k, rfl⟩
    iintro %v₁ %v₂ ⟨%h₁, %h₂⟩
    obtain ⟨k₁, rfl⟩ := h₁
    obtain ⟨k₂, rfl⟩ := h₂
    wp_pures
    iapply HΦ; itrivial

open NoStepIndex.HeapLang.Assert NoStepIndex.HeapLang.Array in
/-- `assert` at any hypotheses of coinduction, on both sides: the present proof text. -/
theorem wp_assert' {S : Sig} {G : S.Know} (E : NSet Name) (Φ : Val → S.iProp) (e : Exp)
    {r g : Conf S.Base S.GF Exp Val → S.iProp} :
    ⊢ WP[r, g] e @ G ; E {{ v, ⌜v = hl_val(#true)⌝ ∧ Φ hl_val(#()) }} -∗
      WP[r, g] hl(assert(&e)) @ G ; E {{ Φ }} := by
  iintro HΦ
  unfold Exp.assert
  wp_apply Sig.wp_wand $$ HΦ with %v ⟨%rfl, HΦ⟩
  wp_if
  iexact HΦ

private theorem loc_add_ofNat_succ' (l : Loc) (i : Nat) : l + (i + 1) = l + i + (1 : Int) := by
  ext
  change l.n + ((i + 1 : Nat) : Int) = (l.n + (i : Int)) + (1 : Int)
  omega

open NoStepIndex.HeapLang.Array in
/-- The loop of `arrayInit` with the calls of `f` at the guarded hypotheses. -/
theorem arrayInitLoop_spec' {S : Sig} {G : S.Know} (Q : Nat → Val → S.iProp) (E : NSet Name)
    (l : Loc) (i k : Nat) (n : Int) (f : Val) (hn : n = i + k)
    {r g : Conf S.Base S.GF Exp Val → S.iProp} (Φ : Val → S.iProp) :
    ⊢ (l + i) ↦∗ List.replicate k hl_val(#()) -∗
      ([∗list] j ∈ List.range' i k, WP[g, g] hl(&f #(j : Nat)) @ G ; E {{ Q j }}) -∗
      (∀ vs : List Val, ⌜vs.length = k⌝ ∗ (l + i) ↦∗ vs ∗ ([∗list] j ↦ v ∈ vs, Q (i + j) v) -∗
        Φ hl_val(#())) -∗
      WP[r, g] hl(&arrayInitLoop #l #i #n &f) @ G ; E {{ Φ }} := by
  induction k generalizing i r Φ with
  | zero =>
    simp only [List.replicate_zero, List.range'_zero]
    iintro Hl - HΦ
    wp_rec
    wp_pures
    iapply HΦ $$ %([] : List Val)
    iframe Hl
    imodintro
    isplit
    · ipureintro; rfl
    · iapply BigSepL.bigSepL_nil.2
  | succ k ih =>
    iintro Hl Hf HΦ
    rw [List.replicate_succ, List.range'_succ]
    icases array_cons.1 $$ Hl with ⟨Hl, HSl⟩
    icases BigSepL.bigSepL_cons.1 $$ Hf with ⟨Hf, HSf⟩
    wp_rec
    wp_pures
    wp_apply Sig.wp_wand $$ Hf with %v Hv
    wp_store
    wp_pures
    rw [show (i : Int) + 1 = ((i + 1 : Nat) : Int) by omega]
    iapply ih (i + 1) (by omega) $$ [HSl] [HSf]
    · rw [loc_add_ofNat_succ']; iexact HSl
    · iexact HSf
    iintro %vs ⟨%hlen, HSl, Hvs⟩
    iapply HΦ $$ %(v :: vs)
    ieval (simp only [loc_add_ofNat_succ']) at HSl
    ieval (simp only [show ∀ j, i + 1 + j = i + (j + 1) from fun j => by omega]) at Hvs
    iframe Hl HSl
    isplitl []
    · ipureintro; simp [hlen]
    · iapply BigSepL.bigSepL_cons.2
      iframe

end C13

/-! ## C14 -/

namespace C14
open NoStepIndex.HeapLang.SpinLock
variable {S : Sig} [Component (GenMap TokenR) S.Base] {G : S.Know}

/-- Upstream's statement: the resource is chosen after the lock is made. -/
theorem newlock_spec_delay :
    {{ True }} hl(&newlock #()) @ G ; ⊤
    {{ lk γ, RET lk; ∀ (R : S.Code) (E : NSet Name), R.pred G ={E}=∗[G] isLock γ lk R }} := by
  wp_start
  iintro %Φ - HΦ
  wp_rec
  imod token_alloc with ⟨%γ, Hγ⟩
  wp_alloc l with Hl
  imodintro
  iapply HΦ
  iintro %R %E HR
  imod Sig.inv_alloc spinLockN (lockInv γ l R) $$ [Hl Hγ HR] with #Hinv
  · iright
    iframe
  imodintro
  unfold isLock
  iexists l
  iframe Hinv
  itrivial

/-- The present statement follows. -/
theorem newlock_spec_of_delay (R : S.Code) {P : S.Know → S.iProp} [hR : R.Means P] :
    {{ P G }} hl(&newlock #()) @ G ; ⊤ {{ lk γ, RET lk; isLock γ lk R }} := by
  obtain rfl := hR.pred_eq
  wp_start
  iintro %Φ HR HΦ
  iapply Sig.wp_fupd
  iapply newlock_spec_delay $$ [//]
  iintro %lk %γ Hinit
  imod Hinit $$ %R %⊤ HR
  iapply HΦ $$ Hinit
end C14

/-! ## C15 -/

namespace C15
open NoStepIndex.HeapLang.LandinsKnot

/-- The total knot for arbitrary propositions, at any knowledge: no claim, no code, no invariant.
The cell is made persistent, and the tied function is total by induction on the measure. -/
theorem landinsKnot_total_spec' {S : Sig} {G : S.Know} (P : Val → S.iProp)
    (Q : Val → Val → S.iProp) (μ : Val → Nat) (F : Val)
    (hF : ∀ (f v : Val),
      [{ (□ ∀ (v' : Val), [{ ⌜μ v' < μ v⌝ ∗ P v' }] hl(&f &v') @ G ; ⊤
          [{ u, RET u; Q u v' }]) ∗ P v }]
        hl(&F &f &v) @ G ; ⊤ [{ u, RET u; Q u v }])
    (v : Val) :
    [{ P v }] hl(&landinsKnot &F &v) @ G ; ⊤ [{ u, RET u; Q u v }] := by
  have hrec : ∀ (l : Loc) (n : Nat) (v : Val), μ v < n →
      [{ l ↦□ hl_val(λ x, &F (!#l) x) ∗ P v }] hl(v(λ x, &F (!#l) x) &v) @ G ; ⊤
      [{ u, RET u; Q u v }] := by
    intro l n
    induction n with
    | zero => intro v h; omega
    | succ n ih =>
      intro v hv
      wp_start
      iintro %Φ ⟨#Hl, HP⟩ HΦ
      wp_rec
      wp_load
      wp_apply hF $$ [$HP] HΦ
      iintro !> %v' !> %Ψ ⟨%hlt, HP'⟩ HΨ
      iapply ih v' (by omega) $$ [$Hl $HP'] HΨ
  wp_start
  iintro %Φ HP HΦ
  wp_bind (&landinsKnot _)
  wp_rec
  wp_alloc l with Hl
  wp_store
  wp_load
  imod pointsTo_persist $$ Hl with #Hl
  wp_apply hrec l (μ v + 1) v (by omega) $$ [$Hl $HP] HΦ

/-- The partial knot for arbitrary propositions, at any knowledge, with no claim: the functional
is given the recursive function at the guarded hypotheses, and the proof is one coinduction. -/
theorem landinsKnot_spec' {S : Sig} {G : S.Know} (P : Val → S.iProp) (Q : Val → Val → S.iProp)
    (F : Val)
    (hF : ∀ {r g : Conf S.Base S.GF Exp Val → S.iProp} (f v : Val) (Φ : Val → S.iProp),
      ⊢ (□ ∀ (v' : Val) (Ψ : Val → S.iProp), P v' -∗ (∀ u, Q u v' -∗ Ψ u) -∗
            WP[g, g] hl(&f &v') @ G ; ⊤ {{ Ψ }}) -∗
        P v -∗ (∀ u, Q u v -∗ Φ u) -∗ WP[r, g] hl(&F &f &v) @ G ; ⊤ {{ Φ }})
    (v : Val) :
    {{ P v }} hl(&landinsKnot &F &v) @ G ; ⊤ {{ u, RET u; Q u v }} := by
  wp_start
  iintro %Φ HP HΦ
  wp_bind (&landinsKnot _)
  wp_rec
  wp_alloc l with Hl
  wp_store
  wp_load
  imod pointsTo_persist $$ Hl with #Hl
  wp_cofix as IH generalizing %v %Φ
  wp_rec
  wp_load
  iapply hF $$ [] HP HΦ
  iintro !> %v' %Ψ HP' HΨ
  iapply IH $$ HP' HΨ

end C15

import CallStudy.Park
import NoStepIndex.ProgramLogic.WeakestPre.Adequacy

/-! # Parked proofs: adequacy

The adequacy proof keeps the parked entries in a pool beside the threads: for each entry of the
table, its proof or, once it is resumed, its token. The proof follows that of `pwp_adequacy`. -/
noncomputable section
namespace NoStepIndex.CallStudy.Park
open Iris BI BigSepL BigSepL2 Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
variable {K : Type} {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {tk : Tokens B GF K} {interp : K → Conf B GF Expr Val → iProp B GF}
  {W : Conf B GF Expr Val → iProp B GF}

/-- The pool of parked entries: each is present, or its token is. -/
abbrev pool (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (W : Conf B GF Expr Val → iProp B GF) (T : List K) : iProp B GF :=
  iprop([∗list] n ↦ φ ∈ T, (entry interp W φ ∨ tk.tok n φ))

/-- The table and its pool. -/
abbrev table (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (W : Conf B GF Expr Val → iProp B GF) (T : List K) : iProp B GF :=
  iprop(tk.auth T ∗ pool tk interp W T)

private theorem set_self {T : List K} {n : Nat} {φ : K} (h : T[n]? = some φ) :
    T.set n φ = T := by
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self _

/-- A handoff is resolved by exchanging the token for the parked entry. -/
theorem resolve {T : List K} (x : Conf B GF Expr Val) :
    table tk interp W T ∗ next tk interp W x ⊢ table tk interp W T ∗ W x := by
  iintro ⟨⟨Ha, Hp⟩, (Hw | ⟨%n, %φ, Ht, Hi⟩)⟩
  · isplitr [Hw]
    · isplitl [Ha]
      · iexact Ha
      · iexact Hp
    · iexact Hw
  · icases tk.lookup T n φ $$ [$Ha $Ht] with %hn
    icases (bigSepL_lookup_acc hn).1 $$ Hp with ⟨(He | Ht'), Hc⟩
    · ihave Hp := Hc $$ %φ [Ht]
      · iright
        iexact Ht
      rw [set_self hn]
      isplitl [Ha Hp]
      · isplitl [Ha]
        · iexact Ha
        · iexact Hp
      · iapply He $$ Hi
    · iapply false_elim
      iapply tk.excl n φ φ $$ [$Ht $Ht']

theorem resolve_forks {T : List K} {efs : List Expr} :
    table tk interp W T ∗ ([∗list] ef ∈ efs, next tk interp W (⊤, ef, forkPost)) ⊢
      table tk interp W T ∗ [∗list] ef ∈ efs, W (⊤, ef, forkPost) := by
  induction efs with
  | nil => exact .rfl
  | cons ef efs ih =>
    iintro ⟨HT, Hs⟩
    icases bigSepL_cons.1 $$ Hs with ⟨H, Hs⟩
    icases resolve $$ [$HT $H] with ⟨HT, H⟩
    icases ih $$ [$HT $Hs] with ⟨HT, Hs⟩
    iframe HT
    iapply bigSepL_cons.2
    iframe H Hs

/-- Parked entries join the pool, for fresh tokens. -/
theorem park {φs T : List K} :
    table tk interp W T ∗ ([∗list] φ ∈ φs, entry interp W φ) ⊢
      |==> ∃ ns, table tk interp W (T ++ φs) ∗ [∗list] n;φ ∈ ns;φs, tk.tok n φ := by
  induction φs generalizing T with
  | nil =>
    iintro ⟨HT, -⟩
    imodintro
    iexists []
    rw [List.append_nil]
    iframe HT
    iapply bigSepL2_nil.2
    iempintro
  | cons φ φs ih =>
    iintro ⟨⟨Ha, Hp⟩, Hs⟩
    icases bigSepL_cons.1 $$ Hs with ⟨He, Hs⟩
    imod tk.alloc T φ $$ Ha with ⟨Ha, Ht⟩
    imod ih (T := T ++ [φ]) $$ [Ha Hp He Hs] with ⟨%ns, HT, Hts⟩
    · isplitr [Hs]
      · isplitl [Ha]
        · iexact Ha
        iapply bigSepL_snoc.2
        iframe Hp
        ileft
        iexact He
      · iexact Hs
    imodintro
    iexists T.length :: ns
    rw [List.append_assoc, List.singleton_append]
    iframe HT
    iapply bigSepL2_cons.2
    iframe Ht Hts

/-! ## Preservation -/

/-- One step of one thread: it may extend the table, and its handoffs are resolved. -/
theorem pkwp_step_inv {T : List K} {E : NSet Name} {e e₂ : Expr} {Φ : Val → iProp B GF}
    {σ σ₂ : State} {obs : List Obs} {efs : List Expr}
    (hstep : (e, σ) -<obs>-> (e₂, σ₂, efs)) :
    stateInterp σ ∗ table tk interp (pkwp β d tk interp) T ∗ pkwp β d tk interp (E, e, Φ) ⊢
      fupd β d E E iprop(∃ T', stateInterp σ₂ ∗ table tk interp (pkwp β d tk interp) T' ∗
        pkwp β d tk interp (E, e₂, Φ) ∗
        [∗list] ef ∈ efs, pkwp β d tk interp (⊤, ef, forkPost)) := by
  iintro ⟨HSI, HT, H⟩
  ihave H := (pkwp_unfold _).1 $$ H
  rw [parkPre_of_toVal_none (val_stuck hstep)]
  imod H $$ HSI with ⟨-, H⟩
  imod H $$ %obs %e₂ %σ₂ %efs %hstep with ⟨%φs, Hs, H⟩
  imod park $$ [$HT $Hs] with ⟨%ns, HT, Hts⟩
  imod H $$ %ns Hts with ⟨HSI, H, Hefs⟩
  icases resolve $$ [$HT $H] with ⟨HT, H⟩
  icases resolve_forks $$ [$HT $Hefs] with ⟨HT, Hefs⟩
  imodintro
  iexists T ++ φs
  iframe HSI HT H Hefs

/-- The parked weakest preconditions of a thread pool, at the full mask. -/
abbrev pktp (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF) (es : List Expr)
    (Φs : List (Val → iProp B GF)) : iProp B GF :=
  iprop([∗list] e;Φ ∈ es;Φs, pkwp β d tk interp (⊤, e, Φ))

/-- The invariant of the adequacy proof. -/
abbrev inv (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (ρ : List Expr × State) (Φs : List (Val → iProp B GF)) : iProp B GF :=
  iprop(∃ T, stateInterp ρ.2 ∗ table tk interp (pkwp β d tk interp) T ∗
    pktp β d tk interp ρ.1 Φs)

theorem inv_step {ρ ρ' : List Expr × State} {obs : List Obs}
    {Φs : List (Val → iProp B GF)} (h : ρ -<obs>->ₜₚ ρ') :
    inv β d tk interp ρ Φs ⊢
      fupd β d ⊤ ⊤ iprop(∃ nt, inv β d tk interp ρ' (Φs ++ List.replicate nt forkPost)) := by
  cases h with
  | atomic hstep es₁ es₂ =>
  rename_i e σ₀ e' σ₁ efs
  iintro ⟨%T, HSI, HT, Htp⟩
  icases bigSepL2_app_inv_left $$ Htp with ⟨%Φs1, %Φs2, %hΦs, H1, H2⟩
  icases bigSepL2_cons_inv_left $$ H2 with ⟨%Φ, %Φs2', %hΦs2, H, H3⟩
  subst hΦs hΦs2
  icases bigSepL2_length $$ H1 with %hlen1
  imod pkwp_step_inv hstep $$ [$HSI $HT $H] with ⟨%T', HSI, HT, H, Hefs⟩
  imodintro
  iexists efs.length, T'
  iframe HSI HT
  iapply (bigSepL2_append (Or.inr (List.length_replicate ..).symm)).2
  isplitl [H1 H H3]
  · iapply (bigSepL2_append (Or.inl hlen1)).2
    iframe H1
    iapply bigSepL2_cons.2
    iframe H H3
  · iapply (bigSepL2_replicate_right (Φ := fun _ e Φ => pkwp β d tk interp (⊤, e, Φ))).2 $$ Hefs

theorem inv_steps {n : Nat} {ρ ρ' : List Expr × State} {obs : List Obs}
    (h : ρ -<obs>->ₜₚ^[n] ρ') {Φs : List (Val → iProp B GF)} :
    inv β d tk interp ρ Φs ⊢
      fupd β d ⊤ ⊤ iprop(∃ nt, inv β d tk interp ρ' (Φs ++ List.replicate nt forkPost)) := by
  induction h generalizing Φs with
  | refl ρ =>
    iintro H
    imodintro
    iexists 0
    rw [List.replicate_zero, List.append_nil]
    iexact H
  | cons hstep _ ih =>
    iintro H
    imod inv_step hstep $$ H with ⟨%nt₁, H⟩
    imod ih $$ H with ⟨%nt₂, H⟩
    imodintro
    iexists nt₁ + nt₂
    rw [← List.replicate_append_replicate, ← List.append_assoc]
    iexact H

/-! ## Progress and results -/

theorem pkwp_not_stuck {E : NSet Name} {e : Expr} {σ : State} {Φ : Val → iProp B GF} :
    stateInterp σ ∗ pkwp β d tk interp (E, e, Φ) ⊢ fupd β d E ∅ iprop(⌜NotStuck (e, σ)⌝) := by
  cases h : toVal e with
  | some v =>
    iintro -
    imod fupd_mask_subset (β := β) (d := d) empty_subset with -
    ipureintro
    exact Or.inl (by rw [h]; rfl)
  | none =>
    iintro ⟨HSI, H⟩
    ihave H := (pkwp_unfold _).1 $$ H
    rw [parkPre_of_toVal_none h]
    imod H $$ HSI with ⟨%hred, -⟩
    ipureintro
    exact Or.inr hred

theorem inv_progress {ρ : List Expr × State} {Φs : List (Val → iProp B GF)} {e : Expr}
    (he : e ∈ ρ.1) :
    inv β d tk interp ρ Φs ⊢ fupd β d ⊤ ∅ iprop(⌜NotStuck (e, ρ.2)⌝) := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem he
  iintro ⟨%T, HSI, -, H⟩
  icases bigSepL2_lookup_left hi $$ H with ⟨%Φ, %-, H⟩
  iapply pkwp_not_stuck
  iframe HSI H

theorem inv_result {v : Val} {es : List Expr} {σ : State} {Φ : Val → iProp B GF}
    {Φs : List (Val → iProp B GF)} :
    inv β d tk interp (ofVal v :: es, σ) (Φ :: Φs) ⊢ fupd β d ⊤ ⊤ (Φ v) := by
  iintro ⟨%T, -, -, H⟩
  icases bigSepL2_cons.1 $$ H with ⟨H, -⟩
  ihave H := (pkwp_unfold _).1 $$ H
  rw [parkPre_of_toVal_some (toVal_coe v)]
  iexact H

/-! ## Adequacy -/

/-- Adequacy of the parked weakest precondition. The decoder, the tokens and the meaning of the
contracts are chosen after a basic update, so that they may read ghost names allocated there. -/
theorem pkwp_adequacy {P : iProp B GF} (hP : Initial β P) {e : Expr} {σ : State}
    {φ : Val → Prop}
    (h : P ⊢ |==> ∃ (d : Label Ordinal.{0} B GF U → iProp B GF) (tk : Tokens B GF K)
      (interp : K → Conf B GF Expr Val → iProp B GF), fupd β d ⊤ ⊤
        iprop(stateInterp σ ∗ tk.auth [] ∗
          pkwp β d tk interp (⊤, e, fun v => iprop(⌜φ v⌝)))) :
    Adequate e σ φ := by
  have start (d : Label Ordinal.{0} B GF U → iProp B GF) (tk : Tokens B GF K)
      (interp : K → Conf B GF Expr Val → iProp B GF) :
      iprop(stateInterp σ ∗ tk.auth [] ∗ pkwp β d tk interp (⊤, e, fun v => iprop(⌜φ v⌝))) ⊢
        inv β d tk interp ([e], σ) [fun v => iprop(⌜φ v⌝)] := by
    iintro ⟨HSI, Ha, H⟩
    iexists []
    iframe HSI
    isplitl [Ha]
    · isplitl [Ha]
      · iexact Ha
      iapply bigSepL_nil.2
      iempintro
    · iapply (bigSepL2_singleton (Φ := fun _ e Φ => pkwp β d tk interp (⊤, e, Φ))).2 $$ H
  constructor
  · intro es' σ' hsteps e' he'
    obtain ⟨_, _, hn⟩ := (erasedStep_nSteps _ _).1 hsteps
    refine fupd_soundness_of_holds (E := ∅) hP (h.trans (bupd_mono (exists_mono fun d =>
      exists_elim fun tk => exists_elim fun interp =>
        fupd_elim ((start d tk interp).trans ((inv_steps hn).trans (fupd_elim ?_))))))
    exact exists_elim fun nt => inv_progress he'
  · intro v es' σ' hsteps
    obtain ⟨_, _, hn⟩ := (erasedStep_nSteps _ _).1 hsteps
    refine fupd_soundness_of_holds (E := ⊤) hP (h.trans (bupd_mono (exists_mono fun d =>
      exists_elim fun tk => exists_elim fun interp =>
        fupd_elim ((start d tk interp).trans ((inv_steps hn).trans (fupd_elim ?_))))))
    exact exists_elim fun nt => inv_result

end NoStepIndex.CallStudy.Park

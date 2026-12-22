import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre

/-! # Parked proofs: the weakest precondition

A stored continuation's proof is handed to the adequacy proof at a program step ("parked");
whoever may resume it holds a first-order ghost token. A token and the condition of its contract
prove the weakest precondition of the configuration ("handed off"). -/
noncomputable section
namespace NoStepIndex.CallStudy.Park
open Iris BI BigSepL BigSepL2 Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]

/-- Ghost state for a table of parked entries, over the type `K` of contracts alone. -/
structure Tokens (B : Type) [UCMRA B] (GF : Type 1 → Type 1) [∀ X, UCMRA (GF X)] (K : Type) where
  /-- The table, held by the adequacy proof. -/
  auth : List K → iProp B GF
  /-- The `n`-th entry has the contract `φ`; held by whoever may resume it. -/
  tok : Nat → K → iProp B GF
  /-- Append a contract. -/
  alloc : ∀ T φ, auth T ⊢ |==> (auth (T ++ [φ]) ∗ tok T.length φ)
  /-- A token agrees with the table. -/
  lookup : ∀ T n φ, auth T ∗ tok n φ ⊢ ⌜T[n]? = some φ⌝
  /-- A token is exclusive. -/
  excl : ∀ n φ ψ, tok n φ ∗ tok n ψ ⊢ False

variable {K : Type}

/-- A parked proof: under the contract's condition, `W` holds of the configuration. -/
abbrev entry (interp : K → Conf B GF Expr Val → iProp B GF)
    (W : Conf B GF Expr Val → iProp B GF) (φ : K) : iProp B GF :=
  iprop(∀ x, interp φ x -∗ W x)

/-- Resume a parked entry at `x`: its token and its contract's condition. -/
abbrev handoff (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (x : Conf B GF Expr Val) : iProp B GF :=
  iprop(∃ n φ, tk.tok n φ ∗ interp φ x)

/-- What is owed for the next configuration: a proof of it, or a handoff. -/
abbrev next (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (W : Conf B GF Expr Val → iProp B GF) (x : Conf B GF Expr Val) : iProp B GF :=
  iprop(W x ∨ handoff tk interp x)

/-- `wpPre` with parking and handing off, both after the physical step. -/
def parkPre (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (W : Conf B GF Expr Val → iProp B GF) : Conf B GF Expr Val → iProp B GF
  | (E, e, Φ) =>
    match toVal e with
    | some v => fupd β d E E (Φ v)
    | none => iprop(∀ σ, stateInterp σ -∗ fupd β d E ∅
        iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
          fupd β d ∅ ∅ iprop(∃ φs : List K, ([∗list] φ ∈ φs, entry interp W φ) ∗
            ∀ ns : List Nat, ([∗list] n;φ ∈ ns;φs, tk.tok n φ) -∗
              fupd β d ∅ E iprop(stateInterp σ₂ ∗ next tk interp W (E, e₂, Φ) ∗
                [∗list] ef ∈ efs, next tk interp W (⊤, ef, forkPost)))))

variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {tk : Tokens B GF K} {interp : K → Conf B GF Expr Val → iProp B GF}
  {W W' X : Conf B GF Expr Val → iProp B GF} {E : NSet Name} {e e₁ e₂ : Expr} {v : Val}
  {Φ : Val → iProp B GF}

theorem parkPre_of_toVal_some (h : toVal e = some v) :
    parkPre β d tk interp W (E, e, Φ) = fupd β d E E (Φ v) := by
  simp only [parkPre, h]

theorem parkPre_of_toVal_none (h : toVal e = none) :
    parkPre β d tk interp W (E, e, Φ) = iprop(∀ σ, stateInterp σ -∗ fupd β d E ∅
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd β d ∅ ∅ iprop(∃ φs : List K, ([∗list] φ ∈ φs, entry interp W φ) ∗
          ∀ ns : List Nat, ([∗list] n;φ ∈ ns;φs, tk.tok n φ) -∗
            fupd β d ∅ E iprop(stateInterp σ₂ ∗ next tk interp W (E, e₂, Φ) ∗
              [∗list] ef ∈ efs, next tk interp W (⊤, ef, forkPost))))) := by
  simp only [parkPre, h]

theorem next_mono (h : W ≤ W') (x : Conf B GF Expr Val) :
    next tk interp W x ⊢ next tk interp W' x :=
  or_mono_left (h x)

theorem parkPre_monotone : Lattice.Monotone (parkPre (Expr := Expr) β d tk interp) := by
  intro W W' hW ⟨E, e, Φ⟩
  change parkPre β d tk interp W (E, e, Φ) ⊢ parkPre β d tk interp W' (E, e, Φ)
  cases h : toVal e with
  | some v => rw [parkPre_of_toVal_some h, parkPre_of_toVal_some h]
  | none =>
    rw [parkPre_of_toVal_none h, parkPre_of_toVal_none h]
    exact forall_mono fun σ => wand_mono_right <| fupd_mono <| sep_mono_right <|
      forall_mono fun obs => forall_mono fun e₂ => forall_mono fun σ₂ => forall_mono fun efs =>
        wand_mono_right <| fupd_mono <| exists_mono fun φs => sep_mono
          (bigSepL_mono fun _ => forall_mono fun _ => wand_mono_right (hW _)) <|
          forall_mono fun ns => wand_mono_right <| fupd_mono <| sep_mono_right <|
            sep_mono (next_mono hW _) <| bigSepL_mono fun _ => next_mono hW _

/-! ## The greatest fixed point -/

/-- One layer of the parked weakest precondition: a handoff at once, or a step. -/
abbrev parkStep (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (W : Conf B GF Expr Val → iProp B GF) (x : Conf B GF Expr Val) : iProp B GF :=
  iprop(handoff tk interp x ∨ parkPre β d tk interp W x)

theorem parkStep_monotone : Lattice.Monotone (parkStep (Expr := Expr) β d tk interp) :=
  fun _ _ h x => or_mono_right (parkPre_monotone h x)

/-- The weakest precondition with parked proofs. -/
def pkwp (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF) :
    Conf B GF Expr Val → iProp B GF :=
  Lattice.gfp (parkStep β d tk interp)

theorem pkwp_unfold (x : Conf B GF Expr Val) :
    pkwp β d tk interp x ⊣⊢
      handoff tk interp x ∨ parkPre β d tk interp (pkwp β d tk interp) x :=
  .of_eq (congrFun (Lattice.gfp_unfold parkStep_monotone) x)

theorem pkwp_fold (x : Conf B GF Expr Val) :
    parkPre β d tk interp (pkwp β d tk interp) x ⊢ pkwp β d tk interp x :=
  or_intro_r.trans (pkwp_unfold x).2

/-- Parameterized coinduction: a handoff at once, or a step and then `X` or a finished proof. -/
theorem pkwp_coind_handoff
    (h : ∀ x, X x ⊢ parkStep β d tk interp (fun y => iprop(X y ∨ pkwp β d tk interp y)) x) :
    ∀ x, X x ⊢ pkwp β d tk interp x :=
  Lattice.gfp_coind_strong parkStep_monotone (x := X) (by rw [Lattice.pi_sup_eq]; exact h)

/-- Parameterized coinduction: after a step, `X` or a finished proof. -/
theorem pkwp_coind
    (h : ∀ x, X x ⊢ parkPre β d tk interp (fun y => iprop(X y ∨ pkwp β d tk interp y)) x) :
    ∀ x, X x ⊢ pkwp β d tk interp x :=
  pkwp_coind_handoff fun x => (h x).trans or_intro_r

/-- A token can be run at once. -/
theorem pkwp_handoff {n : Nat} {φ : K} (x : Conf B GF Expr Val) :
    tk.tok n φ ∗ interp φ x ⊢ pkwp β d tk interp x := by
  refine Entails.trans ?_ (pkwp_unfold x).2
  iintro H
  ileft
  iexists n, φ
  iexact H

/-- A token turns back into the wand that was parked. -/
theorem tok_entry {n : Nat} {φ : K} : tk.tok n φ ⊢ entry interp (pkwp β d tk interp) φ :=
  forall_intro fun x => wand_intro (pkwp_handoff x)

theorem next_pkwp (x : Conf B GF Expr Val) :
    next tk interp (pkwp β d tk interp) x ⊢ pkwp β d tk interp x :=
  or_elim .rfl (or_intro_l.trans (pkwp_unfold x).2)

/-! ## Rules -/

theorem next_here (x : Conf B GF Expr Val) : W x ⊢ next tk interp W x := or_intro_l

theorem next_handoff {n : Nat} {φ : K} (x : Conf B GF Expr Val) :
    tk.tok n φ ∗ interp φ x ⊢ next tk interp W x := by
  iintro H
  iright
  iexists n, φ
  iexact H

/-- A step that parks nothing. -/
theorem parkPre_step (h : toVal e = none) :
    iprop(∀ σ, stateInterp σ -∗ fupd β d E ∅
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd β d ∅ E iprop(stateInterp σ₂ ∗ next tk interp W (E, e₂, Φ) ∗
          [∗list] ef ∈ efs, next tk interp W (⊤, ef, forkPost)))) ⊢
      parkPre β d tk interp W (E, e, Φ) := by
  rw [parkPre_of_toVal_none h]
  iintro H %σ Hσ
  imod H $$ Hσ with ⟨%hr, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hr
  iintro %obs %e₂ %σ₂ %efs %s
  imodintro
  iexists []
  isplitr
  · iapply bigSepL_nil.2
    iempintro
  iintro %ns -
  iapply H $$ %obs %e₂ %σ₂ %efs %s

/-- A step that parks one entry, whose token is usable at once, for instance in the condition of a
handoff. -/
theorem parkPre_park (φ : K) (h : toVal e = none) :
    iprop(entry interp W φ ∗ ∀ σ, stateInterp σ -∗ fupd β d E ∅
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        ∀ n, tk.tok n φ -∗ fupd β d ∅ E iprop(stateInterp σ₂ ∗ next tk interp W (E, e₂, Φ) ∗
          [∗list] ef ∈ efs, next tk interp W (⊤, ef, forkPost)))) ⊢
      parkPre β d tk interp W (E, e, Φ) := by
  rw [parkPre_of_toVal_none h]
  iintro ⟨He, H⟩ %σ Hσ
  imod H $$ Hσ with ⟨%hr, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hr
  iintro %obs %e₂ %σ₂ %efs %s
  imodintro
  iexists [φ]
  isplitl [He]
  · iapply bigSepL_singleton.2
    iexact He
  iintro %ns Ht
  icases bigSepL2_cons_inv_right $$ Ht with ⟨%n, %ns', %hns, Ht, -⟩
  iapply H $$ %obs %e₂ %σ₂ %efs %s %n Ht

theorem fupd_parkPre : fupd β d E E (parkPre β d tk interp W (E, e, Φ)) ⊢
    parkPre β d tk interp W (E, e, Φ) := by
  cases h : toVal e with
  | some v => rw [parkPre_of_toVal_some h]; exact fupd_trans
  | none =>
    rw [parkPre_of_toVal_none h]
    iintro H %σ HSI
    imod H
    iapply H $$ HSI

/-- An ordinary step is a step that parks nothing and does not hand off. -/
theorem wpPre_parkPre (x : Conf B GF Expr Val) : wpPre β d W x ⊢ parkPre β d tk interp W x := by
  obtain ⟨E, e, Φ⟩ := x
  cases h : toVal e with
  | some v => rw [wpPre_of_toVal_some h, parkPre_of_toVal_some h]
  | none =>
    rw [wpPre_of_toVal_none h]
    refine Entails.trans ?_ (parkPre_step h)
    exact forall_mono fun σ => wand_mono_right <| fupd_mono <| sep_mono_right <|
      forall_mono fun obs => forall_mono fun e₂ => forall_mono fun σ₂ => forall_mono fun efs =>
        wand_mono_right <| fupd_mono <| sep_mono_right <| sep_mono (next_here _) <|
          bigSepL_mono fun _ => next_here _

/-- An ordinary weakest precondition is a parked one that never parks. -/
theorem pwp_pkwp : pwp β d ∅ ⊥ E e Φ ⊢ pkwp β d tk interp (E, e, Φ) :=
  Lattice.gfp_coind (F := parkStep β d tk interp) (x := pwpConf β d ∅ ⊥)
    (fun x => ((pwp_empty_fp x).1.trans (wpPre_parkPre x)).trans or_intro_r) (E, e, Φ)

/-! ## Parking after the step, and coinduction over rounds of a loop

Two rules that the machine with data needed (`ParkContext.lean`). -/

/-- A step that parks one entry chosen *after* the step. `parkPre_park` fixes the contract before
the step, which is too early for an allocation: the contract of a new context names its address. -/
theorem parkPre_park_after (h : toVal e = none) :
    iprop(∀ σ, stateInterp σ -∗ fupd β d E ∅
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd β d ∅ ∅ iprop(∃ φ, entry interp W φ ∗ ∀ n, tk.tok n φ -∗
          fupd β d ∅ E iprop(stateInterp σ₂ ∗ next tk interp W (E, e₂, Φ) ∗
            [∗list] ef ∈ efs, next tk interp W (⊤, ef, forkPost))))) ⊢
      parkPre β d tk interp W (E, e, Φ) := by
  rw [parkPre_of_toVal_none h]
  iintro H %σ Hσ
  imod H $$ Hσ with ⟨%hr, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hr
  iintro %obs %e₂ %σ₂ %efs %s
  imod H $$ %obs %e₂ %σ₂ %efs %s with ⟨%φ, He, H⟩
  imodintro
  iexists [φ]
  isplitl [He]
  · iapply BigSepL.bigSepL_singleton.2
    iexact He
  iintro %ns Ht
  icases BigSepL2.bigSepL2_cons_inv_right $$ Ht with ⟨%n, %ns', %hns, Ht, -⟩
  iapply H $$ %n Ht

/-- `X` now, or any number of steps and handoffs that end in `X` or never end: the configuration
reaches `X` if it stops stepping. In a coinduction, `X` then describes the heads of the loops
only. -/
def reach (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (X : Conf B GF Expr Val → iProp B GF) : Conf B GF Expr Val → iProp B GF :=
  Lattice.gfp fun W x => iprop(X x ∨ parkStep β d tk interp W x)

theorem reach_monotone : Lattice.Monotone
    (fun W (x : Conf B GF Expr Val) => iprop(X x ∨ parkStep β d tk interp W x)) :=
  fun _ _ h x => or_mono_right (parkStep_monotone h x)

theorem reach_unfold (x : Conf B GF Expr Val) : reach β d tk interp X x ⊣⊢
    X x ∨ parkStep β d tk interp (reach β d tk interp X) x :=
  .of_eq (congrFun (Lattice.gfp_unfold reach_monotone) x)

theorem reach_now (x : Conf B GF Expr Val) : X x ⊢ reach β d tk interp X x :=
  or_intro_l.trans (reach_unfold x).2

theorem reach_step (x : Conf B GF Expr Val) :
    parkPre β d tk interp (reach β d tk interp X) x ⊢ reach β d tk interp X x :=
  (or_intro_r.trans or_intro_r).trans (reach_unfold x).2

/-- Coinduction over whole rounds of a loop: `X` makes one step, and then any number of steps
before it returns to `X`. An entry parked on the way may assume `X` as well. -/
theorem pkwp_coind_reach (h : ∀ x, X x ⊢ parkPre β d tk interp (reach β d tk interp X) x) :
    ∀ x, X x ⊢ pkwp β d tk interp x := by
  have fold : ∀ x, reach β d tk interp X x ⊢ pkwp β d tk interp x :=
    Lattice.gfp_coind (F := parkStep β d tk interp) fun x =>
      (reach_unfold x).1.trans (or_elim ((h x).trans or_intro_r) .rfl)
  exact fun x => (reach_now x).trans (fold x)

/-- A finished proof serves where `X` is to be reached. -/
theorem pkwp_reach (x : Conf B GF Expr Val) :
    pkwp β d tk interp x ⊢ reach β d tk interp X x :=
  Lattice.gfp_coind (F := fun W x => iprop(X x ∨ parkStep β d tk interp W x))
    (fun x => (pkwp_unfold x).1.trans or_intro_r) x

end NoStepIndex.CallStudy.Park

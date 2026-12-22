import CallStudy.ParkAdequacy
import NoStepIndex.ProgramLogic.WeakestPre.Call
import NoStepIndex.ProgramLogic.WeakestPre.Simulation

/-! # Parked proofs: parking and handing off as calls

Parking an entry and handing off to one are two operations of a call specification (`calls`), and
the parked judgment is the package's own weakest precondition against it. The rules of `gwp` for
evaluation contexts, masks, updates, coinduction and further libraries therefore apply as they are.
In the place of closing the specification there is one theorem, the adequacy of
`pwp β d (calls β d tk interp) ⊥` (`pwp_calls_adequacy`).

## Main statements
`calls`, `gwp_handoff`, `gwp_handoff_guarded`, `gwp_stepPark`, `gwp_park`, `gwp_park_pure`,
`gwp_park_after`, `gwp_park_atomic`, `pkwp_le_pwp`, `pwp_calls_adequacy`, `pwp_calls_adequacy_close` -/
noncomputable section
namespace NoStepIndex.CallStudy.ParkCalls
open Iris BI BigSepL BigSepL2 Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)
open Ordinals (Ordinal)
open Park

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
variable {K : Type}

/-! ## A step that parks -/

/-- A step of the program after which entries are parked: `wpPre` at an expression that is not a
value, where after the step the prover gives a list of entries and receives a token for each. -/
def stepPark (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (W : Conf B GF Expr Val → iProp B GF) : Conf B GF Expr Val → iProp B GF
  | (E, e, Φ) => iprop(∀ σ, stateInterp σ -∗ fupd β d E ∅
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd β d ∅ ∅ iprop(∃ φs : List K, ([∗list] φ ∈ φs, entry interp W φ) ∗
          ∀ ns : List Nat, ([∗list] n;φ ∈ ns;φs, tk.tok n φ) -∗
            fupd β d ∅ E iprop(stateInterp σ₂ ∗ W (E, e₂, Φ) ∗
              [∗list] ef ∈ efs, W (⊤, ef, forkPost)))))

variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {tk : Tokens B GF K} {interp : K → Conf B GF Expr Val → iProp B GF}
  {W W' : Conf B GF Expr Val → iProp B GF} {E E₀ E₁ E₂ : NSet Name} {e : Expr}
  {Φ Ψ : Val → iProp B GF}

theorem stepPark_eq :
    stepPark β d tk interp W (E, e, Φ) = iprop(∀ σ, stateInterp σ -∗ fupd β d E ∅
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd β d ∅ ∅ iprop(∃ φs : List K, ([∗list] φ ∈ φs, entry interp W φ) ∗
          ∀ ns : List Nat, ([∗list] n;φ ∈ ns;φs, tk.tok n φ) -∗
            fupd β d ∅ E iprop(stateInterp σ₂ ∗ W (E, e₂, Φ) ∗
              [∗list] ef ∈ efs, W (⊤, ef, forkPost))))) :=
  rfl

/-- A step that parks, under an evaluation context, to a larger mask, under a larger bound and with
a frame, as `wpPre_bind` of an ordinary step. The entries do not see the context. -/
theorem stepPark_bind (ctx : Expr → Expr) [Context ctx] {β' : Bound Ordinal.{0}}
    {d' : Label Ordinal.{0} B GF U → iProp B GF} {R : iProp B GF}
    (hfupd : ∀ (E₁ E₂ : NSet Name) (P : iProp B GF), fupd β d E₁ E₂ P ⊢ fupd β' d' E₁ E₂ P)
    (he : toVal e = none) (hE : E₀ ⊆ E) (hW : ∀ e₂, W (E₀, e₂, Ψ) ∗ R ⊢ W' (E, ctx e₂, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    stepPark β d tk interp W (E₀, e, Ψ) ∗ R ⊢ stepPark β' d' tk interp W' (E, ctx e, Φ) := by
  rw [stepPark_eq, stepPark_eq]
  iintro ⟨H, HR⟩ %σ HSI
  ihave H := H $$ HSI
  imod fupd_mask_subset (β := β') (d := d') hE with Hclose
  imod hfupd _ _ _ $$ H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro; exact Context.reducible_fill ctx hred
  iintro %obs %e₂' %σ₂ %efs %hstep
  obtain ⟨e₂, rfl, hstep'⟩ := Context.primStep_fill_inv he hstep
  ihave H := H $$ %obs %e₂ %σ₂ %efs %hstep'
  imod hfupd _ _ _ $$ H with ⟨%φs, Hs, H⟩
  imodintro
  iexists φs
  isplitl [Hs]
  · iapply bigSepL_mono (fun _ => forall_mono fun _ => wand_mono_right (hmono _)) $$ Hs
  iintro %ns Hts
  ihave H := H $$ %ns Hts
  imod hfupd _ _ _ $$ H with ⟨HSI, H, Hefs⟩
  imod Hclose
  imodintro
  iframe HSI
  isplitl [H HR]
  · iapply hW
    iframe H HR
  · iapply bigSepL_mono (fun _ => hmono _) $$ Hefs

/-- `stepPark` is monotone in the family. -/
theorem stepPark_mono (hW : ∀ a, W a ⊢ W' a) (x : Conf B GF Expr Val) :
    stepPark β d tk interp W x ⊢ stepPark β d tk interp W' x := by
  obtain ⟨E, e, Φ⟩ := x
  exact forall_mono fun σ => wand_mono_right <| fupd_mono <| sep_mono_right <|
    forall_mono fun obs => forall_mono fun e₂ => forall_mono fun σ₂ => forall_mono fun efs =>
      wand_mono_right <| fupd_mono <| exists_mono fun φs => sep_mono
        (bigSepL_mono fun _ => forall_mono fun _ => wand_mono_right (hW _)) <|
        forall_mono fun ns => wand_mono_right <| fupd_mono <| sep_mono_right <|
          sep_mono (hW _) <| bigSepL_mono fun _ => hW _

/-- An ordinary step is a step that parks nothing. -/
theorem wpPre_stepPark (he : toVal e = none) :
    wpPre β d W (E, e, Φ) ⊢ stepPark β d tk interp W (E, e, Φ) := by
  rw [wpPre_of_toVal_none he, stepPark_eq]
  iintro H %σ HSI
  imod H $$ HSI with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro; exact hred
  iintro %obs %e₂ %σ₂ %efs %hstep
  imodintro
  iexists []
  isplitr
  · iapply bigSepL_nil.2
    iempintro
  iintro %ns -
  iapply H $$ %obs %e₂ %σ₂ %efs %hstep

/-! ## The call specification -/

/-- The two operations of parked proofs as calls. A call of `e` is a handoff, which gives a token
and its contract's condition at the configuration `(E₀, e, Ψ)`, or a step of `e` that parks
entries. In both cases the caller chooses the mask `E₀` and the postcondition `Ψ` of the
configuration, and the call returns the values of `Ψ`.

The laws hold by construction. In particular the condition of a contract need not be monotone in
the postcondition: `Ψ` is chosen by the caller, and `Ψ v -∗ Q v` absorbs the weakening. The
condition at a value is excluded, as a call is never a value (see `pkwp_le_pwp`). -/
def calls (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF) :
    CallSpec B GF Expr Val where
  spec W E e Q := iprop(⌜toVal e = none⌝ ∗ ∃ (E₀ : NSet Name) (Ψ : Val → iProp B GF), ⌜E₀ ⊆ E⌝ ∗
    (∀ v, Ψ v -∗ Q v) ∗ (handoff tk interp (E₀, e, Ψ) ∨ stepPark β d tk interp W (E₀, e, Ψ)))
  mono _ _ hW _ _ _ := sep_mono_right <| exists_mono fun _ => exists_mono fun _ =>
    sep_mono_right <| sep_mono_right <| or_mono_right (stepPark_mono hW _)
  wand _ _ _ _ _ := by
    iintro ⟨⟨%he, %E₀, %Ψ, %hE, HΨ, H⟩, HQ⟩
    iframe %he
    iexists E₀, Ψ
    iframe %hE H
    iintro %v Hv
    iapply HQ
    iapply HΨ $$ Hv
  not_value _ _ _ _ := sep_elim_left
  mask_mono _ _ _ _ _ hE := sep_mono_right <| exists_mono fun _ => exists_mono fun _ =>
    sep_mono_left <| pure_mono fun h => subset_trans h hE

theorem calls_spec {Q : Val → iProp B GF} :
    (calls β d tk interp).spec W E e Q = iprop(⌜toVal e = none⌝ ∗
      ∃ (E₀ : NSet Name) (Ψ : Val → iProp B GF), ⌜E₀ ⊆ E⌝ ∗ (∀ v, Ψ v -∗ Q v) ∗
        (handoff tk interp (E₀, e, Ψ) ∨ stepPark β d tk interp W (E₀, e, Ψ))) :=
  rfl

/-- The operations under a smaller bound and decoder are operations under a larger one. A library
can thus fix `calls` before the decoder of its clients is known. -/
theorem calls_mono_fupdLe {β' : Bound Ordinal.{0}} {d' : Label Ordinal.{0} B GF U → iProp B GF}
    (hw : FUpdLe β d β' d') :
    (calls β d tk interp : CallSpec B GF Expr Val) ≤ calls β' d' tk interp := by
  intro W E e Q
  rw [calls_spec, calls_spec]
  refine pure_elim _ sep_elim_left fun he => sep_mono_right <| exists_mono fun _ =>
    exists_mono fun _ => sep_mono_right <| sep_mono_right <| or_mono_right ?_
  exact sep_emp.2.trans <| stepPark_bind (fun e => e) hw.fupd_le he subset_refl
    (fun _ => sep_emp.1) fun _ => .rfl

/-! ## The rules

They hold at every call specification that contains `calls`, and at all hypotheses. -/

section rules

variable {J : CallSpec B GF Expr Val} {r g : Conf B GF Expr Val → iProp B GF} {n : Nat} {φ : K}

/-- Hand off a subexpression. A handoff is a guard: the continuation may use the hypotheses `g`. -/
theorem gwp_handoff_guarded (hJ : calls β d tk interp ≤ J) (ctx : Expr → Expr) [Context ctx]
    (he : toVal e = none) (hE : E₀ ⊆ E) :
    tk.tok n φ ∗ interp φ (E₀, e, Ψ) ∗ (∀ v, Ψ v -∗ gwp β d J g g E (ctx (ofVal v)) Φ) ⊢
      gwp β d J r g E (ctx e) Φ := by
  refine Entails.trans ?_ (gwp_bind_guarded (Ψ := Ψ) ctx he)
  iintro ⟨Ht, Hi, HK⟩
  iframe HK
  iapply CallSpec.gwp_call_le hJ
  rw [calls_spec]
  iframe %he
  iexists E₀, Ψ
  iframe %hE
  isplitr
  · iintro %v Hv
    iexact Hv
  ileft
  iexists n, φ
  iframe Ht Hi

/-- Hand off a subexpression `e` in an evaluation context: a token and the condition of its
contract at `(E₀, e, Ψ)` run `e`, and the context continues from the values of `Ψ`. -/
theorem gwp_handoff (hJ : calls β d tk interp ≤ J) (ctx : Expr → Expr) [Context ctx]
    (he : toVal e = none) (hE : E₀ ⊆ E) :
    tk.tok n φ ∗ interp φ (E₀, e, Ψ) ∗ (∀ v, Ψ v -∗ gwp β d J r g E (ctx (ofVal v)) Φ) ⊢
      gwp β d J r g E (ctx e) Φ := by
  refine Entails.trans ?_ (gwp_bind_wand (Ψ := Ψ) ctx)
  iintro ⟨Ht, Hi, HK⟩
  iframe HK
  iapply gwp_handoff_guarded hJ (fun e => e) he hE (Ψ := Ψ)
  iframe Ht Hi
  iintro %v Hv
  iapply gwp_value $$ Hv

/-- A step of a subexpression that parks. The entries, too, are at the hypotheses `g`. -/
theorem gwp_stepPark (hJ : calls β d tk interp ≤ J) (ctx : Expr → Expr) [Context ctx]
    (he : toVal e = none) (hE : E₀ ⊆ E) :
    stepPark β d tk interp (gwpConf β d J g g) (E₀, e, Ψ) ∗
        (∀ v, Ψ v -∗ gwp β d J g g E (ctx (ofVal v)) Φ) ⊢
      gwp β d J r g E (ctx e) Φ := by
  refine Entails.trans ?_ (gwp_bind_guarded (Ψ := Ψ) ctx he)
  iintro ⟨H, HK⟩
  iframe HK
  iapply CallSpec.gwp_call_le hJ
  rw [calls_spec]
  iframe %he
  iexists E₀, Ψ
  iframe %hE
  isplitr
  · iintro %v Hv
    iexact Hv
  iright
  iexact H

/-- Park an entry at the first step of `e`. The proof of `e` is an ordinary weakest precondition,
so that every rule of the language applies to it, and the token comes with its postcondition. -/
theorem gwp_park (hJ : calls β d tk interp ≤ J) (φ : K) (he : toVal e = none) :
    entry interp (gwpConf β d J g g) φ ∗
        pwp β d ∅ ⊥ E e (fun v => iprop(∀ n, tk.tok n φ -∗ Φ v)) ⊢
      gwp β d J r g E e Φ := by
  refine Entails.trans ?_ (gwp_stepPark (Ψ := Φ) hJ (fun e => e) he subset_refl)
  iintro ⟨He, H⟩
  isplitl
  · rw [stepPark_eq]
    iintro %σ HSI
    icases (wpPre_fp_of_toVal_none (W := pwpConf β d ∅ ⊥) pwp_empty_fp he).1 $$ H with H
    imod H $$ HSI with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %hstep
    imodintro
    iexists [φ]
    isplitl [He]
    · iapply bigSepL_singleton.2
      iexact He
    iintro %ns Hts
    icases bigSepL2_cons_inv_right $$ Hts with ⟨%n, %ns', %hns, Ht, -⟩
    imod H $$ %obs %e₂ %σ₂ %efs %hstep with ⟨HSI, H, Hefs⟩
    imodintro
    iframe HSI
    isplitl [H Ht]
    · iapply gwp_of_empty
      iapply gwp_of_pwp_bot
      iapply gwp_wand
      iframe H
      iintro %v Hv
      iapply Hv $$ Ht
    · iapply bigSepL_mono (fun _ => gwp_of_pwp_bot.trans gwp_of_empty) $$ Hefs
  · iintro %v Hv
    iapply gwp_value $$ Hv

/-- Park an entry at a pure step, with a continuation against the whole of `J`. -/
theorem gwp_park_pure [Inhabited State] (hJ : calls β d tk interp ≤ J) (φ : K) {e' : Expr}
    (hstep : e -ᵖ-> e') :
    entry interp (gwpConf β d J g g) φ ∗ (∀ n, tk.tok n φ -∗ gwp β d J g g E e' Φ) ⊢
      gwp β d J r g E e Φ := by
  have he : toVal e = none :=
    toVal_none_of_reducible (reducible_of_reducibleNoObs (hstep.safe default))
  refine Entails.trans ?_ (gwp_stepPark (Ψ := Φ) hJ (fun e => e) he subset_refl)
  iintro ⟨He, HK⟩
  isplitl
  · rw [stepPark_eq]
    iintro %σ HSI
    imod fupd_mask_subset (β := β) (d := d) empty_subset with Hclose
    imodintro
    isplitr
    · ipureintro; exact reducible_of_reducibleNoObs (hstep.safe σ)
    iintro %obs %e₂ %σ₂ %efs %hs
    obtain ⟨-, rfl, rfl, rfl⟩ := hstep.deterministic hs
    imodintro
    iexists [φ]
    isplitl [He]
    · iapply bigSepL_singleton.2
      iexact He
    iintro %ns Hts
    icases bigSepL2_cons_inv_right $$ Hts with ⟨%n, %ns', %hns, Ht, -⟩
    imod Hclose
    imodintro
    iframe HSI
    isplitl
    · iapply HK $$ Ht
    · iapply bigSepL_nil.2
      iempintro
  · iintro %v Hv
    iapply gwp_value $$ Hv

/-- Park an entry that is chosen after an atomic step, from the resources that the step returns,
inside an opened invariant. The token is there before the invariant is closed. -/
theorem gwp_park_after (hJ : calls β d tk interp ≤ J) (he : toVal e = none)
    [Atomic (State := State) .WeaklyAtomic e] :
    fupd β d E₁ E₂ (pwp β d ∅ ⊥ E₂ e (fun v => iprop(∃ φ, entry interp (gwpConf β d J g g) φ ∗
        ∀ n, tk.tok n φ -∗ fupd β d E₂ E₁ (Φ v)))) ⊢
      gwp β d J r g E₁ e Φ := by
  refine Entails.trans ?_ (gwp_stepPark (Ψ := Φ) hJ (fun e => e) he subset_refl)
  iintro H
  isplitl
  · rw [stepPark_eq]
    iintro %σ HSI
    imod H with H
    icases (wpPre_fp_of_toVal_none (W := pwpConf β d ∅ ⊥) pwp_empty_fp he).1 $$ H with H
    imod H $$ HSI with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %hstep
    imod H $$ %obs %e₂ %σ₂ %efs %hstep with ⟨HSI, H, Hefs⟩
    cases h₂ : toVal e₂ with
    | some v₂ =>
      obtain rfl := coe_of_toVal_eq_some h₂
      imod pwp_value_inv $$ H with ⟨%φ, He, H⟩
      imod fupd_mask_subset (β := β) (d := d) empty_subset with Hback
      imodintro
      iexists [φ]
      isplitl [He]
      · iapply bigSepL_singleton.2
        iexact He
      iintro %ns Hts
      icases bigSepL2_cons_inv_right $$ Hts with ⟨%n, %ns', %hns, Ht, -⟩
      imod Hback
      imod H $$ Ht with H
      imodintro
      iframe HSI
      isplitl [H]
      · iapply gwp_value $$ H
      · iapply bigSepL_mono (fun _ => gwp_of_pwp_bot.trans gwp_of_empty) $$ Hefs
    | none =>
      have hirr : Irreducible (e₂, σ₂) := Atomic.atomic (a := .WeaklyAtomic) hstep
      icases (wpPre_fp_of_toVal_none (W := pwpConf β d ∅ ⊥) pwp_empty_fp h₂).1 $$ H with H
      imod H $$ HSI with ⟨%hred₂, -⟩
      exact absurd hred₂ (not_reducible_iff_irreducible.2 hirr)
  · iintro %v Hv
    iapply gwp_value $$ Hv

/-- Park a given entry at an atomic step inside an opened invariant: the token can go into the
invariant. `gwp_park` gives the token after the closing. -/
theorem gwp_park_atomic (hJ : calls β d tk interp ≤ J) (φ : K) (he : toVal e = none)
    [Atomic (State := State) .WeaklyAtomic e] :
    fupd β d E₁ E₂ iprop(entry interp (gwpConf β d J g g) φ ∗
        pwp β d ∅ ⊥ E₂ e (fun v => iprop(∀ n, tk.tok n φ -∗ fupd β d E₂ E₁ (Φ v)))) ⊢
      gwp β d J r g E₁ e Φ := by
  refine (fupd_mono ?_).trans (gwp_park_after hJ he)
  iintro ⟨He, H⟩
  iapply pwp_wand
  iframe H
  iintro %v Hv
  iexists φ
  iframe He Hv

/-- A token turns back into the wand that was parked, at expressions that are not values. -/
theorem tok_entry (hJ : calls β d tk interp ≤ J) (he : toVal e = none) :
    tk.tok n φ ⊢ interp φ (E, e, Φ) -∗ gwp β d J r g E e Φ := by
  iintro Ht Hi
  iapply gwp_handoff hJ (fun e => e) he subset_refl (Ψ := Φ)
  iframe Ht Hi
  iintro %v Hv
  iapply gwp_value $$ Hv

end rules

/-! ## The judgment of the first round -/

/-- The parked weakest precondition of the first round is one against `calls`, if no contract may
be resumed at a value. The condition is needed: see `value_of_le`.

The converse fails (`ParkHeap.not_pwp_le_pkwp`). The judgment `pkwp` hands off the whole
configuration or takes a step, whereas `calls` hands off a subexpression as well: then the whole
configuration has neither a contract nor, in the proof at hand, a step. A handoff after an update
of the ghost state is likewise one layer of `pwp` and not of `pkwp`. The adequacy proof resolves
both, since it runs under an update and binds the configuration that an entry returns. -/
theorem pkwp_le_pwp
    (hv : ∀ φ E e (Φ : Val → iProp B GF), interp φ (E, e, Φ) ⊢ ⌜toVal e = none⌝)
    (x : Conf B GF Expr Val) :
    pkwp β d tk interp x ⊢ pwpConf β d (calls β d tk interp) ⊥ x := by
  obtain ⟨E, e, Φ⟩ := x
  refine pwp_pcoind (l := pkwp β d tk interp) fun ⟨E, e, Φ⟩ => (pkwp_unfold _).1.trans ?_
  refine or_elim ?_ ?_
  · iintro ⟨%n, %φ, Ht, Hi⟩
    ihave %he := hv φ E e Φ $$ Hi
    iapply tok_entry (CallSpec.le_refl _) he $$ Ht Hi
  · cases he : toVal e with
    | some v =>
      obtain rfl := coe_of_toVal_eq_some he
      rw [parkPre_of_toVal_some he]
      exact gwp_value_fupd
    | none =>
      have hW : ∀ a, pkwp β d tk interp a ⊢ gwpConf β d (calls β d tk interp)
          (pkwp β d tk interp) (pkwp β d tk interp) a := fun _ => gwp_base
      refine Entails.trans ?_ (gwp_stepPark (Ψ := Φ) (CallSpec.le_refl _) (fun e => e) he
        subset_refl)
      rw [parkPre_of_toVal_none he]
      iintro H
      isplitl
      · iapply stepPark_mono hW
        rw [stepPark_eq]
        iintro %σ HSI
        imod H $$ HSI with ⟨%hred, H⟩
        imodintro
        isplitr
        · ipureintro; exact hred
        iintro %obs %e₂ %σ₂ %efs %hstep
        imod H $$ %obs %e₂ %σ₂ %efs %hstep with ⟨%φs, Hs, H⟩
        imodintro
        iexists φs
        iframe Hs
        iintro %ns Hts
        imod H $$ %ns Hts with ⟨HSI, H, Hefs⟩
        imodintro
        iframe HSI
        isplitl [H]
        · iapply next_pkwp $$ H
        · iapply bigSepL_mono (fun _ => next_pkwp _) $$ Hefs
      · iintro %v Hv
        iapply gwp_value $$ Hv

/-- Why `pkwp_le_pwp` asks that no contract is resumed at a value. The first round runs a token
at a value, whereas a weakest precondition of the package at a value is its postcondition: were the
inclusion to hold, the condition of every contract would give the postcondition by itself. -/
theorem value_of_le (h : ∀ x, pkwp β d tk interp x ⊢ pwpConf β d (calls β d tk interp) ⊥ x)
    {n : Nat} {φ : K} {v : Val} :
    tk.tok n φ ∗ interp φ (E, ofVal v, Φ) ⊢ fupd β d E E (Φ v) :=
  (pkwp_handoff _).trans <| (h _).trans pwp_value_inv

/-! ## Adequacy

The proof is that of the first round. New is `resolve_call`: a call sits in an evaluation context, so
the configuration that an entry returns is bound there, and a layer of the judgment is under an
update. -/

section adequacy

/-- The weakest precondition that the adequacy proof runs. -/
abbrev cwp (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF) :
    Conf B GF Expr Val → iProp B GF :=
  pwpConf β d (calls β d tk interp) ⊥

/-- A chain of handoffs ends in a step: each spends an entry. -/
theorem resolve_call (T : List (K × Bool)) (e : Expr) (he : toVal e = none) :
    table tk interp (cwp β d tk interp) T ∗ cwp β d tk interp (E, e, Φ) ⊢
      fupd β d E E iprop(∃ T', table tk interp (cwp β d tk interp) T' ∗
        stepPark β d tk interp (cwp β d tk interp) (E, e, Φ)) := by
  iintro ⟨HT, H⟩
  icases pwp_unfold.1 $$ H with H
  icases wpStep_elim $$ H with H
  imod H with (H | H)
  · imodintro
    iexists T
    iframe HT
    iapply wpPre_stepPark he $$ H
  rw [CallSpec.call_eq]
  icases H with ⟨%ctx, %e', %hctx, H⟩
  obtain ⟨hctx, rfl⟩ := hctx
  rw [calls_spec]
  icases H with ⟨%he', %E₀, %Ψ, %hE, HK, (H | H)⟩
  · icases table_handoff _ $$ [$HT $H] with ⟨%T', %hlt, HT, H⟩
    iapply resolve_call T' _ he
    iframe HT
    iapply gwp_bind_wand ctx (Ψ := Ψ)
    iframe HK
    iapply gwp_mask_mono hE $$ H
  · imodintro
    iexists T
    iframe HT
    have hW : ∀ e₂, cwp β d tk interp (E₀, e₂, Ψ) ∗
        (∀ v, Ψ v -∗ cwp β d tk interp (E, ctx (ofVal v), Φ)) ⊢
          cwp β d tk interp (E, ctx e₂, Φ) :=
      fun _ => (sep_mono_left (gwp_mask_mono hE)).trans (gwp_bind_wand ctx)
    iapply stepPark_bind ctx (fun _ _ _ => .rfl) he' hE hW fun _ => .rfl
    iframe H HK
termination_by unspent T

/-- One step of one thread. -/
theorem pwp_step_inv {T : List (K × Bool)} {e₂ : Expr} {σ σ₂ : State} {obs : List Obs}
    {efs : List Expr} (hstep : (e, σ) -<obs>-> (e₂, σ₂, efs)) :
    stateInterp σ ∗ table tk interp (cwp β d tk interp) T ∗ cwp β d tk interp (E, e, Φ) ⊢
      fupd β d E E iprop(∃ T', stateInterp σ₂ ∗ table tk interp (cwp β d tk interp) T' ∗
        cwp β d tk interp (E, e₂, Φ) ∗ [∗list] ef ∈ efs, cwp β d tk interp (⊤, ef, forkPost)) := by
  iintro ⟨HSI, HT, H⟩
  imod resolve_call T _ (val_stuck hstep) $$ [$HT $H] with ⟨%T', HT, H⟩
  rw [stepPark_eq]
  imod H $$ HSI with ⟨-, H⟩
  imod H $$ %obs %e₂ %σ₂ %efs %hstep with ⟨%φs, Hs, H⟩
  imod park $$ [$HT $Hs] with ⟨%ns, HT, Hts⟩
  imod H $$ %ns Hts with ⟨HSI, H, Hefs⟩
  imodintro
  iexists T' ++ φs.map (·, false)
  iframe HSI HT H Hefs

/-- The invariant of the adequacy proof: the state, the pool and the threads. -/
abbrev inv (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (ρ : List Expr × State) (Φs : List (Val → iProp B GF)) : iProp B GF :=
  iprop(∃ T, stateInterp ρ.2 ∗ table tk interp (cwp β d tk interp) T ∗
    [∗list] e;Φ ∈ ρ.1;Φs, cwp β d tk interp (⊤, e, Φ))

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
  imod pwp_step_inv hstep $$ [$HSI $HT $H] with ⟨%T', HSI, HT, H, Hefs⟩
  imodintro
  iexists efs.length, T'
  iframe HSI HT
  iapply (bigSepL2_append (Or.inr (List.length_replicate ..).symm)).2
  isplitl [H1 H H3]
  · iapply (bigSepL2_append (Or.inl hlen1)).2
    iframe H1
    iapply bigSepL2_cons.2
    iframe H H3
  · iapply (bigSepL2_replicate_right (Φ := fun _ e Φ => cwp β d tk interp (⊤, e, Φ))).2 $$ Hefs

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

theorem inv_progress {ρ : List Expr × State} {Φs : List (Val → iProp B GF)} {e : Expr}
    (he : e ∈ ρ.1) :
    inv β d tk interp ρ Φs ⊢ fupd β d ⊤ ∅ iprop(⌜NotStuck (e, ρ.2)⌝) := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem he
  cases h : toVal e with
  | some v =>
    iintro -
    imod fupd_mask_subset (β := β) (d := d) empty_subset with -
    ipureintro
    exact Or.inl (by rw [h]; rfl)
  | none =>
    iintro ⟨%T, HSI, HT, H⟩
    icases bigSepL2_lookup_left hi $$ H with ⟨%Φ, %-, H⟩
    imod resolve_call T _ h $$ [$HT $H] with ⟨%T', -, H⟩
    rw [stepPark_eq]
    imod H $$ HSI with ⟨%hred, -⟩
    ipureintro
    exact Or.inr hred

theorem inv_result {v : Val} {es : List Expr} {σ : State} {Φs : List (Val → iProp B GF)} :
    inv β d tk interp (ofVal v :: es, σ) (Φ :: Φs) ⊢ fupd β d ⊤ ⊤ (Φ v) := by
  iintro ⟨%T, -, -, H⟩
  icases bigSepL2_cons.1 $$ H with ⟨H, -⟩
  iapply pwp_value_inv $$ H

/-- **Adequacy.** A weakest precondition of the package against `calls` is adequate. The decoder,
the tokens and the meaning of the contracts are chosen after a basic update. -/
theorem pwp_calls_adequacy {P : iProp B GF} (hP : Initial β P) {e : Expr} {σ : State}
    {φ : Val → Prop}
    (h : P ⊢ |==> ∃ (d : Label Ordinal.{0} B GF U → iProp B GF) (tk : Tokens B GF K)
      (interp : K → Conf B GF Expr Val → iProp B GF), fupd β d ⊤ ⊤
        iprop(stateInterp σ ∗ tk.auth [] ∗
          pwp β d (calls β d tk interp) ⊥ ⊤ e (fun v => iprop(⌜φ v⌝)))) :
    Adequate e σ φ := by
  have start (d : Label Ordinal.{0} B GF U → iProp B GF) (tk : Tokens B GF K)
      (interp : K → Conf B GF Expr Val → iProp B GF) :
      iprop(stateInterp σ ∗ tk.auth [] ∗
        pwp β d (calls β d tk interp) ⊥ ⊤ e (fun v => iprop(⌜φ v⌝))) ⊢
        inv β d tk interp ([e], σ) [fun v => iprop(⌜φ v⌝)] := by
    iintro ⟨HSI, Ha, H⟩
    iexists []
    iframe HSI
    isplitl [Ha]
    · isplitl [Ha]
      · rw [List.map_nil]
        iexact Ha
      iapply bigSepL_nil.2
      iempintro
    · iapply (bigSepL2_singleton (Φ := fun _ e Φ => cwp β d tk interp (⊤, e, Φ))).2 $$ H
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

/-- A further library `J'`, each call of which takes one step against `calls` (`pwp_close`), is
adequate too. The step may itself park or hand off. -/
theorem pwp_calls_adequacy_close {P : iProp B GF} (hP : Initial β P) {e : Expr} {σ : State}
    {φ : Val → Prop}
    (h : P ⊢ |==> ∃ (d : Label Ordinal.{0} B GF U → iProp B GF) (tk : Tokens B GF K)
      (interp : K → Conf B GF Expr Val → iProp B GF) (J' : CallSpec B GF Expr Val),
        ⌜∀ E e Q, J'.spec (pwpConf β d (J' ∪ calls β d tk interp) ⊥) E e Q ⊢
          wpStep β d (calls β d tk interp)
            (pwpConf β d (J' ∪ calls β d tk interp) ⊥) (E, e, Q)⌝ ∗
        fupd β d ⊤ ⊤ iprop(stateInterp σ ∗ tk.auth [] ∗
          pwp β d (J' ∪ calls β d tk interp) ⊥ ⊤ e (fun v => iprop(⌜φ v⌝)))) :
    Adequate e σ φ :=
  pwp_calls_adequacy hP <| h.trans <| bupd_mono <| exists_mono fun _ => exists_mono fun _ =>
    exists_mono fun _ => exists_elim fun _ => pure_elim _ sep_elim_left fun hJ' =>
      sep_elim_right.trans <| fupd_mono <| sep_mono_right <| sep_mono_right <|
        CallSpec.pwp_close hJ'

end adequacy

end NoStepIndex.CallStudy.ParkCalls

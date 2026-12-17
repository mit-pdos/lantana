module

public import NoStepIndex.ProgramLogic.Ranks.WeakestPre
public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Examples.Model.Ranks.Naturals

/-! # A call specification of a higher-order operation

The specification of `twice` (`twiceSpec`) uses the weakest precondition it is given: a call
`t f a` returns what the weakest preconditions of `f a`, and then of `f` on its result, give. The
laws of `CallSpec` hold for every family, monotone in the postcondition or not, so the
specification states its own weakening: an intermediate postcondition, a wand to the last one, a
smaller mask. Those postconditions fit at a rank `b` (a family that fits at `b` says nothing at
the others), so the specification preserves fitting at `b` (`twiceSpec_preservesFits`). A client
calls `twice` under an evaluation context with a callback that calls `twice` itself
(`client_wp`); `λ f a, f (f a)` takes its β-step and runs the two weakest preconditions
(`twice_step`), so the client is closed by `CallSpec.pwp_close` (`client_closed`) and safe
(`client_safe`). See `docs/two-foundations.md` §3, "The guard".

Main statements: `twiceSpec_preservesFits`, `client_closed`, `client_safe`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Knowledge.HigherOrder
open Iris BI Iris.ProofMode ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State Binder ECtxItem)
open ToVal (ofVal)
open HeapLangNotation

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)]

/-! ## The specification -/

/-- The specification of `twice` at the value `t`, with intermediate postconditions of the rank
`b`: a call `t f a` at the mask `E` returns values that satisfy `Q` when, at a smaller mask, the
weakest precondition of `f a` holds with a postcondition `Φ`, the weakest precondition of `f v`
with a postcondition `Ψ` follows from each `Φ v`, and `Q` from `Ψ`. -/
abbrev twiceSpec (t : Val) (b : I) : CallSpec (IProp I B GF) (IName I) Exp Val where
  spec W E e Q := iprop(∃ (f a : Val) (E₀ : NSet (IName I)) (Φ Ψ : Val → IProp I B GF),
    ⌜e = hl(v(&t) v(&f) v(&a)) ∧ NSet.Subset E₀ E ∧ ∀ v, Fits b (Φ v) ∧ Fits b (Ψ v)⌝ ∗
    W (E₀, hl(v(&f) v(&a)), Φ) ∗ (∀ v, Φ v -∗ W (E₀, hl(v(&f) v(&v)), Ψ)) ∗ ∀ v, Ψ v -∗ Q v)
  mono _ _ h _ _ _ := exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
    exists_mono fun _ => exists_mono fun _ => sep_mono_right <|
      sep_mono (h _) (sep_mono_left (forall_mono fun _ => wand_mono_right (h _)))
  wand _ _ _ _ _ := by
    iintro ⟨⟨%f, %a, %E₀, %Φ, %Ψ, %hp, Ha, Hv, HQ⟩, HQ'⟩
    iexists f, a, E₀, Φ, Ψ
    isplitr
    · ipureintro; exact hp
    isplitl [Ha]
    · iexact Ha
    isplitl [Hv]
    · iexact Hv
    · iintro %v HΨ
      iapply HQ'
      iapply HQ $$ HΨ
  not_value _ _ _ _ := exists_elim fun _ => exists_elim fun _ => exists_elim fun _ =>
    exists_elim fun _ => exists_elim fun _ => pure_elim _ sep_elim_left fun hp =>
      pure_intro (by rw [hp.1]; rfl)
  mask_mono _ _ _ _ _ hE := exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
    exists_mono fun _ => exists_mono fun _ =>
      sep_mono_left (pure_mono fun hp => ⟨hp.1, hp.2.1.trans hE, hp.2.2⟩)

/-- The specification preserves fitting at the rank of its intermediate postconditions. -/
instance twiceSpec_preservesFits (t : Val) (b : I) :
    (twiceSpec (B := B) (GF := GF) t b).PreservesFits b where
  fits _ hW _ _ _ ha :=
    Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ =>
      Fits.exists fun _ => fits_pure_sep fun ⟨_, hE, hΦΨ⟩ =>
        (hW _ ⟨hE.trans ha.1, fun v => (hΦΨ v).1⟩).sep <|
          (Fits.forall fun v => (hΦΨ v).1.wand (hW _ ⟨hE.trans ha.1, fun v' => (hΦΨ v').2⟩)).sep <|
            Fits.forall fun v => (hΦΨ v).2.wand (ha.2 v)

/-! ## A client -/

/-- The callback `λ x, x + #1`. -/
def incr : Val := hl_val(λ x, x + #1)

/-- A callback that calls `twice` itself: `λ x, t incr x`. -/
def addTwo (t : Val) : Val := hl_val(λ x, v(&t) v(&incr) x)

/-- The client: `twice` with the callback `addTwo t` on `#0`, under the context `□ + #1`. -/
def client (t : Val) : Exp := hl(v(&t) v(&(addTwo t)) #0 + #1)

variable {U : Type → Type} [InvIn GF U] {S E : NSet (IName I)} {d : Label I B GF U → IProp I B GF}

theorem incr_wp {J : CallSpec (IProp I B GF) (IName I) Exp Val} (n : Int) :
    ⊢ pwp S d J ⊥ E hl(v(&incr) #n) (fun v => iprop(⌜v = hl_val(#((n + 1 : Int)))⌝)) := by
  unfold incr
  hl_pures
  hl_value
  ipureintro; rfl

/-- The callback `addTwo t` adds two, against the specification. -/
theorem addTwo_wp (t : Val) (b : I) (n m : Int) (h : n + 2 = m) :
    ⊢ pwp S d (twiceSpec t b) ⊥ E hl(v(&(addTwo t)) #n) (fun v => iprop(⌜v = hl_val(#m)⌝)) := by
  unfold addTwo
  hl_pures
  iapply CallSpec.gwp_call_le (CallSpec.le_refl _)
  iexists incr, hl_val(#n), E, (fun v => iprop(⌜v = hl_val(#((n + 1 : Int)))⌝)),
    (fun v => iprop(⌜v = hl_val(#((n + 1 + 1 : Int)))⌝))
  isplitr
  · ipureintro; exact ⟨rfl, NSet.Subset.refl _, fun _ => ⟨fits_pure _ _, fits_pure _ _⟩⟩
  isplitr
  · iapply incr_wp
  isplitr
  · iintro %v %rfl
    iapply incr_wp
  · iintro %v %hv
    ipureintro
    rw [hv, ← h, Int.add_assoc]
    rfl

/-- The client returns `#5` against the specification. -/
theorem client_wp (t : Val) (b : I) :
    ⊢ pwp S d (twiceSpec t b) ⊥ E (client t) (fun v => iprop(⌜v = hl_val(#5)⌝)) := by
  unfold client
  haveI : Context fun x => Exp.binop .plus x hl(#1) :=
    (Reshape.base.item (e := hl(#0)) (.binOpL .plus hl_val(#1))).context
  iapply gwp_bind fun x => Exp.binop .plus x hl(#1)
  iapply CallSpec.gwp_call_le (CallSpec.le_refl _)
  iexists addTwo t, hl_val(#0), E, (fun v => iprop(⌜v = hl_val(#2)⌝)),
    (fun v => iprop(⌜v = hl_val(#4)⌝))
  isplitr
  · ipureintro; exact ⟨rfl, NSet.Subset.refl _, fun _ => ⟨fits_pure _ _, fits_pure _ _⟩⟩
  isplitr
  · iapply addTwo_wp t b 0 2 rfl
  isplitr
  · iintro %v %rfl
    iapply addTwo_wp t b 2 4 rfl
  · iintro %v %rfl
    hl_pures
    hl_value
    ipureintro; rfl

/-! ## The implementation, closed -/

/-- The implementation of the operation: `λ f a, f (f a)`. -/
def twice : Val := hl_val(λ f a, f (f a))

/-- Each call of `twice` takes its β-step, then runs the callback on the argument and on its
result, at the larger mask. -/
theorem twice_step (b : I) (E' : NSet (IName I)) (e : Exp) (Q : Val → IProp I B GF) :
    (twiceSpec twice b).spec (fun a => pwp S d (twiceSpec twice b ∪ ∅) ⊥ a.1 a.2.1 a.2.2) E' e Q ⊢
      wpStep S d ∅ (fun a => pwp S d (twiceSpec twice b ∪ ∅) ⊥ a.1 a.2.1 a.2.2) (E', e, Q) := by
  iintro ⟨%f, %a, %E₀, %Φ, %Ψ, %hp, Ha, Hv, HQ⟩
  obtain ⟨rfl, hE, -⟩ := hp
  iapply wpPre_wpStep
  iapply wpPre_pure_step (pure_step_app2 (fv := twice) (v₁ := f) (v₂ := a) rfl)
  hl_norm
  hl_pures
  hl_bind
  iapply gwp_wand
  isplitl [Ha]
  · iapply gwp_mask_mono hE $$ Ha
  iintro %v HΦ
  iapply gwp_wand
  isplitl [Hv HΦ]
  · iapply gwp_mask_mono hE $$ [Hv HΦ]
    iapply Hv $$ HΦ
  · iexact HQ

/-- The client of `twice`, closed (`CallSpec.pwp_close`). -/
theorem client_closed (b : I) :
    ⊢ pwp S d ∅ ⊥ E (client twice) (fun v => iprop(⌜v = hl_val(#5)⌝)) :=
  (client_wp twice b).trans <| (gwp_mono_callSpec CallSpec.le_union_left).trans <|
    CallSpec.pwp_close (twice_step b)

/-- From the empty heap no thread of the client of `twice` is ever stuck, and if the main thread
returns, it returns `#5`. -/
theorem client_safe (es' : List Exp) (σ' : State)
    (hsteps : ([client twice], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#5)) :=
  pwp_adequacy_nativeOnly (I := Nat) (client_closed 0) es' σ' hsteps

end Knowledge.HigherOrder
end NoStepIndex

end

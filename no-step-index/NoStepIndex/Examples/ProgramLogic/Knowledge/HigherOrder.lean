import NoStepIndex.ProgramLogic.Ranks.WeakestPre
import NoStepIndex.HeapLang.HeapLang
import NoStepIndex.HeapLang.Adequacy

/-! # A call specification of a higher-order operation

The specification of `twice` (`twiceSpec`) uses its judgment argument: a call `t f a` returns what
the judgment of `f a`, and then of `f` on its result, give. The laws of `CallSpec` hold for every
family, monotone in the postcondition or not, so the specification states its own weakening: an
intermediate postcondition, a wand to the last one, a smaller mask. Those postconditions fit at a
rank `b` (a family that fits at `b` says nothing at the others), so the specification preserves
fitting at `b` (`instFitsAtTwice`). A client calls `twice` under an evaluation context with a
callback that calls `twice` itself (`client_wp`); `λ f a, f (f a)` takes its β-step and runs the two
judgments (`twice_step`), so the client is closed by `CallSpec.pwp_close` (`client_closed`) and
safe (`client_safe`). See `docs/two-foundations.md` §3, "The guard".

Main statements: `instFitsAtTwice`, `client_closed`, `client_safe` -/

noncomputable section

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
judgment of `f a` holds with a postcondition `P`, the judgment of `f v` with a postcondition `R`
follows from each `P v`, and `Q` from `R`. -/
abbrev twiceSpec (t : Val) (b : I) : CallSpec (IProp I B GF) (IName I) Exp Val where
  spec W E e Q := iprop(∃ (f a : Val) (E₀ : NSet (IName I)) (P R : Val → IProp I B GF),
    ⌜e = hl(v(&t) v(&f) v(&a)) ∧ NSet.Subset E₀ E ∧ ∀ v, Fits b (P v) ∧ Fits b (R v)⌝ ∗
    W (E₀, hl(v(&f) v(&a)), P) ∗ (∀ v, P v -∗ W (E₀, hl(v(&f) v(&v)), R)) ∗ ∀ v, R v -∗ Q v)
  mono _ _ h _ _ _ := exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
    exists_mono fun _ => exists_mono fun _ => sep_mono_right <|
      sep_mono (h _) (sep_mono_left (forall_mono fun _ => wand_mono_right (h _)))
  wand _ _ _ _ _ := by
    iintro ⟨⟨%f, %a, %E₀, %P, %R, %hp, Ha, Hv, HQ⟩, HQ'⟩
    iexists f, a, E₀, P, R
    isplitr
    · ipureintro; exact hp
    isplitl [Ha]
    · iexact Ha
    isplitl [Hv]
    · iexact Hv
    · iintro %v HR
      iapply HQ'
      iapply HQ $$ HR
  not_value _ _ _ _ := exists_elim fun _ => exists_elim fun _ => exists_elim fun _ =>
    exists_elim fun _ => exists_elim fun _ => pure_elim _ sep_elim_left fun hp =>
      pure_intro (by rw [hp.1]; rfl)
  mask_mono _ _ _ _ _ hE := exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
    exists_mono fun _ => exists_mono fun _ =>
      sep_mono_left (pure_mono fun hp => ⟨hp.1, hp.2.1.trans hE, hp.2.2⟩)

/-- The specification preserves fitting at the rank of its intermediate postconditions. -/
instance instFitsAtTwice (t : Val) (b : I) : (twiceSpec (B := B) (GF := GF) t b).FitsAt b where
  fits _ hX _ _ _ hQ :=
    Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ =>
      Fits.exists fun _ => fits_pure_sep fun ⟨_, hE, hPR⟩ =>
        (hX _ ⟨hE.trans hQ.1, fun v => (hPR v).1⟩).sep <|
          (Fits.forall fun v => (hPR v).1.wand (hX _ ⟨hE.trans hQ.1, fun w => (hPR w).2⟩)).sep <|
            Fits.forall fun v => (hPR v).2.wand (hQ.2 v)

/-! ## A client -/

/-- The callback `λ x, x + #1`. -/
def incrV : Val := hl_val(λ x, x + #1)

/-- A callback that calls `twice` itself: `λ x, t incrV x`. -/
def addTwoV (t : Val) : Val := hl_val(λ x, v(&t) v(&incrV) x)

/-- The client: `twice` with the callback `addTwoV t` on `#0`, under the context `□ + #1`. -/
def client (t : Val) : Exp := hl(v(&t) v(&(addTwoV t)) #0 + #1)

variable {U : Type → Type} [InvIn GF U] {S E : NSet (IName I)} {d : Label I B GF U → IProp I B GF}

theorem incr_wp {J : CallSpec (IProp I B GF) (IName I) Exp Val} (n : Int) :
    ⊢ pwp S d J ⊥ E hl(v(&incrV) #n) (fun v => iprop(⌜v = hl_val(#((n + 1 : Int)))⌝)) := by
  unfold incrV
  hl_pures
  hl_value
  ipureintro; rfl

/-- The callback `addTwoV t` adds two, against the specification. -/
theorem addTwo_wp (t : Val) (b : I) (n m : Int) (h : n + 2 = m) :
    ⊢ pwp S d (twiceSpec t b) ⊥ E hl(v(&(addTwoV t)) #n) (fun v => iprop(⌜v = hl_val(#m)⌝)) := by
  unfold addTwoV
  hl_pures
  iapply CallSpec.gwp_call_le (CallSpec.le_refl _)
  iexists incrV, hl_val(#n), E, (fun v => iprop(⌜v = hl_val(#((n + 1 : Int)))⌝)),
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
  iexists addTwoV t, hl_val(#0), E, (fun v => iprop(⌜v = hl_val(#2)⌝)),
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

/-- The implementation of `twice`: `λ f a, f (f a)`. -/
def twiceV : Val := hl_val(λ f a, f (f a))

/-- The first step of a call `twiceV f a`: the β-step of `twiceV f`. -/
theorem twiceV_step (f a : Val) {f' x : Binder} {body : Exp} (ht : twiceV = .rec_ f' x body) :
    hl(v(&twiceV) v(&f) v(&a)) -ᵖ-> Exp.app ((body.subst f' twiceV).subst x f) (ofVal a) := by
  rw [ht]
  haveI := ((Reshape.base (e := hl(v(&(Val.rec_ f' x body)) v(&f)))).item (Ki := .appL a)).context
  exact PureExec.one_step (hp := Language.pureExec_fill (ECtxItem.fill (.appL a))
    HeapLang.instPureExecBeta) trivial

/-- Each call of `twiceV` takes its β-step, then runs the callback on the argument and on its
result, at the larger mask. -/
theorem twice_step (b : I) (E' : NSet (IName I)) (e : Exp) (Q : Val → IProp I B GF) :
    (twiceSpec twiceV b).spec (fun a => pwp S d (twiceSpec twiceV b ∪ ∅) ⊥ a.1 a.2.1 a.2.2) E' e Q ⊢
      wpStep S d ∅ (fun a => pwp S d (twiceSpec twiceV b ∪ ∅) ⊥ a.1 a.2.1 a.2.2) (E', e, Q) := by
  iintro ⟨%f, %a, %E₀, %P, %R, %hp, Ha, Hv, HQ⟩
  obtain ⟨rfl, hE, -⟩ := hp
  iapply wpPre_wpStep
  iapply wpPre_pure_step (twiceV_step f a rfl)
  hl_norm
  hl_pures
  hl_bind
  iapply gwp_wand
  isplitl [Ha]
  · iapply gwp_mask_mono hE $$ Ha
  iintro %v HP
  iapply gwp_wand
  isplitl [Hv HP]
  · iapply gwp_mask_mono hE $$ [Hv HP]
    iapply Hv $$ HP
  · iexact HQ

/-- The client of `twiceV`, closed (`CallSpec.pwp_close`). -/
theorem client_closed (b : I) :
    ⊢ pwp S d ∅ ⊥ E (client twiceV) (fun v => iprop(⌜v = hl_val(#5)⌝)) :=
  (client_wp twiceV b).trans <| (gwp_mono_iface CallSpec.le_union_left).trans <|
    CallSpec.pwp_close (twice_step b)

/-- From the empty heap no thread of the client of `twiceV` is ever stuck, and if the main thread
returns, it returns `#5`. -/
theorem client_safe (es' : List Exp) (σ' : State)
    (hsteps : ([client twiceV], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#5)) :=
  pwp_adequacy_heap (I := Nat) (G := Unit) (GF := Over NoNames RegF) (S := NSet.univ)
    (d := dec noNamesDec) (client_closed 0) es' σ' hsteps

end Knowledge.HigherOrder
end NoStepIndex

end

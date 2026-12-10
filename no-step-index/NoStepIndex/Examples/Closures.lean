import NoStepIndex.Program.HeapLang
import NoStepIndex.Tower.Heap
import NoStepIndex.Tower.Level
import NoStepIndex.Tower.InvFam

/-! # Closures (placeholder docstring) -/

noncomputable section

namespace NoStepIndex
namespace Closures
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation

/-! ## The setting -/

/-- The base algebra: the heap, and a registry of values for the tokens of functions. -/
abbrev FBase : Type := HeapCam Loc (Option Val) × RegCam Val

/-- The propositions: the tower at the rank type `I` over the heap and the registry, with the
application labels `U`. -/
abbrev FProp (I : Type) [Rank I] (U : Type → Type) : Type := IProp I FBase U

variable {I : Type} [Rank I] {U : Type → Type}

/-- A configuration of the weakest precondition: a mask, an expression, a postcondition. -/
abbrev Cfg (I : Type) [Rank I] (U : Type → Type) : Type :=
  NSet (IName I) × Exp × (Val → FProp I U)

/-- An interface of the programs of this file. -/
abbrev FIface (I : Type) [Rank I] (U : Type → Type) : Type :=
  Iface (FProp I U) (IName I) Exp Val

/-- The token of the function `fv` at the entry `x` of the table, in the registry `γ`: the pair
`(fv, x)` is registered. Persistent, of rank zero. -/
abbrev fnTok (γ : Nat) (fv x : Val) : FProp I U := tok γ hl_val((&fv, &x))

/-- The tokens of functions fit at every rank. -/
example (γ : Nat) (fv x : Val) : HasRank (fnTok (I := I) (U := U) γ fv x) Rank.zero :=
  inferInstance

/-! ## The call specification -/

section Spec

variable (r : I) (γ : Nat) (Pre : Val → Val → FProp I U) (Post : Val → Val → Val → FProp I U)

/-- The creation of a closure: the expression `rec f y := body`, at any mask, registers the
closure value `fv = rec f y := body` at an entry `x` of the table. The client gives the body's
weakest precondition, persistently, at every argument `a`, at the reduct of `fv a`, at the mask
`cut r`, from the token of `fv` itself and the precondition `Pre x a`; the call returns `fv` with
its token. -/
def fnCreate : CallSpec (FProp I U) (IName I) Exp Val where
  spec W _ e Q := iprop(∃ (f y : Binder) (body : Exp) (x : Val), ⌜e = Exp.rec_ f y body⌝ ∗
    □ (∀ a, fnTok γ (Val.rec_ f y body) x -∗ Pre x a -∗
      W (cut r, (body.subst f (Val.rec_ f y body)).subst y a, Post x a)) ∗
    (fnTok γ (Val.rec_ f y body) x -∗ Q (Val.rec_ f y body)))
  mono := by
    intro W W' h _ e Q
    exact exists_mono fun f => exists_mono fun y => exists_mono fun body => exists_mono fun x =>
      sep_mono_right (sep_mono_left (intuitionistically_mono (forall_mono fun a =>
        wand_mono_right (wand_mono_right (h _)))))
  wand := by
    intro W E e Q Q'
    iintro ⟨⟨%f, %y, %body, %x, %he, #HW, HQ⟩, HQQ⟩
    iexists f, y, body, x
    isplitr
    · ipureintro; exact he
    isplitr [HQ HQQ]
    · iexact HW
    · iintro Htok
      iapply HQQ
      iapply HQ $$ Htok
  not_value := by
    intro W E e Q
    iintro ⟨%f, %y, %body, %x, %he, -⟩
    ipureintro; rw [he]; rfl
  mask_mono := fun _ _ _ _ _ _ => .rfl

/-- The call of a registered function, for the registry key `k = (fv, x)`: the application
`fv a`, at a mask that contains `cut r`, from the precondition `Pre x a`, returning a value `v`
with `Post x a v`. First order: it takes no callback. -/
def fnCall (k : Val) : CallSpec (FProp I U) (IName I) Exp Val where
  spec _ E e Q := iprop(∃ fv x a : Val,
    ⌜k = hl_val((&fv, &x)) ∧ e = hl(v(&fv) v(&a)) ∧ NSet.Subset (cut r) E⌝ ∗
    Pre x a ∗ ∀ v, Post x a v -∗ Q v)
  mono := fun _ _ _ _ _ _ => .rfl
  wand := by
    intro W E e Q Q'
    iintro ⟨⟨%fv, %x, %a, %h, HP, HQ⟩, HQQ⟩
    iexists fv, x, a
    isplitr
    · ipureintro; exact h
    isplitl [HP]
    · iexact HP
    · iintro %v HPost
      iapply HQQ
      iapply HQ $$ HPost
  not_value := by
    intro W E e Q
    iintro ⟨%fv, %x, %a, %h, -⟩
    ipureintro; rw [h.2.1]; rfl
  mask_mono := by
    intro W E E' e Q hE
    exact exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
      sep_mono_left (pure_mono fun h => ⟨h.1, h.2.1, h.2.2.trans hE⟩)

/-- **The call specification of the table** `(Pre, Post)` with the registry `γ`, for clients over
the cut at `r`: creation (`fnCreate`) and the calls of the registered functions, a family over the
tokens (`CallSpec.family`, `fnCall`). No run-time handle occurs in it: it is static. -/
def fnCalls : CallSpec (FProp I U) (IName I) Exp Val :=
  fnCreate r γ Pre Post ∪ CallSpec.family (fun k => tok γ k) (fnCall r Pre Post)

/-- The interface of the table. -/
abbrev fnIface : FIface I U := (fnCalls r γ Pre Post).iface

variable {r γ Pre Post}

/-- The call specification of creation, unfolded. -/
theorem fnCreate_spec {W : Cfg I U → FProp I U} {E : NSet (IName I)} {e : Exp}
    {Q : Val → FProp I U} :
    (fnCreate r γ Pre Post).spec W E e Q = iprop(∃ (f y : Binder) (body : Exp) (x : Val),
      ⌜e = Exp.rec_ f y body⌝ ∗
      □ (∀ a, fnTok γ (Val.rec_ f y body) x -∗ Pre x a -∗
        W (cut r, (body.subst f (Val.rec_ f y body)).subst y a, Post x a)) ∗
      (fnTok γ (Val.rec_ f y body) x -∗ Q (Val.rec_ f y body))) :=
  rfl

/-- The call specification of a call, unfolded. -/
theorem fnCall_spec {k : Val} {W : Cfg I U → FProp I U} {E : NSet (IName I)} {e : Exp}
    {Q : Val → FProp I U} :
    (fnCall r Pre Post k).spec W E e Q = iprop(∃ fv x a : Val,
      ⌜k = hl_val((&fv, &x)) ∧ e = hl(v(&fv) v(&a)) ∧ NSet.Subset (cut r) E⌝ ∗
      Pre x a ∗ ∀ v, Post x a v -∗ Q v) :=
  rfl

/-- The call specification of the table, unfolded. -/
theorem fnCalls_spec {W : Cfg I U → FProp I U} {E : NSet (IName I)} {e : Exp}
    {Q : Val → FProp I U} :
    (fnCalls r γ Pre Post).spec W E e Q = iprop((fnCreate r γ Pre Post).spec W E e Q ∨
      ∃ k, tok γ k ∗ (fnCall r Pre Post k).spec W E e Q) :=
  rfl

/-- The calls of the table are first order: a family of first-order specifications. -/
instance fnCall_firstOrder (k : Val) : (fnCall r Pre Post k).FirstOrder :=
  ⟨fun _ _ _ _ _ => .rfl⟩

end Spec

/-! ## Fitting -/

section Fits

/-- The table `(Pre, Post)` fits at the rank `r`: every precondition and every postcondition
does. -/
class TableFits (r : I) (Pre : Val → Val → FProp I U) (Post : Val → Val → Val → FProp I U) :
    Prop where
  /-- The preconditions fit at `r`. -/
  fits_pre : ∀ x a, Fits r (Pre x a)
  /-- The postconditions fit at `r`. -/
  fits_post : ∀ x a v, Fits r (Post x a v)

variable {r b : I} {γ : Nat} {Pre : Val → Val → FProp I U} {Post : Val → Val → Val → FProp I U}

/-- A table that fits at `r` fits at every rank above `r`. -/
theorem TableFits.mono [h : TableFits r Pre Post] (hrb : r ≤ b) : TableFits b Pre Post :=
  ⟨fun x a => (h.fits_pre x a).mono hrb, fun x a v => (h.fits_post x a v).mono hrb⟩

/-- Creation preserves fitting at every rank `b` from `r` on: the body's weakest precondition is
at the mask `cut r`, below `b`, with a postcondition of the table. -/
theorem fnCreate_fitsAt_of_le [h : TableFits r Pre Post] (hrb : r ≤ b) :
    (fnCreate r γ Pre Post).FitsAt b := by
  refine ⟨fun X hX E e Q _ hQ => ?_⟩
  rw [fnCreate_spec]
  exact Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun x =>
    (fits_pure _ _).sep ((Fits.intuitionistically (Fits.forall fun a =>
      (fits_tok _ _ _).wand (((h.fits_pre x a).mono hrb).wand
        (hX _ ⟨cut_mono hrb, fun v => (h.fits_post x a v).mono hrb⟩)))).sep
      ((fits_tok _ _ _).wand (hQ _)))

/-- A call preserves fitting at every rank `b` from `r` on. -/
theorem fnCall_fitsAt_of_le [h : TableFits r Pre Post] (hrb : r ≤ b) (k : Val) :
    (fnCall r Pre Post k).FitsAt b := by
  refine ⟨fun X hX E e Q _ hQ => ?_⟩
  rw [fnCall_spec]
  exact Fits.exists fun _ => Fits.exists fun x => Fits.exists fun a => (fits_pure _ _).sep
    (((h.fits_pre x a).mono hrb).sep (Fits.forall fun v =>
      ((h.fits_post x a v).mono hrb).wand (hQ v)))

/-- The call specification of a table that fits at `r` preserves fitting at every rank `b` from
`r` on (the tokens have rank zero, `CallSpec.FitsAt.family_of_hasRank`). -/
theorem fnCalls_fitsAt_of_le [TableFits r Pre Post] (hrb : r ≤ b) :
    (fnCalls r γ Pre Post).FitsAt b := by
  haveI := fnCreate_fitsAt_of_le (γ := γ) (Pre := Pre) (Post := Post) hrb
  haveI := fnCall_fitsAt_of_le (Pre := Pre) (Post := Post) hrb
  unfold fnCalls
  infer_instance

/-- The call specification of a table that fits at `r` preserves fitting at `r`; so does its
interface, and every union of such interfaces, by instance search. -/
instance fnCalls_fitsAt [TableFits r Pre Post] : (fnCalls r γ Pre Post).FitsAt r :=
  fnCalls_fitsAt_of_le Rank.le_rfl

/-- The interface of a table that fits at `r` preserves fitting at `r`. -/
example [TableFits r Pre Post] : (fnIface r γ Pre Post).FitsAt r := inferInstance

end Fits

/-! ## The rules for clients -/

section Client

variable {r : I} {γ : Nat} {Pre : Val → Val → FProp I U} {Post : Val → Val → Val → FProp I U}
  {S : NSet (IName I)} {d : Label I FBase U → FProp I U} {J : FIface I U}
  [Iface.Sub (fnIface r γ Pre Post) J] {X : Cfg I U → FProp I U} {E : NSet (IName I)}
  {Φ : Val → FProp I U}

/-- **Creation**, at any coinduction hypothesis: against an ambient interface that contains the
interface of the table, at any mask, the closure expression `rec f y := body` registers its value
`fv` at the entry `x`, given the body's weakest precondition at every argument `a` (at the reduct
of `fv a`, at the mask `cut r`, from the token of `fv` and `Pre x a`), persistently; the body's
configuration may be in the coinduction hypothesis `X`. The value comes back with its token. -/
theorem pwp_fn_create_hyp {f y : Binder} {body : Exp} {x : Val} :
    iprop(□ (∀ a, fnTok γ (Val.rec_ f y body) x -∗ Pre x a -∗
        (X (cut r, (body.subst f (Val.rec_ f y body)).subst y a, Post x a) ∨
          pwp S d J X (cut r) ((body.subst f (Val.rec_ f y body)).subst y a) (Post x a))) ∗
      (fnTok γ (Val.rec_ f y body) x -∗ Φ (Val.rec_ f y body))) ⊢
      pwp S d J X E (Exp.rec_ f y body) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := fnCalls r γ Pre Post))
  rw [fnCalls_spec, fnCreate_spec]
  iintro ⟨#Hbody, HΦ⟩
  ileft
  iexists f, y, body, x
  isplitr
  · ipureintro; rfl
  isplitr [HΦ]
  · iexact Hbody
  · iexact HΦ

/-- **Creation**: against an ambient interface that contains the interface of the table, at any
mask and any coinduction hypothesis, the closure expression `rec f y := body` registers its value
`fv` at the entry `x`, given the body's weakest precondition at every argument `a` (at the reduct
of `fv a`, at the mask `cut r`, from the token of `fv` and `Pre x a`), persistently. The value
comes back with its token. A recursive call of `fv` in the body is a call of the table, through
the token. -/
theorem pwp_fn_create {f y : Binder} {body : Exp} {x : Val} :
    iprop(□ (∀ a, fnTok γ (Val.rec_ f y body) x -∗ Pre x a -∗
        pwp S d J ⊥ (cut r) ((body.subst f (Val.rec_ f y body)).subst y a) (Post x a)) ∗
      (fnTok γ (Val.rec_ f y body) x -∗ Φ (Val.rec_ f y body))) ⊢
      pwp S d J X E (Exp.rec_ f y body) Φ := by
  refine Entails.trans ?_ (pwp_fn_create_hyp (r := r) (γ := γ) (Pre := Pre) (Post := Post) (x := x))
  iintro ⟨#Hbody, HΦ⟩
  isplitr [HΦ]
  · iintro !> %a Htok HP
    iright
    iapply pwp_of_bot
    iapply Hbody $$ Htok HP
  · iexact HΦ

/-- **The call** of a registered function: against an ambient interface that contains the
interface of the table, at a mask that contains `cut r` and any coinduction hypothesis, the
application `fv a`, from the token of `fv` at the entry `x` and the precondition `Pre x a`,
returns a value `v` with `Post x a v`. -/
theorem pwp_fn_call {fv x a : Val} (hE : NSet.Subset (cut r) E) :
    iprop(fnTok γ fv x ∗ Pre x a ∗ (∀ v, Post x a v -∗ Φ v)) ⊢
      pwp S d J X E hl(v(&fv) v(&a)) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := fnCalls r γ Pre Post))
  simp only [fnCalls_spec, fnCall_spec]
  iintro ⟨#Htok, HP, HΦ⟩
  iright
  iexists hl_val((&fv, &x))
  isplitr
  · iexact Htok
  iexists fv, x, a
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hE⟩
  isplitl [HP]
  · iexact HP
  · iexact HΦ

end Client

/-! ## The master invariant -/

section Master

variable [InvGS I FBase U] (r : I) (γ : Nat) (Pre : Val → Val → FProp I U)
  (Post : Val → Val → Val → FProp I U) (J : FIface I U)

/-- The body of the registry key `k` against the ambient interface `J`: `k` is a closure
`fv = rec f y := body` with an entry `x`, and the body's judgment at the level `r`, at every
argument `a`, at the reduct of `fv a`, from the token of `k` and `Pre x a`, persistently. -/
def fnBody (k : Val) : FProp I U :=
  iprop(∃ (f y : Binder) (body : Exp) (x : Val), ⌜k = hl_val((&(Val.rec_ f y body), &x))⌝ ∗
    □ (∀ a, tok γ k -∗ Pre x a -∗
      pwpAt r J ⊥ (cut r) ((body.subst f (Val.rec_ f y body)).subst y a) (Post x a)))

variable {r γ Pre Post J}

/-- The body of a registry key, unfolded. -/
theorem fnBody_eq {k : Val} :
    fnBody r γ Pre Post J k = iprop(∃ (f y : Binder) (body : Exp) (x : Val),
      ⌜k = hl_val((&(Val.rec_ f y body), &x))⌝ ∗
      □ (∀ a, tok γ k -∗ Pre x a -∗
        pwpAt r J ⊥ (cut r) ((body.subst f (Val.rec_ f y body)).subst y a) (Post x a))) :=
  rfl

/-- The body of a registry key is persistent. -/
instance fnBody_persistent (k : Val) : Persistent (fnBody r γ Pre Post J k) := by
  rw [fnBody_eq]; infer_instance

/-- **The stored judgment fits.** The body of a registry key fits at the level `r`, for an
ambient interface that preserves fitting at `r` and a table that fits at `r`: the judgment
`pwpAt r J ⊥ (cut r) …` fits at `r` (`fits_pwpAt`), the token has rank zero. -/
theorem fits_fnBody [J.FitsAt r] [h : TableFits r Pre Post] (k : Val) :
    Fits r (fnBody r γ Pre Post J k) := by
  rw [fnBody_eq]
  exact Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun x =>
    (fits_pure _ _).sep (Fits.intuitionistically (Fits.forall fun a =>
      (fits_tok _ _ _).wand ((h.fits_pre x a).wand
        (fits_pwpAt (fun σ => fits_heapInterp r (heapOf σ)) (fun _ => fits_true r)
          (NSet.Subset.refl _) (fun v => h.fits_post x a v)))))

/-- The rank of the body of a registry key is `r`. -/
instance hasRank_fnBody [J.FitsAt r] [TableFits r Pre Post] (k : Val) :
    HasRank (fnBody r γ Pre Post J k) r :=
  ⟨fits_fnBody k⟩

/-- **The master invariant** of the table, against the ambient interface `J`: the invariant
family (`invFam`) of the bodies of all the registered keys, in the namespace `M`, at the rank `r`.
Persistent, of rank `Rank.succ r`. -/
def fnFam (r : I) (M : Name → Prop) (γ : Nat) (Pre : Val → Val → FProp I U)
    (Post : Val → Val → Val → FProp I U) (J : FIface I U) [J.FitsAt r] [TableFits r Pre Post] :
    FProp I U :=
  invFam M γ (fnBody r γ Pre Post J)

variable {M : Name → Prop}

/-- The master invariant, unfolded. -/
theorem fnFam_eq [J.FitsAt r] [TableFits r Pre Post] :
    fnFam r M γ Pre Post J = invFam M γ (fnBody r γ Pre Post J) :=
  rfl

/-- The master invariant is persistent. -/
instance fnFam_persistent [J.FitsAt r] [TableFits r Pre Post] :
    Persistent (fnFam r M γ Pre Post J) := by
  rw [fnFam_eq]; infer_instance

/-- The master invariant has the rank `Rank.succ r`. -/
instance hasRank_fnFam [J.FitsAt r] [TableFits r Pre Post] :
    HasRank (fnFam r M γ Pre Post J) (Rank.succ r) := by
  rw [fnFam_eq]; infer_instance

end Master

/-! ## The implementation -/

section Impl

variable [InvGS I FBase U] {r : I} {γ : Nat} {Pre : Val → Val → FProp I U}
  {Post : Val → Val → Val → FProp I U} {M : Name → Prop} {J J' : FIface I U}

/-- **The call of one registered key**, implemented by its token and its body, with any names:
the body is applied to the token and the precondition, the β-step of `fv a` is taken for real
(into the linked family, `pwp_pure_step_coind`), and the body's judgment for the reduct, raised
to the mask of the call (`pwp_mask_mono`) and with the postcondition of the call (`pwp_wand`), is
handed to the linked family (`linked_intro`). -/
theorem fnCall_implements [J.Composable] {T₀ : NSet (IName I)} (k : Val) :
    (fnCall r Pre Post k).Implements (cut r) (dec InvGS.interp) J T₀
      iprop(tok γ k ∗ fnBody r γ Pre Post J k) J' := by
  intro T R hR hT hRR E e Q hE
  have hRk : R ⊢ iprop(R ∗ (tok γ k ∗ fnBody r γ Pre Post J k)) := persistent_entails_left hRR
  rw [fnCall_spec]
  refine (sep_mono_left hRk).trans ?_
  rw [fnBody_eq]
  iintro ⟨⟨#HR, #Htok, ⟨%f, %y, %body, %x', %hk, #Hwp⟩⟩, ⟨%fv, %x, %a, %h, HP, HQ⟩⟩
  obtain ⟨rfl, rfl, hrE⟩ := h
  obtain ⟨rfl, rfl⟩ := Val.pair.inj hk
  iapply pwp_pure_step_coind (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
  iapply linked_intro hE
  isplitr
  · iexact HR
  · iapply pwp_mask_mono hrE
    iapply pwp_wand
    isplitl [HP]
    · iapply Hwp $$ Htok HP
    · iexact HQ

/-- **Creation, implemented** by the master invariant: the step of `rec f y := body` to its
value is taken for real, and the body handed over by the client, at the level `r`, is registered
in the master invariant (`invFam_register`), which gives the token returned to the client. -/
theorem fnCreate_implements [J.FitsAt r] [TableFits r Pre Post] :
    (fnCreate r γ Pre Post).ImplementsAt r J M (fnFam r M γ Pre Post J) J' := by
  intro T R hR hT hRR E e Q hE
  have hNS : NSet.Subset (nspace r M) (NSet.union (cut r) T) :=
    hT.trans (NSet.subset_union_right _ _)
  have hNE : NSet.Subset (nspace r M) E := hT.trans hE
  have hRF : R ⊢ iprop(R ∗ fnFam r M γ Pre Post J) := persistent_entails_left hRR
  rw [fnCreate_spec]
  refine (sep_mono_left hRF).trans ?_
  rw [fnFam_eq]
  iintro ⟨⟨-, #Hfam⟩, ⟨%f, %y, %body, %x, %he, #Hbody, HQ⟩⟩
  subst he
  hl_pure_step
  imod invFam_register (D := InvGS.interp) hNS hNE hl_val((&(Val.rec_ f y body), &x))
    $$ [Hfam Hbody] with #Htok
  · isplitr
    · iexact Hfam
    · rw [fnBody_eq]
      iexists f, y, body, x
      isplitr
      · ipureintro; rfl
      · iexact Hbody
  iapply pwp_value
  iapply HQ $$ Htok

/-- The lookup of the master invariant: with the token of a key `k`, the master invariant gives
the token and the body of `k` (`invFam_lookup`), at every mask that contains its names. -/
theorem fnFam_lookup [J.FitsAt r] [TableFits r Pre Post] {T E : NSet (IName I)}
    (hT : NSet.Subset (nspace r M) T) (hE : NSet.Subset T E) (k : Val) :
    iprop(fnFam r M γ Pre Post J ∗ tok γ k) ⊢ fupd (NSet.union (cut r) T) (dec InvGS.interp) E E
      iprop(tok γ k ∗ fnBody r γ Pre Post J k) := by
  rw [fnFam_eq]
  iintro ⟨#Hfam, #Htok⟩
  imod invFam_lookup (D := InvGS.interp) (γ := γ) (P := fnBody r γ Pre Post J) (h := k)
    (hT.trans (NSet.subset_union_right _ _)) (hT.trans hE) $$ [Hfam Htok] with #Hb
  · isplitl
    · iexact Hfam
    · iexact Htok
  imodintro
  isplitl
  · iexact Htok
  · iexact Hb

/-- **The implementation of the table, stated once.** For every composable ambient interface `J`
that preserves fitting at `r`, every table that fits at `r` and every residual interface `J'`,
the master invariant implements the calls of the table made by clients at the level `r` against
`J`, with the names `nspace r M`, in every larger linking context. Creation is
`fnCreate_implements`; the calls are a family over the tokens (`CallSpec.Implements.family`),
each implemented by its token and its body (`fnCall_implements`), which the master invariant
gives (`fnFam_lookup`); the two share the names and the handle (`Implements.union_shared`). -/
theorem fn_implements [J.Composable] [J.FitsAt r] [TableFits r Pre Post] :
    (fnCalls r γ Pre Post).ImplementsAt r J M (fnFam r M γ Pre Post J) J' :=
  CallSpec.Implements.union_shared fnCreate_implements
    (CallSpec.Implements.family (Rh := fun k => iprop(tok γ k ∗ fnBody r γ Pre Post J k))
      (fun k => fnCall_implements k) fun k _ _ hT hE => fnFam_lookup hT hE k)

end Impl

/-! ## Linking -/

section Link

variable [InvGS I FBase U] {r b : I} {γ : Nat} {Pre : Val → Val → FProp I U}
  {Post : Val → Val → Val → FProp I U} {M : Name → Prop} {X : Cfg I U → FProp I U}
  {e : Exp} {Φ : Val → FProp I U}

/-- **Linking the table.** A client at the level `r` against the interface of the table, with
the master invariant whose bodies are against that interface, is a closed program at every level
`b` above `r`: `CallSpec.pwpAt_link` with `fn_implements`. -/
theorem fn_link [TableFits r Pre Post] (h : r < b) :
    fnFam r M γ Pre Post (fnIface r γ Pre Post) ∗ pwpAt r (fnIface r γ Pre Post) ⊥ (cut r) e Φ ⊢
      pwpAt b ∅ X (cut b) e Φ :=
  CallSpec.pwpAt_link h fn_implements (union_cut_nspace_subset_cut h)

/-- **Linking the table, from an empty registry.** The authority of the empty registry `γ` and a
client at the level `r` against the interface of the table give a closed program at every level
`b` above `r`: the master invariant is allocated first (`invFam_alloc_level`), for a namespace `M`
with infinitely many names. -/
theorem fn_link_alloc [TableFits r Pre Post] (h : r < b)
    (hM : ∀ l : List Name, ∃ i, i ∉ l ∧ M i) :
    iprop(tokAuth γ ([] : List Val) ∗ pwpAt r (fnIface r γ Pre Post) ⊥ (cut r) e Φ) ⊢
      pwpAt b ∅ ⊥ (cut b) e Φ := by
  iintro ⟨Hauth, Hwp⟩
  imod invFam_alloc_level (P := fnBody r γ Pre Post (fnIface r γ Pre Post)) h hM $$ Hauth
    with #Hfam
  iapply fn_link (M := M) (γ := γ) (Pre := Pre) (Post := Post) h
  isplitr
  · rw [fnFam_eq (r := r) (M := M) (γ := γ) (Pre := Pre) (Post := Post)]
    iexact Hfam
  · iexact Hwp

end Link

end Closures
end NoStepIndex

end

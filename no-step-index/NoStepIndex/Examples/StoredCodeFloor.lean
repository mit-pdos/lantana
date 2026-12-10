import NoStepIndex.Examples.TaskQueueClient
import NoStepIndex.Tower.Floor

/-! # Stored code as floors -/

noncomputable section

namespace NoStepIndex
namespace StoredCodeFloor
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QBase QProp Cfg QIface NoLabels noLabelDec)

variable {I : Type} [Rank I] {U : Type → Type}

/-! ## A. Function specifications as propositions -/

section Fun

variable [InvGS I QBase U]

/-- The specification of the function value `f` with the precondition `Pre` and the
postcondition `Post`. -/
abbrev isFun (r b : I) (J : QIface I U) (f : Val) (Pre : Val → QProp I U)
    (Post : Val → Val → QProp I U) : QProp I U :=
  floor r iprop(□ ∀ a, Pre a -∗ pwpAt b J ⊥ (cut b) hl(v(&f) v(&a)) (Post a))

variable {r r' b : I} {J : QIface I U} {f : Val} {Pre Pre' : Val → QProp I U}
  {Post Post' : Val → Val → QProp I U}

example : Persistent (isFun r b J f Pre Post) := inferInstance
example : HasRank (isFun r b J f Pre Post) r := inferInstance

theorem isFun_le (h : r ≤ r') : isFun r b J f Pre Post ⊢ isFun r' b J f Pre Post := floor_le h

theorem isFun_call [J.Composable] {X : Cfg I U → QProp I U} {a : Val} {Φ : Val → QProp I U} :
    isFun r b J f Pre Post ∗ Pre a ∗ (∀ v, Post a v -∗ Φ v) ⊢
      pwpAt b J X (cut b) hl(v(&f) v(&a)) Φ := by
  iintro ⟨#Hf, HP, HΦ⟩
  iapply pwp_wand
  isplitl [HP]
  · iapply Hf
    iexact HP
  · iexact HΦ

theorem isFun_call_post [J.Composable] {X : Cfg I U → QProp I U} {a : Val} :
    isFun r b J f Pre Post ∗ Pre a ⊢ pwpAt b J X (cut b) hl(v(&f) v(&a)) (Post a) := by
  iintro ⟨#Hf, HP⟩
  iapply isFun_call
  isplitr
  · iexact Hf
  isplitl [HP]
  · iexact HP
  · iintro %v H
    iexact H

theorem isFun_weaken [J.Composable] (hPre : ∀ a, Pre' a ⊢ Pre a)
    (hPost : ∀ a v, Post a v ⊢ Post' a v) :
    isFun r b J f Pre Post ⊢ isFun r b J f Pre' Post' := by
  iintro #Hf
  imodintro
  iintro !> %a HP
  iapply isFun_call
  isplitr
  · iexact Hf
  isplitl [HP]
  · iapply hPre
    iexact HP
  · iintro %v H
    iapply hPost
    iexact H

theorem isFun_weaken_floor [J.Composable] :
    isFun r b J f Pre Post ∗ floor r iprop(□ ∀ a, Pre' a -∗ Pre a) ∗
        floor r iprop(□ ∀ a v, Post a v -∗ Post' a v) ⊢
      isFun r b J f Pre' Post' := by
  iintro ⟨#Hf, #HPre, #HPost⟩
  imodintro
  iintro !> %a HP
  iapply isFun_call
  isplitr
  · iexact Hf
  isplitl [HP]
  · iapply HPre
    iexact HP
  · iintro %v H
    iapply HPost
    iexact H

theorem isFun_intro {Γ : QProp I U} [Persistent Γ] (hΓ : Fits r Γ)
    (h : ∀ a, Γ ∗ Pre a ⊢ pwpAt b J ⊥ (cut b) hl(v(&f) v(&a)) (Post a)) :
    Γ ⊢ isFun r b J f Pre Post := by
  refine floor_intro hΓ ?_
  iintro #HΓ !> %a HP
  iapply h
  isplitr
  · iexact HΓ
  · iexact HP

variable (b f Pre Post) in
abbrev funHyp (Γ : QProp I U) : Cfg I U → QProp I U := fun c =>
  iprop(∃ a : Val, ⌜c = (cut b, hl(v(&f) v(&a)), Post a)⌝ ∗ Γ ∗ Pre a)

theorem isFun_intro_coind {Γ : QProp I U} [Persistent Γ] (hΓ : Fits r Γ)
    (h : ∀ a, Γ ∗ Pre a ⊢
      pwpAt b J (funHyp b f Pre Post Γ) (cut b) hl(v(&f) v(&a)) (Post a)) :
    Γ ⊢ isFun r b J f Pre Post := by
  refine isFun_intro hΓ fun a => ?_
  iintro ⟨#HΓ, HP⟩
  iapply pwp_pcoind (X := funHyp b f Pre Post Γ)
  · rintro ⟨E, e, Φ⟩
    iintro ⟨%a', %hc, #HΓ', HP'⟩
    cases hc
    iapply h
    isplitr
    · iexact HΓ'
    · iexact HP'
  iexists a
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact HΓ
  · iexact HP

end Fun

/-! ### Higher-order functions -/

def twiceV : Val := hl_val(λ f x, f (f x))

section Twice

variable [InvGS I QBase U] {r b : I} {J : QIface I U} [J.Composable] {f : Val}
  {P : Val → QProp I U} {Q : Val → Val → QProp I U}

theorem twice_spec (hQP : ∀ a v, Q a v ⊢ P v) {X : Cfg I U → QProp I U} {E : NSet (IName I)} :
    isFun r b J f P Q ⊢ pwpAt b J X E hl(v(&twiceV) v(&f))
      (fun g => isFun r b J g P (fun _ w => iprop(∃ v, Q v w))) := by
  iintro #Hf
  hl_rec
  hl_pures
  hl_value
  imodintro
  iintro !> %a HP
  hl_pures
  hl_bind
  iapply isFun_call
  isplitr
  · iexact Hf
  isplitl [HP]
  · iexact HP
  iintro %v HQ
  iapply isFun_call
  isplitr
  · iexact Hf
  isplitl [HQ]
  · iapply hQP
    iexact HQ
  iintro %w HQ
  iexists v
  iexact HQ

end Twice

def repeatV : Val := hl_val(λ g, rec loop n := if n ≤ #0 then #() else (g #(); loop (n - #1)))

abbrev repeatClo (g : Val) : Val :=
  hl_val(rec loop n := if n ≤ #0 then #() else (v(&g) #(); loop (n - #1)))

section Repeat

variable [InvGS I QBase U] {r b : I} {J : QIface I U} [J.Composable] {g : Val}
  {R : QProp I U}

variable (R) in
abbrev intPre : Val → QProp I U := fun a => iprop(⌜∃ k : Int, a = hl_val(#k)⌝ ∗ R)

theorem repeatClo_spec :
    isFun r b J g (fun _ => R) (fun _ _ => R) ⊢
      isFun r b J (repeatClo g) (intPre R) (fun _ _ => R) := by
  refine isFun_intro_coind fits_floor fun a => ?_
  iintro ⟨#Hg, ⟨%hk, HR⟩⟩
  obtain ⟨k, rfl⟩ := hk
  hl_rec
  hl_pures
  by_cases hk : k ≤ 0
  · isimp only [decide_eq_true hk]
    hl_pures
    hl_value
    iexact HR
  · isimp only [decide_eq_false hk]
    hl_pures
    hl_bind
    iapply isFun_call
    isplitr
    · iexact Hg
    isplitl [HR]
    · iexact HR
    iintro %v HR
    hl_pure
    hl_pure
    iapply pwp_pure_reshape_coind rfl
    iexists Val.lit (.int (k - 1))
    isplitr
    · ipureintro
      rw [HeapLangSimp.getD_eval_int]
      rfl
    isplitr
    · iexact Hg
    isplitr
    · ipureintro; exact ⟨k - 1, rfl⟩
    · iexact HR

theorem repeat_spec {X : Cfg I U → QProp I U} {E : NSet (IName I)} :
    isFun r b J g (fun _ => R) (fun _ _ => R) ⊢ pwpAt b J X E hl(v(&repeatV) v(&g))
      (fun h => isFun r b J h (intPre R) (fun _ _ => R)) := by
  iintro #Hg
  hl_rec
  hl_pures
  hl_value
  iapply repeatClo_spec
  iexact Hg

end Repeat

/-! ### Closures that capture a location -/

def mkCounterV : Val := hl_val(λ _, let c := ref(#0); λ _, c ← !c + #1)

abbrev counterState (c : Loc) : QProp I U := iprop(∃ n : Int, c ↦ hl_val(#n))

section Counter

variable [InvGS I QBase U] {r b : I} {J : QIface I U} [J.Composable]

theorem mkCounter_spec {X : Cfg I U → QProp I U} {E : NSet (IName I)} :
    ⊢ pwpAt b J X E hl(v(&mkCounterV) #())
      (fun g => iprop(∃ c : Loc, c ↦ hl_val(#0) ∗
        isFun r b J g (fun _ => counterState c) (fun _ _ => counterState c))) := by
  hl_rec
  hl_bind
  iapply pwp_alloc
  iintro %c Hc
  hl_pures
  hl_value
  iexists c
  isplitl [Hc]
  · iexact Hc
  imodintro
  iintro !> %a ⟨%n, Hc⟩
  hl_pures
  hl_bind
  iapply pwp_load $$ Hc
  iintro Hc
  hl_pures
  iapply pwp_store $$ Hc
  iintro Hc
  iexists n + 1
  iexact Hc

theorem mkCounterInv_spec [RankLe (Rank.succ Rank.zero) r] (hzb : Rank.zero < b)
    {N : Name → Prop} (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    {X : Cfg I U → QProp I U} {E : NSet (IName I)} :
    ⊢ pwpAt b J X E hl(v(&mkCounterV) #())
      (fun g => isFun r b J g (fun _ => iprop(True)) (fun _ _ => iprop(True))) := by
  hl_rec
  hl_bind
  iapply pwp_alloc
  iintro %c Hc
  imod invP_alloc_level (E := E) (P := counterState c) (N := N) hzb hN $$ [Hc] with #Hinv
  · iexists 0
    iexact Hc
  hl_pures
  hl_value
  imodintro
  iintro !> %a -
  hl_pures
  hl_bind
  imod invP_acc_level hzb (nspace_subset_cut hzb) $$ Hinv with ⟨⟨%n, Hc⟩, Hclose⟩
  iapply pwp_load $$ Hc
  iintro Hc
  imod Hclose $$ [Hc]
  · iexists n
    iexact Hc
  imodintro
  hl_pures
  imod invP_acc_level hzb (nspace_subset_cut hzb) $$ Hinv with ⟨⟨%m, Hc⟩, Hclose⟩
  iapply pwp_store $$ Hc
  iintro Hc
  imod Hclose $$ [Hc]
  · iexists n + 1
    iexact Hc
  imodintro
  itrivial

end Counter

/-! ### A closure stored in a cell -/

def setV : Val := hl_val(λ l g, l ← g)

def callV : Val := hl_val(λ l a, (!l) a)

section Cell

variable [InvGS I QBase U] (r b : I) (J : QIface I U) (Pre : Val → QProp I U)
  (Post : Val → Val → QProp I U)

abbrev cellBody (l : Loc) : QProp I U := iprop(∃ f : Val, l ↦ f ∗ isFun r b J f Pre Post)

example (l : Loc) : HasRank (cellBody r b J Pre Post l) r := inferInstance

abbrev isCell (N : Name → Prop) (l : Loc) : QProp I U := invP N (cellBody r b J Pre Post l)

example (N : Name → Prop) (l : Loc) : HasRank (isCell r b J Pre Post N l) (Rank.succ r) :=
  inferInstance

variable {r b J Pre Post} [J.Composable] {N : Name → Prop} {l : Loc}

omit [J.Composable] in
theorem set_spec (hrb : r < b) {X : Cfg I U → QProp I U} {E : NSet (IName I)}
    (hE : NSet.Subset (nspace r N) E) {g : Val} :
    isCell r b J Pre Post N l ∗ isFun r b J g Pre Post ⊢
      pwpAt b J X E hl(v(&setV) #l v(&g)) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iintro ⟨#Hinv, #Hg⟩
  hl_rec
  hl_pures
  imod invP_acc_level hrb hE $$ Hinv with ⟨⟨%f, Hl, -⟩, Hclose⟩
  iapply pwp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists g
    isplitl [Hl]
    · iexact Hl
    · iexact Hg
  imodintro
  ipureintro; rfl

theorem call_spec (hrb : r < b) {X : Cfg I U → QProp I U} {a : Val} :
    isCell r b J Pre Post N l ∗ Pre a ⊢
      pwpAt b J X (cut b) hl(v(&callV) #l v(&a)) (Post a) := by
  iintro ⟨#Hinv, HP⟩
  hl_rec
  hl_pures
  hl_bind
  imod invP_acc_level hrb (nspace_subset_cut hrb) $$ Hinv with ⟨⟨%f, Hl, #Hf⟩, Hclose⟩
  iapply pwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists f
    isplitl [Hl]
    · iexact Hl
    · iexact Hf
  imodintro
  iapply isFun_call_post
  isplitr
  · iexact Hf
  · iexact HP

end Cell

/-! ### The main program of part A -/

def mainAV : Val := hl_val(λ _,
  let g1 := v(&mkCounterV) #();
  let l := ref(g1);
  fork(v(&callV) l #());
  let g2 := v(&mkCounterV) #();
  v(&setV) l g2;
  v(&callV) l #())

abbrev truePre : Val → QProp I U := fun _ => iprop(True)

abbrev truePost : Val → Val → QProp I U := fun _ _ => iprop(True)

section MainA

variable [InvGS I QBase U] {r b : I} {J : QIface I U} [J.Composable]

theorem mainA_spec [RankLe (Rank.succ Rank.zero) r] (hrb : r < b)
    {N Nc : Name → Prop} (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNc : ∀ l : List Name, ∃ i, i ∉ l ∧ Nc i) :
    ⊢ pwpAt b J ⊥ (cut b) hl(v(&mainAV) #()) (fun _ => iprop(True)) := by
  have hzb : Rank.zero < b := Rank.lt_of_le_of_lt (Rank.zero_le r) hrb
  hl_rec
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply mkCounterInv_spec (r := r) hzb hNc
  iintro %g1 #Hg1
  hl_pures
  hl_bind
  iapply pwp_alloc
  iintro %l Hl
  hl_pures
  imod invP_alloc_level (E := cut b) (P := cellBody r b J truePre truePost l) (N := N) hrb hN
    $$ [Hl] with #Hcell
  · iexists g1
    isplitl [Hl]
    · iexact Hl
    · iexact Hg1
  hl_bind
  iapply pwp_fork
  · iapply call_spec (Pre := truePre) (Post := truePost) (a := hl_val(#())) hrb
    isplitr
    · iexact Hcell
    · itrivial
  hl_pures
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply mkCounterInv_spec (r := r) hzb hNc
  iintro %g2 #Hg2
  hl_pures
  iapply pwp_seq
  iapply pwp_wand
  isplitl []
  · iapply set_spec hrb (nspace_subset_cut hrb)
    isplitr
    · iexact Hcell
    · iexact Hg2
  iintro %v %hv
  hl_pures
  iapply call_spec (Pre := truePre) (Post := truePost) (a := hl_val(#())) hrb
  isplitr
  · iexact Hcell
  · itrivial

end MainA

theorem mainA_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainAV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  letI : InvGS Nat QBase NoLabels := ⟨noLabelDec⟩
  have hx : ✓ ((HeapCam.auth (heapOf default), unit) : QBase) :=
    ⟨HeapCam.auth_valid _, unit_valid⟩
  refine (pwpAt_adequacy (U := NoLabels) (b := 2) (φ := fun _ => True) hx .rfl ?_
    es' σ' hsteps).1
  iapply mainA_spec (r := 1) (J := ∅) (N := fun _ => True) (Nc := fun _ => True)
    Nat.one_lt_two exists_not_mem exists_not_mem

end StoredCodeFloor
end NoStepIndex

end

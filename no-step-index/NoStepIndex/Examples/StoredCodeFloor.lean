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

/-! ### The boundary -/

section Boundary

variable {N : Name → Prop} {P : QProp I U} {r : I} [HasRank P r]

theorem invP_entails_tag :
    invP N P ⊢ ∃ (k : IName I) (c : Label I QBase U), ⌜k.1 = r⌝ ∧ Registry.tag k c := by
  iintro Hinv
  icases invP_nspace.1 $$ Hinv with ⟨%i, -, #Ht⟩
  iexists (r, i), _
  isplit
  · ipureintro; rfl
  · iexact Ht

theorem floor_invP : floor r (invP N P) ⊢ iprop(False) := fun w hw => by
  obtain ⟨-, hP⟩ := floor_holds_sect.mp hw
  obtain ⟨k, hk⟩ := Pred.exists_holds.mp (invP_entails_tag _ hP)
  obtain ⟨⟨s, x⟩, hc⟩ := Pred.exists_holds.mp hk
  obtain ⟨hkr, ht⟩ := Pred.and_holds.mp hc
  obtain ⟨hkr, -⟩ := Pred.pure_holds.mp hkr
  subst hkr
  obtain ⟨he, ho⟩ := Pred.and_holds.mp ht
  obtain ⟨e, -⟩ := Pred.pure_holds.mp he
  change s = k.1 at e
  subst e
  have h := (World.ord_iff.mp (Pred.ownM_holds.mp ho).2).2 k.1 k.2
  rw [World.cell_apply_self, sect_eq_glue, glue_snd_of_not_lt _ _ (Rank.lt_irrefl k.1)] at h
  exact (Cell.not_tag_ord_unit x h).elim

theorem not_fits_invP (hN : ∃ i, N i) : ¬Fits r (invP N P) := fun hF => by
  obtain ⟨i, hi⟩ := hN
  have h := floor_invP (N := N) (P := P)
  rw [floor_of_fits hF] at h
  exact Pred.false_holds (h _ (invP_holds_cell hi))

end Boundary

def mkCallerV : Val := hl_val(λ l, λ a, v(&callV) l a)

section CellBoundary

variable [InvGS I QBase U] {r b : I} {J : QIface I U} {Pre : Val → QProp I U}
  {Post : Val → Val → QProp I U} {N : Name → Prop} {l : Loc}

theorem floor_isCell : floor r (isCell r b J Pre Post N l) ⊢ iprop(False) := floor_invP

theorem not_fits_isCell (hN : ∃ i, N i) : ¬Fits r (isCell r b J Pre Post N l) :=
  not_fits_invP hN

example : True := by
  fail_if_success have : FitsBelow r (isCell r b J Pre Post N l) := inferInstance
  trivial

example : FitsBelow (Rank.succ r) (isCell r b J Pre Post N l) := inferInstance

theorem mkCaller_spec [J.Composable] (hrb : r < b) {X : Cfg I U → QProp I U}
    {E : NSet (IName I)} :
    isCell r b J Pre Post N l ⊢ pwpAt b J X E hl(v(&mkCallerV) #l)
      (fun g => isFun (Rank.succ r) b J g Pre Post) := by
  iintro #Hcell
  hl_rec
  hl_pures
  hl_value
  -- at the rank `r` of the cell the introduction fails: the handle has the rank `Rank.succ r`
  fail_if_success (iapply isFun_le (Rank.le_succ r); imodintro)
  imodintro
  iintro !> %a HP
  hl_pures
  iapply call_spec hrb
  isplitr
  · iexact Hcell
  · iexact HP

end CellBoundary

/-! ## B. A one-shot handoff -/

def sendV : Val := hl_val(λ s p, s ← injr(p))

def recvV : Val := hl_val(rec loop s :=
  match xchg(s, injl(#())) with
  | injl(_) => loop s
  | injr(p) => (fst(p)) (snd(p)))

section Slot

variable [InvGS I QBase U] (r b : I) (J : QIface I U)

abbrev isTask (f a : Val) (Post : Val → QProp I U) : QProp I U :=
  floor r (pwpAt b J ⊥ (cut b) hl(v(&f) v(&a)) Post)

abbrev slotBody (Post : Val → QProp I U) (s : Loc) : QProp I U :=
  iprop(s ↦ hl_val(injl(#())) ∨ ∃ f a : Val, s ↦ hl_val(injr((&f, &a))) ∗ isTask r b J f a Post)

example (Post : Val → QProp I U) (s : Loc) : HasRank (slotBody r b J Post s) r := inferInstance

abbrev isSlot (N : Name → Prop) (Post : Val → QProp I U) (s : Loc) : QProp I U :=
  invP N (slotBody r b J Post s)

variable {r b J} {N : Name → Prop} {Post : Val → QProp I U} {s : Loc}

theorem send_spec (hrb : r < b) {X : Cfg I U → QProp I U} {E : NSet (IName I)}
    (hE : NSet.Subset (nspace r N) E) {f a : Val} {Φ : Val → QProp I U} :
    isSlot r b J N Post s ∗ isTask r b J f a Post ∗ Φ hl_val(#()) ⊢
      pwpAt b J X E hl(v(&sendV) #s v((&f, &a))) Φ := by
  iintro ⟨#Hslot, Ht, HΦ⟩
  hl_rec
  hl_pures
  imod invP_acc_level hrb hE $$ Hslot with ⟨(Hs | ⟨%f', %a', Hs, -⟩), Hclose⟩ <;>
  · iapply pwp_store $$ Hs
    iintro Hs
    imod Hclose $$ [Hs Ht]
    · iright
      iexists f, a
      isplitl [Hs]
      · iexact Hs
      · iexact Ht
    imodintro
    iexact HΦ

variable (r b J N Post s) in
abbrev recvHyp : Cfg I U → QProp I U := fun c =>
  iprop(⌜c = (cut b, hl(v(&recvV) #s), Post)⌝ ∗ isSlot r b J N Post s)

theorem recvHyp_pwp [J.Composable] (hrb : r < b) (c : Cfg I U) :
    recvHyp r b J N Post s c ⊢ pwpAt b J (recvHyp r b J N Post s) c.1 c.2.1 c.2.2 := by
  iintro ⟨%hc, #Hslot⟩
  subst hc
  hl_rec
  hl_pures
  hl_bind
  imod invP_acc_level hrb (nspace_subset_cut hrb) $$ Hslot
    with ⟨(Hs | ⟨%f, %a, Hs, Ht⟩), Hclose⟩
  · iapply pwp_xchg $$ Hs
    iintro Hs
    imod Hclose $$ [Hs]
    · ileft
      iexact Hs
    imodintro
    hl_pure
    hl_pure
    iapply pwp_pure_reshape_coind trivial
    isplitr
    · ipureintro; rfl
    · iexact Hslot
  · iapply pwp_xchg $$ Hs
    iintro Hs
    imod Hclose $$ [Hs]
    · ileft
      iexact Hs
    imodintro
    hl_pures
    iapply pwp_wand
    isplitl [Ht]
    · iexact Ht
    · iintro %v H
      iexact H

theorem recv_spec [J.Composable] (hrb : r < b) :
    isSlot r b J N Post s ⊢ pwpAt b J ⊥ (cut b) hl(v(&recvV) #s) Post := by
  iintro #Hslot
  iapply pwp_pcoind (recvHyp_pwp (r := r) (J := J) (N := N) (Post := Post) (s := s) hrb)
  isplitr
  · ipureintro; rfl
  · iexact Hslot

end Slot

/-! ### The client -/

def taskV : Val := hl_val(λ p, fst(p) ← #1; snd(p) ← !snd(p) + #1)

def mainBV : Val := hl_val(λ _,
  let x := ref(#0);
  let y := ref(#0);
  let s := ref(injl(#()));
  fork(v(&recvV) s);
  v(&sendV) s (v(&taskV), (x, y)))

abbrev taskArg (x y : Loc) : Val := hl_val((#x, #y))

abbrev taskPost (x : Loc) : Val → QProp I U := fun _ => iprop(x ↦ hl_val(#1))

section Client

variable [InvGS I QBase U] {r b : I} {J : QIface I U} [J.Composable]

theorem task_spec (hzb : Rank.zero < b) {Ny : Name → Prop} {x y : Loc} :
    invP Ny (counterState (I := I) (U := U) y) ⊢ x ↦ hl_val(#0) -∗
      pwpAt b J ⊥ (cut b) hl(v(&taskV) v(&(taskArg x y))) (taskPost x) := by
  iintro #Hy Hx
  hl_rec
  hl_pures
  hl_bind
  iapply pwp_store $$ Hx
  iintro Hx
  hl_pures
  hl_bind
  imod invP_acc_level hzb (nspace_subset_cut hzb) $$ Hy with ⟨⟨%n, Hn⟩, Hclose⟩
  iapply pwp_load $$ Hn
  iintro Hn
  imod Hclose $$ [Hn]
  · iexists n
    iexact Hn
  imodintro
  hl_pures
  imod invP_acc_level hzb (nspace_subset_cut hzb) $$ Hy with ⟨⟨%m, Hm⟩, Hclose⟩
  iapply pwp_store $$ Hm
  iintro Hm
  imod Hclose $$ [Hm]
  · iexists n + 1
    iexact Hm
  imodintro
  iexact Hx

theorem mainB_spec [RankLe (Rank.succ Rank.zero) r] (hrb : r < b)
    {Ny Ns : Name → Prop} (hNy : ∀ l : List Name, ∃ i, i ∉ l ∧ Ny i)
    (hNs : ∀ l : List Name, ∃ i, i ∉ l ∧ Ns i) :
    ⊢ pwpAt b J ⊥ (cut b) hl(v(&mainBV) #()) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  have hzb : Rank.zero < b := Rank.lt_of_le_of_lt (Rank.zero_le r) hrb
  hl_rec
  hl_bind
  iapply pwp_alloc
  iintro %x Hx
  hl_pures
  hl_bind
  iapply pwp_alloc
  iintro %y Hy
  hl_pures
  imod invP_alloc_level (E := cut b) (P := counterState y) (N := Ny) hzb hNy $$ [Hy] with #Hy
  · iexists 0
    iexact Hy
  hl_bind
  iapply pwp_alloc
  iintro %s Hs
  hl_pures
  imod invP_alloc_level (E := cut b) (P := slotBody r b J (taskPost x) s) (N := Ns) hrb hNs
    $$ [Hs] with #Hslot
  · ileft
    iexact Hs
  hl_bind
  iapply pwp_fork
  · iapply pwp_wand
    isplitl []
    · iapply recv_spec hrb
      iexact Hslot
    · iintro %v -
      itrivial
  hl_pures
  iapply send_spec hrb (nspace_subset_cut hrb)
  isplitr
  · iexact Hslot
  isplitl [Hx]
  · fail_if_success imodintro
    iclear Hslot
    imodintro
    iapply task_spec hzb
    · iexact Hy
    · iexact Hx
  · ipureintro; rfl

end Client

theorem mainB_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainBV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#())) := by
  letI : InvGS Nat QBase NoLabels := ⟨noLabelDec⟩
  have hx : ✓ ((HeapCam.auth (heapOf default), unit) : QBase) :=
    ⟨HeapCam.auth_valid _, unit_valid⟩
  refine pwpAt_adequacy (U := NoLabels) (b := 2) (φ := fun v => v = hl_val(#())) hx .rfl ?_
    es' σ' hsteps
  iapply mainB_spec (r := 1) (J := ∅) (Ny := fun _ => True) (Ns := fun _ => True)
    Nat.one_lt_two exists_not_mem exists_not_mem

end StoredCodeFloor
end NoStepIndex

end

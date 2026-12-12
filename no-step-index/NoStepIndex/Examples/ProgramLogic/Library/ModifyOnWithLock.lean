module

public import NoStepIndex.Examples.ProgramLogic.Library.WithLock

/-! # A library on `withLock` whose wrapper runs its client's code

`modify l c f` updates the cell `c`, protected by the lock `l`, with the client's function `f`:
it passes to `withLock` a wrapper that reads the cell, calls `f` on its content and stores the
result.

    modify := λ l c f, withLock l (λ _, let n := !c; c ← f n)

So the lower library (`withLock`, `Examples/ProgramLogic/Library/WithLock.lean`) runs code of the upper library
(`modify`) that runs the code of the upper library's client.

`withLock` is in no interface here. The implementation of `modify` calls it by the handle of the
lock (`WithLock.spec`), at the hypothesis of its own proof, the linked family; the
wrapper runs the client's `f n` under its own evaluation context `c ← []` (`storeCtx`,
`linked_intro_ctx`). The handle of the lock implements `modify` against every client interface
and every residual interface (`modify_implements`), so `modify` on `withLock` on the lock is one
library, linked in one step (`modify_link`); a program that calls `modify` with three functions,
one of them in a forked thread, is closed (`main_spec`) and safe from the empty heap
(`modify_safe`).

The setting is that of `Examples/ProgramLogic/Library/TaskQueueCode.lean`: the propositions
`QProp I B GF` over any base `B` that has a heap. The closed-world statement fixes the base
`QBase`.

The client's call enters the linked family, the guarded hypothesis of the implementation's proof,
which is usable only after a step: the proof takes the last pure step before the call, the β-step
of `let n`, by `gwp_pure_reshape`, after which it is usable. Taking that step by `hl_pures`
instead, at the hypothesis that is not usable at once, leaves the call where the linked family
cannot be used. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace ModifyOnWithLock
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QBase QProp Cfg QIface)
open Lock (newLockV isLock counterRes)
open WithLock (withLockV)

/-! ## The program and its call specification -/

/-- Update the cell `c`, protected by the lock `l`, with the client's function `f`: with the lock
held, read the cell, call `f` on its content, and store the result. -/
def modifyV : Val := hl_val(λ l c f, v(&withLockV) l (λ _, let n := !c; c ← f n))

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-- The call specification of `modify` on the lock `l` and the cell `c`: `modify l c f`, at a mask
`E`, takes the weakest precondition of the client's `f #n` from the family `W`, at a mask `M ⊆ E`,
for every integer `n`, with an integer result, and returns `#()`. -/
def modCalls (l : Val) (c : Loc) : CallSpec (QProp I B GF) (IName I) Exp Val where
  spec W E e Q := iprop(∃ (f : Val) (M : NSet (IName I)),
    ⌜e = hl(v(&modifyV) v(&l) #c v(&f)) ∧ NSet.Subset M E⌝ ∗
      (∀ n : Int, W (M, hl(v(&f) #n), fun v => iprop(⌜∃ m : Int, v = hl_val(#m)⌝))) ∗
      Q hl_val(#()))
  mono := by
    intro W W' h E e Q
    exact exists_mono fun _ => exists_mono fun _ =>
      sep_mono_right (sep_mono_left (forall_mono fun _ => h _))
  wand := by
    intro W E e Q Q'
    iintro ⟨⟨%f, %M, %h, Hf, HQ⟩, HQQ⟩
    iexists f, M
    isplitr
    · ipureintro; exact h
    isplitl [Hf]
    · iexact Hf
    · iapply HQQ $$ HQ
  not_value := by
    intro W E e Q
    iintro ⟨%f, %M, %h, -⟩
    ipureintro; rw [h.1]; rfl
  mask_mono := by
    intro W E E' e Q hE
    exact exists_mono fun _ => exists_mono fun _ =>
      sep_mono_left (pure_mono fun h => ⟨h.1, h.2.trans hE⟩)

variable {l : Val} {c : Loc}

omit [HeapIn Loc (Option Val) B] in
/-- The call specification of `modify`, unfolded. -/
theorem modCalls_spec {W : Cfg I B GF → QProp I B GF} {E : NSet (IName I)} {e : Exp}
    {Q : Val → QProp I B GF} :
    (modCalls l c).spec W E e Q = iprop(∃ (f : Val) (M : NSet (IName I)),
      ⌜e = hl(v(&modifyV) v(&l) #c v(&f)) ∧ NSet.Subset M E⌝ ∗
        (∀ n : Int, W (M, hl(v(&f) #n), fun v => iprop(⌜∃ m : Int, v = hl_val(#m)⌝))) ∗
        Q hl_val(#())) :=
  rfl

/-- The call specification of `modify` preserves fitting at every rank: the client's function is
at a mask below the mask of the call, with a pure postcondition. -/
instance fitsAt_modCalls {b : I} : (modCalls (I := I) (B := B) (GF := GF) l c).FitsAt b :=
  ⟨fun _ hX _ _ _ hE hQ => Fits.exists fun _ => Fits.exists fun _ =>
    fits_pure_sep fun h =>
      (Fits.forall fun _ => hX _ ⟨h.2.trans hE, fun _ => fits_pure _ _⟩).sep (hQ _)⟩

/-- The call specification of `modify` frames persistent propositions (`CallSpec.PersFrame`): the
client's function receives the proposition. -/
instance persFrame_modCalls : (modCalls (I := I) (B := B) (GF := GF) l c).PersFrame := by
  refine ⟨fun R _ W E e Q => ?_⟩
  rw [modCalls_spec, modCalls_spec]
  iintro ⟨#HR, %f, %M, %h, Hf, HQ⟩
  iexists f, M
  isplitr
  · ipureintro; exact h
  isplitl [Hf]
  · iintro %n
    isplitr
    · iexact HR
    · iapply Hf
  · iexact HQ

/-- The interface of `modify` on the lock `l` and the cell `c`. -/
abbrev modIface (l : Val) (c : Loc) : QIface I B GF :=
  (modCalls l c).iface

/-! ## The rule for clients -/

section Client

variable {S : NSet (IName I)} {d : Label I B GF U → QProp I B GF} {J : QIface I B GF}
  {X : Cfg I B GF → QProp I B GF} {E : NSet (IName I)} {Φ : Val → QProp I B GF}

/-- The rule of `modify` for clients, against every interface that contains the interface of
`modify`, over every domain, at every mask and every coinduction hypothesis: the client's
function returns an integer on every integer, at a mask `M ⊆ E`. -/
theorem pwp_modify [Iface.Sub (modIface l c) J] {M : NSet (IName I)}
    (hM : NSet.Subset M E) {f : Val} :
    iprop((∀ n : Int, pwp S d J ⊥ M hl(v(&f) #n)
        (fun v => iprop(⌜∃ m : Int, v = hl_val(#m)⌝))) ∗ Φ hl_val(#())) ⊢
      pwp S d J X E hl(v(&modifyV) v(&l) #c v(&f)) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := modCalls l c))
  rw [modCalls_spec]
  iintro ⟨Hf, HΦ⟩
  iexists f, M
  isplitr
  · ipureintro; exact ⟨rfl, hM⟩
  isplitl [Hf]
  · iintro %n
    iright
    iapply pwp_of_bot
    iapply Hf
  · iexact HΦ

end Client

/-! ## The implementation, with `withLock` called by the handle -/

section Impl

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier B GF r) → QProp I B GF} {r : I}
  {N : Name → Prop} [HasRank (counterRes (B := B) (GF := GF) c) r]

/-- The evaluation context of the wrapper around the client's call: `c ← []`. -/
abbrev storeCtx (c : Loc) : Exp → Exp :=
  fun x => hl(#c ← &x)

/-- The context around the client's call is an evaluation context. -/
instance context_storeCtx : Context (storeCtx c) :=
  ((Reshape.base (e := hl(#()))).item (Ki := .storeR hl(#c))).context

/-- **The implementation, in one step.** For every client interface `J` and every residual
interface `J'`, the handle of the lock implements the calls of `modify`, with the names of the
lock invariant, for clients over every domain `S`. `withLock` is called by the handle
(`WithLock.spec`) at the hypothesis of this proof, the linked family; its callback, the wrapper,
reads the cell and runs the client's `f #n` under `storeCtx c` (`linked_intro_ctx`), raised from
its mask `M ⊆ E` to `E` (`gwp_mask_mono`), then stores the result. -/
theorem modify_implements {J J' : QIface I B GF} :
    (modCalls l c).Implements S (dec D) J (nspace r N) (isLock r N l (counterRes c)) J' := by
  intro T R hR hT hRR E e Q hE
  have hRl : R ⊢ iprop(R ∗ isLock r N l (counterRes c)) := persistent_entails_left hRR
  rw [modCalls_spec]
  refine (sep_mono_left hRl).trans ?_
  iintro ⟨⟨#HR, #Hl⟩, ⟨%f, %M, %h, Hf, HQ⟩⟩
  obtain ⟨rfl, hM⟩ := h
  hl_rec
  hl_pures
  iapply WithLock.spec (hT.trans (NSet.subset_union_right _ _)) (hT.trans hE)
    (Ψ := fun v => iprop(⌜v = hl_val(#())⌝))
  isplitr
  · iexact Hl
  isplitl [Hf]
  · iintro ⟨%n, Hc⟩
    iapply gwp_of_pwp
    hl_pures
    hl_bind
    iapply gwp_load $$ Hc
    iintro Hc
    hl_pure_step
    iapply gwp_pure_reshape trivial
    hl_norm
    iapply linked_intro_ctx (storeCtx c) hE (e₀ := hl(v(&f) #n))
    isplitl []
    · iexact HR
    isplitl [Hf]
    · iapply gwp_mask_mono hM
      iapply Hf
    · iintro %v %hv
      obtain ⟨m, rfl⟩ := hv
      iapply gwp_of_pwp
      iapply gwp_store $$ Hc
      iintro Hc
      isplitl [Hc]
      · iexists m
        iexact Hc
      · ipureintro; rfl
  · iintro %v %hv
    subst hv
    iexact HQ

end Impl

/-! ## A client and its link -/

/-- The client part of the main program, once the cell `c` and the lock `l` exist: update the
cell with three functions, one of them in a forked thread. -/
abbrev clientE (l : Val) (c : Loc) : Exp :=
  hl(fork(v(&modifyV) v(&l) #c (λ n, n + #1));
    v(&modifyV) v(&l) #c (λ n, n + #2);
    v(&modifyV) v(&l) #c (λ n, n + n))

/-- The main program: allocate the cell and the lock, then update the cell with three
functions, one of them in a forked thread. -/
def mainV : Val := hl_val(λ _,
  let c := ref(#0);
  let l := v(&newLockV) #();
  fork(v(&modifyV) l c (λ n, n + #1));
  v(&modifyV) l c (λ n, n + #2);
  v(&modifyV) l c (λ n, n + n))

section ClientSpec

variable {S : NSet (IName I)} {d : Label I B GF U → QProp I B GF} {J : QIface I B GF}
  {X : Cfg I B GF → QProp I B GF} {E : NSet (IName I)}

/-- The client part of the main program returns `#()`, against every interface that contains
the interface of `modify`, over every domain, at every mask and every coinduction hypothesis. -/
theorem client_spec [Iface.Sub (modIface l c) J] :
    ⊢ pwp S d J X E (clientE l c) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iapply pwp_seq
  iapply gwp_fork
  · hl_pures
    iapply pwp_modify (NSet.Subset.refl _)
    isplitl []
    · iintro %n
      hl_pures
      hl_value
      ipureintro; exact ⟨_, rfl⟩
    · itrivial
  hl_pures
  iapply pwp_seq
  iapply pwp_modify (NSet.Subset.refl _)
  isplitl []
  · iintro %n
    hl_pures
    hl_value
    ipureintro; exact ⟨_, rfl⟩
  hl_pures
  iapply pwp_modify (NSet.Subset.refl _)
  isplitl []
  · iintro %n
    hl_pures
    hl_value
    ipureintro; exact ⟨_, rfl⟩
  · ipureintro; rfl

end ClientSpec

section Link

variable [LabelGS I B GF U] {r b : I} {N : Name → Prop}

/-- **The link, in one step**: a client of `modify` at the rank `r` of the lock, with the handle
of the lock, is a closed program at every level above `r`. Neither the lock nor `withLock` is
linked separately. -/
theorem modify_link [HasRank (counterRes (B := B) (GF := GF) c) r] (hrb : r < b) {e : Exp}
    {Φ : Val → QProp I B GF} :
    iprop(isLock r N l (counterRes (B := B) (GF := GF) c) ∗ pwpAt r (modIface l c) ⊥ (cut r) e Φ) ⊢
      pwpAt b ∅ ⊥ (cut b) e Φ :=
  CallSpec.pwpAt_link hrb modify_implements (union_cut_nspace_subset_cut hrb)

/-- The main program returns `#()`, at every level `b` above the rank `r` of the lock: allocate
the cell and the lock, and run the client part, linked in one step (`modify_link`). -/
theorem main_spec (hrb : r < b) (hN : NSet.Infinite N) :
    ⊢ pwpAt b (∅ : QIface I B GF) ⊥ (cut b) hl(v(&mainV) #())
      (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  hl_rec
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_pures
  hl_bind
  iapply Lock.newLock_spec
  iintro %lc Hl
  hl_pures
  haveI : HasRank (counterRes (B := B) (GF := GF) c) r := ⟨Lock.fits_counterRes r c⟩
  imod Lock.isLock_alloc (D := LabelGS.interp) (r := r) (P := counterRes c) (c := lc) hN
    (nspace_subset_cut hrb) $$ [Hl Hc] with #Hlock
  · isplitl [Hl]
    · iexact Hl
    · iexists 0
      iexact Hc
  iapply modify_link (l := hl_val(#lc)) (c := c) hrb
  isplitr
  · iexact Hlock
  iapply client_spec (S := cut r) (J := modIface hl_val(#lc) c) (E := cut r)

end Link

/-! ## The closed world -/

/-- The closed-world statement: from the empty heap, however the threads interleave, no thread of
`main #()` is ever stuck, and if the main thread returns, it returns `#()`
(`pwpAt_adequacy_noLabels (GF := Over NoLabels RegF)`, at the base `QBase`, at the ranks `Nat`
with no names, at the level `2`, with the lock at rank `1`). -/
theorem modify_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#())) :=
  pwpAt_adequacy_noLabels (I := Nat) (b := 2) (GF := Over NoLabels RegF)
    (main_spec (B := QBase) (r := 1) (N := fun _ => True) Nat.one_lt_two NSet.infinite_univ) es' σ'
    hsteps

end ModifyOnWithLock
end NoStepIndex

end

end

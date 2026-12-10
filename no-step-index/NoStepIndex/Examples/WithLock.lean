import NoStepIndex.Examples.Lock

/-! # A higher-order lock operation, linked under evaluation contexts

A test of linking with an implementation that runs client code under an evaluation context of its
own (`pwp_link`, `CallSpec.pwp_link_call`, in `NoStepIndex/Program/WeakestPre.lean`), and of the
algebra of implementations of `NoStepIndex/Program/Compose.lean` that rests on it, with a library
operation that runs a callback in the middle of its own code:

    withLock := λ l f, acquire l; let r := f #(); release l; r

(`withLockV`, with `acquireV`, `releaseV` of `Examples/TaskQueue.lean`.)

**The interface.** The call specification `withLockCalls l P` of a lock value `l` protecting `P`:

    withLock l f   at a mask E, from  P -∗ W (M, f #(), λ v, P ∗ ⌜Ψ v⌝)  for a mask M ⊆ E,
                   returns a value v with Ψ v

The callback's weakest precondition comes from the family `W` (in a client's proof, the
client's own weakest precondition) at a callback mask `M` below the mask of the call, so the
specification is monotone in the mask. The property `Ψ` of the result is pure, so the
specification preserves fitting at every rank at which `P` fits (`withLockCalls_fitsAt`): a
weakest precondition that calls `withLock` can be stored in an invariant (a task of a queue,
`Examples/TaskQueueWithLock.lean`). It frames persistent propositions (`persFrame_withLockCalls`,
`CallSpec.PersFrame`: the callback's weakest precondition receives the proposition), so a client
lemma against it carries over to a static family over tokens (`CallSpec.pwp_of_instance`). A
client is verified against any interface that contains it (`pwp_withLock`).

**The implementation** (`withLock_implements`), over any client domain and the names of the lock
invariant (`Examples/Lock.lean`), in every larger linking context (`CallSpec.Implements`):
acquire (`Lock.acquire_spec`); then the callback, run as client code under the evaluation context
`let r := []; release l; r` of the implementation (`afterCb`, `linked_intro_ctx`), reached by the
last pure step before it (`pwp_pure_reshape_coind`), with the continuation: release
(`Lock.release_spec`) and return. `withLock_impl` is the implementation in the linking context of
the lock alone, the obligation of `CallSpec.pwp_link_call`.

**The test.** A callback that increments a counter protected by the lock (`incrCbV`,
`pwp_incrCb`); a client that runs it through `withLock` in a forked thread and twice in sequence
(`client_spec`), linked at the rank `r` of the lock with the implementation into a closed program
at every level above `r` (`CallSpec.pwpAt_link`, `client_linked`); a main program that allocates
the counter and the lock first (`main_spec`); and `withLock_safe` (adequacy, from the empty heap):
no thread of a reachable configuration is stuck, and a value returned by the main thread is
`#()`.

Safety only (partial `pwp`): `acquire` may spin for ever. -/

noncomputable section

namespace NoStepIndex
namespace WithLock
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QBase QProp Cfg QIface acquireV releaseV)
open Lock (newLockV isLock counterRes)

/-! ## Programs -/

/-- Run the callback `f` with the lock `l` held: acquire `l`, call `f #()`, release `l`, and
return the callback's result. -/
def withLockV : Val := hl_val(λ l f, v(&acquireV) l; let r := f #(); v(&releaseV) l; r)

variable {I : Type} [Rank I] {U : Type → Type}

/-! ## The call specification -/

/-- The call specification of `withLock` on the lock `l` protecting `P`: `withLock l f`, at a
mask `E`, takes the callback's weakest precondition from the family `W`, at a mask `M ⊆ E`, from
`P` to `P` and the pure property `Ψ` of the result, and returns a value that satisfies `Ψ`. The
property of the result is pure, so that the specification preserves fitting
(`withLockCalls_fitsAt`). -/
def withLockCalls (l : Val) (P : QProp I U) : CallSpec (QProp I U) (IName I) Exp Val where
  spec W E e Q := iprop(∃ (f : Val) (M : NSet (IName I)) (Ψ : Val → Prop),
    ⌜e = hl(v(&withLockV) v(&l) v(&f)) ∧ NSet.Subset M E⌝ ∗
      (P -∗ W (M, hl(v(&f) #()), fun v => iprop(P ∗ ⌜Ψ v⌝))) ∗ ∀ v, ⌜Ψ v⌝ -∗ Q v)
  mono := by
    intro W W' h E e Q
    exact exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
      sep_mono_right (sep_mono_left (wand_mono_right (h _)))
  wand := by
    intro W E e Q Q'
    iintro ⟨⟨%f, %M, %Ψ, %h, Hf, HQ⟩, HQQ⟩
    iexists f, M, Ψ
    isplitr
    · ipureintro; exact h
    isplitl [Hf]
    · iexact Hf
    · iintro %v HΨ
      iapply HQQ
      iapply HQ $$ HΨ
  not_value := by
    intro W E e Q
    iintro ⟨%f, %M, %Ψ, %h, -⟩
    ipureintro; rw [h.1]; rfl
  mask_mono := by
    intro W E E' e Q hE
    exact exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
      sep_mono_left (pure_mono fun h => ⟨h.1, h.2.trans hE⟩)

variable {l : Val} {P : QProp I U}

/-- The call specification of `withLock`, unfolded. -/
theorem withLockCalls_spec {W : Cfg I U → QProp I U} {E : NSet (IName I)} {e : Exp}
    {Q : Val → QProp I U} :
    (withLockCalls l P).spec W E e Q = iprop(∃ (f : Val) (M : NSet (IName I))
      (Ψ : Val → Prop), ⌜e = hl(v(&withLockV) v(&l) v(&f)) ∧ NSet.Subset M E⌝ ∗
        (P -∗ W (M, hl(v(&f) #()), fun v => iprop(P ∗ ⌜Ψ v⌝))) ∗ ∀ v, ⌜Ψ v⌝ -∗ Q v) :=
  rfl

/-- The call specification of `withLock` preserves fitting at every rank at which `P` fits: the
callback's mask is below the mask of the call, and its postcondition is `P` with a pure
property. -/
theorem withLockCalls_fitsAt {b : I} (hP : Fits b P) : (withLockCalls l P).FitsAt b :=
  ⟨fun _ hX _ _ _ hE hQ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ =>
    fits_pure_sep fun h => (hP.wand (hX _ ⟨h.2.trans hE, fun _ => hP.sep (fits_pure _ _)⟩)).sep
      (Fits.forall fun v => (fits_pure _ _).wand (hQ v))⟩

/-- The call specification of `withLock` preserves fitting at the rank found for `P`. -/
instance fitsAt_withLockCalls {b : I} [HasRank P b] : (withLockCalls l P).FitsAt b :=
  withLockCalls_fitsAt HasRank.fits

/-- The call specification of `withLock` frames persistent propositions (`CallSpec.PersFrame`):
the callback's weakest precondition receives the proposition, under the wand from `P`. -/
instance persFrame_withLockCalls : (withLockCalls l P).PersFrame := by
  refine ⟨fun R _ W E e Q => ?_⟩
  rw [withLockCalls_spec, withLockCalls_spec]
  iintro ⟨#HR, %f, %M, %Ψ, %h, Hf, HQ⟩
  iexists f, M, Ψ
  isplitr
  · ipureintro; exact h
  isplitl [Hf]
  · iintro HP
    isplitr
    · iexact HR
    · iapply Hf $$ HP
  · iexact HQ

/-- The interface of `withLock` on the lock `l` protecting `P`: its calls, in any evaluation
context. -/
abbrev withLockIface (l : Val) (P : QProp I U) : Iface (QProp I U) (IName I) Exp Val :=
  (withLockCalls l P).iface

/-! ## The rule for clients -/

section Client

variable {S : NSet (IName I)} {d : Label I QBase U → QProp I U}
  {J : Iface (QProp I U) (IName I) Exp Val} {X : Cfg I U → QProp I U} {E : NSet (IName I)}
  {Φ : Val → QProp I U}

/-- The rule of `withLock` for clients, against every interface that contains the interface of
`withLock`, over every domain, at every mask and every coinduction hypothesis: the callback's
weakest precondition at a mask `M ⊆ E`, from `P` to `P` and the pure property `Ψ` of the result,
and the postcondition from `Ψ`. -/
theorem pwp_withLock [Iface.Sub (withLockIface l P) J] {M : NSet (IName I)}
    (hM : NSet.Subset M E) {f : Val} {Ψ : Val → Prop} :
    iprop((P -∗ pwp S d J ⊥ M hl(v(&f) #()) (fun v => iprop(P ∗ ⌜Ψ v⌝))) ∗
      (∀ v, ⌜Ψ v⌝ -∗ Φ v)) ⊢ pwp S d J X E hl(v(&withLockV) v(&l) v(&f)) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := withLockCalls l P))
  rw [withLockCalls_spec]
  iintro ⟨Hf, HΦ⟩
  iexists f, M, Ψ
  isplitr
  · ipureintro; exact ⟨rfl, hM⟩
  isplitl [Hf]
  · iintro HP
    iright
    iapply pwp_of_bot
    iapply Hf $$ HP
  · iexact HΦ

end Client

/-! ## The implementation -/

section Impl

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I}
  {N : Name → Prop} [HasRank P r]

/-- The evaluation context of the implementation around the callback:
`let r := []; release l; r`. -/
abbrev afterCb (l : Val) : Exp → Exp :=
  fun x => hl(let r := &x; v(&releaseV) v(&l); r)

/-- The context around the callback is an evaluation context. -/
instance context_afterCb : Context (afterCb l) :=
  ((Reshape.base (e := hl(#()))).item (Ki := .appR hl(λ r, v(&releaseV) v(&l); r))).context

/-- **The implementation.** For every composable client interface `J` and every residual
interface `J'`, the handle of the lock implements the calls of `withLock`, with the names of the
lock invariant, for clients over every domain `S`, in every larger linking context: each call at
a mask `E` that contains the names `T ⊇ nspace r N`, with handles `R` that give the handle of the
lock, satisfies its specification over `S ∪ T` at the mask `E` with the linked family as its
hypothesis. Acquire; then the callback, raised from its mask `M ⊆ E` to `E` (`pwp_mask_mono`),
under the context `afterCb l` (`linked_intro_ctx`, reached by the pure step before it), whose
continuation releases the lock and returns the callback's result. The code is closed: it is
proved against the empty residual interface (`pwp_of_empty`, `linked_mono_residual`). -/
theorem withLock_implements {J J' : Iface (QProp I U) (IName I) Exp Val} [J.Composable] :
    (withLockCalls l P).Implements S (dec D) J (nspace r N) (isLock r N l P) J' := by
  intro T R hR hT hRR E e Q hE
  refine Entails.trans ?_ (pwp_of_empty.trans
    (pwp_mono_hyp fun _ => linked_mono_residual (Iface.empty_le J')))
  have hNS : NSet.Subset (nspace r N) (NSet.union S T) := hT.trans (NSet.subset_union_right _ _)
  have hNE : NSet.Subset (nspace r N) E := hT.trans hE
  have hRl : R ⊢ iprop(R ∗ isLock r N l P) := persistent_entails_left hRR
  rw [withLockCalls_spec]
  refine (sep_mono_left hRl).trans ?_
  iintro ⟨⟨#HR, #Hl⟩, ⟨%f, %M, %Ψ, %h, Hf, HQ⟩⟩
  obtain ⟨rfl, hM⟩ := h
  hl_rec
  hl_pures
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply Lock.acquire_spec hNS hNE $$ Hl
  iintro %v ⟨%hv, HP⟩
  subst hv
  hl_pure_step
  iapply pwp_pure_reshape_coind trivial
  hl_norm
  iapply linked_intro_ctx (afterCb l) (fun _ => rfl) hE (e₀ := hl(v(&f) #()))
  isplitl []
  · iexact HR
  isplitl [Hf HP]
  · iapply pwp_mask_mono hM
    iapply Hf $$ HP
  · iintro %v ⟨HP, %HΨ⟩
    hl_pures
    hl_bind
    iapply pwp_wand
    isplitl [HP]
    · iapply Lock.release_spec hNS hNE $$ Hl HP
    iintro %w %hw
    subst hw
    hl_pures
    hl_value
    iapply HQ
    ipureintro
    exact HΨ

/-- The implementation in the linking context of the lock alone, for clients against the
interface of `withLock`: every call of `withLock` at a mask `E` that contains the names of the
lock invariant, with the handle of the lock, satisfies its specification over the client domain
`S` and those names at the mask `E`, against the empty residual interface, with the linked family
as its hypothesis (`withLock_implements`). This is the obligation of `CallSpec.pwp_link_call`. -/
theorem withLock_impl {E : NSet (IName I)} {e : Exp} {Q : Val → QProp I U}
    (hE : NSet.Subset (nspace r N) E) :
    isLock r N l P ∗ (withLockCalls l P).spec
        (fun a => pwp S (dec D) (withLockIface l P) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      pwp (NSet.union S (nspace r N)) (dec D) ∅
        (linked S (dec D) (withLockIface l P) (nspace r N) (isLock r N l P) ∅) E e Q :=
  withLock_implements (J := withLockIface l P) (J' := ∅) _ _ inferInstance
    (NSet.Subset.refl _) .rfl E e Q hE

end Impl

/-! ## A client: a counter protected by the lock -/

/-- The callback on the counter cell `c`: add one to it. -/
abbrev incrCbV (c : Loc) : Val := hl_val(λ _, #c ← !#c + #1)

/-- The client part of the main program, once the counter `c` and the lock `l` exist: increment
the counter through `withLock`, in a forked thread and twice in sequence. -/
abbrev clientE (l : Val) (c : Loc) : Exp :=
  hl(fork(v(&withLockV) v(&l) (λ _, #c ← !#c + #1));
    v(&withLockV) v(&l) (λ _, #c ← !#c + #1);
    v(&withLockV) v(&l) (λ _, #c ← !#c + #1))

/-- The main program: allocate the counter and the lock, then increment the counter through
`withLock`, in a forked thread and twice in sequence. -/
def mainV : Val := hl_val(λ _,
  let c := ref(#0);
  let l := v(&newLockV) #();
  fork(v(&withLockV) l (λ _, c ← !c + #1));
  v(&withLockV) l (λ _, c ← !c + #1);
  v(&withLockV) l (λ _, c ← !c + #1))

section Counter

variable {S : NSet (IName I)} {d : Label I QBase U → QProp I U}
  {J : Iface (QProp I U) (IName I) Exp Val} [J.Composable] {X : Cfg I U → QProp I U}
  {E : NSet (IName I)} {c : Loc}

/-- The callback increments the counter and returns `#()`, against every composable interface,
over every domain and at every mask. -/
theorem pwp_incrCb :
    counterRes c ⊢ pwp S d J ⊥ E hl(v(&(incrCbV c)) #())
      (fun v => iprop(counterRes c ∗ ⌜v = hl_val(#())⌝)) := by
  iintro ⟨%n, Hc⟩
  hl_rec
  hl_bind
  iapply pwp_load $$ Hc
  iintro Hc
  hl_pures
  iapply pwp_store $$ Hc
  iintro Hc
  isplitl [Hc]
  · iexists n + 1
    iexact Hc
  · ipureintro; rfl

/-- The client part of the main program returns `#()`, against every composable interface that
contains the interface of `withLock` on the counter's lock, over every domain, at every mask and
every coinduction hypothesis. -/
theorem client_spec [Iface.Sub (withLockIface l (counterRes c)) J] :
    ⊢ pwp S d J X E (clientE l c) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iapply pwp_seq
  iapply pwp_fork
  · hl_pures
    iapply pwp_withLock (P := counterRes c) (NSet.Subset.refl _)
      (Ψ := fun v => v = hl_val(#()))
    isplitl []
    · iintro HP
      iapply pwp_incrCb $$ HP
    · iintro %v -
      itrivial
  hl_pures
  iapply pwp_seq
  iapply pwp_withLock (P := counterRes c) (NSet.Subset.refl _)
    (Ψ := fun v => v = hl_val(#()))
  isplitl []
  · iintro HP
    iapply pwp_incrCb $$ HP
  iintro %v -
  hl_pures
  iapply pwp_withLock (P := counterRes c) (NSet.Subset.refl _)
    (Ψ := fun v => v = hl_val(#()))
  isplitl []
  · iintro HP
    iapply pwp_incrCb $$ HP
  · iintro %v %hv
    ipureintro; exact hv

end Counter

/-! ## Linking the client with the implementation -/

section Link

variable [InvGS I QBase U] {r b : I} {N : Name → Prop} {c : Loc}

/-- The client part of the main program, verified at the rank `r` of the lock against the
interface of `withLock`, linked with the implementation of `withLock` (`CallSpec.pwpAt_link`,
`withLock_implements`): a closed program at every level `b` above `r`. -/
theorem client_linked [HasRank (counterRes (U := U) c) r] (hrb : r < b) :
    isLock r N l (counterRes (U := U) c) ⊢
      pwpAt b ∅ ⊥ (cut b) (clientE l c) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iintro #Hl
  iapply CallSpec.pwpAt_link hrb withLock_implements (union_cut_nspace_subset_cut hrb)
  isplitr
  · iexact Hl
  iapply client_spec (S := cut r) (J := withLockIface l (counterRes c)) (E := cut r)

/-- The main program returns `#()`, at every level `b` above the rank `r` of a lock in the
namespace `N`: allocate the counter and the lock cell, allocate the lock invariant, and run the
client part, linked with the implementation of `withLock` (`client_linked`). -/
theorem main_spec (hrb : r < b) (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) :
    ⊢ pwpAt b (∅ : QIface I U) ⊥ (cut b) hl(v(&mainV) #())
      (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  have hNS : NSet.Subset (nspace r N) (cut b) := nspace_subset_cut hrb
  hl_rec
  hl_bind
  iapply pwp_alloc
  iintro %c Hc
  hl_pures
  hl_bind
  iapply Lock.newLock_spec
  iintro %lc Hl
  hl_pures
  haveI : HasRank (counterRes (U := U) c) r := ⟨Lock.fits_counterRes r c⟩
  imod Lock.isLock_alloc (D := InvGS.interp) (r := r) (P := counterRes c) (c := lc) hN hNS
    $$ [Hl Hc] with #Hlock
  · isplitl [Hl]
    · iexact Hl
    · iexists 0
      iexact Hc
  iapply client_linked (l := hl_val(#lc)) (c := c) hrb
  iexact Hlock

end Link

/-! ## The closed world -/

/-- The closed-world statement: from the empty heap, however the main thread and the forked
thread interleave, no thread of `main #()` is ever stuck, and if the main thread returns, it
returns `#()` (`pwpAt_adequacy`, at the ranks `Nat` with no application labels, at the level `2`,
with the lock at rank `1`, in the namespace of all the local names). -/
theorem withLock_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#())) := by
  letI : InvGS Nat QBase Lock.NoLabels := ⟨Lock.noLabelDec⟩
  have hx : ✓ ((HeapCam.auth (heapOf default), unit) : QBase) :=
    ⟨HeapCam.auth_valid _, unit_valid⟩
  refine pwpAt_adequacy (U := Lock.NoLabels) (b := 2) (φ := fun v => v = hl_val(#())) hx .rfl ?_
    es' σ' hsteps
  iapply main_spec (r := 1) (N := fun _ => True) Nat.one_lt_two exists_not_mem

end WithLock
end NoStepIndex

end

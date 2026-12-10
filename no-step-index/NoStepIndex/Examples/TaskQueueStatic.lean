import NoStepIndex.Examples.TaskQueueClient
import NoStepIndex.Tower.InvFam

/-! # The task queue as a static library

(docstring to come) -/

noncomputable section

namespace NoStepIndex
namespace TaskQueueStatic
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue

variable {I : Type} [Rank I] {U : Type → Type}

/-- The token of a queue has the least rank: it is ownership of the base. -/
example (γ : Nat) (q : Val) : HasRank (tok γ q : QProp I U) Rank.zero := inferInstance

/-! ## The static call specification -/

/-- Creation as a call: `init #()` returns a queue `q` with its token `tok γ q`. -/
def initCalls (γ : Nat) : CallSpec (QProp I U) (IName I) Exp Val where
  spec _ _ e Q := iprop(⌜e = hl(v(&initV) #())⌝ ∗ ∀ q, tok γ q -∗ Q q)
  mono _ _ _ _ _ _ := .rfl
  wand := by
    intro W E e Q Q'
    iintro ⟨⟨%h, HQ⟩, HQQ⟩
    isplitr
    · ipureintro; exact h
    · iintro %q #Htok
      iapply HQQ
      iapply HQ
      iexact Htok
  not_value := by
    intro W E e Q
    iintro ⟨%h, -⟩
    ipureintro; rw [h]; rfl
  mask_mono _ _ _ _ _ _ := .rfl

/-- The creation call, unfolded. -/
theorem initCalls_spec {γ : Nat} {W : Cfg I U → QProp I U} {E : NSet (IName I)} {e : Exp}
    {Q : Val → QProp I U} :
    (initCalls γ).spec W E e Q = iprop(⌜e = hl(v(&initV) #())⌝ ∗ ∀ q, tok γ q -∗ Q q) :=
  rfl

/-- The queue library: creation, and the calls of every registered queue. -/
def queueLib (r : I) (γ : Nat) : CallSpec (QProp I U) (IName I) Exp Val :=
  initCalls γ ∪ CallSpec.family (tok γ) (queueCalls r)

/-- The queue library, unfolded: a creation call, or a call of a queue whose token is given. -/
theorem queueLib_spec {r : I} {γ : Nat} {W : Cfg I U → QProp I U} {E : NSet (IName I)}
    {e : Exp} {Q : Val → QProp I U} :
    (queueLib r γ).spec W E e Q =
      iprop((initCalls γ).spec W E e Q ∨ ∃ q, tok γ q ∗ (queueCalls r q).spec W E e Q) :=
  rfl

/-- The interface of the queue library: its calls, in any evaluation context. -/
abbrev queueLibIface (r : I) (γ : Nat) : QIface I U := (queueLib r γ).iface

/-- The creation call preserves fitting at every rank: the token is ownership of the base. -/
instance initCalls_fitsAt {γ : Nat} {b : I} : (initCalls (U := U) γ).FitsAt b :=
  ⟨fun _ _ _ _ _ _ hQ => (fits_pure _ _).sep (Fits.forall fun q => (fits_tok b γ q).wand (hQ q))⟩

/-- The queue library of rank `r` preserves fitting at every rank `b` from `r` on. -/
theorem queueLib_fitsAt_of_le {r b : I} {γ : Nat} (h : r ≤ b) :
    (queueLib (U := U) r γ).FitsAt b :=
  haveI : ∀ q, (queueCalls (U := U) r q).FitsAt b := fun _ => queueCalls_fitsAt_of_le h
  CallSpec.FitsAt.union (h₂ := CallSpec.FitsAt.family fun q => fits_tok b γ q)

/-- The queue library preserves fitting at its rank `r`; so does its interface, by instance
search. -/
instance queueLib_fitsAt {r : I} {γ : Nat} : (queueLib (U := U) r γ).FitsAt r :=
  queueLib_fitsAt_of_le Rank.le_rfl

example {r : I} {γ : Nat} : (queueLibIface (U := U) r γ).FitsAt r := inferInstance

/-! ## The rules of the clients -/

section Client

variable {r : I} {γ : Nat} {S : NSet (IName I)} {d : Label I QBase U → QProp I U}
  {J : QIface I U} {X : Cfg I U → QProp I U} {E : NSet (IName I)}

variable (r) in
/-- The rule of `init` for the clients of the library, over any domain, against an ambient
interface that contains the interface of the library, at any mask and any coinduction
hypothesis: the call returns a queue `q` with its token. -/
theorem pwp_init [Iface.Sub (queueLibIface r γ) J] {Φ : Val → QProp I U} :
    iprop(∀ q, tok γ q -∗ Φ q) ⊢ pwp S d J X E hl(v(&initV) #()) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := queueLib r γ))
  rw [queueLib_spec, initCalls_spec]
  iintro HΦ
  ileft
  isplitr
  · ipureintro; rfl
  · iexact HΦ

variable (r) in
/-- The rule of `put` for the clients of the library: the token of the queue, the task with its
weakest precondition at the mask `cut r` (which may be in the coinduction hypothesis `X`), and
the postcondition at `#()`. -/
theorem pwp_put_tok [Iface.Sub (queueLibIface r γ) J] {q f a : Val} {Φ : Val → QProp I U} :
    tok γ q ∗ iprop(X (cut r, hl(v(&f) v(&a)), fun _ => iprop(True)) ∨
        pwp S d J X (cut r) hl(v(&f) v(&a)) (fun _ => iprop(True))) ∗ Φ hl_val(#()) ⊢
      pwp S d J X E hl(v(&putV) v(&q) v((&f, &a))) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := queueLib r γ))
  rw [queueLib_spec]
  refine Entails.trans ?_ or_intro_r
  refine Entails.trans ?_ (exists_intro q)
  rw [queueCalls_spec]
  iintro ⟨#Htok, Hwp, HΦ⟩
  isplitr
  · iexact Htok
  ileft
  iexists f, a
  isplitr
  · ipureintro; rfl
  isplitl [Hwp]
  · iexact Hwp
  · iexact HΦ

/-- The rule of `runTask` for the clients of the library, at a mask that contains `cut r`: the
token of the queue. -/
theorem pwp_runTask_tok [Iface.Sub (queueLibIface r γ) J] {q : Val} {Φ : Val → QProp I U}
    (hE : NSet.Subset (cut r) E) :
    tok γ q ∗ iprop(∀ v, Φ v) ⊢ pwp S d J X E hl(v(&runTaskV) v(&q)) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := queueLib r γ))
  rw [queueLib_spec]
  refine Entails.trans ?_ or_intro_r
  refine Entails.trans ?_ (exists_intro q)
  rw [queueCalls_spec]
  iintro ⟨#Htok, HΦ⟩
  isplitr
  · iexact Htok
  iright
  isplitr
  · ipureintro; exact ⟨rfl, hE⟩
  · iexact HΦ

variable (γ) in
/-- The coinduction hypothesis of the worker as a client of the library: its call at the mask
`E`, with the token of its queue. -/
abbrev workerTokHyp (q : Val) (E : NSet (IName I)) : Cfg I U → QProp I U := fun a =>
  iprop(⌜a = (E, hl(v(&workerV) v(&q)), fun _ => iprop(False))⌝ ∗ tok γ q)

/-- One round of the worker as a client of the library: the call `runTask` with the token, then
the call of the worker again, into the coinduction hypothesis. -/
theorem workerTokHyp_pwp [J.Composable] [Iface.Sub (queueLibIface r γ) J] {q : Val}
    (hE : NSet.Subset (cut r) E) (a : Cfg I U) :
    workerTokHyp γ q E a ⊢ pwp S d J (workerTokHyp γ q E) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #Htok⟩
  subst ha
  hl_rec
  hl_bind
  iapply pwp_wand (Φ := fun _ => iprop(True))
  isplitl []
  · iapply pwp_runTask_tok (r := r) (γ := γ) hE
    isplitl []
    · iexact Htok
    · iintro %v
      itrivial
  iintro %v -
  hl_pure_step
  iapply pwp_pure_reshape_coind trivial
  isplitr
  · ipureintro; rfl
  · iexact Htok

variable (r) in
/-- The worker is a client of the library: from the token of its queue, against an ambient
interface that contains the interface of the library, at a mask that contains `cut r`, it calls
`runTask` for ever (by the coinduction of `pwp`) and never returns. -/
theorem pwp_worker_tok [J.Composable] [Iface.Sub (queueLibIface r γ) J] {q : Val}
    (hE : NSet.Subset (cut r) E) :
    tok γ q ⊢ pwp S d J ⊥ E hl(v(&workerV) v(&q)) (fun _ => iprop(False)) := by
  iintro #Htok
  iapply pwp_pcoind (workerTokHyp_pwp (S := S) (d := d) (J := J) (r := r) (γ := γ) (q := q) hE)
  isplitr
  · ipureintro; rfl
  · iexact Htok

end Client

/-! ## The handle: one master invariant -/

section Handle

variable [InvGS I QBase U]

/-- The handle of the library: one master invariant, in the namespace `M` at the rank
`Rank.succ r`, that holds the handles `isQueue r N q J` of all registered queues (an invariant
family over the tokens of the registry `γ`, `invFam`). -/
abbrev queueFam (r : I) (N M : Name → Prop) (γ : Nat) (J : QIface I U) [J.FitsAt r] :
    QProp I U :=
  invFam M γ (fun q => isQueue r N q J) (r := Rank.succ r)

/-- The handle of the library is persistent, of rank `Rank.succ (Rank.succ r)`. -/
example {r : I} {N M : Name → Prop} {γ : Nat} {J : QIface I U} [J.FitsAt r] :
    Persistent (queueFam r N M γ J) ∧ HasRank (queueFam r N M γ J) (Rank.succ (Rank.succ r)) :=
  ⟨inferInstance, inferInstance⟩

end Handle

/-! ## The implementation, stated once -/

section Impl

variable [InvGS I QBase U] {r : I} {γ : Nat} {N M : Name → Prop}

/-- **The implementation of creation.** For every composable ambient interface `J` that preserves
fitting at `r` and contains the interface of the library, the master invariant implements the
creation call made by clients at the level `r` against `J`, with the names of the queues'
invariants and of the master invariant, in every larger linking context. The code of `init` runs
at the host: two allocations, the allocation of the queue's invariant with tasks against `J`
(`isQueue_alloc`), its registration in the master invariant (`invFam_register`, which gives the
token), the fork of the worker, and the return of `q` with its token. The forked worker is client
code: it is verified against `J` at the level `r` (`pwp_worker_tok`, from the token), handed to
the linked family (`linked_intro`), and forked into the coinduction hypothesis
(`pwp_fork_hyp`). The rest is closed code, against the empty interface (`pwp_of_empty`). -/
theorem initCalls_implements {J J' : QIface I U} [J.Composable] [J.FitsAt r]
    [Iface.Sub (queueLibIface r γ) J] (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) :
    (initCalls γ).Implements (cut r) (dec InvGS.interp) J
      (NSet.union (nspace r N) (nspace (Rank.succ r) M)) (queueFam r N M γ J) J' := by
  intro T R hR hT hRR E e Q hE
  haveI := hR
  have hTS : NSet.Subset T (NSet.union (cut r) T) := NSet.subset_union_right _ _
  have hrS : NSet.Subset (cut r) (NSet.union (cut r) T) := NSet.subset_union_left _ _
  have hNS : NSet.Subset (nspace r N) (NSet.union (cut r) T) :=
    NSet.Subset.trans (fun k hk => hT k (Or.inl hk)) hTS
  have hMS : NSet.Subset (nspace (Rank.succ r) M) (NSet.union (cut r) T) :=
    NSet.Subset.trans (fun k hk => hT k (Or.inr hk)) hTS
  have hME : NSet.Subset (nspace (Rank.succ r) M) E := fun k hk => hE k (hT k (Or.inr hk))
  refine Entails.trans ?_ pwp_of_empty
  rw [initCalls_spec]
  iintro ⟨#HR, %he, HQ⟩
  subst he
  ihave #Hfam := hRR $$ HR
  hl_rec
  hl_pures
  hl_bind
  iapply pwp_alloc
  iintro %c Hc
  hl_bind
  iapply pwp_alloc
  iintro %l Hl
  hl_pures
  imod isQueue_alloc (q := hl_val((#l, #c))) (J := J) hN hNS $$ [Hl Hc] with #Hq
  · iexists l, c
    isplitr
    · ipureintro; rfl
    isplitl [Hl]
    · iexact Hl
    · rw [listVal_nil]
      iexact Hc
  imod invFam_register (D := InvGS.interp) hMS hME hl_val((#l, #c)) $$ [Hfam Hq] with #Htok
  · isplitl []
    · iexact Hfam
    · iexact Hq
  iapply pwp_fork_hyp_reshape
  · ileft
    iapply linked_intro hTS
    isplitl []
    · iexact HR
    · iapply pwp_wand
      isplitl []
      · iapply pwp_worker_tok r (γ := γ) hrS
        iexact Htok
      · iintro %v H
        iexfalso
        iexact H
  · hl_pures
    hl_value
    iapply HQ
    iexact Htok

/-- **The implementation of the library, stated once.** For every composable ambient interface
`J` that preserves fitting at `r` and contains the interface of the library, and every residual
interface `J'`, the master invariant implements the calls of the library made by clients at the
level `r` against `J`, with the names of the queues' invariants (`nspace r N`) and of the master
invariant (`nspace (Rank.succ r) M`): the union (`Implements.union_shared`) of creation
(`initCalls_implements`) and of the family of the queues' calls (`Implements.family`, from the
per-instance `queue_implements` raised to the common names, with the lookup `invFam_lookup` of a
queue's handle from the master invariant and the queue's token). -/
theorem queueLib_implements {J J' : QIface I U} [J.Composable] [J.FitsAt r]
    [Iface.Sub (queueLibIface r γ) J] (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) :
    (queueLib r γ).Implements (cut r) (dec InvGS.interp) J
      (NSet.union (nspace r N) (nspace (Rank.succ r) M)) (queueFam r N M γ J) J' :=
  CallSpec.Implements.union_shared (initCalls_implements hN) <|
    CallSpec.Implements.family (Rh := fun q => isQueue r N q J)
      (fun q => (queue_implements (q := q)).mono (fun _ hk => Or.inl hk) .rfl (Iface.le_refl J'))
      fun _ _ _ hT hE =>
        invFam_lookup (NSet.Subset.trans (fun k hk => hT k (Or.inr hk))
            (NSet.subset_union_right _ _))
          (fun k hk => hE k (hT k (Or.inr hk)))

end Impl

/-! ## Linking, and the master invariant -/

section Link

variable [InvGS I QBase U] {r b : I} {γ : Nat} {N M : Name → Prop}

/-- Allocation of the master invariant, at a level `b` above its rank `Rank.succ r`: from the
authority of the empty registry `γ`, for any ambient interface. -/
theorem queueFam_alloc {J : QIface I U} [J.FitsAt r] (hb : Rank.succ r < b)
    (hM : ∀ l : List Name, ∃ i, i ∉ l ∧ M i) {E : NSet (IName I)} :
    tokAuth γ [] ⊢ fupd (cut b) (dec InvGS.interp) E E (queueFam r N M γ J) :=
  invFam_alloc_level hb hM

/-- **Linking the library.** A client at the level `r` against the interface of the library,
with the master invariant whose queues store tasks against that interface, is a closed program at
every level `b` above the rank `Rank.succ r` of the master invariant (`CallSpec.pwpAt_link_names`
with the names of the queues and of the master invariant). -/
theorem queueLib_link (hb : Rank.succ r < b) (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    {e : Exp} {Φ : Val → QProp I U} :
    queueFam r N M γ (queueLibIface r γ) ∗ pwpAt r (queueLibIface r γ) ⊥ (cut r) e Φ ⊢
      pwpAt b ∅ ⊥ (cut b) e Φ :=
  have hrb : r < b := Rank.lt_trans (Rank.lt_succ r) hb
  have hT : NSet.Subset (NSet.union (nspace r N) (nspace (Rank.succ r) M)) (cut b) :=
    fun k hk => hk.elim (nspace_subset_cut hrb k) (nspace_subset_cut hb k)
  CallSpec.pwpAt_link_names (Rank.le_of_lt hrb) hT (queueLib_implements hN)
    fun k hk => hk.elim (cut_mono (Rank.le_of_lt hrb) k) (hT k)

/-- **A closed program from a client of the library.** From the authority of the empty registry
`γ`, a client at the level `r` against the interface of the library is a closed program at every
level `b` above `Rank.succ r`: allocate the master invariant (`queueFam_alloc`) and link
(`queueLib_link`). -/
theorem queueLib_closed (hb : Rank.succ r < b) (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hM : ∀ l : List Name, ∃ i, i ∉ l ∧ M i) {e : Exp} {Φ : Val → QProp I U} :
    tokAuth γ [] ∗ pwpAt r (queueLibIface r γ) ⊥ (cut r) e Φ ⊢ pwpAt b ∅ ⊥ (cut b) e Φ := by
  iintro ⟨Hauth, Hwp⟩
  iapply fupd_pwp
  imod queueFam_alloc (N := N) (J := queueLibIface r γ) hb hM $$ Hauth with #Hfam
  imodintro
  iapply queueLib_link hb hN
  isplitr
  · iexact Hfam
  · iexact Hwp

end Link

end TaskQueueStatic
end NoStepIndex

end

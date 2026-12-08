import NoStepIndex.Program.HeapLang
import NoStepIndex.Tower.Heap
import NoStepIndex.Tower.Invariants
import NoStepIndex.Tower.Adequacy
import NoStepIndex.Fixpoint.Antitone

/-! # Slot contract (draft) -/

noncomputable section

namespace NoStepIndex
namespace SlotContract
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open Lattice (Monotone Antitone Anchored passes)

/-! ## The packets -/

/-- The returning peer: deposits itself, resumes whatever was parked, for ever. -/
def retCode : Val := hl_val(rec f s := (xchg(s, f)) s)

/-- `relayCode n`: `n` more exchanges, each depositing a different residual, then successful
termination. -/
def relayCode : Nat → Val
  | 0 => hl_val(λ s, #())
  | n + 1 => hl_val(λ s, (xchg(s, v(&(relayCode n)))) s)

/-- Private steps for ever. -/
def spinCode : Val := hl_val(rec f s := f s)

/-- Stuck at once. -/
def badCode : Val := hl_val(λ s, #() #())

/-- Parks the faulty residual `badCode` and resumes the peer. -/
def parkBadCode : Val := hl_val(λ s, (xchg(s, v(&badCode))) s)

/-- The packets. -/
inductive Pkt where
  | ret
  | relay (n : Nat)
  | spin
  | parkBad
  | bad

namespace Pkt

/-- The code of a packet. (Reducible, so that the proof mode identifies `retCode` with
`Pkt.ret.code`.) -/
abbrev code : Pkt → Val
  | ret => retCode
  | relay n => relayCode n
  | spin => spinCode
  | parkBad => parkBadCode
  | bad => badCode

/-- The entry of a packet at the slot `l`: the β-reduct of its call. -/
def enter : Pkt → Loc → Exp
  | ret, l => hl((xchg(#l, v(&retCode))) #l)
  | relay 0, _ => hl(#())
  | relay (n + 1), l => hl((xchg(#l, v(&(relayCode n)))) #l)
  | spin, l => hl(v(&spinCode) #l)
  | parkBad, l => hl((xchg(#l, v(&badCode))) #l)
  | bad, _ => hl(#() #())

/-- The call of a packet at the slot is a base step to its entry. -/
theorem code_baseStep (p : Pkt) (l : Loc) (σ : State) :
    HeapLang.BaseStep hl(v(&p.code) #l) σ [] (p.enter l) σ [] := by
  rcases p with _ | (_ | n) | _ | _ | _ <;> exact .betaS _ _ _ _ _ _ rfl

/-- The call of a packet at the slot is a pure step to its entry. -/
theorem code_step (p : Pkt) (l : Loc) : hl(v(&p.code) #l) -ᵖ-> p.enter l := by
  rcases p with _ | (_ | n) | _ | _ | _ <;>
    exact PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

end Pkt

/-! ## The setting -/

/-- The base algebra: the heap, and no further ghost state. -/
abbrev SlotBase : Type := HeapCam Loc (Option Val) × Unit

/-- The propositions: the tower at the rank type `I` over the heap, with the application labels
`U`. -/
abbrev SProp (I : Type) [Rank I] (U : Type → Type) : Type := IProp I SlotBase U

/-- The intended class `D`: the returning peer, the relays, the spinner. -/
def Good : Pkt → Prop
  | .ret | .relay _ | .spin => True
  | .parkBad | .bad => False

/-- The tests `T`: the returning peer. -/
def Tests (p : Pkt) : Prop := p = .ret

variable {I : Type} [Rank I] {U : Type → Type}

section Defs

variable (S : NSet (IName I)) (D : (r : I) → U (Carrier SlotBase U r) → SProp I U)
  (N : Name → Prop) (s : Loc)

/-- The contract `R(p, v)`. -/
def Runs (p v : Pkt) : Prop :=
  ⊢ s ↦ v.code -∗ wp S (dec D) S hl(v(&p.code) #s) (fun _ => iprop(True))

/-- The contextual contract. -/
def Ctx (X : Pkt → Prop) : Pkt → Prop := passes (Runs S D s) X

/-- The body of the slot invariant. -/
abbrev slotBody (J : Pkt → Prop) : SProp I U := iprop(∃ q : Pkt, s ↦ q.code ∗ ⌜J q⌝)

/-- The slot invariant. -/
abbrev slotInv (J : Pkt → Prop) : SProp I U := invP N (slotBody s J)

/-- The contract under the invariant. -/
def Rel (J : Pkt → Prop) (p : Pkt) : Prop :=
  ⊢ slotInv N s J -∗ wp S (dec D) S hl(v(&p.code) #s) (fun _ => iprop(True))

end Defs

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier SlotBase U r) → SProp I U}
  {N : Name → Prop} {s : Loc}

/-- Allocation of the slot invariant. -/
theorem slotInv_alloc (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) {E : NSet (IName I)} {J : Pkt → Prop} :
    slotBody (I := I) (U := U) s J ⊢ fupd S (dec D) E E (slotInv N s J) :=
  invP_alloc (D := D) hN hNS

/-- The accessor of the slot invariant. -/
theorem slotInv_acc {E : NSet (IName I)} {J : Pkt → Prop}
    (hNS : NSet.Subset (nspace Rank.zero N) S) (hNE : NSet.Subset (nspace Rank.zero N) E) :
    slotInv N s J ⊢ fupd S (dec D) E (NSet.diff E (nspace Rank.zero N))
      iprop(slotBody s J ∗
        (slotBody s J -∗ fupd S (dec D) (NSet.diff E (nspace Rank.zero N)) E emp)) :=
  invP_acc (D := D) hNS hNE

/-! ## Composition -/

variable (S s) in
/-- The coinduction hypothesis of composition. -/
abbrev composeHyp : NSet (IName I) × Exp × (Val → SProp I U) → SProp I U := fun a =>
  iprop(∃ p v : Pkt, ⌜Good p ∧ Good v⌝ ∗ ⌜a = (S, p.enter s, fun _ => iprop(True))⌝ ∗
    s ↦ v.code)

theorem composeHyp_pwp (a : NSet (IName I) × Exp × (Val → SProp I U)) :
    composeHyp S s a ⊢ pwp S (dec D) (composeHyp S s) a.1 a.2.1 a.2.2 := by
  iintro ⟨%p, %v, %hpv, %ha, Hs⟩
  subst ha
  rcases p with _ | (_ | n) | _ | _ | _ <;> dsimp only [Pkt.enter]
  · hl_bind
    iapply wp_xchg $$ Hs
    iintro Hs
    iapply pwp_pure_step_coind (Pkt.code_step v s)
    iexists v, .ret
    isplitr
    · ipureintro; exact ⟨hpv.2, trivial⟩
    isplitr
    · ipureintro; rfl
    · iexact Hs
  · iapply pwp_value
    itrivial
  · hl_bind
    iapply wp_xchg $$ Hs
    iintro Hs
    iapply pwp_pure_step_coind (Pkt.code_step v s)
    iexists v, .relay n
    isplitr
    · ipureintro; exact ⟨hpv.2, trivial⟩
    isplitr
    · ipureintro; rfl
    · iexact Hs
  · iapply pwp_pure_step_coind (Pkt.code_step .spin s)
    iexists .spin, v
    isplitr
    · ipureintro; exact ⟨trivial, hpv.2⟩
    isplitr
    · ipureintro; rfl
    · iexact Hs
  · exact absurd hpv.1 id
  · exact absurd hpv.1 id

/-- Composition for one pair. -/
theorem runs_of_good {p v : Pkt} (hp : Good p) (hv : Good v) : Runs S D s p v := by
  unfold Runs
  iintro Hs
  iapply wp_pure_step (Pkt.code_step p s)
  iapply wp_pcoind (X := composeHyp S s) composeHyp_pwp
  iexists p, v
  isplitr
  · ipureintro; exact ⟨hp, hv⟩
  isplitr
  · ipureintro; rfl
  · iexact Hs

/-- Composition. -/
theorem good_le_ctx_good : Good ≤ Ctx S D s Good := fun _ hp _ hv => runs_of_good hp hv

/-- The contextual contract is antitone. -/
theorem antitone_ctx : Antitone (Ctx S D s) := Lattice.antitone_passes _

/-! ## Testing -/

/-- Adequacy from the slot alone. -/
theorem notStuck_of_wp_pointsTo {e : Exp} {w : Val} {Φ : Val → SProp I U}
    (he : ⊢ s ↦ w -∗ wp S (dec D) S e Φ) {es' : List Exp} {σ' : State}
    (hsteps : ([e], cellState s w) -·->ₜₚ* (es', σ')) : ∀ e' ∈ es', NotStuck (e', σ') := by
  obtain ⟨b, hb, hinit⟩ := exists_heap_init_one (I := I) (G := Unit) (U := U)
    (heapOf_cellState_self s w)
  refine wp_progress (S := S) (d := dec D) (Φ := Φ) hb (hinit.trans ?_) hsteps
  iintro ⟨HSI, Hs⟩
  imodintro
  isplitl [HSI]
  · iexact HSI
  · iapply he
    iexact Hs

/-- A call of a packet at the slot, as the last step of an execution. -/
theorem erasedSteps_call {e₀ : Exp} {σ₀ σ : State} {p : Pkt}
    (h : ([e₀], σ₀) -·->ₜₚ* ([hl(v(&p.code) #s)], σ)) : ([e₀], σ₀) -·->ₜₚ* ([p.enter s], σ) :=
  erasedSteps_tail_baseStep_reshape (e := hl(v(&p.code) #s)) h (Pkt.code_baseStep p s σ)

/-- An exchange at the head of an entry, as the last step of an execution. -/
theorem erasedSteps_xchg {e₀ : Exp} {σ₀ σ : State} {w v : Val}
    (h : ([e₀], σ₀) -·->ₜₚ* ([hl((xchg(#s, v(&w))) #s)], σ))
    (hs : heapOf σ s = some (some v)) :
    ([e₀], σ₀) -·->ₜₚ* ([hl(v(&v) #s)], σ.initHeap s 1 (some w)) := by
  have h' := erasedSteps_tail_baseStep_reshape (e := hl((xchg(#s, v(&w))) #s)) h
    (.xchgS s v w σ hs)
  exact h'

theorem not_runs_bad (v : Pkt) : ¬Runs S D s .bad v := fun h =>
  not_notStuck_app_lit (notStuck_of_wp_pointsTo h (erasedSteps_call (p := .bad) .refl) _
    List.mem_cons_self)

theorem not_runs_parkBad_ret : ¬Runs S D s .parkBad .ret := fun h =>
  not_notStuck_app_lit (notStuck_of_wp_pointsTo h
    (erasedSteps_call (p := .bad) (erasedSteps_xchg (erasedSteps_call (p := .ret)
      (erasedSteps_xchg (erasedSteps_call (p := .parkBad) .refl)
        (heapOf_cellState_self s retCode))) (heapOf_initHeap_one_self _ _ _))) _
    List.mem_cons_self)

theorem not_runs_ret_bad : ¬Runs S D s .ret .bad := fun h =>
  not_notStuck_app_lit (notStuck_of_wp_pointsTo h
    (erasedSteps_call (p := .bad) (erasedSteps_xchg (erasedSteps_call (p := .ret) .refl)
      (heapOf_cellState_self s badCode))) _ List.mem_cons_self)

theorem tests_le_good : Tests ≤ Good := fun _ h => h ▸ trivial

theorem ctx_tests_le_good : Ctx S D s Tests ≤ Good
  | .ret, _ | .relay _, _ | .spin, _ => trivial
  | .parkBad, h => not_runs_parkBad_ret (h .ret rfl)
  | .bad, h => not_runs_bad .ret (h .ret rfl)

theorem anchored_good : Anchored (Ctx S D s) Tests Good :=
  ⟨tests_le_good, good_le_ctx_good, ctx_tests_le_good⟩

theorem good_eq_ctx_good : Good = Ctx S D s Good := anchored_good.eq_apply antitone_ctx

theorem good_eq_ctx_tests : Good = Ctx S D s Tests := anchored_good.eq_apply_anchor antitone_ctx

theorem eq_good_of_eq_ctx {X : Pkt → Prop} (hret : X .ret) (hX : X = Ctx S D s X) : X = Good :=
  anchored_good.eq_of_eq_apply antitone_ctx (fun _ h => h ▸ hret) hX

/-! ## The spinner is admissible as a test, but not sufficient -/

theorem wp_spin {E : NSet (IName I)} {Φ : Val → SProp I U} :
    ⊢ wp S (dec D) E hl(v(&spinCode) #s) Φ := by
  refine Entails.trans (pure_intro (P := iprop(emp))
    (rfl : hl(v(&spinCode) #s) = hl(v(&spinCode) #s)))
    (wp_coind (X := fun a => iprop(⌜a.2.1 = hl(v(&spinCode) #s)⌝)) ?_)
  rintro ⟨E, e, Φ⟩
  iintro %he
  subst he
  iapply wpPre_pure_step (Pkt.code_step .spin s)
  ipureintro
  rfl

theorem runs_parkBad_spin : Runs S D s .parkBad .spin := by
  unfold Runs
  iintro Hs
  iapply wp_pure_step (Pkt.code_step .parkBad s)
  dsimp only [Pkt.enter]
  hl_bind
  iapply wp_xchg $$ Hs
  iintro -
  iapply wp_spin

theorem not_ctx_spin_le_good : ¬Ctx S D s (· = .spin) ≤ Good := fun h =>
  h .parkBad fun _ hv => hv ▸ runs_parkBad_spin

/-! ## The contract under the invariant -/

variable (S N s) in
/-- The coinduction hypothesis of composition under the invariant. -/
abbrev relHyp : NSet (IName I) × Exp × (Val → SProp I U) → SProp I U := fun a =>
  iprop(∃ p : Pkt, ⌜Good p⌝ ∗ ⌜a = (S, p.enter s, fun _ => iprop(True))⌝ ∗ slotInv N s Good)

theorem relHyp_pwp (hNS : NSet.Subset (nspace Rank.zero N) S)
    (a : NSet (IName I) × Exp × (Val → SProp I U)) :
    relHyp S N s a ⊢ pwp S (dec D) (relHyp S N s) a.1 a.2.1 a.2.2 := by
  iintro ⟨%p, %hp, %ha, #Hinv⟩
  subst ha
  rcases p with _ | (_ | n) | _ | _ | _ <;> dsimp only [Pkt.enter]
  · hl_bind
    imod slotInv_acc (D := D) hNS hNS $$ Hinv with ⟨⟨%q, Hs, %hq⟩, Hclose⟩
    iapply wp_xchg $$ Hs
    iintro Hs
    imod Hclose $$ [Hs]
    · iexists .ret
      isplitl [Hs]
      · iexact Hs
      · ipureintro; trivial
    imodintro
    iapply pwp_pure_step_coind (Pkt.code_step q s)
    iexists q
    isplitr
    · ipureintro; exact hq
    isplitr
    · ipureintro; rfl
    · iexact Hinv
  · iapply pwp_value
    itrivial
  · hl_bind
    imod slotInv_acc (D := D) hNS hNS $$ Hinv with ⟨⟨%q, Hs, %hq⟩, Hclose⟩
    iapply wp_xchg $$ Hs
    iintro Hs
    imod Hclose $$ [Hs]
    · iexists .relay n
      isplitl [Hs]
      · iexact Hs
      · ipureintro; trivial
    imodintro
    iapply pwp_pure_step_coind (Pkt.code_step q s)
    iexists q
    isplitr
    · ipureintro; exact hq
    isplitr
    · ipureintro; rfl
    · iexact Hinv
  · iapply pwp_pure_step_coind (Pkt.code_step .spin s)
    iexists .spin
    isplitr
    · ipureintro; trivial
    isplitr
    · ipureintro; rfl
    · iexact Hinv
  · exact absurd hp id
  · exact absurd hp id

theorem rel_of_good (hNS : NSet.Subset (nspace Rank.zero N) S) {p : Pkt} (hp : Good p) :
    Rel S D N s Good p := by
  unfold Rel
  iintro #Hinv
  iapply wp_pure_step (Pkt.code_step p s)
  iapply wp_pcoind (X := relHyp S N s) (relHyp_pwp hNS)
  iexists p
  isplitr
  · ipureintro; exact hp
  isplitr
  · ipureintro; rfl
  · iexact Hinv

theorem good_le_rel_good (hNS : NSet.Subset (nspace Rank.zero N) S) :
    Good ≤ Rel S D N s Good := fun _ => rel_of_good hNS

theorem rel_le_ctx (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) (J : Pkt → Prop) :
    Rel S D N s J ≤ Ctx S D s J := by
  intro p hp v hv
  unfold Rel at hp
  unfold Runs
  iintro Hs
  imod slotInv_alloc (D := D) (J := J) hN hNS $$ [Hs] with #Hinv
  · iexists v
    isplitl [Hs]
    · iexact Hs
    · ipureintro; exact hv
  iapply hp
  iexact Hinv

theorem rel_good_eq_good (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) : Rel S D N s Good = Good :=
  anchored_good.eq_of_le_of_le_apply antitone_ctx (good_le_rel_good hNS) (rel_le_ctx hN hNS Good)

theorem slotBody_good_unfold (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) :
    slotBody s Good ⊣⊢ (iprop(∃ q : Pkt, s ↦ q.code ∗ ⌜⊢ slotInv N s Good -∗
      wp S (dec D) S hl(v(&q.code) #s) (fun _ => iprop(True))⌝) : SProp I U) := by
  have h : ∀ q, Good q ↔ Rel S D N s Good q := fun q => by rw [rel_good_eq_good hN hNS]
  exact ⟨exists_mono fun q => sep_mono_right (pure_mono (h q).1),
    exists_mono fun q => sep_mono_right (pure_mono (h q).2)⟩

/-! ## Uniqueness -/

theorem rel_spin (J : Pkt → Prop) : Rel S D N s J .spin := by
  unfold Rel
  iintro -
  iapply wp_spin

theorem rel_relay_zero (J : Pkt → Prop) : Rel S D N s J (.relay 0) := by
  unfold Rel
  iintro -
  iapply wp_pure_step (Pkt.code_step (.relay 0) s)
  dsimp only [Pkt.enter]
  iapply wp_value
  itrivial

theorem rel_relay_succ (hNS : NSet.Subset (nspace Rank.zero N) S) {J : Pkt → Prop}
    (hJ : J ≤ Rel S D N s J) {n : Nat} (hn : J (.relay n)) : Rel S D N s J (.relay (n + 1)) := by
  unfold Rel
  iintro #Hinv
  iapply wp_pure_step (Pkt.code_step (.relay (n + 1)) s)
  dsimp only [Pkt.enter]
  hl_bind
  imod slotInv_acc (D := D) hNS hNS $$ Hinv with ⟨⟨%q, Hs, %hq⟩, Hclose⟩
  iapply wp_xchg $$ Hs
  iintro Hs
  imod Hclose $$ [Hs]
  · iexists .relay n
    isplitl [Hs]
    · iexact Hs
    · ipureintro; exact hn
  imodintro
  have hq' := hJ q hq
  unfold Rel at hq'
  iapply hq'
  iexact Hinv

theorem eq_good_of_eq_rel (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) {J : Pkt → Prop} (hJ : J = Rel S D N s J)
    (hret : J .ret) : J = Good := by
  refine Lattice.le_antisymm ?_ ?_
  · exact Lattice.le_trans (Lattice.le_of_eq hJ) (Lattice.le_trans (rel_le_ctx hN hNS J)
      (Lattice.le_trans (antitone_ctx fun p (h : p = .ret) => h ▸ hret) ctx_tests_le_good))
  · have hrel : ∀ p, Rel S D N s J p → J p := fun p h => (congrFun hJ p).mpr h
    have hrelay : ∀ n, J (.relay n) := fun n => by
      induction n with
      | zero => exact hrel _ (rel_relay_zero J)
      | succ n ih => exact hrel _ (rel_relay_succ hNS (Lattice.le_of_eq hJ) ih)
    intro p hp
    match p, hp with
    | .ret, _ => exact hret
    | .relay n, _ => exact hrelay n
    | .spin, _ => exact hrel _ (rel_spin J)

/-! ## Neither monotone nor antitone -/

theorem slotInv_adequacy (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) {J : Pkt → Prop} {e : Exp}
    {Φ : Val → SProp I U} {x : Pkt} {w : Val} {es' : List Exp} {σ' : State}
    (he : ⊢ slotInv N s J -∗ wp S (dec D) S e Φ) (hx : J x)
    (hsteps : ([e], cellState s x.code) -·->ₜₚ* (es', σ'))
    (hw : heapOf σ' s = some (some w)) : ∃ q, J q ∧ q.code = w := by
  obtain ⟨b, hb, hinit⟩ := exists_heap_init_one (I := I) (G := Unit) (U := U)
    (heapOf_cellState_self s x.code)
  refine wp_invariance (S := S) (d := dec D) (Φ := Φ) (E := NSet.diff S (nspace Rank.zero N))
    hb (hinit.trans ?_) hsteps
  iintro ⟨HSI, Hs⟩
  imod slotInv_alloc (D := D) (J := J) hN hNS $$ [Hs] with #Hinv
  · iexists x
    isplitl [Hs]
    · iexact Hs
    · ipureintro; exact hx
  imodintro
  isplitl [HSI]
  · iexact HSI
  isplitr
  · iapply he
    iexact Hinv
  iintro HSI
  imod slotInv_acc (D := D) hNS hNS $$ Hinv with ⟨⟨%q, Hs, %hq⟩, -⟩
  ihave %hsq := HeapG.pointsTo_lookup $$ [HSI Hs]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hs
  imodintro
  ipureintro
  rw [hw] at hsq
  exact ⟨q, hq, (Option.some.inj (Option.some.inj hsq)).symm⟩

theorem retCode_ne_relayCode_zero : retCode ≠ relayCode 0 := by
  intro h
  unfold retCode relayCode at h
  injection h with h
  cases h

theorem not_rel_tests_relay_one (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) : ¬Rel S D N s Tests (.relay 1) := fun h => by
  obtain ⟨q, hq, hcode⟩ := slotInv_adequacy (x := .ret) hN hNS h rfl
    (erasedSteps_xchg (erasedSteps_call (p := .relay 1) .refl) (heapOf_cellState_self s retCode))
    (heapOf_initHeap_one_self _ _ _)
  subst hq
  exact retCode_ne_relayCode_zero hcode

theorem not_monotone_rel (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) : ¬Monotone (Rel S D N s) := fun hmono =>
  not_runs_ret_bad (rel_le_ctx hN hNS (fun _ => True) .ret
    (hmono (x := Good) (y := fun _ => True) (fun _ _ => trivial) .ret (rel_of_good hNS trivial))
    .bad trivial)

theorem not_antitone_rel (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) : ¬Antitone (Rel S D N s) := fun hanti =>
  not_rel_tests_relay_one hN hNS (hanti tests_le_good (.relay 1) (rel_of_good hNS trivial))

/-! ## Deposit and resumption -/

theorem wp_switch (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) {E : NSet (IName I)}
    (hNE : NSet.Subset (nspace Rank.zero N) E) {p : Pkt} {Φ : Val → SProp I U} :
    ⊢ slotInv N s Good -∗ ⌜Rel S D N s Good p⌝ -∗
      (∀ q : Pkt, ⌜Rel S D N s Good q⌝ -∗ Φ q.code) -∗
        wp S (dec D) E hl(xchg(#s, v(&p.code))) Φ := by
  have hRel := rel_good_eq_good (S := S) (D := D) (N := N) (s := s) hN hNS
  iintro #Hinv %hp HΦ
  imod slotInv_acc (D := D) hNS hNE $$ Hinv with ⟨⟨%q, Hs, %hq⟩, Hclose⟩
  iapply wp_xchg $$ Hs
  iintro Hs
  imod Hclose $$ [Hs]
  · iexists p
    isplitl [Hs]
    · iexact Hs
    · ipureintro; exact (congrFun hRel p).mp hp
  imodintro
  iapply HΦ
  ipureintro
  exact (congrFun hRel q).mpr hq

theorem wp_switch_ctx (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) {E : NSet (IName I)}
    (hNE : NSet.Subset (nspace Rank.zero N) E) {p : Pkt} {Φ : Val → SProp I U} :
    ⊢ slotInv N s Good -∗ ⌜Ctx S D s Good p⌝ -∗
      (∀ q : Pkt, ⌜Ctx S D s Good q⌝ -∗ Φ q.code) -∗
        wp S (dec D) E hl(xchg(#s, v(&p.code))) Φ := by
  have h : Ctx S D s Good = Rel S D N s Good :=
    good_eq_ctx_good.symm.trans (rel_good_eq_good hN hNS).symm
  rw [h]
  exact wp_switch hN hNS hNE

/-! ## A client -/

/-- Two threads exchanging through one slot. -/
def client : Exp :=
  hl(let s := ref(v(&Pkt.ret.code)); fork(v(&(Pkt.relay 3).code) s); (xchg(s, v(&Pkt.ret.code))) s)

theorem client_wp (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) :
    ⊢ wp S (dec D) S client (fun _ => iprop(True)) := by
  unfold client
  hl_pures
  hl_bind
  iapply wp_alloc
  iintro %l Hl
  hl_pures
  imod slotInv_alloc (D := D) (s := l) (J := Good) hN hNS $$ [Hl] with #Hinv
  · iexists .ret
    isplitl [Hl]
    · iexact Hl
    · ipureintro; trivial
  hl_bind
  iapply wp_fork
  · have h3 := rel_of_good (S := S) (D := D) (N := N) (s := l) hNS (p := .relay 3) trivial
    unfold Rel at h3
    iapply h3
    iexact Hinv
  · hl_pures
    hl_bind
    iapply wp_switch (p := .ret) hN hNS hNS $$ Hinv
    · ipureintro; exact rel_of_good hNS trivial
    · iintro %q %hq
      unfold Rel at hq
      iapply hq
      iexact Hinv

/-- No application labels. -/
abbrev NoLabels : Type → Type := fun _ => Empty

/-- The decoder of the closed instance: there is no application label to interpret. -/
def noLabelDec : (r : Nat) → NoLabels (Carrier SlotBase NoLabels r) → SProp Nat NoLabels :=
  fun _ u => nomatch u

theorem client_safe (es' : List Exp) (σ' : State)
    (hsteps : ([client], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  refine (wp_adequacy (S := NSet.univ) (d := dec noLabelDec)
    (b := ((HeapCam.auth (heapOf default), unit) : SlotBase)) (φ := fun _ => True)
    ⟨HeapCam.auth_valid _, unit_valid⟩ ?_ es' σ' hsteps).1
  iintro Hσ
  imodintro
  isplitl [Hσ]
  · rw [stateInterp_eq, heapInterp_eq]
    iexact Hσ
  · iapply client_wp (N := fun _ => True) exists_not_mem nspace_subset_univ

/-! ## A resumption in non-tail position -/

/-- A closure that resumes its peer in non-tail position. -/
def nonTailCode : Val := hl_val(λ s, (xchg(s, v(&retCode))) s; #() #())

theorem not_wp_nonTail_relay_zero :
    ¬(⊢ s ↦ relayCode 0 -∗ wp S (dec D) S hl(v(&nonTailCode) #s) (fun _ => iprop(True))) := by
  intro h
  have h₁ := erasedSteps_tail_baseStep_reshape (e := hl(v(&nonTailCode) #s))
    (σ₀ := cellState s (relayCode 0)) .refl
    (.betaS _ _ _ _ hl((λ _, #() #()) ((xchg(#s, v(&retCode))) #s)) _ rfl)
  have h₂ := erasedSteps_tail_baseStep_reshape
    (e := hl((λ _, #() #()) ((xchg(#s, v(&retCode))) #s))) h₁
    (.xchgS s (relayCode 0) retCode _ (heapOf_cellState_self s _))
  have h₃ := erasedSteps_tail_baseStep_reshape (e := hl((λ _, #() #()) (v(&(relayCode 0)) #s))) h₂
    (Pkt.code_baseStep (.relay 0) s _)
  have h₄ := erasedSteps_tail_baseStep_reshape (e := hl((λ _, #() #()) #())) h₃ (.recS _ _ _ _)
  have h₅ := erasedSteps_tail_baseStep_reshape (e := hl(v(λ _, #() #()) #())) h₄
    (.betaS _ _ _ _ _ _ rfl)
  exact not_notStuck_app_lit (notStuck_of_wp_pointsTo h h₅ _ List.mem_cons_self)

end SlotContract
end NoStepIndex

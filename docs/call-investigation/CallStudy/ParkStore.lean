import CallStudy.ParkSwitch
import NoStepIndex.Model.Inv.Limits

/-! # Parked resources: a pool inside the state interpretation

`Park.lean` stores proofs of a weakest precondition in a pool that the adequacy proof keeps. This
file stores *resources*, in particular masked updates at the bound of the program, which fit in no
invariant that the program can open (`not_fits_fupd`). Nothing new is needed: the pool is a part of
the state interpretation, and the judgment `pwp` and its adequacy theorem are the package's own.

**The general part.** `supd S P` is an update that may use the state interpretation `S`. It runs at
the start of a physical step (`wpPre_supd`, `pwp_supd`). `withPool S tk res` is `S` with a table of
contracts and the resources of its unspent entries. A resource goes in for a fresh token (`deposit`)
and comes out for its token (`withdraw`); both are state updates. The state interpretation has no
rank, so the contents of the pool have none either.

**The example.** Two threads. Thread A owns a key; an invariant holds `free ∨ key`. A deposits the
update "open the invariant, leave the key, take `free`" and stores the token, which is first-order,
in an invariant of rank zero. Thread B finds the token, withdraws the update, runs it on behalf of
A, and its next instruction is safe only because of `free`. `safe` is by `pwp_adequacy`;
`bad_flag` is the negative control.

**What the pool cannot hold.**

- *A proof of the judgment.* `pwp` is defined from the instance `ProgramG`, hence from the state
  interpretation, hence from `res`. With `res φ := ∀ x, interp φ x -∗ pwp x` the definition of the
  state interpretation would mention itself. It is no fixed point of a monotone functional either:
  a weakest precondition takes the state interpretation as a hypothesis and returns it, so the
  state interpretation occurs in `pwp` on both sides of a wand. Parked proofs avoid this: their
  pool is outside the state interpretation, and the judgment mentions only the tokens.
- *A use of the pool itself.* `supd (withPool S tk res)` is defined after `res`. A second pool above
  the first is possible: `withPool (withPool S tk res) tk' res'`, where `res'` may mention state
  updates of the first pool, since these are state updates of the second (`supd_withPool`). The
  tower may be as high as one likes; every pool speaks of those below it only.

**The state is necessary.** A deposit is no masked update: `not_deposit_fupd`. So a resource can be
deposited or withdrawn only where a proof holds the state interpretation, that is, at an expression
that takes a step. But the step does not have to be *finished*: a deposit, its withdrawal and any
number of further state updates run before one instruction (`supd_bind`). No guard is needed, for
running a resource proves no weakest precondition.

**A persistent pool is sound**, with nothing to guard (`persistentDeposit`, `persistentWithdraw`):
`res` cannot mention the pool, so an entry cannot call itself through its token. -/
noncomputable section
namespace NoStepIndex.CallStudy.ParkStore
open Iris BI Iris.ProofMode Iris.Std Iris.Std.LawfulSet ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)
open Ordinals Park
open ParkSwitch (NatMap tokens tokens_empty)

/-! ## State updates, for every language -/

section StateUpdate
variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
variable {State : Type _} {S : State → iProp B GF} {P Q R : iProp B GF}

/-- A state update: from the state interpretation `S`, at any state, `P`. The physical state does
not change. It is a basic update; a masked update composes with it (`wpPre_supd`). -/
def supd (S : State → iProp B GF) (P : iProp B GF) : iProp B GF :=
  iprop(∀ σ, S σ -∗ |==> (S σ ∗ P))

theorem bupd_supd : (|==> P) ⊢ supd S P := by
  unfold supd
  iintro H %σ Hσ
  imod H
  imodintro
  iframe Hσ H

theorem supd_intro : P ⊢ supd S P := BIUpdate.intro.trans bupd_supd

/-- State updates compose, with no step between them. -/
theorem supd_bind : supd S P ∗ (P -∗ supd S Q) ⊢ supd S Q := by
  unfold supd
  iintro ⟨H, Hk⟩ %σ Hσ
  imod H $$ %σ Hσ with ⟨Hσ, HP⟩
  iapply Hk $$ HP %σ Hσ

theorem supd_mono (h : P ⊢ Q) : supd S P ⊢ supd S Q :=
  forall_mono fun _ => wand_mono_right (BIUpdate.mono (sep_mono_right h))

end StateUpdate

section StepRule
variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J : CallSpec B GF Expr Val} {W r g : Conf B GF Expr Val → iProp B GF} {E : NSet Name}
  {e : Expr} {Φ : Val → iProp B GF} {P : iProp B GF}

/-- **A state update runs at a physical step**: it holds for one step of any family `W`. -/
theorem wpPre_supd (he : toVal e = none) :
    supd stateInterp P ∗ (P -∗ wpPre β d W (E, e, Φ)) ⊢ wpPre β d W (E, e, Φ) := by
  rw [wpPre_of_toVal_none he]
  unfold supd
  iintro ⟨H, Hk⟩ %σ Hσ
  imod H $$ %σ Hσ with ⟨Hσ, HP⟩
  iapply Hk $$ HP %σ Hσ

/-- The rule for the weakest precondition against any call specification `J` under which `e` is not
a call, so that `e` takes a step of its own. Two restrictions are essential.

- *`e` is not a call.* A call hands `J.spec` to whoever verified the callee; no state interpretation
  is at hand there, so the update has nothing to run on.
- *The premise has no hypothesis usable at once*: it is `gwp … ⊥ g`. A hypothesis in the first place
  is an arbitrary family, not a step. The conclusion may have any `r`. -/
theorem gwp_supd (he : toVal e = none) (hJ : ∀ W, J.call W (E, e, Φ) ⊢ False) :
    supd stateInterp P ∗ (P -∗ pwp β d J g E e Φ) ⊢ gwp β d J r g E e Φ := by
  have h : pwp β d J g E e Φ ⊢ wpPre β d (gwpConf β d J g g) (E, e, Φ) :=
    (pwp_unfold.1.trans wpStep_elim).trans <|
      (fupd_mono (or_elim .rfl ((hJ _).trans false_elim))).trans fupd_wpPre
  exact ((sep_mono_right (wand_mono_right h)).trans (wpPre_supd he)).trans wpPre_gwp

/-- The rule for a closed program. -/
theorem pwp_supd (he : toVal e = none) :
    supd stateInterp P ∗ (P -∗ pwp β d ∅ g E e Φ) ⊢ pwp β d ∅ g E e Φ :=
  gwp_supd he fun _ => CallSpec.call_empty _

end StepRule

/-! ## The pool -/

section Pool
variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
variable {State : Type _} {K : Type}

/-- What the pool holds for an entry: its resource or, once it is withdrawn, its token. -/
def held (tk : Tokens B GF K) (res : K → iProp B GF) (n : Nat) : K × Bool → iProp B GF
  | (φ, true) => tk.tok n φ
  | (φ, false) => res φ

/-- The table of contracts, each marked when it is withdrawn, and the resources. -/
def pool (tk : Tokens B GF K) (res : K → iProp B GF) : iProp B GF :=
  iprop(∃ T : List (K × Bool), tk.auth (T.map Prod.fst) ∗ [∗list] n ↦ p ∈ T, held tk res n p)

/-- The state interpretation `S`, extended with a pool. -/
abbrev withPool (S : State → iProp B GF) (tk : Tokens B GF K) (res : K → iProp B GF) :
    State → iProp B GF := fun σ => iprop(S σ ∗ pool tk res)

variable {S : State → iProp B GF} {tk : Tokens B GF K} {res : K → iProp B GF} {n : Nat} {φ : K}
  {P : iProp B GF}

theorem pool_empty : tk.auth [] ⊢ pool tk res := by
  unfold pool
  iintro H
  iexists []
  isplitl [H]
  · rw [List.map_nil]
    iexact H
  · iapply BigSepL.bigSepL_nil.2
    iempintro

theorem pool_deposit : pool tk res ∗ res φ ⊢ |==> (pool tk res ∗ ∃ n, tk.tok n φ) := by
  unfold pool
  iintro ⟨⟨%T, Ha, Hp⟩, H⟩
  imod tk.alloc _ φ $$ Ha with ⟨Ha, Ht⟩
  imodintro
  isplitr [Ht]
  · iexists T ++ [(φ, false)]
    isplitl [Ha]
    · rw [List.map_append, List.map_cons, List.map_nil]
      iexact Ha
    · iapply BigSepL.bigSepL_snoc.2
      iframe Hp
      unfold held
      iexact H
  · iexists _
    iexact Ht

/-- A withdrawal changes no ghost state: it exchanges the token for the resource. -/
theorem pool_withdraw : pool tk res ∗ tk.tok n φ ⊢ pool tk res ∗ res φ := by
  unfold pool
  iintro ⟨⟨%T, Ha, Hp⟩, Ht⟩
  icases tk.lookup _ n φ $$ [$Ha $Ht] with %hn
  rw [List.getElem?_map, Option.map_eq_some_iff] at hn
  obtain ⟨⟨ψ, b⟩, hn, rfl⟩ := hn
  icases (BigSepL.bigSepL_lookup_acc hn).1 $$ Hp with ⟨He, Hc⟩
  cases b with
  | true =>
    unfold held
    iapply false_elim
    iapply tk.excl n _ _ $$ [$Ht $He]
  | false =>
    have hm : (T.set n (ψ, true)).map Prod.fst = T.map Prod.fst := by
      obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hn
      rw [List.map_set]
      have e : (T.map Prod.fst)[n]'(by simpa using hl) = ψ := by simp [he]
      exact e ▸ List.set_getElem_self _
    ihave Hp := Hc $$ %(ψ, true) [Ht]
    · unfold held
      iexact Ht
    isplitr [He]
    · iexists T.set n (ψ, true)
      isplitl [Ha]
      · rw [hm]
        iexact Ha
      · iexact Hp
    · unfold held
      iexact He

/-- **Deposit**: any resource goes into the pool, for a fresh token. No rank is asked of it. -/
theorem deposit : res φ ⊢ supd (withPool S tk res) iprop(∃ n, tk.tok n φ) := by
  unfold supd withPool
  iintro H %σ ⟨Hσ, Hp⟩
  imod pool_deposit $$ [$Hp $H] with ⟨Hp, Ht⟩
  imodintro
  iframe Hσ Hp Ht

/-- **Withdrawal**: a token turns back into the resource. -/
theorem withdraw : tk.tok n φ ⊢ supd (withPool S tk res) (res φ) := by
  unfold supd withPool
  iintro Ht %σ ⟨Hσ, Hp⟩
  icases pool_withdraw $$ [$Hp $Ht] with ⟨Hp, H⟩
  imodintro
  iframe Hσ Hp H

/-- A state update of `S` is one of `S` with a pool. So pools can be stacked, and the resources of
an upper pool may be state updates of a lower one. -/
theorem supd_withPool : supd S P ⊢ supd (withPool S tk res) P := by
  unfold supd withPool
  iintro H %σ ⟨Hσ, Hp⟩
  imod H $$ %σ Hσ with ⟨Hσ, H⟩
  imodintro
  iframe Hσ Hp H

/-! ### A persistent pool -/

/-- Ghost state for a table of duplicable entries. -/
structure PersistentTokens (B : Type) [UCMRA B] (GF : Type 1 → Type 1) [∀ X, UCMRA (GF X)]
    (K : Type) where
  auth : List K → iProp B GF
  tok : Nat → K → iProp B GF
  persistent : ∀ n φ, Persistent (tok n φ)
  alloc : ∀ T φ, auth T ⊢ |==> (auth (T ++ [φ]) ∗ tok T.length φ)
  lookup : ∀ T n φ, auth T ∗ tok n φ ⊢ ⌜T[n]? = some φ⌝

/-- The persistent tokens of a ghost map: its elements, with a discarded fraction. The table is that
of `tokens`. -/
def persistentTokens [GhostMapIn Nat K NatMap B] (γ : GName) : PersistentTokens B GF K where
  auth := (tokens γ : Tokens B GF K).auth
  tok n φ := γ ↪◯MAP[n]{.discard} φ
  persistent _ _ := inferInstance
  alloc T φ := by
    iintro H
    imod (tokens γ : Tokens B GF K).alloc T φ $$ H with ⟨H, Ht⟩
    imod (show (tokens γ : Tokens B GF K).tok T.length φ ⊢ |==> γ ↪◯MAP[T.length]{.discard} φ
      from ghostMapElem_persist) $$ Ht with Ht
    imodintro
    iframe H Ht
  lookup T n φ := by
    change iprop((∃ m : NatMap K, ⌜∀ n, PartialMap.get? m n = T[n]?⌝ ∗ γ ↪●MAP m) ∗
      γ ↪◯MAP[n]{.discard} φ) ⊢ _
    iintro ⟨⟨%m, %hm, H⟩, Ht⟩
    icases ghostMap_lookup $$ [$H $Ht] with %h
    ipureintro
    rw [← hm, h]

/-- The state interpretation with a pool of duplicable resources. Nothing is ever spent. -/
abbrev withPersistentPool (S : State → iProp B GF) (pt : PersistentTokens B GF K)
    (res : K → iProp B GF) : State → iProp B GF :=
  fun σ => iprop(S σ ∗ ∃ T, pt.auth T ∗ [∗list] φ ∈ T, □ res φ)

variable {pt : PersistentTokens B GF K}

theorem persistentDeposit :
    □ res φ ⊢ supd (withPersistentPool S pt res) iprop(∃ n, pt.tok n φ) := by
  unfold supd withPersistentPool
  iintro H %σ ⟨Hσ, %T, Ha, Hp⟩
  imod pt.alloc T φ $$ Ha with ⟨Ha, Ht⟩
  imodintro
  iframe Hσ
  isplitr [Ht]
  · iexists T ++ [φ]
    iframe Ha
    iapply BigSepL.bigSepL_snoc.2
    iframe Hp H
  · iexists _
    iexact Ht

/-- A persistent token gives its resource any number of times. The gain over `□ res φ` itself is
that the token is first-order, and fits in an invariant of the least rank. -/
theorem persistentWithdraw : pt.tok n φ ⊢ supd (withPersistentPool S pt res) iprop(□ res φ) := by
  unfold supd withPersistentPool
  iintro Ht %σ ⟨Hσ, %T, Ha, Hp⟩
  icases pt.lookup T n φ $$ [$Ha $Ht] with %hn
  icases (BigSepL.bigSepL_lookup_acc hn).1 $$ Hp with ⟨#He, Hc⟩
  ihave Hp := Hc $$ %φ He
  have e : T.set n φ = T := by
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hn
    exact List.set_getElem_self hl
  rw [e]
  imodintro
  iframe Hσ He
  iexists T
  iframe Ha Hp

end Pool

/-! ## Limits -/

section Limits
variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF} {K : Type}

/-- Ghost names can be chosen before the program logic is set up: what an initial premise gives
after a basic update, for some `a`, is an initial premise for a fixed `a`. So the state
interpretation may mention a ghost name that is allocated, although `ProgramG` is an instance that
`pwp_adequacy` fixes before its own update. -/
theorem initial_choose {α : Type _} {P : iProp B GF} {Q : α → iProp B GF} (hP : Initial β P)
    (h : P ⊢ |==> ∃ a, Q a) : ∃ a, Initial β (Q a) := by
  obtain ⟨w, hw⟩ := hP
  have h' : iprop(P ∗ pend (below β) ∅ ∗ ownE ⊤) ⊢
      |==> ∃ a, (Q a ∗ pend (below β) ∅ ∗ ownE ⊤) := by
    iintro ⟨HP, HR⟩
    imod h $$ HP with ⟨%a, H⟩
    imodintro
    iexists a
    iframe H HR
  obtain ⟨hv, hf⟩ := Pred.bupd_holds.mp (h' w hw)
  obtain ⟨w', -, hw'⟩ := hf unit (by rw [ORA.unit_right_id]; exact hv)
  obtain ⟨a, ha⟩ := Pred.exists_holds.mp hw'
  exact ⟨a, w', ha⟩

/-- **A deposit needs the state.** No masked update makes a token, for tokens whose empty table can
be allocated. With `deposit` this separates state updates from masked updates, and it shows that
the rule `pwp_supd` fails at a value, whose weakest precondition is a masked update. -/
theorem not_deposit_fupd {tk : Tokens B GF K} (h : Initial β (tk.auth [])) (φ : K) :
    ¬ (⊢ fupd β d ⊤ ⊤ iprop(∃ n, tk.tok n φ)) := fun ht =>
  fupd_soundness_of_holds (β := β) (U := U) (E := ⊤) (φ := False) h <| by
    refine Entails.trans ?_ (BIUpdate.intro.trans (BIUpdate.mono (exists_intro d)))
    iintro Ha
    imod ht with ⟨%n, Ht⟩
    icases tk.lookup [] n φ $$ [$Ha $Ht] with %hn
    cases hn

/-- A state update is not a masked update: `not_deposit_fupd`, for a pool of trivial resources. -/
theorem not_supd_fupd {State : Type _} {S : State → iProp B GF} {tk : Tokens B GF K}
    (h : Initial β (tk.auth [])) (φ : K) :
    ¬ ∀ P, supd (withPool S tk fun _ => iprop(emp)) P ⊢ fupd β d ⊤ ⊤ P := fun ht =>
  not_deposit_fupd (d := d) h φ ((deposit (φ := φ)).trans (ht _))

/-- The hypothesis of `not_deposit_fupd` holds for the tokens of a ghost map. -/
theorem exists_tokens [GhostMapIn Nat K NatMap B] :
    ∃ γ, Initial β ((tokens γ : Tokens B GF K).auth []) := by
  refine initial_choose (initial_ownBase (b := (unit : B)) unit_valid) ?_
  iintro -
  imod ghostMap_alloc_empty (K := Nat) (V := K) (H := NatMap) with ⟨%γ, Ha⟩
  imodintro
  iexists γ
  iapply tokens_empty $$ Ha

/-- An unregistered cell of rank `r` contradicts a world under a bound that contains `r`. A copy of
the private lemma of `Model/Inv/Limits.lean`. -/
theorem fresh_wsat {S : NSet (IName Ordinal.{0})} {r : Ordinal.{0}} {i : Name} (hk : (r, i) ∈ S) :
    ownIn (F := Over U RegF) r (Cells.single i (Cell.fresh : Cell (LabelAt B GF U r))) ∗
      wsat S d ⊢ (False : iProp B GF) := by
  unfold wsat
  iintro ⟨Hf, %l, %hl, Hp, Hl⟩
  by_cases hkl : (r, i) ∈ l
  · icases BigSepL.bigSepL_mem_acc (Φ := wsatEntry d) hkl $$ Hl with ⟨⟨%x, #Ht, -⟩, -⟩
    ihave %hv := (ownOf_op.2.trans ownOf_valid :
      ownIn (F := Over U RegF) r (Cells.single i Cell.fresh) ∗
        ownIn (F := Over U RegF) r (Cells.single i (Cell.tag x)) ⊢ _) $$ [$Hf Ht]
    · unfold tagAt; iexact Ht
    rw [discreteFunSingleton_op_eq, discreteFunSingleton_valid_iff] at hv
    exact (Cell.not_valid_fresh_op_tag x hv).elim
  · have hvalid : pend S (ofList l) ∗
        ownIn (F := Over U RegF) r (Cells.single i (Cell.fresh : Cell (LabelAt B GF U r))) ⊢
          ⌜✓ ((pendAt S (ofList l) r : RegF (LabelAt B GF U r)) • Cells.single i Cell.fresh)⌝ :=
      ownGhostIn_ownIn_valid
    ihave %hv := hvalid $$ [$Hp $Hf]
    have hv' := hv i
    rw [DiscreteFun.op_apply, pendAt_apply_fresh hk (fun h => hkl (mem_ofList.2 h))] at hv'
    simp only [discreteFunSingleton_self] at hv'
    exact (Cell.not_valid_fresh_op_fresh hv').elim

/-- **A masked update at the bound of the program fits in no invariant under that bound**, unless
it is provable from nothing. The package proves this for the postcondition `False`
(`not_fits_fupd_of_rankIn`). -/
theorem not_fits_fupd {E₁ E₂ : NSet Name} {b r : Ordinal.{0}} [RankIn r β] {Q : iProp B GF}
    (hQ : ¬ (⊢ fupd β d E₁ E₂ Q)) (hb : b ≤ r) : ¬ Fits b (fupd β d E₁ E₂ Q) := by
  refine fun h => not_fits_of_point
    (a := Component.inj (Cells.single 0 (Cell.fresh : Cell (LabelAt B GF U r)))) ?_
    (fun hu => hQ (Pred.emp_entails_iff.2 hu)) (h.mono hb)
  refine (?_ : ownIn (F := Over U RegF) r (Cells.single 0 Cell.fresh) ⊢ _) _
    (ownOf_holds_inj
      ((discreteFunSingleton_valid_iff _).2 (valid_op_left Cell.fresh_op_en_valid)))
  unfold fupd
  iintro Hf ⟨Hw, -⟩
  iexfalso
  iapply fresh_wsat (RankIn.mem 0) $$ [$Hf $Hw]

end Limits

/-! ## Helping: the machine -/

/-- Thread A runs `boot`, `publish` and then idles; thread B polls, checks and then idles. -/
inductive Code where
  /-- Start thread B and go on as thread A. -/
  | boot
  /-- Fill the slot. Here A deposits its update. -/
  | publish
  /-- Do nothing, for ever. -/
  | idle
  /-- Wait until the slot is full, and empty it. -/
  | poll
  /-- Stuck unless the flag is set. Here B runs the update of A. -/
  | check
open Code

/-- The slot, full when a request is published, and the flag. -/
structure Mem where
  slot : Bool
  flag : Bool

inductive Step : Code → Mem → Code → Mem → List Code → Prop where
  | boot (s) : Step boot s publish s [poll]
  | publish (b) : Step publish ⟨false, b⟩ idle ⟨true, b⟩ []
  | idle (s) : Step idle s idle s []
  | take (b) : Step poll ⟨true, b⟩ check ⟨false, b⟩ []
  | spin (b) : Step poll ⟨false, b⟩ poll ⟨false, b⟩ []
  | check (s) : Step check ⟨s, true⟩ idle ⟨s, true⟩ []

instance : Language Code Mem Unit Empty where
  primStep p obs q := obs = [] ∧ Step p.1 p.2 q.1 q.2.1 q.2.2
  toVal _ := none
  ofVal w := nomatch w
  coe_of_toVal_eq_some := by intros; contradiction
  toVal_coe w := nomatch w
  val_stuck _ := rfl

instance : Inhabited Mem := ⟨⟨false, true⟩⟩

theorem idle_step : idle -ᵖ-> idle where
  safe σ := ⟨_, _, _, rfl, Step.idle σ⟩
  deterministic s := by obtain ⟨rfl, s⟩ := s; cases s; exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Ghost state -/

/-- The only contract of the pool: the update that takes `free` out of its invariant. -/
inductive Contract where
  | takeFree

abbrev Base : Type := HeapR Nat Unit NatMap × GenMap (GhostMapR Nat Contract NatMap)
abbrev GF : Type 1 → Type 1 := Over NativeOnly RegF
abbrev WProp := iProp Base GF

abbrev bound : Bound Ordinal.{0} := .rank (Rank.succ Rank.zero)
abbrev D : Label Ordinal.{0} Base GF NativeOnly → WProp := dec nativeOnlyInterp
abbrev post : Empty → WProp := fun w => nomatch w

abbrev own (l : Nat) : WProp := pointsTo l (.own 1) ()
abbrev slotIs (s : Bool) : WProp := own (if s then 1 else 0)

/-- It excludes the bad flag. -/
abbrev free : WProp := own 2

/-- The private resource of thread A: the right to take `free`. -/
abbrev key : WProp := own 3

/-- The right to fill the slot, which is used once. -/
abbrev turn : WProp := own 4

theorem exclusive (l : Nat) : own l ∗ own l ⊢ False := by
  refine pointsTo_ne.trans ?_
  iintro %h
  exact (h rfl).elim

theorem agree (s t : Bool) : slotIs s ∗ slotIs (!t) ⊢ ⌜t = s⌝ := by
  cases s <;> cases t <;>
    first | exact pure_intro rfl | exact (exclusive _).trans false_elim

theorem rotate (s s' : Bool) : slotIs s ∗ slotIs (!s) ⊢ slotIs (!s') ∗ slotIs s' := by
  cases s <;> cases s' <;> first | exact .rfl | exact sep_comm.1

/-- What the state means without the pool: the other half of the slot, and `free` when the flag is
bad. -/
abbrev physical (σ : Mem) : WProp := iprop(slotIs (!σ.slot) ∗ if σ.flag then True else free)

/-- **The parked update**: a masked update at the bound of the program and at the full mask. -/
abbrev shift : WProp := fupd bound D ⊤ ⊤ free

/-- The resources of the pool. -/
abbrev res : Contract → WProp
  | .takeFree => shift

/-- The ghost name of the pool. `ProgramG` is an instance, so the name reaches it as one. -/
class PoolName where
  γ : GName

/-- The tokens of the pool. -/
abbrev tk [PoolName] : Tokens Base GF Contract := tokens PoolName.γ

/-- The state interpretation: the physical part and the pool. -/
instance [PoolName] : ProgramG Base GF Mem Empty where
  stateInterp := withPool physical tk res
  forkPost w := nomatch w

theorem stateInterp_eq [PoolName] (s b : Bool) :
    (stateInterp (B := Base) (GF := GF) (Val := Empty) (⟨s, b⟩ : Mem)) =
      iprop((slotIs (!s) ∗ if b then True else free) ∗ pool tk res) := rfl

instance [PoolName] (n : Nat) (φ : Contract) : HasRank (tk.tok n φ) (Rank.zero : Ordinal.{0}) :=
  ⟨fits_ownBaseNamed _ _ _⟩

/-! ## The proof -/

section Proofs
variable [PoolName]

abbrev wp (e : Code) : WProp := pwp bound D ∅ ⊥ ⊤ e post

/-- The invariant that A's update opens: it holds `free` until somebody pays with the key. -/
abbrev freeInv : WProp := invP ⊤ iprop(free ∨ key)

/-- The invariant of the slot: when it is full, it holds the token of a parked update. The update
itself does not fit here (`not_fits_shift`). -/
abbrev slotInv : WProp :=
  invP ⊤ iprop(slotIs false ∨ (slotIs true ∗ (∃ n, tk.tok n .takeFree) ∗ turn))

omit [PoolName] in
/-- The proof of the update captures A's private key, and it opens an invariant. -/
theorem shift_intro : freeInv ∗ key ⊢ shift := by
  iintro ⟨#I, Hk⟩
  imod invP_acc (D := nativeOnlyInterp) (β := bound) (E := ⊤) subset_refl $$ I
    with ⟨(Hf | Hk'), Hclose⟩
  · imod Hclose $$ [Hk]
    · iright
      iexact Hk
    imodintro
    iexact Hf
  · iapply false_elim
    iapply exclusive 3 $$ [$Hk $Hk']

theorem idle_wp : ⊢ wp idle := gwp_of_pure_step_self idle_step

/-- Thread A deposits its update and publishes the token. It gives up its key and never learns when
the update runs. -/
theorem publish_wp : slotInv ∗ freeInv ∗ key ∗ turn ⊢ wp publish := by
  iintro ⟨#I, #J, Hk, Hr⟩
  iapply pwp_supd (P := iprop(∃ n, tk.tok n .takeFree)) rfl
  isplitl [Hk]
  · iapply deposit (φ := Contract.takeFree)
    iapply shift_intro $$ [$J $Hk]
  iintro ⟨%n, Ht⟩
  iapply wpPre_gwp
  rw [wpPre_of_toVal_none rfl]
  iintro %σ Hσ
  obtain ⟨s, b⟩ := σ
  rw [stateInterp_eq]
  icases Hσ with ⟨⟨Ho, Hb⟩, Hp⟩
  imod invP_acc (D := nativeOnlyInterp) (β := bound) (E := ⊤) subset_refl $$ I
    with ⟨(Hs | ⟨-, -, Hr'⟩), Hclose⟩
  · icases agree false s $$ [$Hs $Ho] with %e
    subst e
    imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤ \ ⊤) empty_subset with Hmask
    imodintro
    isplitr
    · ipureintro
      exact ⟨_, _, _, _, rfl, Step.publish b⟩
    iintro %obs %z %σ₂ %es %k
    obtain ⟨-, k⟩ := k
    cases k
    icases rotate false true $$ [$Hs $Ho] with ⟨Ho, Hs⟩
    imod Hmask
    imod Hclose $$ [Hs Ht Hr]
    · iright
      iframe Hs Hr
      iexists n
      iexact Ht
    imodintro
    rw [stateInterp_eq]
    iframe Ho Hb Hp
    isplitl []
    · iapply idle_wp
    · iapply BigSepL.bigSepL_nil.2
      iempintro
  · iapply false_elim
    iapply exclusive 4 $$ [$Hr $Hr']

/-- **Helping.** The token is all that thread B has. It withdraws the update of A, runs it, and
gets `free`, without which `check` may be stuck. -/
theorem check_wp {n : Nat} : tk.tok n .takeFree ⊢ wp check := by
  iintro Ht
  iapply pwp_supd (P := shift) rfl
  isplitl [Ht]
  · iapply withdraw (φ := Contract.takeFree) $$ Ht
  iintro H
  imod H with Hf
  iapply wpPre_gwp
  rw [wpPre_of_toVal_none rfl]
  iintro %σ Hσ
  obtain ⟨s, b⟩ := σ
  rw [stateInterp_eq]
  icases Hσ with ⟨⟨Ho, Hb⟩, Hp⟩
  cases b
  · rw [ite_eq_right Bool.false_ne_true]
    iapply false_elim
    iapply exclusive 2 $$ [$Hf $Hb]
  · imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤) empty_subset with Hmask
    imodintro
    isplitr
    · ipureintro
      exact ⟨_, _, _, _, rfl, Step.check s⟩
    iintro %obs %z %σ₂ %es %k
    obtain ⟨-, k⟩ := k
    cases k
    imod Hmask
    imodintro
    rw [stateInterp_eq]
    iframe Ho Hb Hp
    isplitl []
    · iapply idle_wp
    · iapply BigSepL.bigSepL_nil.2
      iempintro

/-- Thread B needs the invariant of the slot alone; it knows neither the key nor `freeInv`. -/
theorem poll_wp : slotInv ⊢ wp poll := by
  refine Entails.trans ?_ (pwp_pcoind
    (l := fun x => iprop(⌜x = (⊤, poll, post)⌝ ∗ slotInv)) (fun x => ?_))
  · exact emp_sep.2.trans (sep_mono_left (pure_intro rfl))
  iintro ⟨%hx, #I⟩
  subst hx
  iapply wpPre_gwp
  rw [wpPre_of_toVal_none rfl]
  iintro %σ Hσ
  obtain ⟨s, b⟩ := σ
  rw [stateInterp_eq]
  icases Hσ with ⟨⟨Ho, Hb⟩, Hp⟩
  imod invP_acc (D := nativeOnlyInterp) (β := bound) (E := ⊤) subset_refl $$ I
    with ⟨(Hs | ⟨Hs, ⟨%n, Ht⟩, -⟩), Hclose⟩
  · icases agree false s $$ [$Hs $Ho] with %e
    subst e
    imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤ \ ⊤) empty_subset with Hmask
    imodintro
    isplitr
    · ipureintro
      exact ⟨_, _, _, _, rfl, Step.spin b⟩
    iintro %obs %z %σ₂ %es %k
    obtain ⟨-, k⟩ := k
    cases k
    imod Hmask
    imod Hclose $$ [Hs]
    · ileft
      iexact Hs
    imodintro
    rw [stateInterp_eq]
    iframe Ho Hb Hp
    isplitl []
    · iapply gwp_base
      isplitr
      · ipureintro
        rfl
      · iexact I
    · iapply BigSepL.bigSepL_nil.2
      iempintro
  · icases agree true s $$ [$Hs $Ho] with %e
    subst e
    imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤ \ ⊤) empty_subset with Hmask
    imodintro
    isplitr
    · ipureintro
      exact ⟨_, _, _, _, rfl, Step.take b⟩
    iintro %obs %z %σ₂ %es %k
    obtain ⟨-, k⟩ := k
    cases k
    icases rotate true false $$ [$Hs $Ho] with ⟨Ho, Hs⟩
    imod Hmask
    imod Hclose $$ [Hs]
    · ileft
      iexact Hs
    imodintro
    rw [stateInterp_eq]
    iframe Ho Hb Hp
    isplitl [Ht]
    · iapply gwp_of_pwp_bot
      iapply check_wp $$ Ht
    · iapply BigSepL.bigSepL_nil.2
      iempintro

theorem boot_wp : free ∗ key ∗ turn ∗ slotIs false ⊢ wp boot := by
  iintro ⟨Hf, Hk, Hr, Hs⟩
  imod invP_alloc (D := nativeOnlyInterp) (β := bound) (E := ⊤) (P := iprop(free ∨ key)) ⊤ $$ [Hf]
    with #J
  · ileft
    iexact Hf
  imod invP_alloc (D := nativeOnlyInterp) (β := bound) (E := ⊤)
    (P := iprop(slotIs false ∨ (slotIs true ∗ (∃ n, tk.tok n .takeFree) ∗ turn))) ⊤ $$ [Hs] with #I
  · ileft
    iexact Hs
  iapply wpPre_gwp
  rw [wpPre_of_toVal_none rfl]
  iintro %σ Hσ
  imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤) empty_subset with Hmask
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, _, _, _, rfl, Step.boot σ⟩
  iintro %obs %z %σ₂ %es %k
  obtain ⟨-, k⟩ := k
  cases k
  imod Hmask
  imodintro
  iframe Hσ
  isplitl [Hk Hr]
  · iapply publish_wp $$ [$I $J $Hk $Hr]
  · iapply BigSepL.bigSepL_singleton.2
    have e : (forkPost : Empty → WProp) = post := funext fun w => nomatch w
    rw [e]
    iapply poll_wp $$ I

end Proofs

/-! ## Adequacy of the whole program, by the package's theorem -/

abbrev fragments : NatMap Unit :=
  PartialMap.insert (PartialMap.insert (PartialMap.insert (PartialMap.insert
    (PartialMap.insert ∅ 0 ()) 1 ()) 2 ()) 3 ()) 4 ()

/-- The initial resources. The pool is not among them. -/
abbrev start : WProp :=
  iprop(physical ⟨false, true⟩ ∗ free ∗ key ∗ turn ∗ slotIs false)

theorem initial : Initial bound start := by
  obtain ⟨u, hu, init⟩ := exists_heap_init (GF := GF)
    (b' := (unit : GenMap (GhostMapR Nat Contract NatMap))) (H := NatMap) fragments
    (ls := [0, 1, 2, 3, 4]) (by decide) (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl <;>
        simp [fragments, LawfulPartialMap.get?_insert])
    unit_valid
  have h : (ownBase u : WProp) ⊢ |==> ∃ _ : Unit, start := by
    refine init.trans ?_
    iintro ⟨-, Hl, -⟩
    icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨⟨%_, -, H0⟩, Hl⟩
    icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨⟨%_, -, H1⟩, Hl⟩
    icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨⟨%_, -, H2⟩, Hl⟩
    icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨⟨%_, -, H3⟩, Hl⟩
    icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨⟨%_, -, H4⟩, -⟩
    imodintro
    iexists ()
    unfold start physical
    rw [ite_eq_left rfl]
    isplitl [H1]
    · isplitl [H1]
      · iapply (show own 1 ⊢ slotIs (!false) from .rfl) $$ H1
      · itrivial
    isplitl [H2]
    · iexact H2
    isplitl [H3]
    · iexact H3
    isplitl [H4]
    · iexact H4
    · iapply (show own 0 ⊢ slotIs false from .rfl) $$ H0
  exact (initial_choose (initial_ownBase hu) h).elim fun _ h => h

/-- The parked update fits at no rank at which the program can open an invariant, so the pool is
needed: no invariant of the program can hold it. -/
theorem not_fits_shift : ¬ Fits (Rank.zero : Ordinal.{0}) shift := by
  refine not_fits_fupd (β := bound) (r := Rank.zero) (fun h => ?_) (Std.le_refl _)
  refine fupd_soundness_of_holds (β := bound) (U := NativeOnly) (E := ⊤) (φ := False) initial <| by
    refine Entails.trans ?_ (BIUpdate.intro.trans (BIUpdate.mono (exists_intro D)))
    iintro ⟨-, Hf, -⟩
    imod h with Hf'
    iapply false_elim
    iapply exclusive 2 $$ [$Hf $Hf']

/-- **The program is safe**, with no hypothesis left, by the unchanged `pwp_adequacy`. The ghost name
of the pool is allocated first; the instance `ProgramG` is built from it. -/
theorem safe : Adequate boot ⟨false, true⟩ (fun _ => True) := by
  obtain ⟨γ, hγ⟩ := initial_choose initial
    (Q := fun γ => iprop((tokens γ : Tokens Base GF Contract).auth [] ∗ start)) (by
      iintro H
      imod ghostMap_alloc_empty (K := Nat) (V := Contract) (H := NatMap) with ⟨%γ, Ha⟩
      imodintro
      iexists γ
      iframe H
      iapply tokens_empty $$ Ha)
  letI : PoolName := ⟨γ⟩
  refine pwp_adequacy (B := Base) (GF := GF) (U := NativeOnly) (β := bound) hγ ?_
  iintro ⟨Ha, Hσ, H⟩
  imodintro
  iexists D
  imodintro
  have e : (fun _ : Empty => iprop(⌜True⌝)) = post := funext fun w => nomatch w
  rw [e, stateInterp_eq]
  isplitl [Ha Hσ]
  · iframe Hσ
    iapply pool_empty (tk := tk) $$ Ha
  · iapply boot_wp $$ H

/-! ## Runs of the machine -/

theorem Step.prim {e e' : Code} {σ σ' : Mem} {es : List Code} (h : Step e σ e' σ' es) :
    (e, σ) -<([] : List Unit)>-> (e', σ', es) := ⟨rfl, h⟩

/-- Thread B reaches `check` after A has published. -/
theorem reaches_check (b : Bool) :
    ([boot], (⟨false, b⟩ : Mem)) -·->ₜₚ* ([idle, check], (⟨false, b⟩ : Mem)) :=
  .tail (.tail (.tail .refl
    ⟨[], .atomic (Step.boot ⟨false, b⟩).prim [] []⟩)
    ⟨[], .atomic (Step.publish b).prim [] [poll]⟩)
    ⟨[], .atomic (Step.take b).prim [idle] []⟩

/-- `safe` is about a run in which A is helped: B passes `check`. -/
theorem helps : ([boot], (⟨false, true⟩ : Mem)) -·->ₜₚ* ([idle, idle], (⟨false, true⟩ : Mem)) :=
  .tail (reaches_check true) ⟨[], .atomic (Step.check false).prim [idle] []⟩

/-- **Negative control.** The flag matters: with a bad flag the same program gets stuck, at the
instruction that thread B runs with what the update of thread A gave it. -/
theorem bad_flag : ¬ Adequate boot ⟨false, false⟩ (fun _ => True) := by
  intro h
  rcases h.not_stuck (reaches_check false) check (by simp) with hv | ⟨_, _, _, _, -, k⟩
  · cases hv
  · cases k

end NoStepIndex.CallStudy.ParkStore

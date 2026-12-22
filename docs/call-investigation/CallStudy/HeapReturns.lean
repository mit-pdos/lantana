import CallStudy.Returns
import NoStepIndex.HeapLang.Basic

/-! In HeapLang, consecutive returns of abstract calls are well-founded, for every family of
claims, so the short proof rule is complete there: `direct A β = valid A β`.

A return through an evaluation context `fill Ks` replaces a non-value by a value and decreases
`nodes`, the number of constructors outside values (`wf_fill`). The class `Context` ranges over
arbitrary functions, but on HeapLang each of them is some `fill Ks` (`context_fill`), hence
`wf_returns` and `heap_direct_eq_valid` need no hypothesis. `wf_of_contexts_fill` keeps the
conditional statement. The question whether HeapLang has a `Context` that is not a `fill` is
thus settled negatively. The proof uses the heap: it probes a context with a load. Nothing is
claimed for other languages; `Separation.lean` has one where the relation is not well-founded. -/

noncomputable section
namespace NoStepIndex.CallStudy.HeapReturns
open Iris BI Iris.ProgramLogic Iris.ProgramLogic.Language Iris.HeapLang
open Iris.ProgramLogic.EctxItemLanguage
open ToVal (ofVal)
open Ordinals (Ordinal)

section General
variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1}
  {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  {C : Type _} {A : Claims B GF U Expr Val C}

theorem wf_of_measure (μ : Expr → Nat) (h : ∀ next now, Returns A next now → μ next < μ now) :
    WellFounded (Returns A) :=
  Subrelation.wf (h _ _) (measure μ).wf

/-- `Returns` through the contexts in the class `P` only. -/
def ReturnsIn (P : (Expr → Expr) → Prop) (A : Claims B GF U Expr Val C) (next now : Expr) : Prop :=
  ∃ (c : C) (K : Expr → Expr) (w : Val), P K ∧ Context K ∧ toVal (A.expr c) = none ∧
    now = K (A.expr c) ∧ next = K (ofVal w)

theorem returnsIn_true : ReturnsIn (fun _ => True) A = Returns A := by
  funext next now
  simp only [ReturnsIn, Returns, true_and]

theorem ReturnsIn.mono {P Q : (Expr → Expr) → Prop} (h : ∀ K, Context K → P K → Q K)
    {next now : Expr} : ReturnsIn P A next now → ReturnsIn Q A next now :=
  fun ⟨c, K, w, hP, hK, hr⟩ => ⟨c, K, w, h K hK hP, hK, hr⟩

end General

/-- The number of expression constructors outside values. -/
def nodes : Exp → Nat
  | .val _ => 0
  | .var _ | .newProph => 1
  | .rec_ _ _ e | .unop _ e | .fst e | .snd e | .injL e | .injR e | .free e | .load e
  | .fork e => 1 + nodes e
  | .app e₁ e₂ | .binop _ e₁ e₂ | .pair e₁ e₂ | .allocN e₁ e₂ | .store e₁ e₂ | .xchg e₁ e₂
  | .faa e₁ e₂ => 1 + nodes e₁ + nodes e₂
  | .if e₀ e₁ e₂ | .case e₀ e₁ e₂ | .cmpXchg e₀ e₁ e₂ | .resolve e₀ e₁ e₂ =>
    1 + nodes e₀ + nodes e₁ + nodes e₂

theorem nodes_pos {e : Exp} (h : toVal e = none) : 0 < nodes e := by
  cases e <;> first | contradiction | (simp only [nodes]; omega)

theorem nodes_fillItem (Ki : ECtxItem) (e : Exp) (w : Val) :
    nodes (Ki.fill e) = nodes (Ki.fill (.ofVal w)) + nodes e := by
  induction Ki <;> simp only [ECtxItem.fill, nodes, Exp.ofVal] at * <;> omega

theorem nodes_fill (Ks : List ECtxItem) (e : Exp) (w : Val) :
    nodes (fill Ks e) = nodes (fill Ks (ofVal w : Exp)) + nodes e := by
  induction Ks generalizing e with
  | nil => exact (Nat.zero_add _).symm
  | cons Ki Ks ih =>
    have := nodes_fillItem Ki e w
    have h₁ := ih (Ki.fill e)
    have h₂ := ih (Ki.fill (.ofVal w))
    change nodes (fill Ks (Ki.fill e)) = nodes (fill Ks (Ki.fill (.ofVal w))) + _
    omega

/-! ### Every semantic context is an evaluation context -/

section Contexts
open Iris.Std FromMathlib Language.Notation PrimStep

/-- If a decomposition avoids the hole `Ki` filled with a value, it exists for every value. -/
theorem fill_other {Ki Kj : ECtxItem} {u u' : Val} {y : Exp} (hn : toVal y = none)
    (he : Ki.fill (.ofVal u') = Kj.fill y) : ∃ Kl : ECtxItem, Ki.fill (.ofVal u) = Kl.fill y := by
  induction Ki generalizing Kj with
  | resolveL K v₁ v₂ ih =>
    cases Kj with
    | resolveL =>
      injection he with h₁ h₂ h₃
      obtain ⟨Kl, h⟩ := ih h₁
      exact ⟨.resolveL Kl v₁ v₂, congrArg (Exp.resolve · _ _) h⟩
    | _ => cases he <;> contradiction
  | _ =>
    cases Kj <;> cases he <;>
      first
      | contradiction
      | exact ⟨.appL u, rfl⟩ | exact ⟨.binOpL _ u, rfl⟩ | exact ⟨.pairL u, rfl⟩
      | exact ⟨.allocNL u, rfl⟩ | exact ⟨.storeL u, rfl⟩ | exact ⟨.xchgL u, rfl⟩
      | exact ⟨.faaL u, rfl⟩ | exact ⟨.cmpXchgL u _, rfl⟩ | exact ⟨.cmpXchgL _ u, rfl⟩
      | exact ⟨.cmpXchgM _ u, rfl⟩ | exact ⟨.resolveL _ u _, rfl⟩ | exact ⟨.resolveL _ _ u, rfl⟩
      | exact ⟨.resolveM _ u, rfl⟩

/-- A step whose redex avoids a hole filled with a value steps for every value. -/
theorem fillItem_step {Ki : ECtxItem} {u u' : Val} {σ σ' : State} {x : Exp} {ts : List Exp}
    (h : (Ki.fill (.ofVal u'), σ) -<[]>-> (x, σ', ts))
    (hi : ¬ Reducible (Ki.fill (.ofVal u), σ)) :
    BaseStep (Ki.fill (.ofVal u')) σ [] x σ' ts := by
  generalize he : Ki.fill (.ofVal u') = e at h
  obtain @⟨r, r', Ks, hb⟩ := h
  cases Ks using List.reverseRec with
  | nil => exact hb
  | append_singleton Ks Kj =>
    refine absurd ?_ hi
    simp only [fill_append, fill_cons, fill_nil] at he
    obtain ⟨Kl, h⟩ := fill_other (u := u) (fill_not_val (EctxItemLanguage.val_stuck hb)) he
    rw [h]
    exact Context.reducible_fill (fill [Kl]) ⟨_, _, _, _, .ofBaseStep Ks hb⟩

/-- The state whose only location holds `v`. -/
def cell (v : Val) : State := ⟨Std.insert (M := HeapF) ∅ ⟨0⟩ (some v), .empty⟩

theorem get?_cell {v : Val} {l : Loc} {o : Option Val} (h : (cell v).get? l = some o) :
    o = some v := by
  simp only [State.get?, cell, Std.LawfulPartialMap.get?_insert,
    Std.LawfulPartialMap.get?_empty] at h
  split at h <;> simp_all

theorem grow {v : Val} {l : Loc} {n : Int} {z : Option Val} (hn : 0 < n)
    (hf : ∀ i : Int, 0 ≤ i → i < n → (cell v).get? (l + i) = none)
    (he : (cell v).initHeap l n z = cell v) : False := by
  have h₀ := hf 0 (Int.le_refl _) hn
  have h₁ := congrArg (fun σ : State => σ.get? l) he
  simp only [State.get?, get?_foldl_insert] at h₁
  simp only [loc_add_zero] at h₀
  rw [ite_eq_left ⟨0, by omega, by simp⟩] at h₁
  exact nomatch h₁.trans h₀

/-- A redex that steps silently in every `cell v`, leaving it unchanged, returns the contents,
or a pair with the contents, or does not depend on them. -/
theorem read {r a a' : Exp} {v w : Val} {σ σ' : State} {κ κ' : List Observation}
    {ts ts' : List Exp} (h : BaseStep r (cell v) κ a σ ts) (h' : BaseStep r (cell w) κ' a' σ' ts')
    (hκ : κ = []) (hσ : σ = cell v) :
    a = a' ∨ (a = .ofVal v ∧ a' = .ofVal w) ∨
      ∃ b b', a = .ofVal (.pair v b) ∧ a' = .ofVal (.pair w b') := by
  cases h <;> cases h' <;> try exact .inl rfl
  case betaS.betaS => exact .inl (by subst_vars; rfl)
  case unOpS.unOpS h _ h' => exact .inl (congrArg _ (Option.some.inj (h.symm.trans h')))
  case binOpS.binOpS h _ h' => exact .inl (congrArg _ (Option.some.inj (h.symm.trans h')))
  case allocNS.allocNS hn hf _ _ _ => exact (grow hn hf hσ).elim
  case loadS.loadS h _ h' => cases get?_cell h; cases get?_cell h'; exact .inr (.inl ⟨rfl, rfl⟩)
  case xchgS.xchgS h _ h' => cases get?_cell h; cases get?_cell h'; exact .inr (.inl ⟨rfl, rfl⟩)
  case faaS.faaS h _ h' => cases get?_cell h; cases get?_cell h'; exact .inr (.inl ⟨rfl, rfl⟩)
  case cmpXchgS.cmpXchgS h _ _ _ _ h' =>
    cases get?_cell h; cases get?_cell h'; exact .inr (.inr ⟨_, _, rfl, rfl⟩)
  case newProphS.newProphS p hp _ _ =>
    refine absurd ?_ hp
    have := congrArg (fun σ : State => σ.usedProphId.contains p) hσ
    simpa using this
  case resolveS.resolveS => simp at hκ

/-- Only an application distinguishes the stuck function `()` from `λ _, e` in a hole. -/
theorem consume {Ki : ECtxItem} {u u' : Val} {e x : Exp}
    (hu : (u = .lit .unit ∧ u' = .rec_ .anon .anon e) ∨
      ∃ b b', u = .pair (.lit .unit) b ∧ u' = .pair (.rec_ .anon .anon e) b')
    {σ' : State} {κ : List Observation} {ts : List Exp} (hκ : κ = [])
    (h : BaseStep (Ki.fill (.ofVal u')) default κ x σ' ts)
    (hi : ¬ Reducible (Ki.fill (.ofVal u), (default : State))) :
    (∃ w, Ki = .appL w) ∧ x = e := by
  have go {y : Exp} {σ' : State} (h : BaseStep (Ki.fill (.ofVal u)) default [] y σ' []) {p : Prop} :
      p := (hi ⟨_, _, _, _, EctxLanguage.primStep_of_baseStep h⟩).elim
  have empty {l : Loc} {o : Option Val} (h : (default : State).get? l = some o) {p : Prop} : p := by
    have h₀ : (default : State).get? l = none := Std.LawfulPartialMap.get?_empty (M := HeapF) l
    exact nomatch h₀.symm.trans h
  have boxed {op : BinOp} {v v' : Val} :
      (op.eval u' v = some v' → ∃ v'', op.eval u v = some v'') ∧
      (op.eval v u' = some v' → ∃ v'', op.eval v u = some v'') := by
    rcases hu with ⟨rfl, rfl⟩ | ⟨b, b', rfl, rfl⟩ <;> by_cases ho : op = .eq <;>
      simp_all [BinOp.eval, Val.compareSafe, Val.isUnboxed]
  cases Ki <;> cases h
  case appL.betaS h =>
    rcases hu with ⟨-, h'⟩ | ⟨_, _, -, h'⟩ <;> cases h'
    exact ⟨⟨_, rfl⟩, h⟩
  case appR.betaS => exact go (.betaS _ _ _ _ _ _ rfl)
  case unOp.unOpS op _ h =>
    rcases hu with ⟨-, rfl⟩ | ⟨_, _, -, rfl⟩ <;> cases op <;> cases h
  case binOpL.binOpS h => exact go (.binOpS _ _ _ _ _ (boxed.1 h).choose_spec)
  case binOpR.binOpS h => exact go (.binOpS _ _ _ _ _ (boxed.2 h).choose_spec)
  case pairL.pairS => exact go (.pairS _ _ _)
  case pairR.pairS => exact go (.pairS _ _ _)
  case injL.injLS => exact go (.injLS _ _)
  case injR.injRS => exact go (.injRS _ _)
  case allocNR.allocNS hn hf => exact go (.allocNS _ _ _ _ hn hf)
  case fst.fstS =>
    rcases hu with ⟨-, h⟩ | ⟨_, _, rfl, -⟩
    · cases h
    · exact go (.fstS _ _ _)
  case snd.sndS =>
    rcases hu with ⟨-, h⟩ | ⟨_, _, rfl, -⟩
    · cases h
    · exact go (.sndS _ _ _)
  case resolveL.resolveS | resolveM.resolveS | resolveR.resolveS => simp at hκ
  all_goals first
    | (rename_i h; exact empty h)
    | (rcases hu with ⟨-, h⟩ | ⟨_, _, -, h⟩ <;> cases h)

/-- Every semantic context of HeapLang is an evaluation context. The image of `!l ()` under `K`
reads `v` from `l` and becomes `K (v ())`, uniformly in `v`. Take `v := λ _, e`: the redex of
`K (v ())` is `v ()`, so `K e` is `e` in the context that remains, the same for every `e`. -/
theorem context_fill (K : Exp → Exp) [Context K] : ∃ Ks : List ECtxItem, K = fill Ks := by
  let q : Exp := .app (.load (.ofVal (.lit (.loc ⟨0⟩)))) (.ofVal (.lit .unit))
  have probe (v : Val) : ∃ (Ks : List ECtxItem) (r a : Exp), K q = fill Ks r ∧
      K (.app (.ofVal v) (.ofVal (.lit .unit))) = fill Ks a ∧
      BaseStep r (cell v) [] a (cell v) [] := by
    have hq : (q, cell v) -<[]>-> (Exp.app (.ofVal v) (.ofVal (.lit .unit)), cell v, []) :=
      .ofBaseStep (K := [ECtxItem.appL (.lit .unit)]) <| .loadS _ v _ <| by
        simp [State.get?, cell, Std.LawfulPartialMap.get?_insert]
    have hq := Context.primStep_fill (K := K) hq
    generalize hx : K q = x at hq
    generalize hy : K (.app (.ofVal v) (.ofVal (.lit .unit))) = y at hq
    obtain @⟨r, a, Ks, hb⟩ := hq
    exact ⟨Ks, r, a, rfl, rfl, hb⟩
  obtain ⟨Ks, r, a, hr, ha, hb⟩ := probe (.lit .unit)
  have stuck : ¬ Reducible (K (.app (.ofVal (.lit .unit)) (.ofVal (.lit .unit))), default) := by
    intro h
    obtain ⟨_, _, _, _, h⟩ := Context.reducible_fill_inv K rfl h
    have := EctxLanguage.baseStep_of_primStep h <| subredexes_are_values fun Ki e h => by
      cases Ki <;> cases h <;> rfl
    cases this
  have key (e : Exp) : ∃ w Ks', Ks = ECtxItem.appL w :: Ks' ∧ K e = fill Ks' e := by
    have beta := Context.primStep_fill (K := K) <| EctxLanguage.primStep_of_baseStep <|
      BaseStep.betaS .anon .anon e (.lit .unit) e default rfl
    obtain ⟨Ks₁, r₁, a', hr', ha', hb'⟩ := probe (.rec_ .anon .anon e)
    obtain ⟨K₁, h₁⟩ := EctxLanguage.step_by_val (hr.symm.trans hr')
      (EctxItemLanguage.val_stuck hb) hb'
    obtain ⟨K₂, h₂⟩ := EctxLanguage.step_by_val (hr'.symm.trans hr)
      (EctxItemLanguage.val_stuck hb') hb
    change Ks₁ = K₁ ++ Ks at h₁
    change Ks = K₂ ++ Ks₁ at h₂
    obtain rfl : Ks₁ = Ks := by
      have := congrArg List.length h₁
      have := congrArg List.length h₂
      simp only [List.length_append] at *
      obtain rfl : K₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact h₁
    obtain rfl := EvContext.fill_inj (hr.symm.trans hr')
    rw [ha] at stuck
    rw [ha'] at beta
    have fin (u u' : Val) (hu : (u = .lit .unit ∧ u' = .rec_ .anon .anon e) ∨
        ∃ b b', u = .pair (.lit .unit) b ∧ u' = .pair (.rec_ .anon .anon e) b')
        (h : a = .ofVal u) (h' : a' = .ofVal u') :
        ∃ w Ks', Ks₁ = ECtxItem.appL w :: Ks' ∧ K e = fill Ks' e := by
      subst h h'
      cases Ks₁ with
      | nil => cases Language.val_stuck beta
      | cons Ki Ks' =>
        obtain ⟨x, hx, h⟩ := Context.primStep_fill_inv (K := fill Ks')
          (fillItem_expToVal_none Ki _) beta
        have hi := fun h => stuck (Context.reducible_fill (fill Ks') h)
        obtain ⟨⟨w, rfl⟩, rfl⟩ := consume hu rfl (fillItem_step h hi) hi
        exact ⟨w, Ks', rfl, hx⟩
    rcases read hb hb' rfl rfl with rfl | ⟨h, h'⟩ | ⟨b, b', h, h'⟩
    · exact absurd ⟨_, _, _, _, beta⟩ stuck
    · exact fin _ _ (.inl ⟨rfl, rfl⟩) h h'
    · exact fin _ _ (.inr ⟨b, b', rfl, rfl⟩) h h'
  obtain ⟨w, Ks', rfl, -⟩ := key (.ofVal (.lit .unit))
  refine ⟨Ks', funext fun e => ?_⟩
  obtain ⟨_, _, h, he⟩ := key e
  cases h
  exact he

end Contexts

section HeapLang
variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} {C : Type _} {A : Claims B GF U Exp Val C}

theorem wf_fill : WellFounded (ReturnsIn (fun K => ∃ Ks : List ECtxItem, K = fill Ks) A) := by
  refine Subrelation.wf ?_ (measure nodes).wf
  rintro _ _ ⟨c, _, w, ⟨Ks, rfl⟩, -, hn, rfl, rfl⟩
  have := nodes_fill Ks (A.expr c) w
  have := nodes_pos hn
  change nodes _ < nodes _
  omega

theorem wf_of_contexts_fill (h : ∀ K : Exp → Exp, Context K → ∃ Ks : List ECtxItem, K = fill Ks) :
    WellFounded (Returns A) := by
  rw [← returnsIn_true]
  exact Subrelation.wf (ReturnsIn.mono fun K hK _ => h K hK) wf_fill

theorem direct_eq_valid_of_contexts_fill [InvIn GF U] [ProgramG B GF State Val]
    {β : Bound Ordinal.{0}} (h : ∀ K : Exp → Exp, Context K → ∃ Ks : List ECtxItem, K = fill Ks) :
    direct A β = valid A β :=
  direct_eq_valid (wf_of_contexts_fill h)

/-- The hypothesis of `wf_of_contexts_fill` holds, by `context_fill`. -/
theorem wf_returns : WellFounded (Returns A) :=
  wf_of_contexts_fill fun K _ => context_fill K

theorem heap_direct_eq_valid [InvIn GF U] [ProgramG B GF State Val] {β : Bound Ordinal.{0}} :
    direct A β = valid A β :=
  direct_eq_valid wf_returns

end HeapLang
end NoStepIndex.CallStudy.HeapReturns

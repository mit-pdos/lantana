/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Flag
public import Lantana.ProgramLogic.Interface

/-! A client against the interface of `Flag.set`, linked with `Flag.set_spec`.

`setIface μ` has one operation, the call `set #l` at `⊤`, with the pre- and postcondition of
`Flag.set_spec` at the measure `μ`; its continuation is the caller's configuration at `#()`.
`client_iface`: the client `λ x, let v := set x; v` against `setIface μ`, for every `μ`, proved
with HeapLang's tactics at `lWP⟨X, X⟩` for `X = lwp.client .NotStuck (setIface μ)`; the call is
`lwp_base` and `lwpI_op_apply`. `client_spec`: by `lwp_lwpI_self_apply` and `lwpI_link_closed`
(`R = emp`), the client's plain specification, the call being implemented by `Flag.set_spec`
(`lwpI_of_lwp_guarded`). -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.FlagInterface

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language NoStepIndex
open Lantana.HeapLang.Examples
open Lantana.HeapLang.Examples.Flag (flagTk isFlag)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal NoStepIndex.Lattice

/-- `λ x, let v := set x; v`. -/
def client : Val := hl_val(λ x, let v := v(&Flag.set) x; v)

section Specs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]
variable [TemporalInterp Exp State Empty GF] [InDomain GF Rank.zero]
  [InDomain GF (Rank.succ Rank.zero)]

/-- The precondition of `Flag.set_spec`. -/
def setPre (μ : Measure) (i : ThreadId) (l : Loc) (G : OblIds) (p : Parent)
    (K : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem) : IProp GF :=
  iprop(threadExpr i C hl(v(&Flag.set) #l) ∗ thCarriers i G ∗
    ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
    oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ)

/-- The postcondition of `Flag.set_spec`. -/
def setPost (i : ThreadId) (G : OblIds) (p : Parent) (K : OblIds) (k : OblId)
    (C : List ECtxItem) : IProp GF :=
  iprop(threadExpr i C hl(#()) ∗ thCarriers i G ∗ Par.kids p (K.erase k) ∗ Obl.discharged k)

/-- The operation `set #l`: the configuration is the call at `⊤`, the precondition holds, and
after the call thread `i` continues at `#()` with the postcondition. -/
def setOp (μ : Measure) (X : lwp.Hyp Exp Val GF) : lwp.Hyp Exp Val GF
  | (i, E, e, Φ) => iprop(∃ (l : Loc) (G : OblIds) (p : Parent) (K : OblIds) (k : OblId)
      (ℓ : Layer) (C : List ECtxItem),
      ⌜e = hl(v(&Flag.set) #l) ∧ E = ⊤⌝ ∗ setPre μ i l G p K k ℓ C ∗
        (setPost i G p K k C -∗ X (i, E, ((hl_val(#()) : Val) : Exp), Φ)))

omit [InvDomain GF] [TemporalInterp Exp State Empty GF] [InDomain GF Rank.zero]
  [InDomain GF (Rank.succ Rank.zero)] in
theorem setOp_mono (μ : Measure) : Lattice.Monotone (setOp (GF := GF) μ) :=
  fun _ _ h => Lattice.pi_le_iff_entails.2 fun ⟨_, _, _, _⟩ =>
    exists_mono fun _ => exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
      exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
        sep_mono_right <| sep_mono_right <| wand_mono_right (h _)

/-- The interface of `set` at the measure `μ`. -/
abbrev setIface (μ : Measure) : lwp.Iface Exp Val GF := ⟨setOp μ, setOp_mono μ⟩

omit [InDomain GF Rank.zero] [InDomain GF (Rank.succ Rank.zero)] in
/-- The client against the interface of `set`, for every measure `μ` of `set`. -/
theorem client_iface (μ : Measure) (i : ThreadId) (l : Loc) (G : OblIds) (p : Parent)
    (K : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem) (Φ : Val → IProp GF) :
    threadExpr i C hl(v(&client) #l) ∗ thCarriers i G ∗
        ([∗set] g ∈ G, Obl.fuel g 0 (4 + μ)) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
        oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ ⊢
      (setPost i G p K k C -∗ Φ hl_val(#())) -∗
      lWP⟨lwp.client .NotStuck (setIface μ), lwp.client .NotStuck (setIface μ)⟩
        hl(v(&client) #l) @ i {{ Φ }} := by
  iintro ⟨HT, HG, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Hfs⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold client
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Flag.set) #l) HT
  iapply lwp_base
  iapply lwpI_op_apply
  rw [lwp.Iface.op_mk]
  dsimp only [setOp]
  iexists l, G, p, K, k, ℓ, _
  isplitr
  · ipureintro
    exact ⟨rfl, rfl⟩
  isplitl [HT HG Hfs HK Hkk HU]
  · unfold setPre
    iframe
    isplitl
    · ipureintro
      exact hk
    · iexact Hflag
  unfold setPost
  iintro ⟨HT, HG, HK, Hd⟩
  iapply lwpI_value'
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  iapply lwp_value'
  iapply HΦ
  iframe

/-- `Flag.set_spec` once its measure `μ` is chosen, written with `setPre` and `setPost`. -/
def SetSpec (μ : Measure) : Prop :=
  ∀ (i : ThreadId) (l : Loc) (G : OblIds) (p : Parent) (K : OblIds) (k : OblId) (ℓ : Layer)
    (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ setPre μ i l G p K k ℓ C }}} hl(v(&Flag.set) #l) @ i
      l{{{ RET hl_val(#()); setPost i G p K k C }}}

omit [InDomain GF Rank.zero] [InDomain GF (Rank.succ Rank.zero)] in
/-- The implementation of the operation `set #l` by a plain specification of `set` at the
measure `μ` (`lwpI_of_lwp_guarded`). -/
theorem link_set (μ : Measure) (hset : SetSpec (GF := GF) μ)
    (a : lwp.Internal.Args (Expr := Exp) (Val := Val) (GF := GF)) :
    iprop(emp) ∗ (setIface μ).op (lwp.client .NotStuck (setIface μ)) a ⊢
      lwpI .NotStuck ∅ ⊥ (lwp.sepHyp iprop(emp) (lwp.client .NotStuck (setIface μ))) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  dsimp only [setIface, setOp]
  iintro ⟨-, %l, %G, %p, %K, %k, %ℓ, %C, %⟨he, hE⟩, Hpre, HK⟩
  subst he hE
  iapply lwpI_of_lwp_guarded (Q := fun w => iprop(⌜w = hl_val(#())⌝ ∗ setPost i G p K k C))
    (by rfl)
  isplitl [Hpre]
  · iapply hset i l G p K k ℓ C $$ Hpre
    iintro Hpost
    isplitr
    · ipureintro
      rfl
    · iexact Hpost
  · iintro %w ⟨%hw, Hpost⟩
    subst hw
    isplitl []
    · iempintro
    · iapply HK $$ Hpost

/-- **Linked**: the client's plain specification, from `Flag.set_spec`. -/
theorem client_spec : ∃ μ : Measure, ∀ (i : ThreadId) (l : Loc) (G : OblIds) (p : Parent)
    (K : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&client) #l) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}}
        hl(v(&client) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thCarriers i G ∗
        Par.kids p (K.erase k) ∗ Obl.discharged k }}} := by
  obtain ⟨μ, hset⟩ := Flag.set_spec (GF := GF)
  refine ⟨4 + μ, fun i l G p K k ℓ C => ?_⟩
  iintro %Φ !> Hpre HΦ
  iapply lwpI_link_closed (R := iprop(emp)) (J := setIface μ) (link_set μ hset)
  isplitl []
  · iempintro
  iapply lwp_lwpI_self_apply
  iapply client_iface μ i l G p K k ℓ C Φ $$ Hpre
  unfold setPost
  iexact HΦ

end Specs

/--
info: 'LantanaTest.HeapLang.FlagInterface.client_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms client_spec

end LantanaTest.HeapLang.FlagInterface

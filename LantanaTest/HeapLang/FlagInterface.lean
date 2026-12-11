/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Flag
public import Lantana.ProgramLogic.Call

/-! A client against the interface of `Flag.set`, linked with `Flag.set_spec`.

`setSpec μ` specifies the operation `set #l` at `⊤` (`lwp.CallSpec`), with the pre- and
postcondition of `Flag.set_spec` at the measure `μ`. `client_iface`: the client
`λ x, let v := set x; v` against `(setSpec μ).iface`, for every `μ`, proved with HeapLang's
tactics at `lWP⟨X, X⟩` for `X = setX μ`, the call by `lwp_call`. `client_spec`: by
`lwp_lwpI_self_apply` and `lwpI_link_closed` (`R = emp`), the client's plain specification, the
operation being implemented by `Flag.set_spec` (`lwp.CallSpec.Implements.link`). -/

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

/-- The operation `set #l` at `⊤`, with the pre- and postcondition of `Flag.set_spec` at the
measure `μ`. -/
abbrev setSpec (μ : Measure) : lwp.CallSpec Exp Val GF where
  Arg := Loc × OblIds × Parent × OblIds × OblId × Layer × List ECtxItem
  call := fun (l, _) => hl(v(&Flag.set) #l)
  mask _ E := E = ⊤
  pre _ := fun (l, G, p, K, k, ℓ, C) i => iprop(threadExpr i C hl(v(&Flag.set) #l) ∗
    thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
    flagTk l k ∗ isFlag l k ℓ)
  post := fun (_, G, p, K, k, _, C) i v => iprop(⌜v = hl_val(#())⌝ ∗ threadExpr i C hl(#()) ∗
    thCarriers i G ∗ Par.kids p (K.erase k) ∗ Obl.discharged k)

/-- Client code against the interface of `set` at the measure `μ`. -/
abbrev setX (μ : Measure) : lwp.Hyp Exp Val GF := lwp.client .NotStuck (setSpec μ).iface

omit [InDomain GF Rank.zero] [InDomain GF (Rank.succ Rank.zero)] in
/-- The client against the interface of `set`, for every measure `μ` of `set`. -/
theorem client_iface (μ : Measure) (i : ThreadId) (l : Loc) (G : OblIds) (p : Parent)
    (K : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem) (Φ : Val → IProp GF) :
    threadExpr i C hl(v(&client) #l) ∗ thCarriers i G ∗
        ([∗set] g ∈ G, Obl.fuel g 0 (4 + μ)) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
        oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ ⊢
      (threadExpr i C hl(#()) ∗ thCarriers i G ∗ Par.kids p (K.erase k) ∗ Obl.discharged k -∗
        Φ hl_val(#())) -∗
      lWP⟨setX μ, setX μ⟩ hl(v(&client) #l) @ i {{ Φ }} := by
  iintro ⟨HT, HG, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Hfs⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold client
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Flag.set) #l) HT
  iapply lwp_call (setSpec μ) (l, G, p, K, k, ℓ, _) rfl $$ [HT HG Hfs HK Hkk HU]
  · dsimp only
    iframe
    isplitl
    · ipureintro
      exact hk
    · iexact Hflag
  iintro %v ⟨%hv, HT, HG, HK, Hd⟩
  subst hv
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  iapply lwp_value'
  iapply HΦ
  iframe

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
  have himpl : (setSpec μ).Implements .NotStuck iprop(emp) (setX (GF := GF) μ) := by
    rintro ⟨l, G, p, K, k, ℓ, C⟩ i _ rfl
    iintro ⟨-, Hpre⟩
    iapply hset i l G p K k ℓ C $$ Hpre
    iintro H
    isplitr
    · ipureintro
      rfl
    · iexact H
  refine ⟨4 + μ, fun i l G p K k ℓ C => ?_⟩
  iintro %Φ !> Hpre HΦ
  iapply lwpI_link_closed (R := iprop(emp)) himpl.link
  isplitl []
  · iempintro
  iapply lwp_lwpI_self_apply
  iapply client_iface μ i l G p K k ℓ C Φ $$ Hpre HΦ

end Specs

/--
info: 'LantanaTest.HeapLang.FlagInterface.client_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms client_spec

end LantanaTest.HeapLang.FlagInterface

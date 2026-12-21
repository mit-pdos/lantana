/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Printing
public import Lantana.HeapLang.Sig.Standard

/-! # Tests of the printing of HeapLang's signature

At a variable signature, at two signatures in one context and at closed signatures: the words of
a signature and their unfoldings, which print as the words only when they are them. A level of
rank zero over the parts of `S` has a bound that is not `S.bound`, and prints otherwise; so do a
level of another language, a theory on the level of `S` with other validities and what such a
theory knows, a level that is no signature's, and a base whose definitions are unfolded. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Sig.Printing
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open scoped Lantana.Sig

/-! ## The words of a signature and their unfoldings -/

section Words
variable {S : Sig}

/-- info: S.level : Level S.nodes S.asks S.Base S.GF S.rank -/
#guard_msgs in
#check Sig.levelOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
  S.extAlgebras

/-- info: S.theory : Theory S.level -/
#guard_msgs in
#check Sig.theoryOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
  S.extAlgebras S.extValidities

/-- info: S.bound : Bound Ordinals.Ordinal -/
#guard_msgs in
#check S.level.bound

/-- info: S.bound : Bound Ordinals.Ordinal -/
#guard_msgs in
#check (Sig.levelOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
  S.extAlgebras).bound

/-- info: S.bound : Bound Ordinals.Ordinal -/
#guard_msgs in
#check (Bound.rank (Rank.succ S.rank) : Bound Ordinals.Ordinal)

/-- info: S.known : S.Know -/
#guard_msgs in
#check Theory.known S.theory

/-- info: (S.Code, S.Know, S.Claim) : Type 3 × Type 3 × Type 3 -/
#guard_msgs in
#check (Code S.level, S.level.Know, S.level.Claim)

/-- info: (S.nodes, S.asks) : Signature × Signature -/
#guard_msgs in
#check (Sig.nodesOf S.extNodes, Sig.asksOf Exp Val S.extAsks)

/-- info: S.iProp : Type 3 -/
#guard_msgs in
#check Lantana.iProp S.Base S.GF

/-- info: S.iProp : Type 3 -/
#guard_msgs in
#check NoStepIndex.IProp Ordinals.Ordinal.{2} S.Base S.GF

-- The base and the ghost constructor written out are the words.
/-- info: S.iProp : Type 3 -/
#guard_msgs in
#check Lantana.iProp (Sig.BaseOf (HeapLang.Core S.Idx) S.ExtRes)
  (Sig.GFOf Exp Val S.extNodes S.extAsks S.ExtGF)

-- The base unfolded is not: `Sig.BaseOf` is a definition, which the check does not unfold.
/-- info: iProp (Core S.Idx × S.ExtRes) S.GF : Type 3 -/
#guard_msgs in
#check Lantana.iProp (HeapLang.Core S.Idx × S.ExtRes) S.GF

-- With the notation off, the words as they are.
/--
info: (Sig.levelOf Exp Val (Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
    S.extAlgebras).bound : Bound Ordinals.Ordinal
-/
#guard_msgs in
set_option pp.notation false in
#check (Sig.levelOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
  S.extAlgebras).bound

/-! The unequal pair: the bound of a level of rank zero over the parts of `S` is not `S.bound`,
and prints otherwise. -/

/--
info: (Sig.levelOf Exp Val (Core S.Idx) S.ExtRes S.ExtGF Signature.none Signature.none Rank.zero
    Algebras.none).bound : Bound Ordinals.Ordinal
-/
#guard_msgs in
#check (Sig.levelOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF .none .none Rank.zero
  .none).bound

example : (Sig.levelOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF .none .none Rank.zero
    .none).bound ≠ S.bound := by
  intro h
  have eq : Rank.succ (Rank.zero : Ordinals.Ordinal.{2}) = Rank.succ S.rank := Bound.rank.inj h
  have hpos : (Rank.zero : Ordinals.Ordinal.{2}) < S.rank :=
    Std.lt_of_lt_of_le (Ordinals.Ordinal.ofNat_lt_omega 0) S.omega_le.le
  exact (Std.ne_of_lt (Std.lt_of_le_of_lt (Rank.succ_le_iff.2 hpos) (Rank.lt_succ S.rank))) eq

end Words

/-! ## Levels and theories that are not a signature's -/

section Others
variable {S : Sig}

-- A level of another language over the parts of `S`.
/--
info: (Sig.levelOf Nat Nat (Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
  algs).bound : Bound Ordinals.Ordinal
-/
#guard_msgs (whitespace := lax) in
variable (algs : Algebras (Sig.nodesOf S.extNodes) (Sig.asksOf Nat Nat S.extAsks)
  (Sig.BaseOf (HeapLang.Core S.Idx) S.ExtRes) (Sig.GFOf Nat Nat S.extNodes S.extAsks S.ExtGF)
  S.rank S.extNodes) in
#check (Sig.levelOf Nat Nat (HeapLang.Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
  algs).bound

-- A theory on the level of `S` with other validities, and what it knows.
/--
info: (Sig.theoryOf Exp Val (Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
  S.extAlgebras vals).known : S.Know
-/
#guard_msgs (whitespace := lax) in
variable (vals : Validities S.level S.extAsks) in
#check Theory.known (Sig.theoryOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF S.extNodes
  S.extAsks S.rank S.extAlgebras vals)

/-- info: T.known : S.Know -/
#guard_msgs in
variable (T : Theory S.level) in
#check T.known

-- A level that is no signature's.
/-- info: (L.bound, Code L, L.Know) : Bound Ordinals.Ordinal × Type 3 × Type 3 -/
#guard_msgs in
variable (L : Formula.Level S.nodes S.asks S.Base S.GF S.rank) in
#check (L.bound, Code L, L.Know)

end Others

/-! ## Two signatures in one context -/

section Two
variable {S S' : Sig}

/--
info: (S.bound, S'.bound, S.Code, S'.Code) : Bound Ordinals.Ordinal × Bound Ordinals.Ordinal ×
  Type 3 × Type 3
-/
#guard_msgs (whitespace := lax) in
#check (S.level.bound, S'.level.bound, Code S.level, Code S'.level)

-- The base of one beside the resources of the other is the base of neither.
/-- info: iProp (Sig.BaseOf (Core S.Idx) S'.ExtRes) S.GF : Type 3 -/
#guard_msgs in
#check Lantana.iProp (Sig.BaseOf (HeapLang.Core S.Idx) S'.ExtRes) S.GF

end Two

/-! ## A closed signature -/

section Closed

/-- The standard signature, closed. -/
abbrev sig₀ : Sig := heapSig

/-- info: (sig₀.bound, sig₀.Code, sig₀.iProp) : Bound Ordinals.Ordinal × Type 3 × Type 3 -/
#guard_msgs in
#check (sig₀.level.bound, Code sig₀.level, Lantana.iProp sig₀.Base sig₀.GF)

end Closed

end LantanaTest.HeapLang.Sig.Printing

end

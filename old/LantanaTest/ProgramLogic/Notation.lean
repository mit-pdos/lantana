/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Notation
public import Lantana.BaseLogic.Ranks.World

/-! # Tests of the `lWP` notations

At a dummy instance whose call specifications are numbers (`Lwp.noSpec` is `0`) and whose
hypotheses are booleans (`Lwp.noHyp` is `false`): the notations elaborate, and the delaborator
shows them.
See `Lantana/ProgramLogic/Notation.lean`. -/

namespace LantanaTest.ProgramLogic.Notation

open Iris Lantana

noncomputable section
variable {GF : WorldSig}

local instance : Lwp (IProp GF) Nat Nat Stuckness Nat Bool Nat :=
  ⟨fun _ _ _ _ _ _ _ _ => iprop(True), false, 0⟩

example (e : Nat) (Φ : Nat → IProp GF) : IProp GF := lWP e @ 3; ⊤ {{ v, Φ v }}
example (e : Nat) (Φ : Nat → IProp GF) : IProp GF := lWP e @ 3 {{ Φ }}
example (e : Nat) (Φ : Nat → IProp GF) : IProp GF := lWP e @ 3 ?{{ Φ }}
example (e : Nat) (Φ : Nat → IProp GF) : IProp GF := lWP e @ Stuckness.NotStuck; 3; ⊤ {{ Φ }}
example (e : Nat) (Φ : Nat → IProp GF) : IProp GF := lWP e @ 3; ⊤ ?{{ v, Φ v }}

/-- Texan triples inside `iprop` (persistent); as a bare term the carrier must be known. -/
example : IProp GF := iprop(l{{{ True }}} (5 : Nat) @ 3; ⊤ l{{{ RET 5; True }}})
example :
    IProp GF := iprop(l{{{ True }}} (5 : Nat) @ 3 l{{{ (v : Nat) (w : Nat), RET v + w; True }}})
example : Prop := ⊢@{IProp GF} l{{{ True }}} (5 : Nat) @ 3 l{{{ (v : Nat), RET v; True }}}

/-- The unexpander shows the notation. -/
example (e : Nat) (Φ : Nat → IProp GF) : (lWP e @ 3; ⊤ {{ v, Φ v }}) = (lWP e @ 3 {{ Φ }}) := by
  rfl

/-- With hypotheses; the plain judgment is the one at `Lwp.noHyp`. -/
example (e : Nat) (Φ : Nat → IProp GF) (r g : Bool) : IProp GF := lWP⟨r, g⟩ e @ 3; ⊤ {{ v, Φ v }}
example (e : Nat) (Φ : Nat → IProp GF) (g : Bool) : IProp GF := lWP⟨g, g⟩ e @ 3 ?{{ Φ }}
example (e : Nat) (Φ : Nat → IProp GF) :
    (lWP e @ 3 {{ Φ }}) = Lwp.lwp (Lwp.noSpec (IProp GF) Nat Stuckness Nat)
      (Lwp.noHyp (IProp GF) Nat Stuckness Nat) false Stuckness.NotStuck 3 ⊤ e Φ := by
  rfl

/-- Against a call specification, with and without hypotheses; the judgment without one is the
one at `Lwp.noSpec`. -/
example (e J : Nat) (Φ : Nat → IProp GF) : IProp GF := lWP[J] e @ 3; ⊤ {{ v, Φ v }}
example (e J : Nat) (Φ : Nat → IProp GF) : IProp GF := lWP[J + 1] e @ 3 ?{{ Φ }}
example (e J : Nat) (Φ : Nat → IProp GF) (r g : Bool) : IProp GF :=
  lWP[J]⟨r, g⟩ e @ 3; ⊤ {{ v, Φ v }}
example (e J : Nat) (Φ : Nat → IProp GF) :
    (lWP[J] e @ 3 {{ Φ }}) = Lwp.lwp J (Lwp.noHyp (IProp GF) Nat Stuckness Nat) false
      Stuckness.NotStuck 3 ⊤ e Φ := by
  rfl
example (e : Nat) (Φ : Nat → IProp GF) (r g : Bool) :
    (lWP⟨r, g⟩ e @ 3 {{ Φ }}) = Lwp.lwp (Lwp.noSpec (IProp GF) Nat Stuckness Nat) r g
      Stuckness.NotStuck 3 ⊤ e Φ := by
  rfl

/-- Texan triples with hypotheses, inside `iprop` and as terms. -/
example (r g : Bool) : IProp GF := iprop(l⟨r, g⟩{{{ True }}} (5 : Nat) @ 3; ⊤ l{{{ RET 5; True }}})
example (r g : Bool) : Prop :=
  ⊢@{IProp GF} l⟨r, g⟩{{{ True }}} (5 : Nat) @ 3 ?l{{{ (v : Nat) (w : Nat), RET v + w; True }}}
example (r g : Bool) (Φ : Nat → IProp GF) :
    IProp GF := iprop(l⟨r, g⟩{{{ Φ 0 }}} (5 : Nat) @ 3 l{{{ v, RET v; Φ v }}} ∗ Φ 1)

/-- Texan triples against a call specification. -/
example (J : Nat) : IProp GF := iprop(l⟦J⟧{{{ True }}} (5 : Nat) @ 3; ⊤ l{{{ RET 5; True }}})
example (J : Nat) (r g : Bool) : Prop :=
  ⊢@{IProp GF} l⟦J⟧⟨r, g⟩{{{ True }}} (5 : Nat) @ 3 l{{{ (v : Nat), RET v; True }}}

/-- A law at `⟨r, g⟩` proves the plain triple by unification. -/
example (h : ∀ r g : Bool,
      ⊢@{IProp GF} l⟨r, g⟩{{{ True }}} (5 : Nat) @ 3 l{{{ v, RET v; ⌜v = 5⌝ }}}) :
    ⊢@{IProp GF} l{{{ True }}} (5 : Nat) @ 3 l{{{ v, RET v; ⌜v = 5⌝ }}} :=
  h _ _

/-! ## The delaborator shows the triples -/

/-- info: ⊢ l⟨true, false⟩{{{ True }}} 5 @ 3 l{{{ v w, RET v + w; True }}} : Prop -/
#guard_msgs in
#check ⊢@{IProp GF} l⟨true, false⟩{{{ True }}} (5 : Nat) @ 3 l{{{ v w, RET v + w; True }}}

/-- info: fun E => l⟨true, true⟩{{{ True }}} 5 @ 3 ; E ? l{{{ RET 5; True }}} : CoPset → Prop -/
#guard_msgs in
#check fun E => l⟨true, true⟩{{{ (True : IProp GF) }}} (5 : Nat) @ 3; E ? l{{{ RET 5; True }}}

/--
info: fun E Φ => lWP 5 @ 3 ; E ? {{ Φ }} : CoPset → (Nat → Lantana.IProp GF) → Lantana.IProp GF
-/
#guard_msgs in
#check fun E (Φ : Nat → IProp GF) => lWP (5 : Nat) @ 3; E ?{{ Φ }}

/-- info: ⊢ l{{{ True }}} 5 @ 3 l{{{ RET 5; True }}} : Prop -/
#guard_msgs in
#check ⊢@{IProp GF} l{{{ True }}} (5 : Nat) @ 3 l{{{ RET 5; True }}}

/--
info: fun P => iprop(∀ j, l{{{ P j }}} 5 @ j l{{{ v, RET v; P v }}}) : (Nat → Lantana.IProp GF) →
  Lantana.IProp GF
-/
#guard_msgs (whitespace := lax) in
#check fun (P : Nat → IProp GF) =>
  iprop(∀ j : Nat, l{{{ P j }}} (5 : Nat) @ j l{{{ v, RET v; P v }}})

/-- info: fun J E => lWP[J] 5 @ 3 ; E {{ v, ⌜v = 5⌝ }} : Nat → CoPset → Lantana.IProp GF -/
#guard_msgs in
#check fun J E => (lWP[J] (5 : Nat) @ 3; E {{ v, ⌜v = 5⌝ }} : IProp GF)

/--
info: fun J E => lWP[J]⟨true, false⟩ 5 @ 3 ; E ? {{ v, ⌜v = 5⌝ }} : Nat → CoPset →
  Lantana.IProp GF
-/
#guard_msgs (whitespace := lax) in
#check fun J E => (lWP[J]⟨true, false⟩ (5 : Nat) @ 3; E ?{{ v, ⌜v = 5⌝ }} : IProp GF)

/-- info: fun J => ⊢ l⟦J⟧{{{ True }}} 5 @ 3 l{{{ v, RET v; True }}} : Nat → Prop -/
#guard_msgs in
#check fun J => ⊢@{IProp GF} l⟦J⟧{{{ True }}} (5 : Nat) @ 3 l{{{ v, RET v; True }}}

/-- info: fun J => ⊢ l⟦J⟧⟨true, false⟩{{{ True }}} 5 @ 3 l{{{ RET 5; True }}} : Nat → Prop -/
#guard_msgs in
#check fun J => ⊢@{IProp GF} l⟦J⟧⟨true, false⟩{{{ True }}} (5 : Nat) @ 3 l{{{ RET 5; True }}}

/-! A continuation that is not texan is shown as it is. -/

/-- info: ⊢ ∀ Φ, Φ 0 -∗ (True -∗ Φ 0) -∗ lWP 5 @ 3 {{ Φ }} : Prop -/
#guard_msgs in
#check ⊢@{IProp GF} ∀ Φ, Φ 0 -∗ (True -∗ Φ 0) -∗ lWP (5 : Nat) @ 3 {{ Φ }}

end

end LantanaTest.ProgramLogic.Notation

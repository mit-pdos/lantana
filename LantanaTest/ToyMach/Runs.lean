/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.BytesLive

/-! Tests for the facts of the toy machine's runs and for item 5 on traces: from a live era, a
step that emits a byte pops it from the queue, and the cut ends the generation; along an assumed
behaviour, the bytes emitted grow while the era is live, a generation ends only by a cut (at
positions and on leads-to), a queue that was not empty is empty again only once more bytes are
emitted, and what was sent only grows; a goal strengthened by a property that holds from the
trigger on; item 5 from an assumed premise, with the premise written out, for the first byte, and
in the plain form where the power eventually stays on; and the axioms. -/

namespace LantanaTest.ToyMach

open Lantana Lantana.ToyMach
open Iris.ProgramLogic.PrimStep (primStep)
open scoped Lantana.TrProp

/-! ## The steps of an era -/

section Steps

variable {g b : Nat} {σ σ' : State} {e e' : Expr} {es : List Event} {efs : List Expr}

/-- From a live era, a step that emits a byte pops it from the head of the queue. -/
example (hs : primStep (e, σ) [.byteOut b] (e', σ', efs)) (hl : σ.Live g) :
    σ'.Live g ∧ σ.m.queue = b :: σ'.m.queue := by
  rcases primStep_cases_of_live hs hl with ⟨hl', ⟨h, -⟩ | ⟨b', h, hq⟩⟩ | ⟨h, -⟩
  · cases h
  · cases h
    exact ⟨hl', hq⟩
  · cases h

/-- From a live era, a step after which the era is not live is the cut: it emits `powerOff`, the
power is off and the generation is over. -/
example (hs : primStep (e, σ) es (e', σ', efs)) (hl : σ.Live g) (hl' : ¬ σ'.Live g) :
    es = [.powerOff] ∧ σ'.pow = false ∧ g < σ'.gen := by
  rcases primStep_cases_of_live hs hl with ⟨h, -⟩ | ⟨hes, hp, hg⟩
  · exact absurd h hl'
  · exact ⟨hes, hp, by omega⟩

end Steps

/-! ## Along a behaviour -/

section Runs

variable {τ : Trace (EventCfg Expr State Event)} {g : Nat}

/-- While era `g` stays live, the bytes it has emitted only grow. -/
example (hbeh : isBehavior τ) (hl : τ.now.cfg.2.Live g) {k : Nat} (hk : τ.pos ≤ k)
    (hlk : (τ.seq k).cfg.2.Live g) :
    openBytes τ.events <+: openBytes ({ τ with pos := k } : Trace _).events := by
  rcases live_or_gen_lt_of_isBehavior hbeh hl hk with ⟨-, h, -⟩ | ⟨hg, -⟩
  · exact h
  · exact absurd hlk.2 (Nat.ne_of_gt hg)

/-- A generation ends only by a cut: where era `g` is live and later generation `g` is over, the
power is off at some position in between. -/
example (hbeh : isBehavior τ) (hl : τ.now.cfg.2.Live g) {k : Nat} (hk : τ.pos ≤ k)
    (hg : g < (τ.seq k).cfg.2.gen) : ∃ j, τ.pos ≤ j ∧ (τ.seq j).cfg.2.pow = false :=
  TrProp.eventually_iff.mp
    (eventually_powerOff_of_eventually_gen_lt hbeh g ⟨hl, TrProp.eventually_iff.mpr ⟨k, hk, hg⟩⟩)

/-- On leads-to with the trigger "era `g` is live", the exception "generation `g` is over"
becomes "the power is off". -/
example (hbeh : isBehavior τ) (Q : TrProp (EventCfg Expr State Event))
    (h : ((TrProp.state fun σ _ => σ.Live g) ⇝ₜ
      (Q ∨ₜ TrProp.state fun σ _ => g < σ.gen)) τ) :
    ((TrProp.state fun σ _ => σ.Live g) ⇝ₜ (Q ∨ₜ TrProp.state fun σ _ => σ.pow = false)) τ :=
  leadsTo_or_powerOff_of_leadsTo_or_gen_lt hbeh (TrProp.subset_refl _) h

/-- A queue that was not empty is empty again in the same era only once more bytes are
emitted. -/
example (hbeh : isBehavior τ) (hl : τ.now.cfg.2.Live g) (hq : τ.now.cfg.2.m.queue ≠ [])
    {k : Nat} (hk : τ.pos ≤ k) (hlk : (τ.seq k).cfg.2.Live g)
    (hqk : (τ.seq k).cfg.2.m.queue = []) :
    (openBytes τ.events).length < (openBytes ({ τ with pos := k } : Trace _).events).length :=
  always_lt_length_openBytes_of_queue_ne_nil hbeh g _ ⟨hl, rfl, hq⟩ k hk hlk hqk

/-- What was sent only grows while the era is live. -/
example (hbeh : isBehavior τ) (hl : τ.now.cfg.2.Live g) {k : Nat} (hk : τ.pos ≤ k)
    (hlk : (τ.seq k).cfg.2.Live g) :
    (openBytes τ.events).length + τ.now.cfg.2.m.queue.length ≤
      (openBytes ({ τ with pos := k } : Trace _).events).length +
        (τ.seq k).cfg.2.m.queue.length :=
  always_le_length_openBytes_add_length_queue hbeh g _ ⟨hl, Nat.le_refl _⟩ k hk hlk

end Runs

/-! ## A rule of leads-to -/

/-- A goal strengthened by a property that holds from every trigger on. -/
example {C : Type} {P Q R : TrProp C} (τ : Trace C) (h : (P ⇝ₜ Q) τ)
    (hR : ∀ τ', P τ' → (□ₜ R) τ') : (P ⇝ₜ (Q ∧ₜ R)) τ :=
  TrProp.leadsTo_and_always τ ⟨h, fun _ _ hP => hR _ hP⟩

/-! ## Item 5 -/

section Item5

variable {τ : Trace (EventCfg Expr State Event)}

/-- Item 5 from the device's promises, on a behaviour. -/
example (hbeh : isBehavior τ) (h : devPopsLive τ) : bytesLive τ := bytesLive_of_devPopsLive hbeh h

/-- The premise written out: for every era `g` and count `e`, one more pop. -/
example (hbeh : isBehavior τ)
    (h : ∀ g e, ((TrProp.stateEvents fun σ es _ =>
        σ.Live g ∧ (openBytes es).length = e ∧ σ.m.queue ≠ [])
      ⇝ₜ ((TrProp.stateEvents fun σ es _ =>
          σ.Live g ∧ (e < (openBytes es).length ∨ σ.m.queue = [])) ∨ₜ
        TrProp.state fun σ _ => g < σ.gen)) τ) :
    bytesLive τ :=
  bytesLive_of_devPopsLive hbeh h

/-- The first byte an era sends is eventually emitted, or the power is off. -/
example (hbeh : isBehavior τ) (h : devPopsLive τ) (g : Nat) :
    ((TrProp.stateEvents fun σ es _ => σ.Live g ∧ σ.m.queue ≠ [] ∧ openBytes es = [])
      ⇝ₜ ((TrProp.stateEvents fun σ es _ => σ.Live g ∧ openBytes es ≠ []) ∨ₜ
        TrProp.state fun σ _ => σ.pow = false)) τ := by
  refine TrProp.leadsTo_mono (fun _ ⟨hl, hq, ho⟩ => ⟨hl, ?_⟩)
    (TrProp.or_mono (fun _ ⟨hl, ho⟩ => ⟨hl, List.ne_nil_of_length_pos ho⟩) (TrProp.subset_refl _))
    τ (bytesLive_of_devPopsLive hbeh h g 0)
  rw [ho, List.length_nil, Nat.zero_add]
  exact List.length_pos_iff.mpr hq

/-- Item 5 in the plain form, where the power eventually stays on. -/
example (hbeh : isBehavior τ) (h : devPopsLive τ)
    (hon : (◇ₜ □ₜ ¬ₜ TrProp.state fun σ _ => σ.pow = false) τ) :
    (◇ₜ (∀ₜ g n, (TrProp.stateEvents fun σ es _ =>
        σ.Live g ∧ n < (openBytes es).length + σ.m.queue.length)
      ⇝ₜ TrProp.stateEvents fun σ es _ => σ.Live g ∧ n < (openBytes es).length)) τ :=
  eventually_forall_leadsTo_of_bytesLive (bytesLive_of_devPopsLive hbeh h) hon

end Item5

/-! ## Axioms -/

/-- info: 'Lantana.ToyMach.live_or_gen_lt_of_isBehavior' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms live_or_gen_lt_of_isBehavior

/--
info: 'Lantana.ToyMach.eventually_powerOff_of_eventually_gen_lt' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_powerOff_of_eventually_gen_lt

/--
info: 'Lantana.ToyMach.leadsTo_or_powerOff_of_leadsTo_or_gen_lt' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leadsTo_or_powerOff_of_leadsTo_or_gen_lt

/--
info: 'Lantana.ToyMach.always_lt_length_openBytes_of_queue_ne_nil' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms always_lt_length_openBytes_of_queue_ne_nil

/--
info: 'Lantana.ToyMach.always_le_length_openBytes_add_length_queue' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms always_le_length_openBytes_add_length_queue

/-- info: 'Lantana.TrProp.leadsTo_and_always' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TrProp.leadsTo_and_always

/--
info: 'Lantana.TrProp.eventually_forall_leadsTo_of_forall_leadsTo_or' does not depend on any
  axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TrProp.eventually_forall_leadsTo_of_forall_leadsTo_or

/-- info: 'Lantana.ToyMach.bytesLive_of_devPopsLive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bytesLive_of_devPopsLive

/-- info: 'Lantana.ToyMach.eventually_forall_leadsTo_of_bytesLive' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_forall_leadsTo_of_bytesLive

end LantanaTest.ToyMach

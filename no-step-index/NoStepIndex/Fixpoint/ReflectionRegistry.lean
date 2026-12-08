/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Fixpoint.Reflection

/-! # Handler certificates, the spatial shell, and the rigid wand

The rest of the generic part of the Rocq proof of concept `SwitchCore.v`
(`docs/xv6-switch-poc.md`), after `NoStepIndex/Fixpoint/Reflection.lean`.

* *A registry of handler certificates* (`Registry`). A handler test `t` is safe when every state it
  runs into is good (`Registry.handlerSafe`); a certificate is an invariant of its runs that implies
  goodness (`Registry.Certificate`), and a handler is safe iff it has one
  (`Registry.handlerSafe_iff_exists_certificate`). An upper test is a lower test together with a
  donation of named certificates in a finite registry, disjoint from the caller's registry; a
  fresh name always exists (`Registry.disjointNames_fresh`). `Registry.reflection` instantiates
  `test_reflection`: the upper universally quantified test is the lift of the lower one, whatever
  the caller's registry, because every lower test is realized by donating a certificate under a
  fresh name.
* *The spatial shell* (`Shell`). A separating conjunction relative to a ternary join; on a product
  whose second component always splits, it commutes with the lift along the first projection
  (`Shell.sep_preimage`), hence so does a saved record made of cells, a stack and an opaque wand
  that is itself a lift (`Shell.savedRecord_preimage`).
* *The rigid wand* (`rigidWand_ne_preimage`). An upper test that needs one particular exclusive
  credential that the caller may already own: the wand is not constant on the fibre of the
  projection that forgets the ownership, so it is the lift of no lower predicate (§2.6).

| Rocq (`SwitchCore.v`) | Lean |
|---|---|
| `runs` | `Runs` |
| `handler_safe`, `certificate` | `Registry.handlerSafe`, `Registry.Certificate` |
| `cert_retained` | `Registry.Certificate.mem_of_runs` |
| `exists_cert` | `Registry.handlerSafe_iff_exists_certificate` |
| `high_heap`, `disjoint_names` | `Registry.HighHeap`, `Registry.DisjointNames` |
| `next_name`, `name_bound` | `Registry.nextName`, `Registry.lt_nextName` |
| `disjoint_fresh` | `Registry.disjointNames_fresh` |
| `prepared_test` (record) | `Registry.PreparedTest` |
| `lower_adm`, `upper_adm` | `Registry.lowerAdm`, `Registry.upperAdm` |
| `upper_obs` | `Registry.upperObs` |
| `registry_wand` | `Registry.reflection` |
| `sep`, `product_join` | `Shell.sep`, `Shell.ProductJoin` |
| `sep_transfer` | `Shell.sep_preimage` |
| `saved_record_transfer` | `Shell.savedRecord_preimage` |
| `rigid_wand`, `no_lower_rigid_wand` | `rigidWand`, `rigidWand_ne_preimage` |

Deviations. `Registry.nextName` is defined on lists of pairs `Nat × α` for every `α`, so the
instance reuses it for its credentials. `sep_transfer` takes the lifted predicates directly instead
of predicates equal to them.

Naming: sets and set-valued maps are lowerCamelCase (`handlerSafe`, `lowerAdm`, `sep`), relations
and propositions UpperCamelCase (`Certificate`, `DisjointNames`, `ProductJoin`). -/

@[expose] public section

namespace NoStepIndex
namespace Lattice

/-- The states that a transition relation reaches from `start` in finitely many steps. -/
inductive Runs {S : Type _} (step : S → S → Prop) (start : S) : S → Prop
  | /-- The start is reached. -/
    refl : Runs step start start
  | /-- A step from a reached state reaches its target. -/
    tail {a b : S} : Runs step start a → step a b → Runs step start b

/-! ## A registry of handler certificates -/

namespace Registry

section Certificates
variable {T S : Type _} (entry : T → S) (step : T → S → S → Prop) (good : T → S → Prop)

/-- The handler tests whose runs, from their entry state, only reach good states. -/
def handlerSafe : T → Prop := fun t => ∀ s, Runs (step t) (entry t) s → good t s

/-- A certificate for the handler test `t`: a predicate `E` on states that holds at the entry, is
preserved by the steps, and implies goodness. -/
structure Certificate (t : T) (E : S → Prop) : Prop where
  /-- The certificate holds at the entry. -/
  entry_mem : E (entry t)
  /-- The certificate is preserved by the steps. -/
  step_mem : ∀ x y, E x → step t x y → E y
  /-- The certificate implies goodness. -/
  good_of_mem : ∀ x, E x → good t x

variable {entry step good}

/-- A certificate holds on every run. -/
theorem Certificate.mem_of_runs {t : T} {E : S → Prop} (hE : Certificate entry step good t E)
    {s : S} (hr : Runs (step t) (entry t) s) : E s := by
  induction hr with
  | refl => exact hE.entry_mem
  | tail _ hst ih => exact hE.step_mem _ _ ih hst

/-- A handler test is safe iff it has a certificate; the reached states are one. -/
theorem handlerSafe_iff_exists_certificate {t : T} :
    handlerSafe entry step good t ↔ ∃ E, Certificate entry step good t E :=
  ⟨fun h => ⟨Runs (step t) (entry t), ⟨.refl, fun _ _ hx hst => .tail hx hst, h⟩⟩,
    fun ⟨_, hE⟩ s hr => hE.good_of_mem s (hE.mem_of_runs hr)⟩

end Certificates

/-- A finite upper registry: named predicates on states. -/
abbrev HighHeap (S : Type _) := List (Nat × (S → Prop))

/-- Two registries use disjoint names. -/
def DisjointNames {S : Type _} (g d : HighHeap S) : Prop :=
  ∀ n E E', (n, E) ∈ g → (n, E') ∈ d → False

/-- A name above every name of a list of named entries. -/
def nextName {α : Type _} : List (Nat × α) → Nat
  | [] => 0
  | (n, _) :: gs => n + nextName gs + 1

/-- Every name of the list is below `nextName`. -/
theorem lt_nextName {α : Type _} {g : List (Nat × α)} {n : Nat} {a : α} (h : (n, a) ∈ g) :
    n < nextName g := by
  induction g with
  | nil => nomatch h
  | cons e gs ih =>
    obtain ⟨m, b⟩ := e
    change n < m + nextName gs + 1
    cases h with
    | head => omega
    | tail _ h => have := ih h; omega

/-- A one-entry registry under `nextName` is disjoint from the registry. -/
theorem disjointNames_fresh {S : Type _} (g : HighHeap S) (E : S → Prop) :
    DisjointNames g [(nextName g, E)] := by
  intro n D D' hn hD'
  cases hD' with
  | head => exact Nat.lt_irrefl _ (lt_nextName hn)
  | tail _ h => nomatch h

/-- A prepared upper test: a lower test together with a donated registry that holds, under the
name `key`, the certificate `env` of the handler. -/
structure PreparedTest (T S : Type _) where
  /-- The underlying lower test. -/
  baseTest : T
  /-- The donated registry. -/
  donation : HighHeap S
  /-- The name of the handler's certificate. -/
  key : Nat
  /-- The handler's certificate. -/
  env : S → Prop

section Tests
variable {L T S : Type _} (entry : T → S) (step : T → S → S → Prop) (good : T → S → Prop)
  (rawAdm lowObs : L → T → Prop)

/-- The admissible lower tests: raw admissibility and a safe handler. -/
def lowerAdm : L → T → Prop := fun l t => rawAdm l t ∧ handlerSafe entry step good t

/-- The admissible upper tests at a caller `(l, g)` with registry `g`: raw admissibility, a
donation disjoint from `g` with distinct names, and a certificate of the handler registered in it
under `key`. -/
def upperAdm : L × HighHeap S → PreparedTest T S → Prop := fun w u =>
  rawAdm w.1 u.baseTest ∧ DisjointNames w.2 u.donation ∧ (u.donation.map Prod.fst).Nodup ∧
    (u.key, u.env) ∈ u.donation ∧ Certificate entry step good u.baseTest u.env

/-- The upper outcome: the lower outcome, the certificate still registered in the joint
registry, and the certificate holding on every run of the handler. -/
def upperObs : L × HighHeap S → PreparedTest T S → Prop := fun w u =>
  lowObs w.1 u.baseTest ∧ (u.key, u.env) ∈ w.2 ++ u.donation ∧
    ∀ s, Runs (step u.baseTest) (entry u.baseTest) s → u.env s

/-- The registry instance of `test_reflection`: the upper universally quantified test is the
lift of the lower one, for every caller registry. A lower test is realized by donating a
certificate of its handler under a fresh name. -/
theorem reflection :
    allTests (upperAdm entry step good rawAdm) (upperObs entry step lowObs) =
      preimage Prod.fst (allTests (lowerAdm entry step good rawAdm) lowObs) :=
  test_reflection PreparedTest.baseTest
    (fun _ _ _ ⟨hA, _, _, _, hE⟩ => ⟨hA, handlerSafe_iff_exists_certificate.2 ⟨_, hE⟩⟩)
    (fun _ _ _ ⟨_, _, _, hin, hE⟩ hO =>
      ⟨hO, List.mem_append_right _ hin, fun _ hr => hE.mem_of_runs hr⟩)
    (fun _ g t ⟨hA, hF⟩ =>
      (handlerSafe_iff_exists_certificate.1 hF).elim fun E hE =>
        ⟨⟨t, [(nextName g, E)], nextName g, E⟩,
          ⟨hA, disjointNames_fresh g E, by simp, List.mem_singleton_self _, hE⟩,
          fun hO => hO.1⟩)

end Tests

end Registry

/-! ## The spatial shell -/

namespace Shell
variable {R G : Type _}

/-- The separating conjunction relative to a ternary join relation. -/
def sep (join : R → R → R → Prop) (P Q : R → Prop) : R → Prop :=
  fun r => ∃ x y, join x y r ∧ P x ∧ Q y

/-- The componentwise join on a product. -/
def ProductJoin (JL : R → R → R → Prop) (JG : G → G → G → Prop) (x y z : R × G) : Prop :=
  JL x.1 y.1 z.1 ∧ JG x.2 y.2 z.2

variable {JL : R → R → R → Prop} {JG : G → G → G → Prop}

/-- The separating conjunction commutes with the lift along the first projection, when every
upper component splits. -/
theorem sep_preimage (hsplit : ∀ g, ∃ a b, JG a b g) (P Q : R → Prop) :
    sep (ProductJoin JL JG) (preimage Prod.fst P) (preimage Prod.fst Q) =
      preimage Prod.fst (sep JL P Q) := by
  funext ⟨r, g⟩
  refine propext ⟨fun ⟨⟨a, _⟩, ⟨b, _⟩, ⟨hab, _⟩, ha, hb⟩ => ⟨a, b, hab, ha, hb⟩, ?_⟩
  rintro ⟨a, b, hab, ha, hb⟩
  obtain ⟨i, j, hij⟩ := hsplit g
  exact ⟨(a, i), (b, j), ⟨hab, hij⟩, ha, hb⟩

/-- A saved record (cells, stack, and an opaque wand) is the lift of the lower record when the
opaque wand is the lift of the lower field. -/
theorem savedRecord_preimage (hsplit : ∀ g, ∃ a b, JG a b g) (cells stack field : R → Prop)
    (callerWand : R × G → Prop) (h : callerWand = preimage Prod.fst field) :
    sep (ProductJoin JL JG) (preimage Prod.fst cells)
        (sep (ProductJoin JL JG) (preimage Prod.fst stack) callerWand) =
      preimage Prod.fst (sep JL cells (sep JL stack field)) := by
  rw [h, sep_preimage hsplit, sep_preimage hsplit]

end Shell

/-! ## The rigid wand -/

/-- An upper wand whose only test needs an exclusive credential: with the credential already
owned (`true`) no test is admissible, without it (`false`) the test is admissible and fails. -/
def rigidWand : Bool → Prop := allTests (fun g (_ : Unit) => g = false) (fun _ _ => False)

/-- The rigid wand is not constant on the fibre of the projection that forgets the ownership of
the credential, so it is the lift of no lower predicate (§2.6). -/
theorem rigidWand_ne_preimage (Q : Unit → Prop) : rigidWand ≠ preimage (fun _ => ()) Q := by
  intro h
  have ht : rigidWand true := fun _ h => Bool.noConfusion h
  have hf : rigidWand false := (congrFun h false).mpr ((congrFun h true).mp ht)
  exact hf () rfl

end Lattice
end NoStepIndex

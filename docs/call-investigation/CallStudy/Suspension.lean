import CallStudy.Service
import CallStudy.Machine

/-! A suspended process can yield repeatedly or return into its older
continuation. A latent fault at one entry is tested only when it runs. -/

noncomputable section
namespace NoStepIndex.CallStudy.Suspension
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc)
open HeapLangNotation Ordinals
open Machine (bound post rank ownAt exclusive)
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask
  (CellU Base CellGF WProp cellInv cellInv_acc)

inductive PC where
  | proc (n : Nat)
  | sched (n : Nat)
open PC

def other : PC → PC
  | proc n => sched n
  | sched n => proc n

def level : PC → Nat
  | proc n | sched n => n

inductive Next : PC → PC → Prop where
  | switch (i) : Next i (other i)
  | pop (n) : Next (proc (n+1)) (proc n)

inductive Step : PC × Option PC → List Unit → PC × Option PC × List PC → Prop where
  | move {i j s} : s ≠ some i → Next i j → Step (i, s) [] (j, s, [])

instance : Language PC (Option PC) Unit Empty where
  primStep := Step
  toVal _ := none
  ofVal w := nomatch w
  coe_of_toVal_eq_some := by intros; contradiction
  toVal_coe w := nomatch w
  val_stuck _ := rfl

abbrev addr (n k : Nat) : Loc := ⟨↑(4*n + k)⟩

def key : PC → Loc
  | proc n => addr n 0
  | sched n => addr n 1

def tag : PC → Loc
  | proc n => addr n 2
  | sched n => addr n 3

abbrev privateCell (i : PC) := ownAt (key i)
abbrev marker (i : PC) := ownAt (tag i)

def state : Option PC → WProp
  | some i => privateCell i
  | none => iprop(True)

scoped instance : ProgramG Base CellGF (Option PC) Empty where
  stateInterp := state
  forkPost := post

abbrev Table := PC → WProp
abbrev arm (G : Table) (i : PC) := iprop(marker i ∗ G i)
abbrev body (G : Table) (n : Nat) := iprop(arm G (proc n) ∨ arm G (sched n))
abbrev read (G : Table) : (s : Ordinal.{0}) → LabelAt Base CellGF CellU s → WProp
  | _, .cell l => body G l.n.toNat
abbrev world (G : Table) := dec (read G)
abbrev handle (n : Nat) := cellInv ⊤ Rank.zero ⟨n⟩
abbrev held (i : PC) := iprop(marker i ∗ handle (level i))

/-- The peer can arrive in the lock or directly. In either case the
holder retains its own marker outside the lock. -/
abbrev input (G : Table) (i : PC) :=
  iprop(marker i ∗ (handle (level i) ∨ arm G (other i)))

abbrev jobs : Claims Base CellGF CellU PC Empty PC where
  dec := world
  mask _ := ⊤
  expr := id
  pre := input
  post _ _ := post

abbrev V := jobs.valid bound ∅
abbrev E := Frame.evidence jobs bound

variable {G : Table} {i j : PC}

theorem rank_arm (h : FitsAll rank G) (i : PC) : Fits rank (arm G i) :=
  (fits_pointsTo _ _ _).sep (h i)

theorem ranked : jobs.AtRank rank where
  decBelow G h := DecBelow.dec_of_fits (D := read G) fun _ c _ => by
    cases c
    exact (rank_arm h _).or (rank_arm h _)
  fits_pre G h i := (fits_pointsTo _ _ _).sep <|
    (fits_invAt (Rank.lt_succ _)).or (rank_arm h _)
  fits_post _ _ _ v := nomatch v
  fits_stateInterp s := by
    cases s
    · exact fits_true _
    · exact fits_pointsTo _ _ _
  fits_forkPost v := nomatch v

theorem stored (n : Nat) :
    Storable (read E) Rank.zero (body E n) ∧ Fits rank (body E n) := by
  have h := Frame.ranked jobs ranked
  exact ⟨⟨.cell ⟨n⟩, rfl⟩, (rank_arm h _).or (rank_arm h _)⟩

theorem allocate (i : PC) :
    arm G (other i) ⊢ fupd bound (world G) ⊤ ⊤ (handle (level i)) := by
  refine Entails.trans ?_ (invAt_alloc (D := read G) (r := Rank.zero)
    (CellU.cell ⟨level i⟩) ⊤)
  cases i
  · exact or_intro_r
  · exact or_intro_l

theorem deliver : held i ⊢ input G i := sep_mono_right or_intro_l

theorem store : input G i ⊢ fupd bound (world G) ⊤ ⊤ (held i) :=
  (sep_mono_right (or_elim fupd_intro (allocate i))).trans fupd_frame_left

theorem arms : body G (level i) = iprop(arm G i ∨ arm G (other i)) := by
  cases i
  · rfl
  · exact Std.le_antisymm or_comm.1 or_comm.1

theorem exchange :
    G i ∗ held i ⊢ fupd bound (world G) ⊤ ⊤ iprop(G (other i) ∗ held (other i)) := by
  iintro ⟨Hk, Hm, #I⟩
  imod cellInv_acc (D := read G) subset_refl $$ I with ⟨Ha, Hclose⟩
  have eq : read G Rank.zero (.cell ⟨level i⟩) =
      iprop(arm G i ∨ arm G (other i)) := arms
  rw [eq]
  icases Ha with (H | H)
  · icases H with ⟨Hbad, -⟩
    iapply false_elim
    iapply exclusive (tag i) $$ [$Hm $Hbad]
  imod Hclose $$ [Hm Hk]
  · ileft
    unfold arm
    iframe Hm Hk
  imodintro
  icases H with ⟨Hm, Hk⟩
  have same : level (other i) = level i := by cases i <;> rfl
  unfold held
  rw [same]
  iframe Hk Hm I

abbrev start (G : Table) (i : PC) := initialWP jobs bound G ⊤ i post
abbrev after (G : Table) (i : PC) := resumeWP jobs bound G ⊤ i post

theorem wake : G i ∗ held i ⊢ after G i :=
  (sep_mono_right deliver).trans (resume jobs (c := i) rfl)

/-- A private cell licenses one instruction. The same resources can be
reassembled on the successor side of that step. -/
theorem move {R : WProp} (keyed : R ⊢ privateCell i)
    (go : ∀ j, Next i j → R ⊢ after G j) : R ⊢ start G i := by
  refine Entails.trans ?_ wpPre_gwp
  rw [wpPre_of_toVal_none (e := i) rfl]
  iintro H %s Hs
  by_cases bad : s = some i
  · subst s
    iapply false_elim
    ihave H := keyed $$ H
    iapply exclusive (key i)
    isplitl [H]
    · iexact H
    · exact .rfl
  · imod fupd_mask_subset (β := bound) (d := world G) empty_subset with Hclose
    imodintro
    isplitr
    · ipureintro
      exact ⟨_, _, _, _, Step.move bad (Next.switch i)⟩
    iintro %obs %j %s' %es %st
    cases st with
    | move _ edge =>
      imod Hclose
      imodintro
      isplitl [Hs]
      · iexact Hs
      isplitl [H]
      · iapply go j edge $$ H
      · iempintro

abbrev layer (n : Nat) := iprop(privateCell (proc (n+1)) ∗ held (proc n))

/-- A fresh outer continuation encloses the entire old continuation,
with its original means of getting back to its peer. -/
def env (G : Table) : Table
  | proc 0 => privateCell (proc 0)
  | proc (n+1) => iprop(layer n ∗ G (proc n))
  | sched n => privateCell (sched n)

theorem mono : Lattice.Monotone env := by
  rintro X Y h (⟨_ | n⟩ | n)
  · exact .rfl
  · exact sep_mono_right (h _)
  · exact .rfl

theorem keyed (i : PC) : env G i ⊢ privateCell i := by
  cases i with
  | sched => exact .rfl
  | proc n =>
    cases n
    · exact .rfl
    · exact sep_elim_left.trans sep_elim_left

/-- Two immediate operations. A client can park a continuation or
exchange it for the peer in one update. Neither operation executes code. -/
def services (G : Table) : Prop := env G ≤ G ∧
  ∀ i, env G i ∗ input G i ⊢ fupd bound (world G) ⊤ ⊤ iprop(G (other i) ∗ held (other i))

theorem provide (issue : env G ≤ G) : services G := by
  refine ⟨issue, fun i => ?_⟩
  iintro ⟨Hk, Hin⟩
  imod store $$ Hin with H
  iapply exchange
  isplitl [Hk]
  · exact issue i
  · iexact H

theorem proof (ops : services G) (i : PC) : env G i ∗ input G i ⊢ start G i := by
  refine move (sep_elim_left.trans (keyed i)) ?_
  intro j edge
  cases edge with
  | switch =>
    iintro H
    imod ops.2 i $$ H with H'
    iapply wake $$ H'
  | pop n =>
    unfold env
    iintro ⟨⟨⟨-, Hold⟩, Hk⟩, -⟩
    iapply wake $$ [$Hk $Hold]

theorem link (g : Retain.stage V G) : services G :=
  Service.link bound jobs id env mono services (fun _ _ => provide) (fun _ _ => proof) G g

theorem build (g : Retain.stage V G) : env G ≤ G := (link g).1

theorem wrapper (n : Nat) : layer n ⊢ Frame.map V (proc n) (proc (n+1)) :=
  Frame.map_iff.mpr fun _ g => build g (proc (n+1))

theorem base : privateCell (proc 0) ⊢ E (proc 0) :=
  build (G := E) Lattice.generated_known (proc 0)

theorem pinned (n : Nat) : privateCell (sched n) ⊢ E (sched n) :=
  build (G := E) Lattice.generated_known (sched n)

theorem push (n : Nat) : layer n ∗ E (proc n) ⊢ E (proc (n+1)) :=
  (sep_mono_left (wrapper n)).trans Frame.deliver

abbrev wp (i : PC) := pwp bound (world E) ∅ ⊥ ⊤ i post

theorem execute (i : PC) : E i ∗ input E i ⊢ wp i :=
  Frame.run jobs bound

end NoStepIndex.CallStudy.Suspension

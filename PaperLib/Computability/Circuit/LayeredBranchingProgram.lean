module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layered Multi-Output and Oblivious Branching Programs

This module formalizes deterministic and randomized layered branching programs for
time-space tradeoff analysis of decision, single-output, and multi-output problems under
standard Lean axioms.

A deterministic layered branching program of time `T` and space `S` is a layered directed
acyclic graph with at most `T + 1` vertex layers, each of width at most `2 ^ S`, starting
from a designated vertex in layer `0`. At each non-terminal layer, a vertex queries an
input coordinate `i : ι` and follows the outgoing edge labeled with `x i : D` to the next
layer; for multi-output problems, each edge may emit a finite list of output statements in
`Out`. A branching program is *oblivious* if all vertices in any given layer query the same
input coordinate. A randomized layered branching program is a probability mass function over
deterministic programs sharing the same time and space bounds, and has *one-way access to
random bits* when its per-layer query, transition, and output tables are mutually
independent across layers.

## Main definitions

* `PaperLib.LayeredBranchingProgram`: deterministic layered multi-output branching programs.
* `PaperLib.LayeredBranchingProgram.HasTimeSpace`: space `S` (width `≤ 2 ^ S`) and time `T`
  (at most `T + 1` vertex layers).
* `PaperLib.LayeredBranchingProgram.IsOblivious`: uniform query coordinate within each layer.
* `PaperLib.LayeredBranchingProgram.pathOutputs`: set of output statements emitted along the
  computation path on an input.
* `PaperLib.LayeredBranchingProgram.ComputesSet`, `ComputesSetRel`, `ComputesVec`: set,
  relational, and complete/consistent vector computation predicates.
* `PaperLib.LayeredBranchingProgram.stageOutputsFrom`: outputs emitted across a contiguous
  stage `[a, b)` starting from a prescribed vertex at layer `a`.
* `PaperLib.LayerTransition`, `PaperLib.pmfPiFin`,
  `PaperLib.RandomizedLayeredBP`: randomized layered branching programs and one-way access
  to randomness via independent layer distributions.
* `PaperLib.TerminalBranchingProgram`: layered branching programs returning a single output
  label at the final layer (specializing to Boolean decision branching programs).
* `PaperLib.AdaptiveQueryMachine`: bounded-step stateful multi-output query machines
  compiling directly into `LayeredBranchingProgram`.

## Main results

* `PaperLib.LayeredBranchingProgram.stageOutputsFrom_congr_of_isOblivious`: in an oblivious
  program, the outputs emitted during a stage from a fixed starting vertex depend only on
  the input values queried during that stage.
* `PaperLib.LayeredBranchingProgram.exists_stage_card_le`: splitting a program into stages
  of length `b` covers all emitted outputs with stages querying at most `b` coordinates.
* `PaperLib.RandomizedLayeredBP.exists_det_good_inputs_of_computesSetWithProb`: Yao's
  averaging principle extracting a deterministic program from a randomized one that succeeds
  on a matching fraction of uniformly random inputs.
* `PaperLib.AdaptiveQueryMachine.pathOutputs_toLayeredBP`: compilation of an adaptive
  multi-output query machine preserves emitted outputs and respects space/time bounds.

## References

* A. Borodin and S. A. Cook, *A time-space tradeoff for sorting on a general sequential
  model of computation*, SIAM J. Comput. 11 (1982), no. 2, 287–297, doi:10.1137/0211022.
* P. Beame, *A general sequential time-space tradeoff for finding unique elements*,
  SIAM J. Comput. 20 (1991), no. 2, 270–277, doi:10.1137/0220017.
* J. E. Savage, *Models of Computation: Exploring the Power of Computing*, Addison-Wesley,
  1998, Section 10.11, ISBN 978-0-201-89539-1.
* S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012,
  ISBN 978-3-642-24507-7.
* Huacheng Yu, Wei Zhan, *Randomized vs. Deterministic Separation in Time-Space Tradeoffs of
  Multi-Output Functions*, arXiv:2306.15817 (2023) (CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Deterministic layered multi-output branching programs -/

/-- A deterministic layered multi-output branching program over input coordinates `ι`,
input domain `D`, and output statements `Out`. It has `time + 1` vertex layers indexed by
`Fin (time + 1)`, with `width t` vertices in layer `t`, a unique initial vertex `start` in
layer `0`, and at each layer `t : Fin time` and vertex `v` a queried coordinate
`query t v : ι`, a transition `step t v : D → Fin (width t.succ)`, and an edge output list
`emit t v : D → List Out`. -/
structure LayeredBranchingProgram (ι D Out : Type*) where
  /-- Number of query steps; the program has `time + 1` vertex layers. -/
  time : ℕ
  /-- Number of vertices in each vertex layer `0, ..., time`. -/
  width : Fin (time + 1) → ℕ
  /-- Designated initial vertex in layer `0`. -/
  start : Fin (width 0)
  /-- Input coordinate queried at layer `t` and vertex `v`. -/
  query : (t : Fin time) → Fin (width t.castSucc) → ι
  /-- Next-layer vertex reached from `(t, v)` upon reading `d : D`. -/
  step : (t : Fin time) → Fin (width t.castSucc) → D → Fin (width t.succ)
  /-- Output statements emitted on the edge from `(t, v)` labeled `d : D`. -/
  emit : (t : Fin time) → Fin (width t.castSucc) → D → List Out

namespace LayeredBranchingProgram

section Core

variable {ι D Out : Type*} (P : LayeredBranchingProgram ι D Out)

/-- `P` has space at most `S` and time at most `T`: it has at most `T + 1` vertex layers
(equivalently `P.time ≤ T`) and each layer contains at most `2 ^ S` vertices. -/
def HasTimeSpace (S T : ℕ) : Prop :=
  P.time ≤ T ∧ ∀ t : Fin (P.time + 1), P.width t ≤ 2 ^ S

/-- Characterization of `HasTimeSpace`. -/
theorem hasTimeSpace_iff {S T : ℕ} :
    P.HasTimeSpace S T ↔ P.time ≤ T ∧ ∀ t : Fin (P.time + 1), P.width t ≤ 2 ^ S :=
  Iff.rfl

/-- Monotonicity of time-space bounds. -/
theorem HasTimeSpace.mono {P : LayeredBranchingProgram ι D Out} {S S' T T' : ℕ}
    (h : P.HasTimeSpace S T) (hS : S ≤ S') (hT : T ≤ T') : P.HasTimeSpace S' T' :=
  ⟨h.1.trans hT, fun t ↦ (h.2 t).trans (Nat.pow_le_pow_right (by norm_num) hS)⟩

/-- `P` is *oblivious* if all vertices in each non-terminal layer query the same input
coordinate. -/
def IsOblivious : Prop :=
  ∀ (t : Fin P.time) (u v : Fin (P.width t.castSucc)), P.query t u = P.query t v

/-- Characterization of `IsOblivious`. -/
theorem isOblivious_iff :
    P.IsOblivious ↔
      ∀ (t : Fin P.time) (u v : Fin (P.width t.castSucc)), P.query t u = P.query t v :=
  Iff.rfl

/-- The vertex reached at layer `t` along the unique computation path on input `x`. -/
def stateAt (x : ι → D) : (t : Fin (P.time + 1)) → Fin (P.width t) :=
  Fin.induction P.start fun t v ↦ P.step t v (x (P.query t v))

@[simp]
theorem stateAt_zero (x : ι → D) : P.stateAt x 0 = P.start :=
  Fin.induction_zero _ _

@[simp]
theorem stateAt_succ (x : ι → D) (t : Fin P.time) :
    P.stateAt x t.succ =
      P.step t (P.stateAt x t.castSucc) (x (P.query t (P.stateAt x t.castSucc))) :=
  Fin.induction_succ _ _ t

/-- Every layer of a program over a nonempty input domain has positive width. -/
theorem width_pos [Nonempty D] (t : Fin (P.time + 1)) : 0 < P.width t := by
  let d₀ : D := Classical.arbitrary D
  exact (P.stateAt (fun _ ↦ d₀) t).pos

/-- The canonical coordinate queried at layer `t` of an oblivious branching program over a
nonempty domain. -/
def obliviousQuery [Nonempty D] (hP : P.IsOblivious) (t : Fin P.time) : ι :=
  let _ := hP
  P.query t ⟨0, P.width_pos t.castSucc⟩

/-- Every vertex in layer `t` of an oblivious branching program queries
`P.obliviousQuery hP t`. -/
theorem query_eq_obliviousQuery [Nonempty D] (hP : P.IsOblivious) (t : Fin P.time)
    (v : Fin (P.width t.castSucc)) :
    P.query t v = P.obliviousQuery hP t :=
  hP t v ⟨0, P.width_pos t.castSucc⟩

/-- The list of output statements emitted at step `t` on input `x`. -/
def stepOutputs (x : ι → D) (t : Fin P.time) : List Out :=
  let v := P.stateAt x t.castSucc
  P.emit t v (x (P.query t v))

/-- Membership in `stepOutputs`. -/
theorem mem_stepOutputs_iff {x : ι → D} {t : Fin P.time} {o : Out} :
    o ∈ P.stepOutputs x t ↔
      o ∈ P.emit t (P.stateAt x t.castSucc) (x (P.query t (P.stateAt x t.castSucc))) := by
  rfl

/-- The full list of output statements emitted along the computation path on input `x`. -/
def pathOutputList (x : ι → D) : List Out :=
  (List.finRange P.time).flatMap (P.stepOutputs x)

/-- Membership in `pathOutputList` holds iff the statement is emitted at some layer `t`. -/
theorem mem_pathOutputList_iff {x : ι → D} {o : Out} :
    o ∈ P.pathOutputList x ↔ ∃ t : Fin P.time, o ∈ P.stepOutputs x t := by
  simp [pathOutputList]

/-- The finite set of output statements emitted along the computation path on input `x`. -/
def pathOutputs [DecidableEq Out] (x : ι → D) : Finset Out :=
  (P.pathOutputList x).toFinset

/-- Membership in `pathOutputs` holds iff the statement is emitted at some layer `t`. -/
theorem mem_pathOutputs_iff [DecidableEq Out] {x : ι → D} {o : Out} :
    o ∈ P.pathOutputs x ↔ ∃ t : Fin P.time, o ∈ P.stepOutputs x t := by
  rw [pathOutputs, List.mem_toFinset, mem_pathOutputList_iff]

/-- In an oblivious program, two inputs agreeing on all queried coordinates produce the
same state at every layer. -/
theorem stateAt_congr_of_isOblivious [Nonempty D] (hP : P.IsOblivious) {x y : ι → D}
    (hxy : ∀ t : Fin P.time, x (P.obliviousQuery hP t) = y (P.obliviousQuery hP t))
    (t : Fin (P.time + 1)) :
    P.stateAt x t = P.stateAt y t := by
  induction t using Fin.induction with
  | zero => simp
  | succ t ih =>
    simp only [stateAt_succ, ih, P.query_eq_obliviousQuery hP t, hxy t]

/-- In an oblivious program, two inputs agreeing on all queried coordinates produce the
exact same output set. -/
theorem pathOutputs_congr_of_isOblivious [Nonempty D] [DecidableEq Out] (hP : P.IsOblivious)
    {x y : ι → D}
    (hxy : ∀ t : Fin P.time, x (P.obliviousQuery hP t) = y (P.obliviousQuery hP t)) :
    P.pathOutputs x = P.pathOutputs y := by
  ext o
  simp only [mem_pathOutputs_iff, stepOutputs]
  refine exists_congr fun t ↦ ?_
  rw [P.stateAt_congr_of_isOblivious hP hxy t.castSucc,
    P.query_eq_obliviousQuery hP t, hxy t]

/-- `P` computes a set-valued multi-output function `F : (ι → D) → Finset Out`. -/
def ComputesSet [DecidableEq Out] (F : (ι → D) → Finset Out) : Prop :=
  ∀ x : ι → D, P.pathOutputs x = F x

/-- Characterization of `ComputesSet`. -/
theorem computesSet_iff [DecidableEq Out] {F : (ι → D) → Finset Out} :
    P.ComputesSet F ↔ ∀ x : ι → D, P.pathOutputs x = F x :=
  Iff.rfl

/-- `P` solves a relational multi-output problem `R : (ι → D) → Finset Out → Prop`. -/
def ComputesSetRel [DecidableEq Out] (R : (ι → D) → Finset Out → Prop) : Prop :=
  ∀ x : ι → D, R x (P.pathOutputs x)

/-- Characterization of `ComputesSetRel`. -/
theorem computesSetRel_iff [DecidableEq Out] {R : (ι → D) → Finset Out → Prop} :
    P.ComputesSetRel R ↔ ∀ x : ι → D, R x (P.pathOutputs x) :=
  Iff.rfl

/-- `P` computes a vector-valued multi-output function `F : (ι → D) → (κ → R)` by emitting
complete and consistent coordinate assignments `(j, F x j)` along every computation path. -/
def ComputesVec {κ R : Type*} [DecidableEq κ] [DecidableEq R]
    (P : LayeredBranchingProgram ι D (κ × R)) (F : (ι → D) → (κ → R)) : Prop :=
  ∀ (x : ι → D) (j : κ) (r : R), (j, r) ∈ P.pathOutputs x ↔ r = F x j

/-- Characterization of `ComputesVec`. -/
theorem computesVec_iff {κ R : Type*} [DecidableEq κ] [DecidableEq R]
    {P : LayeredBranchingProgram ι D (κ × R)} {F : (ι → D) → (κ → R)} :
    P.ComputesVec F ↔
      ∀ (x : ι → D) (j : κ) (r : R), (j, r) ∈ P.pathOutputs x ↔ r = F x j :=
  Iff.rfl

/-- The graph of a vector `g : κ → R` as a finite set of index-value pairs `(j, g j)`. -/
def vecGraph {κ R : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq R] (g : κ → R) :
    Finset (κ × R) :=
  Finset.univ.image fun j ↦ (j, g j)

@[simp]
theorem mem_vecGraph {κ R : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq R]
    {g : κ → R} {p : κ × R} :
    p ∈ vecGraph g ↔ p.2 = g p.1 := by
  rcases p with ⟨j, r⟩
  simp only [vecGraph, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨_, rfl, rfl⟩; rfl
  · intro hr; exact ⟨j, rfl, hr.symm⟩

@[simp]
theorem card_vecGraph {κ R : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq R] (g : κ → R) :
    (vecGraph g).card = Fintype.card κ := by
  rw [vecGraph, Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1, Finset.card_univ]

/-- Computing a vector function `F` is equivalent to computing the set-valued function
`x ↦ vecGraph (F x)`. -/
theorem computesVec_iff_computesSet {κ R : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq R]
    {P : LayeredBranchingProgram ι D (κ × R)} {F : (ι → D) → (κ → R)} :
    P.ComputesVec F ↔ P.ComputesSet (fun x ↦ vecGraph (F x)) := by
  constructor
  · intro h x
    ext ⟨j, r⟩
    rw [h x j r, mem_vecGraph]
  · intro h x j r
    rw [h x, mem_vecGraph]

/-! ### Stage decomposition for time-space lower bounds -/

/-- Advance `P` on input `x` across the layer interval `[a, a + len)` starting from vertex
`v` at layer `a`, returning the final vertex at layer `a + len` and all emitted outputs. -/
def runInterval (x : ι → D) :
    (a len : ℕ) → (h : a + len ≤ P.time) →
      Fin (P.width ⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a len).trans h)⟩) →
      Fin (P.width ⟨a + len, Nat.lt_succ_of_le h⟩) × List Out
  | a, 0, _, v =>
    (v.cast (by congr 1), [])
  | a, len + 1, h, v =>
    let t : Fin P.time := ⟨a, by omega⟩
    let v0 : Fin (P.width t.castSucc) := v
    let d := x (P.query t v0)
    let out0 := P.emit t v0 d
    let v1 : Fin (P.width ⟨a + 1, by omega⟩) := P.step t v0 d
    let res := runInterval x (a + 1) len (by omega) v1
    (res.1.cast (by congr 1; ext; dsimp; omega), out0 ++ res.2)

/-- Running `runInterval` from the actual computation-path vertex `P.stateAt x ⟨a, _⟩`
reaches `P.stateAt x ⟨a + len, _⟩` and emits the exact outputs from steps `a ≤ t < a + len`. -/
theorem runInterval_stateAt (x : ι → D) (a len : ℕ) (h : a + len ≤ P.time) :
    (P.runInterval x a len h
        (P.stateAt x ⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a len).trans h)⟩)).1 =
      P.stateAt x ⟨a + len, Nat.lt_succ_of_le h⟩ ∧
    ∀ o : Out,
      o ∈ (P.runInterval x a len h
          (P.stateAt x ⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a len).trans h)⟩)).2 ↔
        ∃ t : Fin P.time, a ≤ t.val ∧ t.val < a + len ∧ o ∈ P.stepOutputs x t := by
  induction len generalizing a with
  | zero =>
    constructor
    · simp [runInterval]
    · intro o
      simp only [runInterval, List.not_mem_nil, false_iff, not_exists, not_and]
      intro t hat hlt
      omega
  | succ len ih =>
    have ha : a < P.time := by omega
    have h1 : (a + 1) + len ≤ P.time := by omega
    have hstep : P.step ⟨a, ha⟩ (P.stateAt x ⟨a,
      Nat.lt_succ_of_le ((Nat.le_add_right a _).trans h)⟩)
        (x (P.query ⟨a, ha⟩ (P.stateAt x ⟨a, _⟩))) =
        P.stateAt x ⟨a + 1, Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans h1)⟩ :=
      (P.stateAt_succ x ⟨a, ha⟩).symm
    obtain ⟨ih1, ih2⟩ := ih (a + 1) h1
    constructor
    · dsimp only [runInterval]
      rw [hstep, ih1]
      have hidx : (⟨a + 1 + len, Nat.lt_succ_of_le h1⟩ : Fin (P.time + 1)) =
          ⟨a + (len + 1), Nat.lt_succ_of_le h⟩ := by
        ext; dsimp; omega
      have hgen : ∀ {i j : Fin (P.time + 1)} (hij : i = j),
          (P.stateAt x i).cast (congrArg P.width hij) = P.stateAt x j := by
        rintro i _ rfl; rfl
      exact hgen hidx
    · intro o
      dsimp only [runInterval]
      rw [hstep, List.mem_append, ih2 o]
      constructor
      · rintro (ho | ⟨t, hat, hlt, ho⟩)
        · exact ⟨⟨a, ha⟩, le_rfl, by dsimp; omega, ho⟩
        · exact ⟨t, by omega, by omega, ho⟩
      · rintro ⟨t, hat, hlt, ho⟩
        by_cases hta : t.val = a
        · left
          have ht : t = ⟨a, ha⟩ := Fin.ext hta
          subst ht
          exact ho
        · right
          exact ⟨t, by omega, by omega, ho⟩

/-- In an oblivious branching program, `runInterval` from any fixed vertex `v` gives
identical results on two inputs agreeing on all coordinates queried in `[a, a + len)`. -/
theorem runInterval_congr_of_isOblivious [Nonempty D] (hP : P.IsOblivious)
    (a len : ℕ) (h : a + len ≤ P.time)
    (v : Fin (P.width ⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a len).trans h)⟩))
    {x y : ι → D}
    (hxy : ∀ t : Fin P.time, a ≤ t.val → t.val < a + len →
      x (P.obliviousQuery hP t) = y (P.obliviousQuery hP t)) :
    P.runInterval x a len h v = P.runInterval y a len h v := by
  induction len generalizing a with
  | zero => rfl
  | succ len ih =>
    have ha : a < P.time := by omega
    have hq : P.query ⟨a, ha⟩ v = P.obliviousQuery hP ⟨a, ha⟩ :=
      P.query_eq_obliviousQuery hP ⟨a, ha⟩ v
    have hd : x (P.query ⟨a, ha⟩ v) = y (P.query ⟨a, ha⟩ v) := by
      rw [hq]
      exact hxy ⟨a, ha⟩ le_rfl (by dsimp; omega)
    dsimp only [runInterval]
    simp only [hd]
    rw [ih (a + 1) (by omega) _ (fun t h1 h2 ↦ hxy t (by omega) (by omega))]

/-- The finite set of outputs emitted during `[a, a + len)` starting from vertex `v`. -/
def stageOutputsFrom [DecidableEq Out] (x : ι → D) (a len : ℕ) (h : a + len ≤ P.time)
    (v : Fin (P.width ⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a len).trans h)⟩)) :
    Finset Out :=
  (P.runInterval x a len h v).2.toFinset

/-- The outputs emitted during `[a, a + len)` along the true path on input `x`. -/
@[expose]
def stageOutputs [DecidableEq Out] (x : ι → D) (a len : ℕ) (h : a + len ≤ P.time) :
    Finset Out :=
  P.stageOutputsFrom x a len h
    (P.stateAt x ⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a len).trans h)⟩)

/-- Every statement emitted during a stage along the true path belongs to `P.pathOutputs x`. -/
theorem stageOutputs_subset_pathOutputs [DecidableEq Out] (x : ι → D)
    (a len : ℕ) (h : a + len ≤ P.time) :
    P.stageOutputs x a len h ⊆ P.pathOutputs x := by
  intro o ho
  rw [stageOutputs, stageOutputsFrom, List.mem_toFinset, (P.runInterval_stateAt x a len h).2] at ho
  rcases ho with ⟨t, _, _, ho⟩
  exact P.mem_pathOutputs_iff.mpr ⟨t, ho⟩

/-- Membership in `stageOutputs` holds iff emitted at some layer `a ≤ t < a + len`. -/
theorem mem_stageOutputs_iff [DecidableEq Out] {x : ι → D} {a len : ℕ} {h : a + len ≤ P.time}
    {o : Out} :
    o ∈ P.stageOutputs x a len h ↔
      ∃ t : Fin P.time, a ≤ t.val ∧ t.val < a + len ∧ o ∈ P.stepOutputs x t := by
  rw [stageOutputs, stageOutputsFrom, List.mem_toFinset, (P.runInterval_stateAt x a len h).2]

/-- In an oblivious program, `stageOutputsFrom` depends only on `v` and the inputs queried
during `[a, a + len)`. -/
theorem stageOutputsFrom_congr_of_isOblivious [Nonempty D] [DecidableEq Out] (hP : P.IsOblivious)
    (a len : ℕ) (h : a + len ≤ P.time)
    (v : Fin (P.width ⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a len).trans h)⟩))
    {x y : ι → D}
    (hxy : ∀ t : Fin P.time, a ≤ t.val → t.val < a + len →
      x (P.obliviousQuery hP t) = y (P.obliviousQuery hP t)) :
    P.stageOutputsFrom x a len h v = P.stageOutputsFrom y a len h v := by
  simp only [stageOutputsFrom, P.runInterval_congr_of_isOblivious hP a len h v hxy]

/-- The set of coordinates queried during `[a, a + len)` by an oblivious branching program. -/
def stageQuerySet [Nonempty D] [DecidableEq ι] (hP : P.IsOblivious) (a len : ℕ) : Finset ι :=
  (Finset.univ.filter fun t : Fin P.time ↦ a ≤ t.val ∧ t.val < a + len).image
    (P.obliviousQuery hP)

/-- Every coordinate queried in `[a, a + len)` belongs to `stageQuerySet`. -/
theorem obliviousQuery_mem_stageQuerySet [Nonempty D] [DecidableEq ι] (hP : P.IsOblivious)
    {a len : ℕ} {t : Fin P.time} (h1 : a ≤ t.val) (h2 : t.val < a + len) :
    P.obliviousQuery hP t ∈ P.stageQuerySet hP a len :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1, h2⟩)

/-- A stage of length `len` in an oblivious program queries at most `len` distinct
coordinates. -/
theorem card_stageQuerySet_le [Nonempty D] [DecidableEq ι] (hP : P.IsOblivious)
    (a len : ℕ) :
    (P.stageQuerySet hP a len).card ≤ len := by
  refine Finset.card_image_le.trans ?_
  calc
    (Finset.univ.filter fun t : Fin P.time ↦ a ≤ t.val ∧ t.val < a + len).card
      ≤ (Finset.Ico a (a + len)).card := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        refine Finset.card_le_card fun k hk ↦ ?_
        rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
        rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2⟩
        exact Finset.mem_Ico.mpr ⟨h1, h2⟩
    _ = len := by simp

/-- Start layer `min (k * b) P.time` of the `k`-th stage of block length `b`. -/
def stageStart (b k : ℕ) : ℕ :=
  min (k * b) P.time

/-- Length `min ((k + 1) * b) P.time - min (k * b) P.time` of the `k`-th stage. -/
def stageLen (b k : ℕ) : ℕ :=
  min ((k + 1) * b) P.time - min (k * b) P.time

theorem stageStart_add_stageLen_le (b k : ℕ) :
    P.stageStart b k + P.stageLen b k ≤ P.time := by
  dsimp [stageStart, stageLen]
  have hle : k * b ≤ (k + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ k)
  omega

theorem stageLen_le (b k : ℕ) : P.stageLen b k ≤ b := by
  dsimp [stageLen]
  have heq : (k + 1) * b = k * b + b := by ring
  omega

/-- If `P.time ≤ ℓ * b` with `0 < b`, the cardinality of `P.pathOutputs x` is at most the
sum over `k : Fin ℓ` of the cardinalities of the `k`-th stage output sets. -/
theorem card_pathOutputs_le_sum_stages [DecidableEq Out] (x : ι → D) {b ℓ : ℕ}
    (hb : 0 < b) (hℓ : P.time ≤ ℓ * b) :
    (P.pathOutputs x).card ≤
      ∑ k : Fin ℓ, (P.stageOutputs x (P.stageStart b k.val) (P.stageLen b k.val)
        (P.stageStart_add_stageLen_le b k.val)).card := by
  have hsub : P.pathOutputs x ⊆ Finset.univ.biUnion fun k : Fin ℓ ↦
      P.stageOutputs x (P.stageStart b k.val) (P.stageLen b k.val)
        (P.stageStart_add_stageLen_le b k.val) := by
    intro o ho
    rcases P.mem_pathOutputs_iff.mp ho with ⟨t, ht⟩
    let k0 : ℕ := t.val / b
    have hk0 : k0 < ℓ := by
      refine (Nat.div_lt_iff_lt_mul hb).mpr ?_
      exact t.isLt.trans_le hℓ
    refine Finset.mem_biUnion.mpr ⟨⟨k0, hk0⟩, Finset.mem_univ _, ?_⟩
    rw [mem_stageOutputs_iff]
    refine ⟨t, ?_, ?_, ht⟩
    · dsimp [stageStart]
      have hmul : k0 * b ≤ t.val := Nat.div_mul_le_self t.val b
      omega
    · dsimp [stageStart, stageLen]
      have hmul1 : k0 * b ≤ t.val := Nat.div_mul_le_self t.val b
      have hmul2 : t.val < (k0 + 1) * b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self k0)
      have htlt : t.val < P.time := t.isLt
      omega
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-! ### Uniform state-space constructor -/

/-- Build a layered multi-output branching program with uniform finite state type `σ`
at every layer `0, ..., T`. -/
@[expose]
noncomputable def ofUniformState {σ : Type*} [Fintype σ] (T : ℕ) (init : σ)
    (q : Fin T → σ → ι) (δ : Fin T → σ → D → σ) (out : Fin T → σ → D → List Out) :
    LayeredBranchingProgram ι D Out :=
  let e := Fintype.equivFin σ
  { time := T
    width := fun _ ↦ Fintype.card σ
    start := e init
    query := fun t v ↦ q t (e.symm v)
    step := fun t v d ↦ e (δ t (e.symm v) d)
    emit := fun t v d ↦ out t (e.symm v) d }

/-- State reached at layer `t` by `ofUniformState`, tracked in the original type `σ`. -/
def uniformStateAt {σ : Type*} (T : ℕ) (init : σ)
    (q : Fin T → σ → ι) (δ : Fin T → σ → D → σ) (x : ι → D) :
    Fin (T + 1) → σ :=
  Fin.induction init fun t s ↦ δ t s (x (q t s))

@[simp]
theorem uniformStateAt_zero {σ : Type*} (T : ℕ) (init : σ)
    (q : Fin T → σ → ι) (δ : Fin T → σ → D → σ) (x : ι → D) :
    uniformStateAt T init q δ x 0 = init :=
  Fin.induction_zero _ _

@[simp]
theorem uniformStateAt_succ {σ : Type*} (T : ℕ) (init : σ)
    (q : Fin T → σ → ι) (δ : Fin T → σ → D → σ) (x : ι → D) (t : Fin T) :
    uniformStateAt T init q δ x t.succ =
      δ t (uniformStateAt T init q δ x t.castSucc)
        (x (q t (uniformStateAt T init q δ x t.castSucc))) :=
  Fin.induction_succ _ _ t

theorem stateAt_ofUniformState {σ : Type*} [Fintype σ] (T : ℕ) (init : σ)
    (q : Fin T → σ → ι) (δ : Fin T → σ → D → σ) (out : Fin T → σ → D → List Out)
    (x : ι → D) (t : Fin (T + 1)) :
    (ofUniformState T init q δ out).stateAt x t =
      Fintype.equivFin σ (uniformStateAt T init q δ x t) := by
  induction t using Fin.induction with
  | zero => rfl
  | succ t ih =>
    change Fintype.equivFin σ (δ t ((Fintype.equivFin σ).symm
        ((ofUniformState T init q δ out).stateAt x t.castSucc))
        (x (q t ((Fintype.equivFin σ).symm
          ((ofUniformState T init q δ out).stateAt x t.castSucc))))) = _
    simp only [ih, Equiv.symm_apply_apply, uniformStateAt_succ]

/-- Membership in `pathOutputs` of `ofUniformState`. -/
theorem mem_pathOutputs_ofUniformState {σ : Type*} [Fintype σ] [DecidableEq Out]
    (T : ℕ) (init : σ) (q : Fin T → σ → ι) (δ : Fin T → σ → D → σ)
    (out : Fin T → σ → D → List Out) (x : ι → D) (o : Out) :
    o ∈ (ofUniformState T init q δ out).pathOutputs x ↔
      ∃ t : Fin T,
        let s := uniformStateAt T init q δ x t.castSucc
        o ∈ out t s (x (q t s)) := by
  rw [mem_pathOutputs_iff]
  refine exists_congr fun t ↦ ?_
  have hst := stateAt_ofUniformState T init q δ out x t.castSucc
  let e := Fintype.equivFin σ
  change o ∈ out t (e.symm ((ofUniformState T init q δ out).stateAt x t.castSucc))
      (x (q t (e.symm ((ofUniformState T init q δ out).stateAt x t.castSucc)))) ↔ _
  rw [hst]
  simp only [e, Equiv.symm_apply_apply]
  rfl

/-- Time-space bound for `ofUniformState`. -/
theorem hasTimeSpace_ofUniformState {σ : Type*} [Fintype σ] (T : ℕ) (init : σ)
    (q : Fin T → σ → ι) (δ : Fin T → σ → D → σ) (out : Fin T → σ → D → List Out)
    {S T' : ℕ} (hS : Fintype.card σ ≤ 2 ^ S) (hT : T ≤ T') :
    (ofUniformState T init q δ out).HasTimeSpace S T' :=
  ⟨hT, fun _ ↦ hS⟩

/-- `ofUniformState` is oblivious whenever `q t` ignores the state argument. -/
theorem isOblivious_ofUniformState {σ : Type*} [Fintype σ] (T : ℕ) (init : σ)
    (q : Fin T → ι) (δ : Fin T → σ → D → σ) (out : Fin T → σ → D → List Out) :
    (ofUniformState T init (fun t _ ↦ q t) δ out).IsOblivious :=
  fun _ _ _ ↦ rfl

end Core

end LayeredBranchingProgram

/-! ### Terminal-output and decision layered branching programs -/

/-- A deterministic layered branching program computing a single output value in `β` via
labels on vertices of the final layer `time`. Decision branching programs are the special
case `β = Bool`. -/
structure TerminalBranchingProgram (ι D β : Type*) where
  /-- Number of query steps; the program has `time + 1` vertex layers. -/
  time : ℕ
  /-- Number of vertices in each layer `0, ..., time`. -/
  width : Fin (time + 1) → ℕ
  /-- Designated initial vertex in layer `0`. -/
  start : Fin (width 0)
  /-- Input coordinate queried at layer `t` and vertex `v`. -/
  query : (t : Fin time) → Fin (width t.castSucc) → ι
  /-- Next-layer vertex reached from `(t, v)` on reading `d : D`. -/
  step : (t : Fin time) → Fin (width t.castSucc) → D → Fin (width t.succ)
  /-- Output value assigned to each vertex in the last layer `Fin.last time`. -/
  output : Fin (width (Fin.last time)) → β

/-- A deterministic layered decision branching program returning a Boolean value at its
final layer. -/
abbrev DecisionBranchingProgram (ι D : Type*) :=
  TerminalBranchingProgram ι D Bool

namespace TerminalBranchingProgram

variable {ι κ D β : Type*} (P : TerminalBranchingProgram ι D β)

/-- `P` has space at most `S` and time at most `T`. -/
def HasTimeSpace (S T : ℕ) : Prop :=
  P.time ≤ T ∧ ∀ t : Fin (P.time + 1), P.width t ≤ 2 ^ S

/-- Characterization of `TerminalBranchingProgram.HasTimeSpace`. -/
theorem hasTimeSpace_iff {S T : ℕ} :
    P.HasTimeSpace S T ↔ P.time ≤ T ∧ ∀ t : Fin (P.time + 1), P.width t ≤ 2 ^ S :=
  Iff.rfl

/-- Monotonicity of time-space bounds for terminal branching programs. -/
theorem HasTimeSpace.mono {P : TerminalBranchingProgram ι D β} {S S' T T' : ℕ}
    (h : P.HasTimeSpace S T) (hS : S ≤ S') (hT : T ≤ T') : P.HasTimeSpace S' T' :=
  ⟨h.1.trans hT, fun t ↦ (h.2 t).trans (Nat.pow_le_pow_right (by norm_num) hS)⟩

/-- `P` is *oblivious* if within each layer all vertices carry the same query label. -/
def IsOblivious : Prop :=
  ∀ (t : Fin P.time) (u v : Fin (P.width t.castSucc)), P.query t u = P.query t v

/-- Characterization of `TerminalBranchingProgram.IsOblivious`. -/
theorem isOblivious_iff :
    P.IsOblivious ↔
      ∀ (t : Fin P.time) (u v : Fin (P.width t.castSucc)), P.query t u = P.query t v :=
  Iff.rfl

/-- The vertex reached at layer `t` on input `x`. -/
def stateAt (x : ι → D) : (t : Fin (P.time + 1)) → Fin (P.width t) :=
  Fin.induction P.start fun t v ↦ P.step t v (x (P.query t v))

@[simp]
theorem stateAt_zero (x : ι → D) : P.stateAt x 0 = P.start :=
  Fin.induction_zero _ _

@[simp]
theorem stateAt_succ (x : ι → D) (t : Fin P.time) :
    P.stateAt x t.succ =
      P.step t (P.stateAt x t.castSucc) (x (P.query t (P.stateAt x t.castSucc))) :=
  Fin.induction_succ _ _ t

/-- Every layer of a terminal branching program over a nonempty domain has positive width. -/
theorem width_pos [Nonempty D] (t : Fin (P.time + 1)) : 0 < P.width t :=
  (P.stateAt (fun _ ↦ Classical.arbitrary D) t).pos

/-- The canonical coordinate queried at layer `t` of an oblivious terminal program. -/
def obliviousQuery [Nonempty D] (hP : P.IsOblivious) (t : Fin P.time) : ι :=
  let _ := hP
  P.query t ⟨0, P.width_pos t.castSucc⟩

theorem query_eq_obliviousQuery [Nonempty D] (hP : P.IsOblivious) (t : Fin P.time)
    (v : Fin (P.width t.castSucc)) :
    P.query t v = P.obliviousQuery hP t :=
  hP t v ⟨0, P.width_pos t.castSucc⟩

/-- The output of `P` on input `x`, given by the label of the final vertex reached. -/
@[expose] def eval (x : ι → D) : β :=
  P.output (P.stateAt x (Fin.last P.time))

/-- `P` computes `F : (ι → D) → β` if `P.eval x = F x` on all inputs `x`. -/
def Computes (F : (ι → D) → β) : Prop :=
  ∀ x : ι → D, P.eval x = F x

/-- Characterization of `TerminalBranchingProgram.Computes`. -/
theorem computes_iff {F : (ι → D) → β} :
    P.Computes F ↔ ∀ x : ι → D, P.eval x = F x :=
  Iff.rfl

/-- Pull back a terminal branching program along a coordinate map `g : ι → κ`. -/
@[expose]
def rename (g : ι → κ) : TerminalBranchingProgram κ D β where
  time := P.time
  width := P.width
  start := P.start
  query t v := g (P.query t v)
  step := P.step
  output := P.output

theorem stateAt_rename (g : ι → κ) (x : κ → D) (t : Fin (P.time + 1)) :
    (P.rename g).stateAt x t = P.stateAt (x ∘ g) t := by
  induction t using Fin.induction with
  | zero => rfl
  | succ t ih =>
    change P.step t ((P.rename g).stateAt x t.castSucc)
        (x (g (P.query t ((P.rename g).stateAt x t.castSucc)))) = _
    rw [ih]
    exact (P.stateAt_succ (x ∘ g) t).symm

@[simp]
theorem eval_rename (g : ι → κ) (x : κ → D) :
    (P.rename g).eval x = P.eval (x ∘ g) :=
  congrArg P.output (P.stateAt_rename g x (Fin.last P.time))

theorem hasTimeSpace_rename {S T : ℕ} (g : ι → κ) (h : P.HasTimeSpace S T) :
    (P.rename g).HasTimeSpace S T :=
  h

theorem isOblivious_rename (g : ι → κ) (h : P.IsOblivious) :
    (P.rename g).IsOblivious :=
  fun t u v ↦ congrArg g (h t u v)

/-- Specialize a program on `Sum ι₁ ι₂` by fixing the values on `ι₂` to `c : ι₂ → D` and
replacing any `Sum.inr` query by a dummy query to `i₀ : ι₁`. -/
@[expose]
def fixRight (P : TerminalBranchingProgram (ι ⊕ κ) D β) (c : κ → D) (i₀ : ι) :
    TerminalBranchingProgram ι D β where
  time := P.time
  width := P.width
  start := P.start
  query t v := match P.query t v with
    | Sum.inl i => i
    | Sum.inr _ => i₀
  step t v d := match P.query t v with
    | Sum.inl _ => P.step t v d
    | Sum.inr k => P.step t v (c k)
  output := P.output

theorem stateAt_fixRight (P : TerminalBranchingProgram (ι ⊕ κ) D β) (c : κ → D) (i₀ : ι)
    (x : ι → D) (t : Fin (P.time + 1)) :
    (P.fixRight c i₀).stateAt x t = P.stateAt (Sum.elim x c) t := by
  induction t using Fin.induction with
  | zero => rfl
  | succ t ih =>
    refine (stateAt_succ (P.fixRight c i₀) x t).trans ?_
    refine Eq.trans ?_ (stateAt_succ P (Sum.elim x c) t).symm
    change (P.fixRight c i₀).step t ((P.fixRight c i₀).stateAt x t.castSucc)
        (x ((P.fixRight c i₀).query t ((P.fixRight c i₀).stateAt x t.castSucc))) = _
    rw [ih]
    dsimp only [fixRight]
    cases P.query t (P.stateAt (Sum.elim x c) t.castSucc) <;> rfl

@[simp]
theorem eval_fixRight (P : TerminalBranchingProgram (ι ⊕ κ) D β) (c : κ → D) (i₀ : ι)
    (x : ι → D) :
    (P.fixRight c i₀).eval x = P.eval (Sum.elim x c) :=
  congrArg P.output (stateAt_fixRight P c i₀ x (Fin.last P.time))

theorem hasTimeSpace_fixRight {P : TerminalBranchingProgram (ι ⊕ κ) D β} {S T : ℕ}
    (c : κ → D) (i₀ : ι) (h : P.HasTimeSpace S T) :
    (P.fixRight c i₀).HasTimeSpace S T :=
  h

theorem isOblivious_fixRight {P : TerminalBranchingProgram (ι ⊕ κ) D β}
    (c : κ → D) (i₀ : ι) (h : P.IsOblivious) :
    (P.fixRight c i₀).IsOblivious := by
  intro t u v
  dsimp only [fixRight]
  rw [h t u v]

/-- Convert a constant-zero-time function into a `0`-layer terminal branching program. -/
def const (b : β) : TerminalBranchingProgram ι D β where
  time := 0
  width _ := 1
  start := 0
  query t := t.elim0
  step t := t.elim0
  output _ := b

/-- Pull back a terminal branching program along an input-alphabet map `e : κ → D`. -/
@[expose] def mapDomain (e : κ → D) : TerminalBranchingProgram ι κ β :=
  { P with step := fun t v d ↦ P.step t v (e d) }

@[simp] theorem eval_mapDomain (e : κ → D) (x : ι → κ) :
    (P.mapDomain e).eval x = P.eval (e ∘ x) := by
  suffices h : ∀ t, (P.mapDomain e).stateAt x t = P.stateAt (e ∘ x) t from congrArg P.output (h _)
  refine Fin.induction rfl fun t ih ↦ ?_
  exact (stateAt_succ _ x t).trans (by change P.step t _ (e (x (P.query t _))) = _; rw [ih]; rfl)
theorem hasTimeSpace_mapDomain {S T : ℕ} (e : κ → D) (h : P.HasTimeSpace S T) :
    (P.mapDomain e).HasTimeSpace S T := h
theorem isOblivious_mapDomain (e : κ → D) (h : P.IsOblivious) : (P.mapDomain e).IsOblivious := h

/-- Post-compose the terminal output of `P` with `g : β → κ`. -/
@[expose] def mapOutput (g : β → κ) : TerminalBranchingProgram ι D κ :=
  { P with output := fun v ↦ g (P.output v) }

@[simp] theorem eval_mapOutput (g : β → κ) (x : ι → D) :
    (P.mapOutput g).eval x = g (P.eval x) := by
  suffices h : ∀ t, (P.mapOutput g).stateAt x t = P.stateAt x t from congrArg (g ∘ P.output) (h _)
  refine Fin.induction rfl fun t ih ↦ ?_
  exact (stateAt_succ _ x t).trans (by change P.step t _ (x (P.query t _)) = _; rw [ih]; rfl)
theorem hasTimeSpace_mapOutput {S T : ℕ} (g : β → κ) (h : P.HasTimeSpace S T) :
    (P.mapOutput g).HasTimeSpace S T := h
theorem isOblivious_mapOutput (g : β → κ) (h : P.IsOblivious) : (P.mapOutput g).IsOblivious := h

@[simp]
theorem eval_const (b : β) (x : ι → D) : (const b : TerminalBranchingProgram ι D β).eval x = b := by
  rfl

theorem hasTimeSpace_const (b : β) (S T : ℕ) :
    (const b : TerminalBranchingProgram ι D β).HasTimeSpace S T :=
  ⟨Nat.zero_le T, fun _ ↦ Nat.one_le_two_pow⟩

theorem isOblivious_const (b : β) :
    (const b : TerminalBranchingProgram ι D β).IsOblivious :=
  fun t ↦ t.elim0

/-- Uniform-width state-space representation of `P` on `Fin W` whenever `∀ t, P.width t ≤ W`,
mapping out-of-range states to `0`. This lets callers store an active subprogram state in a
fixed-size register `Fin W`. -/
def stepUniform (W : ℕ) (hW : ∀ t, P.width t ≤ W) (t : Fin P.time) (s : Fin W) (d : D) :
    Fin W :=
  if hs : s.val < P.width t.castSucc then
    (P.step t ⟨s.val, hs⟩ d).castLE (hW t.succ)
  else
    ⟨0, lt_of_lt_of_le (P.start.pos) (hW 0)⟩

/-- Query index in the uniform-width embedding on `Fin W`. -/
def queryUniform (W : ℕ) (i₀ : ι) (t : Fin P.time) (s : Fin W) : ι :=
  if hs : s.val < P.width t.castSucc then P.query t ⟨s.val, hs⟩ else i₀

/-- Output of the uniform-width embedding on `Fin W` at the terminal layer. -/
def outputUniform (W : ℕ) (b₀ : β) (s : Fin W) : β :=
  if hs : s.val < P.width (Fin.last P.time) then P.output ⟨s.val, hs⟩ else b₀

/-- Action of `stepUniform` on an in-range state `v.castLE (hW t.castSucc)`. -/
@[simp]
theorem stepUniform_castLE (W : ℕ) (hW : ∀ t, P.width t ≤ W) (t : Fin P.time)
    (v : Fin (P.width t.castSucc)) (d : D) :
    P.stepUniform W hW t (v.castLE (hW t.castSucc)) d = (P.step t v d).castLE (hW t.succ) := by
  simp [stepUniform, v.isLt]

/-- Action of `queryUniform` on an in-range state `v.castLE (hW t.castSucc)`. -/
@[simp]
theorem queryUniform_castLE (W : ℕ) (hW : ∀ t, P.width t ≤ W) (i₀ : ι) (t : Fin P.time)
    (v : Fin (P.width t.castSucc)) :
    P.queryUniform W i₀ t (v.castLE (hW t.castSucc)) = P.query t v := by
  simp [queryUniform, v.isLt]

/-- In an oblivious terminal program, `queryUniform` at layer `t` equals `obliviousQuery` on
every in-range state (and can be replaced directly by `P.obliviousQuery hP t`). -/
theorem stepUniform_obliviousQuery [Nonempty D] (hP : P.IsOblivious)
    (W : ℕ) (hW : ∀ t, P.width t ≤ W) (x : ι → D) (t : Fin P.time) :
    P.stepUniform W hW t ((P.stateAt x t.castSucc).castLE (hW t.castSucc))
        (x (P.obliviousQuery hP t)) =
      (P.stateAt x t.succ).castLE (hW t.succ) := by
  rw [stepUniform_castLE, ← P.query_eq_obliviousQuery hP t (P.stateAt x t.castSucc),
    stateAt_succ]

/-- Running `stepUniform` from `P.start.castLE (hW 0)` tracks `P.stateAt x t` faithfully. -/
theorem uniform_run_eq_stateAt (W : ℕ) (hW : ∀ t, P.width t ≤ W) (i₀ : ι) (x : ι → D)
    (t : Fin (P.time + 1)) :
    Fin.induction (motive := fun _ ↦ Fin W) (P.start.castLE (hW 0))
        (fun τ s ↦ P.stepUniform W hW τ s (x (P.queryUniform W i₀ τ s))) t =
      (P.stateAt x t).castLE (hW t) := by
  induction t using Fin.induction with
  | zero => rfl
  | succ t ih =>
    rw [Fin.induction_succ, ih]
    have hlt : (P.stateAt x t.castSucc).val < P.width t.castSucc :=
      (P.stateAt x t.castSucc).isLt
    simp only [stepUniform, queryUniform, Fin.val_castLE, hlt, ↓reduceDIte, Fin.eta, stateAt_succ]

/-- `outputUniform` applied to the final uniform state recovers `P.eval x`. -/
theorem outputUniform_stateAt (W : ℕ) (hW : ∀ t, P.width t ≤ W) (b₀ : β) (x : ι → D) :
    P.outputUniform W b₀ ((P.stateAt x (Fin.last P.time)).castLE (hW _)) = P.eval x := by
  have hlt : (P.stateAt x (Fin.last P.time)).val < P.width (Fin.last P.time) :=
    (P.stateAt x (Fin.last P.time)).isLt
  simp only [outputUniform, Fin.val_castLE, hlt, ↓reduceDIte, Fin.eta, eval]

end TerminalBranchingProgram

/-! ### Bounded-step adaptive query machines and compilation to branching programs -/

/-- A deterministic stateful multi-output query machine with state type `σ`, input
coordinates `ι`, alphabet `D`, and output statements `Out`. While `halted s = false`, it
queries `nextQuery s : ι`, receives `d : D`, updates its state via `transition s d`, and
emits `emitOn s d : List Out`; once `halted s = true`, it remains stationary and emits
nothing. -/
structure AdaptiveQueryMachine (σ ι D Out : Type*) where
  /-- Initial machine state. -/
  init : σ
  /-- Whether the state has halted. -/
  halted : σ → Bool
  /-- Coordinate queried from an active state. -/
  nextQuery : σ → ι
  /-- Next state upon receiving the queried symbol `d : D`. -/
  transition : σ → D → σ
  /-- Output statements emitted upon receiving the queried symbol `d : D`. -/
  emitOn : σ → D → List Out

namespace AdaptiveQueryMachine

variable {σ ι D Out : Type*} (M : AdaptiveQueryMachine σ ι D Out)

/-- Single-step state transition of `M` on input `x`. -/
@[expose] def stepState (x : ι → D) (s : σ) : σ :=
  if M.halted s then s else M.transition s (x (M.nextQuery s))

/-- Single-step output emission of `M` on input `x`. -/
@[expose] def stepEmit (x : ι → D) (s : σ) : List Out :=
  if M.halted s then [] else M.emitOn s (x (M.nextQuery s))

/-- Run `M` from state `s` on input `x` for `T` steps, returning the resulting state and all
output statements emitted during those `T` steps. -/
def runSteps (x : ι → D) : ℕ → σ → σ × List Out
  | 0, s => (s, [])
  | T + 1, s =>
    let r := runSteps x T (M.stepState x s)
    (r.1, M.stepEmit x s ++ r.2)

@[simp]
theorem runSteps_zero (x : ι → D) (s : σ) : M.runSteps x 0 s = (s, []) := by
  rfl

@[simp]
theorem runSteps_succ (x : ι → D) (T : ℕ) (s : σ) :
    M.runSteps x (T + 1) s =
      ((M.runSteps x T (M.stepState x s)).1,
        M.stepEmit x s ++ (M.runSteps x T (M.stepState x s)).2) := by
  rfl

/-- Splitting a `(T₁ + T₂)`-step run into a `T₁`-step prefix followed by a `T₂`-step
continuation. -/
theorem runSteps_add (x : ι → D) (T₁ T₂ : ℕ) (s : σ) :
    M.runSteps x (T₁ + T₂) s =
      let r₁ := M.runSteps x T₁ s
      let r₂ := M.runSteps x T₂ r₁.1
      (r₂.1, r₁.2 ++ r₂.2) := by
  induction T₁ generalizing s with
  | zero => simp
  | succ T₁ ih =>
    rw [Nat.succ_add, runSteps_succ, runSteps_succ, ih (M.stepState x s)]
    simp [List.append_assoc]

/-- Running from a halted state leaves the state unchanged and emits nothing. -/
theorem runSteps_of_halted (x : ι → D) {s : σ} (hs : M.halted s = true) :
    ∀ T : ℕ, M.runSteps x T s = (s, [])
  | 0 => rfl
  | T + 1 => by
    simp [stepState, stepEmit, hs, runSteps_of_halted x hs T]

/-- If a `t`-step run reaches a halted state, padding to any horizon `T ≥ t` produces the
exact same final state and emitted output list. -/
theorem runSteps_eq_of_halted_le (x : ι → D) (s : σ) {t T : ℕ} (ht : t ≤ T)
    (hhalt : M.halted (M.runSteps x t s).1 = true) :
    M.runSteps x T s = M.runSteps x t s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [M.runSteps_add x t k s]
  dsimp only
  rw [M.runSteps_of_halted x hhalt k]
  simp

/-- Compile `M` with finite state space `σ` and step horizon `T` into a deterministic
layered multi-output branching program (using `defaultIdx` for dummy queries in halted
states). -/
noncomputable def toLayeredBP [Fintype σ] (T : ℕ) (defaultIdx : ι) :
    LayeredBranchingProgram ι D Out :=
  LayeredBranchingProgram.ofUniformState T M.init
    (fun _ s ↦ if M.halted s then defaultIdx else M.nextQuery s)
    (fun _ s d ↦ if M.halted s then s else M.transition s d)
    (fun _ s d ↦ if M.halted s then [] else M.emitOn s d)

private theorem uniformStateAt_eq_iterate (x : ι → D) (T : ℕ) (defaultIdx : ι) :
    ∀ (t : Fin (T + 1)),
      LayeredBranchingProgram.uniformStateAt T M.init
        (fun _ s ↦ if M.halted s then defaultIdx else M.nextQuery s)
        (fun _ s d ↦ if M.halted s then s else M.transition s d) x t =
      (M.stepState x)^[t.val] M.init := by
  intro t
  induction t using Fin.induction with
  | zero => rfl
  | succ t ih =>
    rw [LayeredBranchingProgram.uniformStateAt_succ, ih, Fin.val_castSucc, Fin.val_succ,
      Function.iterate_succ_apply']
    dsimp only [stepState]
    cases h : M.halted ((M.stepState x)^[t.val] M.init) <;> simp only [Bool.false_eq_true,
      ↓reduceIte]

private theorem mem_runSteps_iff (x : ι → D) :
    ∀ (T : ℕ) (s : σ) (o : Out),
      o ∈ (M.runSteps x T s).2 ↔ ∃ k < T, o ∈ M.stepEmit x ((M.stepState x)^[k] s)
  | 0, _, _ => by simp
  | T + 1, s, o => by
    rw [runSteps_succ, List.mem_append, mem_runSteps_iff x T (M.stepState x s) o]
    constructor
    · rintro (h0 | ⟨k, hk, h⟩)
      · exact ⟨0, Nat.zero_lt_succ T, h0⟩
      · refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
        rwa [Function.iterate_succ_apply]
    · rintro ⟨_ | k, hk, h⟩
      · exact Or.inl h
      · right
        refine ⟨k, Nat.lt_of_succ_lt_succ hk, ?_⟩
        rwa [← Function.iterate_succ_apply]

/-- The compiled layered branching program `M.toLayeredBP T defaultIdx` emits the exact same
set of output statements as running `M` for `T` steps. -/
theorem pathOutputs_toLayeredBP [Fintype σ] [DecidableEq Out] (T : ℕ) (defaultIdx : ι)
    (x : ι → D) :
    (M.toLayeredBP T defaultIdx).pathOutputs x = (M.runSteps x T M.init).2.toFinset := by
  ext o
  rw [toLayeredBP, LayeredBranchingProgram.mem_pathOutputs_ofUniformState,
    List.mem_toFinset, mem_runSteps_iff]
  constructor
  · rintro ⟨t, ho⟩
    refine ⟨t.val, t.isLt, ?_⟩
    have hst := M.uniformStateAt_eq_iterate x T defaultIdx t.castSucc
    dsimp only at ho
    rw [Fin.val_castSucc] at hst
    rw [hst] at ho
    dsimp only [stepEmit]
    cases h : M.halted ((M.stepState x)^[t.val] M.init) <;> simp_all
  · rintro ⟨k, hk, ho⟩
    refine ⟨⟨k, hk⟩, ?_⟩
    dsimp only
    have hst := M.uniformStateAt_eq_iterate x T defaultIdx (⟨k, hk⟩ : Fin T).castSucc
    rw [Fin.val_castSucc] at hst
    rw [hst]
    dsimp only [stepEmit] at ho
    cases h : M.halted ((M.stepState x)^[k] M.init) <;> simp_all

/-- Space and time bound of `M.toLayeredBP T defaultIdx`. -/
theorem hasTimeSpace_toLayeredBP [Fintype σ] {S T T' : ℕ} (defaultIdx : ι)
    (hS : Fintype.card σ ≤ 2 ^ S) (hT : T ≤ T') :
    (M.toLayeredBP T defaultIdx).HasTimeSpace S T' :=
  LayeredBranchingProgram.hasTimeSpace_ofUniformState _ _ _ _ _ hS hT

/-- `M.toLayeredBP` restricted to reachable states `R : Finset σ` (mapping unreachable states
to `M.init`), achieving width `#R ≤ 2 ^ S` without materializing unreachable state
combinations. -/
noncomputable def toLayeredBPOn [DecidableEq σ] (R : Finset σ) (hinit : M.init ∈ R)
    (T : ℕ) (defaultIdx : ι) :
    LayeredBranchingProgram ι D Out :=
  let subInit : {s : σ // s ∈ R} := ⟨M.init, hinit⟩
  let stepSub : {s : σ // s ∈ R} → D → {s : σ // s ∈ R} := fun s d ↦
    if M.halted s.val then s
    else
      let s' := M.transition s.val d
      if hs' : s' ∈ R then ⟨s', hs'⟩ else subInit
  LayeredBranchingProgram.ofUniformState T subInit
    (fun _ s ↦ if M.halted s.val then defaultIdx else M.nextQuery s.val)
    (fun _ s d ↦ stepSub s d)
    (fun _ s d ↦ if M.halted s.val then [] else M.emitOn s.val d)

/-- Space and time bound of `toLayeredBPOn`: width equals `R.card`. -/
theorem hasTimeSpace_toLayeredBPOn [DecidableEq σ] (R : Finset σ) (hinit : M.init ∈ R)
    {S T T' : ℕ} (defaultIdx : ι) (hR : R.card ≤ 2 ^ S) (hT : T ≤ T') :
    (M.toLayeredBPOn R hinit T defaultIdx).HasTimeSpace S T' :=
  LayeredBranchingProgram.hasTimeSpace_ofUniformState _ _ _ _ _
    (by simpa [Fintype.card_coe] using hR) hT

/-- When all states visited on input `x` lie in `R`, `toLayeredBPOn` produces the exact same
output set as `(M.runSteps x T M.init).2.toFinset`. -/
theorem pathOutputs_toLayeredBPOn [DecidableEq σ] [DecidableEq Out]
    (R : Finset σ) (hinit : M.init ∈ R) (T : ℕ) (defaultIdx : ι) (x : ι → D)
    (hinv : ∀ k ≤ T, (M.stepState x)^[k] M.init ∈ R) :
    (M.toLayeredBPOn R hinit T defaultIdx).pathOutputs x =
      (M.runSteps x T M.init).2.toFinset := by
  have htrack : ∀ t : Fin (T + 1),
      (LayeredBranchingProgram.uniformStateAt T (⟨M.init, hinit⟩ : {s : σ // s ∈ R})
        (fun _ s ↦ if M.halted s.val then defaultIdx else M.nextQuery s.val)
        (fun _ s d ↦
          if M.halted s.val then s
          else if hs' : M.transition s.val d ∈ R then ⟨M.transition s.val d, hs'⟩
          else ⟨M.init, hinit⟩) x t).val =
      (M.stepState x)^[t.val] M.init := by
    intro t
    induction t using Fin.induction with
    | zero => rfl
    | succ t ih =>
      rw [LayeredBranchingProgram.uniformStateAt_succ, Fin.val_succ,
        Function.iterate_succ_apply']
      set cur := LayeredBranchingProgram.uniformStateAt T (⟨M.init, hinit⟩ : {s // s ∈ R})
        _ _ x t.castSucc
      have hcur : cur.val = (M.stepState x)^[t.val] M.init := by
        simpa [Fin.val_castSucc] using ih
      by_cases hh : M.halted cur.val = true
      · rw [ite_eq_left hh, stepState, hcur]
        rw [hcur] at hh
        rw [ite_eq_left hh]
      · have hhf : M.halted cur.val = false := Bool.eq_false_iff.mpr hh
        have hhf' : M.halted ((M.stepState x)^[t.val] M.init) = false := hcur ▸ hhf
        have hmem : M.transition ((M.stepState x)^[t.val] M.init)
            (x (M.nextQuery ((M.stepState x)^[t.val] M.init))) ∈ R := by
          have hnext := hinv (t.val + 1) (Nat.succ_le_of_lt t.isLt)
          rw [Function.iterate_succ_apply'] at hnext
          simpa [stepState, hhf'] using hnext
        simp only [Bool.false_eq_true, ↓reduceIte, hcur, hmem, ↓reduceDIte,
          stepState, hhf']
  ext o
  rw [toLayeredBPOn, LayeredBranchingProgram.mem_pathOutputs_ofUniformState,
    List.mem_toFinset, mem_runSteps_iff]
  constructor
  · rintro ⟨t, ho⟩
    refine ⟨t.val, t.isLt, ?_⟩
    dsimp only at ho
    rw [htrack t.castSucc, Fin.val_castSucc] at ho
    dsimp only [stepEmit]
    cases h : M.halted ((M.stepState x)^[t.val] M.init) <;> simp_all
  · rintro ⟨k, hk, ho⟩
    refine ⟨⟨k, hk⟩, ?_⟩
    dsimp only
    rw [htrack (⟨k, hk⟩ : Fin T).castSucc, Fin.val_castSucc]
    dsimp only [stepEmit] at ho
    cases h : M.halted ((M.stepState x)^[k] M.init) <;> simp_all

end AdaptiveQueryMachine

/-! ### Randomized layered branching programs and one-way access to randomness -/

/-- Specification of the labels and outgoing edges of a single layer `t` between a layer of
width `w` and a next layer of width `w'`. -/
structure LayerTransition (ι D Out : Type*) (w w' : ℕ) where
  /-- Input coordinate queried at each vertex of the current layer. -/
  query : Fin w → ι
  /-- Transition to the next layer on each input letter `d : D`. -/
  step : Fin w → D → Fin w'
  /-- Output statements emitted on each outgoing edge. -/
  emit : Fin w → D → List Out

/-- Assemble a deterministic `LayeredBranchingProgram` from a sequence of per-layer
transitions. -/
def LayeredBranchingProgram.ofLayers {ι D Out : Type*} (T : ℕ) (w : Fin (T + 1) → ℕ)
    (start : Fin (w 0))
    (layers : (t : Fin T) → LayerTransition ι D Out (w t.castSucc) (w t.succ)) :
    LayeredBranchingProgram ι D Out where
  time := T
  width := w
  start := start
  query t := (layers t).query
  step t := (layers t).step
  emit t := (layers t).emit

/-- A single layer transition is oblivious if all its vertices query the same coordinate. -/
def LayerTransition.IsOblivious {ι D Out : Type*} {w w' : ℕ}
    (L : LayerTransition ι D Out w w') : Prop :=
  ∀ u v : Fin w, L.query u = L.query v

theorem LayeredBranchingProgram.isOblivious_ofLayers {ι D Out : Type*} (T : ℕ)
    (w : Fin (T + 1) → ℕ) (start : Fin (w 0))
    (layers : (t : Fin T) → LayerTransition ι D Out (w t.castSucc) (w t.succ))
    (hl : ∀ t, (layers t).IsOblivious) :
    (ofLayers T w start layers).IsOblivious :=
  hl

theorem LayeredBranchingProgram.hasTimeSpace_ofLayers {ι D Out : Type*} {T S T' : ℕ}
    (w : Fin (T + 1) → ℕ) (start : Fin (w 0))
    (layers : (t : Fin T) → LayerTransition ι D Out (w t.castSucc) (w t.succ))
    (hT : T ≤ T') (hw : ∀ t, w t ≤ 2 ^ S) :
    (ofLayers T w start layers).HasTimeSpace S T' :=
  ⟨hT, hw⟩

/-- Independent product of finitely many `PMF`s indexed by `Fin T`. -/
noncomputable def pmfPiFin :
    {T : ℕ} → {α : Fin T → Type*} → ((t : Fin T) → PMF (α t)) → PMF ((t : Fin T) → α t)
  | 0, _, _ => PMF.pure (fun t ↦ t.elim0)
  | T + 1, _, ν =>
    (ν 0).bind fun a₀ ↦
      (pmfPiFin (fun t : Fin T ↦ ν t.succ)).map (Fin.cons a₀)

/-- Support of `pmfPiFin`: a tuple is in the support iff each coordinate is in the support
of its marginal. -/
theorem mem_support_pmfPiFin :
    ∀ {T : ℕ} {α : Fin T → Type*} (ν : (t : Fin T) → PMF (α t)) (f : (t : Fin T) → α t),
      f ∈ (pmfPiFin ν).support ↔ ∀ t : Fin T, f t ∈ (ν t).support
  | 0, _, _, f => by
    simp only [pmfPiFin, PMF.support_pure, Set.mem_singleton_iff, IsEmpty.forall_iff, iff_true]
    funext t
    exact t.elim0
  | T + 1, _, ν, f => by
    simp only [pmfPiFin, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    constructor
    · rintro ⟨a₀, ha₀, g, hg, rfl⟩ t
      refine Fin.cases ?_ ?_ t
      · simpa using ha₀
      · intro i
        simpa using (mem_support_pmfPiFin (fun s : Fin T ↦ ν s.succ) g).mp hg i
    · intro hf
      refine ⟨f 0, hf 0, Fin.tail f,
        (mem_support_pmfPiFin (fun s : Fin T ↦ ν s.succ) (Fin.tail f)).mpr (fun i ↦ hf i.succ),
        Fin.cons_self_tail f⟩

/-- Independent product probability of a Cartesian-product event `∀ t, E t (f t)` equals
the product of the marginal probabilities. -/
theorem pmfPiFin_toOuterMeasure_pi :
    ∀ {T : ℕ} {α : Fin T → Type*} (ν : (t : Fin T) → PMF (α t))
      (E : (t : Fin T) → Set (α t)),
      (pmfPiFin ν).toOuterMeasure {f | ∀ t, f t ∈ E t} =
        ∏ t : Fin T, (ν t).toOuterMeasure (E t)
  | 0, α, _, E => by
    have hset : {f : (t : Fin 0) → α t | ∀ t, f t ∈ E t} = Set.univ := by
      ext f; simp
    rw [pmfPiFin, hset, PMF.toOuterMeasure_pure_apply]
    simp
  | T + 1, α, ν, E => by
    rw [pmfPiFin, PMF.toOuterMeasure_bind_apply]
    have hstep : ∀ a₀ : α 0,
        ((pmfPiFin (fun t : Fin T ↦ ν t.succ)).map (Fin.cons a₀)).toOuterMeasure
            {f | ∀ t, f t ∈ E t} =
          (Set.indicator (E 0) (fun _ ↦ (1 : ENNReal)) a₀) *
            ∏ t : Fin T, (ν t.succ).toOuterMeasure (E t.succ) := by
      intro a₀
      rw [PMF.toOuterMeasure_map_apply]
      by_cases ha₀ : a₀ ∈ E 0
      · have hset : Fin.cons a₀ ⁻¹' {f : (t : Fin (T + 1)) → α t | ∀ t, f t ∈ E t} =
            {g : (t : Fin T) → α t.succ | ∀ t, g t ∈ E t.succ} := by
          ext g
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero,
            Fin.cons_succ, ha₀, true_and]
        rw [hset, pmfPiFin_toOuterMeasure_pi (fun t : Fin T ↦ ν t.succ) (fun t ↦ E t.succ),
          Set.indicator_of_mem ha₀, one_mul]
      · have hset : Fin.cons a₀ ⁻¹' {f : (t : Fin (T + 1)) → α t | ∀ t, f t ∈ E t} = ∅ := by
          ext g
          simp [Fin.forall_fin_succ, ha₀]
        rw [hset, MeasureTheory.measure_empty, Set.indicator_of_notMem ha₀, zero_mul]
    simp_rw [hstep, ← mul_assoc]
    rw [ENNReal.tsum_mul_right, Fin.prod_univ_succ, PMF.toOuterMeasure_apply]
    congr 1
    refine tsum_congr fun a₀ ↦ ?_
    by_cases ha₀ : a₀ ∈ E 0 <;> simp [Set.indicator, ha₀]

/-- Upper bound for `toOuterMeasure` of `pmfPiFin` via conditioning on the head coordinate. -/
theorem pmfPiFin_toOuterMeasure_succ {T : ℕ} {α : Fin (T + 1) → Type*}
    (ν : (t : Fin (T + 1)) → PMF (α t)) (A : Set ((t : Fin (T + 1)) → α t)) :
    (pmfPiFin ν).toOuterMeasure A =
      ∑' a₀ : α 0, ν 0 a₀ *
        (pmfPiFin (fun t : Fin T ↦ ν t.succ)).toOuterMeasure {g | Fin.cons a₀ g ∈ A} := by
  rw [pmfPiFin, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun a₀ ↦ ?_
  rw [PMF.toOuterMeasure_map_apply]
  rfl

/-- A randomized layered multi-output branching program: a probability distribution (`PMF`)
over deterministic layered multi-output branching programs. -/
abbrev RandomizedLayeredBP (ι D Out : Type*) :=
  PMF (LayeredBranchingProgram ι D Out)

namespace RandomizedLayeredBP

variable {ι D Out : Type*}

/-- Every deterministic program in the support of `μ` has space `≤ S` and time `≤ T`. -/
def HasTimeSpace (μ : RandomizedLayeredBP ι D Out) (S T : ℕ) : Prop :=
  ∀ P ∈ μ.support, P.HasTimeSpace S T

/-- Characterization of `RandomizedLayeredBP.HasTimeSpace`. -/
theorem hasTimeSpace_iff {μ : RandomizedLayeredBP ι D Out} {S T : ℕ} :
    μ.HasTimeSpace S T ↔ ∀ P ∈ μ.support, P.HasTimeSpace S T :=
  Iff.rfl

/-- Monotonicity of time-space bounds for randomized branching programs. -/
theorem HasTimeSpace.mono {μ : RandomizedLayeredBP ι D Out} {S S' T T' : ℕ}
    (h : μ.HasTimeSpace S T) (hS : S ≤ S') (hT : T ≤ T') : μ.HasTimeSpace S' T' :=
  fun P hP ↦ (h P hP).mono hS hT

/-- Every deterministic program in the support of `μ` is oblivious. -/
def IsOblivious (μ : RandomizedLayeredBP ι D Out) : Prop :=
  ∀ P ∈ μ.support, P.IsOblivious

/-- Characterization of `RandomizedLayeredBP.IsOblivious`. -/
theorem isOblivious_iff {μ : RandomizedLayeredBP ι D Out} :
    μ.IsOblivious ↔ ∀ P ∈ μ.support, P.IsOblivious :=
  Iff.rfl

/-- `μ` has *one-way access to random bits* if its per-layer query, transition, and output
tables are drawn independently across all layers from a product distribution `pmfPiFin ν`. -/
def HasOneWayRandomness (μ : RandomizedLayeredBP ι D Out) : Prop :=
  ∃ (T : ℕ) (w : Fin (T + 1) → ℕ) (start : Fin (w 0))
    (ν : (t : Fin T) → PMF (LayerTransition ι D Out (w t.castSucc) (w t.succ))),
    μ = (pmfPiFin ν).map (LayeredBranchingProgram.ofLayers T w start)

/-- Construct a randomized layered branching program with one-way randomness from uniform
finite state type `σ` and independent per-layer random seeds `seed : (t : Fin T) → PMF (Ω t)`. -/
noncomputable def ofOneWayUniform {σ : Type*} [Fintype σ] (T : ℕ) (init : σ)
    {Ω : Fin T → Type*} (seed : (t : Fin T) → PMF (Ω t))
    (q : (t : Fin T) → Ω t → σ → ι)
    (δ : (t : Fin T) → Ω t → σ → D → σ)
    (out : (t : Fin T) → Ω t → σ → D → List Out) :
    RandomizedLayeredBP ι D Out :=
  let e := Fintype.equivFin σ
  let mkLayer : (t : Fin T) → Ω t → LayerTransition ι D Out (Fintype.card σ) (Fintype.card σ) :=
    fun t ω ↦
      { query := fun v ↦ q t ω (e.symm v)
        step := fun v d ↦ e (δ t ω (e.symm v) d)
        emit := fun v d ↦ out t ω (e.symm v) d }
  (pmfPiFin (fun t ↦ (seed t).map (mkLayer t))).map
    (LayeredBranchingProgram.ofLayers T (fun _ ↦ Fintype.card σ) (e init))

/-- `ofOneWayUniform` satisfies `HasOneWayRandomness`. -/
theorem hasOneWayRandomness_ofOneWayUniform {σ : Type*} [Fintype σ] (T : ℕ) (init : σ)
    {Ω : Fin T → Type*} (seed : (t : Fin T) → PMF (Ω t))
    (q : (t : Fin T) → Ω t → σ → ι)
    (δ : (t : Fin T) → Ω t → σ → D → σ)
    (out : (t : Fin T) → Ω t → σ → D → List Out) :
    (ofOneWayUniform T init seed q δ out).HasOneWayRandomness := by
  refine ⟨T, fun _ ↦ Fintype.card σ, Fintype.equivFin σ init,
    fun t ↦ (seed t).map (fun ω ↦
      { query := fun v ↦ q t ω ((Fintype.equivFin σ).symm v)
        step := fun v d ↦ Fintype.equivFin σ (δ t ω ((Fintype.equivFin σ).symm v) d)
        emit := fun v d ↦ out t ω ((Fintype.equivFin σ).symm v) d }), rfl⟩

/-- `ofOneWayUniform` has space `≤ S` and time `≤ T'` whenever `Fintype.card σ ≤ 2 ^ S`
and `T ≤ T'`. -/
theorem hasTimeSpace_ofOneWayUniform {σ : Type*} [Fintype σ] {S T T' : ℕ} (init : σ)
    {Ω : Fin T → Type*} (seed : (t : Fin T) → PMF (Ω t))
    (q : (t : Fin T) → Ω t → σ → ι)
    (δ : (t : Fin T) → Ω t → σ → D → σ)
    (out : (t : Fin T) → Ω t → σ → D → List Out)
    (hS : Fintype.card σ ≤ 2 ^ S) (hT : T ≤ T') :
    (ofOneWayUniform T init seed q δ out).HasTimeSpace S T' := by
  intro P hP
  rcases (PMF.mem_support_map_iff _ _ _).mp hP with ⟨layers, _, rfl⟩
  exact LayeredBranchingProgram.hasTimeSpace_ofLayers _ _ _ hT (fun _ ↦ hS)

/-- `ofOneWayUniform` is oblivious whenever `q t ω` is independent of the vertex state. -/
theorem isOblivious_ofOneWayUniform {σ : Type*} [Fintype σ] (T : ℕ) (init : σ)
    {Ω : Fin T → Type*} (seed : (t : Fin T) → PMF (Ω t))
    (q : (t : Fin T) → Ω t → ι)
    (δ : (t : Fin T) → Ω t → σ → D → σ)
    (out : (t : Fin T) → Ω t → σ → D → List Out) :
    (ofOneWayUniform T init seed (fun t ω _ ↦ q t ω) δ out).IsOblivious := by
  intro P hP
  rcases (PMF.mem_support_map_iff _ _ _).mp hP with ⟨layers, hlayers, rfl⟩
  refine LayeredBranchingProgram.isOblivious_ofLayers _ _ _ _ fun t u v ↦ ?_
  have ht := (mem_support_pmfPiFin _ layers).mp hlayers t
  rcases (PMF.mem_support_map_iff _ _ _).mp ht with ⟨ω, _, hω⟩
  rw [← hω]

private theorem pmfPiFin_map_eq {T : ℕ} {α β : Fin T → Type*}
    (ν : (t : Fin T) → PMF (α t)) (g : (t : Fin T) → α t → β t) :
    pmfPiFin (fun t ↦ (ν t).map (g t)) =
      (pmfPiFin ν).map (fun f t ↦ g t (f t)) := by
  induction T with
  | zero =>
    simp only [pmfPiFin, PMF.pure_map]
    congr 1
    funext t
    exact t.elim0
  | succ T ih =>
    simp only [pmfPiFin, ih (fun t : Fin T ↦ ν t.succ) (fun t ↦ g t.succ),
      PMF.bind_map, PMF.map_bind, PMF.map_comp]
    refine congrArg ((ν 0).bind ·) (funext fun a₀ ↦ ?_)
    refine congrArg ((pmfPiFin (fun t : Fin T ↦ ν t.succ)).map ·) (funext fun f ↦ ?_)
    funext t
    cases t using Fin.cases <;> rfl

/-- Rewrite `ofOneWayUniform` directly as a pushforward of the seed product `pmfPiFin seed`
through `LayeredBranchingProgram.ofUniformState`. -/
theorem ofOneWayUniform_eq_map {σ : Type*} [Fintype σ] (T : ℕ) (init : σ)
    {Ω : Fin T → Type*} (seed : (t : Fin T) → PMF (Ω t))
    (q : (t : Fin T) → Ω t → σ → ι)
    (δ : (t : Fin T) → Ω t → σ → D → σ)
    (out : (t : Fin T) → Ω t → σ → D → List Out) :
    ofOneWayUniform T init seed q δ out =
      (pmfPiFin seed).map (fun ω ↦
        LayeredBranchingProgram.ofUniformState T init
          (fun t ↦ q t (ω t)) (fun t ↦ δ t (ω t)) (fun t ↦ out t (ω t))) := by
  dsimp only [ofOneWayUniform]
  rw [pmfPiFin_map_eq, PMF.map_comp]
  rfl

/-- Probability that `μ` outputs `F x` on input `x`. -/
noncomputable def successProb [DecidableEq Out] (μ : RandomizedLayeredBP ι D Out)
    (F : (ι → D) → Finset Out) (x : ι → D) : ℝ :=
  (μ.toOuterMeasure {P | P.pathOutputs x = F x}).toReal

/-- Complementary error probability that `μ` fails to output `F x` on input `x`. -/
noncomputable def errorProb [DecidableEq Out] (μ : RandomizedLayeredBP ι D Out)
    (F : (ι → D) → Finset Out) (x : ι → D) : ℝ :=
  (μ.toOuterMeasure {P | P.pathOutputs x ≠ F x}).toReal

/-- For every `PMF`, `successProb + errorProb = 1`. -/
theorem successProb_add_errorProb [DecidableEq Out] (μ : RandomizedLayeredBP ι D Out)
    (F : (ι → D) → Finset Out) (x : ι → D) :
    μ.successProb F x + μ.errorProb F x = 1 := by
  classical
  have hsum : μ.toOuterMeasure {P | P.pathOutputs x = F x} +
      μ.toOuterMeasure {P | P.pathOutputs x ≠ F x} = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, ← μ.tsum_coe]
    refine tsum_congr fun P ↦ ?_
    by_cases h : P.pathOutputs x = F x <;> simp [h]
  have h1 : μ.toOuterMeasure {P | P.pathOutputs x = F x} ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
    rw [← hsum]; exact le_self_add
  have h2 : μ.toOuterMeasure {P | P.pathOutputs x ≠ F x} ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
    rw [← hsum]; exact le_add_self
  rw [successProb, errorProb, ← ENNReal.toReal_add h1 h2, hsum, ENNReal.toReal_one]

/-- Bounding `errorProb` by `ε` gives `successProb ≥ 1 - ε`. -/
theorem one_sub_le_successProb_of_errorProb_le [DecidableEq Out]
    {μ : RandomizedLayeredBP ι D Out} {F : (ι → D) → Finset Out} {x : ι → D} {ε : ℝ}
    (h : μ.errorProb F x ≤ ε) :
    1 - ε ≤ μ.successProb F x := by
  linarith [μ.successProb_add_errorProb F x]

/-- Bounding the `ENNReal` error measure by `ENNReal.ofReal ε` (`0 ≤ ε`) gives
`1 - ε ≤ μ.successProb F x`. -/
theorem one_sub_le_successProb_of_outerMeasure_le [DecidableEq Out]
    {μ : RandomizedLayeredBP ι D Out} {F : (ι → D) → Finset Out} {x : ι → D} {ε : ℝ}
    (hε : 0 ≤ ε)
    (h : μ.toOuterMeasure {P | P.pathOutputs x ≠ F x} ≤ ENNReal.ofReal ε) :
    1 - ε ≤ μ.successProb F x := by
  refine one_sub_le_successProb_of_errorProb_le ?_
  rw [errorProb, ← ENNReal.toReal_ofReal hε]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- `μ` computes a set-valued function `F` with success probability at least `p` on every
input. -/
def ComputesSetWithProb [DecidableEq Out] (μ : RandomizedLayeredBP ι D Out)
    (F : (ι → D) → Finset Out) (p : ℝ) : Prop :=
  ∀ x : ι → D, p ≤ μ.successProb F x

/-- Characterization of `ComputesSetWithProb`. -/
theorem computesSetWithProb_iff [DecidableEq Out] {μ : RandomizedLayeredBP ι D Out}
    {F : (ι → D) → Finset Out} {p : ℝ} :
    μ.ComputesSetWithProb F p ↔ ∀ x : ι → D, p ≤ μ.successProb F x :=
  Iff.rfl

/-- `μ` computes a vector-valued function `F` with success probability at least `p` on every
input. -/
def ComputesVecWithProb {κ R : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq R]
    (μ : RandomizedLayeredBP ι D (κ × R)) (F : (ι → D) → (κ → R)) (p : ℝ) : Prop :=
  μ.ComputesSetWithProb (fun x ↦ LayeredBranchingProgram.vecGraph (F x)) p

/-- Characterization of `ComputesVecWithProb`. -/
theorem computesVecWithProb_iff {κ R : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq R]
    {μ : RandomizedLayeredBP ι D (κ × R)} {F : (ι → D) → (κ → R)} {p : ℝ} :
    μ.ComputesVecWithProb F p ↔
      μ.ComputesSetWithProb (fun x ↦ LayeredBranchingProgram.vecGraph (F x)) p :=
  Iff.rfl

/-- **Yao's averaging principle** for randomized layered branching programs under the uniform
input distribution: if `μ` succeeds on every input `x : ι → D` with probability at least `p`,
then some deterministic program `P ∈ μ.support` computes `F x` correctly on at least a `p`
fraction of all inputs `x : ι → D`. -/
theorem exists_det_good_inputs_of_computesSetWithProb [DecidableEq Out]
    [Fintype (ι → D)] [Nonempty (ι → D)]
    {μ : RandomizedLayeredBP ι D Out} {F : (ι → D) → Finset Out} {p : ℝ}
    (hμ : μ.ComputesSetWithProb F p) :
    ∃ P ∈ μ.support,
      p * (Fintype.card (ι → D) : ℝ) ≤
        ((Finset.univ.filter fun x : ι → D ↦ P.pathOutputs x = F x).card : ℝ) := by
  classical
  let goodCount : LayeredBranchingProgram ι D Out → ℕ := fun P ↦
    (Finset.univ.filter fun x : ι → D ↦ P.pathOutputs x = F x).card
  by_cases hp : p ≤ 0
  · obtain ⟨P, hP⟩ := μ.support_nonempty
    refine ⟨P, hP, ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg hp (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  · push Not at hp
    let N : ℕ := Fintype.card (ι → D)
    have hsum_le : ENNReal.ofReal (p * (N : ℝ)) ≤
        ∑ x : ι → D, μ.toOuterMeasure {P | P.pathOutputs x = F x} := by
      have hpN : (p * (N : ℝ)) = ∑ _x : ι → D, p := by
        simp [N, mul_comm]
      rw [hpN, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hp.le)]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hx := hμ x
      rw [successProb] at hx
      have hfin : μ.toOuterMeasure {P | P.pathOutputs x = F x} ≠ ⊤ := by
        refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
        calc μ.toOuterMeasure {P | P.pathOutputs x = F x}
            ≤ μ.toOuterMeasure Set.univ := μ.toOuterMeasure.mono (Set.subset_univ _)
          _ = 1 := by simp [PMF.toOuterMeasure_apply, μ.tsum_coe]
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mpr hx
    have hfubini : (∑ x : ι → D, μ.toOuterMeasure {P | P.pathOutputs x = F x}) =
        ∑' P, μ P * (goodCount P : ENNReal) := by
      simp_rw [PMF.toOuterMeasure_apply]
      rw [← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
      refine tsum_congr fun P ↦ ?_
      dsimp only [goodCount]
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : P.pathOutputs x = F x <;> simp [hx]
    rw [hfubini] at hsum_le
    by_contra! hbad
    have hstrict :
        (∑' P, μ P * (goodCount P : ENNReal)) < ENNReal.ofReal (p * (N : ℝ)) := by
      obtain ⟨P₀, hP₀⟩ := μ.support_nonempty
      have hpoint : ∀ P, μ P * (goodCount P : ENNReal) ≤ μ P * ENNReal.ofReal (p * (N : ℝ)) := by
        intro P
        by_cases hPs : P ∈ μ.support
        · gcongr
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (hbad P hPs).le
        · rw [PMF.mem_support_iff, not_not] at hPs
          simp [hPs]
      have hlt₀ : μ P₀ * (goodCount P₀ : ENNReal) < μ P₀ * ENNReal.ofReal (p * (N : ℝ)) := by
        have hpos : μ P₀ ≠ 0 := (PMF.mem_support_iff _ _).mp hP₀
        have htop : μ P₀ ≠ ⊤ := μ.apply_ne_top P₀
        rw [← ENNReal.ofReal_natCast, mul_comm (μ P₀), mul_comm (μ P₀)]
        exact ENNReal.mul_lt_mul_left hpos htop
          ((ENNReal.ofReal_lt_ofReal_iff
            (mul_pos hp (Nat.cast_pos.mpr Fintype.card_pos))).mpr (hbad P₀ hP₀))
      have htsum_eq : (∑' P, μ P * ENNReal.ofReal (p * (N : ℝ))) =
          ENNReal.ofReal (p * (N : ℝ)) := by
        rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
      have hfin_lhs : (∑' P, μ P * (goodCount P : ENNReal)) ≠ ⊤ := by
        refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hpoint) ?_)
        rw [htsum_eq]
        exact ENNReal.ofReal_lt_top
      rw [← htsum_eq]
      exact ENNReal.tsum_lt_tsum hfin_lhs hpoint hlt₀
    exact (not_lt_of_ge hsum_le) hstrict

end RandomizedLayeredBP

end PaperLib

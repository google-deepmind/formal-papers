/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Combinatorial.HeuristicSearch.QuotientHeuristic
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.EquivFin

/-!
# A* Search State, Admissible Extraction Optimality, and Consistent Label-Setting Convergence

Goal-directed shortest-path search (`A*`) on weighted directed multigraphs (`Quiver V`) over a
linearly ordered commutative additive monoid `K` extended to `WithTop K`, covering:

1. **`A*` search states, priority keys, and single-vertex relaxation**:
   `PaperLib.Quiver.AStarState`, priority key `PaperLib.Quiver.AStarState.key`, source
   initialization `PaperLib.Quiver.AStarState.init`, outgoing-edge relaxation
   `PaperLib.Quiver.AStarState.relaxAt`, minimum-key step `PaperLib.Quiver.astarStep`, and iterated
   execution `PaperLib.Quiver.astarRun`.
2. **Admissible target-extraction optimality**:
   `PaperLib.Quiver.AStarState.optimal_at_extract_target`, proving that when `h` is admissible for
   `(c, t)` and `t` minimizes `key h` on `openSet`, a frontier optimality witness implies
   `st.g t = shortestPathDist c s t`.
3. **Consistent label-setting invariant and finite termination**:
   `PaperLib.Quiver.IsAStarInvariant`, inductive preservation under minimum-key relaxation
   `PaperLib.Quiver.IsAStarInvariant.relaxAt_of_min_key` and
   `PaperLib.Quiver.isAStarInvariant_astarRun`, strict growth of `closedSet.card` while `openSet`
   is nonempty, exact optimality on closed finite-`h` vertices (all closed vertices when `h` is
   everywhere finite, e.g. Dijkstra's zero heuristic), and finite convergence in at most
   `Fintype.card V` steps `PaperLib.Quiver.astarRun_card_eq_shortestPathDist`.
4. **Concrete `Fin 3` trace and non-admissible failure witnesses**:
   `PaperLib.Quiver.astarRun_fin3_optimal` and
   `PaperLib.Quiver.astarState_nonadmissible_suboptimal_fin3`.

## Main declarations
- `PaperLib.Quiver.AStarState`, `PaperLib.Quiver.AStarState.key`,
  `PaperLib.Quiver.AStarState.init`, `PaperLib.Quiver.AStarState.relaxAt`,
  `PaperLib.Quiver.astarStep`, `PaperLib.Quiver.astarRun`.
- `PaperLib.Quiver.AStarState.optimal_at_extract_target`.
- `PaperLib.Quiver.IsAStarInvariant`, `PaperLib.Quiver.isAStarInvariant_init`,
  `PaperLib.Quiver.IsAStarInvariant.relaxAt_of_min_key`,
  `PaperLib.Quiver.isAStarInvariant_astarRun`, `PaperLib.Quiver.astarRun_card_eq_shortestPathDist`.
- `PaperLib.Quiver.astarRun_fin3_optimal`,
  `PaperLib.Quiver.astarState_nonadmissible_suboptimal_fin3`.

## References

* Benedikt Lienkamp, Maximilian Schiffer, *Optimizing intermodal transportation networks at
  scale via column generation*, arXiv:2210.09190 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Quiver

open _root_.Quiver

universe u v'

/-! ### `A*` search state, priority key, initialization, relaxation, and step iteration -/

section StateDefs

/-- An `A*` search state on vertex type `V` with weight type `K` consists of an open frontier
finset `openSet`, a disjoint closed (settled) finset `closedSet`, and tentative distance labels
`g : V → WithTop K`. -/
@[ext] structure AStarState (V K : Type*) where
  /-- Open (discovered, unsettled) frontier finset `O ⊆ V`. -/
  openSet : Finset V
  /-- Closed (settled) vertex finset `C ⊆ V`. -/
  closedSet : Finset V
  /-- Tentative distance label `g : V → WithTop K` (`⊤` represents `∞`). -/
  g : V → WithTop K
  /-- The open and closed vertex finsets are disjoint. -/
  disjoint : Disjoint openSet closedSet

section KeyAndInit
variable {V K : Type*}

/-- Priority key `f(v) := g(v) + h(v)` in `WithTop K` of an `A*` search state with respect to a
heuristic `h : V → WithTop K`. -/
def AStarState.key [Add K] (h : V → WithTop K) (st : AStarState V K) (v : V) : WithTop K :=
  st.g v + h v

/-- Definitional formula for `PaperLib.Quiver.AStarState.key`. -/
lemma AStarState.key_def [Add K] (h : V → WithTop K) (st : AStarState V K) :
    st.key h = fun v ↦ st.g v + h v := by rfl

@[simp, grind =] lemma AStarState.key_apply [Add K] (h : V → WithTop K) (st : AStarState V K)
    (v : V) : st.key h v = st.g v + h v := by rfl

/-- Initial `A*` search state rooted at source vertex `s : V`: `openSet = {s}`, `closedSet = ∅`,
`g(s) = 0`, and `g(v) = ⊤` for `v ≠ s`. -/
noncomputable def AStarState.init [Zero K] (s : V) : AStarState V K where
  openSet := {s}
  closedSet := ∅
  g := fun v ↦ by classical exact if v = s then 0 else ⊤
  disjoint := Finset.disjoint_empty_right {s}

/-- Definitional formula for `PaperLib.Quiver.AStarState.init`. -/
lemma AStarState.init_def [Zero K] (s : V) :
    (AStarState.init s : AStarState V K) =
      ⟨{s}, ∅, (fun v ↦ by classical exact if v = s then 0 else ⊤),
        Finset.disjoint_empty_right {s}⟩ := by rfl

@[simp, grind =] lemma AStarState.init_openSet [Zero K] (s : V) :
    (AStarState.init s : AStarState V K).openSet = {s} := by rfl

@[simp, grind =] lemma AStarState.init_closedSet [Zero K] (s : V) :
    (AStarState.init s : AStarState V K).closedSet = ∅ := by rfl

@[simp, grind =] lemma AStarState.init_g_self [Zero K] (s : V) :
    (AStarState.init s : AStarState V K).g s = 0 := by
  simp [AStarState.init]

lemma AStarState.init_g_of_ne [Zero K] {s v : V} (hv : v ≠ s) :
    (AStarState.init s : AStarState V K).g v = ⊤ := by
  simp [AStarState.init, hv]

lemma AStarState.init_g [DecidableEq V] [Zero K] (s v : V) :
    (AStarState.init s : AStarState V K).g v = if v = s then 0 else ⊤ := by
  simp only [AStarState.init]; split_ifs <;> rfl

end KeyAndInit

section RelaxAndRun
variable {V : Type u} [Quiver.{v'} V] {K : Type*}

/-- Relaxing an `A*` state `st` at vertex `u : V`: closes `u`, relaxes every non-closed vertex
`v ∉ insert u st.closedSet` via incoming arrows `e : u ⟶ v` to
`min (st.g v) (Finset.univ.inf fun e : u ⟶ v ↦ st.g u + c e)`, and updates `openSet'` to the
non-closed vertices with finite updated label `g' v ≠ ⊤`. -/
noncomputable def AStarState.relaxAt [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    [Add K] [LinearOrder K] (c : ∀ {a b : V}, (a ⟶ b) → K) (st : AStarState V K) (u : V) :
    AStarState V K := by
  classical
  let closedSet' : Finset V := insert u st.closedSet
  let g' : V → WithTop K := fun v ↦
    if v ∈ closedSet' then st.g v
    else min (st.g v) (Finset.univ.inf fun e : u ⟶ v ↦ st.g u + (c e : WithTop K))
  refine
    { openSet := Finset.univ.filter fun v ↦ v ∉ closedSet' ∧ g' v ≠ ⊤
      closedSet := closedSet'
      g := g'
      disjoint := ?_ }
  rw [Finset.disjoint_left]
  intro v hv
  exact (Finset.mem_filter.mp hv).2.1

section RelaxAPI
variable [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] [Add K] [LinearOrder K]

@[simp, grind =] lemma AStarState.relaxAt_closedSet [DecidableEq V]
    (c : ∀ {a b : V}, (a ⟶ b) → K) (st : AStarState V K) (u : V) :
    (st.relaxAt c u).closedSet = insert u st.closedSet := by
  ext v
  simp only [AStarState.relaxAt, Finset.mem_insert]

lemma AStarState.mem_relaxAt_closedSet_iff
    (c : ∀ {a b : V}, (a ⟶ b) → K) (st : AStarState V K) {u v : V} :
    v ∈ (st.relaxAt c u).closedSet ↔ v = u ∨ v ∈ st.closedSet := by
  classical
  simp [AStarState.relaxAt]

lemma AStarState.relaxAt_g_of_mem_closedSet
    (c : ∀ {a b : V}, (a ⟶ b) → K) (st : AStarState V K) {u v : V}
    (hv : v = u ∨ v ∈ st.closedSet) :
    (st.relaxAt c u).g v = st.g v := by
  classical
  simp [AStarState.relaxAt, hv]

@[simp, grind =] lemma AStarState.relaxAt_g_self
    (c : ∀ {a b : V}, (a ⟶ b) → K) (st : AStarState V K) (u : V) :
    (st.relaxAt c u).g u = st.g u :=
  st.relaxAt_g_of_mem_closedSet c (Or.inl rfl)

lemma AStarState.relaxAt_g_of_notMem_closedSet
    (c : ∀ {a b : V}, (a ⟶ b) → K) (st : AStarState V K) {u v : V}
    (hv : ¬ (v = u ∨ v ∈ st.closedSet)) :
    (st.relaxAt c u).g v =
      min (st.g v) (Finset.univ.inf fun e : u ⟶ v ↦ st.g u + (c e : WithTop K)) := by
  classical
  push Not at hv
  simp [AStarState.relaxAt, hv.1, hv.2]

@[simp, grind =] lemma AStarState.mem_relaxAt_openSet_iff
    (c : ∀ {a b : V}, (a ⟶ b) → K) (st : AStarState V K) {u v : V} :
    v ∈ (st.relaxAt c u).openSet ↔ v ∉ (st.relaxAt c u).closedSet ∧ (st.relaxAt c u).g v ≠ ⊤ := by
  classical
  simp [AStarState.relaxAt]

/-- When `u ∉ st.closedSet` (for instance `u ∈ st.openSet`), relaxing at `u` increments
`closedSet.card` by `1`. -/
theorem AStarState.card_relaxAt_closedSet
    (c : ∀ {a b : V}, (a ⟶ b) → K) (st : AStarState V K) {u : V} (hu : u ∉ st.closedSet) :
    (st.relaxAt c u).closedSet.card = st.closedSet.card + 1 := by
  classical
  rw [st.relaxAt_closedSet c u, Finset.card_insert_of_notMem hu]

/-- Relaxing at `u` never increases any tentative distance label `g v`. -/
theorem AStarState.relaxAt_g_le
    (c : ∀ {a b : V}, (a ⟶ b) → K) (st : AStarState V K) (u v : V) :
    (st.relaxAt c u).g v ≤ st.g v := by
  by_cases hv : v = u ∨ v ∈ st.closedSet
  · rw [st.relaxAt_g_of_mem_closedSet c hv]
  · rw [st.relaxAt_g_of_notMem_closedSet c hv]
    exact min_le_left _ _

/-- For any non-closed neighbor `v` and arrow `e : u ⟶ v`, `(st.relaxAt c u).g v ≤ st.g u + c e`. -/
theorem AStarState.relaxAt_g_le_add_of_notMem
    (c : ∀ {a b : V}, (a ⟶ b) → K) (st : AStarState V K) {u v : V}
    (hv : v ∉ (st.relaxAt c u).closedSet) (e : u ⟶ v) :
    (st.relaxAt c u).g v ≤ st.g u + (c e : WithTop K) := by
  rw [st.mem_relaxAt_closedSet_iff c] at hv
  rw [st.relaxAt_g_of_notMem_closedSet c hv]
  exact (min_le_right _ _).trans
    (Finset.inf_le (f := fun e' : u ⟶ v ↦ st.g u + (c e' : WithTop K)) (Finset.mem_univ e))

/-- Single `A*` iteration step: when `st.openSet` is nonempty, selects an open vertex
`u ∈ st.openSet` minimizing `st.key h` on `st.openSet` and returns `st.relaxAt c u`; when
`st.openSet` is empty, returns `st` unchanged. -/
noncomputable def astarStep (c : ∀ {a b : V}, (a ⟶ b) → K) (h : V → WithTop K)
    (st : AStarState V K) : AStarState V K := by
  classical
  exact if hne : st.openSet.Nonempty then
    st.relaxAt c (st.openSet.exists_min_image (st.key h) hne).choose
  else st

/-- Definitional formula for `PaperLib.Quiver.astarStep`. -/
lemma astarStep_def (c : ∀ {a b : V}, (a ⟶ b) → K) (h : V → WithTop K)
    (st : AStarState V K) :
    astarStep c h st = (by
      classical
      exact if hne : st.openSet.Nonempty then
        st.relaxAt c (st.openSet.exists_min_image (st.key h) hne).choose
      else st) := by rfl

@[simp, grind =] lemma astarStep_of_openSet_eq_empty (c : ∀ {a b : V}, (a ⟶ b) → K)
    (h : V → WithTop K) {st : AStarState V K} (hemp : st.openSet = ∅) :
    astarStep c h st = st := by
  simp [astarStep, hemp]

/-- When `st.openSet` is nonempty, `astarStep c h st` equals `st.relaxAt c u` for an open vertex
`u ∈ st.openSet` minimizing `st.key h` on `st.openSet`. -/
theorem exists_min_key_astarStep_eq (c : ∀ {a b : V}, (a ⟶ b) → K) (h : V → WithTop K)
    {st : AStarState V K} (hne : st.openSet.Nonempty) :
    ∃ u ∈ st.openSet, (∀ w ∈ st.openSet, st.key h u ≤ st.key h w) ∧
      astarStep c h st = st.relaxAt c u := by
  classical
  let hex := st.openSet.exists_min_image (st.key h) hne
  exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, by simp [astarStep, hne]⟩

/-- When `st.openSet` is nonempty, `astarStep` strictly increases `closedSet.card` by `1`. -/
theorem card_astarStep_closedSet_of_nonempty (c : ∀ {a b : V}, (a ⟶ b) → K) (h : V → WithTop K)
    {st : AStarState V K} (hne : st.openSet.Nonempty) :
    (astarStep c h st).closedSet.card = st.closedSet.card + 1 := by
  obtain ⟨u, hu_open, -, hstep⟩ := exists_min_key_astarStep_eq c h hne
  rw [hstep]
  exact st.card_relaxAt_closedSet c (Finset.disjoint_left.mp st.disjoint hu_open)

/-- Iterated `A*` execution from source `s : V` for `n : ℕ` steps. -/
noncomputable def astarRun [Zero K] (c : ∀ {a b : V}, (a ⟶ b) → K) (s : V)
    (h : V → WithTop K) : ℕ → AStarState V K
  | 0 => AStarState.init s
  | n + 1 => astarStep c h (astarRun c s h n)

@[simp, grind =] lemma astarRun_zero [Zero K] (c : ∀ {a b : V}, (a ⟶ b) → K) (s : V)
    (h : V → WithTop K) : astarRun c s h 0 = AStarState.init s := by rfl

@[simp, grind =] lemma astarRun_succ [Zero K] (c : ∀ {a b : V}, (a ⟶ b) → K) (s : V)
    (h : V → WithTop K) (n : ℕ) :
    astarRun c s h (n + 1) = astarStep c h (astarRun c s h n) := by rfl

/-- At step `n`, either `astarRun c s h n` has already emptied `openSet`, or its closed set has
cardinality at least `n`. -/
private lemma openSet_eq_empty_or_le_card_closedSet_astarRun [Zero K]
    (c : ∀ {a b : V}, (a ⟶ b) → K) (s : V) (h : V → WithTop K) :
    ∀ n : ℕ, (astarRun c s h n).openSet = ∅ ∨ n ≤ (astarRun c s h n).closedSet.card
  | 0 => Or.inr (Nat.zero_le _)
  | n + 1 => by
    rcases openSet_eq_empty_or_le_card_closedSet_astarRun c s h n with hemp | hcard
    · exact Or.inl (by rw [astarRun_succ, astarStep_of_openSet_eq_empty c h hemp, hemp])
    · by_cases hne : (astarRun c s h n).openSet.Nonempty
      · refine Or.inr ?_
        rw [astarRun_succ, card_astarStep_closedSet_of_nonempty c h hne]
        exact Nat.succ_le_succ hcard
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact Or.inl (by rw [astarRun_succ, astarStep_of_openSet_eq_empty c h hne, hne])

/-- After at most `Fintype.card V` steps (`n ≥ Fintype.card V`), `(astarRun c s h n).openSet` is
empty because `closedSet.card` increases by `1` on every active step and cannot exceed
`Fintype.card V`. -/
theorem astarRun_openSet_eq_empty_of_card_le [Zero K]
    (c : ∀ {a b : V}, (a ⟶ b) → K) (s : V) (h : V → WithTop K) {n : ℕ}
    (hn : Fintype.card V ≤ n) :
    (astarRun c s h n).openSet = ∅ := by
  by_cases hne : (astarRun c s h n).openSet.Nonempty
  · obtain ⟨u, hu_open⟩ := hne
    have hu_not_closed : u ∉ (astarRun c s h n).closedSet :=
      Finset.disjoint_left.mp (astarRun c s h n).disjoint hu_open
    have hlt_card : (astarRun c s h n).closedSet.card < Fintype.card V := by
      classical
      have hsub : insert u (astarRun c s h n).closedSet ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hu_not_closed, Finset.card_univ] at hle
      omega
    rcases openSet_eq_empty_or_le_card_closedSet_astarRun c s h n with hemp | hge
    · exact hemp
    · omega
  · exact Finset.not_nonempty_iff_eq_empty.mp hne

end RelaxAPI
end RelaxAndRun
end StateDefs

/-! ### Admissible target-extraction optimality -/

section AdmissibleOptimality
variable {V : Type u} [Quiver.{v'} V] {K : Type*}

/-- **Admissible target-extraction optimality** (`A*`): if `h` is admissible for `(c, t)`,
tentative labels satisfy `shortestPathDist c s v ≤ st.g v` everywhere, `t ∈ st.openSet` minimizes
`st.key h` on `st.openSet`, and either `st.g t ≤ shortestPathDist c s t` directly or
`shortestPathDist c s t ≠ ⊤` with an open frontier vertex `u ∈ st.openSet` satisfying
`st.g u ≤ shortestPathDist c s u` and
`shortestPathDist c s u + shortestPathDist c u t = shortestPathDist c s t`, then
`st.g t = shortestPathDist c s t`. -/
theorem AStarState.optimal_at_extract_target [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] {c : ∀ {a b : V}, (a ⟶ b) → K} {s t : V} {h : V → WithTop K}
    {st : AStarState V K} (hadm : IsAdmissibleHeuristic c t h)
    (hlower : ∀ v : V, shortestPathDist c s v ≤ st.g v)
    (ht_min : t ∈ st.openSet ∧ ∀ u ∈ st.openSet, st.key h t ≤ st.key h u)
    (hwit : st.g t ≤ shortestPathDist c s t ∨
      (shortestPathDist c s t ≠ ⊤ ∧ ∃ u ∈ st.openSet,
        st.g u ≤ shortestPathDist c s u ∧
        shortestPathDist c s u + shortestPathDist c u t = shortestPathDist c s t)) :
    st.g t = shortestPathDist c s t := by
  refine le_antisymm ?_ (hlower t)
  rcases hwit with hdirect | ⟨_, u, hu_open, hgu, hsplit⟩
  · exact hdirect
  · calc st.g t
        = st.g t + h t := by rw [hadm.at_target, add_zero]
      _ = st.key h t := rfl
      _ ≤ st.key h u := ht_min.2 u hu_open
      _ = st.g u + h u := rfl
      _ ≤ shortestPathDist c s u + shortestPathDist c u t := add_le_add hgu (hadm.le_dist u)
      _ = shortestPathDist c s t := hsplit

end AdmissibleOptimality

/-! ### Consistent label-setting invariant and finite termination -/

section ConsistentConvergence
variable {V : Type u} [Quiver.{v'} V] {K : Type*}

/-- Inductive label-setting invariant for `A*` from source `s` under heuristic `h`:
1. `shortestPathDist c s v ≤ st.g v` for all `v : V`;
2. every closed vertex `x ∈ st.closedSet` has finite label `st.g x ≠ ⊤`, and whenever `h x ≠ ⊤`
   satisfies `st.g x = shortestPathDist c s x`;
3. `v ∈ st.openSet ↔ v ∉ st.closedSet ∧ st.g v ≠ ⊤`;
4. `s ∈ st.closedSet ∨ (s ∈ st.openSet ∧ st.g s = 0)`;
5. every outgoing arrow `e : y ⟶ v` from a closed vertex `y ∈ st.closedSet` with `h y ≠ ⊤` to a
   non-closed vertex `v ∉ st.closedSet` is relaxed (`st.g v ≤ st.g y + c e`). -/
def IsAStarInvariant [AddMonoid K] [LE K] (c : ∀ {a b : V}, (a ⟶ b) → K) (s : V)
    (h : V → WithTop K) (st : AStarState V K) : Prop :=
  (∀ v : V, shortestPathDist c s v ≤ st.g v) ∧
  (∀ x ∈ st.closedSet, st.g x ≠ ⊤ ∧ (h x ≠ ⊤ → st.g x = shortestPathDist c s x)) ∧
  (∀ v : V, v ∈ st.openSet ↔ v ∉ st.closedSet ∧ st.g v ≠ ⊤) ∧
  (s ∈ st.closedSet ∨ (s ∈ st.openSet ∧ st.g s = 0)) ∧
  (∀ ⦃y v : V⦄, y ∈ st.closedSet → h y ≠ ⊤ → v ∉ st.closedSet → (e : y ⟶ v) →
    st.g v ≤ st.g y + (c e : WithTop K))

/-- Definitional formula for `PaperLib.Quiver.IsAStarInvariant`. -/
lemma isAStarInvariant_def [AddMonoid K] [LE K] (c : ∀ {a b : V}, (a ⟶ b) → K) (s : V)
    (h : V → WithTop K) (st : AStarState V K) :
    IsAStarInvariant c s h st =
      ((∀ v : V, shortestPathDist c s v ≤ st.g v) ∧
       (∀ x ∈ st.closedSet, st.g x ≠ ⊤ ∧ (h x ≠ ⊤ → st.g x = shortestPathDist c s x)) ∧
       (∀ v : V, v ∈ st.openSet ↔ v ∉ st.closedSet ∧ st.g v ≠ ⊤) ∧
       (s ∈ st.closedSet ∨ (s ∈ st.openSet ∧ st.g s = 0)) ∧
       (∀ ⦃y v : V⦄, y ∈ st.closedSet → h y ≠ ⊤ → v ∉ st.closedSet → (e : y ⟶ v) →
         st.g v ≤ st.g y + (c e : WithTop K))) := by rfl

@[grind =] lemma isAStarInvariant_iff [AddMonoid K] [LE K]
    {c : ∀ {a b : V}, (a ⟶ b) → K} {s : V} {h : V → WithTop K} {st : AStarState V K} :
    IsAStarInvariant c s h st ↔
      (∀ v : V, shortestPathDist c s v ≤ st.g v) ∧
      (∀ x ∈ st.closedSet, st.g x ≠ ⊤ ∧ (h x ≠ ⊤ → st.g x = shortestPathDist c s x)) ∧
      (∀ v : V, v ∈ st.openSet ↔ v ∉ st.closedSet ∧ st.g v ≠ ⊤) ∧
      (s ∈ st.closedSet ∨ (s ∈ st.openSet ∧ st.g s = 0)) ∧
      (∀ ⦃y v : V⦄, y ∈ st.closedSet → h y ≠ ⊤ → v ∉ st.closedSet → (e : y ⟶ v) →
        st.g v ≤ st.g y + (c e : WithTop K)) := by rfl

/-- Tentative distance lower-bound projection from `PaperLib.Quiver.IsAStarInvariant`. -/
theorem IsAStarInvariant.dist_le_g [AddMonoid K] [LE K]
    {c : ∀ {a b : V}, (a ⟶ b) → K} {s : V} {h : V → WithTop K} {st : AStarState V K}
    (hinv : IsAStarInvariant c s h st) (v : V) :
    shortestPathDist c s v ≤ st.g v := by exact hinv.1 v

/-- Every closed vertex under `PaperLib.Quiver.IsAStarInvariant` has finite tentative label
`st.g x ≠ ⊤`. -/
theorem IsAStarInvariant.g_ne_top_of_mem_closedSet [AddMonoid K] [LE K]
    {c : ∀ {a b : V}, (a ⟶ b) → K} {s : V} {h : V → WithTop K} {st : AStarState V K}
    (hinv : IsAStarInvariant c s h st) {x : V} (hx : x ∈ st.closedSet) :
    st.g x ≠ ⊤ := by exact (hinv.2.1 x hx).1

/-- Settled finite-`h` exactness projection from `PaperLib.Quiver.IsAStarInvariant`. -/
theorem IsAStarInvariant.g_eq_of_mem_closedSet [AddMonoid K] [LE K]
    {c : ∀ {a b : V}, (a ⟶ b) → K} {s : V} {h : V → WithTop K} {st : AStarState V K}
    (hinv : IsAStarInvariant c s h st) {x : V} (hx : x ∈ st.closedSet) (hhx : h x ≠ ⊤) :
    st.g x = shortestPathDist c s x := by exact (hinv.2.1 x hx).2 hhx

/-- Dijkstra / finite-heuristic corollary: when `h` takes only finite values on `V` (for instance
`h ≡ 0`), every closed vertex `x ∈ st.closedSet` satisfies `st.g x = shortestPathDist c s x`. -/
theorem IsAStarInvariant.g_eq_of_mem_closedSet_of_ne_top [AddMonoid K] [LE K]
    {c : ∀ {a b : V}, (a ⟶ b) → K} {s : V} {h : V → WithTop K} {st : AStarState V K}
    (hinv : IsAStarInvariant c s h st) (hh_fin : ∀ v : V, h v ≠ ⊤)
    {x : V} (hx : x ∈ st.closedSet) :
    st.g x = shortestPathDist c s x :=
  hinv.g_eq_of_mem_closedSet hx (hh_fin x)

/-- Under nonnegative arc weights, the initial state `AStarState.init s` satisfies
`IsAStarInvariant`. -/
theorem isAStarInvariant_init [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    {c : ∀ {a b : V}, (a ⟶ b) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) (s : V) (h : V → WithTop K) :
    IsAStarInvariant c s h (AStarState.init s) := by
  have hc_cons : IsConservativeWeight c := isConservativeWeight_of_nonneg hc
  refine ⟨fun v ↦ ?_, fun x hx ↦ False.elim (Finset.notMem_empty x hx), fun v ↦ ?_,
    Or.inr ⟨Finset.mem_singleton_self s, AStarState.init_g_self s⟩,
    fun y _ hy ↦ False.elim (Finset.notMem_empty y hy)⟩
  · by_cases hvs : v = s
    · subst hvs
      rw [AStarState.init_g_self, hc_cons.shortestPathDist_self]
    · rw [AStarState.init_g_of_ne hvs]
      exact le_top
  · simp only [AStarState.init_openSet, AStarState.init_closedSet, Finset.mem_singleton,
      Finset.notMem_empty, not_false_eq_true, true_and]
    by_cases hvs : v = s
    · subst hvs
      simp [AStarState.init_g_self]
    · simp [hvs, AStarState.init_g_of_ne hvs]

/-- First frontier-crossing lemma along a directed walk: if `p : Path s u` starts at `s ∈ C` and
ends at `u ∉ C`, then `p` decomposes as `p = (p₁.cons e).comp p₂` at an arrow `e : y ⟶ v` with
`y ∈ C` and `v ∉ C`. -/
private lemma exists_frontier_crossing {C : Finset V} {s : V} (hs : s ∈ C) :
    ∀ {u : V} (p : Path s u), u ∉ C →
      ∃ (y v : V) (e : y ⟶ v) (p₁ : Path s y) (p₂ : Path v u),
        y ∈ C ∧ v ∉ C ∧ p = (p₁.cons e).comp p₂
  | _, .nil, hu => False.elim (hu hs)
  | _, .cons (b := w) p' e₀, hu => by
    by_cases hw : w ∈ C
    · exact ⟨w, _, e₀, p', .nil, hw, hu, by simp⟩
    · obtain ⟨y, v, e, p₁, p₂, hy, hv, hp'⟩ := exists_frontier_crossing hs p' hw
      exact ⟨y, v, e, p₁, p₂.cons e₀, hy, hv, by rw [hp', Path.comp_cons]⟩

section FiniteQuiverEmpty
variable [Finite V] [∀ a b : V, Finite (a ⟶ b)]
variable [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- If `st` satisfies `IsAStarInvariant c s h` under consistent `h` and `st.openSet = ∅`, then
`st.g t = shortestPathDist c s t`, and if `t ∉ st.closedSet` then `shortestPathDist c s t = ⊤`. -/
theorem IsAStarInvariant.g_target_eq_of_openSet_eq_empty
    {c : ∀ {a b : V}, (a ⟶ b) → K} {s t : V} {h : V → WithTop K} {st : AStarState V K}
    (hinv : IsAStarInvariant c s h st)
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    (hh : IsConsistentHeuristic c t h)
    (hemp : st.openSet = ∅) :
    st.g t = shortestPathDist c s t ∧
      (t ∉ st.closedSet → shortestPathDist c s t = ⊤) := by
  have hc_cons : IsConservativeWeight c := isConservativeWeight_of_nonneg hc
  have hht_ne_top : h t ≠ ⊤ := by rw [hh.at_target]; exact WithTop.zero_ne_top
  by_cases ht_closed : t ∈ st.closedSet
  · exact ⟨hinv.g_eq_of_mem_closedSet ht_closed hht_ne_top,
      fun hnot ↦ False.elim (hnot ht_closed)⟩
  · have hunreach : shortestPathDist c s t = ⊤ := by
      rw [hc_cons.shortestPathDist_eq_top_iff]
      refine ⟨fun p ↦ ?_⟩
      rcases hinv.2.2.2.1 with hs_closed | ⟨hs_open, -⟩
      · obtain ⟨y, v, e, p₁, p₂, hy_closed, hv_not_closed, -⟩ :=
          exists_frontier_crossing hs_closed p ht_closed
        have hhv_le : h v ≤ ((p₂.addWeight c : K) : WithTop K) + h t := hh.addWeight_le p₂
        have hhv_ne_top : h v ≠ ⊤ :=
          ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, hht_ne_top⟩) hhv_le
        have hhy_ne_top : h y ≠ ⊤ :=
          ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, hhv_ne_top⟩)
            (hh.step_le e)
        have hgy_le : st.g y ≤ ((p₁.addWeight c : K) : WithTop K) :=
          (hinv.g_eq_of_mem_closedSet hy_closed hhy_ne_top).trans_le
            (hc_cons.shortestPathDist_le_addWeight p₁)
        have hgv_le : st.g v ≤ ((p₁.addWeight c : K) : WithTop K) + (c e : WithTop K) :=
          (hinv.2.2.2.2 hy_closed hhy_ne_top hv_not_closed e).trans (add_le_add_left hgy_le _)
        have hgv_ne_top : st.g v ≠ ⊤ :=
          ne_top_of_le_ne_top
            (WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, WithTop.coe_ne_top⟩) hgv_le
        have hv_open : v ∈ st.openSet := (hinv.2.2.1 v).mpr ⟨hv_not_closed, hgv_ne_top⟩
        rw [hemp] at hv_open
        exact Finset.notMem_empty v hv_open
      · rw [hemp] at hs_open
        exact Finset.notMem_empty s hs_open
    have hgt_top : st.g t = ⊤ := top_le_iff.mp (hunreach ▸ hinv.dist_le_g t)
    exact ⟨hgt_top.trans hunreach.symm, fun _ ↦ hunreach⟩

end FiniteQuiverEmpty

section FiniteQuiverMinKey
variable [Finite V] [∀ a b : V, Finite (a ⟶ b)]
variable [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K]

/-- Key-minimality exactness: under `IsAStarInvariant` and a consistent heuristic `h`, if an open
vertex `u ∈ st.openSet` minimizes `st.key h` on `st.openSet` and has `h u ≠ ⊤`, then
`st.g u = shortestPathDist c s u`. -/
theorem IsAStarInvariant.g_eq_of_min_key
    {c : ∀ {a b : V}, (a ⟶ b) → K} {s t : V} {h : V → WithTop K} {st : AStarState V K}
    (hinv : IsAStarInvariant c s h st)
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    (hh : IsConsistentHeuristic c t h)
    {u : V} (hu_open : u ∈ st.openSet)
    (hu_min : ∀ w ∈ st.openSet, st.key h u ≤ st.key h w)
    (hhu : h u ≠ ⊤) :
    st.g u = shortestPathDist c s u := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hc_cons : IsConservativeWeight c := isConservativeWeight_of_nonneg hc
  refine le_antisymm ?_ (hinv.dist_le_g u)
  by_contra hlt_not
  have hlt : shortestPathDist c s u < st.g u := lt_of_not_ge hlt_not
  have hdist_ne_top : shortestPathDist c s u ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨p, -, -, hp_wt⟩ := hc_cons.exists_lt_card_addWeight_eq_shortestPathDist
    (hc_cons.shortestPathDist_ne_top_iff.mp hdist_ne_top)
  have hp_lt_gu : ((p.addWeight c : K) : WithTop K) < st.g u := hp_wt.trans_lt hlt
  obtain ⟨hu_not_closed, hgu_ne_top⟩ := (hinv.2.2.1 u).mp hu_open
  obtain ⟨gu_val, hgu_coe⟩ := WithTop.ne_top_iff_exists.mp hgu_ne_top
  obtain ⟨hu_val, hhu_coe⟩ := WithTop.ne_top_iff_exists.mp hhu
  have hle_sum_contra : ∀ f_le : st.g u + h u ≤ ((p.addWeight c : K) : WithTop K) + h u, False := by
    intro f_le
    rw [← hgu_coe, ← hhu_coe, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at f_le
    have hp_lt_val : p.addWeight c < gu_val := WithTop.coe_lt_coe.mp (hgu_coe ▸ hp_lt_gu)
    exact not_le_of_gt hp_lt_val (IsOrderedCancelAddMonoid.le_of_add_le_add_right hu_val _ _ f_le)
  rcases hinv.2.2.2.1 with hs_closed | ⟨hs_open, hgs⟩
  · obtain ⟨y, v, e, p₁, p₂, hy_closed, hv_not_closed, hp_eq⟩ :=
      exists_frontier_crossing hs_closed p hu_not_closed
    have hhv_le : h v ≤ ((p₂.addWeight c : K) : WithTop K) + h u := hh.addWeight_le p₂
    have hhv_ne_top : h v ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, hhu⟩) hhv_le
    have hhy_le : h y ≤ (c e : WithTop K) + h v := hh.step_le e
    have hhy_ne_top : h y ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, hhv_ne_top⟩) hhy_le
    have hgy_eq : st.g y = shortestPathDist c s y :=
      hinv.g_eq_of_mem_closedSet hy_closed hhy_ne_top
    have hgy_le : st.g y ≤ ((p₁.addWeight c : K) : WithTop K) :=
      hgy_eq.trans_le (hc_cons.shortestPathDist_le_addWeight p₁)
    have hgv_le_edge : st.g v ≤ st.g y + (c e : WithTop K) :=
      hinv.2.2.2.2 hy_closed hhy_ne_top hv_not_closed e
    have hgv_le_p1e : st.g v ≤ (((p₁.cons e).addWeight c : K) : WithTop K) := by
      calc st.g v
          ≤ st.g y + (c e : WithTop K) := hgv_le_edge
        _ ≤ ((p₁.addWeight c : K) : WithTop K) + (c e : WithTop K) :=
            add_le_add_left hgy_le _
        _ = (((p₁.cons e).addWeight c : K) : WithTop K) := by
            rw [Path.addWeight_cons, WithTop.coe_add]
    have hgv_ne_top : st.g v ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hgv_le_p1e
    have hv_open : v ∈ st.openSet := (hinv.2.2.1 v).mpr ⟨hv_not_closed, hgv_ne_top⟩
    have hfv_le : st.key h v ≤ ((p.addWeight c : K) : WithTop K) + h u := by
      calc st.key h v
          = st.g v + h v := rfl
        _ ≤ (((p₁.cons e).addWeight c : K) : WithTop K) +
              (((p₂.addWeight c : K) : WithTop K) + h u) := add_le_add hgv_le_p1e hhv_le
        _ = ((p.addWeight c : K) : WithTop K) + h u := by
            rw [hp_eq, Path.addWeight_comp, WithTop.coe_add, add_assoc]
    exact hle_sum_contra ((hu_min v hv_open).trans hfv_le)
  · have hfs_le : st.key h s ≤ ((p.addWeight c : K) : WithTop K) + h u := by
      simpa [AStarState.key_apply, hgs, zero_add] using hh.addWeight_le p
    exact hle_sum_contra ((hu_min s hs_open).trans hfs_le)

end FiniteQuiverMinKey

section FintypeConsistent
variable [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
variable [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K]

/-- **Inductive preservation of `IsAStarInvariant` under minimum-key relaxation**: if `st`
satisfies `IsAStarInvariant c s h`, `0 ≤ c`, `h` is consistent for `(c, t)`, and `u ∈ st.openSet`
minimizes `st.key h` on `st.openSet`, then `st.relaxAt c u` also satisfies
`IsAStarInvariant c s h` (and if `h u ≠ ⊤`, `(st.relaxAt c u).g u = shortestPathDist c s u`). -/
theorem IsAStarInvariant.relaxAt_of_min_key
    {c : ∀ {a b : V}, (a ⟶ b) → K} {s t : V} {h : V → WithTop K} {st : AStarState V K}
    (hinv : IsAStarInvariant c s h st)
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    (hh : IsConsistentHeuristic c t h)
    {u : V} (hu_open : u ∈ st.openSet)
    (hu_min : ∀ w ∈ st.openSet, st.key h u ≤ st.key h w) :
    IsAStarInvariant c s h (st.relaxAt c u) := by
  have hc_cons : IsConservativeWeight c := isConservativeWeight_of_nonneg hc
  have hlower' : ∀ v : V, shortestPathDist c s v ≤ (st.relaxAt c u).g v := fun v ↦ by
    by_cases hv : v = u ∨ v ∈ st.closedSet
    · rw [st.relaxAt_g_of_mem_closedSet c hv]
      exact hinv.dist_le_g v
    · rw [st.relaxAt_g_of_notMem_closedSet c hv]
      refine le_min (hinv.dist_le_g v) (Finset.le_inf fun e _ ↦ ?_)
      exact (hc_cons.shortestPathDist_le_add s e).trans
        (add_le_add_left (hinv.dist_le_g u) (c e : WithTop K))
  refine ⟨hlower', fun x hx ↦ ?_, fun v ↦ st.mem_relaxAt_openSet_iff c, ?_,
    fun y v hy hhy hv e ↦ ?_⟩
  · rw [st.mem_relaxAt_closedSet_iff c] at hx
    rw [st.relaxAt_g_of_mem_closedSet c hx]
    rcases hx with rfl | hx_old
    · exact ⟨((hinv.2.2.1 x).mp hu_open).2,
        fun hhx ↦ hinv.g_eq_of_min_key hc hh hu_open hu_min hhx⟩
    · exact hinv.2.1 x hx_old
  · rcases hinv.2.2.2.1 with hs_closed | ⟨_, hgs⟩
    · exact Or.inl ((st.mem_relaxAt_closedSet_iff c).mpr (Or.inr hs_closed))
    · by_cases hsu : s = u ∨ s ∈ st.closedSet
      · exact Or.inl ((st.mem_relaxAt_closedSet_iff c).mpr hsu)
      · have hg_zero : (st.relaxAt c u).g s = 0 :=
          le_antisymm ((st.relaxAt_g_le c u s).trans_eq hgs)
            ((hc_cons.shortestPathDist_self s).symm.trans_le (hlower' s))
        refine Or.inr ⟨(st.mem_relaxAt_openSet_iff c).mpr ⟨?_, ?_⟩, hg_zero⟩
        · rwa [st.mem_relaxAt_closedSet_iff c]
        · rw [hg_zero]
          exact WithTop.zero_ne_top
  · have hy_cases := (st.mem_relaxAt_closedSet_iff c).mp hy
    have hv_old : v ∉ st.closedSet := fun hv_in ↦
      hv ((st.mem_relaxAt_closedSet_iff c).mpr (Or.inr hv_in))
    rw [st.relaxAt_g_of_mem_closedSet c hy_cases]
    rcases hy_cases with rfl | hy_old
    · exact st.relaxAt_g_le_add_of_notMem c hv e
    · exact (st.relaxAt_g_le c u v).trans (hinv.2.2.2.2 hy_old hhy hv_old e)

/-- One-step `astarStep` preserves `IsAStarInvariant` under consistent `h` and `0 ≤ c`. -/
theorem IsAStarInvariant.astarStep
    {c : ∀ {a b : V}, (a ⟶ b) → K} {s t : V} {h : V → WithTop K} {st : AStarState V K}
    (hinv : IsAStarInvariant c s h st)
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    (hh : IsConsistentHeuristic c t h) :
    IsAStarInvariant c s h (PaperLib.Quiver.astarStep c h st) := by
  by_cases hne : st.openSet.Nonempty
  · obtain ⟨u, hu_open, hu_min, hstep⟩ := exists_min_key_astarStep_eq c h hne
    rw [hstep]
    exact hinv.relaxAt_of_min_key hc hh hu_open hu_min
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [astarStep_of_openSet_eq_empty c h hne]
    exact hinv

/-- Every iterate `astarRun c s h n` satisfies `IsAStarInvariant c s h`. -/
theorem isAStarInvariant_astarRun
    {c : ∀ {a b : V}, (a ⟶ b) → K} {s t : V} {h : V → WithTop K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    (hh : IsConsistentHeuristic c t h) (n : ℕ) :
    IsAStarInvariant c s h (astarRun c s h n) := by
  induction n with
  | zero => exact isAStarInvariant_init hc s h
  | succ k ih => exact ih.astarStep hc hh

/-- **Consistent `A*` finite convergence to `shortestPathDist`**: on a finite quiver with
nonnegative arc weights `0 ≤ c` and consistent heuristic `h` for `(c, t)`, after `Fintype.card V`
steps:
1. `(astarRun c s h (Fintype.card V)).openSet = ∅`;
2. `(astarRun c s h (Fintype.card V)).g t = shortestPathDist c s t`;
3. `t ∈ (astarRun c s h (Fintype.card V)).closedSet` if and only if `t` is reachable from `s`
   (`shortestPathDist c s t ≠ ⊤`);
4. every closed vertex `x ∈ (astarRun c s h (Fintype.card V)).closedSet` with `h x ≠ ⊤` satisfies
   `g x = shortestPathDist c s x` (and when `∀ x, h x ≠ ⊤`, every closed vertex satisfies
   `g x = shortestPathDist c s x`). -/
theorem astarRun_card_eq_shortestPathDist
    {c : ∀ {a b : V}, (a ⟶ b) → K} {s t : V} {h : V → WithTop K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    (hh : IsConsistentHeuristic c t h) :
    let st := astarRun c s h (Fintype.card V)
    st.openSet = ∅ ∧
      st.g t = shortestPathDist c s t ∧
      (t ∈ st.closedSet ↔ shortestPathDist c s t ≠ ⊤) ∧
      (∀ x ∈ st.closedSet, h x ≠ ⊤ → st.g x = shortestPathDist c s x) := by
  intro st
  have hinv : IsAStarInvariant c s h st := isAStarInvariant_astarRun hc hh (Fintype.card V)
  have hemp : st.openSet = ∅ := astarRun_openSet_eq_empty_of_card_le c s h le_rfl
  obtain ⟨hgt_eq, hunreach⟩ := hinv.g_target_eq_of_openSet_eq_empty hc hh hemp
  refine ⟨hemp, hgt_eq, ⟨fun ht_in htop ↦ ?_, fun hne_top ↦ ?_⟩,
    fun x hx hhx ↦ hinv.g_eq_of_mem_closedSet hx hhx⟩
  · exact hinv.g_ne_top_of_mem_closedSet ht_in (hgt_eq.trans htop)
  · by_contra ht_not
    exact hne_top (hunreach ht_not)

end FintypeConsistent
end ConsistentConvergence

/-! ### Concrete `Fin 3` `A*` trace and non-admissible failure witnesses -/

section Fin3Witnesses
attribute [local instance] finThreeHeuristicQuiver

/-- Decidable `Fintype` instance on arrows of `PaperLib.Quiver.finThreeHeuristicQuiver`
(`PLift (u < v)`). -/
instance instFintypeFinThreeHeuristicHom (u v : Fin 3) :
    @Fintype (@_root_.Quiver.Hom (Fin 3) finThreeHeuristicQuiver u v) :=
  if h : u < v then
    { elems := {⟨h⟩}
      complete := fun _ ↦ Finset.mem_singleton.mpr rfl }
  else
    { elems := ∅
      complete := fun e ↦ False.elim (h e.down) }

/-- **Concrete `Fin 3` optimal `A*` trace witness**: on `finThreeHeuristicQuiver` with weights
`1, 2, 5` and consistent heuristic `finThreeExactHeuristic` (`h(0) = 3, h(1) = 2, h(2) = 0`),
running `A*` from source `0` settles target `2` in `Fintype.card (Fin 3) = 3` steps with optimal
distance `g(2) = 3 = d_c(0, 2) < 5`. -/
theorem astarRun_fin3_optimal :
    let st := astarRun finThreeHeuristicCost (0 : Fin 3) finThreeExactHeuristic
      (Fintype.card (Fin 3))
    (2 : Fin 3) ∈ st.closedSet ∧
      st.g (2 : Fin 3) = ((3 : ℤ) : WithTop ℤ) ∧
      shortestPathDist finThreeHeuristicCost (0 : Fin 3) (2 : Fin 3) = ((3 : ℤ) : WithTop ℤ) ∧
      st.g (2 : Fin 3) < ((5 : ℤ) : WithTop ℤ) := by
  intro st
  have hc_nonneg : ∀ ⦃u v : Fin 3⦄ (e : u ⟶ v), 0 ≤ finThreeHeuristicCost e := fun u v _ ↦ by
    rw [finThreeHeuristicCost_apply]
    split_ifs <;> omega
  obtain ⟨hcons, -, hdist⟩ := isConsistentHeuristic_fin3
  obtain ⟨-, hgt_eq, ht_mem_iff, -⟩ :=
    astarRun_card_eq_shortestPathDist (s := (0 : Fin 3)) hc_nonneg hcons
  have hgt3 : st.g (2 : Fin 3) = ((3 : ℤ) : WithTop ℤ) := hgt_eq.trans hdist
  have ht_closed : (2 : Fin 3) ∈ st.closedSet :=
    ht_mem_iff.mpr (by rw [hdist]; exact WithTop.coe_ne_top)
  have hlt5 : st.g (2 : Fin 3) < ((5 : ℤ) : WithTop ℤ) := by
    rw [hgt3]
    exact WithTop.coe_lt_coe.mpr (by omega)
  exact ⟨ht_closed, hgt3, hdist, hlt5⟩

/-- Non-admissible heuristic on `Fin 3` for target `2`: `h(0) = 3`, `h(1) = 10 > 2 = d_c(1, 2)`,
`h(2) = 0`. -/
def finThreeNonAdmissibleHeuristic (v : Fin 3) : WithTop ℤ :=
  if v.val = 0 then ((3 : ℤ) : WithTop ℤ) else if v.val = 1 then ((10 : ℤ) : WithTop ℤ) else 0

@[simp, grind =] lemma finThreeNonAdmissibleHeuristic_apply (v : Fin 3) :
    finThreeNonAdmissibleHeuristic v =
      if v.val = 0 then ((3 : ℤ) : WithTop ℤ) else if v.val =
          1 then ((10 : ℤ) : WithTop ℤ) else 0 := by
  rfl

/-- **Admissibility-sharpness failure witness on `Fin 3`**: when `h` violates admissibility via
`h(1) = 10 > 2 = d_c(1, 2)` while `h(2) = 0`, the valid frontier state after expanding `0`
(`O = {1, 2}`, `C = {0}`, `g(0) = 0`, `g(1) = 1`, `g(2) = 5`) satisfies `d_c(0, v) ≤ g(v)` for all
`v`, has `1 ∈ O` optimal on a shortest `0`–`2` walk (`g(1) = d_c(0, 1) = 1`), and minimizes
`f = g + h` on `O` at `t = 2` (`f(2) = 5 ≤ 11 = f(1)`), yet extracts `2` with strictly suboptimal
label `g(2) = 5 > 3 = d_c(0, 2)`. -/
theorem astarState_nonadmissible_suboptimal_fin3 :
    let st : AStarState (Fin 3) ℤ :=
      (AStarState.init (0 : Fin 3)).relaxAt finThreeHeuristicCost (0 : Fin 3)
    ¬ IsAdmissibleHeuristic finThreeHeuristicCost (2 : Fin 3) finThreeNonAdmissibleHeuristic ∧
      st.openSet = {(1 : Fin 3), (2 : Fin 3)} ∧
      st.closedSet = {(0 : Fin 3)} ∧
      (∀ v : Fin 3, shortestPathDist finThreeHeuristicCost (0 : Fin 3) v ≤ st.g v) ∧
      st.key finThreeNonAdmissibleHeuristic (2 : Fin 3) = ((5 : ℤ) : WithTop ℤ) ∧
      st.key finThreeNonAdmissibleHeuristic (1 : Fin 3) = ((11 : ℤ) : WithTop ℤ) ∧
      ((2 : Fin 3) ∈ st.openSet ∧
        ∀ u ∈ st.openSet,
          st.key finThreeNonAdmissibleHeuristic (2 : Fin 3) ≤
            st.key finThreeNonAdmissibleHeuristic u) ∧
      shortestPathDist finThreeHeuristicCost (0 : Fin 3) (2 : Fin 3) < st.g (2 : Fin 3) := by
  intro st
  have hc_nonneg : ∀ ⦃u v : Fin 3⦄ (e : u ⟶ v), 0 ≤ finThreeHeuristicCost e := fun u v _ ↦ by
    rw [finThreeHeuristicCost_apply]
    split_ifs <;> omega
  obtain ⟨hcons_ex, -, hdist02⟩ := isConsistentHeuristic_fin3
  have hinv0 : IsAStarInvariant finThreeHeuristicCost (0 : Fin 3) finThreeExactHeuristic
      (AStarState.init (0 : Fin 3)) :=
    isAStarInvariant_init hc_nonneg (0 : Fin 3) finThreeExactHeuristic
  have hinv1 : IsAStarInvariant finThreeHeuristicCost (0 : Fin 3) finThreeExactHeuristic st :=
    hinv0.relaxAt_of_min_key hc_nonneg hcons_ex (by simp)
      (fun w hw ↦ by
        rw [AStarState.init_openSet, Finset.mem_singleton] at hw
        subst hw
        exact le_rfl)
  have hnadm :
      ¬ IsAdmissibleHeuristic finThreeHeuristicCost (2 : Fin 3) finThreeNonAdmissibleHeuristic := by
    intro hadm
    have he12 : (1 : Fin 3) ⟶ (2 : Fin 3) := ⟨by decide⟩
    have hc_cons : IsConservativeWeight finThreeHeuristicCost :=
      isConservativeWeight_of_nonneg hc_nonneg
    have hd12 : shortestPathDist finThreeHeuristicCost (1 : Fin 3) (2 : Fin 3) ≤
        ((2 : ℤ) : WithTop ℤ) := by
      have hle := hc_cons.shortestPathDist_le_addWeight he12.toPath
      simpa [Hom.toPath, Path.addWeight_cons, Path.addWeight_nil, finThreeHeuristicCost_apply]
        using hle
    have h10 := (hadm.le_dist (1 : Fin 3)).trans hd12
    simp [finThreeNonAdmissibleHeuristic_apply] at h10
  have hclosed : st.closedSet = {(0 : Fin 3)} := by
    simp [st]
  have hg1 : st.g (1 : Fin 3) = ((1 : ℤ) : WithTop ℤ) := by
    have hnot : ¬ ((1 : Fin 3) = 0 ∨ (1 : Fin 3) ∈ (AStarState.init (0 : Fin 3) :
        AStarState (Fin 3) ℤ).closedSet) := by decide
    have hrw := (AStarState.init (0 : Fin 3) : AStarState (Fin 3) ℤ).relaxAt_g_of_notMem_closedSet
      finThreeHeuristicCost hnot
    change st.g 1 = _ at hrw
    rw [hrw, AStarState.init_g_of_ne (by decide), AStarState.init_g_self]
    let e01 : (0 : Fin 3) ⟶ (1 : Fin 3) := ⟨by decide⟩
    have hinf : (Finset.univ.inf fun e : (0 : Fin 3) ⟶ (1 : Fin 3) ↦
        (0 : WithTop ℤ) + (finThreeHeuristicCost e : WithTop ℤ)) = ((1 : ℤ) : WithTop ℤ) := by
      refine le_antisymm ?_ (Finset.le_inf fun e _ ↦ ?_)
      · simpa [finThreeHeuristicCost_apply] using
          Finset.inf_le (f := fun e : (0 : Fin 3) ⟶ (1 : Fin 3) ↦
            (0 : WithTop ℤ) + (finThreeHeuristicCost e : WithTop ℤ)) (Finset.mem_univ e01)
      · simp [finThreeHeuristicCost_apply]
    rw [hinf, min_top_left]
  have hg2 : st.g (2 : Fin 3) = ((5 : ℤ) : WithTop ℤ) := by
    have hnot : ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) ∈ (AStarState.init (0 : Fin 3) :
        AStarState (Fin 3) ℤ).closedSet) := by decide
    have hrw := (AStarState.init (0 : Fin 3) : AStarState (Fin 3) ℤ).relaxAt_g_of_notMem_closedSet
      finThreeHeuristicCost hnot
    change st.g 2 = _ at hrw
    rw [hrw, AStarState.init_g_of_ne (by decide), AStarState.init_g_self]
    let e02 : (0 : Fin 3) ⟶ (2 : Fin 3) := ⟨by decide⟩
    have hinf : (Finset.univ.inf fun e : (0 : Fin 3) ⟶ (2 : Fin 3) ↦
        (0 : WithTop ℤ) + (finThreeHeuristicCost e : WithTop ℤ)) = ((5 : ℤ) : WithTop ℤ) := by
      refine le_antisymm ?_ (Finset.le_inf fun e _ ↦ ?_)
      · simpa [finThreeHeuristicCost_apply] using
          Finset.inf_le (f := fun e : (0 : Fin 3) ⟶ (2 : Fin 3) ↦
            (0 : WithTop ℤ) + (finThreeHeuristicCost e : WithTop ℤ)) (Finset.mem_univ e02)
      · simp [finThreeHeuristicCost_apply]
    rw [hinf, min_top_left]
  have hopen : st.openSet = {(1 : Fin 3), (2 : Fin 3)} := by
    ext ⟨v, hv⟩
    have hmem := (AStarState.init (0 : Fin 3) : AStarState (Fin 3) ℤ).mem_relaxAt_openSet_iff
      finThreeHeuristicCost (u := 0) (v := ⟨v, hv⟩)
    change (⟨v, hv⟩ : Fin 3) ∈ st.openSet ↔
      (⟨v, hv⟩ : Fin 3) ∉ st.closedSet ∧ st.g ⟨v, hv⟩ ≠ ⊤ at hmem
    rw [hmem, hclosed]
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl
    · simp
    · change (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) ∧ st.g 1 ≠ ⊤ ↔
        (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))
      simp [hg1]
    · change (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) ∧ st.g 2 ≠ ⊤ ↔
        (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))
      simp [hg2]
  have hk2 : st.key finThreeNonAdmissibleHeuristic (2 : Fin 3) = ((5 : ℤ) : WithTop ℤ) := by
    simp [AStarState.key_apply, hg2, finThreeNonAdmissibleHeuristic_apply]
  have hk1 : st.key finThreeNonAdmissibleHeuristic (1 : Fin 3) = ((11 : ℤ) : WithTop ℤ) := by
    rw [AStarState.key_apply, hg1, finThreeNonAdmissibleHeuristic_apply]
    change ((1 : ℤ) : WithTop ℤ) + ((10 : ℤ) : WithTop ℤ) = ((11 : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_add]
    exact congrArg WithTop.some (by decide)
  refine ⟨hnadm, hopen, hclosed, hinv1.dist_le_g, hk2, hk1, ⟨by simp [hopen], fun u hu ↦ ?_⟩, ?_⟩
  · rw [hopen] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · rw [hk2, hk1]
      exact WithTop.coe_le_coe.mpr (by omega)
    · exact le_rfl
  · rw [hdist02, hg2]
    exact WithTop.coe_lt_coe.mpr (by omega)

end Fin3Witnesses

end PaperLib.Quiver

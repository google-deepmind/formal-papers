module

public import PaperLib.Optimization.NonlinearProgramming.CoveringDirectSearch.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of Covering Direct Search

Reusable convergence theory for derivative-free direct search methods augmented with a covering
step (Audet, Bouchet, and Bourdin 2025):

- **Covering-step invariant (`IsCoveringSeq`)**: the minimal sequence/history invariants used in
  convergence proofs—feasible initialization, history inclusion and monotonicity, incorporation of
  a `coveringOperator` trial point at every iteration, monotone decrease of `extremeBarrier`, and
  incumbent minimality over evaluated history.
- **Covering direct search framework (`IsCoveringAlgorithmRun`)**: the two-phase algorithmic
  execution predicate covering both full-covering steps
  `TC k = (x k + ·) '' coveringOperator (x k) (H k)` and finite-subset covering steps, with
  `IsCoveringAlgorithmRun.isCoveringSeq` and unconditional existence of singleton-covering runs in
  any proper seminormed additive group (`IsCoveringAlgorithmRun.exists_singleton_of_properSpace`).
- **History density (`ball_subset_closure_iUnion_history_of_isCoveringSeq`)**: at every cluster
  point `xStar ∈ clusterSet x`, the union `⋃ k, H k` of all evaluated points is dense in the open
  unit ball `Metric.ball xStar 1`.
- **Global-to-local convergence (`coveringDirectSearch_convergence`,
  `IsCoveringAlgorithmRun.convergence`)**: when `X` is partitioned into ample continuity sets
  `(X_i)_{i : ι}` and all sublevel sets are bounded, `clusterSet x` is nonempty and compact, every
  `xStar ∈ clusterSet x` is a generalized local minimizer (`IsGeneralizedLocalMinOn f X xStar`)
  with `⨅ k, extremeBarrier f X (x k) = sInf (extremeBarrier f X '' Metric.ball xStar 1)`, and
  lower semicontinuity at a feasible `xStar ∈ X` upgrades optimality to `IsLocalMinOn f X xStar`.
- **Concrete witnesses**: unconditional singleton-covering run existence in any proper seminormed
  additive group, together with private quadratic convergence and non-ample sharpness witnesses on
  `ℝ`.

## Main declarations

- `PaperLib.Optimization.IsCoveringSeq`, `PaperLib.Optimization.isCoveringSeq_def`,
  `PaperLib.Optimization.isCoveringSeq_iff`, `PaperLib.Optimization.IsCoveringSeq.history_mono`,
  `PaperLib.Optimization.IsCoveringSeq.extremeBarrier_antitone`,
  `PaperLib.Optimization.IsCoveringSeq.iInf_extremeBarrier_le_of_mem_iUnion_history`,
  `PaperLib.Optimization.IsCoveringSeq.mem_of_ne_top`,
  `PaperLib.Optimization.IsCoveringSeq.clusterSet_subset_closure`,
  `PaperLib.Optimization.IsCoveringSeq.iInf_extremeBarrier_mem_seqAccumPoints`.
- `PaperLib.Optimization.extremeBarrier_eq_self_of_forall_notMem`.
- `PaperLib.Optimization.IsCoveringAlgorithmRun`,
  `PaperLib.Optimization.isCoveringAlgorithmRun_def`,
  `PaperLib.Optimization.isCoveringAlgorithmRun_iff`,
  `PaperLib.Optimization.IsCoveringAlgorithmRun.isCoveringSeq`,
  `PaperLib.Optimization.IsCoveringAlgorithmRun.exists_singleton_of_properSpace`.
- `PaperLib.Optimization.ball_subset_closure_iUnion_history_of_isCoveringSeq`,
  `PaperLib.Optimization.mem_closure_iUnion_history_of_mem_ball`.
- `PaperLib.Optimization.IsCoveringSeq.isBounded_range_of_isBounded_sublevel`,
  `PaperLib.Optimization.IsCoveringSeq.clusterSet_nonempty_of_isBounded_sublevel`,
  `PaperLib.Optimization.IsCoveringSeq.isCompact_clusterSet_of_isBounded_sublevel`,
  `PaperLib.Optimization.IsCoveringSeq.iInf_extremeBarrier_eq_sInf_ball`.
- `PaperLib.Optimization.isGeneralizedLocalMinOn_of_mem_clusterSet_isCoveringSeq`,
  `PaperLib.Optimization.isLocalMinOn_of_mem_clusterSet_isCoveringSeq`,
  `PaperLib.Optimization.coveringDirectSearch_convergence`,
  `PaperLib.Optimization.IsCoveringAlgorithmRun.convergence`,
  `PaperLib.Optimization.IsCoveringAlgorithmRun.convergence_finiteDimensional`.

## References

- C. Audet, P.-Y. Bouchet, and L. Bourdin, covering direct search convergence analysis (2025).
- C. Audet and W. Hare, *Derivative-Free and Blackbox Optimization*, Springer, 2017.
  DOI: `10.1007/978-3-032-00906-7`.
- A. R. Conn, K. Scheinberg, and L. N. Vicente, *Introduction to Derivative-Free Optimization*,
  SIAM, 2009. DOI: `10.1137/1.9780898718768`.
- C. Audet and J. E. Dennis Jr., *Mesh Adaptive Direct Search Algorithms for Constrained
  Optimization*, SIAM J. Optim. 17 (2006), 188–217. DOI: `10.1137/040603371`.
- L. N. Vicente and A. L. Custódio, *Analysis of direct searches for discontinuous functions*,
  Math. Program. 133 (2012), 299–325. DOI: `10.1007/s10107-010-0429-8`.
* Charles Audet, Pierre-Yves Bouchet, Loïc Bourdin, *A Partitioned Optimization Framework for
  Structure-Aware Problems*, arXiv:2407.05046 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Optimization
open scoped Topology

noncomputable section

namespace PaperLib.Optimization

/-! ### Covering-step sequences and algorithmic framework -/

section CoveringTrace

/-- Minimal sequence/history invariants satisfied by covering direct search methods minimizing
`f : E → EReal` over `X : Set E`: feasible initialization, iterate containment in history, nested
histories, a `coveringOperator` trial incorporated into the next history at every iteration,
monotone nonincreasing `extremeBarrier` values along the iterates, and incumbent minimality over
each history `H k`. -/
@[expose] def IsCoveringSeq {E : Type*} [SeminormedAddCommGroup E] (f : E → EReal) (X : Set E)
    (x : ℕ → E) (H : ℕ → Set E) : Prop :=
  x 0 ∈ X ∧
  (∀ k : ℕ, x k ∈ H k) ∧
  (∀ k : ℕ, H k ⊆ H (k + 1)) ∧
  (∀ k : ℕ, ∃ d ∈ coveringOperator (x k) (H k), x k + d ∈ H (k + 1)) ∧
  (∀ k : ℕ, extremeBarrier f X (x (k + 1)) ≤ extremeBarrier f X (x k)) ∧
  (∀ k : ℕ, ∀ y ∈ H k, extremeBarrier f X (x k) ≤ extremeBarrier f X y)

/-- Definitional equality unfolding `PaperLib.Optimization.IsCoveringSeq`. -/
theorem isCoveringSeq_def {E : Type*} [SeminormedAddCommGroup E] (f : E → EReal) (X : Set E)
    (x : ℕ → E) (H : ℕ → Set E) :
    IsCoveringSeq f X x H =
      (x 0 ∈ X ∧
      (∀ k : ℕ, x k ∈ H k) ∧
      (∀ k : ℕ, H k ⊆ H (k + 1)) ∧
      (∀ k : ℕ, ∃ d ∈ coveringOperator (x k) (H k), x k + d ∈ H (k + 1)) ∧
      (∀ k : ℕ, extremeBarrier f X (x (k + 1)) ≤ extremeBarrier f X (x k)) ∧
      (∀ k : ℕ, ∀ y ∈ H k, extremeBarrier f X (x k) ≤ extremeBarrier f X y)) :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsCoveringSeq`. -/
theorem isCoveringSeq_iff {E : Type*} [SeminormedAddCommGroup E] {f : E → EReal} {X : Set E}
    {x : ℕ → E} {H : ℕ → Set E} :
    IsCoveringSeq f X x H ↔
      x 0 ∈ X ∧
      (∀ k : ℕ, x k ∈ H k) ∧
      (∀ k : ℕ, H k ⊆ H (k + 1)) ∧
      (∀ k : ℕ, ∃ d ∈ coveringOperator (x k) (H k), x k + d ∈ H (k + 1)) ∧
      (∀ k : ℕ, extremeBarrier f X (x (k + 1)) ≤ extremeBarrier f X (x k)) ∧
      (∀ k : ℕ, ∀ y ∈ H k, extremeBarrier f X (x k) ≤ extremeBarrier f X y) :=
  Iff.rfl

/-- If `f` already takes the value `⊤` outside `X`, then `extremeBarrier f X = f`. -/
theorem extremeBarrier_eq_self_of_forall_notMem {E : Type*} {f : E → EReal} {X : Set E}
    (hf : ∀ x ∉ X, f x = ⊤) : extremeBarrier f X = f := by
  ext x
  by_cases hx : x ∈ X
  · exact extremeBarrier_of_mem hx
  · exact (extremeBarrier_of_notMem hx).trans (hf x hx).symm

namespace IsCoveringSeq

variable {E : Type*} [SeminormedAddCommGroup E] {f : E → EReal} {X : Set E}
variable {x : ℕ → E} {H : ℕ → Set E}

/-- Initial feasibility of a covering sequence. -/
theorem mem_zero (h : IsCoveringSeq f X x H) : x 0 ∈ X := h.1

/-- Every iterate `x k` belongs to its history `H k`. -/
theorem mem_history (h : IsCoveringSeq f X x H) (k : ℕ) : x k ∈ H k := h.2.1 k

/-- Single-step history inclusion `H k ⊆ H (k + 1)`. -/
theorem history_subset_succ (h : IsCoveringSeq f X x H) (k : ℕ) : H k ⊆ H (k + 1) := h.2.2.1 k

/-- Monotonicity of history sets along iteration indices. -/
theorem history_mono (h : IsCoveringSeq f X x H) {j k : ℕ} (hjk : j ≤ k) : H j ⊆ H k := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hjk
    exact Subset.rfl
  | succ k ih =>
    rcases Nat.le_succ_iff.mp hjk with hle | rfl
    · exact (ih hle).trans (h.history_subset_succ k)
    · exact Subset.rfl

/-- At each iteration `k`, some covering direction `d ∈ coveringOperator (x k) (H k)` produces an
evaluated trial point `x k + d ∈ H (k + 1)`. -/
theorem exists_covering_mem_history (h : IsCoveringSeq f X x H) (k : ℕ) :
    ∃ d ∈ coveringOperator (x k) (H k), x k + d ∈ H (k + 1) :=
  h.2.2.2.1 k

/-- Single-step monotonicity of `extremeBarrier f X` along iterates. -/
theorem extremeBarrier_succ_le (h : IsCoveringSeq f X x H) (k : ℕ) :
    extremeBarrier f X (x (k + 1)) ≤ extremeBarrier f X (x k) :=
  h.2.2.2.2.1 k

/-- `extremeBarrier f X` is antitone along the iterate sequence `x`. -/
theorem extremeBarrier_antitone (h : IsCoveringSeq f X x H) :
    Antitone (fun k ↦ extremeBarrier f X (x k)) :=
  antitone_nat_of_succ_le h.extremeBarrier_succ_le

/-- Every iterate `x k` minimizes `extremeBarrier f X` over `H k`. -/
theorem extremeBarrier_le_of_mem_history (h : IsCoveringSeq f X x H) {k : ℕ} {y : E}
    (hy : y ∈ H k) : extremeBarrier f X (x k) ≤ extremeBarrier f X y :=
  h.2.2.2.2.2 k y hy

/-- The infimum `⨅ k, extremeBarrier f X (x k)` bounds `extremeBarrier f X y` from below at every
point `y ∈ ⋃ k, H k`. -/
theorem iInf_extremeBarrier_le_of_mem_iUnion_history (h : IsCoveringSeq f X x H) {y : E}
    (hy : y ∈ ⋃ k : ℕ, H k) :
    ⨅ k : ℕ, extremeBarrier f X (x k) ≤ extremeBarrier f X y := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hy
  exact (iInf_le (fun i : ℕ ↦ extremeBarrier f X (x i)) k).trans
    (h.extremeBarrier_le_of_mem_history hk)

/-- If `f (x 0) ≠ ⊤`, then every iterate `x k` remains feasible in `X`. -/
theorem mem_of_ne_top (h : IsCoveringSeq f X x H) (htop : f (x 0) ≠ ⊤) (k : ℕ) : x k ∈ X := by
  by_contra hnot
  have hle : extremeBarrier f X (x k) ≤ extremeBarrier f X (x 0) :=
    h.extremeBarrier_antitone (Nat.zero_le k)
  rw [extremeBarrier_of_notMem hnot, extremeBarrier_of_mem h.mem_zero] at hle
  exact htop (top_le_iff.mp hle)

/-- If `f (x 0) ≠ ⊤`, then every cluster point of `x` belongs to `closure X`. -/
theorem clusterSet_subset_closure (h : IsCoveringSeq f X x H) (htop : f (x 0) ≠ ⊤) :
    clusterSet x ⊆ closure X :=
  clusterSet_subset_of_eventually_mem isClosed_closure
    (Eventually.of_forall fun k ↦ subset_closure (h.mem_of_ne_top htop k))

/-- At any cluster point `xStar ∈ clusterSet x`, the monotone limit
`⨅ k, extremeBarrier f X (x k)` belongs to `seqAccumPoints (extremeBarrier f X) xStar`. -/
theorem iInf_extremeBarrier_mem_seqAccumPoints (h : IsCoveringSeq f X x H) {xStar : E}
    (hxStar : xStar ∈ clusterSet x) :
    (⨅ k : ℕ, extremeBarrier f X (x k)) ∈ seqAccumPoints (extremeBarrier f X) xStar := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := (mem_clusterSet_iff.mp hxStar).tendsto_subseq
  have hlim : Tendsto (fun k : ℕ ↦ extremeBarrier f X (x k)) atTop
      (𝓝 (⨅ k : ℕ, extremeBarrier f X (x k))) :=
    tendsto_atTop_iInf h.extremeBarrier_antitone
  exact mem_seqAccumPoints_of_tendsto hφ_lim (hlim.comp hφ_mono.tendsto_atTop)

end IsCoveringSeq

/-- Two-phase covering direct search execution predicate on `(x, H, TC, TA)` for minimizing
`f : E → EReal` over `X : Set E`:
1. `x 0 ∈ X` and `H 0 = {x 0}`;
2. each covering trial set `TC k` is a nonempty subset of
   `(x k + ·) '' coveringOperator (x k) (H k)`;
3. a covering minimizer `tC ∈ TC k` is compared against `x k`: if it strictly improves
   `extremeBarrier f X`, then `x (k + 1) = tC` and `TA k = ∅`; otherwise a core trial set `TA k`
   is evaluated (`TA k = ∅ → x (k + 1) = x k`, and if nonempty, an attained minimizer `tA ∈ TA k`
   yields `x (k + 1) = tA` on strict improvement or `x k` otherwise);
4. `H (k + 1) = H k ∪ TC k ∪ TA k`. -/
@[expose]
def IsCoveringAlgorithmRun {E : Type*} [SeminormedAddCommGroup E] (f : E → EReal) (X : Set E)
    (x : ℕ → E) (H TC TA : ℕ → Set E) : Prop :=
  x 0 ∈ X ∧
  H 0 = {x 0} ∧
  (∀ k : ℕ, (TC k).Nonempty ∧ TC k ⊆ (fun d ↦ x k + d) '' coveringOperator (x k) (H k)) ∧
  (∀ k : ℕ, ∃ tC ∈ TC k, IsMinOn (extremeBarrier f X) (TC k) tC ∧
    ((extremeBarrier f X tC < extremeBarrier f X (x k) ∧ x (k + 1) = tC ∧ TA k = ∅) ∨
     (extremeBarrier f X (x k) ≤ extremeBarrier f X tC ∧
       ((TA k).Nonempty → ∃ tA ∈ TA k, IsMinOn (extremeBarrier f X) (TA k) tA ∧
         ((extremeBarrier f X tA < extremeBarrier f X (x k) ∧ x (k + 1) = tA) ∨
          (extremeBarrier f X (x k) ≤ extremeBarrier f X tA ∧ x (k + 1) = x k))) ∧
       (TA k = ∅ → x (k + 1) = x k)))) ∧
  (∀ k : ℕ, H (k + 1) = H k ∪ TC k ∪ TA k)

/-- Definitional equality unfolding `PaperLib.Optimization.IsCoveringAlgorithmRun`. -/
theorem isCoveringAlgorithmRun_def {E : Type*} [SeminormedAddCommGroup E] (f : E → EReal)
    (X : Set E) (x : ℕ → E) (H TC TA : ℕ → Set E) :
    IsCoveringAlgorithmRun f X x H TC TA =
      (x 0 ∈ X ∧
      H 0 = {x 0} ∧
      (∀ k : ℕ, (TC k).Nonempty ∧ TC k ⊆ (fun d ↦ x k + d) '' coveringOperator (x k) (H k)) ∧
      (∀ k : ℕ, ∃ tC ∈ TC k, IsMinOn (extremeBarrier f X) (TC k) tC ∧
        ((extremeBarrier f X tC < extremeBarrier f X (x k) ∧ x (k + 1) = tC ∧ TA k = ∅) ∨
         (extremeBarrier f X (x k) ≤ extremeBarrier f X tC ∧
           ((TA k).Nonempty → ∃ tA ∈ TA k, IsMinOn (extremeBarrier f X) (TA k) tA ∧
             ((extremeBarrier f X tA < extremeBarrier f X (x k) ∧ x (k + 1) = tA) ∨
              (extremeBarrier f X (x k) ≤ extremeBarrier f X tA ∧ x (k + 1) = x k))) ∧
           (TA k = ∅ → x (k + 1) = x k)))) ∧
      (∀ k : ℕ, H (k + 1) = H k ∪ TC k ∪ TA k)) :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsCoveringAlgorithmRun`. -/
theorem isCoveringAlgorithmRun_iff {E : Type*} [SeminormedAddCommGroup E] {f : E → EReal}
    {X : Set E} {x : ℕ → E} {H TC TA : ℕ → Set E} :
    IsCoveringAlgorithmRun f X x H TC TA ↔
      x 0 ∈ X ∧
      H 0 = {x 0} ∧
      (∀ k : ℕ, (TC k).Nonempty ∧ TC k ⊆ (fun d ↦ x k + d) '' coveringOperator (x k) (H k)) ∧
      (∀ k : ℕ, ∃ tC ∈ TC k, IsMinOn (extremeBarrier f X) (TC k) tC ∧
        ((extremeBarrier f X tC < extremeBarrier f X (x k) ∧ x (k + 1) = tC ∧ TA k = ∅) ∨
         (extremeBarrier f X (x k) ≤ extremeBarrier f X tC ∧
           ((TA k).Nonempty → ∃ tA ∈ TA k, IsMinOn (extremeBarrier f X) (TA k) tA ∧
             ((extremeBarrier f X tA < extremeBarrier f X (x k) ∧ x (k + 1) = tA) ∨
              (extremeBarrier f X (x k) ≤ extremeBarrier f X tA ∧ x (k + 1) = x k))) ∧
           (TA k = ∅ → x (k + 1) = x k)))) ∧
      (∀ k : ℕ, H (k + 1) = H k ∪ TC k ∪ TA k) :=
  Iff.rfl

namespace IsCoveringAlgorithmRun

variable {E : Type*} [SeminormedAddCommGroup E] {f : E → EReal} {X : Set E}
variable {x : ℕ → E} {H TC TA : ℕ → Set E}

/-- Initial feasibility of a covering algorithm run. -/
theorem mem_zero (h : IsCoveringAlgorithmRun f X x H TC TA) : x 0 ∈ X := h.1

/-- Initial history `H 0 = {x 0}`. -/
theorem history_zero (h : IsCoveringAlgorithmRun f X x H TC TA) : H 0 = {x 0} := h.2.1

/-- Covering trial containment at iteration `k`. -/
theorem covering_subset (h : IsCoveringAlgorithmRun f X x H TC TA) (k : ℕ) :
    (TC k).Nonempty ∧ TC k ⊆ (fun d ↦ x k + d) '' coveringOperator (x k) (H k) :=
  h.2.2.1 k

/-- History update equation `H (k + 1) = H k ∪ TC k ∪ TA k`. -/
theorem history_succ (h : IsCoveringAlgorithmRun f X x H TC TA) (k : ℕ) :
    H (k + 1) = H k ∪ TC k ∪ TA k :=
  h.2.2.2.2 k

/-- Every covering algorithm run satisfies the covering-step sequence invariants `IsCoveringSeq`. -/
theorem isCoveringSeq (h : IsCoveringAlgorithmRun f X x H TC TA) : IsCoveringSeq f X x H := by
  have hx_mem : ∀ k : ℕ, x k ∈ H k := by
    intro k
    induction k with
    | zero =>
      rw [h.history_zero]
      exact mem_singleton _
    | succ k ih =>
      rw [h.history_succ k]
      rcases h.2.2.2.1 k with ⟨tC, htC, _, ⟨_, hsucc, _⟩ | ⟨_, hA_ne, hA_empty⟩⟩
      · rw [hsucc]
        exact subset_union_left (subset_union_right htC)
      · by_cases hne : (TA k).Nonempty
        · rcases hA_ne hne with ⟨tA, htA, _, ⟨_, hsucc⟩ | ⟨_, hsucc⟩⟩
          · rw [hsucc]
            exact subset_union_right htA
          · rw [hsucc]
            exact subset_union_left (subset_union_left ih)
        · rw [hA_empty (Set.not_nonempty_iff_eq_empty.mp hne)]
          exact subset_union_left (subset_union_left ih)
  have hmono_obj : ∀ k : ℕ, extremeBarrier f X (x (k + 1)) ≤ extremeBarrier f X (x k) := by
    intro k
    rcases h.2.2.2.1 k with ⟨tC, _, _, ⟨hlt, hsucc, _⟩ | ⟨_, hA_ne, hA_empty⟩⟩
    · rw [hsucc]
      exact hlt.le
    · by_cases hne : (TA k).Nonempty
      · rcases hA_ne hne with ⟨tA, _, _, ⟨hlt, hsucc⟩ | ⟨_, hsucc⟩⟩
        · rw [hsucc]
          exact hlt.le
        · rw [hsucc]
      · rw [hA_empty (Set.not_nonempty_iff_eq_empty.mp hne)]
  have hmin_H : ∀ k : ℕ, ∀ y ∈ H k, extremeBarrier f X (x k) ≤ extremeBarrier f X y := by
    intro k
    induction k with
    | zero =>
      intro y hy
      rw [h.history_zero, mem_singleton_iff] at hy
      rw [hy]
    | succ k ih =>
      intro y hy
      rw [h.history_succ k] at hy
      rcases hy with (hyH | hyC) | hyA
      · exact (hmono_obj k).trans (ih y hyH)
      · rcases h.2.2.2.1 k with ⟨tC, _, htC_min, ⟨_, hsucc, _⟩ | ⟨hle, _, _⟩⟩
        · rw [hsucc]
          exact htC_min hyC
        · exact (hmono_obj k).trans (hle.trans (htC_min hyC))
      · rcases h.2.2.2.1 k with ⟨_, _, _, ⟨_, _, hTA⟩ | ⟨_, hA_ne, _⟩⟩
        · rw [hTA] at hyA
          exact False.elim hyA
        · rcases hA_ne ⟨y, hyA⟩ with ⟨tA, _, htA_min, ⟨_, hsucc⟩ | ⟨hle, hsucc⟩⟩
          · rw [hsucc]
            exact htA_min hyA
          · rw [hsucc]
            exact hle.trans (htA_min hyA)
  refine ⟨h.mem_zero, hx_mem, fun k ↦ ?_, fun k ↦ ?_, hmono_obj, hmin_H⟩
  · rw [h.history_succ k]
    exact subset_union_left.trans subset_union_left
  · obtain ⟨y, hyC⟩ := (h.covering_subset k).1
    obtain ⟨d, hd, rfl⟩ := (h.covering_subset k).2 hyC
    refine ⟨d, hd, ?_⟩
    rw [h.history_succ k]
    exact subset_union_left (subset_union_right hyC)

/-- Unconditional existence of a finite (singleton-covering) algorithm run starting at any
feasible point `x₀ ∈ X` in any proper seminormed additive group. -/
theorem exists_singleton_of_properSpace [ProperSpace E] (f : E → EReal) (X : Set E) {x₀ : E}
    (hx₀ : x₀ ∈ X) :
    ∃ x H TC TA,
      IsCoveringAlgorithmRun f X x H TC TA ∧
      x 0 = x₀ ∧
      (∀ k : ℕ, (TC k).Finite ∧ TA k = ∅) := by
  let step : E × Set E → E × Set E := fun p ↦
    let d := Classical.choose (coveringOperator_nonempty_of_properSpace p.1 p.2)
    let y := p.1 + d
    let x' := if extremeBarrier f X y < extremeBarrier f X p.1 then y else p.1
    (x', p.2 ∪ {y} ∪ ∅)
  let seq : ℕ → E × Set E := fun k ↦ Nat.iterate step k (x₀, {x₀})
  let x : ℕ → E := fun k ↦ (seq k).1
  let H : ℕ → Set E := fun k ↦ (seq k).2
  let d : ℕ → E := fun k ↦
    Classical.choose (coveringOperator_nonempty_of_properSpace (x k) (H k))
  let TC : ℕ → Set E := fun k ↦ {x k + d k}
  let TA : ℕ → Set E := fun _ ↦ ∅
  refine ⟨x, H, TC, TA, ?_, rfl, fun k ↦ ⟨Set.finite_singleton _, rfl⟩⟩
  refine ⟨hx₀, rfl, fun k ↦ ⟨Set.singleton_nonempty _, ?_⟩, fun k ↦ ?_, fun k ↦ ?_⟩
  · refine Set.singleton_subset_iff.mpr ⟨d k, ?_, rfl⟩
    exact Classical.choose_spec (coveringOperator_nonempty_of_properSpace (x k) (H k))
  · refine ⟨x k + d k, mem_singleton _, fun _ hy ↦ ?_, ?_⟩
    · change extremeBarrier f X (x k + d k) ≤ extremeBarrier f X _
      rw [mem_singleton_iff.mp hy]
    have hsucc : x (k + 1) =
        if extremeBarrier f X (x k + d k) < extremeBarrier f X (x k) then
          x k + d k
        else x k := by
      simp [x, H, d, seq, step, Function.iterate_succ_apply']
    by_cases hlt : extremeBarrier f X (x k + d k) < extremeBarrier f X (x k)
    · left
      have hsucc' : x (k + 1) = x k + d k := by
        rw [hsucc]; split_ifs; rfl
      exact ⟨hlt, hsucc', rfl⟩
    · right
      have hle : extremeBarrier f X (x k) ≤ extremeBarrier f X (x k + d k) := not_lt.mp hlt
      have hsucc' : x (k + 1) = x k := by
        rw [hsucc]; split_ifs; rfl
      exact ⟨hle, fun hne ↦ False.elim (hne.ne_empty rfl), fun _ ↦ hsucc'⟩
  · dsimp only [H, TC, TA, d]
    rw [show seq (k + 1) = step (seq k) by exact Function.iterate_succ_apply' step k (x₀, {x₀})]

end IsCoveringAlgorithmRun

end CoveringTrace

/-! ### History density and global-to-local convergence -/

section Convergence

variable {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]

/-- **History density theorem**: for any `IsCoveringSeq` in a proper seminormed additive group and
any cluster point `xStar ∈ clusterSet x`, the union `⋃ k, H k` of all evaluated history points is
dense in the open unit ball `Metric.ball xStar 1`. -/
theorem ball_subset_closure_iUnion_history_of_isCoveringSeq {f : E → EReal} {X : Set E}
    {x : ℕ → E} {H : ℕ → Set E} (hcov : IsCoveringSeq f X x H) {xStar : E}
    (hxStar : xStar ∈ clusterSet x) :
    Metric.ball xStar 1 ⊆ closure (⋃ k : ℕ, H k) := by
  intro z hz_ball
  by_contra hnot
  have hz_not_mem : z ∉ closure (⋃ k : ℕ, H k) := hnot
  rw [Metric.mem_closure_iff] at hz_not_mem
  push Not at hz_not_mem
  obtain ⟨ε, hε_pos, hε_dist⟩ := hz_not_mem
  have hinfDist_ge : ∀ k : ℕ, ε ≤ Metric.infDist z (H k) := fun k ↦
    (Metric.le_infDist ⟨x k, hcov.mem_history k⟩).mpr fun h hh ↦
      hε_dist h (mem_iUnion.mpr ⟨k, hh⟩)
  let d : ℕ → E := fun k ↦ Classical.choose (hcov.exists_covering_mem_history k)
  have hd_cov : ∀ k : ℕ, d k ∈ coveringOperator (x k) (H k) :=
    fun k ↦ (Classical.choose_spec (hcov.exists_covering_mem_history k)).1
  have hy_mem : ∀ k : ℕ, x k + d k ∈ H (k + 1) :=
    fun k ↦ (Classical.choose_spec (hcov.exists_covering_mem_history k)).2
  let y : ℕ → E := fun k ↦ x k + d k
  have hz_lt : dist z xStar < 1 := Metric.mem_ball.mp hz_ball
  let δ : ℝ := 1 - dist z xStar
  have hδ_pos : 0 < δ := sub_pos.mpr hz_lt
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := (mem_clusterSet_iff.mp hxStar).tendsto_subseq
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hφ_lim (Metric.ball_mem_nhds xStar hδ_pos))
  let ψ : ℕ → ℕ := fun m ↦ φ (m + M)
  have hψ_mono : StrictMono ψ := fun a b hab ↦ hφ_mono (Nat.add_lt_add_right hab M)
  have hy_ball : ∀ m : ℕ, y (ψ m) ∈ Metric.closedBall xStar 2 := by
    intro m
    have hx_dist : dist (x (ψ m)) xStar < δ := Metric.mem_ball.mp (hM (m + M) (Nat.le_add_left M m))
    have hd_norm : ‖d (ψ m)‖ ≤ 1 :=
      _root_.mem_closedBall_zero_iff.mp (coveringOperator_subset_closedBall _ _ (hd_cov (ψ m)))
    have hy_step : dist (y (ψ m)) (x (ψ m)) ≤ 1 := by
      simpa [y, dist_eq_norm] using hd_norm
    have htri : dist (y (ψ m)) xStar ≤ dist (y (ψ m)) (x (ψ m)) + dist (x (ψ m)) xStar :=
      dist_triangle _ _ _
    have hδ_le : δ ≤ 1 := sub_le_self 1 dist_nonneg
    exact Metric.mem_closedBall.mpr (by linarith)
  have hz_closed : ∀ m : ℕ, z ∈ Metric.closedBall (x (ψ m)) 1 := by
    intro m
    have hx_dist : dist xStar (x (ψ m)) < δ := by
      rw [dist_comm]
      exact Metric.mem_ball.mp (hM (m + M) (Nat.le_add_left M m))
    have htri : dist z (x (ψ m)) ≤ dist z xStar + dist xStar (x (ψ m)) := dist_triangle _ _ _
    exact Metric.mem_closedBall.mpr (by dsimp [δ] at hx_dist; linarith)
  have hy_sep : ∀ j m : ℕ, j < m → ε ≤ dist (y (ψ m)) (y (ψ j)) := by
    intro j m hjm
    have hle1 : ε ≤ Metric.infDist z (H (ψ m)) := hinfDist_ge (ψ m)
    have hle2 : Metric.infDist z (H (ψ m)) ≤ Metric.infDist (y (ψ m)) (H (ψ m)) :=
      infDist_le_infDist_add_of_mem_coveringOperator ⟨x (ψ m), hcov.mem_history (ψ m)⟩
        (hz_closed m) (hd_cov (ψ m))
    have hmem_prev : y (ψ j) ∈ H (ψ m) :=
      hcov.history_mono (Nat.succ_le_of_lt (hψ_mono hjm)) (hy_mem (ψ j))
    exact hle1.trans (hle2.trans (Metric.infDist_le_dist_of_mem hmem_prev))
  obtain ⟨yInf, hyInf⟩ := clusterSet_nonempty_of_isCompact (isCompact_closedBall xStar 2)
    (Eventually.of_forall hy_ball)
  obtain ⟨θ, hθ_mono, hθ_lim⟩ := (mem_clusterSet_iff.mp hyInf).tendsto_subseq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hθ_lim.cauchySeq ε hε_pos
  have hlt : dist (y (ψ (θ (N + 1)))) (y (ψ (θ N))) < ε :=
    hN (N + 1) (Nat.le_add_right N 1) N le_rfl
  have hge : ε ≤ dist (y (ψ (θ (N + 1)))) (y (ψ (θ N))) :=
    hy_sep (θ N) (θ (N + 1)) (hθ_mono (Nat.lt_succ_self N))
  exact absurd hlt hge.not_gt

/-- Pointwise form of `ball_subset_closure_iUnion_history_of_isCoveringSeq`. -/
theorem mem_closure_iUnion_history_of_mem_ball {f : E → EReal} {X : Set E} {x : ℕ → E}
    {H : ℕ → Set E} (hcov : IsCoveringSeq f X x H) {xStar z : E}
    (hxStar : xStar ∈ clusterSet x) (hz : z ∈ Metric.ball xStar 1) :
    z ∈ closure (⋃ k : ℕ, H k) :=
  ball_subset_closure_iUnion_history_of_isCoveringSeq hcov hxStar hz

namespace IsCoveringSeq

omit [ProperSpace E] in
/-- If `f (x 0) ≠ ⊤` and every real sublevel set `{y ∈ X | f y ≤ (α : EReal)}` is bounded, then
the iterate sequence `x` is bounded. -/
theorem isBounded_range_of_isBounded_sublevel {f : E → EReal} {X : Set E} {x : ℕ → E}
    {H : ℕ → Set E} (hcov : IsCoveringSeq f X x H) (htop : f (x 0) ≠ ⊤)
    (hbdd : ∀ α : ℝ, Bornology.IsBounded {y ∈ X | f y ≤ (α : EReal)}) :
    Bornology.IsBounded (Set.range x) := by
  let α : ℝ := (f (x 0)).toReal
  have h0_le : f (x 0) ≤ (α : EReal) := by
    cases h0 : f (x 0) with
    | bot => exact bot_le
    | top => exact absurd h0 htop
    | coe r =>
      have hr : α = r := by dsimp [α]; rw [h0, EReal.toReal_coe]
      rw [hr]
  refine (hbdd α).subset ?_
  rintro _ ⟨k, rfl⟩
  have hkx : x k ∈ X := hcov.mem_of_ne_top htop k
  have hle : f (x k) ≤ (α : EReal) := by
    have hbar : extremeBarrier f X (x k) ≤ extremeBarrier f X (x 0) :=
      hcov.extremeBarrier_antitone (Nat.zero_le k)
    rw [extremeBarrier_of_mem hkx, extremeBarrier_of_mem hcov.mem_zero] at hbar
    exact hbar.trans h0_le
  exact ⟨hkx, hle⟩

/-- If `f (x 0) ≠ ⊤` and all real sublevel sets are bounded, then `clusterSet x` is nonempty. -/
theorem clusterSet_nonempty_of_isBounded_sublevel {f : E → EReal} {X : Set E} {x : ℕ → E}
    {H : ℕ → Set E} (hcov : IsCoveringSeq f X x H) (htop : f (x 0) ≠ ⊤)
    (hbdd : ∀ α : ℝ, Bornology.IsBounded {y ∈ X | f y ≤ (α : EReal)}) :
    (clusterSet x).Nonempty := by
  obtain ⟨C, hC⟩ := (hcov.isBounded_range_of_isBounded_sublevel htop hbdd).subset_closedBall (x 0)
  exact clusterSet_nonempty_of_isCompact (isCompact_closedBall (x 0) C)
    (Eventually.of_forall fun k ↦ hC (mem_range_self k))

/-- If `f (x 0) ≠ ⊤` and all real sublevel sets are bounded, then `clusterSet x` is compact. -/
theorem isCompact_clusterSet_of_isBounded_sublevel {f : E → EReal} {X : Set E} {x : ℕ → E}
    {H : ℕ → Set E} (hcov : IsCoveringSeq f X x H) (htop : f (x 0) ≠ ⊤)
    (hbdd : ∀ α : ℝ, Bornology.IsBounded {y ∈ X | f y ≤ (α : EReal)}) :
    IsCompact (clusterSet x) := by
  obtain ⟨C, hC⟩ := (hcov.isBounded_range_of_isBounded_sublevel htop hbdd).subset_closedBall (x 0)
  exact (isCompact_closedBall (x 0) C).of_isClosed_subset (isClosed_clusterSet x)
    (clusterSet_subset_of_eventually_mem Metric.isClosed_closedBall
      (Eventually.of_forall fun k ↦ hC (mem_range_self k)))

/-- Under an ample continuity partition `(X_i)_{i : ι}` of `X`, at every cluster point
`xStar ∈ clusterSet x` the monotone limit `⨅ k, extremeBarrier f X (x k)` coincides with both
`sInf (extremeBarrier f X '' Metric.ball xStar 1)` and
`sInf (seqAccumPoints (extremeBarrier f X) xStar)`. -/
theorem iInf_extremeBarrier_eq_sInf_ball {ι : Type*} {f : E → EReal} {X : Set E}
    {x : ℕ → E} {H : ℕ → Set E} (hcov : IsCoveringSeq f X x H) (X_i : ι → Set E)
    (hpart : (⋃ i : ι, X_i i) = X) (hample : ∀ i : ι, IsAmple (X_i i))
    (hcont : ∀ i : ι, IsContinuitySetOn f (X_i i)) {xStar : E} (hxStar : xStar ∈ clusterSet x) :
    (⨅ k : ℕ, extremeBarrier f X (x k)) = sInf (extremeBarrier f X '' Metric.ball xStar 1) ∧
    (⨅ k : ℕ, extremeBarrier f X (x k)) = sInf (seqAccumPoints (extremeBarrier f X) xStar) := by
  let L : EReal := ⨅ k : ℕ, extremeBarrier f X (x k)
  have hL_le_ball : L ≤ sInf (extremeBarrier f X '' Metric.ball xStar 1) := by
    refine le_sInf ?_
    rintro _ ⟨u, hu_ball, rfl⟩
    by_cases huX : u ∈ X
    · rw [extremeBarrier_of_mem huX]
      have hu_union : u ∈ ⋃ i : ι, X_i i := hpart.symm ▸ huX
      obtain ⟨i, hui⟩ := mem_iUnion.mp hu_union
      have hXi_sub : X_i i ⊆ X := hpart ▸ subset_iUnion X_i i
      have hu_cl : u ∈ closure (X_i i ∩ ⋃ k : ℕ, H k) := by
        rw [mem_closure_iff]
        intro V hV huV
        have hV_ball : IsOpen (V ∩ Metric.ball xStar 1) := hV.inter Metric.isOpen_ball
        have hu_int : u ∈ closure (interior (X_i i)) := (hample i).subset_closure_interior hui
        obtain ⟨w, ⟨hwV, hw_ball⟩, hw_int⟩ :=
          mem_closure_iff.mp hu_int (V ∩ Metric.ball xStar 1) hV_ball ⟨huV, hu_ball⟩
        have hw_cl : w ∈ closure (⋃ k : ℕ, H k) :=
          mem_closure_iUnion_history_of_mem_ball hcov hxStar hw_ball
        have hW_open : IsOpen (V ∩ Metric.ball xStar 1 ∩ interior (X_i i)) :=
          (hV.inter Metric.isOpen_ball).inter isOpen_interior
        obtain ⟨y, ⟨⟨hyV, _⟩, hy_int⟩, hy_H⟩ :=
          mem_closure_iff.mp hw_cl _ hW_open ⟨⟨hwV, hw_ball⟩, hw_int⟩
        exact ⟨y, hyV, interior_subset hy_int, hy_H⟩
      have htend_within : Tendsto f (𝓝[X_i i ∩ ⋃ k : ℕ, H k] u) (𝓝 (f u)) :=
        ((hcont i).tendstoWithinAt hui).mono_left (nhdsWithin_mono u inter_subset_left)
      have hne_bot : (𝓝[X_i i ∩ ⋃ k : ℕ, H k] u).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hu_cl
      have hev_Ici : ∀ᶠ y in 𝓝[X_i i ∩ ⋃ k : ℕ, H k] u, f y ∈ Set.Ici L := by
        refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
        have hle := hcov.iInf_extremeBarrier_le_of_mem_iUnion_history hy.2
        rwa [extremeBarrier_of_mem (hXi_sub hy.1)] at hle
      exact @isClosed_Ici EReal _ _ _ L |>.mem_of_tendsto htend_within hev_Ici
    · rw [extremeBarrier_of_notMem huX]
      exact le_top
  have hball_le_acc :
      sInf (extremeBarrier f X '' Metric.ball xStar 1) ≤
        sInf (seqAccumPoints (extremeBarrier f X) xStar) :=
    sInf_image_nhds_le_sInf_seqAccumPoints (extremeBarrier f X)
      (Metric.ball_mem_nhds xStar zero_lt_one)
  have hacc_le_L : sInf (seqAccumPoints (extremeBarrier f X) xStar) ≤ L :=
    sInf_le (hcov.iInf_extremeBarrier_mem_seqAccumPoints hxStar)
  exact ⟨le_antisymm hL_le_ball (hball_le_acc.trans hacc_le_L),
    le_antisymm (hL_le_ball.trans hball_le_acc) hacc_le_L⟩

end IsCoveringSeq

/-- **Generalized local optimality at cluster points**: if `X` admits a partition `(X_i)_{i : ι}`
into ample continuity sets of `f`, then every cluster point `xStar ∈ clusterSet x` of an
`IsCoveringSeq` is a generalized local minimizer of `f` on `X`. -/
theorem isGeneralizedLocalMinOn_of_mem_clusterSet_isCoveringSeq {ι : Type*} {f : E → EReal}
    {X : Set E} {x : ℕ → E} {H : ℕ → Set E} (hcov : IsCoveringSeq f X x H) (X_i : ι → Set E)
    (hpart : (⋃ i : ι, X_i i) = X) (hample : ∀ i : ι, IsAmple (X_i i))
    (hcont : ∀ i : ι, IsContinuitySetOn f (X_i i)) {xStar : E} (hxStar : xStar ∈ clusterSet x) :
    IsGeneralizedLocalMinOn f X xStar := by
  have hx0_union : x 0 ∈ ⋃ i : ι, X_i i := hpart.symm ▸ hcov.mem_zero
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hx0_union
  have htop : f (x 0) ≠ ⊤ := (hcont i₀).ne_top hi₀
  have hxStar_cl : xStar ∈ closure X := hcov.clusterSet_subset_closure htop hxStar
  obtain ⟨hEq_ball, hEq_acc⟩ :=
    hcov.iInf_extremeBarrier_eq_sInf_ball X_i hpart hample hcont hxStar
  refine (isGeneralizedLocalMinOn_iff).mpr
    ⟨hxStar_cl, Metric.ball xStar 1, Metric.ball_mem_nhds xStar zero_lt_one, ?_⟩
  exact hEq_ball.symm.trans hEq_acc

/-- **Local optimality under lower semicontinuity**: under the partition hypotheses of
`isGeneralizedLocalMinOn_of_mem_clusterSet_isCoveringSeq`, any feasible cluster point `xStar ∈ X`
at which `f` is lower semicontinuous is a classical local minimizer of `f` on `X`. -/
theorem isLocalMinOn_of_mem_clusterSet_isCoveringSeq {ι : Type*} {f : E → EReal} {X : Set E}
    {x : ℕ → E} {H : ℕ → Set E} (hcov : IsCoveringSeq f X x H) (X_i : ι → Set E)
    (hpart : (⋃ i : ι, X_i i) = X) (hample : ∀ i : ι, IsAmple (X_i i))
    (hcont : ∀ i : ι, IsContinuitySetOn f (X_i i)) {xStar : E} (hxStar : xStar ∈ clusterSet x)
    (hxStar_X : xStar ∈ X) (hlsc : LowerSemicontinuousAt f xStar) :
    IsLocalMinOn f X xStar :=
  (isGeneralizedLocalMinOn_of_mem_clusterSet_isCoveringSeq hcov X_i hpart hample hcont hxStar)
    |>.isLocalMinOn_of_lowerSemicontinuousAt hxStar_X hlsc

/-- **Covering direct search global-to-local convergence theorem**: for any `IsCoveringSeq` in a
proper seminormed additive group, if `X` is partitioned into ample continuity sets `(X_i)_{i : ι}`
of `f` and all real sublevel sets `{y ∈ X | f y ≤ (α : EReal)}` are bounded, then:
1. `clusterSet x` is nonempty and compact;
2. every `xStar ∈ clusterSet x` is a generalized local minimizer of `f` on `X`;
3. every feasible `xStar ∈ clusterSet x ∩ X` at which `f` is lower semicontinuous is a classical
   local minimizer of `f` on `X`. -/
theorem coveringDirectSearch_convergence {ι : Type*} {f : E → EReal} {X : Set E} {x : ℕ → E}
    {H : ℕ → Set E} (hcov : IsCoveringSeq f X x H) (X_i : ι → Set E)
    (hpart : (⋃ i : ι, X_i i) = X) (hample : ∀ i : ι, IsAmple (X_i i))
    (hcont : ∀ i : ι, IsContinuitySetOn f (X_i i))
    (hbdd : ∀ α : ℝ, Bornology.IsBounded {y ∈ X | f y ≤ (α : EReal)}) :
    (clusterSet x).Nonempty ∧
    IsCompact (clusterSet x) ∧
    (∀ xStar ∈ clusterSet x, IsGeneralizedLocalMinOn f X xStar) ∧
    (∀ xStar ∈ clusterSet x, xStar ∈ X → LowerSemicontinuousAt f xStar →
      IsLocalMinOn f X xStar) := by
  have hx0_union : x 0 ∈ ⋃ i : ι, X_i i := hpart.symm ▸ hcov.mem_zero
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hx0_union
  have htop : f (x 0) ≠ ⊤ := (hcont i₀).ne_top hi₀
  refine ⟨hcov.clusterSet_nonempty_of_isBounded_sublevel htop hbdd,
    hcov.isCompact_clusterSet_of_isBounded_sublevel htop hbdd,
    fun xStar hxStar ↦
      isGeneralizedLocalMinOn_of_mem_clusterSet_isCoveringSeq hcov X_i hpart hample hcont hxStar,
    fun xStar hxStar hxStar_X hlsc ↦
      isLocalMinOn_of_mem_clusterSet_isCoveringSeq hcov X_i hpart hample hcont hxStar
        hxStar_X hlsc⟩

/-- Algorithmic form of `coveringDirectSearch_convergence` for `IsCoveringAlgorithmRun`. -/
theorem IsCoveringAlgorithmRun.convergence {ι : Type*} {f : E → EReal} {X : Set E} {x : ℕ → E}
    {H TC TA : ℕ → Set E} (hrun : IsCoveringAlgorithmRun f X x H TC TA) (X_i : ι → Set E)
    (hpart : (⋃ i : ι, X_i i) = X) (hample : ∀ i : ι, IsAmple (X_i i))
    (hcont : ∀ i : ι, IsContinuitySetOn f (X_i i))
    (hbdd : ∀ α : ℝ, Bornology.IsBounded {y ∈ X | f y ≤ (α : EReal)}) :
    (clusterSet x).Nonempty ∧
    IsCompact (clusterSet x) ∧
    (∀ xStar ∈ clusterSet x, IsGeneralizedLocalMinOn f X xStar) ∧
    (∀ xStar ∈ clusterSet x, xStar ∈ X → LowerSemicontinuousAt f xStar →
      IsLocalMinOn f X xStar) :=
  coveringDirectSearch_convergence hrun.isCoveringSeq X_i hpart hample hcont hbdd

/-- Finite-dimensional real normed space specialization of `IsCoveringAlgorithmRun.convergence`. -/
theorem IsCoveringAlgorithmRun.convergence_finiteDimensional {E' ι : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {f : E' → EReal} {X : Set E'} {x : ℕ → E'} {H TC TA : ℕ → Set E'}
    (hrun : IsCoveringAlgorithmRun f X x H TC TA) (X_i : ι → Set E')
    (hpart : (⋃ i : ι, X_i i) = X) (hample : ∀ i : ι, IsAmple (X_i i))
    (hcont : ∀ i : ι, IsContinuitySetOn f (X_i i))
    (hbdd : ∀ α : ℝ, Bornology.IsBounded {y ∈ X | f y ≤ (α : EReal)}) :
    (clusterSet x).Nonempty ∧
    IsCompact (clusterSet x) ∧
    (∀ xStar ∈ clusterSet x, IsGeneralizedLocalMinOn f X xStar) ∧
    (∀ xStar ∈ clusterSet x, xStar ∈ X → LowerSemicontinuousAt f xStar →
      IsLocalMinOn f X xStar) :=
  hrun.convergence X_i hpart hample hcont hbdd

end Convergence

/-! ### Concrete `ℝ` witnesses and sharpness counterexamples -/

section Witnesses

/-- Every point of `coveringOperator x H` on `ℝ` for a nonempty finite rational history `H ⊆ ℚ`
and rational center `x ∈ ℚ` lies in `{-1, 1}` or shifts `x` to a midpoint of two history points;
in particular, `coveringOperator x H` is finite and every `x + d` is rational. -/
private lemma coveringOperator_subset_rat_of_finite {x : ℝ} (hx : x ∈ Set.range ((↑) : ℚ → ℝ))
    {H : Set ℝ} (hH_fin : H.Finite) (hH_ne : H.Nonempty)
    (hH_rat : ∀ h ∈ H, h ∈ Set.range ((↑) : ℚ → ℝ)) :
    (coveringOperator x H).Finite ∧
      ∀ d ∈ coveringOperator x H, x + d ∈ Set.range ((↑) : ℚ → ℝ) := by
  have hsub : coveringOperator x H ⊆
      ({-1, 1} : Set ℝ) ∪ {d : ℝ | ∃ h₁ ∈ H, ∃ h₂ ∈ H, d = (h₁ + h₂) / 2 - x} := by
    intro d hd
    have hd_ball : ‖d‖ ≤ 1 :=
      _root_.mem_closedBall_zero_iff.mp (coveringOperator_subset_closedBall x H hd)
    rw [Real.norm_eq_abs, abs_le] at hd_ball
    by_cases h1 : d = -1
    · left; exact Or.inl h1
    by_cases h2 : d = 1
    · left; exact Or.inr h2
    right
    have hd_gt : -1 < d := lt_of_le_of_ne hd_ball.1 (Ne.symm h1)
    have hd_lt : d < 1 := lt_of_le_of_ne hd_ball.2 h2
    let y : ℝ := x + d
    let r : ℝ := Metric.infDist y H
    obtain ⟨h₀, hh₀_mem, hh₀_dist⟩ :=
      hH_fin.isCompact.exists_isMinOn hH_ne (continuous_id.dist continuous_const).continuousOn
    have hr_eq : r = dist y h₀ := by
      refine le_antisymm (Metric.infDist_le_dist_of_mem hh₀_mem)
        ((Metric.le_infDist hH_ne).mpr fun h hh ↦ ?_)
      simpa [dist_comm] using hh₀_dist hh
    have hr_nonneg : 0 ≤ r := Metric.infDist_nonneg
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
    · refine ⟨h₀, hh₀_mem, h₀, hh₀_mem, ?_⟩
      have hy_eq : y = h₀ := dist_eq_zero.mp (hr_eq.symm.trans hr0.symm)
      dsimp [y] at hy_eq
      linarith
    · have hright : y + r ∈ H := by
        by_contra hnot
        let Hgt : Set ℝ := H ∩ Set.Ioi y
        by_cases hHgt : Hgt.Nonempty
        · have hHgt_fin : Hgt.Finite := hH_fin.subset inter_subset_left
          obtain ⟨m_pt, hm_mem, hm_min⟩ :=
            hHgt_fin.isCompact.exists_isMinOn hHgt
              (continuous_id.sub (continuous_const : Continuous fun _ : ℝ ↦ y)).continuousOn
          have hm_gt : r < m_pt - y := by
            have hmemH : m_pt ∈ H := hm_mem.1
            have hy_lt_m : y < m_pt := hm_mem.2
            have hge : r ≤ dist y m_pt := Metric.infDist_le_dist_of_mem hmemH
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt_m), neg_sub] at hge
            refine lt_of_le_of_ne hge fun heq ↦ hnot ?_
            have hmp : m_pt = y + r := by linarith
            rwa [← hmp]
          let δ : ℝ := min ((1 - d) / 2) ((m_pt - y - r) / 2)
          have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
          have hdδ_norm : ‖d + δ‖ ≤ 1 := by
            rw [Real.norm_eq_abs, abs_le]
            have hδ_le1 : δ ≤ (1 - d) / 2 := min_le_left _ _
            constructor <;> linarith
          have hinf_gt : r < Metric.infDist (x + (d + δ)) H := by
            have hδ_le2 : δ ≤ (m_pt - y - r) / 2 := min_le_right _ _
            have hbound : min (r + δ) ((m_pt - y + r) / 2) ≤ Metric.infDist (x + (d + δ)) H := by
              refine (Metric.le_infDist hH_ne).mpr fun h hh ↦ ?_
              by_cases hle : h ≤ y
              · have hr_le : r ≤ y - h := by
                  have hdist0 := Metric.infDist_le_dist_of_mem (x := y) hh
                  rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist0
                have hdist : y + δ - h ≤ dist (x + (d + δ)) h := by
                  rw [Real.dist_eq, show x + (d + δ) - h = y + δ - h by dsimp [y]; ring]
                  exact le_abs_self _
                refine (min_le_left _ _).trans ?_
                have : r + δ ≤ y + δ - h := by linarith
                linarith
              · have hy_lt_h : y < h := lt_of_not_ge hle
                have hm_le : m_pt - y ≤ h - y := hm_min ⟨hh, hy_lt_h⟩
                have hdist : h - (y + δ) ≤ dist (x + (d + δ)) h := by
                  rw [Real.dist_eq, abs_sub_comm,
                    show h - (x + (d + δ)) = h - (y + δ) by dsimp [y]; ring]
                  exact le_abs_self _
                refine (min_le_right _ _).trans ?_
                dsimp [y] at hm_le hδ_le2
                linarith
            have hmin_gt : r < min (r + δ) ((m_pt - y + r) / 2) :=
              lt_min (by linarith) (by linarith)
            exact lt_of_lt_of_le hmin_gt hbound
          exact absurd
            (infDist_add_le_of_mem_coveringOperator hH_ne hd hdδ_norm) hinf_gt.not_ge
        · let δ : ℝ := (1 - d) / 2
          have hδ_pos : 0 < δ := by dsimp [δ]; linarith
          have hdδ_norm : ‖d + δ‖ ≤ 1 := by
            rw [Real.norm_eq_abs, abs_le]
            dsimp [δ]
            constructor <;> linarith
          have hinf_gt : r < Metric.infDist (x + (d + δ)) H := by
            have hbound : r + δ ≤ Metric.infDist (x + (d + δ)) H := by
              refine (Metric.le_infDist hH_ne).mpr fun h hh ↦ ?_
              have hle : h ≤ y := by
                by_contra hgt
                exact hHgt ⟨h, hh, lt_of_not_ge hgt⟩
              have hr_le : r ≤ y - h := by
                have hdist0 := Metric.infDist_le_dist_of_mem (x := y) hh
                rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist0
              have hdist : y + δ - h ≤ dist (x + (d + δ)) h := by
                rw [Real.dist_eq, show x + (d + δ) - h = y + δ - h by dsimp [y]; ring]
                exact le_abs_self _
              linarith
            linarith
          exact absurd
            (infDist_add_le_of_mem_coveringOperator hH_ne hd hdδ_norm) hinf_gt.not_ge
      have hleft : y - r ∈ H := by
        by_contra hnot
        let Hlt : Set ℝ := H ∩ Set.Iio y
        by_cases hHlt : Hlt.Nonempty
        · have hHlt_fin : Hlt.Finite := hH_fin.subset inter_subset_left
          obtain ⟨m_pt, hm_mem, hm_min⟩ :=
            hHlt_fin.isCompact.exists_isMinOn hHlt
              ((continuous_const : Continuous fun _ : ℝ ↦ y).sub continuous_id).continuousOn
          have hm_gt : r < y - m_pt := by
            have hmemH : m_pt ∈ H := hm_mem.1
            have hm_lt_y : m_pt < y := hm_mem.2
            have hge : r ≤ dist y m_pt := Metric.infDist_le_dist_of_mem hmemH
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hm_lt_y)] at hge
            refine lt_of_le_of_ne hge fun heq ↦ hnot ?_
            have hmp : m_pt = y - r := by linarith
            rwa [← hmp]
          let δ : ℝ := min ((d + 1) / 2) ((y - m_pt - r) / 2)
          have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
          have hdδ_norm : ‖d - δ‖ ≤ 1 := by
            rw [Real.norm_eq_abs, abs_le]
            have hδ_le1 : δ ≤ (d + 1) / 2 := min_le_left _ _
            constructor <;> linarith
          have hinf_gt : r < Metric.infDist (x + (d - δ)) H := by
            have hδ_le2 : δ ≤ (y - m_pt - r) / 2 := min_le_right _ _
            have hbound : min (r + δ) ((y - m_pt + r) / 2) ≤ Metric.infDist (x + (d - δ)) H := by
              refine (Metric.le_infDist hH_ne).mpr fun h hh ↦ ?_
              by_cases hge : y ≤ h
              · have hr_le : r ≤ h - y := by
                  have hdist0 := Metric.infDist_le_dist_of_mem (x := y) hh
                  rwa [Real.dist_eq, abs_sub_comm,
                    abs_of_nonneg (sub_nonneg.mpr hge)] at hdist0
                have hdist : h - (y - δ) ≤ dist (x + (d - δ)) h := by
                  rw [Real.dist_eq, abs_sub_comm,
                    show h - (x + (d - δ)) = h - (y - δ) by dsimp [y]; ring]
                  exact le_abs_self _
                refine (min_le_left _ _).trans ?_
                linarith
              · have hh_lt_y : h < y := lt_of_not_ge hge
                have hm_le : y - m_pt ≤ y - h := hm_min ⟨hh, hh_lt_y⟩
                have hdist : y - δ - h ≤ dist (x + (d - δ)) h := by
                  rw [Real.dist_eq, show x + (d - δ) - h = y - δ - h by dsimp [y]; ring]
                  exact le_abs_self _
                refine (min_le_right _ _).trans ?_
                dsimp [y] at hm_le hδ_le2
                linarith
            have hmin_gt : r < min (r + δ) ((y - m_pt + r) / 2) :=
              lt_min (by linarith) (by linarith)
            exact lt_of_lt_of_le hmin_gt hbound
          exact absurd
            (infDist_add_le_of_mem_coveringOperator hH_ne hd hdδ_norm) hinf_gt.not_ge
        · let δ : ℝ := (d + 1) / 2
          have hδ_pos : 0 < δ := by dsimp [δ]; linarith
          have hdδ_norm : ‖d - δ‖ ≤ 1 := by
            rw [Real.norm_eq_abs, abs_le]
            dsimp [δ]
            constructor <;> linarith
          have hinf_gt : r < Metric.infDist (x + (d - δ)) H := by
            have hbound : r + δ ≤ Metric.infDist (x + (d - δ)) H := by
              refine (Metric.le_infDist hH_ne).mpr fun h hh ↦ ?_
              have hge : y ≤ h := by
                by_contra hlt
                exact hHlt ⟨h, hh, lt_of_not_ge hlt⟩
              have hr_le : r ≤ h - y := by
                have hdist0 := Metric.infDist_le_dist_of_mem (x := y) hh
                rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)] at hdist0
              have hdist : h - (y - δ) ≤ dist (x + (d - δ)) h := by
                rw [Real.dist_eq, abs_sub_comm,
                  show h - (x + (d - δ)) = h - (y - δ) by dsimp [y]; ring]
                exact le_abs_self _
              linarith
            linarith
          exact absurd
            (infDist_add_le_of_mem_coveringOperator hH_ne hd hdδ_norm) hinf_gt.not_ge
      refine ⟨y - r, hleft, y + r, hright, ?_⟩
      dsimp [y]
      ring
  have hmid_fin : ({d : ℝ | ∃ h₁ ∈ H, ∃ h₂ ∈ H, d = (h₁ + h₂) / 2 - x}).Finite := by
    have heq : {d : ℝ | ∃ h₁ ∈ H, ∃ h₂ ∈ H, d = (h₁ + h₂) / 2 - x} =
        Set.image2 (fun h₁ h₂ ↦ (h₁ + h₂) / 2 - x) H H := by
      ext d
      simp only [mem_ofPred_eq, Set.mem_image2]
      exact ⟨fun ⟨h₁, hh₁, h₂, hh₂, hd⟩ ↦ ⟨h₁, hh₁, h₂, hh₂, hd.symm⟩,
        fun ⟨h₁, hh₁, h₂, hh₂, hd⟩ ↦ ⟨h₁, hh₁, h₂, hh₂, hd.symm⟩⟩
    rw [heq]
    exact Set.Finite.image2 _ hH_fin hH_fin
  have hrhs_fin : (({-1, 1} : Set ℝ) ∪
      {d : ℝ | ∃ h₁ ∈ H, ∃ h₂ ∈ H, d = (h₁ + h₂) / 2 - x}).Finite :=
    ((Set.finite_singleton (1 : ℝ)).insert (-1)).union hmid_fin
  refine ⟨hrhs_fin.subset hsub, fun d hd ↦ ?_⟩
  obtain ⟨qx, rfl⟩ := hx
  rcases hsub hd with (h1 | h2) | ⟨h₁, hh₁, h₂, hh₂, hd_eq⟩
  · have h1' : d = -1 := h1
    refine ⟨qx - 1, ?_⟩
    push_cast
    linarith
  · have h2' : d = 1 := h2
    refine ⟨qx + 1, ?_⟩
    push_cast
    linarith
  · obtain ⟨q₁, rfl⟩ := hH_rat h₁ hh₁
    obtain ⟨q₂, rfl⟩ := hH_rat h₂ hh₂
    refine ⟨(q₁ + q₂) / 2, ?_⟩
    rw [hd_eq]
    push_cast
    ring

/-- Positive concrete `IsCoveringAlgorithmRun` witness on `ℝ`: minimizing `x ↦ Real.toEReal (x ^ 2)`
over `Set.univ` starting from `x 0 = 1` produces a run with `clusterSet x = {0}` whose unique
cluster point `0` is both a generalized local minimizer and a classical local minimizer. -/
private theorem coveringDirectSearch_quadratic_witness :
    let f : ℝ → EReal := fun x ↦ Real.toEReal (x ^ 2)
    ∃ x H TC TA,
      IsCoveringAlgorithmRun f Set.univ x H TC TA ∧
      x 0 = 1 ∧
      clusterSet x = {(0 : ℝ)} ∧
      IsGeneralizedLocalMinOn f Set.univ (0 : ℝ) ∧
      IsLocalMinOn f Set.univ (0 : ℝ) := by
  intro f
  let x : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let stepH : ℕ → Set ℝ := Nat.rec {1} fun k hk ↦
    if k = 0 then {1} ∪ {0} ∪ ∅
    else hk ∪ {0 + Classical.choose (coveringOperator_nonempty_of_properSpace (0 : ℝ) hk)} ∪ ∅
  let TC : ℕ → Set ℝ := fun k ↦
    if k = 0 then {0}
    else {0 + Classical.choose (coveringOperator_nonempty_of_properSpace (0 : ℝ) (stepH k))}
  let TA : ℕ → Set ℝ := fun _ ↦ ∅
  have hx_zero : x 0 = 1 := rfl
  have hx_pos : ∀ {k : ℕ}, k ≠ 0 → x k = 0 := fun hk ↦ by
    dsimp [x]; split_ifs <;> first | rfl | contradiction
  have hTC_zero : TC 0 = {0} := rfl
  have hTC_pos : ∀ {k : ℕ} (hk : k ≠ 0),
      TC k = {0 + Classical.choose (coveringOperator_nonempty_of_properSpace (0 : ℝ) (stepH k))} :=
    fun hk ↦ by dsimp [TC]; split_ifs <;> first | rfl | contradiction
  have hcov_1 : (-1 : ℝ) ∈ coveringOperator (1 : ℝ) ({1} : Set ℝ) := by
    rw [mem_coveringOperator_iff]
    refine ⟨by norm_num, fun _ d' hd' ↦ ?_⟩
    simp only [Metric.infDist_singleton, Real.dist_eq]
    have h1 : 1 + (-1 : ℝ) - 1 = -1 := by ring
    have h2 : 1 + d' - 1 = d' := by ring
    rw [h1, h2, abs_neg, abs_one]
    simpa [Real.norm_eq_abs] using hd'
  have hrun : IsCoveringAlgorithmRun f Set.univ x stepH TC TA := by
    refine ⟨mem_univ _, rfl, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · by_cases hk0 : k = 0
      · subst hk0
        rw [hTC_zero]
        refine ⟨Set.singleton_nonempty _, Set.singleton_subset_iff.mpr ?_⟩
        refine ⟨-1, hcov_1, by norm_num [hx_zero]⟩
      · rw [hTC_pos hk0]
        refine ⟨Set.singleton_nonempty _, Set.singleton_subset_iff.mpr ?_⟩
        rw [hx_pos hk0]
        exact ⟨_, Classical.choose_spec
          (coveringOperator_nonempty_of_properSpace (0 : ℝ) (stepH k)), rfl⟩
    · by_cases hk0 : k = 0
      · subst hk0
        refine ⟨0, by rw [hTC_zero]; exact mem_singleton _, fun y hy ↦ ?_,
          Or.inl ⟨?_, hx_pos (Nat.succ_ne_zero 0), rfl⟩⟩
        · change extremeBarrier f Set.univ 0 ≤ extremeBarrier f Set.univ y
          rw [hTC_zero, mem_singleton_iff] at hy
          rw [hy]
        · rw [extremeBarrier_of_mem (mem_univ _), extremeBarrier_of_mem (mem_univ _), hx_zero]
          dsimp [f]
          rw [EReal.coe_lt_coe_iff]
          norm_num
      · let d0 := Classical.choose (coveringOperator_nonempty_of_properSpace (0 : ℝ) (stepH k))
        refine ⟨0 + d0, by rw [hTC_pos hk0]; exact mem_singleton _, fun y hy ↦ ?_,
          Or.inr ⟨?_, ?_, ?_⟩⟩
        · change extremeBarrier f Set.univ (0 + d0) ≤ extremeBarrier f Set.univ y
          rw [hTC_pos hk0, mem_singleton_iff] at hy
          rw [hy]
        · rw [extremeBarrier_of_mem (mem_univ _), extremeBarrier_of_mem (mem_univ _), hx_pos hk0]
          dsimp [f]
          rw [EReal.coe_le_coe_iff]
          nlinarith [sq_nonneg (0 + d0)]
        · exact fun hne ↦ False.elim (hne.ne_empty rfl)
        · exact fun _ ↦ (hx_pos (Nat.succ_ne_zero k)).trans (hx_pos hk0).symm
    · by_cases hk0 : k = 0
      · subst hk0
        change stepH 1 = stepH 0 ∪ TC 0 ∪ TA 0
        rfl
      · rw [hTC_pos hk0]
        let d0 := Classical.choose (coveringOperator_nonempty_of_properSpace (0 : ℝ) (stepH k))
        change (if k = 0 then {1} ∪ {0} ∪ ∅ else stepH k ∪ {0 + d0} ∪ ∅) =
          stepH k ∪ {0 + d0} ∪ ∅
        split_ifs
        rfl
  have hx_tend : Tendsto x atTop (𝓝 (0 : ℝ)) :=
    tendsto_atTop_of_eventually_const (i₀ := 1) fun _ hk ↦ hx_pos (Nat.ne_of_gt hk)
  have hcl : clusterSet x = {(0 : ℝ)} := clusterSet_eq_singleton_of_tendsto hx_tend
  have hconv := hrun.convergence (fun _ : Unit ↦ Set.univ) (Set.iUnion_const Set.univ)
    (fun _ ↦ isAmple_univ)
    (fun _ ↦ ContinuousOn.isContinuitySetOn_coe (continuous_id.pow 2).continuousOn)
    (fun α ↦ by
      refine (Metric.isBounded_closedBall (x := (0 : ℝ))
        (r := Real.sqrt (max α 0) + 1)).subset ?_
      rintro y ⟨_, hy⟩
      dsimp [f] at hy
      rw [EReal.coe_le_coe_iff] at hy
      have hy_sq : y ^ 2 ≤ max α 0 := le_trans hy (le_max_left _ _)
      have hy_abs : |y| ≤ Real.sqrt (max α 0) := Real.abs_le_sqrt hy_sq
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      linarith)
  have h0_mem : (0 : ℝ) ∈ clusterSet x := by
    rw [hcl]
    exact mem_singleton 0
  have hlsc : LowerSemicontinuousAt f (0 : ℝ) :=
    (continuous_coe_real_ereal.comp (continuous_id.pow 2)).continuousAt.lowerSemicontinuousAt
  exact ⟨x, stepH, TC, TA, hrun, rfl, hcl, hconv.2.2.1 0 h0_mem,
    hconv.2.2.2 0 h0_mem (mem_univ _) hlsc⟩

/-- Sharpness counterexample showing necessity of `IsAmple` in `coveringDirectSearch_convergence`:
on `X = Set.univ = X₀ ∪ X₁` with `X₀ = Set.range (fun n : ℕ ↦ -(1 / (n + √2)))` (not ample) and
`X₁ = X₀ᶜ` (ample), the piecewise continuous objective `f(y) = y` on `X₀` and `y^2 + 1` on `X₁`
has bounded sublevel sets and continuity sets `X₀, X₁`, yet admits a full-`coveringOperator`
`IsCoveringAlgorithmRun` with `clusterSet x = {0}` at which
`¬ IsGeneralizedLocalMinOn f Set.univ 0`. -/
private theorem coveringDirectSearch_nonAmple_sharpness_witness :
    let s : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + Real.sqrt 2))
    let X₀ : Set ℝ := Set.range s
    let X₁ : Set ℝ := X₀ᶜ
    let f : ℝ → EReal := by
      classical exact fun y ↦ if y ∈ X₀ then Real.toEReal y else Real.toEReal (y ^ 2 + 1)
    X₀ ∪ X₁ = Set.univ ∧
    ¬ IsAmple X₀ ∧
    IsAmple X₁ ∧
    IsContinuitySetOn f X₀ ∧
    IsContinuitySetOn f X₁ ∧
    (∀ α : ℝ, Bornology.IsBounded {y : ℝ | y ∈ Set.univ ∧ f y ≤ (α : EReal)}) ∧
    ∃ x H TC TA,
      IsCoveringAlgorithmRun f Set.univ x H TC TA ∧
      (∀ k : ℕ, TC k = (fun d ↦ x k + d) '' coveringOperator (x k) (H k)) ∧
      clusterSet x = {(0 : ℝ)} ∧
      ¬ IsGeneralizedLocalMinOn f Set.univ (0 : ℝ) := by
  intro s X₀ X₁ f
  classical
  have hf_mem : ∀ {y : ℝ}, y ∈ X₀ → f y = Real.toEReal y := fun hy ↦ by
    dsimp [f]; split_ifs; rfl
  have hf_not : ∀ {y : ℝ}, y ∉ X₀ → f y = Real.toEReal (y ^ 2 + 1) := fun hy ↦ by
    dsimp [f]; split_ifs; rfl
  have hs_neg : ∀ n : ℕ, s n < 0 := fun n ↦ by
    dsimp [s]
    have hpos : (0 : ℝ) < (n : ℝ) + Real.sqrt 2 := by positivity
    linarith [one_div_pos.mpr hpos]
  have hs_ge : ∀ n : ℕ, -1 ≤ s n := fun n ↦ by
    dsimp [s]
    have h1 : (1 : ℝ) ≤ (n : ℝ) + Real.sqrt 2 := by
      have hsq : (1 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by positivity)]
        norm_num
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : 1 / ((n : ℝ) + Real.sqrt 2) ≤ 1 := div_le_self zero_le_one h1
    linarith
  have hs_irr : ∀ n : ℕ, s n ∉ Set.range ((↑) : ℚ → ℝ) := by
    intro n ⟨q, hq⟩
    have hne0 : (q : ℝ) ≠ 0 := by
      rw [hq]
      exact (hs_neg n).ne
    have hq0 : q ≠ 0 := fun h ↦ hne0 (by simp [h])
    have hden_pos : (0 : ℝ) < (n : ℝ) + Real.sqrt 2 := by positivity
    have hsq_eq : Real.sqrt 2 = (((-1 / q - (n : ℚ) : ℚ) : ℚ) : ℝ) := by
      have h1 : -(1 / ((n : ℝ) + Real.sqrt 2)) = (q : ℝ) := hq.symm
      have h2 : ((n : ℝ) + Real.sqrt 2) * (q : ℝ) = -1 := by
        field_simp [hden_pos.ne'] at h1
        linarith
      have h3 : (n : ℝ) + Real.sqrt 2 = -1 / (q : ℝ) := (eq_div_iff hne0).mpr h2
      push_cast
      linarith
    exact irrational_sqrt_two ⟨-1 / q - n, hsq_eq.symm⟩
  have hs_tend : Tendsto s atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + Real.sqrt 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + Real.sqrt 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
    simpa [s, neg_zero] using h2.neg
  have hpart : X₀ ∪ X₁ = Set.univ := Set.union_compl_self X₀
  have hnot_ample : ¬ IsAmple X₀ := by
    intro h
    have hint_empty : interior X₀ = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right y hε)
      have hq_ball : (q : ℝ) ∈ Metric.ball y ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq_gt)]
        linarith
      obtain ⟨n, hn⟩ := interior_subset (hball hq_ball)
      exact hs_irr n ⟨q, hn.symm⟩
    have hmem : s 0 ∈ closure (interior X₀) := h (mem_range_self 0)
    rw [hint_empty, closure_empty] at hmem
    exact hmem
  have hIoi_sub : Set.Ioi (0 : ℝ) ⊆ X₁ := by
    intro y hy ⟨n, hn⟩
    have hlt := hs_neg n
    rw [hn] at hlt
    exact absurd (lt_trans hy hlt) (lt_irrefl 0)
  have hample : IsAmple X₁ := by
    rw [isAmple_iff]
    intro y hy
    rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · have hy2 : y / 2 < 0 := by linarith
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hs_tend (Ioi_mem_nhds hy2))
      let bad : Set ℝ := s '' {n : ℕ | n < N}
      have hbad_fin : bad.Finite := (Set.finite_lt_nat N).image s
      have hbad_closed : IsClosed bad := hbad_fin.isClosed
      let U : Set ℝ := Set.Iio (y / 2) \ bad
      have hU_open : IsOpen U := isOpen_Iio.sdiff hbad_closed
      have hyU : y ∈ U := ⟨show y < y / 2 by linarith, fun ⟨n, _, hn⟩ ↦ hy ⟨n, hn⟩⟩
      have hU_sub : U ⊆ X₁ := by
        intro z hz ⟨n, hn⟩
        by_cases hnN : n < N
        · exact hz.2 ⟨n, hnN, hn⟩
        · have hge := hN n (Nat.le_of_not_lt hnN)
          rw [hn] at hge
          exact absurd (lt_trans hge hz.1) (lt_irrefl _)
      exact subset_closure (hU_open.subset_interior_iff.mpr hU_sub hyU)
    · have h0_cl : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact le_rfl
      exact closure_mono (isOpen_Ioi.subset_interior_iff.mpr hIoi_sub) h0_cl
    · exact subset_closure (isOpen_Ioi.subset_interior_iff.mpr hIoi_sub hy_pos)
  have hcont₀ : IsContinuitySetOn f X₀ := by
    rw [isContinuitySetOn_iff]
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · rw [hf_mem ha]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    · exact (continuous_coe_real_ereal.continuousOn).congr fun a ha ↦ hf_mem ha
  have hcont₁ : IsContinuitySetOn f X₁ := by
    rw [isContinuitySetOn_iff]
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · rw [hf_not ha]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    · exact (continuous_coe_real_ereal.comp
        ((continuous_id.pow 2).add continuous_const)).continuousOn.congr fun a ha ↦ hf_not ha
  have hbdd : ∀ α : ℝ, Bornology.IsBounded {y : ℝ | y ∈ Set.univ ∧ f y ≤ (α : EReal)} := by
    intro α
    refine (Metric.isBounded_closedBall (x := (0 : ℝ))
      (r := max 1 (Real.sqrt (max α 0) + 1))).subset ?_
    rintro y ⟨_, hy⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    by_cases hy0 : y ∈ X₀
    · rw [hf_mem hy0, EReal.coe_le_coe_iff] at hy
      obtain ⟨n, rfl⟩ := hy0
      have habs : |s n| ≤ 1 := abs_le.mpr ⟨hs_ge n, (hs_neg n).le.trans zero_le_one⟩
      exact habs.trans (le_max_left _ _)
    · rw [hf_not hy0, EReal.coe_le_coe_iff] at hy
      have hy_sq : y ^ 2 ≤ max α 0 := le_trans (by linarith) (le_max_left _ _)
      have habs : |y| ≤ Real.sqrt (max α 0) := Real.abs_le_sqrt hy_sq
      exact (le_trans habs (by linarith)).trans (le_max_right _ _)
  let x : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let H : ℕ → Set ℝ := Nat.rec {1} fun k hk ↦
    hk ∪ ((fun d ↦ x k + d) '' coveringOperator (x k) hk) ∪ ∅
  let TC : ℕ → Set ℝ := fun k ↦ (fun d ↦ x k + d) '' coveringOperator (x k) (H k)
  let TA : ℕ → Set ℝ := fun _ ↦ ∅
  have hx_zero : x 0 = 1 := rfl
  have hx_pos : ∀ {k : ℕ}, k ≠ 0 → x k = 0 := fun hk ↦ by
    dsimp [x]; split_ifs <;> first | rfl | contradiction
  have hx_rat : ∀ k : ℕ, x k ∈ Set.range ((↑) : ℚ → ℝ) := by
    intro k
    by_cases hk : k = 0
    · rw [hk, hx_zero]; exact ⟨1, Rat.cast_one⟩
    · rw [hx_pos hk]; exact ⟨0, Rat.cast_zero⟩
  have hH_prop : ∀ k : ℕ, (H k).Finite ∧ (H k).Nonempty ∧
      ∀ y ∈ H k, y ∈ Set.range ((↑) : ℚ → ℝ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Set.finite_singleton 1, Set.singleton_nonempty 1, fun y hy ↦ ?_⟩
      rw [mem_singleton_iff.mp hy]
      exact ⟨1, Rat.cast_one⟩
    | succ k ih =>
      have hcov_fin := coveringOperator_subset_rat_of_finite (hx_rat k) ih.1 ih.2.1 ih.2.2
      change (H k ∪ ((fun d ↦ x k + d) '' coveringOperator (x k) (H k)) ∪ ∅).Finite ∧
        (H k ∪ ((fun d ↦ x k + d) '' coveringOperator (x k) (H k)) ∪ ∅).Nonempty ∧
        ∀ y ∈ H k ∪ ((fun d ↦ x k + d) '' coveringOperator (x k) (H k)) ∪ ∅,
          y ∈ Set.range ((↑) : ℚ → ℝ)
      refine ⟨(ih.1.union (hcov_fin.1.image _)).union Set.finite_empty, ?_, ?_⟩
      · obtain ⟨y, hy⟩ := ih.2.1
        exact ⟨y, subset_union_left (subset_union_left hy)⟩
      · rintro y ((hyH | ⟨d, hd, rfl⟩) | hyE)
        · exact ih.2.2 y hyH
        · exact hcov_fin.2 d hd
        · exact False.elim hyE
  have hcov_1 : coveringOperator (1 : ℝ) ({1} : Set ℝ) = {-1, 1} := by
    ext d
    simp only [mem_coveringOperator_iff, Real.norm_eq_abs, Metric.infDist_singleton,
      Real.dist_eq, mem_insert_iff, mem_singleton_iff]
    have hsub1 : ∀ d' : ℝ, 1 + d' - 1 = d' := fun d' ↦ by ring
    simp_rw [hsub1]
    constructor
    · rintro ⟨hd_le, hmax⟩
      have h1 : (1 : ℝ) ≤ |d| := by simpa using hmax (Set.singleton_nonempty 1) 1 (by norm_num)
      rcases abs_eq zero_le_one |>.mp (le_antisymm hd_le h1) with rfl | rfl
      · right; rfl
      · left; rfl
    · rintro (rfl | rfl) <;> refine ⟨by norm_num, fun _ d' hd' ↦ by simpa using hd'⟩
  have h0_not : (0 : ℝ) ∉ X₀ := fun ⟨n, hn⟩ ↦ hs_irr n ⟨0, by simpa using hn.symm⟩
  have hrun : IsCoveringAlgorithmRun f Set.univ x H TC TA := by
    refine ⟨mem_univ _, rfl, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ rfl⟩
    · refine ⟨(coveringOperator_nonempty_of_properSpace (x k) (H k)).image _, Subset.rfl⟩
    · by_cases hk0 : k = 0
      · subst hk0
        have hTC0 : TC 0 = {0, 2} := by
          dsimp [TC, H, x]
          rw [hcov_1]
          ext y
          simp only [mem_image, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨d, rfl | rfl, rfl⟩ <;> norm_num
          · rintro (rfl | rfl)
            · exact ⟨-1, Or.inl rfl, by norm_num⟩
            · exact ⟨1, Or.inr rfl, by norm_num⟩
        have h2_not : (2 : ℝ) ∉ X₀ := fun ⟨n, hn⟩ ↦ hs_irr n ⟨2, by simpa using hn.symm⟩
        have h1_not : (1 : ℝ) ∉ X₀ := fun ⟨n, hn⟩ ↦ hs_irr n ⟨1, by simpa using hn.symm⟩
        refine ⟨0, by rw [hTC0]; exact Or.inl rfl, fun y hy ↦ ?_,
          Or.inl ⟨?_, hx_pos (Nat.succ_ne_zero 0), rfl⟩⟩
        · change extremeBarrier f Set.univ 0 ≤ extremeBarrier f Set.univ y
          rw [hTC0] at hy
          rw [extremeBarrier_of_mem (mem_univ _), extremeBarrier_of_mem (mem_univ _)]
          rcases hy with rfl | rfl
          · exact le_rfl
          · rw [hf_not h0_not, hf_not h2_not, EReal.coe_le_coe_iff]; norm_num
        · rw [extremeBarrier_of_mem (mem_univ _), extremeBarrier_of_mem (mem_univ _), hx_zero]
          rw [hf_not h0_not, hf_not h1_not, EReal.coe_lt_coe_iff]; norm_num
      · have hcov_prop :=
          coveringOperator_subset_rat_of_finite (hx_rat k) (hH_prop k).1 (hH_prop k).2.1
            (hH_prop k).2.2
        have hTC_fin : (TC k).Finite := hcov_prop.1.image _
        have hTC_ne : (TC k).Nonempty :=
          (coveringOperator_nonempty_of_properSpace (x k) (H k)).image _
        obtain ⟨tC, htC_mem, htC_min⟩ :=
          hTC_fin.toFinset.exists_min_image (extremeBarrier f Set.univ)
            (hTC_fin.toFinset_nonempty.mpr hTC_ne)
        rw [Set.Finite.mem_toFinset] at htC_mem
        refine ⟨tC, htC_mem, fun y hy ↦ htC_min y (hTC_fin.mem_toFinset.mpr hy),
          Or.inr ⟨?_, ?_, ?_⟩⟩
        · obtain ⟨d, hd, rfl⟩ := htC_mem
          have h_rat := hcov_prop.2 d hd
          have h_not : x k + d ∉ X₀ := fun ⟨n, hn⟩ ↦ by
            obtain ⟨q, hq⟩ := h_rat
            exact hs_irr n ⟨q, hq.trans hn.symm⟩
          rw [extremeBarrier_of_mem (mem_univ _), extremeBarrier_of_mem (mem_univ _), hx_pos hk0]
          have h_not0 : 0 + d ∉ X₀ := by simpa [hx_pos hk0] using h_not
          rw [hf_not h0_not, hf_not h_not0, EReal.coe_le_coe_iff]
          nlinarith [sq_nonneg (0 + d)]
        · exact fun hne ↦ False.elim (hne.ne_empty rfl)
        · exact fun _ ↦ (hx_pos (Nat.succ_ne_zero k)).trans (hx_pos hk0).symm
  have hx_tend : Tendsto x atTop (𝓝 (0 : ℝ)) :=
    tendsto_atTop_of_eventually_const (i₀ := 1) fun _ hk ↦ hx_pos (Nat.ne_of_gt hk)
  have hcl : clusterSet x = {(0 : ℝ)} := clusterSet_eq_singleton_of_tendsto hx_tend
  have hnot_gen : ¬ IsGeneralizedLocalMinOn f Set.univ (0 : ℝ) := by
    intro hgen
    obtain ⟨_, U, hU, hEq⟩ := (isGeneralizedLocalMinOn_iff).mp hgen
    have hacc_nonneg : (0 : EReal) ≤ sInf (seqAccumPoints (extremeBarrier f Set.univ) (0 : ℝ)) := by
      refine le_sInf ?_
      rintro z ⟨u, hu, hz⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt
      have hev : ∀ᶠ k in atTop, extremeBarrier f Set.univ (u k) ∈ Set.Ici (r : EReal) := by
        have hr_neg : r < 0 := EReal.coe_lt_coe_iff.mp hr_lt
        filter_upwards [hu (Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < -r / 2))] with k hk
        change u k ∈ Metric.ball (0 : ℝ) (-r / 2) at hk
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hk
        have huk_ge : r ≤ u k := by linarith [(abs_lt.mp hk).1]
        rw [extremeBarrier_of_mem (mem_univ _)]
        by_cases huk0 : u k ∈ X₀
        · rw [hf_mem huk0, mem_Ici, EReal.coe_le_coe_iff]; exact huk_ge
        · rw [hf_not huk0, mem_Ici, EReal.coe_le_coe_iff]; nlinarith [sq_nonneg (u k)]
      exact absurd hr_gt (isClosed_Ici.mem_of_mapClusterPt hz hev).not_gt
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hs_tend hU)
    have hinf_neg : sInf (extremeBarrier f Set.univ '' U) < 0 := by
      have hsN_mem : extremeBarrier f Set.univ (s N) ∈ extremeBarrier f Set.univ '' U :=
        mem_image_of_mem _ (hN N le_rfl)
      refine lt_of_le_of_lt (sInf_le hsN_mem) ?_
      rw [extremeBarrier_of_mem (mem_univ _), hf_mem (mem_range_self N)]
      exact EReal.coe_lt_coe_iff.mpr (hs_neg N)
    have hlt_contra := hinf_neg.trans_le hacc_nonneg
    rw [hEq] at hlt_contra
    exact lt_irrefl _ hlt_contra
  exact ⟨hpart, hnot_ample, hample, hcont₀, hcont₁, hbdd, x, H, TC, TA, hrun, fun _ ↦ rfl,
    hcl, hnot_gen⟩

end Witnesses

end PaperLib.Optimization

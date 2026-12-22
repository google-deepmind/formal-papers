/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Two-Block Alternating Minimization: Descent and Cluster-Point Stationarity

Foundational theory of two-block alternating minimization (Gauss--Seidel block coordinate descent)
for bivariate real-valued objectives `L : E₁ → E₂ → ℝ` on real normed and inner product spaces:

1. **Sequence predicate and greedy rollout**:
   `PaperLib.Optimization.IsTwoBlockAltMinSeq` (`_def`, `@[grind =] _iff`, `.isMinOn_fst`,
   `.isMinOn_snd`) and noncomputable greedy iteration `PaperLib.Optimization.twoBlockAltMinStep` /
   `PaperLib.Optimization.twoBlockAltMinSeq` (`_def`, `@[simp] _zero`, `@[simp] _succ`,
   `PaperLib.Optimization.isTwoBlockAltMinSeq_twoBlockAltMinSeq`).
2. **Monotone descent, sublevel invariance, and cluster-point existence**:
   half-step and full-step objective decrease
   (`PaperLib.Optimization.IsTwoBlockAltMinSeq.le_fst_step`,
   `PaperLib.Optimization.IsTwoBlockAltMinSeq.le_snd_step`,
   `PaperLib.Optimization.IsTwoBlockAltMinSeq.le_step`),
   antitonicity (`PaperLib.Optimization.IsTwoBlockAltMinSeq.antitone`), initial sublevel invariance
   (`PaperLib.Optimization.IsTwoBlockAltMinSeq.mem_sublevel`,
   `PaperLib.Optimization.IsTwoBlockAltMinSeq.fst_succ_mem_sublevel`), norm boundedness
   (`PaperLib.Optimization.IsTwoBlockAltMinSeq.isBounded_range_of_isCompact_sublevel`), and
   convergent subsequence / cluster-point existence
   (`PaperLib.Optimization.IsTwoBlockAltMinSeq.exists_tendsto_subseq_of_isCompact_sublevel`,
   `PaperLib.Optimization.IsTwoBlockAltMinSeq.exists_mapClusterPt_of_isCompact_sublevel`).
3. **Tseng (2001, Thm. 4.1) cluster-point minimality and smooth stationarity**:
   for jointly continuous objectives with compact sublevel sets and unique coordinatewise
   minimizers, every cluster point `(x_star, y_star)` is a coordinatewise global minimizer
   (`PaperLib.Optimization.IsTwoBlockAltMinSeq.isMinOn_of_tendsto_of_unique` and
   `PaperLib.Optimization.IsTwoBlockAltMinSeq.isMinOn_of_mapClusterPt_of_unique`) and satisfies
   `fderiv ℝ (Function.uncurry L) (x_star, y_star) = 0`
   (`PaperLib.Optimization.IsTwoBlockAltMinSeq.fderiv_eq_zero_of_tendsto_of_unique`,
   `PaperLib.Optimization.IsTwoBlockAltMinSeq.fderiv_eq_zero_of_mapClusterPt_of_unique`) as well as
   vanishing Hilbert-space product and partial gradients
   (`PaperLib.Optimization.IsTwoBlockAltMinSeq.gradient_eq_zero_of_tendsto_of_unique`,
   `PaperLib.Optimization.IsTwoBlockAltMinSeq.gradient_eq_zero_of_mapClusterPt_of_unique`,
   `PaperLib.Optimization.IsTwoBlockAltMinSeq.gradient_fst_eq_zero_of_tendsto_of_unique`,
   `PaperLib.Optimization.IsTwoBlockAltMinSeq.gradient_fst_eq_zero_of_mapClusterPt_of_unique`,
   `PaperLib.Optimization.IsTwoBlockAltMinSeq.gradient_snd_eq_zero_of_tendsto_of_unique`,
   `PaperLib.Optimization.IsTwoBlockAltMinSeq.gradient_snd_eq_zero_of_mapClusterPt_of_unique`).
4. **Active and sharpness witnesses**:
   coupled quadratic convergence and non-uniqueness sharpness witnesses (proved as `private`
   theorems).

## Main declarations

* `PaperLib.Optimization.IsTwoBlockAltMinSeq`, `PaperLib.Optimization.isTwoBlockAltMinSeq_def`,
  `PaperLib.Optimization.isTwoBlockAltMinSeq_iff`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.isMinOn_fst`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.isMinOn_snd`.
* `PaperLib.Optimization.twoBlockAltMinStep`, `PaperLib.Optimization.twoBlockAltMinStep_def`,
  `PaperLib.Optimization.isMinOn_twoBlockAltMinStep_fst`,
  `PaperLib.Optimization.isMinOn_twoBlockAltMinStep_snd`,
  `PaperLib.Optimization.twoBlockAltMinSeq`, `PaperLib.Optimization.twoBlockAltMinSeq_def`,
  `PaperLib.Optimization.twoBlockAltMinSeq_zero`, `PaperLib.Optimization.twoBlockAltMinSeq_succ`,
  `PaperLib.Optimization.isTwoBlockAltMinSeq_twoBlockAltMinSeq`.
* `PaperLib.Optimization.IsTwoBlockAltMinSeq.le_fst_step`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.le_snd_step`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.le_step`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.antitone`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.mem_sublevel`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.fst_succ_mem_sublevel`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.isBounded_range_of_isCompact_sublevel`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.exists_tendsto_subseq_of_isCompact_sublevel`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.exists_mapClusterPt_of_isCompact_sublevel`.
* `PaperLib.Optimization.IsTwoBlockAltMinSeq.isMinOn_of_tendsto_of_unique`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.isMinOn_of_mapClusterPt_of_unique`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.fderiv_eq_zero_of_tendsto_of_unique`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.fderiv_eq_zero_of_mapClusterPt_of_unique`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.gradient_eq_zero_of_tendsto_of_unique`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.gradient_eq_zero_of_mapClusterPt_of_unique`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.gradient_fst_eq_zero_of_tendsto_of_unique`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.gradient_fst_eq_zero_of_mapClusterPt_of_unique`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.gradient_snd_eq_zero_of_tendsto_of_unique`,
  `PaperLib.Optimization.IsTwoBlockAltMinSeq.gradient_snd_eq_zero_of_mapClusterPt_of_unique`.
## References

- P. Tseng, *Convergence of a Block Coordinate Descent Method for Nondifferentiable Minimization*,
  Journal of Optimization Theory and Applications **109** (2001), 475--494,
  `doi:10.1023/a:1017501703105`.
- A. Beck, *On the Convergence of Alternating Minimization for Convex Programming with
  Applications to Iteratively Reweighted Least Squares and Decomposition Schemes*,
  SIAM Journal on Optimization **25** (2015), no. 1, 185--209, `doi:10.1137/13094829x`.
- A. Beck, *First-Order Methods in Optimization*, SIAM, 2017, `doi:10.1137/1.9781611974997`.
* Simon Welker, Lorenz Kuger, Tim Roith, Berthy Feng, Martin Burger, et al., *Position-Blind
  Ptychography: Viability of image reconstruction via data-driven variational inference*,
  arXiv:2509.25269 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization

section Basic

variable {E₁ E₂ : Type*}

/-- A pair of sequences `(x, y)` is a two-block alternating minimization sequence for
`L : E₁ → E₂ → ℝ` if for every `k : ℕ`, `x (k + 1)` minimizes `u ↦ L u (y k)` globally over `E₁`
and `y (k + 1)` minimizes `v ↦ L (x (k + 1)) v` globally over `E₂`. -/
@[expose]
def IsTwoBlockAltMinSeq (L : E₁ → E₂ → ℝ) (x : ℕ → E₁) (y : ℕ → E₂) : Prop :=
  (∀ k, IsMinOn (fun u ↦ L u (y k)) Set.univ (x (k + 1))) ∧
    (∀ k, IsMinOn (fun v ↦ L (x (k + 1)) v) Set.univ (y (k + 1)))

/-- Definitional unfolding of `PaperLib.Optimization.IsTwoBlockAltMinSeq`. -/
theorem isTwoBlockAltMinSeq_def (L : E₁ → E₂ → ℝ) (x : ℕ → E₁) (y : ℕ → E₂) :
    IsTwoBlockAltMinSeq L x y ↔
      (∀ k, IsMinOn (fun u ↦ L u (y k)) Set.univ (x (k + 1))) ∧
        (∀ k, IsMinOn (fun v ↦ L (x (k + 1)) v) Set.univ (y (k + 1))) :=
  Iff.rfl

/-- Elementwise characterization of `PaperLib.Optimization.IsTwoBlockAltMinSeq`. -/
@[grind =]
theorem isTwoBlockAltMinSeq_iff (L : E₁ → E₂ → ℝ) (x : ℕ → E₁) (y : ℕ → E₂) :
    IsTwoBlockAltMinSeq L x y ↔
      (∀ k, ∀ u, L (x (k + 1)) (y k) ≤ L u (y k)) ∧
        (∀ k, ∀ v, L (x (k + 1)) (y (k + 1)) ≤ L (x (k + 1)) v) := by
  simp [IsTwoBlockAltMinSeq, isMinOn_univ_iff]

/-- First-block coordinatewise global optimality at step `k`. -/
theorem IsTwoBlockAltMinSeq.isMinOn_fst {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}
    (h : IsTwoBlockAltMinSeq L x y) (k : ℕ) :
    IsMinOn (fun u ↦ L u (y k)) Set.univ (x (k + 1)) :=
  h.1 k

/-- Second-block coordinatewise global optimality at step `k`. -/
theorem IsTwoBlockAltMinSeq.isMinOn_snd {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}
    (h : IsTwoBlockAltMinSeq L x y) (k : ℕ) :
    IsMinOn (fun v ↦ L (x (k + 1)) v) Set.univ (y (k + 1)) :=
  h.2 k

/-- Single greedy alternating-minimization transition step when coordinatewise minimizers exist. -/
@[expose]
noncomputable def twoBlockAltMinStep (L : E₁ → E₂ → ℝ)
    (hmin₁ : ∀ v, ∃ u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (hmin₂ : ∀ u, ∃ v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (p : E₁ × E₂) : E₁ × E₂ :=
  let x' := (hmin₁ p.2).choose
  let y' := (hmin₂ x').choose
  (x', y')

/-- Definitional unfolding of `PaperLib.Optimization.twoBlockAltMinStep`. -/
theorem twoBlockAltMinStep_def (L : E₁ → E₂ → ℝ)
    (hmin₁ : ∀ v, ∃ u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (hmin₂ : ∀ u, ∃ v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (p : E₁ × E₂) :
    twoBlockAltMinStep L hmin₁ hmin₂ p =
      ((hmin₁ p.2).choose, (hmin₂ (hmin₁ p.2).choose).choose) :=
  rfl

/-- First-coordinate optimality of `PaperLib.Optimization.twoBlockAltMinStep`. -/
theorem isMinOn_twoBlockAltMinStep_fst (L : E₁ → E₂ → ℝ)
    (hmin₁ : ∀ v, ∃ u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (hmin₂ : ∀ u, ∃ v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (p : E₁ × E₂) :
    IsMinOn (fun z ↦ L z p.2) Set.univ (twoBlockAltMinStep L hmin₁ hmin₂ p).1 :=
  (hmin₁ p.2).choose_spec

/-- Second-coordinate optimality of `PaperLib.Optimization.twoBlockAltMinStep`. -/
theorem isMinOn_twoBlockAltMinStep_snd (L : E₁ → E₂ → ℝ)
    (hmin₁ : ∀ v, ∃ u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (hmin₂ : ∀ u, ∃ v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (p : E₁ × E₂) :
    IsMinOn (fun z ↦ L (twoBlockAltMinStep L hmin₁ hmin₂ p).1 z) Set.univ
      (twoBlockAltMinStep L hmin₁ hmin₂ p).2 :=
  (hmin₂ (hmin₁ p.2).choose).choose_spec

/-- Noncomputable greedy alternating-minimization trajectory generated from `(x₀, y₀)`. -/
@[expose]
noncomputable def twoBlockAltMinSeq (L : E₁ → E₂ → ℝ)
    (hmin₁ : ∀ v, ∃ u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (hmin₂ : ∀ u, ∃ v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (x₀ : E₁) (y₀ : E₂) (k : ℕ) : E₁ × E₂ :=
  Nat.iterate (twoBlockAltMinStep L hmin₁ hmin₂) k (x₀, y₀)

/-- Definitional unfolding of `PaperLib.Optimization.twoBlockAltMinSeq`. -/
theorem twoBlockAltMinSeq_def (L : E₁ → E₂ → ℝ)
    (hmin₁ : ∀ v, ∃ u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (hmin₂ : ∀ u, ∃ v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (x₀ : E₁) (y₀ : E₂) (k : ℕ) :
    twoBlockAltMinSeq L hmin₁ hmin₂ x₀ y₀ k =
      Nat.iterate (twoBlockAltMinStep L hmin₁ hmin₂) k (x₀, y₀) :=
  rfl

/-- Initial state of `PaperLib.Optimization.twoBlockAltMinSeq`. -/
@[simp]
theorem twoBlockAltMinSeq_zero (L : E₁ → E₂ → ℝ)
    (hmin₁ : ∀ v, ∃ u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (hmin₂ : ∀ u, ∃ v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (x₀ : E₁) (y₀ : E₂) :
    twoBlockAltMinSeq L hmin₁ hmin₂ x₀ y₀ 0 = (x₀, y₀) :=
  rfl

/-- Recursive step of `PaperLib.Optimization.twoBlockAltMinSeq`. -/
@[simp]
theorem twoBlockAltMinSeq_succ (L : E₁ → E₂ → ℝ)
    (hmin₁ : ∀ v, ∃ u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (hmin₂ : ∀ u, ∃ v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (x₀ : E₁) (y₀ : E₂) (k : ℕ) :
    twoBlockAltMinSeq L hmin₁ hmin₂ x₀ y₀ (k + 1) =
      twoBlockAltMinStep L hmin₁ hmin₂ (twoBlockAltMinSeq L hmin₁ hmin₂ x₀ y₀ k) :=
  Function.iterate_succ_apply' _ k (x₀, y₀)

/-- The greedy rollout `PaperLib.Optimization.twoBlockAltMinSeq` is a two-block alternating
minimization sequence. -/
theorem isTwoBlockAltMinSeq_twoBlockAltMinSeq (L : E₁ → E₂ → ℝ)
    (hmin₁ : ∀ v, ∃ u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (hmin₂ : ∀ u, ∃ v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (x₀ : E₁) (y₀ : E₂) :
    IsTwoBlockAltMinSeq L
      (fun k ↦ (twoBlockAltMinSeq L hmin₁ hmin₂ x₀ y₀ k).1)
      (fun k ↦ (twoBlockAltMinSeq L hmin₁ hmin₂ x₀ y₀ k).2) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · simpa only [twoBlockAltMinSeq_succ] using
      isMinOn_twoBlockAltMinStep_fst L hmin₁ hmin₂ (twoBlockAltMinSeq L hmin₁ hmin₂ x₀ y₀ k)
  · simpa only [twoBlockAltMinSeq_succ] using
      isMinOn_twoBlockAltMinStep_snd L hmin₁ hmin₂ (twoBlockAltMinSeq L hmin₁ hmin₂ x₀ y₀ k)

/-- Half-step descent along the first block: `L (x (k + 1)) (y k) ≤ L (x k) (y k)`. -/
theorem IsTwoBlockAltMinSeq.le_fst_step {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}
    (h : IsTwoBlockAltMinSeq L x y) (k : ℕ) :
    L (x (k + 1)) (y k) ≤ L (x k) (y k) :=
  (isTwoBlockAltMinSeq_iff L x y).mp h |>.1 k (x k)

/-- Half-step descent along the second block: `L (x (k + 1)) (y (k + 1)) ≤ L (x (k + 1)) (y k)`. -/
theorem IsTwoBlockAltMinSeq.le_snd_step {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}
    (h : IsTwoBlockAltMinSeq L x y) (k : ℕ) :
    L (x (k + 1)) (y (k + 1)) ≤ L (x (k + 1)) (y k) :=
  (isTwoBlockAltMinSeq_iff L x y).mp h |>.2 k (y k)

/-- Full-step descent: `L (x (k + 1)) (y (k + 1)) ≤ L (x k) (y k)`. -/
theorem IsTwoBlockAltMinSeq.le_step {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}
    (h : IsTwoBlockAltMinSeq L x y) (k : ℕ) :
    L (x (k + 1)) (y (k + 1)) ≤ L (x k) (y k) :=
  (h.le_snd_step k).trans (h.le_fst_step k)

/-- Objective values along a two-block alternating minimization sequence are antitone. -/
theorem IsTwoBlockAltMinSeq.antitone {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}
    (h : IsTwoBlockAltMinSeq L x y) :
    Antitone (fun k ↦ L (x k) (y k)) :=
  antitone_nat_of_succ_le h.le_step

/-- Every iterate `(x k, y k)` remains in the initial sublevel set. -/
theorem IsTwoBlockAltMinSeq.mem_sublevel {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}
    (h : IsTwoBlockAltMinSeq L x y) (k : ℕ) :
    (x k, y k) ∈ { p : E₁ × E₂ | L p.1 p.2 ≤ L (x 0) (y 0) } :=
  h.antitone (Nat.zero_le k)

/-- Every intermediate half-step pair `(x (k + 1), y k)` remains in the initial sublevel set. -/
theorem IsTwoBlockAltMinSeq.fst_succ_mem_sublevel {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}
    (h : IsTwoBlockAltMinSeq L x y) (k : ℕ) :
    (x (k + 1), y k) ∈ { p : E₁ × E₂ | L p.1 p.2 ≤ L (x 0) (y 0) } :=
  (h.le_fst_step k).trans (h.mem_sublevel k)

end Basic

section Metric

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]

/-- Under compact sublevel sets, the trajectory of a two-block alternating minimization sequence is
norm-bounded in `E₁ × E₂`. -/
theorem IsTwoBlockAltMinSeq.isBounded_range_of_isCompact_sublevel
    {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}
    (h : IsTwoBlockAltMinSeq L x y)
    (hcomp : ∀ α, IsCompact { p : E₁ × E₂ | L p.1 p.2 ≤ α }) :
    Bornology.IsBounded (Set.range fun k ↦ (x k, y k)) := by
  refine (hcomp (L (x 0) (y 0))).isBounded.subset ?_
  rintro _ ⟨k, rfl⟩
  exact h.mem_sublevel k

/-- Under compact sublevel sets, every two-block alternating minimization sequence admits a
convergent subsequence `(x (φ j), y (φ j)) → (x_star, y_star)` with `StrictMono φ`. -/
theorem IsTwoBlockAltMinSeq.exists_tendsto_subseq_of_isCompact_sublevel
    {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}
    (h : IsTwoBlockAltMinSeq L x y)
    (hcomp : ∀ α, IsCompact { p : E₁ × E₂ | L p.1 p.2 ≤ α }) :
    ∃ (φ : ℕ → ℕ) (x_star : E₁) (y_star : E₂),
      StrictMono φ ∧
        Filter.Tendsto (fun j ↦ (x (φ j), y (φ j))) Filter.atTop (𝓝 (x_star, y_star)) := by
  obtain ⟨⟨x_star, y_star⟩, _, φ, hφ, htend⟩ :=
    (hcomp (L (x 0) (y 0))).tendsto_subseq h.mem_sublevel
  exact ⟨φ, x_star, y_star, hφ, htend⟩

/-- Under compact sublevel sets, every two-block alternating minimization sequence admits at least
one cluster point `(x_star, y_star)` along `Filter.atTop`. -/
theorem IsTwoBlockAltMinSeq.exists_mapClusterPt_of_isCompact_sublevel
    {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}
    (h : IsTwoBlockAltMinSeq L x y)
    (hcomp : ∀ α, IsCompact { p : E₁ × E₂ | L p.1 p.2 ≤ α }) :
    ∃ (x_star : E₁) (y_star : E₂),
      MapClusterPt (x_star, y_star) Filter.atTop (fun k ↦ (x k, y k)) := by
  obtain ⟨φ, x_star, y_star, hφ, htend⟩ :=
    h.exists_tendsto_subseq_of_isCompact_sublevel hcomp
  exact ⟨x_star, y_star, ClusterPt.mono htend.mapClusterPt (Filter.map_mono hφ.tendsto_atTop)⟩

private theorem tendsto_of_antitone_of_tendsto_subseq {f : ℕ → ℝ} {φ : ℕ → ℕ} {a : ℝ}
    (hant : Antitone f) (hφ : StrictMono φ) (htend : Tendsto (f ∘ φ) atTop (𝓝 a)) :
    Tendsto f atTop (𝓝 a) := by
  have hge : ∀ k, a ≤ f k := fun k ↦
    le_of_tendsto htend (eventually_atTop.mpr ⟨k, fun j hj ↦ hant (hj.trans (hφ.id_le j))⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨φ J, fun k hk ↦ ?_⟩
  have hle : f k ≤ f (φ J) := hant hk
  have hdist : f (φ J) - a < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hge (φ J)))] using hJ J le_rfl
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hge k))]
  linarith

/-- **Tseng (2001, Theorem 4.1) — Subsequence Form**:
If `L` is jointly continuous with compact sublevel sets and unique coordinatewise minimizers, then
the limit `(x_star, y_star)` of any convergent subsequence of a two-block alternating minimization
sequence is a coordinatewise global minimizer of `L`. -/
theorem IsTwoBlockAltMinSeq.isMinOn_of_tendsto_of_unique
    {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂} {φ : ℕ → ℕ} {x_star : E₁} {y_star : E₂}
    (hcont : Continuous (Function.uncurry L))
    (hcomp : ∀ α, IsCompact { p : E₁ × E₂ | L p.1 p.2 ≤ α })
    (huniq₁ : ∀ v, ∃! u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (huniq₂ : ∀ u, ∃! v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (hseq : IsTwoBlockAltMinSeq L x y)
    (hφ : StrictMono φ)
    (htend : Filter.Tendsto (fun j ↦ (x (φ j), y (φ j))) Filter.atTop (𝓝 (x_star, y_star))) :
    IsMinOn (fun u ↦ L u y_star) Set.univ x_star ∧
      IsMinOn (fun v ↦ L x_star v) Set.univ y_star := by
  have hval_sub : Tendsto (fun j ↦ L (x (φ j)) (y (φ j))) atTop (𝓝 (L x_star y_star)) :=
    (hcont.tendsto (x_star, y_star)).comp htend
  have hval_all : Tendsto (fun k ↦ L (x k) (y k)) atTop (𝓝 (L x_star y_star)) :=
    tendsto_of_antitone_of_tendsto_subseq hseq.antitone hφ hval_sub
  have hφ_succ : Tendsto (fun j ↦ φ j + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop
  have hval_succ : Tendsto (fun j ↦ L (x (φ j + 1)) (y (φ j + 1))) atTop (𝓝 (L x_star y_star)) :=
    hval_all.comp hφ_succ
  have hval_mid : Tendsto (fun j ↦ L (x (φ j + 1)) (y (φ j))) atTop (𝓝 (L x_star y_star)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hval_succ hval_sub
      (fun j ↦ hseq.le_snd_step (φ j)) (fun j ↦ hseq.le_fst_step (φ j))
  obtain ⟨⟨x_bar, y_bar₁⟩, _, ψ, hψ, htend_mid⟩ :=
    (hcomp (L (x 0) (y 0))).tendsto_subseq (fun j ↦ hseq.fst_succ_mem_sublevel (φ j))
  have hy_sub₁ : Tendsto (fun m ↦ y (φ (ψ m))) atTop (𝓝 y_star) :=
    ((continuous_snd.tendsto (x_star, y_star)).comp htend).comp hψ.tendsto_atTop
  have hy_sub₂ : Tendsto (fun m ↦ y (φ (ψ m))) atTop (𝓝 y_bar₁) :=
    (continuous_snd.tendsto (x_bar, y_bar₁)).comp htend_mid
  have hy_eq : y_bar₁ = y_star := tendsto_nhds_unique hy_sub₂ hy_sub₁
  rw [hy_eq] at htend_mid
  have hxbar_min : IsMinOn (fun u ↦ L u y_star) Set.univ x_bar := by
    rw [isMinOn_univ_iff]
    intro u
    have hle : ∀ m, L (x (φ (ψ m) + 1)) (y (φ (ψ m))) ≤ L u (y (φ (ψ m))) :=
      fun m ↦ (isTwoBlockAltMinSeq_iff L x y).mp hseq |>.1 (φ (ψ m)) u
    have hlhs : Tendsto (fun m ↦ L (x (φ (ψ m) + 1)) (y (φ (ψ m)))) atTop (𝓝 (L x_bar y_star)) :=
      (hcont.tendsto (x_bar, y_star)).comp htend_mid
    have hrhs : Tendsto (fun m ↦ L u (y (φ (ψ m)))) atTop (𝓝 (L u y_star)) :=
      (hcont.comp (continuous_const.prodMk continuous_id)).tendsto y_star |>.comp hy_sub₁
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle)
  have hval_xbar : L x_bar y_star = L x_star y_star := by
    have h₁ : Tendsto (fun m ↦ L (x (φ (ψ m) + 1)) (y (φ (ψ m)))) atTop (𝓝 (L x_bar y_star)) :=
      (hcont.tendsto (x_bar, y_star)).comp htend_mid
    have h₂ : Tendsto (fun m ↦ L (x (φ (ψ m) + 1)) (y (φ (ψ m)))) atTop (𝓝 (L x_star y_star)) :=
      hval_mid.comp hψ.tendsto_atTop
    exact tendsto_nhds_unique h₁ h₂
  have hxstar_min : IsMinOn (fun u ↦ L u y_star) Set.univ x_star := by
    rw [isMinOn_univ_iff]
    intro u
    rw [← hval_xbar]
    exact (isMinOn_univ_iff.mp hxbar_min) u
  have hx_eq : x_bar = x_star := (huniq₁ y_star).unique hxbar_min hxstar_min
  rw [hx_eq] at htend_mid
  have hx_succ_tend : Tendsto (fun m ↦ x (φ (ψ m) + 1)) atTop (𝓝 x_star) :=
    (continuous_fst.tendsto (x_star, y_star)).comp htend_mid
  obtain ⟨⟨x_bar₂, y_bar⟩, _, χ, hχ, htend_next⟩ :=
    (hcomp (L (x 0) (y 0))).tendsto_subseq (fun m ↦ hseq.mem_sublevel (φ (ψ m) + 1))
  have hx_sub₁ : Tendsto (fun r ↦ x (φ (ψ (χ r)) + 1)) atTop (𝓝 x_star) :=
    hx_succ_tend.comp hχ.tendsto_atTop
  have hx_sub₂ : Tendsto (fun r ↦ x (φ (ψ (χ r)) + 1)) atTop (𝓝 x_bar₂) :=
    (continuous_fst.tendsto (x_bar₂, y_bar)).comp htend_next
  have hx_eq₂ : x_bar₂ = x_star := tendsto_nhds_unique hx_sub₂ hx_sub₁
  rw [hx_eq₂] at htend_next
  have hybar_min : IsMinOn (fun v ↦ L x_star v) Set.univ y_bar := by
    rw [isMinOn_univ_iff]
    intro v
    have hle : ∀ r, L (x (φ (ψ (χ r)) + 1)) (y (φ (ψ (χ r)) + 1)) ≤ L (x (φ (ψ (χ r)) + 1)) v :=
      fun r ↦ (isTwoBlockAltMinSeq_iff L x y).mp hseq |>.2 (φ (ψ (χ r))) v
    have hlhs : Tendsto (fun r ↦ L (x (φ (ψ (χ r)) + 1)) (y (φ (ψ (χ r)) + 1))) atTop
        (𝓝 (L x_star y_bar)) :=
      (hcont.tendsto (x_star, y_bar)).comp htend_next
    have hrhs : Tendsto (fun r ↦ L (x (φ (ψ (χ r)) + 1)) v) atTop (𝓝 (L x_star v)) :=
      (hcont.comp (continuous_id.prodMk continuous_const)).tendsto x_star |>.comp hx_sub₁
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle)
  have hval_ybar : L x_star y_bar = L x_star y_star := by
    have h₁ : Tendsto (fun r ↦ L (x (φ (ψ (χ r)) + 1)) (y (φ (ψ (χ r)) + 1))) atTop
        (𝓝 (L x_star y_bar)) :=
      (hcont.tendsto (x_star, y_bar)).comp htend_next
    have h₂ : Tendsto (fun r ↦ L (x (φ (ψ (χ r)) + 1)) (y (φ (ψ (χ r)) + 1))) atTop
        (𝓝 (L x_star y_star)) :=
      hval_succ.comp (hψ.comp hχ).tendsto_atTop
    exact tendsto_nhds_unique h₁ h₂
  have hystar_min' : IsMinOn (fun v ↦ L x_star v) Set.univ y_star := by
    rw [isMinOn_univ_iff]
    intro v
    rw [← hval_ybar]
    exact (isMinOn_univ_iff.mp hybar_min) v
  have hy_eq₂ : y_bar = y_star := (huniq₂ x_star).unique hybar_min hystar_min'
  refine ⟨hxstar_min, ?_⟩
  rw [← hy_eq₂]
  exact hybar_min

/-- **Tseng (2001, Theorem 4.1) — Cluster-Point Form**:
If `L` is jointly continuous with compact sublevel sets and unique coordinatewise minimizers, then
any cluster point `(x_star, y_star)` of a two-block alternating minimization sequence is a
coordinatewise global minimizer of `L`. -/
theorem IsTwoBlockAltMinSeq.isMinOn_of_mapClusterPt_of_unique
    {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂} {x_star : E₁} {y_star : E₂}
    (hcont : Continuous (Function.uncurry L))
    (hcomp : ∀ α, IsCompact { p : E₁ × E₂ | L p.1 p.2 ≤ α })
    (huniq₁ : ∀ v, ∃! u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (huniq₂ : ∀ u, ∃! v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (hseq : IsTwoBlockAltMinSeq L x y)
    (hclust : MapClusterPt (x_star, y_star) Filter.atTop (fun k ↦ (x k, y k))) :
    IsMinOn (fun u ↦ L u y_star) Set.univ x_star ∧
      IsMinOn (fun v ↦ L x_star v) Set.univ y_star := by
  obtain ⟨φ, hφ, htend⟩ := hclust.tendsto_subseq
  exact hseq.isMinOn_of_tendsto_of_unique hcont hcomp huniq₁ huniq₂ hφ htend

end Metric

section Normed

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

private theorem fderiv_prod_eq_zero_of_isMinOn {L : E₁ → E₂ → ℝ} {x_star : E₁} {y_star : E₂}
    (hdiff : DifferentiableAt ℝ (Function.uncurry L) (x_star, y_star))
    (hmin₁ : IsMinOn (fun u ↦ L u y_star) Set.univ x_star)
    (hmin₂ : IsMinOn (fun v ↦ L x_star v) Set.univ y_star) :
    fderiv ℝ (Function.uncurry L) (x_star, y_star) = 0 := by
  have hinl : HasFDerivAt (fun u : E₁ ↦ (u, y_star)) (ContinuousLinearMap.inl ℝ E₁ E₂) x_star :=
    (hasFDerivAt_id x_star).prodMk (hasFDerivAt_const y_star x_star)
  have hinr : HasFDerivAt (fun v : E₂ ↦ (x_star, v)) (ContinuousLinearMap.inr ℝ E₁ E₂) y_star :=
    (hasFDerivAt_const x_star y_star).prodMk (hasFDerivAt_id y_star)
  have hcomp₁ : HasFDerivAt (fun u : E₁ ↦ L u y_star)
      ((fderiv ℝ (Function.uncurry L) (x_star, y_star)).comp (ContinuousLinearMap.inl ℝ E₁ E₂))
      x_star := by
    change HasFDerivAt (Function.uncurry L ∘ fun u : E₁ ↦ (u, y_star)) _ x_star
    exact hdiff.hasFDerivAt.comp x_star hinl
  have hcomp₂ : HasFDerivAt (fun v : E₂ ↦ L x_star v)
      ((fderiv ℝ (Function.uncurry L) (x_star, y_star)).comp (ContinuousLinearMap.inr ℝ E₁ E₂))
      y_star := by
    change HasFDerivAt (Function.uncurry L ∘ fun v : E₂ ↦ (x_star, v)) _ y_star
    exact hdiff.hasFDerivAt.comp y_star hinr
  have hzero₁ :
      (fderiv ℝ (Function.uncurry L) (x_star, y_star)).comp (ContinuousLinearMap.inl ℝ E₁ E₂) =
        0 := by
    rw [← hcomp₁.fderiv]
    exact IsLocalMin.fderiv_eq_zero (Eventually.of_forall (isMinOn_univ_iff.mp hmin₁))
  have hzero₂ :
      (fderiv ℝ (Function.uncurry L) (x_star, y_star)).comp (ContinuousLinearMap.inr ℝ E₁ E₂) =
        0 := by
    rw [← hcomp₂.fderiv]
    exact IsLocalMin.fderiv_eq_zero (Eventually.of_forall (isMinOn_univ_iff.mp hmin₂))
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  have huv : (u, v) = ContinuousLinearMap.inl ℝ E₁ E₂ u + ContinuousLinearMap.inr ℝ E₁ E₂ v := by
    simp
  rw [huv, map_add]
  have h₁ := DFunLike.congr_fun hzero₁ u
  have h₂ := DFunLike.congr_fun hzero₂ v
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at h₁ h₂ ⊢
  rw [h₁, h₂, add_zero]

/-- **Smooth Stationarity (Fréchet Derivative, Subsequence Form)**:
Under the hypotheses of `PaperLib.Optimization.IsTwoBlockAltMinSeq.isMinOn_of_tendsto_of_unique`, if
`Function.uncurry L` is Fréchet differentiable at `(x_star, y_star)`, then its total Fréchet
derivative vanishes at `(x_star, y_star)`. -/
theorem IsTwoBlockAltMinSeq.fderiv_eq_zero_of_tendsto_of_unique
    {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂} {φ : ℕ → ℕ} {x_star : E₁} {y_star : E₂}
    (hcont : Continuous (Function.uncurry L))
    (hcomp : ∀ α, IsCompact { p : E₁ × E₂ | L p.1 p.2 ≤ α })
    (huniq₁ : ∀ v, ∃! u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (huniq₂ : ∀ u, ∃! v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (hseq : IsTwoBlockAltMinSeq L x y)
    (hφ : StrictMono φ)
    (htend : Filter.Tendsto (fun j ↦ (x (φ j), y (φ j))) Filter.atTop (𝓝 (x_star, y_star)))
    (hdiff : DifferentiableAt ℝ (Function.uncurry L) (x_star, y_star)) :
    fderiv ℝ (Function.uncurry L) (x_star, y_star) = 0 := by
  obtain ⟨hmin₁, hmin₂⟩ :=
    hseq.isMinOn_of_tendsto_of_unique hcont hcomp huniq₁ huniq₂ hφ htend
  exact fderiv_prod_eq_zero_of_isMinOn hdiff hmin₁ hmin₂

/-- **Smooth Stationarity (Fréchet Derivative, Cluster-Point Form)**:
Under the hypotheses of
`PaperLib.Optimization.IsTwoBlockAltMinSeq.isMinOn_of_mapClusterPt_of_unique`, if
`Function.uncurry L` is Fréchet differentiable at `(x_star, y_star)`, then its total Fréchet
derivative vanishes at `(x_star, y_star)`. -/
theorem IsTwoBlockAltMinSeq.fderiv_eq_zero_of_mapClusterPt_of_unique
    {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂} {x_star : E₁} {y_star : E₂}
    (hcont : Continuous (Function.uncurry L))
    (hcomp : ∀ α, IsCompact { p : E₁ × E₂ | L p.1 p.2 ≤ α })
    (huniq₁ : ∀ v, ∃! u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (huniq₂ : ∀ u, ∃! v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (hseq : IsTwoBlockAltMinSeq L x y)
    (hclust : MapClusterPt (x_star, y_star) Filter.atTop (fun k ↦ (x k, y k)))
    (hdiff : DifferentiableAt ℝ (Function.uncurry L) (x_star, y_star)) :
    fderiv ℝ (Function.uncurry L) (x_star, y_star) = 0 := by
  obtain ⟨φ, hφ, htend⟩ := hclust.tendsto_subseq
  exact hseq.fderiv_eq_zero_of_tendsto_of_unique hcont hcomp huniq₁ huniq₂ hφ htend hdiff

end Normed

section InnerProduct

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- **Smooth Stationarity (Hilbert-Space Product Gradient, Subsequence Form)**:
On real Hilbert spaces `E₁` and `E₂`, under the hypotheses of
`PaperLib.Optimization.IsTwoBlockAltMinSeq.isMinOn_of_tendsto_of_unique` and Fréchet
differentiability at `(x_star, y_star)`, the gradient of `Function.uncurry L ∘ WithLp.ofLp` on the
`L²`-product `WithLp 2 (E₁ × E₂)` vanishes at `WithLp.toLp 2 (x_star, y_star)`. -/
theorem IsTwoBlockAltMinSeq.gradient_eq_zero_of_tendsto_of_unique
    {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂} {φ : ℕ → ℕ} {x_star : E₁} {y_star : E₂}
    (hcont : Continuous (Function.uncurry L))
    (hcomp : ∀ α, IsCompact { p : E₁ × E₂ | L p.1 p.2 ≤ α })
    (huniq₁ : ∀ v, ∃! u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (huniq₂ : ∀ u, ∃! v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (hseq : IsTwoBlockAltMinSeq L x y)
    (hφ : StrictMono φ)
    (htend : Filter.Tendsto (fun j ↦ (x (φ j), y (φ j))) Filter.atTop (𝓝 (x_star, y_star)))
    (hdiff : DifferentiableAt ℝ (Function.uncurry L) (x_star, y_star)) :
    gradient (Function.uncurry L ∘ WithLp.ofLp) (WithLp.toLp 2 (x_star, y_star)) = 0 := by
  have hfderiv : fderiv ℝ (Function.uncurry L) (x_star, y_star) = 0 :=
    hseq.fderiv_eq_zero_of_tendsto_of_unique hcont hcomp huniq₁ huniq₂ hφ htend hdiff
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toContinuousLinearMap
  have hcomp_deriv : HasFDerivAt (Function.uncurry L ∘ WithLp.ofLp)
      ((fderiv ℝ (Function.uncurry L) (x_star, y_star)).comp e) (WithLp.toLp 2 (x_star, y_star)) :=
    hdiff.hasFDerivAt.comp (WithLp.toLp 2 (x_star, y_star)) e.hasFDerivAt
  rw [gradient, hcomp_deriv.fderiv, hfderiv, ContinuousLinearMap.zero_comp, map_zero]

/-- **Smooth Stationarity (Hilbert-Space Product Gradient, Cluster-Point Form)**:
On real Hilbert spaces `E₁` and `E₂`, under the hypotheses of
`PaperLib.Optimization.IsTwoBlockAltMinSeq.isMinOn_of_mapClusterPt_of_unique` and Fréchet
differentiability at `(x_star, y_star)`, the gradient of `Function.uncurry L ∘ WithLp.ofLp` on the
`L²`-product `WithLp 2 (E₁ × E₂)` vanishes at `WithLp.toLp 2 (x_star, y_star)`. -/
theorem IsTwoBlockAltMinSeq.gradient_eq_zero_of_mapClusterPt_of_unique
    {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂} {x_star : E₁} {y_star : E₂}
    (hcont : Continuous (Function.uncurry L))
    (hcomp : ∀ α, IsCompact { p : E₁ × E₂ | L p.1 p.2 ≤ α })
    (huniq₁ : ∀ v, ∃! u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (huniq₂ : ∀ u, ∃! v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (hseq : IsTwoBlockAltMinSeq L x y)
    (hclust : MapClusterPt (x_star, y_star) Filter.atTop (fun k ↦ (x k, y k)))
    (hdiff : DifferentiableAt ℝ (Function.uncurry L) (x_star, y_star)) :
    gradient (Function.uncurry L ∘ WithLp.ofLp) (WithLp.toLp 2 (x_star, y_star)) = 0 := by
  obtain ⟨φ, hφ, htend⟩ := hclust.tendsto_subseq
  exact hseq.gradient_eq_zero_of_tendsto_of_unique hcont hcomp huniq₁ huniq₂ hφ htend hdiff

end InnerProduct

section PartialGradient

/-- First-block partial gradient vanishes at a convergent subsequence limit `(x_star, y_star)` when
the first-block slice `u ↦ L u y_star` is Fréchet differentiable at `x_star`. -/
theorem IsTwoBlockAltMinSeq.gradient_fst_eq_zero_of_tendsto_of_unique
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂]
    {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂} {φ : ℕ → ℕ} {x_star : E₁} {y_star : E₂}
    (hcont : Continuous (Function.uncurry L))
    (hcomp : ∀ α, IsCompact { p : E₁ × E₂ | L p.1 p.2 ≤ α })
    (huniq₁ : ∀ v, ∃! u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (huniq₂ : ∀ u, ∃! v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (hseq : IsTwoBlockAltMinSeq L x y)
    (hφ : StrictMono φ)
    (htend : Filter.Tendsto (fun j ↦ (x (φ j), y (φ j))) Filter.atTop (𝓝 (x_star, y_star)))
    (hdiff : DifferentiableAt ℝ (fun u ↦ L u y_star) x_star) :
    gradient (fun u ↦ L u y_star) x_star = 0 := by
  have hmin₁ := (hseq.isMinOn_of_tendsto_of_unique hcont hcomp huniq₁ huniq₂ hφ htend).1
  have hloc : IsLocalMin (fun u ↦ L u y_star) x_star :=
    Eventually.of_forall (isMinOn_univ_iff.mp hmin₁)
  rw [gradient, hloc.hasFDerivAt_eq_zero hdiff.hasFDerivAt, map_zero]

/-- First-block partial gradient vanishes at any cluster point `(x_star, y_star)` when the
first-block slice `u ↦ L u y_star` is Fréchet differentiable at `x_star`. -/
theorem IsTwoBlockAltMinSeq.gradient_fst_eq_zero_of_mapClusterPt_of_unique
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂]
    {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂} {x_star : E₁} {y_star : E₂}
    (hcont : Continuous (Function.uncurry L))
    (hcomp : ∀ α, IsCompact { p : E₁ × E₂ | L p.1 p.2 ≤ α })
    (huniq₁ : ∀ v, ∃! u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (huniq₂ : ∀ u, ∃! v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (hseq : IsTwoBlockAltMinSeq L x y)
    (hclust : MapClusterPt (x_star, y_star) Filter.atTop (fun k ↦ (x k, y k)))
    (hdiff : DifferentiableAt ℝ (fun u ↦ L u y_star) x_star) :
    gradient (fun u ↦ L u y_star) x_star = 0 := by
  obtain ⟨φ, hφ, htend⟩ := hclust.tendsto_subseq
  exact hseq.gradient_fst_eq_zero_of_tendsto_of_unique hcont hcomp huniq₁ huniq₂ hφ htend hdiff

/-- Second-block partial gradient vanishes at a convergent subsequence limit `(x_star, y_star)`
when the second-block slice `v ↦ L x_star v` is Fréchet differentiable at `y_star`. -/
theorem IsTwoBlockAltMinSeq.gradient_snd_eq_zero_of_tendsto_of_unique
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂} {φ : ℕ → ℕ} {x_star : E₁} {y_star : E₂}
    (hcont : Continuous (Function.uncurry L))
    (hcomp : ∀ α, IsCompact { p : E₁ × E₂ | L p.1 p.2 ≤ α })
    (huniq₁ : ∀ v, ∃! u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (huniq₂ : ∀ u, ∃! v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (hseq : IsTwoBlockAltMinSeq L x y)
    (hφ : StrictMono φ)
    (htend : Filter.Tendsto (fun j ↦ (x (φ j), y (φ j))) Filter.atTop (𝓝 (x_star, y_star)))
    (hdiff : DifferentiableAt ℝ (fun v ↦ L x_star v) y_star) :
    gradient (fun v ↦ L x_star v) y_star = 0 := by
  have hmin₂ := (hseq.isMinOn_of_tendsto_of_unique hcont hcomp huniq₁ huniq₂ hφ htend).2
  have hloc : IsLocalMin (fun v ↦ L x_star v) y_star :=
    Eventually.of_forall (isMinOn_univ_iff.mp hmin₂)
  rw [gradient, hloc.hasFDerivAt_eq_zero hdiff.hasFDerivAt, map_zero]

/-- Second-block partial gradient vanishes at any cluster point `(x_star, y_star)` when the
second-block slice `v ↦ L x_star v` is Fréchet differentiable at `y_star`. -/
theorem IsTwoBlockAltMinSeq.gradient_snd_eq_zero_of_mapClusterPt_of_unique
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {L : E₁ → E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂} {x_star : E₁} {y_star : E₂}
    (hcont : Continuous (Function.uncurry L))
    (hcomp : ∀ α, IsCompact { p : E₁ × E₂ | L p.1 p.2 ≤ α })
    (huniq₁ : ∀ v, ∃! u, IsMinOn (fun z ↦ L z v) Set.univ u)
    (huniq₂ : ∀ u, ∃! v, IsMinOn (fun z ↦ L u z) Set.univ v)
    (hseq : IsTwoBlockAltMinSeq L x y)
    (hclust : MapClusterPt (x_star, y_star) Filter.atTop (fun k ↦ (x k, y k)))
    (hdiff : DifferentiableAt ℝ (fun v ↦ L x_star v) y_star) :
    gradient (fun v ↦ L x_star v) y_star = 0 := by
  obtain ⟨φ, hφ, htend⟩ := hclust.tendsto_subseq
  exact hseq.gradient_snd_eq_zero_of_tendsto_of_unique hcont hcomp huniq₁ huniq₂ hφ htend hdiff

end PartialGradient

section Witnesses

/-- **Coupled Quadratic Witness**:
For `L x y = x ^ 2 - x * y + y ^ 2` on `ℝ × ℝ`, `L` is continuous with compact sublevel sets and
unique coordinatewise minimizers (`2⁻¹ * v` and `2⁻¹ * u`), and for any `x₀ : ℝ`, the trajectory
`x k = 2⁻¹ ^ (2 * k) * x₀`, `y k = 2⁻¹ ^ (2 * k + 1) * x₀` is a two-block alternating minimization
sequence converging linearly to `(0, 0)`. -/
private theorem quadCoupledAltMin_witness :
    let L : ℝ → ℝ → ℝ := fun x y ↦ x ^ 2 - x * y + y ^ 2
    Continuous (Function.uncurry L) ∧
      (∀ α, IsCompact { p : ℝ × ℝ | L p.1 p.2 ≤ α }) ∧
      (∀ v, ∃! u, IsMinOn (fun z ↦ L z v) Set.univ u) ∧
      (∀ u, ∃! v, IsMinOn (fun z ↦ L u z) Set.univ v) ∧
      ∀ x₀ : ℝ,
        let x : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) ^ (2 * k) * x₀
        let y : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) ^ (2 * k + 1) * x₀
        IsTwoBlockAltMinSeq L x y ∧
          Filter.Tendsto (fun k ↦ (x k, y k)) Filter.atTop (𝓝 (0, 0)) := by
  intro L
  have hcont : Continuous (Function.uncurry L) := by
    change Continuous (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2)
    continuity
  refine ⟨hcont, ?_, ?_, ?_, ?_⟩
  · intro α
    let R : ℝ := Real.sqrt (2 * max α 0)
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hsub : { p : ℝ × ℝ | L p.1 p.2 ≤ α } ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
      rintro ⟨x, y⟩ hxy
      change x ^ 2 - x * y + y ^ 2 ≤ α at hxy
      have hα : α ≤ max α 0 := le_max_left α 0
      have hx_sq : x ^ 2 ≤ R ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg y, sq_nonneg (x - y)]
      have hy_sq : y ^ 2 ≤ R ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg x, sq_nonneg (x - y)]
      exact ⟨abs_le_of_sq_le_sq' hx_sq hR, abs_le_of_sq_le_sq' hy_sq hR⟩
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (isClosed_le hcont continuous_const) hsub
  · intro v
    refine ⟨2⁻¹ * v, isMinOn_univ_iff.mpr fun z ↦ ?_, fun u hu ↦ ?_⟩
    · have hid : L z v - L (2⁻¹ * v) v = (z - 2⁻¹ * v) ^ 2 := by
        dsimp [L]
        ring
      nlinarith [sq_nonneg (z - 2⁻¹ * v)]
    · have hle : L u v ≤ L (2⁻¹ * v) v := isMinOn_univ_iff.mp hu (2⁻¹ * v)
      have hid : L u v - L (2⁻¹ * v) v = (u - 2⁻¹ * v) ^ 2 := by
        dsimp [L]
        ring
      have hsq : (u - 2⁻¹ * v) ^ 2 ≤ 0 := by linarith
      have hzero : u - 2⁻¹ * v = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      linarith
  · intro u
    refine ⟨2⁻¹ * u, isMinOn_univ_iff.mpr fun z ↦ ?_, fun v hv ↦ ?_⟩
    · have hid : L u z - L u (2⁻¹ * u) = (z - 2⁻¹ * u) ^ 2 := by
        dsimp [L]
        ring
      nlinarith [sq_nonneg (z - 2⁻¹ * u)]
    · have hle : L u v ≤ L u (2⁻¹ * u) := isMinOn_univ_iff.mp hv (2⁻¹ * u)
      have hid : L u v - L u (2⁻¹ * u) = (v - 2⁻¹ * u) ^ 2 := by
        dsimp [L]
        ring
      have hsq : (v - 2⁻¹ * u) ^ 2 ≤ 0 := by linarith
      have hzero : v - 2⁻¹ * u = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      linarith
  · intro x₀ x y
    refine ⟨(isTwoBlockAltMinSeq_iff L x y).mpr ⟨fun k u ↦ ?_, fun k v ↦ ?_⟩, ?_⟩
    · have hid : L u (y k) - L (x (k + 1)) (y k) = (u - x (k + 1)) ^ 2 := by
        dsimp [L, x, y]
        ring
      nlinarith [sq_nonneg (u - x (k + 1))]
    · have hid : L (x (k + 1)) v - L (x (k + 1)) (y (k + 1)) = (v - y (k + 1)) ^ 2 := by
        dsimp [L, x, y]
        ring
      nlinarith [sq_nonneg (v - y (k + 1))]
    · have hpow : Tendsto (fun k : ℕ ↦ (4⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hx : Tendsto x atTop (𝓝 0) := by
        have hrew : x = fun k : ℕ ↦ (4⁻¹ : ℝ) ^ k * x₀ := by
          ext k
          dsimp [x]
          rw [pow_mul]
          norm_num
        rw [hrew]
        simpa using hpow.mul_const x₀
      have hy : Tendsto y atTop (𝓝 0) := by
        have hrew : y = fun k : ℕ ↦ 2⁻¹ * ((4⁻¹ : ℝ) ^ k * x₀) := by
          ext k
          dsimp [y]
          rw [pow_add, pow_mul, pow_one]
          norm_num
          ring
        rw [hrew]
        simpa using (tendsto_const_nhds.mul (hpow.mul_const x₀))
      exact hx.prodMk_nhds hy

/-- **Coordinatewise Non-Uniqueness Sharpness Witness**:
For `L x y = (x ^ 2 - 1) ^ 2 + y ^ 2` on `ℝ × ℝ`, `L` is continuous with compact sublevel sets,
yet uniqueness of the first-block minimizer fails at `v = 0` since both `1` and `-1` minimize
`z ↦ L z 0`. -/
private theorem nonUniqueMin_sharpness_witness :
    let L : ℝ → ℝ → ℝ := fun x y ↦ (x ^ 2 - 1) ^ 2 + y ^ 2
    Continuous (Function.uncurry L) ∧
      (∀ α, IsCompact { p : ℝ × ℝ | L p.1 p.2 ≤ α }) ∧
      ¬ (∃! u, IsMinOn (fun z ↦ L z 0) Set.univ u) := by
  intro L
  have hcont : Continuous (Function.uncurry L) := by
    change Continuous (fun p : ℝ × ℝ ↦ (p.1 ^ 2 - 1) ^ 2 + p.2 ^ 2)
    continuity
  refine ⟨hcont, ?_, ?_⟩
  · intro α
    let M : ℝ := max α 0
    let R : ℝ := Real.sqrt (1 + M + Real.sqrt M)
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hsub : { p : ℝ × ℝ | L p.1 p.2 ≤ α } ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
      rintro ⟨x, y⟩ hxy
      change (x ^ 2 - 1) ^ 2 + y ^ 2 ≤ α at hxy
      have hM : 0 ≤ M := le_max_right α 0
      have hα : α ≤ M := le_max_left α 0
      have h1 : (x ^ 2 - 1) ^ 2 ≤ M := by nlinarith [sq_nonneg y]
      have h2 : -(Real.sqrt M) ≤ x ^ 2 - 1 ∧ x ^ 2 - 1 ≤ Real.sqrt M :=
        abs_le_of_sq_le_sq' (by simpa [Real.sq_sqrt hM] using h1) (Real.sqrt_nonneg M)
      have hx_sq : x ^ 2 ≤ R ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        linarith [h2.2, hM]
      have hy_sq : y ^ 2 ≤ R ^ 2 := by
        have hyM : y ^ 2 ≤ M := by nlinarith [sq_nonneg (x ^ 2 - 1)]
        rw [Real.sq_sqrt (by positivity)]
        linarith [hyM, Real.sqrt_nonneg M]
      exact ⟨abs_le_of_sq_le_sq' hx_sq hR, abs_le_of_sq_le_sq' hy_sq hR⟩
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (isClosed_le hcont continuous_const) hsub
  · rintro ⟨u, _, hu⟩
    have hmin1 : IsMinOn (fun z ↦ L z 0) Set.univ 1 := by
      rw [isMinOn_univ_iff]
      intro z
      dsimp [L]
      norm_num
      positivity
    have hminNeg1 : IsMinOn (fun z ↦ L z 0) Set.univ (-1) := by
      rw [isMinOn_univ_iff]
      intro z
      dsimp [L]
      norm_num
      positivity
    have h1 : (1 : ℝ) = u := hu 1 hmin1
    have h2 : (-1 : ℝ) = u := hu (-1) hminNeg1
    linarith

end Witnesses

end PaperLib.Optimization

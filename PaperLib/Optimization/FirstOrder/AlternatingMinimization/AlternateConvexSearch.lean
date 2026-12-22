/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.AlternatingMinimization.Basic
public import PaperLib.Optimization.TrustRegion.ClusterSet
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# Alternate Convex Search and Non-Biconvex Cluster-Point Convergence

General convergence theory for constrained and unconstrained Alternate Convex Search (ACS) and
eventual block-coordinate minimization on product spaces `E₁ × E₂`, built on
`Optimization.clusterSet` and Ostrowski's cluster-point connectedness theorem
(`Optimization.isConnected_clusterSet_of_isCompact_of_tendsto_dist_succ`), together with explicit
bridges to `PaperLib.Optimization.IsTwoBlockAltMinSeq`:

1. **Partial optimality, unique coordinate minimizers, biconvexity, and stationarity**:
   `PaperLib.Optimization.IsPartialOptOn`, `PaperLib.Optimization.IsPartialOpt`,
   `PaperLib.Optimization.HasUniqueXMinOn`, `PaperLib.Optimization.HasUniqueZMinOn`,
   `PaperLib.Optimization.IsBiconvexOn`, `PaperLib.Optimization.IsStationaryPoint`.
2. **Block-coordinate step and sequence predicates**:
   `PaperLib.Optimization.IsACSStepZXOn`, `PaperLib.Optimization.IsACSStepXZOn`,
   `PaperLib.Optimization.IsACSSeqOn`, `PaperLib.Optimization.IsACSSeqXZOn`,
   `PaperLib.Optimization.IsEventuallyACSSeqOn`, together with bridges
   `PaperLib.Optimization.isACSSeqXZOn_univ_iff_isTwoBlockAltMinSeq` and
   `PaperLib.Optimization.isACSSeqOn_univ_iff_isTwoBlockAltMinSeq_swap`.
3. **Gorski–Pfeuffer–Klamroth (2007) ACS convergence (Theorem 4.9 and Corollary 4.10)**:
   monotonicity and nonempty cluster set (`PaperLib.Optimization.gorski_acs_part1`), equal-value
   partial optimality (`PaperLib.Optimization.gorski_acs_part2`), step-difference convergence under
   coordinatewise uniqueness (`PaperLib.Optimization.gorski_acs_tendsto_succ_sub_zero`), compactness
   and connectedness via Ostrowski's theorem
   (`PaperLib.Optimization.gorski_acs_part3_connected_compact`), interior stationarity
   (`PaperLib.Optimization.gorski_acs_part3_stationary`), and combined theorems
   (`PaperLib.Optimization.gorski_acs_convergence`,
   `PaperLib.Optimization.gorski_acs_convergence_xz`,
   `PaperLib.Optimization.gorski_acs_convergence_univ`).
4. **Non-biconvex stationarity and first-order optimality**:
   Fréchet stationarity of interior partial optima
   (`PaperLib.Optimization.isStationaryPoint_of_isPartialOptOn`,
   `PaperLib.Optimization.isStationaryPoint_of_isPartialOpt`), first-order biconvex optimality
   equivalence (`PaperLib.Optimization.convexOn_add_fderiv_le`,
   `PaperLib.Optimization.isPartialOptOn_iff_isStationaryPoint_of_isBiconvexOn`), and non-biconvex
   ACS convergence to a compact connected set of stationary partial optima
   (`PaperLib.Optimization.acs_stationary_of_non_biconvex`).
5. **Active and non-biconvex sharpness witnesses**:
   coupled quadratic convergence and non-biconvex ACS sharpness witnesses (proved as `private`
   theorems).

## Main declarations

* `PaperLib.Optimization.clusterSet_add_nat`, `PaperLib.Optimization.clusterSet_add_one`,
  `PaperLib.Optimization.clusterSet_subset_of_isClosed`.
* `PaperLib.Optimization.IsPartialOptOn`, `PaperLib.Optimization.isPartialOptOn_def`,
  `PaperLib.Optimization.isPartialOptOn_iff`,
  `PaperLib.Optimization.IsPartialOpt`, `PaperLib.Optimization.isPartialOpt_def`,
  `PaperLib.Optimization.isPartialOpt_iff`, `PaperLib.Optimization.isPartialOptOn_univ_iff`.
* `PaperLib.Optimization.HasUniqueXMinOn`, `PaperLib.Optimization.hasUniqueXMinOn_def`,
  `PaperLib.Optimization.hasUniqueXMinOn_iff`, `PaperLib.Optimization.HasUniqueXMinOn.eq_of_isMin`,
  `PaperLib.Optimization.HasUniqueZMinOn`, `PaperLib.Optimization.hasUniqueZMinOn_def`,
  `PaperLib.Optimization.hasUniqueZMinOn_iff`, `PaperLib.Optimization.HasUniqueZMinOn.eq_of_isMin`.
* `PaperLib.Optimization.IsACSStepZXOn`, `PaperLib.Optimization.IsACSStepXZOn`,
  `PaperLib.Optimization.IsACSSeqOn`, `PaperLib.Optimization.IsACSSeqXZOn`,
  `PaperLib.Optimization.IsEventuallyACSSeqOn`,
  `PaperLib.Optimization.isACSSeqXZOn_univ_iff_isTwoBlockAltMinSeq`,
  `PaperLib.Optimization.isACSSeqOn_univ_iff_isTwoBlockAltMinSeq_swap`.
* `PaperLib.Optimization.IsBiconvexOn`, `PaperLib.Optimization.IsStationaryPoint`.
* `PaperLib.Optimization.gorski_acs_part1`,
  `PaperLib.Optimization.eventuallyACS_eq_limit_of_mem_clusterSet`,
  `PaperLib.Optimization.gorski_acs_part2`,
  `PaperLib.Optimization.gorski_acs_tendsto_succ_sub_zero`,
  `PaperLib.Optimization.gorski_acs_part3_connected_compact`,
  `PaperLib.Optimization.gorski_acs_part3_stationary`,
  `PaperLib.Optimization.gorski_acs_convergence`,
  `PaperLib.Optimization.gorski_acs_convergence_xz`,
  `PaperLib.Optimization.gorski_acs_convergence_univ`.
* `PaperLib.Optimization.fderiv_fst_eq_zero_of_isPartialOptOn`,
  `PaperLib.Optimization.fderiv_snd_eq_zero_of_isPartialOptOn`,
  `PaperLib.Optimization.isStationaryPoint_of_isPartialOptOn`,
  `PaperLib.Optimization.isStationaryPoint_of_isPartialOpt`,
  `PaperLib.Optimization.convexOn_add_fderiv_le`,
  `PaperLib.Optimization.isPartialOptOn_of_isStationaryPoint_of_isBiconvexOn`,
  `PaperLib.Optimization.isPartialOptOn_iff_isStationaryPoint_of_isBiconvexOn`,
  `PaperLib.Optimization.acs_stationary_of_non_biconvex`.
## References

- J. Gorski, F. Pfeuffer, and K. Klamroth, *Biconvex sets and optimization with biconvex
  functions: a survey and extensions*, Mathematical Methods of Operations Research **66** (2007),
  373--407, `doi:10.1007/s00186-007-0161-1`.
- P. Tseng, *Convergence of a Block Coordinate Descent Method for Nondifferentiable Minimization*,
  Journal of Optimization Theory and Applications **109** (2001), 475--494,
  `doi:10.1023/a:1017501703105`.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  `doi:10.1007/978-0-387-40065-5`.
- A. Beck, *First-Order Methods in Optimization*, SIAM, 2017, `doi:10.1137/1.9781611974997`.
* Mario González, Andrés Almansa, Mauricio Delbracio, Pablo Musé, Pauline Tan, *Solving Inverse
  Problems by Joint Posterior Maximization with a VAE Prior*, arXiv:1911.06379 (2019) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open _root_.Optimization
open scoped Topology

namespace PaperLib.Optimization

/-! ### Cluster-Set Shift and Closed-Containment Utilities -/

section ClusterSetExtras

variable {α : Type*} [TopologicalSpace α]

/-- Shifting a sequence by `k` steps does not change its cluster-point set `clusterSet`. -/
@[simp]
theorem clusterSet_add_nat (u : ℕ → α) (k : ℕ) :
    clusterSet (fun n ↦ u (n + k)) = clusterSet u := by
  ext p
  change MapClusterPt p Filter.atTop (u ∘ fun n ↦ n + k) ↔ MapClusterPt p Filter.atTop u
  rw [mapClusterPt_comp, Filter.map_add_atTop_eq_nat k]

/-- Shifting a sequence by one step does not change its cluster-point set `clusterSet`. -/
theorem clusterSet_add_one (u : ℕ → α) :
    clusterSet (fun n ↦ u (n + 1)) = clusterSet u :=
  clusterSet_add_nat u 1

/-- If a sequence lies everywhere in a closed set `F`, every point of `clusterSet u` belongs
to `F`. -/
theorem clusterSet_subset_of_isClosed {u : ℕ → α} {F : Set α}
    (hF : IsClosed F) (hu : ∀ n, u n ∈ F) :
    clusterSet u ⊆ F :=
  clusterSet_subset_of_eventually_mem hF (Filter.Eventually.of_forall hu)

end ClusterSetExtras

/-! ### Partial Optima, Unique Coordinate Minimizers, and ACS Iteration Predicates -/

section BasicDefs

variable {E₁ E₂ : Type*}

/-- A point `p ∈ E₁ × E₂` is a partial optimum of `J` on `X ×ˢ Z` if `p ∈ X ×ˢ Z` and `p`
minimizes `J` separately with respect to `x ∈ X` and `z ∈ Z`. -/
@[expose] def IsPartialOptOn (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) (p : E₁ × E₂) : Prop :=
  p.1 ∈ X ∧ p.2 ∈ Z ∧ (∀ x ∈ X, J p ≤ J (x, p.2)) ∧ (∀ z ∈ Z, J p ≤ J (p.1, z))

/-- Definitional unfolding of `PaperLib.Optimization.IsPartialOptOn`. -/
theorem isPartialOptOn_def (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) (p : E₁ × E₂) :
    IsPartialOptOn J X Z p =
      (p.1 ∈ X ∧ p.2 ∈ Z ∧ (∀ x ∈ X, J p ≤ J (x, p.2)) ∧ (∀ z ∈ Z, J p ≤ J (p.1, z))) :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsPartialOptOn`. -/
@[grind =]
theorem isPartialOptOn_iff (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) (p : E₁ × E₂) :
    IsPartialOptOn J X Z p ↔
      p.1 ∈ X ∧ p.2 ∈ Z ∧ (∀ x ∈ X, J p ≤ J (x, p.2)) ∧ (∀ z ∈ Z, J p ≤ J (p.1, z)) :=
  Iff.rfl

/-- A point `p ∈ E₁ × E₂` is an unconstrained partial optimum of `J` if `p` minimizes `J`
separately over all `x : E₁` and all `z : E₂`. -/
@[expose] def IsPartialOpt (J : E₁ × E₂ → ℝ) (p : E₁ × E₂) : Prop :=
  (∀ x, J p ≤ J (x, p.2)) ∧ (∀ z, J p ≤ J (p.1, z))

/-- Definitional unfolding of `PaperLib.Optimization.IsPartialOpt`. -/
theorem isPartialOpt_def (J : E₁ × E₂ → ℝ) (p : E₁ × E₂) :
    IsPartialOpt J p = ((∀ x, J p ≤ J (x, p.2)) ∧ (∀ z, J p ≤ J (p.1, z))) :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsPartialOpt`. -/
@[grind =]
theorem isPartialOpt_iff (J : E₁ × E₂ → ℝ) (p : E₁ × E₂) :
    IsPartialOpt J p ↔ (∀ x, J p ≤ J (x, p.2)) ∧ (∀ z, J p ≤ J (p.1, z)) :=
  Iff.rfl

/-- Partial optimality on `Set.univ ×ˢ Set.univ` coincides with unconstrained partial
optimality. -/
theorem isPartialOptOn_univ_iff (J : E₁ × E₂ → ℝ) (p : E₁ × E₂) :
    IsPartialOptOn J Set.univ Set.univ p ↔ IsPartialOpt J p := by
  simp [IsPartialOptOn, IsPartialOpt]

/-- The partial minimization problem `min_{x ∈ X} J(x, z)` has a unique global minimizer on `X`.
-/
@[expose] def HasUniqueXMinOn (J : E₁ × E₂ → ℝ) (X : Set E₁) (z : E₂) : Prop :=
  ∃! x, x ∈ X ∧ ∀ x' ∈ X, J (x, z) ≤ J (x', z)

/-- Definitional unfolding of `PaperLib.Optimization.HasUniqueXMinOn`. -/
theorem hasUniqueXMinOn_def (J : E₁ × E₂ → ℝ) (X : Set E₁) (z : E₂) :
    HasUniqueXMinOn J X z = (∃! x, x ∈ X ∧ ∀ x' ∈ X, J (x, z) ≤ J (x', z)) :=
  rfl

/-- Characterization of `PaperLib.Optimization.HasUniqueXMinOn`. -/
@[grind =]
theorem hasUniqueXMinOn_iff (J : E₁ × E₂ → ℝ) (X : Set E₁) (z : E₂) :
    HasUniqueXMinOn J X z ↔ ∃! x, x ∈ X ∧ ∀ x' ∈ X, J (x, z) ≤ J (x', z) :=
  Iff.rfl

/-- The partial minimization problem `min_{z ∈ Z} J(x, z)` has a unique global minimizer on `Z`.
-/
@[expose] def HasUniqueZMinOn (J : E₁ × E₂ → ℝ) (Z : Set E₂) (x : E₁) : Prop :=
  ∃! z, z ∈ Z ∧ ∀ z' ∈ Z, J (x, z) ≤ J (x, z')

/-- Definitional unfolding of `PaperLib.Optimization.HasUniqueZMinOn`. -/
theorem hasUniqueZMinOn_def (J : E₁ × E₂ → ℝ) (Z : Set E₂) (x : E₁) :
    HasUniqueZMinOn J Z x = (∃! z, z ∈ Z ∧ ∀ z' ∈ Z, J (x, z) ≤ J (x, z')) :=
  rfl

/-- Characterization of `PaperLib.Optimization.HasUniqueZMinOn`. -/
@[grind =]
theorem hasUniqueZMinOn_iff (J : E₁ × E₂ → ℝ) (Z : Set E₂) (x : E₁) :
    HasUniqueZMinOn J Z x ↔ ∃! z, z ∈ Z ∧ ∀ z' ∈ Z, J (x, z) ≤ J (x, z') :=
  Iff.rfl

/-- Two minimizers of `x ∈ X ↦ J(x, z)` are equal when `HasUniqueXMinOn J X z` holds. -/
theorem HasUniqueXMinOn.eq_of_isMin {J : E₁ × E₂ → ℝ} {X : Set E₁} {z : E₂}
    (h : HasUniqueXMinOn J X z) {x₁ x₂ : E₁}
    (hx₁ : x₁ ∈ X ∧ ∀ x' ∈ X, J (x₁, z) ≤ J (x', z))
    (hx₂ : x₂ ∈ X ∧ ∀ x' ∈ X, J (x₂, z) ≤ J (x', z)) :
    x₁ = x₂ :=
  h.unique hx₁ hx₂

/-- Two minimizers of `z ∈ Z ↦ J(x, z)` are equal when `HasUniqueZMinOn J Z x` holds. -/
theorem HasUniqueZMinOn.eq_of_isMin {J : E₁ × E₂ → ℝ} {Z : Set E₂} {x : E₁}
    (h : HasUniqueZMinOn J Z x) {z₁ z₂ : E₂}
    (hz₁ : z₁ ∈ Z ∧ ∀ z' ∈ Z, J (x, z₁) ≤ J (x, z'))
    (hz₂ : z₂ ∈ Z ∧ ∀ z' ∈ Z, J (x, z₂) ≤ J (x, z')) :
    z₁ = z₂ :=
  h.unique hz₁ hz₂

/-- Single `z`-then-`x` Alternate Convex Search step on `X ×ˢ Z`: given `p = (x_n, z_n)`,
the next iterate `q = (x_{n+1}, z_{n+1}) ∈ X ×ˢ Z` minimizes `z ↦ J(x_n, z)` on `Z` and then
`x ↦ J(x, z_{n+1})` on `X`. -/
@[expose] def IsACSStepZXOn (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) (p q : E₁ × E₂) : Prop :=
  q.1 ∈ X ∧ q.2 ∈ Z ∧
    (∀ z ∈ Z, J (p.1, q.2) ≤ J (p.1, z)) ∧ (∀ x ∈ X, J (q.1, q.2) ≤ J (x, q.2))

/-- Definitional unfolding of `PaperLib.Optimization.IsACSStepZXOn`. -/
theorem isACSStepZXOn_def (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) (p q : E₁ × E₂) :
    IsACSStepZXOn J X Z p q = (q.1 ∈ X ∧ q.2 ∈ Z ∧
      (∀ z ∈ Z, J (p.1, q.2) ≤ J (p.1, z)) ∧ (∀ x ∈ X, J (q.1, q.2) ≤ J (x, q.2))) :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsACSStepZXOn`. -/
@[grind =]
theorem isACSStepZXOn_iff (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) (p q : E₁ × E₂) :
    IsACSStepZXOn J X Z p q ↔ q.1 ∈ X ∧ q.2 ∈ Z ∧
      (∀ z ∈ Z, J (p.1, q.2) ≤ J (p.1, z)) ∧ (∀ x ∈ X, J (q.1, q.2) ≤ J (x, q.2)) :=
  Iff.rfl

/-- Single `x`-then-`z` Alternate Convex Search step on `X ×ˢ Z`: given `p = (x_n, z_n)`,
the next iterate `q = (x_{n+1}, z_{n+1}) ∈ X ×ˢ Z` minimizes `x ↦ J(x, z_n)` on `X` and then
`z ↦ J(x_{n+1}, z)` on `Z`. -/
@[expose] def IsACSStepXZOn (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) (p q : E₁ × E₂) : Prop :=
  q.1 ∈ X ∧ q.2 ∈ Z ∧
    (∀ x ∈ X, J (q.1, p.2) ≤ J (x, p.2)) ∧ (∀ z ∈ Z, J (q.1, q.2) ≤ J (q.1, z))

/-- Definitional unfolding of `PaperLib.Optimization.IsACSStepXZOn`. -/
theorem isACSStepXZOn_def (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) (p q : E₁ × E₂) :
    IsACSStepXZOn J X Z p q = (q.1 ∈ X ∧ q.2 ∈ Z ∧
      (∀ x ∈ X, J (q.1, p.2) ≤ J (x, p.2)) ∧ (∀ z ∈ Z, J (q.1, q.2) ≤ J (q.1, z))) :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsACSStepXZOn`. -/
@[grind =]
theorem isACSStepXZOn_iff (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) (p q : E₁ × E₂) :
    IsACSStepXZOn J X Z p q ↔ q.1 ∈ X ∧ q.2 ∈ Z ∧
      (∀ x ∈ X, J (q.1, p.2) ≤ J (x, p.2)) ∧ (∀ z ∈ Z, J (q.1, q.2) ≤ J (q.1, z)) :=
  Iff.rfl

/-- An `x`-then-`z` ACS step on `(J, X, Z)` is equivalent to a `z`-then-`x` ACS step on
`(J ∘ Prod.swap, Z, X)`. -/
theorem isACSStepXZOn_iff_swap (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) (p q : E₁ × E₂) :
    IsACSStepXZOn J X Z p q ↔ IsACSStepZXOn (J ∘ Prod.swap) Z X p.swap q.swap := by
  simp [IsACSStepXZOn, IsACSStepZXOn, and_left_comm]

/-- A sequence `seq : ℕ → E₁ × E₂` is generated by `z`-then-`x` Alternate Convex Search on
`X ×ˢ Z`. -/
@[expose] def IsACSSeqOn (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) (seq : ℕ → E₁ × E₂) : Prop :=
  (seq 0).1 ∈ X ∧ (seq 0).2 ∈ Z ∧ ∀ n, IsACSStepZXOn J X Z (seq n) (seq (n + 1))

/-- Definitional unfolding of `PaperLib.Optimization.IsACSSeqOn`. -/
theorem isACSSeqOn_def (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) (seq : ℕ → E₁ × E₂) :
    IsACSSeqOn J X Z seq =
      ((seq 0).1 ∈ X ∧ (seq 0).2 ∈ Z ∧ ∀ n, IsACSStepZXOn J X Z (seq n) (seq (n + 1))) :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsACSSeqOn`. -/
@[grind =]
theorem isACSSeqOn_iff (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) (seq : ℕ → E₁ × E₂) :
    IsACSSeqOn J X Z seq ↔
      (seq 0).1 ∈ X ∧ (seq 0).2 ∈ Z ∧ ∀ n, IsACSStepZXOn J X Z (seq n) (seq (n + 1)) :=
  Iff.rfl

/-- A sequence `seq : ℕ → E₁ × E₂` is generated by `x`-then-`z` Alternate Convex Search on
`X ×ˢ Z`. -/
@[expose] def IsACSSeqXZOn (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) (seq : ℕ → E₁ × E₂) :
    Prop :=
  (seq 0).1 ∈ X ∧ (seq 0).2 ∈ Z ∧ ∀ n, IsACSStepXZOn J X Z (seq n) (seq (n + 1))

/-- Definitional unfolding of `PaperLib.Optimization.IsACSSeqXZOn`. -/
theorem isACSSeqXZOn_def (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) (seq : ℕ → E₁ × E₂) :
    IsACSSeqXZOn J X Z seq =
      ((seq 0).1 ∈ X ∧ (seq 0).2 ∈ Z ∧ ∀ n, IsACSStepXZOn J X Z (seq n) (seq (n + 1))) :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsACSSeqXZOn`. -/
@[grind =]
theorem isACSSeqXZOn_iff (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) (seq : ℕ → E₁ × E₂) :
    IsACSSeqXZOn J X Z seq ↔
      (seq 0).1 ∈ X ∧ (seq 0).2 ∈ Z ∧ ∀ n, IsACSStepXZOn J X Z (seq n) (seq (n + 1)) :=
  Iff.rfl

/-- An `x`-then-`z` ACS sequence on `(J, X, Z)` is a `z`-then-`x` ACS sequence on
`(J ∘ Prod.swap, Z, X)` after swapping coordinates. -/
theorem IsACSSeqXZOn.swap {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂} {seq : ℕ → E₁ × E₂}
    (h : IsACSSeqXZOn J X Z seq) :
    IsACSSeqOn (J ∘ Prod.swap) Z X (fun n ↦ (seq n).swap) :=
  ⟨h.2.1, h.1, fun n ↦ (isACSStepXZOn_iff_swap J X Z (seq n) (seq (n + 1))).mp (h.2.2 n)⟩

/-- A sequence `seq : ℕ → E₁ × E₂` is an eventual monotone ACS sequence on `X ×ˢ Z` if all
iterates lie in `X ×ˢ Z`, the objective values `n ↦ J (seq n)` are non-increasing, and from some
index `N` onward each step is an exact `z`-then-`x` ACS step. -/
@[expose] def IsEventuallyACSSeqOn (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂)
    (seq : ℕ → E₁ × E₂) : Prop :=
  (∀ n, (seq n).1 ∈ X ∧ (seq n).2 ∈ Z) ∧
    Antitone (fun n ↦ J (seq n)) ∧
    ∃ N, ∀ n ≥ N, IsACSStepZXOn J X Z (seq n) (seq (n + 1))

/-- Definitional unfolding of `PaperLib.Optimization.IsEventuallyACSSeqOn`. -/
theorem isEventuallyACSSeqOn_def (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂)
    (seq : ℕ → E₁ × E₂) :
    IsEventuallyACSSeqOn J X Z seq =
      ((∀ n, (seq n).1 ∈ X ∧ (seq n).2 ∈ Z) ∧
        Antitone (fun n ↦ J (seq n)) ∧
        ∃ N, ∀ n ≥ N, IsACSStepZXOn J X Z (seq n) (seq (n + 1))) :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsEventuallyACSSeqOn`. -/
@[grind =]
theorem isEventuallyACSSeqOn_iff (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂)
    (seq : ℕ → E₁ × E₂) :
    IsEventuallyACSSeqOn J X Z seq ↔
      (∀ n, (seq n).1 ∈ X ∧ (seq n).2 ∈ Z) ∧
        Antitone (fun n ↦ J (seq n)) ∧
        ∃ N, ∀ n ≥ N, IsACSStepZXOn J X Z (seq n) (seq (n + 1)) :=
  Iff.rfl

/-- Every iterate of an ACS sequence `IsACSSeqOn J X Z seq` belongs to `X ×ˢ Z`. -/
theorem IsACSSeqOn.mem_of_nat {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂} {seq : ℕ → E₁ × E₂}
    (h : IsACSSeqOn J X Z seq) (n : ℕ) :
    (seq n).1 ∈ X ∧ (seq n).2 ∈ Z := by
  induction n with
  | zero => exact ⟨h.1, h.2.1⟩
  | succ n _ => exact ⟨(h.2.2 n).1, (h.2.2 n).2.1⟩

/-- The energy `n ↦ J (seq n)` along a `z`-then-`x` ACS sequence is non-increasing. -/
theorem IsACSSeqOn.antitone {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂} {seq : ℕ → E₁ × E₂}
    (h : IsACSSeqOn J X Z seq) :
    Antitone (fun n ↦ J (seq n)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hmem := h.mem_of_nat n
  have hstep := h.2.2 n
  exact (hstep.2.2.2 (seq n).1 hmem.1).trans (hstep.2.2.1 (seq n).2 hmem.2)

/-- Every `IsACSSeqOn` sequence is an `IsEventuallyACSSeqOn` sequence (with threshold `N = 0`). -/
theorem IsACSSeqOn.isEventuallyACSSeqOn {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂}
    {seq : ℕ → E₁ × E₂} (h : IsACSSeqOn J X Z seq) :
    IsEventuallyACSSeqOn J X Z seq :=
  ⟨h.mem_of_nat, h.antitone, 0, fun n _ ↦ h.2.2 n⟩

/-- Every iterate of an `x`-then-`z` ACS sequence `IsACSSeqXZOn J X Z seq` belongs to `X ×ˢ Z`.
-/
theorem IsACSSeqXZOn.mem_of_nat {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂} {seq : ℕ → E₁ × E₂}
    (h : IsACSSeqXZOn J X Z seq) (n : ℕ) :
    (seq n).1 ∈ X ∧ (seq n).2 ∈ Z := by
  have hswap := h.swap.mem_of_nat n
  exact ⟨hswap.2, hswap.1⟩

/-- The energy `n ↦ J (seq n)` along an `x`-then-`z` ACS sequence is non-increasing. -/
theorem IsACSSeqXZOn.antitone {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂} {seq : ℕ → E₁ × E₂}
    (h : IsACSSeqXZOn J X Z seq) :
    Antitone (fun n ↦ J (seq n)) :=
  h.swap.antitone

/-- Unconstrained `x`-then-`z` ACS sequences coincide with two-block alternating minimization
sequences (`PaperLib.Optimization.IsTwoBlockAltMinSeq`) for `Function.curry J`. -/
theorem isACSSeqXZOn_univ_iff_isTwoBlockAltMinSeq (J : E₁ × E₂ → ℝ) (seq : ℕ → E₁ × E₂) :
    IsACSSeqXZOn J Set.univ Set.univ seq ↔
      IsTwoBlockAltMinSeq (Function.curry J) (fun k ↦ (seq k).1) (fun k ↦ (seq k).2) := by
  simp only [isACSSeqXZOn_iff, isACSStepXZOn_iff, isTwoBlockAltMinSeq_iff, Set.mem_univ,
    true_and, forall_const, Function.curry_apply, Prod.mk.eta, forall_and]

/-- Unconstrained `z`-then-`x` ACS sequences coincide with two-block alternating minimization
sequences (`PaperLib.Optimization.IsTwoBlockAltMinSeq`) for `Function.curry (J ∘ Prod.swap)` on the
swapped coordinate sequences. -/
theorem isACSSeqOn_univ_iff_isTwoBlockAltMinSeq_swap (J : E₁ × E₂ → ℝ) (seq : ℕ → E₁ × E₂) :
    IsACSSeqOn J Set.univ Set.univ seq ↔
      IsTwoBlockAltMinSeq (Function.curry (J ∘ Prod.swap))
        (fun k ↦ (seq k).2) (fun k ↦ (seq k).1) := by
  simp only [isACSSeqOn_iff, isACSStepZXOn_iff, isTwoBlockAltMinSeq_iff, Set.mem_univ,
    true_and, forall_const, Function.curry_apply, Function.comp_apply, Prod.swap_prod_mk,
    Prod.mk.eta, forall_and]

end BasicDefs

section ConvexAndStationaryDefs

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- A functional `J : E₁ × E₂ → ℝ` is biconvex on `X ×ˢ Z` if `x ↦ J(x, z)` is convex on `X`
for every `z ∈ Z` and `z ↦ J(x, z)` is convex on `Z` for every `x ∈ X`. -/
@[expose] def IsBiconvexOn (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) : Prop :=
  (∀ z ∈ Z, ConvexOn ℝ X (fun x ↦ J (x, z))) ∧
    (∀ x ∈ X, ConvexOn ℝ Z (fun z ↦ J (x, z)))

/-- Definitional unfolding of `PaperLib.Optimization.IsBiconvexOn`. -/
theorem isBiconvexOn_def (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) :
    IsBiconvexOn J X Z = ((∀ z ∈ Z, ConvexOn ℝ X (fun x ↦ J (x, z))) ∧
      (∀ x ∈ X, ConvexOn ℝ Z (fun z ↦ J (x, z)))) :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsBiconvexOn`. -/
@[grind =]
theorem isBiconvexOn_iff (J : E₁ × E₂ → ℝ) (X : Set E₁) (Z : Set E₂) :
    IsBiconvexOn J X Z ↔ (∀ z ∈ Z, ConvexOn ℝ X (fun x ↦ J (x, z))) ∧
      (∀ x ∈ X, ConvexOn ℝ Z (fun z ↦ J (x, z))) :=
  Iff.rfl

/-- Biconvexity of `J` on `X ×ˢ Z` is preserved under swapping coordinates to `(J ∘ Prod.swap)`
on `Z ×ˢ X`. -/
theorem IsBiconvexOn.swap {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂}
    (h : IsBiconvexOn J X Z) : IsBiconvexOn (J ∘ Prod.swap) Z X :=
  ⟨h.2, h.1⟩

/-- A point `p ∈ E₁ × E₂` is a stationary point of `J : E₁ × E₂ → ℝ` if its Fréchet derivative
at `p` vanishes (`fderiv ℝ J p = 0`). -/
@[expose] def IsStationaryPoint (J : E₁ × E₂ → ℝ) (p : E₁ × E₂) : Prop :=
  fderiv ℝ J p = 0

/-- Definitional unfolding of `PaperLib.Optimization.IsStationaryPoint`. -/
theorem isStationaryPoint_def (J : E₁ × E₂ → ℝ) (p : E₁ × E₂) :
    IsStationaryPoint J p = (fderiv ℝ J p = 0) :=
  rfl

/-- Characterization of `PaperLib.Optimization.IsStationaryPoint`. -/
@[simp, grind =]
theorem isStationaryPoint_iff (J : E₁ × E₂ → ℝ) (p : E₁ × E₂) :
    IsStationaryPoint J p ↔ fderiv ℝ J p = 0 :=
  Iff.rfl

end ConvexAndStationaryDefs

/-! ### Cluster-Point Limit Passage Helpers -/

section ClusterLimitHelpers

variable {α : Type*} [TopologicalSpace α]

private lemma tendsto_nhds_inf_map_of_continuousWithinAt {seq : ℕ → α} {S : Set α} {p : α}
    {f : α → ℝ} (hseq : ∀ᶠ n in Filter.atTop, seq n ∈ S) (hf : ContinuousWithinAt f S p) :
    Filter.Tendsto f (nhds p ⊓ Filter.map seq Filter.atTop) (nhds (f p)) :=
  hf.tendsto.mono_left (inf_le_inf_left (nhds p) (Filter.le_principal_iff.mpr hseq))

private lemma eq_of_mapClusterPt_of_tendsto {seq : ℕ → α} {S : Set α} {p : α} {f : α → ℝ}
    {v : ℝ} (hp : MapClusterPt p Filter.atTop seq) (hseq : ∀ᶠ n in Filter.atTop, seq n ∈ S)
    (hf : ContinuousWithinAt f S p)
    (htend : Filter.Tendsto (fun n ↦ f (seq n)) Filter.atTop (nhds v)) : f p = v := by
  have : (nhds p ⊓ Filter.map seq Filter.atTop).NeBot := hp
  exact tendsto_nhds_unique (tendsto_nhds_inf_map_of_continuousWithinAt hseq hf)
    ((Filter.tendsto_map'_iff.mpr htend).mono_left inf_le_right)

private lemma le_of_mapClusterPt_of_eventually_le {seq : ℕ → α} {S : Set α} {p : α}
    {f g : α → ℝ} (hp : MapClusterPt p Filter.atTop seq)
    (hseq : ∀ᶠ n in Filter.atTop, seq n ∈ S) (hf : ContinuousWithinAt f S p)
    (hg : ContinuousWithinAt g S p)
    (hle : ∀ᶠ n in Filter.atTop, f (seq n) ≤ g (seq n)) : f p ≤ g p := by
  have : (nhds p ⊓ Filter.map seq Filter.atTop).NeBot := hp
  exact le_of_tendsto_of_tendsto (tendsto_nhds_inf_map_of_continuousWithinAt hseq hf)
    (tendsto_nhds_inf_map_of_continuousWithinAt hseq hg)
    ((Filter.eventually_map.mpr hle).filter_mono inf_le_right)

private lemma le_of_mapClusterPt_of_tendsto_of_eventually_le {seq : ℕ → α} {S : Set α} {p : α}
    {a : ℕ → ℝ} {g : α → ℝ} {v : ℝ} (hp : MapClusterPt p Filter.atTop seq)
    (hseq : ∀ᶠ n in Filter.atTop, seq n ∈ S) (hg : ContinuousWithinAt g S p)
    (ha : Filter.Tendsto a Filter.atTop (nhds v))
    (hle : ∀ᶠ n in Filter.atTop, a n ≤ g (seq n)) : v ≤ g p := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hcg : ∀ᶠ n in Filter.atTop, (fun _ : α ↦ c) (seq n) ≤ g (seq n) := by
    filter_upwards [(tendsto_order.mp ha).1 c hc, hle] with n hn1 hn2
    exact hn1.le.trans hn2
  exact le_of_mapClusterPt_of_eventually_le hp hseq continuousWithinAt_const hg hcg

end ClusterLimitHelpers

/-! ### Gorski–Pfeuffer–Klamroth (2007) ACS Convergence Theorems -/

section TopologicalConvergence

variable {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]

/-- **Gorski–Pfeuffer–Klamroth ACS Convergence, Part 1**: for any eventual monotone ACS sequence
`seq` on `X ×ˢ Z` contained in a compact set `K` where `X` and `Z` are closed and `J` is
continuous on `X ×ˢ Z`, the objective values `n ↦ J (seq n)` are non-increasing and converge to
a finite limit, and `clusterSet seq` is nonempty. -/
theorem gorski_acs_part1 {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂} {seq : ℕ → E₁ × E₂}
    {K : Set (E₁ × E₂)} (hX : IsClosed X) (hZ : IsClosed Z) (hJ : ContinuousOn J (X ×ˢ Z))
    (hacs : IsEventuallyACSSeqOn J X Z seq) (hK : IsCompact K) (hseqK : ∀ n, seq n ∈ K) :
    Antitone (fun n ↦ J (seq n)) ∧
      (∃ v : ℝ, Filter.Tendsto (fun n ↦ J (seq n)) Filter.atTop (nhds v)) ∧
      (clusterSet seq).Nonempty := by
  refine ⟨hacs.2.1, ?_, clusterSet_nonempty_of_isCompact hK (Eventually.of_forall hseqK)⟩
  have hK' : IsCompact (K ∩ (X ×ˢ Z)) := hK.inter_right (hX.prod hZ)
  have hbdd : BddBelow (Set.range (fun n ↦ J (seq n))) := by
    refine (hK'.image_of_continuousOn (hJ.mono inter_subset_right)).bddBelow.mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨seq n, ⟨hseqK n, (hacs.1 n).1, (hacs.1 n).2⟩, rfl⟩
  exact ⟨⨅ n, J (seq n), tendsto_atTop_ciInf hacs.2.1 hbdd⟩

/-- Along an eventual monotone ACS sequence, the energy at every cluster point in
`clusterSet seq` equals the limit of `n ↦ J (seq n)`. -/
theorem eventuallyACS_eq_limit_of_mem_clusterSet {J : E₁ × E₂ → ℝ} {X : Set E₁}
    {Z : Set E₂} {seq : ℕ → E₁ × E₂} {v : ℝ} (hX : IsClosed X) (hZ : IsClosed Z)
    (hJ : ContinuousOn J (X ×ˢ Z)) (hacs : IsEventuallyACSSeqOn J X Z seq)
    (htend : Filter.Tendsto (fun n ↦ J (seq n)) Filter.atTop (nhds v))
    {p : E₁ × E₂} (hp : p ∈ clusterSet seq) : J p = v := by
  have hmem : ∀ n, seq n ∈ X ×ˢ Z := fun n ↦ ⟨(hacs.1 n).1, (hacs.1 n).2⟩
  have hpXZ : p ∈ X ×ˢ Z := clusterSet_subset_of_isClosed (hX.prod hZ) hmem hp
  exact eq_of_mapClusterPt_of_tendsto hp (Filter.Eventually.of_forall hmem) (hJ p hpXZ) htend

/-- **Gorski–Pfeuffer–Klamroth ACS Convergence, Part 2**: for any eventual monotone ACS sequence
`seq` on `X ×ˢ Z` contained in a compact set `K` where `X` and `Z` are closed and `J` is
continuous on `X ×ˢ Z`, every cluster point of `seq` is a partial optimum on `X ×ˢ Z`, and
all cluster points share the same objective value. -/
theorem gorski_acs_part2 {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂} {seq : ℕ → E₁ × E₂}
    {K : Set (E₁ × E₂)} (hX : IsClosed X) (hZ : IsClosed Z) (hJ : ContinuousOn J (X ×ˢ Z))
    (hacs : IsEventuallyACSSeqOn J X Z seq) (hK : IsCompact K) (hseqK : ∀ n, seq n ∈ K) :
    (∀ p ∈ clusterSet seq, IsPartialOptOn J X Z p) ∧
      (∀ p ∈ clusterSet seq, ∀ q ∈ clusterSet seq, J p = J q) := by
  obtain ⟨_, ⟨v, hv⟩, _⟩ := gorski_acs_part1 hX hZ hJ hacs hK hseqK
  have hmem : ∀ n, seq n ∈ X ×ˢ Z := fun n ↦ ⟨(hacs.1 n).1, (hacs.1 n).2⟩
  have hval : ∀ p ∈ clusterSet seq, J p = v := fun p hp ↦
    eventuallyACS_eq_limit_of_mem_clusterSet hX hZ hJ hacs hv hp
  refine ⟨fun p hp ↦ ?_, fun p hp q hq ↦ (hval p hp).trans (hval q hq).symm⟩
  have hpXZ : p ∈ X ×ˢ Z := clusterSet_subset_of_isClosed (hX.prod hZ) hmem hp
  obtain ⟨N, hN⟩ := hacs.2.2
  refine ⟨hpXZ.1, hpXZ.2, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · have hev_x : ∀ᶠ n in Filter.atTop, J (seq n) ≤ J (x, (seq n).2) := by
      rw [Filter.eventually_atTop]
      refine ⟨N + 1, fun m hm ↦ ?_⟩
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      exact (hN n (by omega)).2.2.2 x hx
    have hg_cont : ContinuousOn (fun w : E₁ × E₂ ↦ J (x, w.2)) (X ×ˢ Z) :=
      hJ.comp (continuous_const.prodMk continuous_snd).continuousOn (fun w hw ↦ ⟨hx, hw.2⟩)
    exact le_of_mapClusterPt_of_eventually_le (g := fun w : E₁ × E₂ ↦ J (x, w.2))
      hp (Filter.Eventually.of_forall hmem) (hJ p hpXZ) (hg_cont p hpXZ) hev_x
  · have hev_z : ∀ᶠ n in Filter.atTop, J (seq (n + 1)) ≤ J ((seq n).1, z) :=
      Filter.eventually_atTop.mpr ⟨N, fun n hn ↦
        ((hN n hn).2.2.2 (seq n).1 (hacs.1 n).1).trans ((hN n hn).2.2.1 z hz)⟩
    have hv_succ : Filter.Tendsto (fun n ↦ J (seq (n + 1))) Filter.atTop (nhds (J p)) := by
      rw [hval p hp]
      exact (Filter.tendsto_add_atTop_iff_nat 1).mpr hv
    have hg_cont : ContinuousOn (fun w : E₁ × E₂ ↦ J (w.1, z)) (X ×ˢ Z) :=
      hJ.comp (continuous_fst.prodMk continuous_const).continuousOn
        (fun w hw ↦ ⟨hw.1, hz⟩)
    exact le_of_mapClusterPt_of_tendsto_of_eventually_le (g := fun w : E₁ × E₂ ↦ J (w.1, z))
      hp (Filter.Eventually.of_forall hmem) (hg_cont p hpXZ) hv_succ hev_z

end TopologicalConvergence

section MetricConvergence

variable {E₁ E₂ : Type*} [MetricSpace E₁] [MetricSpace E₂]

/-- **Step-difference convergence of ACS under unique partial minimizers**: if `seq` is an
eventual monotone ACS sequence on `X ×ˢ Z` contained in a compact set `K`, `X` and `Z` are
closed, `J` is continuous on `X ×ˢ Z`, and at every cluster point `p = (x*, z*)` both partial
minimization problems `min_{x ∈ X} J(x, z*)` and `min_{z ∈ Z} J(x*, z)` have unique solutions,
then `dist (seq (n + 1)) (seq n) → 0` as `n → ∞`. -/
theorem gorski_acs_tendsto_succ_sub_zero {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂}
    {seq : ℕ → E₁ × E₂} {K : Set (E₁ × E₂)} (hX : IsClosed X) (hZ : IsClosed Z)
    (hJ : ContinuousOn J (X ×ˢ Z)) (hacs : IsEventuallyACSSeqOn J X Z seq)
    (hK : IsCompact K) (hseqK : ∀ n, seq n ∈ K)
    (huniqX : ∀ p ∈ clusterSet seq, HasUniqueXMinOn J X p.2)
    (huniqZ : ∀ p ∈ clusterSet seq, HasUniqueZMinOn J Z p.1) :
    Filter.Tendsto (fun n ↦ dist (seq (n + 1)) (seq n)) Filter.atTop (nhds 0) := by
  obtain ⟨hopt, hval_eq⟩ := gorski_acs_part2 hX hZ hJ hacs hK hseqK
  set K' := K ∩ (X ×ˢ Z)
  have hK' : IsCompact K' := hK.inter_right (hX.prod hZ)
  have hseqK' : ∀ n, seq n ∈ K' := fun n ↦ ⟨hseqK n, (hacs.1 n).1, (hacs.1 n).2⟩
  let pairSeq : ℕ → (E₁ × E₂) × (E₁ × E₂) := fun n ↦ (seq (n + 1), seq n)
  by_contra hnot
  have hfreq_eps : ∃ ε > 0, ∃ᶠ n in Filter.atTop, ε ≤ dist (seq (n + 1)) (seq n) := by
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hN⟩ := hnot
    refine ⟨ε, hε, Filter.frequently_atTop.mpr fun N ↦ ?_⟩
    obtain ⟨n, hn, hdist⟩ := hN N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hdist
    exact ⟨n, hn, hdist⟩
  obtain ⟨ε, hε, hfreq⟩ := hfreq_eps
  set D := (K' ×ˢ K') ∩ {w : (E₁ × E₂) × (E₁ × E₂) | ε ≤ dist w.1 w.2}
  have hD_compact : IsCompact D :=
    (hK'.prod hK').inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hfreqD : ∃ᶠ n in Filter.atTop, pairSeq n ∈ D :=
    hfreq.mono fun n hn ↦ ⟨⟨hseqK' (n + 1), hseqK' n⟩, hn⟩
  obtain ⟨⟨q, p⟩, ⟨_, hqp_dist⟩, hqp_cl⟩ := hD_compact.exists_mapClusterPt_of_frequently hfreqD
  have hp_acc : p ∈ clusterSet seq :=
    hqp_cl.continuousAt_comp continuous_snd.continuousAt
  have hq_acc : q ∈ clusterSet seq := by
    rw [← clusterSet_add_one seq]
    exact hqp_cl.continuousAt_comp continuous_fst.continuousAt
  have hp_opt : IsPartialOptOn J X Z p := hopt p hp_acc
  have hq_opt : IsPartialOptOn J X Z q := hopt q hq_acc
  have hJ_qp : J q = J p := hval_eq q hq_acc p hp_acc
  set S₂ : Set ((E₁ × E₂) × (E₁ × E₂)) := (X ×ˢ Z) ×ˢ (X ×ˢ Z)
  have hpair_mem : ∀ n, pairSeq n ∈ S₂ := fun n ↦
    ⟨⟨(hacs.1 (n + 1)).1, (hacs.1 (n + 1)).2⟩, ⟨(hacs.1 n).1, (hacs.1 n).2⟩⟩
  have hqp_S₂ : (q, p) ∈ S₂ := ⟨⟨hq_opt.1, hq_opt.2.1⟩, ⟨hp_opt.1, hp_opt.2.1⟩⟩
  have hmid_cont : ContinuousOn (fun w : (E₁ × E₂) × (E₁ × E₂) ↦ J (w.2.1, w.1.2)) S₂ :=
    hJ.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)).continuousOn
      (fun w hw ↦ ⟨hw.2.1, hw.1.2⟩)
  have hfst_cont : ContinuousOn (fun w : (E₁ × E₂) × (E₁ × E₂) ↦ J w.1) S₂ :=
    hJ.comp continuous_fst.continuousOn (fun w hw ↦ hw.1)
  obtain ⟨N, hN⟩ := hacs.2.2
  have hq_le_mid : J q ≤ J (p.1, q.2) := by
    have hev : ∀ᶠ n in Filter.atTop,
        J (pairSeq n).1 ≤ J ((pairSeq n).2.1, (pairSeq n).1.2) :=
      Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ (hN n hn).2.2.2 (seq n).1 (hacs.1 n).1⟩
    exact le_of_mapClusterPt_of_eventually_le
      (f := fun w : (E₁ × E₂) × (E₁ × E₂) ↦ J w.1)
      (g := fun w : (E₁ × E₂) × (E₁ × E₂) ↦ J (w.2.1, w.1.2))
      hqp_cl (Filter.Eventually.of_forall hpair_mem)
      (hfst_cont (q, p) hqp_S₂) (hmid_cont (q, p) hqp_S₂) hev
  have hmid_le_z : ∀ z ∈ Z, J (p.1, q.2) ≤ J (p.1, z) := by
    intro z hz
    have hz_cont : ContinuousOn (fun w : (E₁ × E₂) × (E₁ × E₂) ↦ J (w.2.1, z)) S₂ :=
      hJ.comp ((continuous_fst.comp continuous_snd).prodMk continuous_const).continuousOn
        (fun w hw ↦ ⟨hw.2.1, hz⟩)
    have hev : ∀ᶠ n in Filter.atTop,
        J ((pairSeq n).2.1, (pairSeq n).1.2) ≤ J ((pairSeq n).2.1, z) :=
      Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ (hN n hn).2.2.1 z hz⟩
    exact le_of_mapClusterPt_of_eventually_le
      (f := fun w : (E₁ × E₂) × (E₁ × E₂) ↦ J (w.2.1, w.1.2))
      (g := fun w : (E₁ × E₂) × (E₁ × E₂) ↦ J (w.2.1, z))
      hqp_cl (Filter.Eventually.of_forall hpair_mem)
      (hmid_cont (q, p) hqp_S₂) (hz_cont (q, p) hqp_S₂) hev
  have hq2_eq_p2 : q.2 = p.2 := by
    refine (huniqZ p hp_acc).eq_of_isMin ⟨hq_opt.2.1, hmid_le_z⟩ ⟨hp_opt.2.1, fun z hz ↦ ?_⟩
    exact (hp_opt.2.2.2 z hz).trans (by linarith [hq_le_mid, hmid_le_z p.2 hp_opt.2.1])
  have hq1_eq_p1 : q.1 = p.1 := by
    refine (huniqX p hp_acc).eq_of_isMin ⟨hq_opt.1, fun x hx ↦ ?_⟩ ⟨hp_opt.1, hp_opt.2.2.1⟩
    have h1 : J (q.1, p.2) = J q := by rw [← hq2_eq_p2]
    rw [h1, hJ_qp]
    exact hp_opt.2.2.1 x hx
  have hqp_eq : q = p := Prod.ext hq1_eq_p1 hq2_eq_p2
  change ε ≤ dist q p at hqp_dist
  rw [hqp_eq, dist_self] at hqp_dist
  linarith

/-- **Gorski–Pfeuffer–Klamroth ACS Convergence, Part 3(a)**: if `seq` is an eventual monotone ACS
sequence on `X ×ˢ Z` contained in a compact set `K`, `X` and `Z` are closed, `J` is continuous on
`X ×ˢ Z`, and at every cluster point `p = (x*, z*)` both partial minimization subproblems have
unique solutions, then `clusterSet seq` is connected and compact. -/
theorem gorski_acs_part3_connected_compact {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂}
    {seq : ℕ → E₁ × E₂} {K : Set (E₁ × E₂)} (hX : IsClosed X) (hZ : IsClosed Z)
    (hJ : ContinuousOn J (X ×ˢ Z)) (hacs : IsEventuallyACSSeqOn J X Z seq)
    (hK : IsCompact K) (hseqK : ∀ n, seq n ∈ K)
    (huniqX : ∀ p ∈ clusterSet seq, HasUniqueXMinOn J X p.2)
    (huniqZ : ∀ p ∈ clusterSet seq, HasUniqueZMinOn J Z p.1) :
    IsConnected (clusterSet seq) ∧ IsCompact (clusterSet seq) :=
  ⟨isConnected_clusterSet_of_isCompact_of_tendsto_dist_succ hK (Eventually.of_forall hseqK)
    (gorski_acs_tendsto_succ_sub_zero hX hZ hJ hacs hK hseqK huniqX huniqZ),
   isCompact_clusterSet_of_isCompact hK (Eventually.of_forall hseqK)⟩

end MetricConvergence

/-! ### Stationarity of Interior Partial Optima and Full ACS Convergence Theorems -/

section PartialFDeriv

/-- If `p ∈ interior (X ×ˢ Z)` is a partial optimum of `J` on `X ×ˢ Z`, then the partial Fréchet
derivative of `x ↦ J(x, p.2)` at `p.1` vanishes. -/
theorem fderiv_fst_eq_zero_of_isPartialOptOn {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace E₂]
    {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂}
    {p : E₁ × E₂} (hopt : IsPartialOptOn J X Z p) (hint : p ∈ interior (X ×ˢ Z)) :
    fderiv ℝ (fun x ↦ J (x, p.2)) p.1 = 0 := by
  rw [interior_prod_eq, mem_prod] at hint
  have hloc : IsLocalMin (fun x ↦ J (x, p.2)) p.1 :=
    Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp hint.1) hopt.2.2.1
  exact hloc.fderiv_eq_zero

/-- If `p ∈ interior (X ×ˢ Z)` is a partial optimum of `J` on `X ×ˢ Z`, then the partial Fréchet
derivative of `z ↦ J(p.1, z)` at `p.2` vanishes. -/
theorem fderiv_snd_eq_zero_of_isPartialOptOn {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂}
    {p : E₁ × E₂} (hopt : IsPartialOptOn J X Z p) (hint : p ∈ interior (X ×ˢ Z)) :
    fderiv ℝ (fun z ↦ J (p.1, z)) p.2 = 0 := by
  rw [interior_prod_eq, mem_prod] at hint
  have hloc : IsLocalMin (fun z ↦ J (p.1, z)) p.2 :=
    Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp hint.2) hopt.2.2.2
  exact hloc.fderiv_eq_zero

end PartialFDeriv

section NormedConvergence

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Every partial optimum `p ∈ interior (X ×ˢ Z)` at which `J` is Fréchet differentiable is a
stationary point of `J` (`fderiv ℝ J p = 0`). -/
theorem isStationaryPoint_of_isPartialOptOn {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂}
    {p : E₁ × E₂} (hopt : IsPartialOptOn J X Z p) (hint : p ∈ interior (X ×ˢ Z))
    (hdiff : DifferentiableAt ℝ J p) :
    IsStationaryPoint J p := by
  rw [isStationaryPoint_iff]
  have h1 : (fderiv ℝ J p).comp (ContinuousLinearMap.inl ℝ E₁ E₂) = 0 := by
    rw [← (hdiff.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv]
    exact fderiv_fst_eq_zero_of_isPartialOptOn hopt hint
  have h2 : (fderiv ℝ J p).comp (ContinuousLinearMap.inr ℝ E₁ E₂) = 0 := by
    rw [← (hdiff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv]
    exact fderiv_snd_eq_zero_of_isPartialOptOn hopt hint
  ext v
  · exact DFunLike.congr_fun h1 v
  · exact DFunLike.congr_fun h2 v

/-- Every unconstrained partial optimum `p` at which `J` is Fréchet differentiable is a stationary
point of `J`. -/
theorem isStationaryPoint_of_isPartialOpt {J : E₁ × E₂ → ℝ} {p : E₁ × E₂}
    (hopt : IsPartialOpt J p) (hdiff : DifferentiableAt ℝ J p) :
    IsStationaryPoint J p :=
  isStationaryPoint_of_isPartialOptOn ((isPartialOptOn_univ_iff J p).mpr hopt) (by simp) hdiff

/-- **First-order convexity inequality**: if `f : E₁ → ℝ` is convex on `X` and Fréchet
differentiable at `x ∈ X`, then `f x + fderiv ℝ f x (y - x) ≤ f y` for all `y ∈ X`. -/
theorem convexOn_add_fderiv_le {f : E₁ → ℝ} {X : Set E₁} {x y : E₁}
    (hconv : ConvexOn ℝ X f) (hx : x ∈ X) (hy : y ∈ X) (hdiff : DifferentiableAt ℝ f x) :
    f x + fderiv ℝ f x (y - x) ≤ f y := by
  let g : ℝ →ᵃ[ℝ] E₁ := AffineMap.lineMap x y
  have hg_apply : ∀ t : ℝ, g t = x + t • (y - x) := fun t ↦ by
    simp only [g, AffineMap.lineMap_apply_module, sub_smul, smul_sub, one_smul]
    abel
  have hmaps : MapsTo g (Set.Icc (0 : ℝ) 1) X := by
    intro t ht
    have hmem : g t ∈ segment ℝ x y := by
      rw [segment_eq_image_lineMap]
      exact ⟨t, ht, rfl⟩
    exact hconv.1.segment_subset hx hy hmem
  have hconv_1d : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (f ∘ g) :=
    (hconv.comp_affineMap g).subset hmaps (convex_Icc 0 1)
  have hderiv_g : HasDerivAt g (y - x) 0 := by
    have hgev : (g : ℝ → E₁) = fun t : ℝ ↦ x + t • (y - x) := funext hg_apply
    rw [hgev]
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    rwa [one_smul] at h1
  have hg0 : g 0 = x := by simp [g]
  have hg1 : g 1 = y := by simp [g]
  have hfx : HasFDerivAt f (fderiv ℝ f x) (g 0) := hg0.symm ▸ hdiff.hasFDerivAt
  have hderiv_fg : HasDerivAt (f ∘ g) (fderiv ℝ f x (y - x)) 0 :=
    hfx.comp_hasDerivAt 0 hderiv_g
  have hslope := hconv_1d.le_slope_of_hasDerivAt
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one hderiv_fg
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, hg1, hg0, sub_zero, div_one]
    at hslope
  linarith

/-- If `J` is biconvex on `X ×ˢ Z` and differentiable at `p ∈ X ×ˢ Z`, then any stationary point
`p` is a partial optimum of `J` on `X ×ˢ Z`. -/
theorem isPartialOptOn_of_isStationaryPoint_of_isBiconvexOn {J : E₁ × E₂ → ℝ} {X : Set E₁}
    {Z : Set E₂} {p : E₁ × E₂} (hbiconvex : IsBiconvexOn J X Z) (hpX : p.1 ∈ X) (hpZ : p.2 ∈ Z)
    (hdiff : DifferentiableAt ℝ J p) (hstat : IsStationaryPoint J p) :
    IsPartialOptOn J X Z p := by
  rw [isStationaryPoint_iff] at hstat
  have hdiff1 : HasFDerivAt (fun x ↦ J (x, p.2))
      ((fderiv ℝ J p).comp (ContinuousLinearMap.inl ℝ E₁ E₂)) p.1 :=
    hdiff.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)
  have hdiff2 : HasFDerivAt (fun z ↦ J (p.1, z))
      ((fderiv ℝ J p).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) p.2 :=
    hdiff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  have hf1 : fderiv ℝ (fun x ↦ J (x, p.2)) p.1 = 0 := by
    rw [hdiff1.fderiv, hstat, ContinuousLinearMap.zero_comp]
  have hf2 : fderiv ℝ (fun z ↦ J (p.1, z)) p.2 = 0 := by
    rw [hdiff2.fderiv, hstat, ContinuousLinearMap.zero_comp]
  refine ⟨hpX, hpZ, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · have hle := convexOn_add_fderiv_le (hbiconvex.1 p.2 hpZ) hpX hx hdiff1.differentiableAt
    simpa [hf1] using hle
  · have hle := convexOn_add_fderiv_le (hbiconvex.2 p.1 hpX) hpZ hz hdiff2.differentiableAt
    simpa [hf2] using hle

/-- For a functional `J` that is biconvex on `X ×ˢ Z` and differentiable at `p ∈ interior (X ×ˢ Z)`,
`p` is a partial optimum on `X ×ˢ Z` if and only if `p` is a stationary point of `J`. -/
theorem isPartialOptOn_iff_isStationaryPoint_of_isBiconvexOn {J : E₁ × E₂ → ℝ} {X : Set E₁}
    {Z : Set E₂} {p : E₁ × E₂} (hbiconvex : IsBiconvexOn J X Z)
    (hint : p ∈ interior (X ×ˢ Z)) (hdiff : DifferentiableAt ℝ J p) :
    IsPartialOptOn J X Z p ↔ IsStationaryPoint J p := by
  have hpXZ : p ∈ X ×ˢ Z := interior_subset hint
  exact ⟨fun hopt ↦ isStationaryPoint_of_isPartialOptOn hopt hint hdiff,
    fun hstat ↦ isPartialOptOn_of_isStationaryPoint_of_isBiconvexOn hbiconvex hpXZ.1 hpXZ.2
      hdiff hstat⟩

/-- **Gorski–Pfeuffer–Klamroth ACS Convergence, Part 3(b)**: every cluster point of an
eventual monotone ACS sequence `seq` on `X ×ˢ Z` that lies in `interior (X ×ˢ Z)` and at which `J`
is differentiable is a stationary point of `J`. -/
theorem gorski_acs_part3_stationary {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂}
    {seq : ℕ → E₁ × E₂} {K : Set (E₁ × E₂)} (hX : IsClosed X) (hZ : IsClosed Z)
    (hJ : ContinuousOn J (X ×ˢ Z)) (hacs : IsEventuallyACSSeqOn J X Z seq)
    (hK : IsCompact K) (hseqK : ∀ n, seq n ∈ K)
    {p : E₁ × E₂} (hp : p ∈ clusterSet seq) (hint : p ∈ interior (X ×ˢ Z))
    (hdiff : DifferentiableAt ℝ J p) :
    IsStationaryPoint J p :=
  isStationaryPoint_of_isPartialOptOn ((gorski_acs_part2 hX hZ hJ hacs hK hseqK).1 p hp) hint hdiff

/-- **Convergence of Alternate Convex Search (Gorski–Pfeuffer–Klamroth 2007, Theorem 4.9 and
Corollary 4.10)** for eventual monotone ACS sequences: if `X ⊆ E₁` and `Z ⊆ E₂` are closed sets,
`J : E₁ × E₂ → ℝ` is differentiable and biconvex on `X ×ˢ Z`, `seq` is an eventual monotone ACS
sequence contained in a compact set `K`, and at each cluster point `(x*, z*)` both partial
minimization subproblems have unique solutions, then:
1. `n ↦ J (seq n)` converges monotonically and `clusterSet seq` is nonempty;
2. all cluster points are partial optima on `X ×ˢ Z` with the same objective value;
3. `clusterSet seq` is connected and compact, and all cluster points in `interior (X ×ˢ Z)` are
   stationary points of `J`. -/
theorem gorski_acs_convergence {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂}
    {seq : ℕ → E₁ × E₂} {K : Set (E₁ × E₂)} (hX : IsClosed X) (hZ : IsClosed Z)
    (hdiff : Differentiable ℝ J) (hbiconvex : IsBiconvexOn J X Z)
    (hacs : IsEventuallyACSSeqOn J X Z seq) (hK : IsCompact K) (hseqK : ∀ n, seq n ∈ K)
    (huniqX : ∀ p ∈ clusterSet seq, HasUniqueXMinOn J X p.2)
    (huniqZ : ∀ p ∈ clusterSet seq, HasUniqueZMinOn J Z p.1) :
    Antitone (fun n ↦ J (seq n)) ∧
      (∃ v : ℝ, Filter.Tendsto (fun n ↦ J (seq n)) Filter.atTop (nhds v)) ∧
      (clusterSet seq).Nonempty ∧ (∀ p ∈ clusterSet seq, IsPartialOptOn J X Z p) ∧
      (∀ p ∈ clusterSet seq, ∀ q ∈ clusterSet seq, J p = J q) ∧
      IsConnected (clusterSet seq) ∧ IsCompact (clusterSet seq) ∧
      (∀ p ∈ clusterSet seq, p ∈ interior (X ×ˢ Z) → IsStationaryPoint J p) := by
  have hJ : ContinuousOn J (X ×ˢ Z) := hdiff.continuous.continuousOn
  obtain ⟨hanti, hv, hne⟩ := gorski_acs_part1 hX hZ hJ hacs hK hseqK
  obtain ⟨hopt, hval⟩ := gorski_acs_part2 hX hZ hJ hacs hK hseqK
  obtain ⟨hconn, hcomp⟩ :=
    gorski_acs_part3_connected_compact hX hZ hJ hacs hK hseqK huniqX huniqZ
  exact ⟨hanti, hv, hne, hopt, hval, hconn, hcomp, fun p hp hint ↦
    (isPartialOptOn_iff_isStationaryPoint_of_isBiconvexOn hbiconvex hint (hdiff p)).mp
      (hopt p hp)⟩

/-- **Convergence of `x`-then-`z` Alternate Convex Search** for `IsACSSeqXZOn J X Z seq`. -/
theorem gorski_acs_convergence_xz {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂}
    {seq : ℕ → E₁ × E₂} {K : Set (E₁ × E₂)} (hX : IsClosed X) (hZ : IsClosed Z)
    (hdiff : Differentiable ℝ J) (hbiconvex : IsBiconvexOn J X Z)
    (hacs : IsACSSeqXZOn J X Z seq) (hK : IsCompact K) (hseqK : ∀ n, seq n ∈ K)
    (huniqX : ∀ p ∈ clusterSet seq, HasUniqueXMinOn J X p.2)
    (huniqZ : ∀ p ∈ clusterSet seq, HasUniqueZMinOn J Z p.1) :
    Antitone (fun n ↦ J (seq n)) ∧
      (∃ v : ℝ, Filter.Tendsto (fun n ↦ J (seq n)) Filter.atTop (nhds v)) ∧
      (clusterSet seq).Nonempty ∧ (∀ p ∈ clusterSet seq, IsPartialOptOn J X Z p) ∧
      (∀ p ∈ clusterSet seq, ∀ q ∈ clusterSet seq, J p = J q) ∧
      IsConnected (clusterSet seq) ∧ IsCompact (clusterSet seq) ∧
      (∀ p ∈ clusterSet seq, p ∈ interior (X ×ˢ Z) → IsStationaryPoint J p) := by
  let seq' : ℕ → E₂ × E₁ := fun n ↦ (seq n).swap
  let J' : E₂ × E₁ → ℝ := J ∘ Prod.swap
  have hacs' : IsEventuallyACSSeqOn J' Z X seq' := hacs.swap.isEventuallyACSSeqOn
  have hK' : IsCompact (Prod.swap '' K) := hK.image continuous_swap
  have hseqK' : ∀ n, seq' n ∈ Prod.swap '' K := fun n ↦ ⟨seq n, hseqK n, rfl⟩
  have hJ' : ContinuousOn J' (Z ×ˢ X) := (hdiff.continuous.comp continuous_swap).continuousOn
  have hacc_swap :
      ∀ q : E₂ × E₁, q ∈ clusterSet seq' ↔ q.swap ∈ clusterSet seq := fun q ↦ by
    refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
    · have h1 := hq.continuousAt_comp continuous_swap.continuousAt
      have hfun : (Prod.swap ∘ seq') = seq := by ext n <;> rfl
      rwa [hfun] at h1
    · simpa [seq', Function.comp_def] using hq.continuousAt_comp continuous_swap.continuousAt
  have huniqZ' : ∀ q ∈ clusterSet seq', HasUniqueXMinOn J' Z q.2 := fun q hq ↦
    huniqZ q.swap ((hacc_swap q).mp hq)
  have huniqX' : ∀ q ∈ clusterSet seq', HasUniqueZMinOn J' X q.1 := fun q hq ↦
    huniqX q.swap ((hacc_swap q).mp hq)
  obtain ⟨hanti, hv, _⟩ := gorski_acs_part1 hZ hX hJ' hacs' hK' hseqK'
  obtain ⟨hopt', hval'⟩ := gorski_acs_part2 hZ hX hJ' hacs' hK' hseqK'
  obtain ⟨hconn', hcomp'⟩ :=
    gorski_acs_part3_connected_compact hZ hX hJ' hacs' hK' hseqK' huniqZ' huniqX'
  have himg : Prod.swap '' clusterSet seq' = clusterSet seq := by
    ext p
    simp only [mem_image, hacc_swap]
    exact ⟨fun ⟨_, hq, hqp⟩ ↦ hqp ▸ hq, fun hp ↦ ⟨p.swap, by simpa using hp, Prod.swap_swap p⟩⟩
  have hopt : ∀ p ∈ clusterSet seq, IsPartialOptOn J X Z p := fun p hp ↦ by
    have h := hopt' p.swap ((hacc_swap p.swap).mpr (by simpa using hp))
    exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
  refine ⟨hanti, hv, clusterSet_nonempty_of_isCompact hK (Eventually.of_forall hseqK), hopt,
    fun p hp q hq ↦ hval' p.swap ((hacc_swap p.swap).mpr (by simpa using hp))
      q.swap ((hacc_swap q.swap).mpr (by simpa using hq)),
    himg ▸ hconn'.image _ continuous_swap.continuousOn, himg ▸ hcomp'.image continuous_swap,
    fun p hp hint ↦ (isPartialOptOn_iff_isStationaryPoint_of_isBiconvexOn hbiconvex hint
      (hdiff p)).mp (hopt p hp)⟩

/-- **Non-biconvex ACS stationarity and cluster-point theorem**: if `J : E₁ × E₂ → ℝ` is
differentiable (without assuming convexity in `z`), `seq` is an eventual monotone ACS sequence on
`Set.univ ×ˢ Set.univ` contained in a compact set `K`, and at every cluster point `p = (x*, z*)`
both partial minimizers are unique, then:
1. `n ↦ J (seq n)` converges monotonically and `clusterSet seq` is nonempty;
2. every cluster point is a global partial optimum (`IsPartialOpt J p`) and a stationary point
   (`IsStationaryPoint J p`), and all cluster points share the same objective value;
3. `dist (seq (n + 1)) (seq n) → 0`, and `clusterSet seq` is connected and compact. -/
theorem acs_stationary_of_non_biconvex {J : E₁ × E₂ → ℝ} {seq : ℕ → E₁ × E₂}
    {K : Set (E₁ × E₂)} (hdiff : Differentiable ℝ J)
    (hacs : IsEventuallyACSSeqOn J Set.univ Set.univ seq)
    (hK : IsCompact K) (hseqK : ∀ n, seq n ∈ K)
    (huniqX : ∀ p ∈ clusterSet seq, HasUniqueXMinOn J Set.univ p.2)
    (huniqZ : ∀ p ∈ clusterSet seq, HasUniqueZMinOn J Set.univ p.1) :
    Antitone (fun n ↦ J (seq n)) ∧
      (∃ v : ℝ, Filter.Tendsto (fun n ↦ J (seq n)) Filter.atTop (nhds v)) ∧
      (clusterSet seq).Nonempty ∧ (∀ p ∈ clusterSet seq, IsPartialOpt J p) ∧
      (∀ p ∈ clusterSet seq, IsStationaryPoint J p) ∧
      (∀ p ∈ clusterSet seq, ∀ q ∈ clusterSet seq, J p = J q) ∧
      Filter.Tendsto (fun n ↦ dist (seq (n + 1)) (seq n)) Filter.atTop (nhds 0) ∧
      IsConnected (clusterSet seq) ∧ IsCompact (clusterSet seq) := by
  have hJ : ContinuousOn J (Set.univ ×ˢ Set.univ) := hdiff.continuous.continuousOn
  obtain ⟨hanti, hv, hne⟩ := gorski_acs_part1 isClosed_univ isClosed_univ hJ hacs hK hseqK
  obtain ⟨hoptOn, hval⟩ := gorski_acs_part2 isClosed_univ isClosed_univ hJ hacs hK hseqK
  have hopt : ∀ p ∈ clusterSet seq, IsPartialOpt J p := fun p hp ↦
    (isPartialOptOn_univ_iff J p).mp (hoptOn p hp)
  have hstep :=
    gorski_acs_tendsto_succ_sub_zero isClosed_univ isClosed_univ hJ hacs hK hseqK huniqX huniqZ
  obtain ⟨hconn, hcomp⟩ :=
    gorski_acs_part3_connected_compact isClosed_univ isClosed_univ hJ hacs hK hseqK huniqX huniqZ
  refine ⟨hanti, hv, hne, hopt, fun p hp ↦ isStationaryPoint_of_isPartialOpt (hopt p hp) (hdiff p),
    hval, hstep, hconn, hcomp⟩

/-- **Unconstrained biconvex ACS convergence**: specialization of Gorski–Pfeuffer–Klamroth ACS
convergence (`gorski_acs_convergence`) to unconstrained biconvex minimization on `E₁ × E₂`. -/
theorem gorski_acs_convergence_univ {J : E₁ × E₂ → ℝ} {seq : ℕ → E₁ × E₂}
    {K : Set (E₁ × E₂)} (hdiff : Differentiable ℝ J)
    (hbiconvex : IsBiconvexOn J Set.univ Set.univ)
    (hacs : IsACSSeqOn J Set.univ Set.univ seq)
    (hK : IsCompact K) (hseqK : ∀ n, seq n ∈ K)
    (huniqX : ∀ p ∈ clusterSet seq, HasUniqueXMinOn J Set.univ p.2)
    (huniqZ : ∀ p ∈ clusterSet seq, HasUniqueZMinOn J Set.univ p.1) :
    Antitone (fun n ↦ J (seq n)) ∧
      (∃ v : ℝ, Filter.Tendsto (fun n ↦ J (seq n)) Filter.atTop (nhds v)) ∧
      (clusterSet seq).Nonempty ∧ (∀ p ∈ clusterSet seq, IsPartialOpt J p) ∧
      (∀ p ∈ clusterSet seq, IsStationaryPoint J p) ∧
      (∀ p ∈ clusterSet seq, ∀ q ∈ clusterSet seq, J p = J q) ∧
      IsConnected (clusterSet seq) ∧ IsCompact (clusterSet seq) := by
  obtain ⟨hanti, hv, hne, hoptOn, hval, hconn, hcomp, hstat⟩ :=
    gorski_acs_convergence isClosed_univ isClosed_univ hdiff hbiconvex
      hacs.isEventuallyACSSeqOn hK hseqK huniqX huniqZ
  exact ⟨hanti, hv, hne, fun p hp ↦ (isPartialOptOn_univ_iff J p).mp (hoptOn p hp),
    fun p hp ↦ hstat p hp (by simp), hval, hconn, hcomp⟩

end NormedConvergence

/-! ### Concrete Active and Non-Biconvex Sharpness Witnesses -/

section Witnesses

private lemma quad_continuous :
    Continuous (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2) := by
  continuity

private lemma quad_convex_fst (z : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2 - x * z + z ^ 2) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff : (a * (x₁ ^ 2 - x₁ * z + z ^ 2) + b * (x₂ ^ 2 - x₂ * z + z ^ 2)) -
      ((a * x₁ + b * x₂) ^ 2 - (a * x₁ + b * x₂) * z + z ^ 2) =
      a * b * (x₁ - x₂) ^ 2 := by
    have ha' : a = 1 - b := by linarith
    rw [ha']
    ring
  have hnn : 0 ≤ a * b * (x₁ - x₂) ^ 2 := by positivity
  linarith

/-- **Active Biconvex ACS Witness**: for `J (x, z) = x ^ 2 - x * z + z ^ 2` on `ℝ × ℝ`, `J` is
differentiable, biconvex, has unique partial minimizers, and for any `x₀ ≠ 0`, the `z`-then-`x`
ACS trajectory `x_n = (4⁻¹)^n * x₀`, `z_n = 2 * (4⁻¹)^n * x₀` (with `z_0 = 2 * x₀`) satisfies all
hypotheses of `PaperLib.Optimization.gorski_acs_convergence_univ` and has cluster set `{(0, 0)}`. -/
private theorem acs_coupled_quad_witness (x₀ : ℝ) :
    let J : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2
    let seq : ℕ → ℝ × ℝ := fun n ↦ ((4⁻¹ : ℝ) ^ n * x₀, 2 * ((4⁻¹ : ℝ) ^ n * x₀))
    Differentiable ℝ J ∧
      IsBiconvexOn J Set.univ Set.univ ∧
      IsACSSeqOn J Set.univ Set.univ seq ∧
      (∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ n, seq n ∈ K) ∧
      (∀ p ∈ clusterSet seq, HasUniqueXMinOn J Set.univ p.2) ∧
      (∀ p ∈ clusterSet seq, HasUniqueZMinOn J Set.univ p.1) ∧
      clusterSet seq = {(0, 0)} := by
  intro J seq
  have hdiff : Differentiable ℝ J := by
    change Differentiable ℝ (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2)
    exact ((differentiable_fst.pow 2).sub
      (differentiable_fst.mul differentiable_snd)).add (differentiable_snd.pow 2)
  have hbi : IsBiconvexOn J Set.univ Set.univ := by
    rw [isBiconvexOn_iff]
    refine ⟨fun z _ ↦ quad_convex_fst z, fun x _ ↦ ?_⟩
    have hfun : (fun z : ℝ ↦ x ^ 2 - x * z + z ^ 2) =
        fun z : ℝ ↦ z ^ 2 - z * x + x ^ 2 := by ext z; ring
    rw [hfun]
    exact quad_convex_fst x
  have hacs : IsACSSeqOn J Set.univ Set.univ seq := by
    rw [isACSSeqOn_iff]
    refine ⟨Set.mem_univ _, Set.mem_univ _, fun n ↦ ?_⟩
    rw [isACSStepZXOn_iff]
    refine ⟨Set.mem_univ _, Set.mem_univ _, fun z _ ↦ ?_, fun x _ ↦ ?_⟩
    · have hsq : J ((seq n).1, z) - J ((seq n).1, (seq (n + 1)).2) =
          (z - (seq (n + 1)).2) ^ 2 := by
        dsimp [J, seq]
        rw [pow_succ]
        ring
      nlinarith [sq_nonneg (z - (seq (n + 1)).2)]
    · have hsq : J (x, (seq (n + 1)).2) - J ((seq (n + 1)).1, (seq (n + 1)).2) =
          (x - (seq (n + 1)).1) ^ 2 := by
        dsimp [J, seq]
        ring
      nlinarith [hsq, sq_nonneg (x - (seq (n + 1)).1)]
  have hK : ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ n, seq n ∈ K := by
    let R : ℝ := 2 * |x₀|
    refine ⟨Set.Icc (-R) R ×ˢ Set.Icc (-R) R, isCompact_Icc.prod isCompact_Icc, fun n ↦ ?_⟩
    have hpow_le : (4⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hpow_nn : 0 ≤ (4⁻¹ : ℝ) ^ n := by positivity
    have h1 : |(4⁻¹ : ℝ) ^ n * x₀| ≤ R := by
      rw [abs_mul, abs_of_nonneg hpow_nn]
      nlinarith [abs_nonneg x₀]
    have h2 : |2 * ((4⁻¹ : ℝ) ^ n * x₀)| ≤ R := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hpow_nn]
      nlinarith [abs_nonneg x₀]
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have huniqX : ∀ p ∈ clusterSet seq, HasUniqueXMinOn J Set.univ p.2 := fun p _ ↦ by
    rw [hasUniqueXMinOn_iff]
    refine ⟨2⁻¹ * p.2, ⟨Set.mem_univ _, fun x' _ ↦ ?_⟩, fun x ⟨_, hx⟩ ↦ ?_⟩
    · have hid : J (x', p.2) - J (2⁻¹ * p.2, p.2) = (x' - 2⁻¹ * p.2) ^ 2 := by
        dsimp [J]; ring
      nlinarith [sq_nonneg (x' - 2⁻¹ * p.2)]
    · have hle := hx (2⁻¹ * p.2) (Set.mem_univ _)
      have hid : J (x, p.2) - J (2⁻¹ * p.2, p.2) = (x - 2⁻¹ * p.2) ^ 2 := by
        dsimp [J]; ring
      have hzero : (x - 2⁻¹ * p.2) ^ 2 ≤ 0 := by linarith
      linarith [sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))]
  have huniqZ : ∀ p ∈ clusterSet seq, HasUniqueZMinOn J Set.univ p.1 := fun p _ ↦ by
    rw [hasUniqueZMinOn_iff]
    refine ⟨2⁻¹ * p.1, ⟨Set.mem_univ _, fun z' _ ↦ ?_⟩, fun z ⟨_, hz⟩ ↦ ?_⟩
    · have hid : J (p.1, z') - J (p.1, 2⁻¹ * p.1) = (z' - 2⁻¹ * p.1) ^ 2 := by
        dsimp [J]; ring
      nlinarith [sq_nonneg (z' - 2⁻¹ * p.1)]
    · have hle := hz (2⁻¹ * p.1) (Set.mem_univ _)
      have hid : J (p.1, z) - J (p.1, 2⁻¹ * p.1) = (z - 2⁻¹ * p.1) ^ 2 := by
        dsimp [J]; ring
      have hzero : (z - 2⁻¹ * p.1) ^ 2 ≤ 0 := by linarith
      linarith [sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))]
  have hlim : Filter.Tendsto seq Filter.atTop (𝓝 (0, 0)) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (4⁻¹ : ℝ) ^ n) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hfst : Filter.Tendsto (fun n ↦ (4⁻¹ : ℝ) ^ n * x₀) Filter.atTop (𝓝 0) := by
      simpa using hpow.mul_const x₀
    have hsnd : Filter.Tendsto (fun n ↦ 2 * ((4⁻¹ : ℝ) ^ n * x₀)) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hfst
    exact hfst.prodMk_nhds hsnd
  exact ⟨hdiff, hbi, hacs, hK, huniqX, huniqZ, clusterSet_eq_singleton_of_tendsto hlim⟩

private noncomputable def nonBiconvexObj (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + (p.2 - p.1 / 2) ^ 2 * ((p.2 - p.1 / 2 - 1) ^ 2 + 1 / 4)

private lemma nonBiconvexObj_fst_deriv (z x : ℝ) :
    HasDerivAt (fun t ↦ nonBiconvexObj (t, z))
      (2 * x - (z - x / 2) * (2 * (z - x / 2) ^ 2 - 3 * (z - x / 2) + 5 / 4)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ z - t / 2) (-1 / 2) x := by
    simpa [neg_div, one_div] using ((hasDerivAt_id x).div_const (2 : ℝ)).const_sub z
  have hpoly : HasDerivAt (fun u : ℝ ↦ u ^ 2 * ((u - 1) ^ 2 + 1 / 4))
      (2 * (z - x / 2) * ((z - x / 2 - 1) ^ 2 + 1 / 4) +
        (z - x / 2) ^ 2 * (2 * (z - x / 2 - 1) * 1)) (z - x / 2) := by
    have hp1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * (z - x / 2)) (z - x / 2) := by
      simpa using (hasDerivAt_pow 2 (z - x / 2))
    have hp2 : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2 + 1 / 4)
        (2 * (z - x / 2 - 1) * 1) (z - x / 2) := by
      have hu1 := (hasDerivAt_id (z - x / 2)).sub_const (1 : ℝ)
      simpa using ((hu1.pow 2).add_const (1 / 4 : ℝ))
    exact hp1.mul hp2
  have hcomp := hpoly.comp x hlin
  have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have htot := hx2.add hcomp
  refine htot.congr_deriv ?_
  ring

private lemma strictMono_nonBiconvexObj_fst_deriv (z : ℝ) :
    StrictMono (fun x ↦ deriv (fun t ↦ nonBiconvexObj (t, z)) x) := by
  intro x₁ x₂ hx
  dsimp only
  have hd1 := (nonBiconvexObj_fst_deriv z x₁).deriv
  have hd2 := (nonBiconvexObj_fst_deriv z x₂).deriv
  rw [hd1, hd2]
  set u₁ := z - x₁ / 2
  set u₂ := z - x₂ / 2
  have hu : u₂ < u₁ := by dsimp [u₁, u₂]; linarith
  have hpos : 0 < 15 / 4 + 3 / 2 * ((u₁ + u₂) - 1) ^ 2 + 1 / 2 * (u₁ - u₂) ^ 2 := by
    positivity
  have hdiff : (2 * x₂ - u₂ * (2 * u₂ ^ 2 - 3 * u₂ + 5 / 4)) -
      (2 * x₁ - u₁ * (2 * u₁ ^ 2 - 3 * u₁ + 5 / 4)) =
      (u₁ - u₂) * (15 / 4 + 3 / 2 * ((u₁ + u₂) - 1) ^ 2 + 1 / 2 * (u₁ - u₂) ^ 2) := by
    dsimp [u₁, u₂]; ring
  nlinarith [mul_pos (sub_pos.mpr hu) hpos]

private lemma strictConvexOn_nonBiconvexObj_fst (z : ℝ) :
    StrictConvexOn ℝ Set.univ (fun x ↦ nonBiconvexObj (x, z)) := by
  refine StrictMonoOn.strictConvexOn_of_deriv convex_univ ?_ ?_
  · exact Continuous.continuousOn (by
      change Continuous (fun x : ℝ ↦ x ^ 2 + (z - x / 2) ^ 2 * ((z - x / 2 - 1) ^ 2 + 1 / 4))
      continuity)
  · rw [interior_univ]
    exact (strictMono_nonBiconvexObj_fst_deriv z).strictMonoOn _

private lemma hasUniqueXMinOn_nonBiconvexObj (z : ℝ) :
    HasUniqueXMinOn nonBiconvexObj Set.univ z := by
  rw [hasUniqueXMinOn_iff]
  have hsc := strictConvexOn_nonBiconvexObj_fst z
  let C : ℝ := nonBiconvexObj (0, z)
  let R : ℝ := Real.sqrt (max C 0)
  have hK : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  have hcont : ContinuousOn (fun x ↦ nonBiconvexObj (x, z)) (Set.Icc (-R) R) :=
    Continuous.continuousOn (by
      change Continuous (fun x : ℝ ↦ x ^ 2 + (z - x / 2) ^ 2 * ((z - x / 2 - 1) ^ 2 + 1 / 4))
      continuity)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R :=
    ⟨neg_nonpos.mpr (Real.sqrt_nonneg _), Real.sqrt_nonneg _⟩
  obtain ⟨x₀, _, hx₀_min⟩ := hK.exists_isMinOn ⟨0, h0_mem⟩ hcont
  have hx₀_glob : ∀ x', nonBiconvexObj (x₀, z) ≤ nonBiconvexObj (x', z) := by
    intro x'
    by_cases hx' : x' ∈ Set.Icc (-R) R
    · exact hx₀_min hx'
    · have hR0 : 0 ≤ R := Real.sqrt_nonneg _
      have hR2 : R ^ 2 = max C 0 := Real.sq_sqrt (le_max_right C 0)
      have hx'_sq : max C 0 < x' ^ 2 := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx'
        rcases hx' with h | h <;> nlinarith
      have hgeC : C ≤ nonBiconvexObj (x', z) := by
        have hnn : 0 ≤ (z - x' / 2) ^ 2 * ((z - x' / 2 - 1) ^ 2 + 1 / 4) := by positivity
        have hle2 : C ≤ max C 0 := le_max_left C 0
        change C ≤ x' ^ 2 + (z - x' / 2) ^ 2 * ((z - x' / 2 - 1) ^ 2 + 1 / 4)
        linarith
      exact (hx₀_min h0_mem).trans hgeC
  refine ⟨x₀, ⟨Set.mem_univ _, fun x' _ ↦ hx₀_glob x'⟩, fun x₁ ⟨_, hx₁⟩ ↦ ?_⟩
  by_contra hne
  have hlt := hsc.2 (Set.mem_univ x₁) (Set.mem_univ x₀) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have h1 : nonBiconvexObj (x₁, z) ≤ nonBiconvexObj (x₀, z) := hx₁ x₀ (Set.mem_univ _)
  have h2 : nonBiconvexObj (x₀, z) ≤ nonBiconvexObj (1 / 2 * x₁ + 1 / 2 * x₀, z) :=
    hx₀_glob _
  linarith

/-- **Non-Biconvex ACS Sharpness Witness**: the smooth polynomial objective
`J (x, z) = x ^ 2 + (z - x / 2) ^ 2 * ((z - x / 2 - 1) ^ 2 + 1 / 4)` on `ℝ × ℝ` is differentiable,
has compact sublevel sets, and admits an unconstrained `z`-then-`x` ACS trajectory starting at
`(2, 1)` satisfying all hypotheses and conclusions of
`PaperLib.Optimization.acs_stationary_of_non_biconvex`, while failing
`IsBiconvexOn J Set.univ Set.univ` because `z ↦ J (0, z)` is strictly non-convex on
`[0.4, 0.6]`. -/
private theorem acs_non_biconvex_sharpness_witness :
    let J : ℝ × ℝ → ℝ :=
      fun p ↦ p.1 ^ 2 + (p.2 - p.1 / 2) ^ 2 * ((p.2 - p.1 / 2 - 1) ^ 2 + 1 / 4)
    Differentiable ℝ J ∧
      ¬ IsBiconvexOn J Set.univ Set.univ ∧
      ∃ seq : ℕ → ℝ × ℝ, ∃ K : Set (ℝ × ℝ),
        seq 0 = (2, 1) ∧
        IsACSSeqOn J Set.univ Set.univ seq ∧
        IsCompact K ∧ (∀ n, seq n ∈ K) ∧
        (∀ p ∈ clusterSet seq, HasUniqueXMinOn J Set.univ p.2) ∧
        (∀ p ∈ clusterSet seq, HasUniqueZMinOn J Set.univ p.1) ∧
        (∀ p ∈ clusterSet seq, IsPartialOpt J p ∧ IsStationaryPoint J p) ∧
        IsConnected (clusterSet seq) ∧ IsCompact (clusterSet seq) := by
  intro J
  have hdiff : Differentiable ℝ J := by
    change Differentiable ℝ
      (fun p : ℝ × ℝ ↦ p.1 ^ 2 + (p.2 - p.1 / 2) ^ 2 * ((p.2 - p.1 / 2 - 1) ^ 2 + 1 / 4))
    have hfst : Differentiable ℝ (fun p : ℝ × ℝ ↦ p.1) := differentiable_fst
    have hhalf : Differentiable ℝ (fun p : ℝ × ℝ ↦ p.1 / (2 : ℝ)) := by
      have h : (fun p : ℝ × ℝ ↦ p.1 / (2 : ℝ)) = fun p ↦ p.1 * (2 : ℝ)⁻¹ :=
        funext fun p ↦ div_eq_mul_inv p.1 2
      rw [h]
      exact hfst.mul_const (2 : ℝ)⁻¹
    have hu : Differentiable ℝ (fun p : ℝ × ℝ ↦ p.2 - p.1 / 2) :=
      differentiable_snd.sub hhalf
    exact (hfst.pow 2).add
      ((hu.pow 2).mul (((hu.sub_const 1).pow 2).add_const (1 / 4 : ℝ)))
  have hnot_bi : ¬ IsBiconvexOn J Set.univ Set.univ := by
    intro hbi
    have hconv_z := hbi.2 0 (Set.mem_univ 0)
    have hineq := hconv_z.2 (Set.mem_univ (2 / 5 : ℝ)) (Set.mem_univ (3 / 5 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, J] at hineq
    norm_num at hineq
  have hx_exists : ∀ z : ℝ, ∃ x : ℝ, ∀ x' : ℝ, J (x, z) ≤ J (x', z) := fun z ↦ by
    obtain ⟨x, ⟨_, hx⟩, _⟩ := hasUniqueXMinOn_nonBiconvexObj z
    exact ⟨x, fun x' ↦ hx x' (Set.mem_univ x')⟩
  let nextX : ℝ → ℝ := fun z ↦ (hx_exists z).choose
  have hnextX : ∀ z x', J (nextX z, z) ≤ J (x', z) := fun z ↦ (hx_exists z).choose_spec
  let step : ℝ × ℝ → ℝ × ℝ := fun p ↦ (nextX (p.1 / 2), p.1 / 2)
  let seq : ℕ → ℝ × ℝ := fun n ↦ step^[n] (2, 1)
  have hacs : IsACSSeqOn J Set.univ Set.univ seq := by
    rw [isACSSeqOn_iff]
    refine ⟨Set.mem_univ _, Set.mem_univ _, fun n ↦ ?_⟩
    dsimp only [seq]
    rw [isACSStepZXOn_iff, Function.iterate_succ_apply']
    refine ⟨Set.mem_univ _, Set.mem_univ _, fun z _ ↦ ?_, fun x _ ↦ hnextX _ x⟩
    change (seq n).1 ^ 2 + ((seq n).1 / 2 - (seq n).1 / 2) ^ 2 * _ ≤
      (seq n).1 ^ 2 + (z - (seq n).1 / 2) ^ 2 * ((z - (seq n).1 / 2 - 1) ^ 2 + 1 / 4)
    have hnn : 0 ≤ (z - (seq n).1 / 2) ^ 2 * ((z - (seq n).1 / 2 - 1) ^ 2 + 1 / 4) := by positivity
    nlinarith
  let K : Set (ℝ × ℝ) := {p | J p ≤ J (2, 1)}
  have hK_compact : IsCompact K := by
    have hbdd : Bornology.IsBounded K := by
      let R : ℝ := 10
      refine ((Metric.isBounded_Icc (-R) R).prod (Metric.isBounded_Icc (-R) R)).subset ?_
      rintro ⟨x, z⟩ hxz
      change x ^ 2 + (z - x / 2) ^ 2 * ((z - x / 2 - 1) ^ 2 + 1 / 4) ≤
        2 ^ 2 + (1 - 2 / 2) ^ 2 * ((1 - 2 / 2 - 1) ^ 2 + 1 / 4) at hxz
      have h1 : 0 ≤ (z - x / 2) ^ 2 * ((z - x / 2 - 1) ^ 2 + 1 / 4) := by positivity
      have hx2 : x ^ 2 ≤ 4 := by linarith
      have hx_abs : |x| ≤ 2 := by
        rw [← sq_le_sq₀ (abs_nonneg x) (by norm_num), sq_abs]
        linarith [hx2]
      have hz2 : (z - x / 2) ^ 2 * (1 / 4) ≤ 4 := by
        have hpos : (z - x / 2) ^ 2 * (1 / 4) ≤
            (z - x / 2) ^ 2 * ((z - x / 2 - 1) ^ 2 + 1 / 4) := by nlinarith [sq_nonneg (z - x / 2)]
        linarith [sq_nonneg x]
      have hzu : (z - x / 2) ^ 2 ≤ 16 := by linarith [hz2]
      have hzu_abs : |z - x / 2| ≤ 4 := by
        rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
        linarith [hzu]
      have hx_le := abs_le.mp hx_abs
      have hzu_le := abs_le.mp hzu_abs
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [R] <;> linarith
    exact Metric.isCompact_of_isClosed_isBounded
      (isClosed_le hdiff.continuous continuous_const) hbdd
  have hseqK : ∀ n, seq n ∈ K := fun n ↦ hacs.antitone (Nat.zero_le n)
  have huniqX : ∀ p ∈ clusterSet seq, HasUniqueXMinOn J Set.univ p.2 := fun p _ ↦
    hasUniqueXMinOn_nonBiconvexObj p.2
  have huniqZ : ∀ p ∈ clusterSet seq, HasUniqueZMinOn J Set.univ p.1 := fun p _ ↦ by
    rw [hasUniqueZMinOn_iff]
    refine ⟨p.1 / 2, ⟨Set.mem_univ _, fun z' _ ↦ ?_⟩, fun z ⟨_, hz⟩ ↦ ?_⟩
    · have hnn : 0 ≤ (z' - p.1 / 2) ^ 2 * ((z' - p.1 / 2 - 1) ^ 2 + 1 / 4) := by positivity
      have hid : J (p.1, p.1 / 2) = p.1 ^ 2 := by dsimp [J]; ring
      change J (p.1, p.1 / 2) ≤ J (p.1, z')
      rw [hid]
      dsimp [J]
      linarith
    · have hle := hz (p.1 / 2) (Set.mem_univ _)
      have hid : J (p.1, p.1 / 2) = p.1 ^ 2 := by dsimp [J]; ring
      change J (p.1, z) ≤ J (p.1, p.1 / 2) at hle
      rw [hid] at hle
      dsimp [J] at hle
      have hsq : (z - p.1 / 2) ^ 2 * (1 / 4) ≤ 0 := by nlinarith [sq_nonneg (z - p.1 / 2)]
      have hzero : z - p.1 / 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (z - p.1 / 2)])
      linarith
  obtain ⟨_, _, _, hopt, hstat, _, _, hconn, hcomp⟩ :=
    acs_stationary_of_non_biconvex hdiff hacs.isEventuallyACSSeqOn hK_compact hseqK huniqX huniqZ
  exact ⟨hdiff, hnot_bi, seq, K, rfl, hacs, hK_compact, hseqK, huniqX, huniqZ,
    fun p hp ↦ ⟨hopt p hp, hstat p hp⟩, hconn, hcomp⟩

end Witnesses

end PaperLib.Optimization

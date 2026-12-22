/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import PaperLib.NumericalAnalysis.BoundaryElement.DoerflerMarking

import Mathlib.Algebra.BigOperators.Fin

/-!
# Linear and Mixed-Norm Dörfler Bulk-Chasing Marking

Foundational theory for linear and mixed $\ell_2$-vs-$\ell_1$ Dörfler bulk-chasing marking in
adaptive boundary element methods under standard Lean axioms, extending
`PaperLib.NumericalAnalysis.BoundaryElement.DoerflerMarking`:

* Linear aggregated error estimator `PaperLib.BoundaryElement.totalLinearEstimator`
  (`∑ i ∈ S, η i`) with nonnegativity, subset monotonicity, and vanishing characterization under
  explicit pointwise nonnegativity guards, together with the $\ell_2$--$\ell_1$ norm comparisons
  `PaperLib.BoundaryElement.totalEstimatorSq_le_sq_totalLinearEstimator` and
  `PaperLib.BoundaryElement.sqrt_totalEstimatorSq_le_totalLinearEstimator`.
* Pure linear Dörfler marking criterion `PaperLib.BoundaryElement.SatisfiesLinearDoerflerMarking`
  with guarded upward subset monotonicity, guarded downward threshold monotonicity, universal
  feasibility of `Finset.univ` for $\theta \le 1$, minimal-cardinality marking
  `PaperLib.BoundaryElement.IsMinimalLinearDoerflerMarking`, and existence
  `PaperLib.BoundaryElement.exists_isMinimalLinearDoerflerMarking`.
* Mixed $\ell_2$-bulk linear-marking criterion
  `PaperLib.BoundaryElement.SatisfiesMixedDoerflerMarking`
  ($\theta \sqrt{\sum_i \eta(i)^2} \le \sum_{i \in M} \eta(i)$), matching adaptive BEM estimators
  where $\eta_h^2 = \sum_Q \eta_h(Q)^2$, together with monotonicity, feasibility, minimal-marking
  existence `PaperLib.BoundaryElement.exists_isMinimalMixedDoerflerMarking`, and bridges from
  both `PaperLib.BoundaryElement.SatisfiesLinearDoerflerMarking` and
  `BoundaryElement.SatisfiesDoerflerMarking`.
* Sign-necessity counterexamples on `Fin 3` and `Fin 2`.

## Main definitions

* `PaperLib.BoundaryElement.totalLinearEstimator`: linear aggregated error estimator over a finite
  subset.
* `PaperLib.BoundaryElement.SatisfiesLinearDoerflerMarking`: pure linear Dörfler bulk-chasing
  criterion.
* `PaperLib.BoundaryElement.IsMinimalLinearDoerflerMarking`: minimum-cardinality linear Dörfler
  marking predicate.
* `PaperLib.BoundaryElement.SatisfiesMixedDoerflerMarking`: mixed $\ell_2$-bulk linear-marking
  criterion.
* `PaperLib.BoundaryElement.IsMinimalMixedDoerflerMarking`: minimum-cardinality mixed Dörfler
  marking predicate.

## Main results

* `PaperLib.BoundaryElement.totalLinearEstimator_nonneg`,
  `PaperLib.BoundaryElement.totalLinearEstimator_mono`,
  `PaperLib.BoundaryElement.totalLinearEstimator_eq_zero_iff`,
  `PaperLib.BoundaryElement.totalEstimatorSq_le_sq_totalLinearEstimator`,
  `PaperLib.BoundaryElement.sqrt_totalEstimatorSq_le_totalLinearEstimator`.
* `PaperLib.BoundaryElement.SatisfiesLinearDoerflerMarking.mono_subset`,
  `PaperLib.BoundaryElement.SatisfiesLinearDoerflerMarking.mono_theta`,
  `PaperLib.BoundaryElement.satisfiesLinearDoerflerMarking_univ`,
  `PaperLib.BoundaryElement.exists_isMinimalLinearDoerflerMarking`.
* `PaperLib.BoundaryElement.SatisfiesMixedDoerflerMarking.mono_subset`,
  `PaperLib.BoundaryElement.SatisfiesMixedDoerflerMarking.mono_theta`,
  `PaperLib.BoundaryElement.satisfiesMixedDoerflerMarking_univ`,
  `PaperLib.BoundaryElement.exists_isMinimalMixedDoerflerMarking`.
* `PaperLib.BoundaryElement.SatisfiesLinearDoerflerMarking.satisfiesMixedDoerflerMarking`,
  `PaperLib.BoundaryElement.SatisfiesDoerflerMarking.satisfiesMixedDoerflerMarking`.
* `PaperLib.BoundaryElement.not_satisfiesLinearDoerflerMarking_mono_subset_of_neg`,
  `PaperLib.BoundaryElement.not_satisfiesMixedDoerflerMarking_mono_subset_of_neg`,
  `PaperLib.BoundaryElement.not_satisfiesLinearDoerflerMarking_univ_of_neg`,
  `PaperLib.BoundaryElement.not_satisfiesMixedDoerflerMarking_univ_of_neg`,
  `PaperLib.BoundaryElement.not_satisfiesLinearDoerflerMarking_mono_theta_of_neg`.

## Implementation notes

All public declarations reside in `namespace PaperLib.BoundaryElement` inside a plain
`public section`, with `@[expose]` placed solely on the public definitions whose unfolding is part
of the API. Squared estimator symbols `BoundaryElement.totalEstimatorSq` and
`BoundaryElement.SatisfiesDoerflerMarking` are opened locally from
`PaperLib.NumericalAnalysis.BoundaryElement.DoerflerMarking`. All proofs use only standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* W. Dörfler, *A convergent adaptive algorithm for Poisson's equation*, SIAM J. Numer. Anal.
  **33** (1996), 1106–1124, DOI `10.1137/0733054`.
* O. Steinbach, *Numerical Approximation Methods for Elliptic Boundary Value Problems*, Springer,
  New York, 2007, DOI `10.1007/978-0-387-68805-3`.
* Antonella Falini, Carlotta Giannelli, Tadej Kanduc, Maria Lucia Sampoli, Alessandra Sestini,
  *An adaptive IGA-BEM with hierarchical B-splines based on quasi-interpolation quadrature
  schemes*, arXiv:1807.03563 (2018) (source licensed under CC BY 4.0).

## Tags

boundary element method, adaptive mesh refinement, Dörfler marking, bulk chasing
-/

public section

open BoundaryElement

namespace PaperLib.BoundaryElement

/-! ### Linear Aggregated Estimator and Norm Comparison -/

section LinearEstimator

/-- Linear aggregated error estimator $\sum_{i \in S} \eta(i)$ over a finite index set $S$. -/
@[expose] def totalLinearEstimator {ι : Type*} (η : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, η i

/-- Definitional expansion of `PaperLib.BoundaryElement.totalLinearEstimator`. -/
theorem totalLinearEstimator_def {ι : Type*} (η : ι → ℝ) (S : Finset ι) :
    totalLinearEstimator η S = ∑ i ∈ S, η i := rfl

/-- Evaluation of `PaperLib.BoundaryElement.totalLinearEstimator` as a finite sum. -/
@[grind =]
theorem totalLinearEstimator_apply {ι : Type*} (η : ι → ℝ) (S : Finset ι) :
    totalLinearEstimator η S = ∑ i ∈ S, η i := rfl

/-- The linear aggregated estimator vanishes on the empty set. -/
@[simp]
theorem totalLinearEstimator_empty {ι : Type*} (η : ι → ℝ) :
    totalLinearEstimator η ∅ = 0 :=
  Finset.sum_empty

/-- Evaluation of `PaperLib.BoundaryElement.totalLinearEstimator` on a singleton. -/
@[simp]
theorem totalLinearEstimator_singleton {ι : Type*} (η : ι → ℝ) (i : ι) :
    totalLinearEstimator η {i} = η i :=
  Finset.sum_singleton η i

/-- Nonnegativity of `totalLinearEstimator` under pointwise nonnegativity on $S$. -/
theorem totalLinearEstimator_nonneg {ι : Type*} (η : ι → ℝ) (S : Finset ι)
    (hη : ∀ i ∈ S, 0 ≤ η i) :
    0 ≤ totalLinearEstimator η S :=
  Finset.sum_nonneg hη

/-- Monotonicity of `totalLinearEstimator` under subset inclusion $S \subseteq T$, guarded by
nonnegativity of $\eta$ on $T$. -/
@[gcongr]
theorem totalLinearEstimator_mono {ι : Type*} (η : ι → ℝ) {S T : Finset ι}
    (hST : S ⊆ T) (hη : ∀ i ∈ T, 0 ≤ η i) :
    totalLinearEstimator η S ≤ totalLinearEstimator η T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun i hi _ ↦ hη i hi

/-- Vanishing characterization: for indicators nonnegative on $S$,
`totalLinearEstimator η S = 0 ↔ ∀ i ∈ S, η i = 0`. -/
theorem totalLinearEstimator_eq_zero_iff {ι : Type*} (η : ι → ℝ) (S : Finset ι)
    (hη : ∀ i ∈ S, 0 ≤ η i) :
    totalLinearEstimator η S = 0 ↔ ∀ i ∈ S, η i = 0 :=
  Finset.sum_eq_zero_iff_of_nonneg hη

/-- Squared $\ell_2$--$\ell_1$ comparison: $\sum_{i \in S} \eta(i)^2 \le (\sum_{i \in S} \eta(i))^2$
whenever $\eta(i) \ge 0$ for all $i \in S$. -/
theorem totalEstimatorSq_le_sq_totalLinearEstimator {ι : Type*} (η : ι → ℝ) (S : Finset ι)
    (hη : ∀ i ∈ S, 0 ≤ η i) :
    totalEstimatorSq η S ≤ (totalLinearEstimator η S) ^ 2 := by
  rw [totalEstimatorSq_def, totalLinearEstimator_def]
  exact Finset.sum_sq_le_sq_sum_of_nonneg hη

/-- $\ell_2$--$\ell_1$ comparison: $\sqrt{\sum_{i \in S} \eta(i)^2} \le \sum_{i \in S} \eta(i)$
whenever $\eta(i) \ge 0$ for all $i \in S$. -/
theorem sqrt_totalEstimatorSq_le_totalLinearEstimator {ι : Type*} (η : ι → ℝ) (S : Finset ι)
    (hη : ∀ i ∈ S, 0 ≤ η i) :
    Real.sqrt (totalEstimatorSq η S) ≤ totalLinearEstimator η S :=
  Real.sqrt_le_iff.mpr
    ⟨totalLinearEstimator_nonneg η S hη, totalEstimatorSq_le_sq_totalLinearEstimator η S hη⟩

end LinearEstimator

private lemma exists_min_card_of_univ {ι : Type*} [Fintype ι]
    (P : Finset ι → Prop) (hUniv : P Finset.univ) :
    ∃ M : Finset ι, P M ∧ ∀ N : Finset ι, P N → M.card ≤ N.card := by
  classical
  let valid : Finset (Finset ι) := Finset.univ.filter P
  have hne : valid.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUniv⟩⟩
  obtain ⟨M, hM_mem, hM_min⟩ := Finset.exists_min_image valid Finset.card hne
  exact ⟨M, (Finset.mem_filter.mp hM_mem).2,
    fun N hN ↦ hM_min N (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩)⟩

/-! ### Pure Linear Dörfler Marking -/

section LinearDoerflerMarking

/-- **Linear Dörfler marking criterion**: a marked subset $M \subseteq \iota$ satisfies linear
Dörfler marking with parameter $\theta \in \mathbb{R}$ for local error indicators
$\eta : \iota \to \mathbb{R}$ when
$\theta \sum_{i \in \mathrm{univ}} \eta(i) \le \sum_{i \in M} \eta(i)$. -/
@[expose] def SatisfiesLinearDoerflerMarking {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) : Prop :=
  θ * totalLinearEstimator η Finset.univ ≤ totalLinearEstimator η M

/-- Definitional characterization of
`PaperLib.BoundaryElement.SatisfiesLinearDoerflerMarking`. -/
theorem satisfiesLinearDoerflerMarking_def {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) :
    SatisfiesLinearDoerflerMarking θ η M ↔
      θ * totalLinearEstimator η Finset.univ ≤ totalLinearEstimator η M := Iff.rfl

/-- Characterization of `PaperLib.BoundaryElement.SatisfiesLinearDoerflerMarking` as an
inequality on `PaperLib.BoundaryElement.totalLinearEstimator`. -/
@[simp, grind =]
theorem satisfiesLinearDoerflerMarking_iff {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) :
    SatisfiesLinearDoerflerMarking θ η M ↔
      θ * totalLinearEstimator η Finset.univ ≤ totalLinearEstimator η M := Iff.rfl

/-- Upward monotonicity of `SatisfiesLinearDoerflerMarking` in the marked set $M$, guarded by
nonnegativity of $\eta$ on $N$. -/
theorem SatisfiesLinearDoerflerMarking.mono_subset {ι : Type*} [Fintype ι]
    {θ : ℝ} {η : ι → ℝ} {M N : Finset ι}
    (hM : SatisfiesLinearDoerflerMarking θ η M) (hMN : M ⊆ N)
    (hη : ∀ i ∈ N, 0 ≤ η i) :
    SatisfiesLinearDoerflerMarking θ η N := by
  rw [satisfiesLinearDoerflerMarking_def] at hM ⊢
  exact hM.trans (totalLinearEstimator_mono η hMN hη)

/-- Downward monotonicity of `SatisfiesLinearDoerflerMarking` in the threshold $\theta$, guarded
by global nonnegativity of $\eta$. -/
theorem SatisfiesLinearDoerflerMarking.mono_theta {ι : Type*} [Fintype ι]
    {θ₁ θ₂ : ℝ} {η : ι → ℝ} {M : Finset ι}
    (hM : SatisfiesLinearDoerflerMarking θ₂ η M) (hθ : θ₁ ≤ θ₂)
    (hη : ∀ i, 0 ≤ η i) :
    SatisfiesLinearDoerflerMarking θ₁ η M := by
  rw [satisfiesLinearDoerflerMarking_def] at hM ⊢
  have hnonneg : 0 ≤ totalLinearEstimator η Finset.univ :=
    totalLinearEstimator_nonneg η Finset.univ fun i _ ↦ hη i
  exact (mul_le_mul_of_nonneg_right hθ hnonneg).trans hM

/-- Feasibility of `Finset.univ` for linear Dörfler marking whenever $\theta \le 1$ and
$\eta \ge 0$ everywhere. -/
theorem satisfiesLinearDoerflerMarking_univ {ι : Type*} [Fintype ι]
    {θ : ℝ} (hθ : θ ≤ 1) (η : ι → ℝ) (hη : ∀ i, 0 ≤ η i) :
    SatisfiesLinearDoerflerMarking θ η Finset.univ := by
  rw [satisfiesLinearDoerflerMarking_def]
  have hnonneg : 0 ≤ totalLinearEstimator η Finset.univ :=
    totalLinearEstimator_nonneg η Finset.univ fun i _ ↦ hη i
  nlinarith

/-- **Minimal-cardinality linear Dörfler marking**: $M$ satisfies linear Dörfler marking for
$(\theta, \eta)$ and achieves minimum cardinality among all subsets satisfying it. -/
@[expose] def IsMinimalLinearDoerflerMarking {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) : Prop :=
  SatisfiesLinearDoerflerMarking θ η M ∧
    ∀ N : Finset ι, SatisfiesLinearDoerflerMarking θ η N → M.card ≤ N.card

/-- Definitional characterization of
`PaperLib.BoundaryElement.IsMinimalLinearDoerflerMarking`. -/
theorem isMinimalLinearDoerflerMarking_def {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) :
    IsMinimalLinearDoerflerMarking θ η M ↔
      SatisfiesLinearDoerflerMarking θ η M ∧
        ∀ N : Finset ι, SatisfiesLinearDoerflerMarking θ η N → M.card ≤ N.card := Iff.rfl

/-- Characterization of `PaperLib.BoundaryElement.IsMinimalLinearDoerflerMarking`. -/
@[grind =]
theorem isMinimalLinearDoerflerMarking_iff {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) :
    IsMinimalLinearDoerflerMarking θ η M ↔
      SatisfiesLinearDoerflerMarking θ η M ∧
        ∀ N : Finset ι, SatisfiesLinearDoerflerMarking θ η N → M.card ≤ N.card := Iff.rfl

/-- **Existence of minimal-cardinality linear Dörfler marking**: for every finite index type
$\iota$, threshold $\theta \le 1$, and nonnegative indicator vector $\eta : \iota \to \mathbb{R}$,
there exists $M \subseteq \iota$ satisfying `IsMinimalLinearDoerflerMarking θ η M`. -/
theorem exists_isMinimalLinearDoerflerMarking {ι : Type*} [Fintype ι]
    {θ : ℝ} (hθ : θ ≤ 1) (η : ι → ℝ) (hη : ∀ i, 0 ≤ η i) :
    ∃ M : Finset ι, IsMinimalLinearDoerflerMarking θ η M :=
  exists_min_card_of_univ (SatisfiesLinearDoerflerMarking θ η)
    (satisfiesLinearDoerflerMarking_univ hθ η hη)

end LinearDoerflerMarking

/-! ### Mixed $\ell_2$-Bulk Linear-Marking Criterion and Bridges -/

section MixedDoerflerMarking

/-- **Mixed $\ell_2$--$\ell_1$ Dörfler marking criterion**: a marked subset $M \subseteq \iota$
satisfies mixed Dörfler marking with parameter $\theta \in \mathbb{R}$ for local error indicators
$\eta : \iota \to \mathbb{R}$ when
$\theta \sqrt{\sum_{i \in \mathrm{univ}} \eta(i)^2} \le \sum_{i \in M} \eta(i)$. -/
@[expose] def SatisfiesMixedDoerflerMarking {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) : Prop :=
  θ * Real.sqrt (totalEstimatorSq η Finset.univ) ≤ totalLinearEstimator η M

/-- Definitional characterization of
`PaperLib.BoundaryElement.SatisfiesMixedDoerflerMarking`. -/
theorem satisfiesMixedDoerflerMarking_def {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) :
    SatisfiesMixedDoerflerMarking θ η M ↔
      θ * Real.sqrt (totalEstimatorSq η Finset.univ) ≤ totalLinearEstimator η M := Iff.rfl

/-- Characterization of `PaperLib.BoundaryElement.SatisfiesMixedDoerflerMarking` as an
inequality on `Real.sqrt (totalEstimatorSq η Finset.univ)` and `totalLinearEstimator`. -/
@[simp, grind =]
theorem satisfiesMixedDoerflerMarking_iff {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) :
    SatisfiesMixedDoerflerMarking θ η M ↔
      θ * Real.sqrt (totalEstimatorSq η Finset.univ) ≤ totalLinearEstimator η M := Iff.rfl

/-- Upward monotonicity of `SatisfiesMixedDoerflerMarking` in the marked set $M$, guarded by
nonnegativity of $\eta$ on $N$. -/
theorem SatisfiesMixedDoerflerMarking.mono_subset {ι : Type*} [Fintype ι]
    {θ : ℝ} {η : ι → ℝ} {M N : Finset ι}
    (hM : SatisfiesMixedDoerflerMarking θ η M) (hMN : M ⊆ N)
    (hη : ∀ i ∈ N, 0 ≤ η i) :
    SatisfiesMixedDoerflerMarking θ η N := by
  rw [satisfiesMixedDoerflerMarking_def] at hM ⊢
  exact hM.trans (totalLinearEstimator_mono η hMN hη)

/-- Downward monotonicity of `SatisfiesMixedDoerflerMarking` in the threshold $\theta$. -/
theorem SatisfiesMixedDoerflerMarking.mono_theta {ι : Type*} [Fintype ι]
    {θ₁ θ₂ : ℝ} {η : ι → ℝ} {M : Finset ι}
    (hM : SatisfiesMixedDoerflerMarking θ₂ η M) (hθ : θ₁ ≤ θ₂) :
    SatisfiesMixedDoerflerMarking θ₁ η M := by
  rw [satisfiesMixedDoerflerMarking_def] at hM ⊢
  exact (mul_le_mul_of_nonneg_right hθ (Real.sqrt_nonneg _)).trans hM

/-- Feasibility of `Finset.univ` for mixed Dörfler marking whenever $\theta \le 1$ and
$\eta \ge 0$ everywhere. -/
theorem satisfiesMixedDoerflerMarking_univ {ι : Type*} [Fintype ι]
    {θ : ℝ} (hθ : θ ≤ 1) (η : ι → ℝ) (hη : ∀ i, 0 ≤ η i) :
    SatisfiesMixedDoerflerMarking θ η Finset.univ := by
  rw [satisfiesMixedDoerflerMarking_def]
  have hsqrt_le : Real.sqrt (totalEstimatorSq η Finset.univ) ≤
      totalLinearEstimator η Finset.univ :=
    sqrt_totalEstimatorSq_le_totalLinearEstimator η Finset.univ fun i _ ↦ hη i
  have hsqrt_nonneg : 0 ≤ Real.sqrt (totalEstimatorSq η Finset.univ) := Real.sqrt_nonneg _
  nlinarith

/-- **Minimal-cardinality mixed Dörfler marking**: $M$ satisfies mixed $\ell_2$--$\ell_1$ Dörfler
marking for $(\theta, \eta)$ and achieves minimum cardinality among all subsets satisfying it. -/
@[expose] def IsMinimalMixedDoerflerMarking {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) : Prop :=
  SatisfiesMixedDoerflerMarking θ η M ∧
    ∀ N : Finset ι, SatisfiesMixedDoerflerMarking θ η N → M.card ≤ N.card

/-- Definitional characterization of
`PaperLib.BoundaryElement.IsMinimalMixedDoerflerMarking`. -/
theorem isMinimalMixedDoerflerMarking_def {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) :
    IsMinimalMixedDoerflerMarking θ η M ↔
      SatisfiesMixedDoerflerMarking θ η M ∧
        ∀ N : Finset ι, SatisfiesMixedDoerflerMarking θ η N → M.card ≤ N.card := Iff.rfl

/-- Characterization of `PaperLib.BoundaryElement.IsMinimalMixedDoerflerMarking`. -/
@[grind =]
theorem isMinimalMixedDoerflerMarking_iff {ι : Type*} [Fintype ι]
    (θ : ℝ) (η : ι → ℝ) (M : Finset ι) :
    IsMinimalMixedDoerflerMarking θ η M ↔
      SatisfiesMixedDoerflerMarking θ η M ∧
        ∀ N : Finset ι, SatisfiesMixedDoerflerMarking θ η N → M.card ≤ N.card := Iff.rfl

/-- **Existence of minimal-cardinality mixed Dörfler marking**: for every finite index type
$\iota$, threshold $\theta \le 1$, and nonnegative indicator vector $\eta : \iota \to \mathbb{R}$,
there exists $M \subseteq \iota$ satisfying `IsMinimalMixedDoerflerMarking θ η M`. -/
theorem exists_isMinimalMixedDoerflerMarking {ι : Type*} [Fintype ι]
    {θ : ℝ} (hθ : θ ≤ 1) (η : ι → ℝ) (hη : ∀ i, 0 ≤ η i) :
    ∃ M : Finset ι, IsMinimalMixedDoerflerMarking θ η M :=
  exists_min_card_of_univ (SatisfiesMixedDoerflerMarking θ η)
    (satisfiesMixedDoerflerMarking_univ hθ η hη)

/-- Linear Dörfler marking implies mixed $\ell_2$--$\ell_1$ Dörfler marking whenever
$\theta \ge 0$ and $\eta \ge 0$ everywhere. -/
theorem SatisfiesLinearDoerflerMarking.satisfiesMixedDoerflerMarking
    {ι : Type*} [Fintype ι] {θ : ℝ} {η : ι → ℝ} {M : Finset ι}
    (hM : SatisfiesLinearDoerflerMarking θ η M) (hθ : 0 ≤ θ) (hη : ∀ i, 0 ≤ η i) :
    SatisfiesMixedDoerflerMarking θ η M := by
  rw [satisfiesMixedDoerflerMarking_def]
  rw [satisfiesLinearDoerflerMarking_def] at hM
  have hsqrt : Real.sqrt (totalEstimatorSq η Finset.univ) ≤
      totalLinearEstimator η Finset.univ :=
    sqrt_totalEstimatorSq_le_totalLinearEstimator η Finset.univ fun i _ ↦ hη i
  exact (mul_le_mul_of_nonneg_left hsqrt hθ).trans hM

/-- Squared Dörfler marking with threshold $\theta^2$ implies mixed $\ell_2$--$\ell_1$ Dörfler
marking with threshold $\theta$ whenever $\theta \ge 0$ and $\eta \ge 0$ on $M$. -/
theorem SatisfiesDoerflerMarking.satisfiesMixedDoerflerMarking
    {ι : Type*} [Fintype ι] {θ : ℝ} {η : ι → ℝ} {M : Finset ι}
    (hM : SatisfiesDoerflerMarking (θ ^ 2) η M) (hθ : 0 ≤ θ)
    (hη : ∀ i ∈ M, 0 ≤ η i) :
    SatisfiesMixedDoerflerMarking θ η M := by
  rw [satisfiesMixedDoerflerMarking_def]
  rw [satisfiesDoerflerMarking_def] at hM
  have hlin_nonneg : 0 ≤ totalLinearEstimator η M := totalLinearEstimator_nonneg η M hη
  have hsq_le : totalEstimatorSq η M ≤ (totalLinearEstimator η M) ^ 2 :=
    totalEstimatorSq_le_sq_totalLinearEstimator η M hη
  have hE_nonneg : 0 ≤ totalEstimatorSq η Finset.univ :=
    totalEstimatorSq_nonneg η Finset.univ
  have hmul_nonneg : 0 ≤ θ * Real.sqrt (totalEstimatorSq η Finset.univ) :=
    mul_nonneg hθ (Real.sqrt_nonneg _)
  have hsq_lhs : (θ * Real.sqrt (totalEstimatorSq η Finset.univ)) ^ 2 =
      θ ^ 2 * totalEstimatorSq η Finset.univ := by
    rw [mul_pow, Real.sq_sqrt hE_nonneg]
  have hsq_ineq : (θ * Real.sqrt (totalEstimatorSq η Finset.univ)) ^ 2 ≤
      (totalLinearEstimator η M) ^ 2 := by
    rw [hsq_lhs]
    exact hM.trans hsq_le
  exact (sq_le_sq₀ hmul_nonneg hlin_nonneg).mp hsq_ineq

end MixedDoerflerMarking

/-! ### Non-Vacuity, Separation, and Sign-Necessity Witnesses -/

section Witnesses

private lemma totalLinearEstimator_pair {ι : Type*} [DecidableEq ι] (η : ι → ℝ) {a b : ι}
    (hab : a ≠ b) :
    totalLinearEstimator η {a, b} = η a + η b :=
  Finset.sum_pair hab

private lemma totalEstimatorSq_pair {ι : Type*} [DecidableEq ι] (η : ι → ℝ) {a b : ι}
    (hab : a ≠ b) :
    totalEstimatorSq η {a, b} = (η a) ^ 2 + (η b) ^ 2 :=
  Finset.sum_pair hab

private lemma totalLinearEstimator_fin3_univ (a b c : ℝ) :
    totalLinearEstimator ![a, b, c] Finset.univ = a + b + c := by
  simp only [totalLinearEstimator_def, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]

private lemma totalEstimatorSq_fin3_univ (a b c : ℝ) :
    totalEstimatorSq ![a, b, c] Finset.univ = a ^ 2 + b ^ 2 + c ^ 2 := by
  simp only [totalEstimatorSq_def, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]

private lemma totalLinearEstimator_fin2_univ (a b : ℝ) :
    totalLinearEstimator ![a, b] Finset.univ = a + b := by
  simp only [totalLinearEstimator_def, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]

private lemma totalEstimatorSq_fin2_univ (a b : ℝ) :
    totalEstimatorSq ![a, b] Finset.univ = a ^ 2 + b ^ 2 := by
  simp only [totalEstimatorSq_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma eq_empty_of_card_lt_one {α : Type*} {N : Finset α} (h : ¬ 1 ≤ N.card) : N = ∅ :=
  Finset.card_eq_zero.mp (by omega)

private theorem isMinimalLinearDoerflerMarking_fin3_witness :
    IsMinimalLinearDoerflerMarking (1 / 2 : ℝ) ![3, 1, 0] ({(0 : Fin 3)} : Finset (Fin 3)) := by
  refine ⟨?_, fun N hN ↦ ?_⟩
  · rw [satisfiesLinearDoerflerMarking_def, totalLinearEstimator_fin3_univ,
      totalLinearEstimator_singleton]
    norm_num
  · by_contra hlt
    rw [Finset.card_singleton] at hlt
    rw [eq_empty_of_card_lt_one hlt, satisfiesLinearDoerflerMarking_def,
      totalLinearEstimator_fin3_univ, totalLinearEstimator_empty] at hN
    norm_num at hN

private theorem isMinimalMixedDoerflerMarking_fin3_witness :
    IsMinimalMixedDoerflerMarking (1 / 2 : ℝ) ![3, 1, 0] ({(0 : Fin 3)} : Finset (Fin 3)) := by
  refine ⟨?_, fun N hN ↦ ?_⟩
  · have hη_nonneg : ∀ i : Fin 3, 0 ≤ (![3, 1, 0] : Fin 3 → ℝ) i := fun i ↦ by
      match i with
      | 0 | 1 | 2 => norm_num
    exact isMinimalLinearDoerflerMarking_fin3_witness.1.satisfiesMixedDoerflerMarking
      (by norm_num) hη_nonneg
  · by_contra hlt
    rw [Finset.card_singleton] at hlt
    rw [eq_empty_of_card_lt_one hlt, satisfiesMixedDoerflerMarking_def,
      totalEstimatorSq_fin3_univ, totalLinearEstimator_empty] at hN
    norm_num at hN
    have hsqrt_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
    linarith

private theorem not_satisfiesLinearDoerflerMarking_fin3_witness :
    ¬ SatisfiesLinearDoerflerMarking (1 / 2 : ℝ) ![3, 1, 0]
      ({(1 : Fin 3), 2} : Finset (Fin 3)) := by
  rw [satisfiesLinearDoerflerMarking_def, totalLinearEstimator_fin3_univ,
    totalLinearEstimator_pair _ (by decide)]
  norm_num

private theorem satisfiesMixed_and_not_linear_fin3_witness :
    SatisfiesMixedDoerflerMarking (4 / 5 : ℝ) ![3, 1, 0] ({(0 : Fin 3)} : Finset (Fin 3)) ∧
      ¬ SatisfiesLinearDoerflerMarking (4 / 5 : ℝ) ![3, 1, 0]
        ({(0 : Fin 3)} : Finset (Fin 3)) := by
  constructor
  · rw [satisfiesMixedDoerflerMarking_def, totalEstimatorSq_fin3_univ,
      totalLinearEstimator_singleton]
    have hsqrt : Real.sqrt ((3 : ℝ) ^ 2 + 1 ^ 2 + 0 ^ 2) ≤ 15 / 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    norm_num at hsqrt ⊢
    linarith
  · rw [satisfiesLinearDoerflerMarking_def, totalLinearEstimator_fin3_univ,
      totalLinearEstimator_singleton]
    norm_num

private theorem satisfiesMixed_and_not_sq_fin3_witness :
    SatisfiesMixedDoerflerMarking (4 / 5 : ℝ) ![1, 1, 2] ({(0 : Fin 3), 1} : Finset (Fin 3)) ∧
      ¬ SatisfiesDoerflerMarking ((4 / 5 : ℝ) ^ 2) ![1, 1, 2]
        ({(0 : Fin 3), 1} : Finset (Fin 3)) := by
  constructor
  · rw [satisfiesMixedDoerflerMarking_def, totalEstimatorSq_fin3_univ,
      totalLinearEstimator_pair _ (by decide)]
    have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2 + 2 ^ 2) ≤ 5 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    norm_num at hsqrt ⊢
    linarith
  · rw [satisfiesDoerflerMarking_def, totalEstimatorSq_fin3_univ,
      totalEstimatorSq_pair _ (by decide)]
    norm_num

/-- Sharpness of the nonnegativity guard on `SatisfiesLinearDoerflerMarking.mono_subset`: for
$\eta = (2, 1, -3)$ and $\theta = 1/2$, $\{0\}$ satisfies linear Dörfler marking and
$\{0\} \subseteq \{0, 2\}$, yet $\{0, 2\}$ fails linear Dörfler marking. -/
theorem not_satisfiesLinearDoerflerMarking_mono_subset_of_neg :
    SatisfiesLinearDoerflerMarking (1 / 2 : ℝ) ![2, 1, -3] ({(0 : Fin 3)} : Finset (Fin 3)) ∧
      ({(0 : Fin 3)} : Finset (Fin 3)) ⊆ ({(0 : Fin 3), 2} : Finset (Fin 3)) ∧
      ¬ SatisfiesLinearDoerflerMarking (1 / 2 : ℝ) ![2, 1, -3]
        ({(0 : Fin 3), 2} : Finset (Fin 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesLinearDoerflerMarking_def, totalLinearEstimator_fin3_univ,
      totalLinearEstimator_singleton]
    norm_num
  · intro x hx
    rw [Finset.mem_singleton] at hx
    simp [hx]
  · rw [satisfiesLinearDoerflerMarking_def, totalLinearEstimator_fin3_univ,
      totalLinearEstimator_pair _ (by decide)]
    norm_num

/-- Sharpness of the nonnegativity guard on `SatisfiesMixedDoerflerMarking.mono_subset`: for
$\eta = (2, 1, -3)$ and $\theta = 1/2$, $\{0\}$ satisfies mixed Dörfler marking and
$\{0\} \subseteq \{0, 2\}$, yet $\{0, 2\}$ fails mixed Dörfler marking. -/
theorem not_satisfiesMixedDoerflerMarking_mono_subset_of_neg :
    SatisfiesMixedDoerflerMarking (1 / 2 : ℝ) ![2, 1, -3] ({(0 : Fin 3)} : Finset (Fin 3)) ∧
      ({(0 : Fin 3)} : Finset (Fin 3)) ⊆ ({(0 : Fin 3), 2} : Finset (Fin 3)) ∧
      ¬ SatisfiesMixedDoerflerMarking (1 / 2 : ℝ) ![2, 1, -3]
        ({(0 : Fin 3), 2} : Finset (Fin 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesMixedDoerflerMarking_def, totalEstimatorSq_fin3_univ,
      totalLinearEstimator_singleton]
    norm_num
    have hsqrt : Real.sqrt 14 ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  · intro x hx
    rw [Finset.mem_singleton] at hx
    simp [hx]
  · rw [satisfiesMixedDoerflerMarking_def, totalEstimatorSq_fin3_univ,
      totalLinearEstimator_pair _ (by decide)]
    norm_num
    have hsqrt_nonneg : 0 ≤ Real.sqrt 14 := Real.sqrt_nonneg 14
    linarith

/-- Sharpness of the nonnegativity guard on `satisfiesLinearDoerflerMarking_univ`: for
$\eta = (1, -3)$ on `Fin 2` and $\theta = 1/2 \le 1$, `Finset.univ` has linear total $-2$ and
fails linear Dörfler marking since $\frac{1}{2}(-2) = -1 > -2$. -/
theorem not_satisfiesLinearDoerflerMarking_univ_of_neg :
    ¬ SatisfiesLinearDoerflerMarking (1 / 2 : ℝ) ![1, -3] Finset.univ := by
  rw [satisfiesLinearDoerflerMarking_def, totalLinearEstimator_fin2_univ]
  norm_num

/-- Sharpness of the nonnegativity guard on `satisfiesMixedDoerflerMarking_univ`: for
$\eta = (1, -3)$ on `Fin 2` and $\theta = 1/2 \le 1$, `Finset.univ` fails mixed Dörfler marking
since $\frac{1}{2}\sqrt{10} \ge 0 > -2$. -/
theorem not_satisfiesMixedDoerflerMarking_univ_of_neg :
    ¬ SatisfiesMixedDoerflerMarking (1 / 2 : ℝ) ![1, -3] Finset.univ := by
  rw [satisfiesMixedDoerflerMarking_def, totalEstimatorSq_fin2_univ, totalLinearEstimator_fin2_univ]
  norm_num
  have hsqrt_nonneg : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  linarith

/-- Sharpness of the nonnegativity guard on `SatisfiesLinearDoerflerMarking.mono_theta`: for
$\eta = (1, -3)$ on `Fin 2`, `Finset.univ` satisfies linear Dörfler marking at $\theta_2 = 2$
($2(-2) \le -2$) yet fails at $\theta_1 = 1/2 \le 2$. -/
theorem not_satisfiesLinearDoerflerMarking_mono_theta_of_neg :
    SatisfiesLinearDoerflerMarking (2 : ℝ) ![1, -3] Finset.univ ∧
      (1 / 2 : ℝ) ≤ 2 ∧
      ¬ SatisfiesLinearDoerflerMarking (1 / 2 : ℝ) ![1, -3] Finset.univ := by
  refine ⟨?_, by norm_num, not_satisfiesLinearDoerflerMarking_univ_of_neg⟩
  rw [satisfiesLinearDoerflerMarking_def, totalLinearEstimator_fin2_univ]
  norm_num

end Witnesses

end PaperLib.BoundaryElement

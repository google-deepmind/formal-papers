/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.DifferentialPrivacy.MultivariateGaussianMechanism

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Product Gaussian Measures, Pure-Privacy Impossibility, and Weighted Differential Privacy

This module extends the scalar and isotropic multivariate Gaussian differential privacy mechanisms
of `PaperLib.InformationTheory.DifferentialPrivacy.GaussianMechanism` and
`PaperLib.InformationTheory.DifferentialPrivacy.MultivariateGaussianMechanism` in three directions:

1. **Product and diagonal Euclidean Gaussian measures**: `InformationTheory.diagGaussianPiMeasure`
   and `InformationTheory.diagGaussianEuclideanMeasure`, with rectangle, coordinate-marginal,
   mean-shift, and `multivariateGaussian` diagonal and spherical identifications.
2. **Nonnegative-sensitivity calibration and pure-privacy impossibility**: extensions of
   Dwork--Roth $(\varepsilon, \delta)$-indistinguishability to all $\varepsilon \in (0, 1]$,
   arbitrary sensitivity bounds $\Delta \in \mathbb{R}$ (including $\Delta \le 0$ and
   $\delta \ge 1$), single-coordinate heterogeneous product Gaussian indistinguishability, and
   impossibility of pure $(\varepsilon, 0)$-approximate indistinguishability for scalar Gaussian
   distributions with distinct means and positive variance.
3. **Coordinate-weighted adjacency and differential privacy**: `InformationTheory.WeightedAdjacent`
   and `InformationTheory.IsWeightedDifferentiallyPrivate` (metric privacy under per-coordinate
   radii $\beta : \iota \to \mathbb{R}$, following Chatzikokolakis, Andrés, Bordenabe, and
   Palamidessi 2013), their monotonicity and post-processing calculus, heterogeneous
   input-perturbation product and diagonal Gaussian mechanisms, scalar and spherical
   query-perturbation mechanisms under $\beta$-weighted adjacency, and an $(\varepsilon, 0)$-privacy
   impossibility witness on `Fin 2 → Bool`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `InformationTheory.diagGaussianPiMeasure`: finite product Gaussian measure
  $\bigotimes_{i \in \iota} \mathcal{N}(\mu_i, \sigma_i^2)$ on $\iota \to \mathbb{R}$.
* `InformationTheory.diagGaussianEuclideanMeasure`: diagonal Euclidean Gaussian measure on
  `EuclideanSpace ℝ ι`, pushing `diagGaussianPiMeasure` forward along `WithLp.toLp 2`.
* `InformationTheory.WeightedAdjacent`: per-coordinate $\beta$-weighted metric adjacency relation on
  real vectors $x, x' : \iota \to \mathbb{R}$.
* `InformationTheory.IsWeightedDifferentiallyPrivate`: $(\varepsilon, \delta)$-differential privacy
  of a randomized mechanism under $\beta$-weighted adjacency.

## Main results

* `InformationTheory.diagGaussianEuclideanMeasure_eq_multivariateGaussian_diagonal`,
  `InformationTheory.diagGaussianEuclideanMeasure_const_eq_multivariateGaussian`: identification of
  diagonal and constant-scale Euclidean product Gaussians with `multivariateGaussian`.
* `InformationTheory.IsApproxIndistinguishable.of_ge_one`,
  `InformationTheory.isApproxIndistinguishable_gaussianReal_of_gamma`,
  `InformationTheory.isApproxIndistinguishable_gaussianReal_of_sqrt`,
  `InformationTheory.isApproxIndistinguishable_multivariateGaussian_smul_one_of_gamma`,
  `InformationTheory.isApproxIndistinguishable_multivariateGaussian_smul_one_of_sqrt`,
  `InformationTheory.isApproxIndistinguishable_diagGaussianPiMeasure_single_of_gamma`,
  `InformationTheory.isApproxIndistinguishable_diagGaussianPiMeasure_single`:
  $(\varepsilon, \delta)$-indistinguishability for arbitrary $\Delta \in \mathbb{R}$ and
  single-coordinate heterogeneous product Gaussian laws.
* `InformationTheory.not_isApproxIndistinguishable_gaussianReal_zero`,
  `InformationTheory.not_isApproxIndistinguishable_gaussianReal_sq_zero`,
  `InformationTheory.not_isDifferentiallyPrivate_bool_gaussianScalar_zero`:
  impossibility of pure $(\varepsilon, 0)$-differential privacy for shifted positive-variance
  scalar Gaussian distributions and mechanisms.
* `InformationTheory.IsWeightedDifferentiallyPrivate.mono`,
  `InformationTheory.IsWeightedDifferentiallyPrivate.anti_beta`,
  `InformationTheory.IsWeightedDifferentiallyPrivate.map`: monotonicity and post-processing
  calculus for coordinate-weighted differential privacy.
* `InformationTheory.isWeightedDifferentiallyPrivate_diagGaussianPiMeasure`,
  `InformationTheory.isWeightedDifferentiallyPrivate_multivariateGaussian_diagonal`,
  `InformationTheory.isWeightedDifferentiallyPrivate_gaussianScalar_of_gamma`,
  `InformationTheory.isWeightedDifferentiallyPrivate_gaussianScalar`,
  `InformationTheory.isWeightedDifferentiallyPrivate_multivariateGaussian_smul_one_of_gamma`,
  `InformationTheory.isWeightedDifferentiallyPrivate_multivariateGaussian_smul_one`:
  heterogeneous diagonal and query-perturbation weighted Gaussian mechanisms.

## References

* C. Dwork and A. Roth, *The Algorithmic Foundations of Differential Privacy*, Foundations and
  Trends in Theoretical Computer Science **9** (2014), no. 3–4, 211–407,
  `doi:10.1561/0400000042`.
* K. Chatzikokolakis, M. E. Andrés, N. E. Bordenabe, and C. Palamidessi, *Broadening the Scope of
  Differential Privacy Using Metrics*, PETS 2013, Lecture Notes in Computer Science **7981**,
  Springer, 2013, 82–102, `doi:10.1007/978-3-642-39077-7_5`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling **99**, Springer, 2021, `doi:10.1007/978-3-030-61871-1`, ISBN `978-3-030-61871-1`.
* Vladimir Dvorkin, Ferdinando Fioretto, Pascal Van Hentenryck, Pierre Pinson, Jalal Kazempour,
  *Differentially Private Optimal Power Flow for Distribution Grids*, arXiv:2004.03921 (2020)
  (source licensed under CC BY 4.0).

## Tags

differential privacy, Gaussian mechanism, weighted adjacency, metric privacy, product measure
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace InformationTheory

/-! ### Product and Euclidean Gaussian measures -/

section ProductGaussian

variable {ι : Type*} [Fintype ι]

/-- Product Gaussian measure $\bigotimes_{i \in \iota} \mathcal{N}(\mu_i, \sigma_i^2)$ on
$\iota \to \mathbb{R}$ with mean vector $\mu$ and coordinatewise scale vector $\sigma$. -/
noncomputable def diagGaussianPiMeasure (μ σ : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun i ↦ gaussianReal (μ i) (NNReal.mk ((σ i) ^ 2) (sq_nonneg (σ i)))

/-- Unfolding formula for `InformationTheory.diagGaussianPiMeasure`. -/
lemma diagGaussianPiMeasure_def (μ σ : ι → ℝ) :
    diagGaussianPiMeasure μ σ =
      Measure.pi fun i ↦ gaussianReal (μ i) (NNReal.mk ((σ i) ^ 2) (sq_nonneg (σ i))) := by
  rfl

/-- `diagGaussianPiMeasure μ σ` is a probability measure for every mean $\mu$ and scale $\sigma$. -/
instance instIsProbabilityMeasureDiagGaussianPiMeasure (μ σ : ι → ℝ) :
    IsProbabilityMeasure (diagGaussianPiMeasure μ σ) := by
  rw [diagGaussianPiMeasure_def]; infer_instance

/-- Rectangle evaluation of `diagGaussianPiMeasure`. -/
@[simp] lemma diagGaussianPiMeasure_pi (μ σ : ι → ℝ) (s : ι → Set ℝ) :
    diagGaussianPiMeasure μ σ (Set.univ.pi s) =
      ∏ i, gaussianReal (μ i) (NNReal.mk ((σ i) ^ 2) (sq_nonneg (σ i))) (s i) := by
  rw [diagGaussianPiMeasure_def, Measure.pi_pi]

/-- Pushing `diagGaussianPiMeasure μ σ` forward to coordinate $i$ recovers
$\mathcal{N}(\mu_i, \sigma_i^2)$. -/
@[simp] lemma diagGaussianPiMeasure_map_eval (μ σ : ι → ℝ) (i : ι) :
    (diagGaussianPiMeasure μ σ).map (Function.eval i) =
      gaussianReal (μ i) (NNReal.mk ((σ i) ^ 2) (sq_nonneg (σ i))) := by
  rw [diagGaussianPiMeasure_def, (measurePreserving_eval _ i).map_eq]

/-- Translating `diagGaussianPiMeasure μ σ` by a vector $y$ shifts the mean to $\mu + y$. -/
@[simp] lemma diagGaussianPiMeasure_map_add_const (μ y σ : ι → ℝ) :
    (diagGaussianPiMeasure μ σ).map (· + y) = diagGaussianPiMeasure (μ + y) σ := by
  rw [diagGaussianPiMeasure_def, diagGaussianPiMeasure_def]
  have hpi := Measure.pi_map_pi
    (μ := fun i ↦ gaussianReal (μ i) (NNReal.mk ((σ i) ^ 2) (sq_nonneg (σ i))))
    (f := fun i x ↦ x + y i) (fun _ ↦ (measurable_id.add_const _).aemeasurable)
  change (Measure.pi fun i ↦ gaussianReal (μ i) (NNReal.mk ((σ i) ^ 2) (sq_nonneg (σ i)))).map
      (fun x i ↦ x i + y i) =
    Measure.pi fun i ↦ gaussianReal ((μ + y) i) (NNReal.mk ((σ i) ^ 2) (sq_nonneg (σ i)))
  rw [hpi]; exact congrArg Measure.pi (funext fun i ↦ gaussianReal_map_add_const (y i))

/-- Diagonal Euclidean Gaussian measure on `EuclideanSpace ℝ ι` obtained by pushing
`diagGaussianPiMeasure (WithLp.ofLp μ) σ` forward along `WithLp.toLp 2`. -/
noncomputable def diagGaussianEuclideanMeasure (μ : EuclideanSpace ℝ ι) (σ : ι → ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  (diagGaussianPiMeasure (WithLp.ofLp μ) σ).map (WithLp.toLp 2)

/-- Unfolding formula for `InformationTheory.diagGaussianEuclideanMeasure`. -/
lemma diagGaussianEuclideanMeasure_def (μ : EuclideanSpace ℝ ι) (σ : ι → ℝ) :
    diagGaussianEuclideanMeasure μ σ =
      (diagGaussianPiMeasure (WithLp.ofLp μ) σ).map (WithLp.toLp 2) := by
  rfl

/-- `diagGaussianEuclideanMeasure μ σ` is a probability measure for every $\mu$ and $\sigma$. -/
instance instIsProbabilityMeasureDiagGaussianEuclideanMeasure
    (μ : EuclideanSpace ℝ ι) (σ : ι → ℝ) :
    IsProbabilityMeasure (diagGaussianEuclideanMeasure μ σ) := by
  rw [diagGaussianEuclideanMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable).mpr inferInstance

/-- Pushing `diagGaussianEuclideanMeasure μ σ` to $\iota \to \mathbb{R}$ recovers
`diagGaussianPiMeasure`. -/
@[simp] lemma diagGaussianEuclideanMeasure_map_ofLp (μ : EuclideanSpace ℝ ι) (σ : ι → ℝ) :
    (diagGaussianEuclideanMeasure μ σ).map WithLp.ofLp =
      diagGaussianPiMeasure (WithLp.ofLp μ) σ := by
  rw [diagGaussianEuclideanMeasure_def, Measure.map_map (WithLp.measurable_ofLp 2 (ι → ℝ))
    (WithLp.measurable_toLp 2 (ι → ℝ))]
  have hcomp : (WithLp.ofLp ∘ WithLp.toLp 2 : (ι → ℝ) → (ι → ℝ)) = id := funext fun _ ↦ rfl
  rw [hcomp, Measure.map_id]

/-- Equivalence of `diagGaussianEuclideanMeasure μ σ` with the diagonal-covariance multivariate
Gaussian law `multivariateGaussian μ (Matrix.diagonal fun i ↦ (σ i) ^ 2)`. -/
theorem diagGaussianEuclideanMeasure_eq_multivariateGaussian_diagonal [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (σ : ι → ℝ) :
    diagGaussianEuclideanMeasure μ σ =
      multivariateGaussian μ (Matrix.diagonal fun i ↦ (σ i) ^ 2) := by
  let L : Matrix ι ι ℝ := Matrix.diagonal σ
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one L μ
  have hcov : L * (1 : Matrix ι ι ℝ) * L.transpose = Matrix.diagonal fun i ↦ (σ i) ^ 2 := by
    simp only [L, Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1 with i; ring
  rw [map_zero, zero_add, hcov, multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)] at hmap
  rw [← hmap, diagGaussianEuclideanMeasure_def, diagGaussianPiMeasure_def]
  have hpi : (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun z i ↦ μ i + σ i * z i) =
      Measure.pi fun i ↦ gaussianReal (μ i) (NNReal.mk ((σ i) ^ 2) (sq_nonneg (σ i))) := by
    rw [Measure.pi_map_pi (μ := fun _ : ι ↦ gaussianReal 0 1)
      (f := fun i (z : ℝ) ↦ μ i + σ i * z) (fun _ ↦ by fun_prop)]
    exact congrArg Measure.pi (funext fun i ↦ by simp)
  rw [← hpi, Measure.map_map (by fun_prop) (by fun_prop)]
  apply congrArg (fun f ↦ (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map f)
  funext z; ext i; simp [L, Matrix.mulVec_diagonal, add_comm]

/-- For constant scale $\sigma_i = \sigma_0$, `diagGaussianEuclideanMeasure` coincides with the
spherical multivariate Gaussian law `multivariateGaussian μ ((σ₀ ^ 2) • 1)`. -/
theorem diagGaussianEuclideanMeasure_const_eq_multivariateGaussian [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (σ₀ : ℝ) :
    diagGaussianEuclideanMeasure μ (fun _ ↦ σ₀) =
      multivariateGaussian μ ((σ₀ ^ 2) • (1 : Matrix ι ι ℝ)) := by
  rw [diagGaussianEuclideanMeasure_eq_multivariateGaussian_diagonal]
  congr 1; ext i j; by_cases hij : i = j <;> simp [hij]

end ProductGaussian

/-! ### Nonnegative-sensitivity calibration, single-coordinate products, and pure impossibility -/

section NonnegSensitivityAndImpossibility

/-- Any two probability measures $P, Q$ on $Y$ are $(\alpha, \beta)$-approximately
indistinguishable whenever $\beta \ge 1$. -/
theorem IsApproxIndistinguishable.of_ge_one {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (α : ℝ) {β : ℝ} (hβ : 1 ≤ β) : IsApproxIndistinguishable α β P Q := by
  rw [isApproxIndistinguishable_iff_forall]; intro E _
  have hPE : P.real E ≤ 1 := (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
  have hQE : Q.real E ≤ 1 := (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
  exact ⟨by linarith [mul_nonneg (Real.exp_nonneg α) (measureReal_nonneg (μ := Q) (s := E))],
    by linarith [mul_nonneg (Real.exp_nonneg α) (measureReal_nonneg (μ := P) (s := E))]⟩

private lemma two_mul_log_div_pos_of_lt_one {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 < 2 * Real.log (1.25 / δ) :=
  mul_pos two_pos (Real.log_pos (by rw [one_lt_div hδ]; linarith))

private lemma nnreal_mk_sq_sqrt (v : ℝ≥0) :
    NNReal.mk ((Real.sqrt (v : ℝ)) ^ 2) (sq_nonneg _) = v :=
  NNReal.coe_injective (Real.sq_sqrt v.coe_nonneg)

/-- Dwork--Roth scalar Gaussian approximate indistinguishability for arbitrary $\Delta \in
\mathbb{R}$ (allowing degenerate sensitivity $\Delta = 0$) and $\varepsilon \in (0, 1]$,
parameterized by $\gamma > 0$. -/
theorem isApproxIndistinguishable_gaussianReal_of_gamma {ε δ γ Δ σ μ₁ μ₂ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlog : 2 * Real.log (1.25 / δ) ≤ γ ^ 2) (hcal : γ * Δ ≤ ε * σ) (hμ : |μ₁ - μ₂| ≤ Δ) :
    IsApproxIndistinguishable ε δ
      (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  by_cases hΔ : 0 < Δ
  · have hσ : γ * Δ / ε ≤ σ := (div_le_iff₀ hε).mpr (by linarith)
    exact isApproxIndistinguishable_gaussianReal hμ hΔ hε hε1 hδ hγ hlog hσ
  · have hEq : μ₁ = μ₂ := sub_eq_zero.mp (abs_nonpos_iff.mp (hμ.trans (not_lt.mp hΔ)))
    subst hEq; exact isApproxIndistinguishable_refl _ hε.le hδ.le

/-- Dwork--Roth scalar Gaussian approximate indistinguishability with square-root calibration
$\Delta \sqrt{2 \log(1.25 / \delta)} \le \varepsilon \sigma$ for all $\Delta \in \mathbb{R}$,
$\varepsilon \in (0, 1]$, and $\delta > 0$. -/
theorem isApproxIndistinguishable_gaussianReal_of_sqrt {ε δ Δ σ μ₁ μ₂ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hcal : Δ * Real.sqrt (2 * Real.log (1.25 / δ)) ≤ ε * σ) (hμ : |μ₁ - μ₂| ≤ Δ) :
    IsApproxIndistinguishable ε δ
      (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  by_cases hδ1 : 1 ≤ δ
  · exact IsApproxIndistinguishable.of_ge_one _ _ ε hδ1
  have hlog_pos := two_mul_log_div_pos_of_lt_one hδ (not_le.mp hδ1)
  exact isApproxIndistinguishable_gaussianReal_of_gamma hε hε1 hδ (Real.sqrt_pos.mpr hlog_pos)
    (Real.sq_sqrt hlog_pos.le).symm.le (by simpa [mul_comm] using hcal) hμ

/-- Variance-parameterized (`ℝ≥0`) version of `isApproxIndistinguishable_gaussianReal_of_gamma`. -/
theorem isApproxIndistinguishable_gaussianReal_of_gamma_nnreal {ε δ γ Δ μ₁ μ₂ : ℝ} {v : ℝ≥0}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlog : 2 * Real.log (1.25 / δ) ≤ γ ^ 2)
    (hcal : γ * Δ ≤ ε * Real.sqrt (v : ℝ)) (hμ : |μ₁ - μ₂| ≤ Δ) :
    IsApproxIndistinguishable ε δ (gaussianReal μ₁ v) (gaussianReal μ₂ v) := by
  rw [← nnreal_mk_sq_sqrt v]
  exact isApproxIndistinguishable_gaussianReal_of_gamma hε hε1 hδ hγ hlog hcal hμ

/-- Variance-parameterized (`ℝ≥0`) version of `isApproxIndistinguishable_gaussianReal_of_sqrt`. -/
theorem isApproxIndistinguishable_gaussianReal_nnreal {ε δ Δ μ₁ μ₂ : ℝ} {v : ℝ≥0}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hcal : Δ * Real.sqrt (2 * Real.log (1.25 / δ)) ≤ ε * Real.sqrt (v : ℝ))
    (hμ : |μ₁ - μ₂| ≤ Δ) :
    IsApproxIndistinguishable ε δ (gaussianReal μ₁ v) (gaussianReal μ₂ v) := by
  rw [← nnreal_mk_sq_sqrt v]
  exact isApproxIndistinguishable_gaussianReal_of_sqrt hε hε1 hδ hcal hμ

/-- Spherical multivariate Gaussian approximate indistinguishability for arbitrary
$\Delta \in \mathbb{R}$ and $\varepsilon \in (0, 1]$, parameterized by $\gamma > 0$. -/
theorem isApproxIndistinguishable_multivariateGaussian_smul_one_of_gamma
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ε δ γ Δ σ : ℝ} {μ₁ μ₂ : EuclideanSpace ℝ ι}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlog : 2 * Real.log (1.25 / δ) ≤ γ ^ 2) (hcal : γ * Δ ≤ ε * σ) (hμ : ‖μ₁ - μ₂‖ ≤ Δ) :
    IsApproxIndistinguishable ε δ
      (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  by_cases hΔ : 0 < Δ
  · have hσ : γ * Δ / ε ≤ σ := (div_le_iff₀ hε).mpr (by linarith)
    exact isApproxIndistinguishable_multivariateGaussian_smul_one hμ hΔ hε hε1 hδ hγ hlog hσ
  · have hEq : μ₁ = μ₂ := sub_eq_zero.mp (norm_le_zero_iff.mp (hμ.trans (not_lt.mp hΔ)))
    subst hEq; exact isApproxIndistinguishable_refl _ hε.le hδ.le

/-- Spherical multivariate Gaussian approximate indistinguishability with square-root calibration
for arbitrary $\Delta \in \mathbb{R}$, $\varepsilon \in (0, 1]$, and $\delta > 0$. -/
theorem isApproxIndistinguishable_multivariateGaussian_smul_one_of_sqrt
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ε δ Δ σ : ℝ} {μ₁ μ₂ : EuclideanSpace ℝ ι}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hcal : Δ * Real.sqrt (2 * Real.log (1.25 / δ)) ≤ ε * σ) (hμ : ‖μ₁ - μ₂‖ ≤ Δ) :
    IsApproxIndistinguishable ε δ
      (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  by_cases hδ1 : 1 ≤ δ
  · exact IsApproxIndistinguishable.of_ge_one _ _ ε hδ1
  have hlog_pos := two_mul_log_div_pos_of_lt_one hδ (not_le.mp hδ1)
  exact isApproxIndistinguishable_multivariateGaussian_smul_one_of_gamma hε hε1 hδ
    (Real.sqrt_pos.mpr hlog_pos) (Real.sq_sqrt hlog_pos.le).symm.le
    (by simpa [mul_comm] using hcal) hμ

/-- Single-coordinate heterogeneous product Gaussian indistinguishability (parameterized by
$\gamma > 0$): if $|\mu_{1, i_0} - \mu_{2, i_0}| \le \Delta$, $\mu_{1, j} = \mu_{2, j}$ for
$j \neq i_0$, $2 \log(1.25 / \delta) \le \gamma^2$, and
$\gamma \Delta \le \varepsilon \sigma_{i_0}$, then `diagGaussianPiMeasure μ₁ σ` and
`diagGaussianPiMeasure μ₂ σ` are $(\varepsilon, \delta)$-approximately indistinguishable. -/
theorem isApproxIndistinguishable_diagGaussianPiMeasure_single_of_gamma
    {ι : Type*} [Fintype ι] {ε δ γ Δ : ℝ} {μ₁ μ₂ σ : ι → ℝ} {i₀ : ι}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlog : 2 * Real.log (1.25 / δ) ≤ γ ^ 2) (hcal : γ * Δ ≤ ε * σ i₀)
    (hμ_i₀ : |μ₁ i₀ - μ₂ i₀| ≤ Δ) (hμ_eq : ∀ j : ι, j ≠ i₀ → μ₁ j = μ₂ j) :
    IsApproxIndistinguishable ε δ (diagGaussianPiMeasure μ₁ σ) (diagGaussianPiMeasure μ₂ σ) := by
  rw [diagGaussianPiMeasure_def, diagGaussianPiMeasure_def]
  exact isApproxIndistinguishable_pi_single i₀ (fun j hj ↦ by rw [hμ_eq j hj])
    (isApproxIndistinguishable_gaussianReal_of_gamma hε hε1 hδ hγ hlog hcal hμ_i₀) hε.le hδ.le

/-- Single-coordinate heterogeneous product Gaussian indistinguishability (square-root
calibration). -/
theorem isApproxIndistinguishable_diagGaussianPiMeasure_single
    {ι : Type*} [Fintype ι] {ε δ Δ : ℝ} {μ₁ μ₂ σ : ι → ℝ} {i₀ : ι}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hcal : Δ * Real.sqrt (2 * Real.log (1.25 / δ)) ≤ ε * σ i₀)
    (hμ_i₀ : |μ₁ i₀ - μ₂ i₀| ≤ Δ) (hμ_eq : ∀ j : ι, j ≠ i₀ → μ₁ j = μ₂ j) :
    IsApproxIndistinguishable ε δ (diagGaussianPiMeasure μ₁ σ) (diagGaussianPiMeasure μ₂ σ) := by
  rw [diagGaussianPiMeasure_def, diagGaussianPiMeasure_def]
  exact isApproxIndistinguishable_pi_single i₀ (fun j hj ↦ by rw [hμ_eq j hj])
    (isApproxIndistinguishable_gaussianReal_of_sqrt hε hε1 hδ hcal hμ_i₀) hε.le hδ.le

private lemma measureReal_gaussianReal_eq_setIntegral (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (gaussianReal μ v).real s = ∫ x in s, gaussianPDFReal μ v x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral μ hv s,
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun _ _ ↦ gaussianPDFReal_nonneg μ v _)]

private lemma le_measureReal_gaussianReal_Ioc {μ t d : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hμt : μ ≤ t) (hd : 0 ≤ d) :
    d * gaussianPDFReal μ v (t + d) ≤ (gaussianReal μ v).real (Set.Ioc t (t + d)) := by
  rw [measureReal_gaussianReal_eq_setIntegral μ hv measurableSet_Ioc]
  refine (?_ : d * gaussianPDFReal μ v (t + d) =
      ∫ _ in Set.Ioc t (t + d), gaussianPDFReal μ v (t + d)).trans_le
    (setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_gaussianPDFReal μ v).integrableOn measurableSet_Ioc fun x hx ↦
      TauCeti.Probability.antitoneOn_gaussianPDFReal μ v
        (hμt.trans hx.1.le) (hμt.trans (by linarith [hx.2])) hx.2)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]; ring

private lemma measureReal_gaussianReal_Ioc_le {μ t d : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hμt : μ ≤ t) (hd : 0 ≤ d) :
    (gaussianReal μ v).real (Set.Ioc t (t + d)) ≤ d * gaussianPDFReal μ v t := by
  rw [measureReal_gaussianReal_eq_setIntegral μ hv measurableSet_Ioc]
  refine (setIntegral_mono_on (integrable_gaussianPDFReal μ v).integrableOn
    (integrableOn_const (by simp)) measurableSet_Ioc fun x hx ↦
    TauCeti.Probability.antitoneOn_gaussianPDFReal μ v
      hμt (hμt.trans hx.1.le) hx.1.le).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]; ring

/-- Impossibility of pure $(\varepsilon, 0)$-approximate indistinguishability for scalar Gaussian
distributions with distinct means $\mu_1 \neq \mu_2$ and positive variance $v \neq 0$. -/
theorem not_isApproxIndistinguishable_gaussianReal_zero {μ₁ μ₂ : ℝ} {v : ℝ≥0}
    (hμ : μ₁ ≠ μ₂) (hv : v ≠ 0) (ε : ℝ) :
    ¬ IsApproxIndistinguishable ε 0 (gaussianReal μ₁ v) (gaussianReal μ₂ v) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have aux : ∀ {a b : ℝ}, b < a →
      ¬ IsApproxIndistinguishable ε 0 (gaussianReal a v) (gaussianReal b v) := by
    intro a b hab hInd
    -- Step 1: Choose a far-right test interval `(t, t + d]` above both means.
    let d : ℝ := (a - b) / 2
    have hd : 0 < d := by dsimp [d]; linarith
    let t : ℝ := max a (b + (2 * (v : ℝ) * max ε 0 + d ^ 2 + 1) / (2 * d))
    have hta : a ≤ t := le_max_left _ _
    have htb : b ≤ t := hab.le.trans hta
    -- Step 2: Compare Gaussian masses on `(t, t + d]` via antitone right-tail densities.
    have hlb := le_measureReal_gaussianReal_Ioc hv hta hd.le
    have hub := measureReal_gaussianReal_Ioc_le hv htb hd.le
    have hineq := (hInd.approxIndistinguishableReal (E := Set.Ioc t (t + d)) measurableSet_Ioc).1
    rw [add_zero] at hineq
    have hcomb := hlb.trans (hineq.trans (mul_le_mul_of_nonneg_left hub (Real.exp_nonneg ε)))
    -- Step 3: Cancel positive prefactors and take logs to contradict the choice of `t`.
    let c : ℝ := d * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
    have hcomb' : c * Real.exp (-(t + d - a) ^ 2 / (2 * (v : ℝ))) ≤
        c * Real.exp (ε + -(t - b) ^ 2 / (2 * (v : ℝ))) := by
      rw [gaussianPDFReal_def, gaussianPDFReal_def] at hcomb
      exact (show c * Real.exp (-(t + d - a) ^ 2 / (2 * v)) = _ by dsimp [c]; ring).trans_le
        (hcomb.trans_eq (by dsimp [c]; rw [Real.exp_add]; ring))
    have hlin := Real.exp_le_exp.mp (le_of_mul_le_mul_left hcomb' (by dsimp [c]; positivity))
    have hmul_v := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ 2 * (v : ℝ))
    have hsimp1 : (2 * (v : ℝ)) * (-(t + d - a) ^ 2 / (2 * (v : ℝ))) = -(t + d - a) ^ 2 := by
      field_simp [hv_pos.ne']
    have hsimp2 : (2 * (v : ℝ)) * (ε + -(t - b) ^ 2 / (2 * (v : ℝ))) =
        2 * (v : ℝ) * ε - (t - b) ^ 2 := by field_simp [hv_pos.ne']; ring
    rw [hsimp1, hsimp2] at hmul_v
    have hquad_id : (t - b) ^ 2 - (t + d - a) ^ 2 = 2 * d * (t - b) - d ^ 2 := by dsimp [d]; ring
    have hupper : 2 * d * (t - b) - d ^ 2 ≤ 2 * (v : ℝ) * max ε 0 := by
      linarith [mul_le_mul_of_nonneg_left (le_max_left ε 0) (by positivity : (0 : ℝ) ≤ 2 * v)]
    have htb_sub : (2 * (v : ℝ) * max ε 0 + d ^ 2 + 1) / (2 * d) ≤ t - b := by
      linarith [le_max_right a (b + (2 * (v : ℝ) * max ε 0 + d ^ 2 + 1) / (2 * d))]
    have hlower := mul_le_mul_of_nonneg_left htb_sub (by positivity : (0 : ℝ) ≤ 2 * d)
    field_simp [hd.ne'] at hlower; linarith
  exact (lt_or_gt_of_ne hμ).elim (fun hlt hInd ↦ aux hlt hInd.symm) aux

/-- Scale-parameterized version of `not_isApproxIndistinguishable_gaussianReal_zero`: for
$\mu_1 \neq \mu_2$ and $\sigma > 0$, $\mathcal{N}(\mu_1, \sigma^2)$ and
$\mathcal{N}(\mu_2, \sigma^2)$ are not $(\varepsilon, 0)$-indistinguishable. -/
theorem not_isApproxIndistinguishable_gaussianReal_sq_zero {μ₁ μ₂ σ : ℝ}
    (hμ : μ₁ ≠ μ₂) (hσ : 0 < σ) (ε : ℝ) :
    ¬ IsApproxIndistinguishable ε 0
      (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  refine not_isApproxIndistinguishable_gaussianReal_zero hμ (fun h0 ↦ ?_) ε
  have hsq : σ ^ 2 = 0 := congrArg NNReal.toReal h0; nlinarith

end NonnegSensitivityAndImpossibility

/-! ### Coordinate-weighted differential privacy mechanisms -/

section WeightedDifferentialPrivacy

/-- Two real vectors $x, x' : \iota \to \mathbb{R}$ are $\beta$-weighted adjacent if some coordinate
$i \in \iota$ satisfies $|x_i - x'_i| \le \beta_i$ and $x_j = x'_j$ for all $j \neq i$. -/
def WeightedAdjacent {ι : Type*} (β x x' : ι → ℝ) : Prop :=
  ∃ i : ι, |x i - x' i| ≤ β i ∧ ∀ j : ι, j ≠ i → x j = x' j

/-- Unfolding formula for `InformationTheory.WeightedAdjacent`. -/
lemma weightedAdjacent_def {ι : Type*} (β x x' : ι → ℝ) :
    WeightedAdjacent β x x' = (∃ i : ι, |x i - x' i| ≤ β i ∧ ∀ j : ι, j ≠ i → x j = x' j) := by
  rfl

/-- Characterization of `InformationTheory.WeightedAdjacent`. -/
@[simp, grind =] lemma weightedAdjacent_iff {ι : Type*} (β x x' : ι → ℝ) :
    WeightedAdjacent β x x' ↔ ∃ i : ι, |x i - x' i| ≤ β i ∧ ∀ j : ι, j ≠ i → x j = x' j := by
  rfl

/-- Symmetry of `InformationTheory.WeightedAdjacent`. -/
lemma WeightedAdjacent.symm {ι : Type*} {β x x' : ι → ℝ} (h : WeightedAdjacent β x x') :
    WeightedAdjacent β x' x := by
  rcases h with ⟨i, hle, hEq⟩
  exact ⟨i, by rwa [abs_sub_comm], fun j hj ↦ (hEq j hj).symm⟩

/-- Monotonicity of `InformationTheory.WeightedAdjacent` in the coordinate radius vector $\beta$. -/
lemma WeightedAdjacent.mono {ι : Type*} {β₁ β₂ x x' : ι → ℝ}
    (h : WeightedAdjacent β₁ x x') (hβ : ∀ i, β₁ i ≤ β₂ i) :
    WeightedAdjacent β₂ x x' := by
  rcases h with ⟨i, hle, hEq⟩; exact ⟨i, hle.trans (hβ i), hEq⟩

/-- Reflexivity of `InformationTheory.WeightedAdjacent` whenever some coordinate $i$ satisfies
$\beta_i \ge 0$. -/
lemma weightedAdjacent_refl {ι : Type*} {β : ι → ℝ} {i : ι} (hβ : 0 ≤ β i) (x : ι → ℝ) :
    WeightedAdjacent β x x :=
  ⟨i, by simpa using hβ, fun _ _ ↦ rfl⟩

/-- Updating a vector $x$ at coordinate $i$ by $v$ produces a $\beta$-weighted adjacent vector
whenever $|x_i - v| \le \beta_i$. -/
lemma weightedAdjacent_update {ι : Type*} [DecidableEq ι] {β x : ι → ℝ} {i : ι} {v : ℝ}
    (hv : |x i - v| ≤ β i) :
    WeightedAdjacent β x (Function.update x i v) :=
  ⟨i, by simpa using hv, fun j hj ↦ (Function.update_of_ne hj v x).symm⟩

/-- A randomized mechanism $M : (\iota \to \mathbb{R}) \to \mathrm{Measure}\,Y$ is
$(\varepsilon, \delta)$-differentially private under $\beta$-weighted adjacency if
$M(x) \approx_{\varepsilon, \delta} M(x')$ for all $\beta$-weighted adjacent inputs $x, x'$. -/
def IsWeightedDifferentiallyPrivate {ι Y : Type*} [MeasurableSpace Y]
    (β : ι → ℝ) (M : (ι → ℝ) → Measure Y) (ε δ : ℝ) : Prop :=
  ∀ x x' : ι → ℝ, WeightedAdjacent β x x' → IsApproxIndistinguishable ε δ (M x) (M x')

/-- Unfolding formula for `InformationTheory.IsWeightedDifferentiallyPrivate`. -/
lemma isWeightedDifferentiallyPrivate_def {ι Y : Type*} [MeasurableSpace Y]
    (β : ι → ℝ) (M : (ι → ℝ) → Measure Y) (ε δ : ℝ) :
    IsWeightedDifferentiallyPrivate β M ε δ =
      (∀ x x' : ι → ℝ, WeightedAdjacent β x x' → IsApproxIndistinguishable ε δ (M x) (M x')) := by
  rfl

/-- Characterization of `InformationTheory.IsWeightedDifferentiallyPrivate`. -/
@[simp, grind =] lemma isWeightedDifferentiallyPrivate_iff {ι Y : Type*} [MeasurableSpace Y]
    (β : ι → ℝ) (M : (ι → ℝ) → Measure Y) (ε δ : ℝ) :
    IsWeightedDifferentiallyPrivate β M ε δ ↔
      ∀ x x' : ι → ℝ, WeightedAdjacent β x x' → IsApproxIndistinguishable ε δ (M x) (M x') := by
  rfl

/-- Monotonicity in privacy parameters $(\varepsilon, \delta)$ for
`IsWeightedDifferentiallyPrivate`. -/
lemma IsWeightedDifferentiallyPrivate.mono {ι Y : Type*} [MeasurableSpace Y]
    {β : ι → ℝ} {M : (ι → ℝ) → Measure Y} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h : IsWeightedDifferentiallyPrivate β M ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    IsWeightedDifferentiallyPrivate β M ε₂ δ₂ :=
  fun x x' hAdj ↦ (h x x' hAdj).mono hε hδ

/-- Contravariance of `IsWeightedDifferentiallyPrivate` in the adjacency radius vector $\beta$. -/
lemma IsWeightedDifferentiallyPrivate.anti_beta {ι Y : Type*} [MeasurableSpace Y]
    {β₁ β₂ : ι → ℝ} {M : (ι → ℝ) → Measure Y} {ε δ : ℝ}
    (h : IsWeightedDifferentiallyPrivate β₂ M ε δ) (hβ : ∀ i, β₁ i ≤ β₂ i) :
    IsWeightedDifferentiallyPrivate β₁ M ε δ :=
  fun x x' hAdj ↦ h x x' (hAdj.mono hβ)

/-- Measurable post-processing invariance for `IsWeightedDifferentiallyPrivate`. -/
theorem IsWeightedDifferentiallyPrivate.map {ι Y Y' : Type*} [MeasurableSpace Y]
    [MeasurableSpace Y'] {β : ι → ℝ} {M : (ι → ℝ) → Measure Y} {ε δ : ℝ}
    (h : IsWeightedDifferentiallyPrivate β M ε δ) {f : Y → Y'} (hf : Measurable f) :
    IsWeightedDifferentiallyPrivate β (fun x ↦ (M x).map f) ε δ :=
  fun x x' hAdj ↦ (h x x' hAdj).map hf

/-- Negative witness on `Fin 2 → Bool`: for any $\sigma > 0$ and $\varepsilon \in \mathbb{R}$,
perturbing the first-coordinate indicator query by $\mathcal{N}(0, \sigma^2)$ fails pure
$(\varepsilon, 0)$-differential privacy. -/
lemma not_isDifferentiallyPrivate_bool_gaussianScalar_zero {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    ¬ IsDifferentiallyPrivate
      (fun (x : Fin 2 → Bool) ↦
        gaussianReal (if x 0 then (1 : ℝ) else 0) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ε 0 := by
  intro hDP
  let x : Fin 2 → Bool := fun _ ↦ true
  let x' : Fin 2 → Bool := Function.update x 0 false
  have hInd := (isDifferentiallyPrivate_iff _ _ _).mp hDP x x' (adjacentDatasets_update x 0 false)
  have hx : (if x 0 then (1 : ℝ) else 0) = 1 := rfl
  have hx' : (if x' 0 then (1 : ℝ) else 0) = 0 := by simp [x']
  rw [hx, hx'] at hInd
  exact not_isApproxIndistinguishable_gaussianReal_sq_zero one_ne_zero hσ ε hInd

/-- Heterogeneous input-perturbation product Gaussian mechanism: if
$\beta_i \sqrt{2 \log(1.25 / \delta)} \le \varepsilon \sigma_i$ for every $i \in \iota$
($\varepsilon \in (0, 1]$, $\delta > 0$), then `fun x ↦ diagGaussianPiMeasure x σ` is
$(\varepsilon, \delta)$-differentially private under $\beta$-weighted adjacency. -/
theorem isWeightedDifferentiallyPrivate_diagGaussianPiMeasure {ι : Type*} [Fintype ι]
    {β σ : ι → ℝ} {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hcal : ∀ i : ι, β i * Real.sqrt (2 * Real.log (1.25 / δ)) ≤ ε * σ i) :
    IsWeightedDifferentiallyPrivate β (fun x ↦ diagGaussianPiMeasure x σ) ε δ := by
  rintro x x' ⟨i₀, hle, hEq⟩
  exact isApproxIndistinguishable_diagGaussianPiMeasure_single hε hε1 hδ (hcal i₀) hle hEq

/-- Heterogeneous input-perturbation diagonal Euclidean Gaussian mechanism: if
$\beta_i \sqrt{2 \log(1.25 / \delta)} \le \varepsilon \sigma_i$ for every $i \in \iota$
($\varepsilon \in (0, 1]$, $\delta > 0$), then
$x \mapsto \mathcal{N}(x, \mathrm{diag}(\sigma_i^2)_{i \in \iota})$ on `EuclideanSpace ℝ ι` is
$(\varepsilon, \delta)$-differentially private under $\beta$-weighted adjacency. -/
theorem isWeightedDifferentiallyPrivate_multivariateGaussian_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {β σ : ι → ℝ} {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hcal : ∀ i : ι, β i * Real.sqrt (2 * Real.log (1.25 / δ)) ≤ ε * σ i) :
    IsWeightedDifferentiallyPrivate β
      (fun x ↦ multivariateGaussian (WithLp.toLp 2 x) (Matrix.diagonal fun i ↦ (σ i) ^ 2)) ε δ := by
  have hpi := (isWeightedDifferentiallyPrivate_diagGaussianPiMeasure hε hε1 hδ hcal).map
    (WithLp.measurable_toLp 2 (ι → ℝ))
  intro x x' hAdj; dsimp only
  have h1 := diagGaussianEuclideanMeasure_eq_multivariateGaussian_diagonal (WithLp.toLp 2 x) σ
  have h2 := diagGaussianEuclideanMeasure_eq_multivariateGaussian_diagonal (WithLp.toLp 2 x') σ
  rw [diagGaussianEuclideanMeasure_def, WithLp.ofLp_toLp] at h1 h2
  rw [← h1, ← h2]; exact hpi x x' hAdj

/-- Scalar query-perturbation Gaussian mechanism under $\beta$-weighted adjacency (parameterized by
$\gamma > 0$). -/
theorem isWeightedDifferentiallyPrivate_gaussianScalar_of_gamma {ι : Type*}
    {β : ι → ℝ} {q : (ι → ℝ) → ℝ} {Δ σ ε δ γ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlog : 2 * Real.log (1.25 / δ) ≤ γ ^ 2) (hcal : γ * Δ ≤ ε * σ)
    (hq : ∀ x x' : ι → ℝ, WeightedAdjacent β x x' → |q x - q x'| ≤ Δ) :
    IsWeightedDifferentiallyPrivate β
      (fun x ↦ gaussianReal (q x) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ε δ :=
  fun x x' hAdj ↦
    isApproxIndistinguishable_gaussianReal_of_gamma hε hε1 hδ hγ hlog hcal (hq x x' hAdj)

/-- Scalar query-perturbation Gaussian mechanism under $\beta$-weighted adjacency (square-root
calibration). -/
theorem isWeightedDifferentiallyPrivate_gaussianScalar {ι : Type*}
    {β : ι → ℝ} {q : (ι → ℝ) → ℝ} {Δ σ ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hcal : Δ * Real.sqrt (2 * Real.log (1.25 / δ)) ≤ ε * σ)
    (hq : ∀ x x' : ι → ℝ, WeightedAdjacent β x x' → |q x - q x'| ≤ Δ) :
    IsWeightedDifferentiallyPrivate β
      (fun x ↦ gaussianReal (q x) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ε δ :=
  fun x x' hAdj ↦
    isApproxIndistinguishable_gaussianReal_of_sqrt hε hε1 hδ hcal (hq x x' hAdj)

/-- Spherical query-perturbation multivariate Gaussian mechanism under $\beta$-weighted adjacency
(parameterized by $\gamma > 0$): if $\|q(x) - q(x')\|_2 \le \Delta$ for all $\beta$-weighted
adjacent $x, x'$, $2 \log(1.25 / \delta) \le \gamma^2$, and $\gamma \Delta \le \varepsilon \sigma$,
then $x \mapsto \mathcal{N}(q(x), \sigma^2 I_\kappa)$ is $(\varepsilon, \delta)$-differentially
private under $\beta$-weighted adjacency. -/
theorem isWeightedDifferentiallyPrivate_multivariateGaussian_smul_one_of_gamma
    {ι κ : Type*} [Fintype κ] [DecidableEq κ] {β : ι → ℝ}
    {q : (ι → ℝ) → EuclideanSpace ℝ κ} {Δ σ ε δ γ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlog : 2 * Real.log (1.25 / δ) ≤ γ ^ 2) (hcal : γ * Δ ≤ ε * σ)
    (hq : ∀ x x' : ι → ℝ, WeightedAdjacent β x x' → ‖q x - q x'‖ ≤ Δ) :
    IsWeightedDifferentiallyPrivate β
      (fun x ↦ multivariateGaussian (q x) ((σ ^ 2) • (1 : Matrix κ κ ℝ))) ε δ :=
  fun x x' hAdj ↦
    isApproxIndistinguishable_multivariateGaussian_smul_one_of_gamma hε hε1 hδ hγ hlog hcal
      (hq x x' hAdj)

/-- Spherical query-perturbation multivariate Gaussian mechanism under $\beta$-weighted adjacency
(square-root calibration). -/
theorem isWeightedDifferentiallyPrivate_multivariateGaussian_smul_one
    {ι κ : Type*} [Fintype κ] [DecidableEq κ] {β : ι → ℝ}
    {q : (ι → ℝ) → EuclideanSpace ℝ κ} {Δ σ ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hcal : Δ * Real.sqrt (2 * Real.log (1.25 / δ)) ≤ ε * σ)
    (hq : ∀ x x' : ι → ℝ, WeightedAdjacent β x x' → ‖q x - q x'‖ ≤ Δ) :
    IsWeightedDifferentiallyPrivate β
      (fun x ↦ multivariateGaussian (q x) ((σ ^ 2) • (1 : Matrix κ κ ℝ))) ε δ :=
  fun x x' hAdj ↦
    isApproxIndistinguishable_multivariateGaussian_smul_one_of_sqrt hε hε1 hδ hcal (hq x x' hAdj)

end WeightedDifferentialPrivacy

end InformationTheory

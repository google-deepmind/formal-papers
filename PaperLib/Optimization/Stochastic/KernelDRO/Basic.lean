/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.Probability.Concentration.BoundedDifferences
public import TauCeti.Probability.Process.EmpiricalMeasure

import TauCeti.MeasureTheory.Integral.Pi

/-!
# Kernel Maximum Mean Discrepancy Ambiguity Balls, Bootstrap Statistics, and Concentration

This module develops Hilbert-space geometry, empirical $V$-statistic calculus, and dimension-free
finite-sample concentration for distributionally robust optimization (DRO) over reproducing kernel
Hilbert space (RKHS) maximum mean discrepancy (MMD) ambiguity balls on general measurable spaces:

1. **Bounded-kernel bounds & Bochner integrability (`PaperLib.Matrix.PosSemidef`)**:
   Cauchy--Schwarz bounds, feature-norm and RKHS evaluation bounds under $k(\xi, \xi) \le C$,
   strong measurability on second-countable spaces, Bochner integrability,
   $\int_\Xi g\,\mathrm{d}\mu = \langle g, m_k(\mu) \rangle$, and $\|m_k(P)\| \le \sqrt{C}$ for
   probability measures.
2. **MMD & ambiguity balls (`PaperLib.Matrix.PosSemidef`, `PaperLib.Optimization`)**:
   $\mathrm{MMD}_k(\mu, \nu) = \|m_k(\mu) - m_k(\nu)\|$, pseudometric and double-integral
   identities, $\mathcal{B}_k(\mu_0, \varepsilon)$, emptiness for $\varepsilon < 0$, center
   membership, monotonicity, and convexity.
3. **Empirical feature means, bootstrap $V$-statistics & quantiles**: empirical feature means,
   equality with `TauCeti.Probability.empiricalFiniteMeasure` KMEs, squared/unsquared bootstrap MMD
   $V$-statistics, Hilbert-norm identities for all $N \in \mathbb{N}$, and `empiricalOrderQuantile`.
4. **Dimension-free finite-sample MMD concentration (`PaperLib.Optimization`)**: second-moment
   identity and $\sqrt{C/N}$ expectation bound, bounded differences ($2\sqrt{C}/N$), McDiarmid's
   tail bound, and $(1 - \delta)$ empirical ball coverage at radius
   $\ge \sqrt{C/N} + \sqrt{2C\log(1/\delta)/N}$.
5. **Gaussian RBF witnesses on $\mathbb{R}$ (`PaperLib.Optimization`)**: strict Dirac separation
   and finite-sample concentration under `ProbabilityTheory.gaussianReal 0 1`.

## Main declarations

* `PaperLib.Matrix.PosSemidef.mmd`, `PaperLib.Matrix.PosSemidef.mmd_sq_eq_integral`,
  `PaperLib.Matrix.PosSemidef.abs_apply_le_sqrt_mul_sqrt`,
  `PaperLib.Matrix.PosSemidef.abs_apply_le_of_diag_le`,
  `PaperLib.Matrix.PosSemidef.norm_kolmogorovFeature_le_sqrt`,
  `PaperLib.Matrix.PosSemidef.abs_rkhs_apply_le_sqrt_mul_norm`,
  `PaperLib.Matrix.PosSemidef.stronglyMeasurable_kolmogorovFeature_of_continuous`,
  `PaperLib.Matrix.PosSemidef.integrable_kolmogorovFeature_of_stronglyMeasurable_of_le`,
  `PaperLib.Matrix.PosSemidef.integrable_rkhs_apply`,
  `PaperLib.Matrix.PosSemidef.integral_rkhs_apply_eq_inner`,
  `PaperLib.Matrix.PosSemidef.norm_kernelMeanEmbedding_le_sqrt`,
  `PaperLib.Optimization.mmdAmbiguityBall`,
  `PaperLib.Optimization.mmdAmbiguityBall_eq_empty_of_neg`,
  `PaperLib.Optimization.self_mem_mmdAmbiguityBall`,
  `PaperLib.Optimization.mmdAmbiguityBall_mono`,
  `PaperLib.Optimization.mem_mmdAmbiguityBall_convex_comb`,
  `PaperLib.Optimization.convex_mmdAmbiguityBall`.
* `PaperLib.Matrix.PosSemidef.empiricalFeatureMean`,
  `PaperLib.Matrix.PosSemidef.kernelMeanEmbedding_empiricalFiniteMeasure`,
  `PaperLib.Matrix.PosSemidef.kernelMeanEmbedding_empiricalFiniteMeasure_of_measurableSingleton`,
  `PaperLib.Optimization.bootstrapMMDSq`, `PaperLib.Optimization.bootstrapMMD`,
  `PaperLib.Optimization.bootstrapMMDSq_eq_norm_sub_sq`,
  `PaperLib.Optimization.bootstrapMMD_eq_norm_sub`,
  `PaperLib.Optimization.bootstrapMMD_eq_mmd_empiricalFiniteMeasure`,
  `PaperLib.Optimization.empiricalOrderQuantile`,
  `PaperLib.Optimization.empiricalOrderQuantile_mono`.
* `PaperLib.Optimization.mmdConcentrationRadius`, `PaperLib.Optimization.empiricalKMEDev`,
  `PaperLib.Optimization.integral_empiricalKMEDev_sq`,
  `PaperLib.Optimization.integral_empiricalKMEDev_sq_le`,
  `PaperLib.Optimization.integral_empiricalKMEDev_le`,
  `PaperLib.Optimization.hasBoundedDifferences_empiricalKMEDev`,
  `PaperLib.Optimization.measureReal_empiricalKMEDev_ge_le`,
  `PaperLib.Optimization.measureReal_empiricalKMEDev_le_mmdConcentrationRadius`,
  `PaperLib.Optimization.measureReal_mem_mmdAmbiguityBall_empiricalFiniteMeasure`,
  `PaperLib.Optimization.gaussianRBF_mmd_dirac_zero_one_pos`,
  `PaperLib.Optimization.gaussianRBF_mem_mmdAmbiguityBall_gaussianReal`.

## References

* A. Gretton, K. M. Borgwardt, M. J. Rasch, B. Schölkopf, and A. Smola, *A kernel two-sample test*,
  Journal of Machine Learning Research 13 (2012), 723–773. DOI: `10.5555/2188385.2188410`.
* K. Muandet, K. Fukumizu, B. Sriperumbudur, and B. Schölkopf, *Kernel Mean Embedding of
  Distributions: A Review and Beyond*, Foundations and Trends in Machine Learning 10 (2017), 1–141.
  DOI: `10.1561/2200000060`.
* A. Berlinet and C. Thomas-Agnan, *Reproducing Kernel Hilbert Spaces in Probability and
  Statistics*, Springer, 2004. DOI: `10.1007/978-1-4419-9096-9`.
* A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming*, SIAM, 2009.
  DOI: `10.1137/1.9780898718751`.
* Yassine Nemmour, Heiner Kremer, Bernhard Schölkopf, Jia-Jie Zhu, *Maximum Mean Discrepancy
  Distributionally Robust Nonlinear Chance-Constrained Optimization with Finite-Sample
  Guarantee*, arXiv:2204.11564 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### 1. Pointwise RKHS Bounds, Bochner Integrability, and Maximum Mean Discrepancy -/

namespace PaperLib.Matrix.PosSemidef

section PointwiseBounds

variable {Ξ : Type*} {k : Ξ → Ξ → ℝ}

/-- **Kernel Cauchy--Schwarz inequality**: `|k ξ ξ'| ≤ Real.sqrt (k ξ ξ) * Real.sqrt (k ξ' ξ')`. -/
theorem abs_apply_le_sqrt_mul_sqrt (hk : Matrix.PosSemidef k) (ξ ξ' : Ξ) :
    |k ξ ξ'| ≤ Real.sqrt (k ξ ξ) * Real.sqrt (k ξ' ξ') := by
  calc
    |k ξ ξ'| = |⟪hk.kolmogorovFeature ξ, hk.kolmogorovFeature ξ'⟫_ℝ| := by
      rw [hk.inner_kolmogorovFeature]
    _ ≤ ‖hk.kolmogorovFeature ξ‖ * ‖hk.kolmogorovFeature ξ'‖ := abs_real_inner_le_norm _ _
    _ = Real.sqrt (k ξ ξ) * Real.sqrt (k ξ' ξ') := by
      simp [hk.norm_kolmogorovFeature]

/-- **Uniform entrywise kernel bound from diagonal bound**: if `k ξ ξ ≤ C` on `Ξ`, then
`|k ξ ξ'| ≤ C` for all `ξ, ξ'`. -/
theorem abs_apply_le_of_diag_le (hk : Matrix.PosSemidef k) {C : ℝ} (hC : ∀ ξ, k ξ ξ ≤ C)
    (ξ ξ' : Ξ) : |k ξ ξ'| ≤ C := by
  have hsq : ‖hk.kolmogorovFeature ξ‖ ^ 2 = k ξ ξ := by simp
  have hC0 : 0 ≤ C := ((sq_nonneg _).trans_eq hsq).trans (hC ξ)
  calc
    |k ξ ξ'| ≤ Real.sqrt (k ξ ξ) * Real.sqrt (k ξ' ξ') := abs_apply_le_sqrt_mul_sqrt hk ξ ξ'
    _ ≤ Real.sqrt C * Real.sqrt C :=
      mul_le_mul (Real.sqrt_le_sqrt (hC ξ)) (Real.sqrt_le_sqrt (hC ξ'))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = C := Real.mul_self_sqrt hC0

/-- If `k ξ ξ ≤ C`, then `‖hk.kolmogorovFeature ξ‖ ≤ Real.sqrt C`. -/
theorem norm_kolmogorovFeature_le_sqrt (hk : Matrix.PosSemidef k) {C : ℝ} {ξ : Ξ}
    (hξ : k ξ ξ ≤ C) : ‖hk.kolmogorovFeature ξ‖ ≤ Real.sqrt C :=
  (hk.norm_kolmogorovFeature ξ).trans_le (Real.sqrt_le_sqrt (by simpa using hξ))

/-- **Pointwise RKHS evaluation bound**: `|g ξ| ≤ Real.sqrt (k ξ ξ) * ‖g‖`. -/
theorem abs_rkhs_apply_le_sqrt_mul_norm (hk : Matrix.PosSemidef k) (g : hk.KolmogorovSpace)
    (ξ : Ξ) :
    let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs
    |g ξ| ≤ Real.sqrt (k ξ ξ) * ‖g‖ := by
  intro
  rw [hk.rkhs_apply]
  exact (abs_real_inner_le_norm _ _).trans_eq (by simp [hk.norm_kolmogorovFeature])

/-- **Bounded-diagonal RKHS evaluation bound**: if `k ξ ξ ≤ C`, then `|g ξ| ≤ Real.sqrt C * ‖g‖`. -/
theorem abs_rkhs_apply_le_sqrt_mul_norm_of_le (hk : Matrix.PosSemidef k) {C : ℝ}
    (g : hk.KolmogorovSpace) {ξ : Ξ} (hξ : k ξ ξ ≤ C) :
    let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs
    |g ξ| ≤ Real.sqrt C * ‖g‖ := by
  intro
  exact (abs_rkhs_apply_le_sqrt_mul_norm hk g ξ).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hξ) (norm_nonneg g))

/-- The **empirical feature mean** `(N : ℝ)⁻¹ • ∑ i, hk.kolmogorovFeature (ξ i)` of `ξ : Fin N → Ξ`
in `hk.KolmogorovSpace`. -/
noncomputable def empiricalFeatureMean (hk : Matrix.PosSemidef k) {N : ℕ} (ξ : Fin N → Ξ) :
    hk.KolmogorovSpace :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, hk.kolmogorovFeature (ξ i)

/-- Definitional unfolding of `PaperLib.Matrix.PosSemidef.empiricalFeatureMean`. -/
theorem empiricalFeatureMean_def (hk : Matrix.PosSemidef k) {N : ℕ} (ξ : Fin N → Ξ) :
    empiricalFeatureMean hk ξ = (N : ℝ)⁻¹ • ∑ i : Fin N, hk.kolmogorovFeature (ξ i) := by rfl

/-- For an empty sample (`N = 0`), the empirical feature mean is zero. -/
@[simp, grind =]
theorem empiricalFeatureMean_zero (hk : Matrix.PosSemidef k) (ξ : Fin 0 → Ξ) :
    empiricalFeatureMean hk ξ = 0 := by simp [empiricalFeatureMean]

end PointwiseBounds

section MeasurableBochner

variable {Ξ : Type*} {k : Ξ → Ξ → ℝ}

/-- On a second-countable space with open sets measurable, the canonical feature map of a jointly
continuous positive-semidefinite kernel is strongly measurable. -/
theorem stronglyMeasurable_kolmogorovFeature_of_continuous [TopologicalSpace Ξ]
    [SecondCountableTopology Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k)) :
    StronglyMeasurable hk.kolmogorovFeature :=
  (hk.continuous_kolmogorovFeature hkc).stronglyMeasurable

variable [MeasurableSpace Ξ]

/-- If `hk.kolmogorovFeature` is strongly measurable and `k ξ ξ ≤ C` on `Ξ`, then
`hk.kolmogorovFeature` is Bochner integrable under every finite measure `μ` on `Ξ`. -/
theorem integrable_kolmogorovFeature_of_stronglyMeasurable_of_le (hk : Matrix.PosSemidef k)
    (hsm : StronglyMeasurable hk.kolmogorovFeature) {C : ℝ} (hC : ∀ ξ, k ξ ξ ≤ C)
    (μ : Measure Ξ) [IsFiniteMeasure μ] : Integrable hk.kolmogorovFeature μ :=
  (integrable_const (Real.sqrt C)).mono' hsm.aestronglyMeasurable
    (ae_of_all μ fun ξ ↦ norm_kolmogorovFeature_le_sqrt hk (hC ξ))

/-- Whenever `hk.kolmogorovFeature` is `μ`-integrable, every `g : hk.KolmogorovSpace` is
`μ`-integrable. -/
theorem integrable_rkhs_apply (hk : Matrix.PosSemidef k) {μ : Measure Ξ}
    (hInt : Integrable hk.kolmogorovFeature μ) (g : hk.KolmogorovSpace) :
    let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs
    Integrable (fun ξ ↦ g ξ) μ := by
  intro
  have heq : (fun ξ ↦ g ξ) = fun ξ ↦ innerSL ℝ g (hk.kolmogorovFeature ξ) := by
    ext ξ; rw [hk.rkhs_apply, real_inner_comm, innerSL_apply_apply]
  exact heq ▸ (innerSL ℝ g).integrable_comp hInt

/-- **Reproducing expectation identity**: whenever `hk.kolmogorovFeature` is `μ`-integrable,
`∫ ξ, g ξ ∂μ = ⟪g, hk.kernelMeanEmbedding μ⟫_ℝ`. -/
theorem integral_rkhs_apply_eq_inner (hk : Matrix.PosSemidef k) {μ : Measure Ξ}
    (hInt : Integrable hk.kolmogorovFeature μ) (g : hk.KolmogorovSpace) :
    let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs
    ∫ ξ, g ξ ∂μ = ⟪g, hk.kernelMeanEmbedding μ⟫_ℝ := by
  intro
  have heq : (fun ξ ↦ g ξ) = fun ξ ↦ ⟪g, hk.kolmogorovFeature ξ⟫_ℝ := by
    ext ξ; rw [hk.rkhs_apply, real_inner_comm]
  rw [heq, hk.kernelMeanEmbedding_def, integral_inner hInt]

/-- Under any probability measure `P`, if `k ξ ξ ≤ C` on `Ξ`, then
`‖hk.kernelMeanEmbedding P‖ ≤ Real.sqrt C`. -/
theorem norm_kernelMeanEmbedding_le_sqrt (hk : Matrix.PosSemidef k) (P : Measure Ξ)
    [IsProbabilityMeasure P] {C : ℝ} (hC : ∀ ξ, k ξ ξ ≤ C) :
    ‖hk.kernelMeanEmbedding P‖ ≤ Real.sqrt C := by
  simpa only [hk.kernelMeanEmbedding_def, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (ae_of_all P fun ξ ↦ norm_kolmogorovFeature_le_sqrt hk (hC ξ))

/-- The **maximum mean discrepancy (MMD)** between `μ` and `ν` on `Ξ`, defined as
`‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖`. -/
noncomputable def mmd (hk : Matrix.PosSemidef k) (μ ν : Measure Ξ) : ℝ :=
  ‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖

/-- Definitional unfolding of `PaperLib.Matrix.PosSemidef.mmd`. -/
theorem mmd_def (hk : Matrix.PosSemidef k) (μ ν : Measure Ξ) :
    mmd hk μ ν = ‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖ := by rfl

/-- Maximum mean discrepancy vanishes on identical measures. -/
@[simp, grind =]
theorem mmd_self (hk : Matrix.PosSemidef k) (μ : Measure Ξ) : mmd hk μ μ = 0 := by simp [mmd]

/-- Symmetry of maximum mean discrepancy: `mmd hk μ ν = mmd hk ν μ`. -/
theorem mmd_comm (hk : Matrix.PosSemidef k) (μ ν : Measure Ξ) : mmd hk μ ν = mmd hk ν μ := by
  rw [mmd, mmd, norm_sub_rev]

/-- Nonnegativity of maximum mean discrepancy: `0 ≤ mmd hk μ ν`. -/
theorem mmd_nonneg (hk : Matrix.PosSemidef k) (μ ν : Measure Ξ) : 0 ≤ mmd hk μ ν := norm_nonneg _

/-- Triangle inequality for maximum mean discrepancy: `mmd hk μ η ≤ mmd hk μ ν + mmd hk ν η`. -/
theorem mmd_triangle (hk : Matrix.PosSemidef k) (μ ν η : Measure Ξ) :
    mmd hk μ η ≤ mmd hk μ ν + mmd hk ν η :=
  norm_sub_le_norm_sub_add_norm_sub
    (hk.kernelMeanEmbedding μ) (hk.kernelMeanEmbedding ν) (hk.kernelMeanEmbedding η)

/-- Double-integral energy representation of squared MMD for `μ`- and `ν`-integrable `Φ_k`. -/
theorem mmd_sq_eq_integral (hk : Matrix.PosSemidef k) {μ ν : Measure Ξ}
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν) :
    mmd hk μ ν ^ 2 =
      (∫ y, ∫ x, k x y ∂μ ∂μ) - 2 * (∫ y, ∫ x, k x y ∂μ ∂ν) + ∫ y, ∫ x, k x y ∂ν ∂ν :=
  hk.norm_kernelMeanEmbedding_sub_sq hμ hν

/-- When `hk.kolmogorovFeature` is strongly measurable, the kernel mean embedding of
`TauCeti.Probability.empiricalFiniteMeasure ξ` coincides with `empiricalFeatureMean hk ξ`. -/
theorem kernelMeanEmbedding_empiricalFiniteMeasure (hk : Matrix.PosSemidef k)
    (hsm : StronglyMeasurable hk.kolmogorovFeature) {N : ℕ} (ξ : Fin N → Ξ) :
    hk.kernelMeanEmbedding (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) =
      empiricalFeatureMean hk ξ := by
  rw [hk.kernelMeanEmbedding_def, TauCeti.Probability.integral_empiricalFiniteMeasure hsm,
    Fintype.card_fin, empiricalFeatureMean_def]

/-- When singletons in `Ξ` are measurable, the kernel mean embedding of
`TauCeti.Probability.empiricalFiniteMeasure ξ` coincides with `empiricalFeatureMean hk ξ` without
measurability assumptions on `hk.kolmogorovFeature`. -/
theorem kernelMeanEmbedding_empiricalFiniteMeasure_of_measurableSingleton
    [MeasurableSingletonClass Ξ] (hk : Matrix.PosSemidef k) {N : ℕ} (ξ : Fin N → Ξ) :
    hk.kernelMeanEmbedding (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) =
      empiricalFeatureMean hk ξ := by
  rw [hk.kernelMeanEmbedding_def,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    Fintype.card_fin, empiricalFeatureMean_def]

end MeasurableBochner

end PaperLib.Matrix.PosSemidef

/-! ### 2. MMD Ambiguity Balls, Bootstrap $V$-Statistics, and Empirical Order Quantiles -/

namespace PaperLib.Optimization

open PaperLib.Matrix.PosSemidef

section AmbiguityBall

variable {Ξ : Type*} [MeasurableSpace Ξ] {k : Ξ → Ξ → ℝ}

/-- The **MMD ambiguity ball** of probability measures on `Ξ` within MMD radius `ε` of `μ₀`. -/
def mmdAmbiguityBall (hk : Matrix.PosSemidef k) (μ₀ : Measure Ξ) (ε : ℝ) : Set (Measure Ξ) :=
  {P | IsProbabilityMeasure P ∧ mmd hk P μ₀ ≤ ε}

/-- Definitional set equality for `PaperLib.Optimization.mmdAmbiguityBall`. -/
theorem mmdAmbiguityBall_def (hk : Matrix.PosSemidef k) (μ₀ : Measure Ξ) (ε : ℝ) :
    mmdAmbiguityBall hk μ₀ ε = {P | IsProbabilityMeasure P ∧ mmd hk P μ₀ ≤ ε} := by rfl

/-- Characterization of membership in `PaperLib.Optimization.mmdAmbiguityBall`. -/
@[simp, grind =]
theorem mem_mmdAmbiguityBall_iff {hk : Matrix.PosSemidef k} {μ₀ : Measure Ξ} {ε : ℝ}
    {P : Measure Ξ} :
    P ∈ mmdAmbiguityBall hk μ₀ ε ↔ IsProbabilityMeasure P ∧ mmd hk P μ₀ ≤ ε := by rfl

/-- For negative radius `ε < 0`, the MMD ambiguity ball is empty. -/
theorem mmdAmbiguityBall_eq_empty_of_neg (hk : Matrix.PosSemidef k) (μ₀ : Measure Ξ) {ε : ℝ}
    (hε : ε < 0) : mmdAmbiguityBall hk μ₀ ε = ∅ := by
  ext P
  simp only [mem_mmdAmbiguityBall_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun _ ↦ not_le.mpr (hε.trans_le (mmd_nonneg hk P μ₀))

/-- A probability reference measure `μ₀` belongs to `mmdAmbiguityBall hk μ₀ ε` for every `0 ≤ ε`. -/
theorem self_mem_mmdAmbiguityBall (hk : Matrix.PosSemidef k) (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] {ε : ℝ} (hε : 0 ≤ ε) : μ₀ ∈ mmdAmbiguityBall hk μ₀ ε :=
  ⟨‹_›, by simpa using hε⟩

/-- Monotonicity of `mmdAmbiguityBall` with respect to the radius `ε₁ ≤ ε₂`. -/
theorem mmdAmbiguityBall_mono (hk : Matrix.PosSemidef k) (μ₀ : Measure Ξ) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) : mmdAmbiguityBall hk μ₀ ε₁ ⊆ mmdAmbiguityBall hk μ₀ ε₂ :=
  fun _ ⟨hP, hm⟩ ↦ ⟨hP, hm.trans hε⟩

/-- **Convex-combination closure of MMD ambiguity balls**: if `P₁, P₂ ∈ mmdAmbiguityBall hk μ₀ ε`
both integrate `hk.kolmogorovFeature` and `a, b : ℝ≥0` satisfy `a + b = 1`, then
`a • P₁ + b • P₂ ∈ mmdAmbiguityBall hk μ₀ ε`. -/
theorem mem_mmdAmbiguityBall_convex_comb {hk : Matrix.PosSemidef k} {μ₀ P₁ P₂ : Measure Ξ}
    {ε : ℝ} (hP₁ : P₁ ∈ mmdAmbiguityBall hk μ₀ ε) (hP₂ : P₂ ∈ mmdAmbiguityBall hk μ₀ ε)
    (hInt₁ : Integrable hk.kolmogorovFeature P₁) (hInt₂ : Integrable hk.kolmogorovFeature P₂)
    {a b : ℝ≥0} (hab : a + b = 1) :
    a • P₁ + b • P₂ ∈ mmdAmbiguityBall hk μ₀ ε := by
  obtain ⟨hprob₁, hm₁⟩ := hP₁
  obtain ⟨hprob₂, hm₂⟩ := hP₂
  refine ⟨⟨by simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
    ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩, ?_⟩
  have hInt₁' : Integrable hk.kolmogorovFeature ((a : ℝ≥0∞) • P₁) :=
    hInt₁.smul_measure ENNReal.coe_ne_top
  have hInt₂' : Integrable hk.kolmogorovFeature ((b : ℝ≥0∞) • P₂) :=
    hInt₂.smul_measure ENNReal.coe_ne_top
  have hkme : hk.kernelMeanEmbedding (a • P₁ + b • P₂) =
      (a : ℝ) • hk.kernelMeanEmbedding P₁ + (b : ℝ) • hk.kernelMeanEmbedding P₂ := by
    change hk.kernelMeanEmbedding ((a : ℝ≥0∞) • P₁ + (b : ℝ≥0∞) • P₂) = _
    rw [hk.kernelMeanEmbedding_add_measure hInt₁' hInt₂', hk.kernelMeanEmbedding_smul_measure,
      hk.kernelMeanEmbedding_smul_measure, ENNReal.coe_toReal, ENNReal.coe_toReal]
  have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hdiff : hk.kernelMeanEmbedding (a • P₁ + b • P₂) - hk.kernelMeanEmbedding μ₀ =
      (a : ℝ) • (hk.kernelMeanEmbedding P₁ - hk.kernelMeanEmbedding μ₀) +
        (b : ℝ) • (hk.kernelMeanEmbedding P₂ - hk.kernelMeanEmbedding μ₀) := by
    rw [hkme]
    conv_lhs => rw [← one_smul ℝ (hk.kernelMeanEmbedding μ₀), ← habR, add_smul]
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
  rw [mmd_def, hdiff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg a.coe_nonneg, Real.norm_of_nonneg b.coe_nonneg,
    ← mmd_def, ← mmd_def]
  exact (add_le_add (mul_le_mul_of_nonneg_left hm₁ a.coe_nonneg)
    (mul_le_mul_of_nonneg_left hm₂ b.coe_nonneg)).trans_eq (by rw [← add_mul, habR, one_mul])

/-- If `hk.kolmogorovFeature` is integrable under every `P ∈ mmdAmbiguityBall hk μ₀ ε`, then
`mmdAmbiguityBall hk μ₀ ε` is convex over `ℝ≥0`. -/
theorem convex_mmdAmbiguityBall {hk : Matrix.PosSemidef k} {μ₀ : Measure Ξ} {ε : ℝ}
    (hInt : ∀ P ∈ mmdAmbiguityBall hk μ₀ ε, Integrable hk.kolmogorovFeature P) :
    Convex ℝ≥0 (mmdAmbiguityBall hk μ₀ ε) :=
  fun _ hP₁ _ hP₂ _ _ _ _ hab ↦
    mem_mmdAmbiguityBall_convex_comb hP₁ hP₂ (hInt _ hP₁) (hInt _ hP₂) hab

end AmbiguityBall

section Bootstrap

variable {Ξ : Type*}

/-- The **squared bootstrap MMD $V$-statistic** of `ξ : Fin N → Ξ` and `I : Fin N → Fin N`. -/
noncomputable def bootstrapMMDSq (k : Ξ → Ξ → ℝ) {N : ℕ} (ξ : Fin N → Ξ)
    (I : Fin N → Fin N) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ((∑ i, ∑ j, k (ξ i) (ξ j)) + (∑ r, ∑ s, k (ξ (I r)) (ξ (I s))) -
    2 * ∑ r, ∑ i, k (ξ i) (ξ (I r)))

/-- Definitional unfolding of `PaperLib.Optimization.bootstrapMMDSq`. -/
theorem bootstrapMMDSq_def (k : Ξ → Ξ → ℝ) {N : ℕ} (ξ : Fin N → Ξ) (I : Fin N → Fin N) :
    bootstrapMMDSq k ξ I =
      ((N : ℝ) ^ 2)⁻¹ * ((∑ i, ∑ j, k (ξ i) (ξ j)) + (∑ r, ∑ s, k (ξ (I r)) (ξ (I s))) -
        2 * ∑ r, ∑ i, k (ξ i) (ξ (I r))) := by rfl

/-- The **unsquared bootstrap MMD statistic** `Real.sqrt (bootstrapMMDSq k ξ I)`. -/
noncomputable def bootstrapMMD (k : Ξ → Ξ → ℝ) {N : ℕ} (ξ : Fin N → Ξ) (I : Fin N → Fin N) : ℝ :=
  Real.sqrt (bootstrapMMDSq k ξ I)

/-- Definitional unfolding of `PaperLib.Optimization.bootstrapMMD`. -/
theorem bootstrapMMD_def (k : Ξ → Ξ → ℝ) {N : ℕ} (ξ : Fin N → Ξ) (I : Fin N → Fin N) :
    bootstrapMMD k ξ I = Real.sqrt (bootstrapMMDSq k ξ I) := by rfl

/-- On an empty sample (`N = 0`), `bootstrapMMDSq` vanishes. -/
@[simp, grind =]
theorem bootstrapMMDSq_zero (k : Ξ → Ξ → ℝ) (ξ : Fin 0 → Ξ) (I : Fin 0 → Fin 0) :
    bootstrapMMDSq k ξ I = 0 := by simp [bootstrapMMDSq]

/-- On an empty sample (`N = 0`), `bootstrapMMD` vanishes. -/
@[simp, grind =]
theorem bootstrapMMD_zero (k : Ξ → Ξ → ℝ) (ξ : Fin 0 → Ξ) (I : Fin 0 → Fin 0) :
    bootstrapMMD k ξ I = 0 := by simp [bootstrapMMD]

private lemma norm_sum_kolmogorovFeature_sq {k : Ξ → Ξ → ℝ} (hk : Matrix.PosSemidef k) {N : ℕ}
    (x : Fin N → Ξ) :
    ‖∑ i : Fin N, hk.kolmogorovFeature (x i)‖ ^ 2 = ∑ i, ∑ j, k (x i) (x j) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [inner_sum]

/-- **Bootstrap $V$-statistic Hilbert-norm identity (squared)**: for any `N : ℕ`,
`bootstrapMMDSq k ξ I = ‖empiricalFeatureMean hk (ξ ∘ I) - empiricalFeatureMean hk ξ‖ ^ 2`. -/
theorem bootstrapMMDSq_eq_norm_sub_sq {k : Ξ → Ξ → ℝ} (hk : Matrix.PosSemidef k) {N : ℕ}
    (ξ : Fin N → Ξ) (I : Fin N → Fin N) :
    bootstrapMMDSq k ξ I =
      ‖empiricalFeatureMean hk (ξ ∘ I) - empiricalFeatureMean hk ξ‖ ^ 2 := by
  rw [empiricalFeatureMean_def, empiricalFeatureMean_def, ← smul_sub, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, inv_pow, norm_sub_sq_real,
    norm_sum_kolmogorovFeature_sq hk (ξ ∘ I), norm_sum_kolmogorovFeature_sq hk ξ]
  have h12 : ⟪∑ r : Fin N, hk.kolmogorovFeature ((ξ ∘ I) r),
      ∑ i : Fin N, hk.kolmogorovFeature (ξ i)⟫_ℝ = ∑ r, ∑ i, k (ξ i) (ξ (I r)) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [real_inner_comm, Function.comp_apply, hk.inner_kolmogorovFeature]
  rw [h12, bootstrapMMDSq_def]
  simp only [Function.comp_apply]; ring

/-- The squared bootstrap $V$-statistic of a positive-semidefinite kernel is nonnegative. -/
theorem bootstrapMMDSq_nonneg {k : Ξ → Ξ → ℝ} (hk : Matrix.PosSemidef k) {N : ℕ}
    (ξ : Fin N → Ξ) (I : Fin N → Fin N) : 0 ≤ bootstrapMMDSq k ξ I :=
  (bootstrapMMDSq_eq_norm_sub_sq hk ξ I).symm ▸ sq_nonneg _

/-- **Bootstrap $V$-statistic Hilbert-norm identity (unsquared)**:
`bootstrapMMD k ξ I = ‖empiricalFeatureMean hk (ξ ∘ I) - empiricalFeatureMean hk ξ‖`. -/
theorem bootstrapMMD_eq_norm_sub {k : Ξ → Ξ → ℝ} (hk : Matrix.PosSemidef k) {N : ℕ}
    (ξ : Fin N → Ξ) (I : Fin N → Fin N) :
    bootstrapMMD k ξ I = ‖empiricalFeatureMean hk (ξ ∘ I) - empiricalFeatureMean hk ξ‖ := by
  rw [bootstrapMMD_def, bootstrapMMDSq_eq_norm_sub_sq hk, Real.sqrt_sq (norm_nonneg _)]

/-- When `hk.kolmogorovFeature` is strongly measurable, `bootstrapMMD k ξ I` equals the MMD between
the resampled and original empirical measures. -/
theorem bootstrapMMD_eq_mmd_empiricalFiniteMeasure [MeasurableSpace Ξ] {k : Ξ → Ξ → ℝ}
    (hk : Matrix.PosSemidef k) (hsm : StronglyMeasurable hk.kolmogorovFeature) {N : ℕ}
    (ξ : Fin N → Ξ) (I : Fin N → Fin N) :
    bootstrapMMD k ξ I = mmd hk (TauCeti.Probability.empiricalFiniteMeasure (ξ ∘ I))
      (TauCeti.Probability.empiricalFiniteMeasure ξ) := by
  rw [bootstrapMMD_eq_norm_sub hk, mmd_def, kernelMeanEmbedding_empiricalFiniteMeasure hk hsm,
    kernelMeanEmbedding_empiricalFiniteMeasure hk hsm]

/-- When singletons in `Ξ` are measurable, `bootstrapMMD k ξ I` equals the MMD between the
resampled and original empirical measures without measurability assumptions on `k`. -/
theorem bootstrapMMD_eq_mmd_empiricalFiniteMeasure_of_measurableSingleton [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] {k : Ξ → Ξ → ℝ} (hk : Matrix.PosSemidef k) {N : ℕ}
    (ξ : Fin N → Ξ) (I : Fin N → Fin N) :
    bootstrapMMD k ξ I = mmd hk (TauCeti.Probability.empiricalFiniteMeasure (ξ ∘ I))
      (TauCeti.Probability.empiricalFiniteMeasure ξ) := by
  rw [bootstrapMMD_eq_norm_sub hk, mmd_def,
    kernelMeanEmbedding_empiricalFiniteMeasure_of_measurableSingleton,
    kernelMeanEmbedding_empiricalFiniteMeasure_of_measurableSingleton]

/-- The **empirical order-statistic quantile** of `B ≥ 1` real values `v : Fin B → ℝ` at level `β`,
selecting index `min (max ⌈B * β⌉₊ 1 - 1) (B - 1)` of `v ∘ Tuple.sort v` (matching 1-indexed
`v_sorted[ceil(B * β)]` for `β ∈ (0, 1]`). -/
noncomputable def empiricalOrderQuantile {B : ℕ} (hB : 0 < B) (v : Fin B → ℝ) (β : ℝ) : ℝ :=
  (v ∘ Tuple.sort v) ⟨min (max (Nat.ceil ((B : ℝ) * β)) 1 - 1) (B - 1), by omega⟩

/-- Definitional unfolding of `PaperLib.Optimization.empiricalOrderQuantile`. -/
theorem empiricalOrderQuantile_def {B : ℕ} (hB : 0 < B) (v : Fin B → ℝ) (β : ℝ) :
    empiricalOrderQuantile hB v β =
      (v ∘ Tuple.sort v) ⟨min (max (Nat.ceil ((B : ℝ) * β)) 1 - 1) (B - 1), by omega⟩ := by rfl

/-- Every empirical order-statistic quantile is an actual entry of `v`. -/
theorem empiricalOrderQuantile_mem_range {B : ℕ} (hB : 0 < B) (v : Fin B → ℝ) (β : ℝ) :
    empiricalOrderQuantile hB v β ∈ Set.range v :=
  ⟨Tuple.sort v ⟨min (max (Nat.ceil ((B : ℝ) * β)) 1 - 1) (B - 1), by omega⟩, rfl⟩

/-- Nonnegativity of `empiricalOrderQuantile` whenever all entries of `v` are nonnegative. -/
theorem empiricalOrderQuantile_nonneg {B : ℕ} (hB : 0 < B) {v : Fin B → ℝ}
    (hv : ∀ m, 0 ≤ v m) (β : ℝ) : 0 ≤ empiricalOrderQuantile hB v β := hv _

/-- Monotonicity of `empiricalOrderQuantile hB v` in the quantile level `β`. -/
theorem monotone_empiricalOrderQuantile {B : ℕ} (hB : 0 < B) (v : Fin B → ℝ) :
    Monotone (empiricalOrderQuantile hB v) := by
  intro β₁ β₂ hβ
  have hceil : Nat.ceil ((B : ℝ) * β₁) ≤ Nat.ceil ((B : ℝ) * β₂) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg B))
  refine Tuple.monotone_sort v ?_
  change min (max ⌈(B : ℝ) * β₁⌉₊ 1 - 1) (B - 1) ≤ min (max ⌈(B : ℝ) * β₂⌉₊ 1 - 1) (B - 1)
  omega

/-- Explicit two-point monotonicity of `empiricalOrderQuantile` in `β₁ ≤ β₂`. -/
theorem empiricalOrderQuantile_mono {B : ℕ} (hB : 0 < B) (v : Fin B → ℝ) {β₁ β₂ : ℝ}
    (hβ : β₁ ≤ β₂) : empiricalOrderQuantile hB v β₁ ≤ empiricalOrderQuantile hB v β₂ :=
  monotone_empiricalOrderQuantile hB v hβ

/-- Permutation invariance of `empiricalOrderQuantile` under any `σ : Equiv.Perm (Fin B)`. -/
@[simp]
theorem empiricalOrderQuantile_comp_perm {B : ℕ} (hB : 0 < B) (v : Fin B → ℝ)
    (σ : Equiv.Perm (Fin B)) (β : ℝ) :
    empiricalOrderQuantile hB (v ∘ σ) β = empiricalOrderQuantile hB v β := by
  simp only [empiricalOrderQuantile, Tuple.comp_perm_comp_sort_eq_comp_sort]

end Bootstrap

/-! ### 3. Dimension-Free Finite-Sample Concentration of Empirical MMD -/

section Concentration

/-- The **dimension-free finite-sample MMD concentration radius**
`Real.sqrt (C / N) + Real.sqrt (2 * C * Real.log (1 / δ) / N)`. -/
noncomputable def mmdConcentrationRadius (C : ℝ) (N : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (C / N) + Real.sqrt (2 * C * Real.log (1 / δ) / N)

/-- Definitional unfolding of `PaperLib.Optimization.mmdConcentrationRadius`. -/
theorem mmdConcentrationRadius_def (C : ℝ) (N : ℕ) (δ : ℝ) :
    mmdConcentrationRadius C N δ =
      Real.sqrt (C / N) + Real.sqrt (2 * C * Real.log (1 / δ) / N) := by rfl

/-- `mmdConcentrationRadius` is nonnegative. -/
theorem mmdConcentrationRadius_nonneg (C : ℝ) (N : ℕ) (δ : ℝ) :
    0 ≤ mmdConcentrationRadius C N δ :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- For `0 < C` and `0 < N`, `mmdConcentrationRadius C N δ` is strictly positive. -/
theorem mmdConcentrationRadius_pos {C : ℝ} (hC : 0 < C) {N : ℕ} (hN : 0 < N) (δ : ℝ) :
    0 < mmdConcentrationRadius C N δ :=
  add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (div_pos hC (Nat.cast_pos.mpr hN)))
    (Real.sqrt_nonneg _)

/-- Decreasing the failure tolerance `δ` increases `mmdConcentrationRadius C N δ` when `0 ≤ C` and
`0 < δ₁ ≤ δ₂`. -/
theorem mmdConcentrationRadius_anti_delta {C : ℝ} (hC : 0 ≤ C) (N : ℕ) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    mmdConcentrationRadius C N δ₂ ≤ mmdConcentrationRadius C N δ₁ := by
  rw [mmdConcentrationRadius_def, mmdConcentrationRadius_def]
  have hlog : Real.log (1 / δ₂) ≤ Real.log (1 / δ₁) :=
    Real.log_le_log (one_div_pos.mpr (hδ₁.trans_le hδ)) (one_div_le_one_div_of_le hδ₁ hδ)
  gcongr

variable {Ξ : Type*} [MeasurableSpace Ξ] {k : Ξ → Ξ → ℝ}

/-- The **empirical kernel mean embedding deviation**
`‖hk.kernelMeanEmbedding P₀ - empiricalFeatureMean hk ξ‖` of `ξ : Fin N → Ξ` from `P₀`. -/
noncomputable def empiricalKMEDev (hk : Matrix.PosSemidef k) (P₀ : Measure Ξ) {N : ℕ}
    (ξ : Fin N → Ξ) : ℝ :=
  ‖hk.kernelMeanEmbedding P₀ - empiricalFeatureMean hk ξ‖

/-- Definitional unfolding of `PaperLib.Optimization.empiricalKMEDev`. -/
theorem empiricalKMEDev_def (hk : Matrix.PosSemidef k) (P₀ : Measure Ξ) {N : ℕ}
    (ξ : Fin N → Ξ) :
    empiricalKMEDev hk P₀ ξ = ‖hk.kernelMeanEmbedding P₀ - empiricalFeatureMean hk ξ‖ := by rfl

/-- When `hk.kolmogorovFeature` is strongly measurable, `empiricalKMEDev hk P₀ ξ` equals the MMD
between `P₀` and `TauCeti.Probability.empiricalFiniteMeasure ξ`. -/
theorem empiricalKMEDev_eq_mmd_empiricalFiniteMeasure (hk : Matrix.PosSemidef k)
    (hsm : StronglyMeasurable hk.kolmogorovFeature) (P₀ : Measure Ξ) {N : ℕ} (ξ : Fin N → Ξ) :
    empiricalKMEDev hk P₀ ξ =
      mmd hk P₀ (TauCeti.Probability.empiricalFiniteMeasure ξ) := by
  rw [empiricalKMEDev_def, mmd_def, kernelMeanEmbedding_empiricalFiniteMeasure hk hsm]

/-- Measurability of `empiricalKMEDev hk P₀` on `Fin N → Ξ` when `hk.kolmogorovFeature` is strongly
measurable. -/
theorem measurable_empiricalKMEDev (hk : Matrix.PosSemidef k) (P₀ : Measure Ξ)
    (hsm : StronglyMeasurable hk.kolmogorovFeature) {N : ℕ} :
    Measurable (empiricalKMEDev hk P₀ (N := N)) := by
  have hsum : StronglyMeasurable (fun ξ : Fin N → Ξ ↦ ∑ i, hk.kolmogorovFeature (ξ i)) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      hsm.comp_measurable (measurable_pi_apply i)
  exact (stronglyMeasurable_const.sub (hsum.const_smul (N : ℝ)⁻¹)).norm.measurable

/-- **Coordinatewise bounded differences of empirical MMD**: if `k x x ≤ C` on `Ξ`, varying a single
coordinate in `ξ : Fin N → Ξ` changes `empiricalKMEDev hk P₀ ξ` by at most `2 * Real.sqrt C / N`. -/
theorem hasBoundedDifferences_empiricalKMEDev (hk : Matrix.PosSemidef k) (P₀ : Measure Ξ)
    {C : ℝ} (hC : ∀ x, k x x ≤ C) (N : ℕ) :
    ProbabilityTheory.HasBoundedDifferences (empiricalKMEDev hk P₀ (N := N))
      (fun _ : Fin N ↦ 2 * Real.sqrt C / N) := by
  refine ProbabilityTheory.hasBoundedDifferences_iff.mpr fun i ξ ξ' hξ ↦ ?_
  have hsub : (hk.kernelMeanEmbedding P₀ - empiricalFeatureMean hk ξ) -
      (hk.kernelMeanEmbedding P₀ - empiricalFeatureMean hk ξ') =
      (N : ℝ)⁻¹ • ∑ j : Fin N, (hk.kolmogorovFeature (ξ' j) - hk.kolmogorovFeature (ξ j)) := by
    rw [sub_sub_sub_cancel_left, empiricalFeatureMean_def, empiricalFeatureMean_def,
      ← smul_sub, Finset.sum_sub_distrib]
  have hsingle : (∑ j : Fin N, (hk.kolmogorovFeature (ξ' j) - hk.kolmogorovFeature (ξ j))) =
      hk.kolmogorovFeature (ξ' i) - hk.kolmogorovFeature (ξ i) := by
    refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    rw [hξ j hji, sub_self]
  calc
    |empiricalKMEDev hk P₀ ξ - empiricalKMEDev hk P₀ ξ'|
      ≤ ‖(hk.kernelMeanEmbedding P₀ - empiricalFeatureMean hk ξ) -
          (hk.kernelMeanEmbedding P₀ - empiricalFeatureMean hk ξ')‖ := abs_norm_sub_norm_le _ _
    _ = (N : ℝ)⁻¹ * ‖hk.kolmogorovFeature (ξ' i) - hk.kolmogorovFeature (ξ i)‖ := by
        rw [hsub, hsingle, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    _ ≤ (N : ℝ)⁻¹ * (‖hk.kolmogorovFeature (ξ' i)‖ + ‖hk.kolmogorovFeature (ξ i)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg N))
    _ ≤ (N : ℝ)⁻¹ * (Real.sqrt C + Real.sqrt C) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (norm_kolmogorovFeature_le_sqrt hk (hC (ξ' i)))
            (norm_kolmogorovFeature_le_sqrt hk (hC (ξ i))))
          (inv_nonneg.mpr (Nat.cast_nonneg N))
    _ = 2 * Real.sqrt C / N := by ring

private lemma integrable_diag_of_stronglyMeasurable_of_le (hk : Matrix.PosSemidef k)
    (hsm : StronglyMeasurable hk.kolmogorovFeature) {C : ℝ} (hC : ∀ x, k x x ≤ C)
    (μ : Measure Ξ) [IsFiniteMeasure μ] : Integrable (fun x ↦ k x x) μ := by
  have hkk_eq : (fun x ↦ k x x) = fun x ↦ ‖hk.kolmogorovFeature x‖ ^ 2 := by ext x; simp
  rw [hkk_eq]
  refine (integrable_const (Real.sqrt C ^ 2)).mono' (hsm.norm.pow 2).aestronglyMeasurable
    (ae_of_all μ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_kolmogorovFeature_le_sqrt hk (hC x)) 2

private lemma integrable_inner_of_bound {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ν : Measure Ω} [IsFiniteMeasure ν] {g₁ g₂ : Ω → H}
    (hg₁ : StronglyMeasurable g₁) (hg₂ : StronglyMeasurable g₂) {B : ℝ} (hB : 0 ≤ B)
    (hb₁ : ∀ ω, ‖g₁ ω‖ ≤ B) (hb₂ : ∀ ω, ‖g₂ ω‖ ≤ B) :
    Integrable (fun ω ↦ ⟪g₁ ω, g₂ ω⟫_ℝ) ν := by
  have hm : Measurable (fun ω ↦ ⟪g₁ ω, g₂ ω⟫_ℝ) :=
    (continuous_inner.comp_stronglyMeasurable (hg₁.prodMk hg₂)).measurable
  refine (integrable_const (B ^ 2)).mono' hm.aestronglyMeasurable (ae_of_all ν fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (hb₁ ω) (hb₂ ω) (norm_nonneg _) hB).trans_eq (sq B).symm)

/-- **Exact Hilbert-space second-moment identity for empirical MMD**: under the i.i.d. product law
`Measure.pi (fun _ : Fin N ↦ P₀)` (`N ≥ 1`), the expected squared KME deviation equals
`N⁻¹ * ((∫ x, k x x ∂P₀) - ‖hk.kernelMeanEmbedding P₀‖ ^ 2)`. -/
theorem integral_empiricalKMEDev_sq (hk : Matrix.PosSemidef k) (P₀ : Measure Ξ)
    [IsProbabilityMeasure P₀] (hsm : StronglyMeasurable hk.kolmogorovFeature)
    {C : ℝ} (hC : ∀ x, k x x ≤ C) {N : ℕ} (hN : 0 < N) :
    ∫ ξ, (empiricalKMEDev hk P₀ ξ) ^ 2 ∂Measure.pi (fun _ : Fin N ↦ P₀) =
      (N : ℝ)⁻¹ * ((∫ x, k x x ∂P₀) - ‖hk.kernelMeanEmbedding P₀‖ ^ 2) := by
  set m₀ : hk.KolmogorovSpace := hk.kernelMeanEmbedding P₀
  set Y : Ξ → hk.KolmogorovSpace := fun x ↦ hk.kolmogorovFeature x - m₀
  set π : Measure (Fin N → Ξ) := Measure.pi (fun _ : Fin N ↦ P₀)
  have hY_sm : StronglyMeasurable Y := hsm.sub stronglyMeasurable_const
  have hΦ_int : Integrable hk.kolmogorovFeature P₀ :=
    integrable_kolmogorovFeature_of_stronglyMeasurable_of_le hk hsm hC P₀
  have hY_int : Integrable Y P₀ := hΦ_int.sub (integrable_const m₀)
  have hY_mean : ∫ x, Y x ∂P₀ = 0 := by
    rw [integral_sub hΦ_int (integrable_const m₀), integral_const, probReal_univ, one_smul,
      ← hk.kernelMeanEmbedding_def, sub_self]
  have hY_norm : ∀ x, ‖Y x‖ ≤ 2 * Real.sqrt C := fun x ↦
    (norm_sub_le _ _).trans ((add_le_add (norm_kolmogorovFeature_le_sqrt hk (hC x))
      (norm_kernelMeanEmbedding_le_sqrt hk P₀ hC)).trans_eq (by ring))
  have hkk_int := integrable_diag_of_stronglyMeasurable_of_le hk hsm hC P₀
  have hinner_int : Integrable (fun x ↦ ⟪hk.kolmogorovFeature x, m₀⟫_ℝ) P₀ := by
    have heq : (fun x ↦ ⟪hk.kolmogorovFeature x, m₀⟫_ℝ) =
        fun x ↦ innerSL ℝ m₀ (hk.kolmogorovFeature x) := by
      ext x; rw [innerSL_apply_apply, real_inner_comm]
    exact heq ▸ (innerSL ℝ m₀).integrable_comp hΦ_int
  have hY_sq_int_val : ∫ x, ‖Y x‖ ^ 2 ∂P₀ = (∫ x, k x x ∂P₀) - ‖m₀‖ ^ 2 := by
    have hexp : (fun x ↦ ‖Y x‖ ^ 2) =
        fun x ↦ (k x x - 2 * ⟪hk.kolmogorovFeature x, m₀⟫_ℝ) + ‖m₀‖ ^ 2 := by
      ext x; simp [Y, norm_sub_sq_real]
    have hdiff_int : Integrable (fun x ↦ k x x - 2 * ⟪hk.kolmogorovFeature x, m₀⟫_ℝ) P₀ :=
      hkk_int.sub (hinner_int.const_mul 2)
    rw [hexp, integral_add hdiff_int (integrable_const _),
      integral_sub hkk_int (hinner_int.const_mul 2), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    have hcross : ∫ x, ⟪hk.kolmogorovFeature x, m₀⟫_ℝ ∂P₀ = ‖m₀‖ ^ 2 := by
      have hcomm : (fun x ↦ ⟪hk.kolmogorovFeature x, m₀⟫_ℝ) =
          fun x ↦ ⟪m₀, hk.kolmogorovFeature x⟫_ℝ := funext fun _ ↦ real_inner_comm _ _
      rw [hcomm, integral_inner hΦ_int, ← hk.kernelMeanEmbedding_def, real_inner_self_eq_norm_sq]
    rw [hcross]; ring
  let f : Fin N → Fin N → (Fin N → Ξ) → ℝ := fun i j ξ ↦ ⟪Y (ξ i), Y (ξ j)⟫_ℝ
  have hf_int : ∀ i j, Integrable (f i j) π := fun i j ↦
    integrable_inner_of_bound (hY_sm.comp_measurable (measurable_pi_apply i))
      (hY_sm.comp_measurable (measurable_pi_apply j)) (by positivity)
      (fun ξ ↦ hY_norm (ξ i)) (fun ξ ↦ hY_norm (ξ j))
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdev_sq : ∀ ξ : Fin N → Ξ,
      (empiricalKMEDev hk P₀ ξ) ^ 2 = ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, f i j ξ := fun ξ ↦ by
    have hdiff : m₀ - empiricalFeatureMean hk ξ = -((N : ℝ)⁻¹ • ∑ i : Fin N, Y (ξ i)) := by
      rw [empiricalFeatureMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, inv_smul_smul₀ hN0, neg_sub]
    rw [empiricalKMEDev_def, hdiff, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      inv_pow, ← real_inner_self_eq_norm_sq, sum_inner]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _)
  have hterm : ∀ i j : Fin N,
      ∫ ξ, f i j ξ ∂π = if i = j then (∫ x, k x x ∂P₀) - ‖m₀‖ ^ 2 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      have hdiag_eq : f i i = fun ξ ↦ ‖Y (ξ i)‖ ^ 2 :=
        funext fun ξ ↦ real_inner_self_eq_norm_sq (Y (ξ i))
      rw [hdiag_eq, ← hY_sq_int_val, ← (measurePreserving_eval (fun _ : Fin N ↦ P₀) i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable (hY_sm.norm.pow 2).aestronglyMeasurable]
    · rw [TauCeti.integral_pi_eq_integral_integral_update (fun _ : Fin N ↦ P₀) i j (hf_int i j)]
      have hupd : ∀ (z : Fin N → Ξ) (p : Ξ × Ξ),
          f i j (Function.update (Function.update z i p.1) j p.2) = ⟪Y p.1, Y p.2⟫_ℝ := fun _ _ ↦ by
        simp only [f, Function.update_of_ne hij, Function.update_self]
      simp_rw [hupd]
      have hprod_int : Integrable (fun p : Ξ × Ξ ↦ ⟪Y p.1, Y p.2⟫_ℝ) (P₀.prod P₀) :=
        integrable_inner_of_bound (hY_sm.comp_measurable measurable_fst)
          (hY_sm.comp_measurable measurable_snd) (by positivity)
          (fun p ↦ hY_norm p.1) (fun p ↦ hY_norm p.2)
      have hprod_zero : ∫ p : Ξ × Ξ, ⟪Y p.1, Y p.2⟫_ℝ ∂P₀.prod P₀ = 0 := by
        rw [integral_prod _ hprod_int]
        have hinner0 : ∀ u : Ξ, ∫ v, ⟪Y u, Y v⟫_ℝ ∂P₀ = 0 := fun u ↦ by
          rw [integral_inner hY_int, hY_mean, inner_zero_right]
        simp [hinner0]
      simp [hprod_zero]
  simp_rw [hdev_sq]
  rw [integral_const_mul, integral_finsetSum Finset.univ
    (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hf_int i j)]
  have hsum_eval : (∑ i : Fin N, ∫ ξ, (∑ j : Fin N, f i j ξ) ∂π) =
      (N : ℝ) * ((∫ x, k x x ∂P₀) - ‖m₀‖ ^ 2) := by
    calc
      (∑ i : Fin N, ∫ ξ, (∑ j : Fin N, f i j ξ) ∂π)
        = ∑ i : Fin N, ∑ j : Fin N, ∫ ξ, f i j ξ ∂π :=
          Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hf_int i j
      _ = ∑ i : Fin N, ((∫ x, k x x ∂P₀) - ‖m₀‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [hterm]
      _ = (N : ℝ) * ((∫ x, k x x ∂P₀) - ‖m₀‖ ^ 2) := by simp [mul_sub]
  rw [hsum_eval]
  field_simp [hN0]

/-- **Second-moment bound for empirical MMD**: if `k x x ≤ C` on `Ξ` and `0 < N`, then
`∫ ξ, (empiricalKMEDev hk P₀ ξ) ^ 2 ∂Measure.pi (fun _ : Fin N ↦ P₀) ≤ C / N`. -/
theorem integral_empiricalKMEDev_sq_le (hk : Matrix.PosSemidef k) (P₀ : Measure Ξ)
    [IsProbabilityMeasure P₀] (hsm : StronglyMeasurable hk.kolmogorovFeature)
    {C : ℝ} (hC : ∀ x, k x x ≤ C) {N : ℕ} (hN : 0 < N) :
    ∫ ξ, (empiricalKMEDev hk P₀ ξ) ^ 2 ∂Measure.pi (fun _ : Fin N ↦ P₀) ≤ C / N := by
  rw [integral_empiricalKMEDev_sq hk P₀ hsm hC hN]
  have hkk_int := integrable_diag_of_stronglyMeasurable_of_le hk hsm hC P₀
  have hint_le : ∫ x, k x x ∂P₀ ≤ C :=
    (integral_mono hkk_int (integrable_const C) hC).trans_eq (by simp)
  have hsub_le : (∫ x, k x x ∂P₀) - ‖hk.kernelMeanEmbedding P₀‖ ^ 2 ≤ C := by
    linarith [sq_nonneg ‖hk.kernelMeanEmbedding P₀‖]
  exact (mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq
    (inv_mul_eq_div (N : ℝ) C)

/-- **Expectation bound for empirical MMD**: if `k x x ≤ C` on `Ξ` and `0 < N`, then
`∫ ξ, empiricalKMEDev hk P₀ ξ ∂Measure.pi (fun _ : Fin N ↦ P₀) ≤ Real.sqrt (C / N)`. -/
theorem integral_empiricalKMEDev_le (hk : Matrix.PosSemidef k) (P₀ : Measure Ξ)
    [IsProbabilityMeasure P₀] (hsm : StronglyMeasurable hk.kolmogorovFeature)
    {C : ℝ} (hC : ∀ x, k x x ≤ C) {N : ℕ} (hN : 0 < N) :
    ∫ ξ, empiricalKMEDev hk P₀ ξ ∂Measure.pi (fun _ : Fin N ↦ P₀) ≤ Real.sqrt (C / N) := by
  set π : Measure (Fin N → Ξ) := Measure.pi (fun _ : Fin N ↦ P₀)
  set Δ : (Fin N → Ξ) → ℝ := empiricalKMEDev hk P₀
  have hlp2 : MemLp Δ 2 π := (hasBoundedDifferences_empiricalKMEDev hk P₀ hC N).memLp
    (fun _ : Fin N ↦ P₀) (measurable_empiricalKMEDev hk P₀ hsm) 2
  have hvar := ProbabilityTheory.variance_nonneg Δ π
  rw [ProbabilityTheory.variance_eq_sub hlp2] at hvar
  simp only [Pi.pow_apply] at hvar
  have hM_nonneg : 0 ≤ ∫ ξ, Δ ξ ∂π := integral_nonneg fun _ ↦ norm_nonneg _
  have hM_sq : (∫ ξ, Δ ξ ∂π) ^ 2 ≤ C / N := by
    linarith [hvar, integral_empiricalKMEDev_sq_le hk P₀ hsm hC hN]
  exact (Real.sqrt_sq hM_nonneg).symm.trans_le (Real.sqrt_le_sqrt hM_sq)

/-- **Upper exponential tail bound for empirical MMD**: for `0 < C`, `0 < N`, and `0 ≤ t`,
the `P₀^{\otimes N}`-probability that `Real.sqrt (C / N) + t ≤ empiricalKMEDev hk P₀ ξ` is at most
`Real.exp (-(N : ℝ) * t ^ 2 / (2 * C))`. -/
theorem measureReal_empiricalKMEDev_ge_le (hk : Matrix.PosSemidef k) (P₀ : Measure Ξ)
    [IsProbabilityMeasure P₀] (hsm : StronglyMeasurable hk.kolmogorovFeature)
    {C : ℝ} (hCpos : 0 < C) (hC : ∀ x, k x x ≤ C) {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin N ↦ P₀).real
        {ξ | Real.sqrt (C / N) + t ≤ empiricalKMEDev hk P₀ ξ} ≤
      Real.exp (-(N : ℝ) * t ^ 2 / (2 * C)) := by
  set π : Measure (Fin N → Ξ) := Measure.pi (fun _ : Fin N ↦ P₀)
  set Δ : (Fin N → Ξ) → ℝ := empiricalKMEDev hk P₀
  have hΔ_meas : Measurable Δ := measurable_empiricalKMEDev hk P₀ hsm
  have hbd := hasBoundedDifferences_empiricalKMEDev hk P₀ hC N
  have hmean := integral_empiricalKMEDev_le hk P₀ hsm hC hN
  have hsub : {ξ : Fin N → Ξ | Real.sqrt (C / N) + t ≤ Δ ξ} ⊆
      {ξ : Fin N → Ξ | t ≤ Δ ξ - ∫ ω, Δ ω ∂π} := fun ξ hξ ↦ by
    rw [Set.mem_ofPred_eq] at hξ ⊢; linarith
  refine (measureReal_mono hsub).trans
    ((hbd.measureReal_sub_integral_ge_le (fun _ : Fin N ↦ P₀) hΔ_meas ht).trans_eq ?_)
  congr 1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hC0 : C ≠ 0 := hCpos.ne'
  have hsum : (∑ _ : Fin N, (2 * Real.sqrt C / (N : ℝ)) ^ 2) = 4 * C / (N : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, mul_pow,
      Real.sq_sqrt hCpos.le]
    field_simp [hN0]; ring
  rw [hsum]
  field_simp [hN0, hC0]; ring

/-- **High-probability finite-sample concentration of empirical MMD**: for `0 ≤ C`, `k x x ≤ C`,
`0 < N`, and `δ ∈ (0, 1]`,
`1 - δ ≤ P₀^{\otimes N} {ξ | empiricalKMEDev hk P₀ ξ ≤ mmdConcentrationRadius C N δ}`. -/
theorem measureReal_empiricalKMEDev_le_mmdConcentrationRadius (hk : Matrix.PosSemidef k)
    (P₀ : Measure Ξ) [IsProbabilityMeasure P₀] (hsm : StronglyMeasurable hk.kolmogorovFeature)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, k x x ≤ C) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P₀).real
      {ξ | empiricalKMEDev hk P₀ ξ ≤ mmdConcentrationRadius C N δ} := by
  set π : Measure (Fin N → Ξ) := Measure.pi (fun _ : Fin N ↦ P₀)
  set Δ : (Fin N → Ξ) → ℝ := empiricalKMEDev hk P₀
  set R : ℝ := mmdConcentrationRadius C N δ
  rcases hC0.eq_or_lt with rfl | hCpos
  · have hΦ0 : ∀ x, hk.kolmogorovFeature x = 0 := fun x ↦
      norm_le_zero_iff.mp (by simpa [Real.sqrt_zero] using norm_kolmogorovFeature_le_sqrt hk (hC x))
    have hΔ0 : ∀ ξ, Δ ξ = 0 := fun ξ ↦ by
      simp [Δ, empiricalKMEDev_def, hk.kernelMeanEmbedding_def, empiricalFeatureMean_def, hΦ0]
    have huniv : {ξ : Fin N → Ξ | Δ ξ ≤ R} = Set.univ :=
      Set.eq_univ_of_forall fun ξ ↦ by simpa [hΔ0 ξ] using mmdConcentrationRadius_nonneg 0 N δ
    rw [huniv, probReal_univ]; linarith
  · have hΔ_meas : Measurable Δ := measurable_empiricalKMEDev hk P₀ hsm
    set t₀ : ℝ := Real.sqrt (2 * C * Real.log (1 / δ) / N)
    let A : ℕ → Set (Fin N → Ξ) := fun m ↦ {ξ | R + 1 / ((m : ℝ) + 1) ≤ Δ ξ}
    have hA_mono : Monotone A := fun m n hmn ξ hξ ↦ by
      rw [Set.mem_ofPred_eq] at hξ ⊢
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    have hUnion : (⋃ m : ℕ, A m) = {ξ : Fin N → Ξ | R < Δ ξ} := by
      ext ξ
      simp only [mem_iUnion, A, Set.mem_ofPred_eq]
      refine ⟨fun ⟨m, hm⟩ ↦ by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity],
        fun hlt ↦ ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨m, by linarith⟩
    have htend : Tendsto (fun m ↦ π.real (A m)) atTop (𝓝 (π.real {ξ | R < Δ ξ})) := by
      have hm := tendsto_measure_iUnion_atTop (μ := π) hA_mono
      rw [hUnion] at hm
      exact (ENNReal.tendsto_toReal (measure_ne_top π _)).comp hm
    have hexp_t0 : Real.exp (-(N : ℝ) * t₀ ^ 2 / (2 * C)) = δ := by
      have hlog_nonneg : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ0 hδ1)
      have hrad_nonneg : 0 ≤ 2 * C * Real.log (1 / δ) / N := by positivity
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hC_ne : C ≠ 0 := hCpos.ne'
      have harg : -(N : ℝ) * t₀ ^ 2 / (2 * C) = Real.log δ := by
        rw [Real.sq_sqrt hrad_nonneg, one_div, Real.log_inv]
        field_simp [hN0, hC_ne]
      rw [harg, Real.exp_log hδ0]
    have hA_le : ∀ m : ℕ, π.real (A m) ≤ δ := fun m ↦ by
      have ht_m : 0 ≤ t₀ + 1 / ((m : ℝ) + 1) := add_nonneg (Real.sqrt_nonneg _) (by positivity)
      have hA_eq : A m = {ξ | Real.sqrt (C / N) + (t₀ + 1 / ((m : ℝ) + 1)) ≤ Δ ξ} := by
        ext ξ; simp only [A, R, mmdConcentrationRadius_def, t₀, Set.mem_ofPred_eq, add_assoc]
      rw [hA_eq]
      calc
        π.real {ξ | Real.sqrt (C / N) + (t₀ + 1 / ((m : ℝ) + 1)) ≤ Δ ξ}
          ≤ Real.exp (-(N : ℝ) * (t₀ + 1 / ((m : ℝ) + 1)) ^ 2 / (2 * C)) :=
            measureReal_empiricalKMEDev_ge_le hk P₀ hsm hCpos hC hN ht_m
        _ ≤ Real.exp (-(N : ℝ) * t₀ ^ 2 / (2 * C)) := by
            refine Real.exp_le_exp.mpr ?_
            have hsq : t₀ ^ 2 ≤ (t₀ + 1 / ((m : ℝ) + 1)) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity)) 2
            have hmul : (N : ℝ) * t₀ ^ 2 ≤ (N : ℝ) * (t₀ + 1 / ((m : ℝ) + 1)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg N)
            have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ 2 * C by positivity)
            simp only [neg_mul, neg_div]
            exact neg_le_neg hdiv
        _ = δ := hexp_t0
    have hstrict_le : π.real {ξ | R < Δ ξ} ≤ δ := le_of_tendsto' htend hA_le
    have hcompl_eq : {ξ : Fin N → Ξ | Δ ξ ≤ R} = {ξ : Fin N → Ξ | R < Δ ξ}ᶜ := by
      ext ξ; simp [not_lt]
    rw [hcompl_eq, probReal_compl_eq_one_sub (measurableSet_lt measurable_const hΔ_meas)]
    linarith

/-- **High-probability empirical MMD ambiguity-ball coverage**: whenever
`mmdConcentrationRadius C N δ ≤ ρ`, `P₀` lies in the empirical MMD ambiguity ball
`mmdAmbiguityBall hk (TauCeti.Probability.empiricalFiniteMeasure ξ) ρ` with probability
at least `1 - δ`. -/
theorem measureReal_mem_mmdAmbiguityBall_empiricalFiniteMeasure (hk : Matrix.PosSemidef k)
    (P₀ : Measure Ξ) [IsProbabilityMeasure P₀] (hsm : StronglyMeasurable hk.kolmogorovFeature)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, k x x ≤ C) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ρ : ℝ} (hρ : mmdConcentrationRadius C N δ ≤ ρ) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P₀).real
      {ξ | P₀ ∈ mmdAmbiguityBall hk (TauCeti.Probability.empiricalFiniteMeasure ξ) ρ} := by
  refine (measureReal_empiricalKMEDev_le_mmdConcentrationRadius hk P₀ hsm hC0 hC hN hδ0 hδ1).trans
    (measureReal_mono fun ξ hξ ↦ ?_)
  rw [Set.mem_ofPred_eq] at hξ
  rw [Set.mem_ofPred_eq, mem_mmdAmbiguityBall_iff,
    ← empiricalKMEDev_eq_mmd_empiricalFiniteMeasure hk hsm P₀ ξ]
  exact ⟨‹_›, hξ.trans hρ⟩

/-- **Symmetric empirical ambiguity-ball concentration**: whenever
`mmdConcentrationRadius C N δ ≤ ρ` and `0 < N`, `TauCeti.Probability.empiricalFiniteMeasure ξ`
belongs to `mmdAmbiguityBall hk P₀ ρ` with probability `≥ 1 - δ`. -/
theorem measureReal_empiricalFiniteMeasure_mem_mmdAmbiguityBall (hk : Matrix.PosSemidef k)
    (P₀ : Measure Ξ) [IsProbabilityMeasure P₀] (hsm : StronglyMeasurable hk.kolmogorovFeature)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, k x x ≤ C) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ρ : ℝ} (hρ : mmdConcentrationRadius C N δ ≤ ρ) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P₀).real
      {ξ | (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) ∈
        mmdAmbiguityBall hk P₀ ρ} := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine (measureReal_empiricalKMEDev_le_mmdConcentrationRadius hk P₀ hsm hC0 hC hN hδ0 hδ1).trans
    (measureReal_mono fun ξ hξ ↦ ?_)
  rw [Set.mem_ofPred_eq] at hξ
  rw [Set.mem_ofPred_eq, mem_mmdAmbiguityBall_iff, mmd_comm,
    ← empiricalKMEDev_eq_mmd_empiricalFiniteMeasure hk hsm P₀ ξ]
  exact ⟨inferInstance, hξ.trans hρ⟩

end Concentration

/-! ### 4. Gaussian RBF Non-Vacuity and Sharpness Witnesses on $\mathbb{R}$ -/

section Witnesses

/-- Strong measurability of the Kolmogorov feature map of the unscaled Gaussian RBF kernel on
`ℝ`. -/
theorem stronglyMeasurable_kolmogorovFeature_gaussianRBF :
    StronglyMeasurable (Matrix.posSemidef_rexp_neg_sq_norm (V := ℝ)).kolmogorovFeature :=
  stronglyMeasurable_kolmogorovFeature_of_continuous (Matrix.posSemidef_rexp_neg_sq_norm (V := ℝ))
    (by fun_prop)

/-- **Strict Dirac separation witness on `ℝ`**: under `(x, y) ↦ Real.exp (-‖x - y‖ ^ 2)`, the MMD
between `Measure.dirac 0` and `Measure.dirac 1` is strictly positive. -/
theorem gaussianRBF_mmd_dirac_zero_one_pos :
    0 < mmd (Matrix.posSemidef_rexp_neg_sq_norm (V := ℝ))
      (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) := by
  set hk := Matrix.posSemidef_rexp_neg_sq_norm (V := ℝ)
  have hsq : mmd hk (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) ^ 2 =
      2 - 2 * Real.exp (-1) := by
    rw [mmd_sq_eq_integral hk (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    simp; ring
  have hsq_pos : 0 < mmd hk (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) ^ 2 := by
    linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
  have hne : mmd hk (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) ≠ 0 := fun h ↦ by
    rw [h] at hsq_pos; norm_num at hsq_pos
  exact lt_of_le_of_ne (mmd_nonneg hk _ _) hne.symm

/-- **Zero-radius separation witness on `ℝ`**: `Measure.dirac 1` does not lie in the zero-radius
Gaussian RBF MMD ambiguity ball centered at `Measure.dirac 0`. -/
theorem dirac_one_not_mem_gaussianRBF_mmdAmbiguityBall_zero :
    Measure.dirac (1 : ℝ) ∉
      mmdAmbiguityBall (Matrix.posSemidef_rexp_neg_sq_norm (V := ℝ)) (Measure.dirac (0 : ℝ)) 0 := by
  rw [mem_mmdAmbiguityBall_iff, mmd_comm, not_and]
  exact fun _ ↦ not_le.mpr gaussianRBF_mmd_dirac_zero_one_pos

/-- **Concrete Gaussian RBF concentration witness on `ℝ`**: for i.i.d. standard Gaussian samples
`P₀ = ProbabilityTheory.gaussianReal 0 1`, `0 < N`, and `δ ∈ (0, 1]`, `P₀` belongs to the empirical
Gaussian RBF MMD ambiguity ball of radius `mmdConcentrationRadius 1 N δ` with probability at least
`1 - δ`. -/
theorem gaussianRBF_mem_mmdAmbiguityBall_gaussianReal {N : ℕ} (hN : 0 < N) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let P₀ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P₀).real
      {ξ | P₀ ∈ mmdAmbiguityBall (Matrix.posSemidef_rexp_neg_sq_norm (V := ℝ))
        (TauCeti.Probability.empiricalFiniteMeasure ξ) (mmdConcentrationRadius 1 N δ)} :=
  measureReal_mem_mmdAmbiguityBall_empiricalFiniteMeasure
    (Matrix.posSemidef_rexp_neg_sq_norm (V := ℝ)) (ProbabilityTheory.gaussianReal 0 1)
    stronglyMeasurable_kolmogorovFeature_gaussianRBF zero_le_one (fun x ↦ by simp) hN
    hδ0 hδ1 le_rfl

end Witnesses

end PaperLib.Optimization

end

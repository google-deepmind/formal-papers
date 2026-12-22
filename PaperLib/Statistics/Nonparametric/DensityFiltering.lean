module

public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Multivariate Kernel Density Estimation and Nearest-Neighbor Sample Filtering

Multivariate probability density kernels and the $d$-dimensional standard isotropic Gaussian kernel
on `EuclideanSpace ℝ (Fin d)`, the multivariate Parzen–Rosenblatt kernel density estimator,
Silverman's normal-reference bandwidth rule, relative-mode superlevel sample filtering, and
metric-space $k$-nearest-neighbor squared-distance cluster energy with relative-minimum sublevel
sample filtering.

## Main declarations

- `ProbabilityTheory.IsMultivariateDensityKernel`, `ProbabilityTheory.stdGaussianDensityKernel`,
  `ProbabilityTheory.stdGaussianDensityKernel_eq_prod_gaussianPDFReal`,
  `ProbabilityTheory.isMultivariateDensityKernel_stdGaussianDensityKernel`: multivariate density
  kernels and the isotropic Gaussian kernel on $\mathbb{R}^d$.
- `ProbabilityTheory.multivariateKDE`,
  `ProbabilityTheory.IsMultivariateDensityKernel.integral_multivariateKDE_eq_one`,
  `ProbabilityTheory.silvermanBandwidth`, `ProbabilityTheory.silvermanBandwidth_strictAnti`,
  `ProbabilityTheory.tendsto_silvermanBandwidth_atTop`: multivariate Parzen–Rosenblatt KDE, unit
  mass preservation, and Silverman bandwidth asymptotics.
- `ProbabilityTheory.maxSampleDensity`, `ProbabilityTheory.kdeFilteredSet`,
  `ProbabilityTheory.kdeFilteredSet_nonempty`, `ProbabilityTheory.kdeFilteredSet_anti_threshold`,
  `ProbabilityTheory.exists_kdeFilteredSet_outlier_removal_fin2`: relative-mode KDE filtering and
  planar outlier rejection.
- `ProbabilityTheory.IsKNearestNeighborSet`, `ProbabilityTheory.IsSelfKNearestNeighborSet`,
  `ProbabilityTheory.isSelfKNearestNeighborSet_iff_erase`, `ProbabilityTheory.knnClusterEnergy`,
  `ProbabilityTheory.IsKNearestNeighborSet.sum_dist_sq_eq`,
  `ProbabilityTheory.knnClusterEnergy_pos`: metric-space $k$NN sets and tie-independent energy.
- `ProbabilityTheory.minKnnClusterEnergy`, `ProbabilityTheory.knnFilteredSet`,
  `ProbabilityTheory.knnFilteredSet_nonempty`, `ProbabilityTheory.knnFilteredSet_anti_threshold`,
  `ProbabilityTheory.knnFilteredSet_image_of_dist_mul`,
  `ProbabilityTheory.exists_knnFilteredSet_outlier_removal_fin2`: relative-minimum $k$NN filtering,
  similarity equivariance, and planar outlier rejection.

## References

* Difeng Cai, Paulina Sepúlveda, *Data-Driven Self-Supervised Learning for the Discovery of
  Solution Singularity for Partial Differential Equations*, arXiv:2506.23344 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Multivariate density kernels and the standard isotropic Gaussian kernel -/

section MultivariateKernels

/-- A function $K : \mathbb{R}^d \to \mathbb{R}$ on `EuclideanSpace ℝ (Fin d)` is a multivariate
probability density kernel if it is Lebesgue integrable, nonnegative, and integrates to $1$. -/
def IsMultivariateDensityKernel {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Integrable K volume ∧ (∀ x, 0 ≤ K x) ∧ ∫ x, K x = 1

lemma isMultivariateDensityKernel_def {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMultivariateDensityKernel K = (Integrable K volume ∧ (∀ x, 0 ≤ K x) ∧ ∫ x, K x = 1) := rfl

@[simp, grind =] lemma isMultivariateDensityKernel_iff {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsMultivariateDensityKernel K ↔ Integrable K volume ∧ (∀ x, 0 ≤ K x) ∧ ∫ x, K x = 1 := Iff.rfl

/-- Every multivariate density kernel is Lebesgue integrable on `EuclideanSpace ℝ (Fin d)`. -/
lemma IsMultivariateDensityKernel.integrable {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsMultivariateDensityKernel K) : Integrable K volume := hK.1

/-- Every multivariate density kernel is pointwise nonnegative on `EuclideanSpace ℝ (Fin d)`. -/
lemma IsMultivariateDensityKernel.nonneg {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsMultivariateDensityKernel K) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ K x := hK.2.1 x

/-- Every multivariate density kernel has unit total Lebesgue integral on $\mathbb{R}^d$. -/
lemma IsMultivariateDensityKernel.integral_eq_one {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsMultivariateDensityKernel K) : ∫ x, K x = 1 := hK.2.2

/-- Reflecting a multivariate density kernel across the origin preserves the kernel property. -/
theorem IsMultivariateDensityKernel.comp_neg {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsMultivariateDensityKernel K) : IsMultivariateDensityKernel (fun x ↦ K (-x)) :=
  ⟨hK.integrable.comp_neg, fun x ↦ hK.nonneg (-x),
    (integral_neg_eq_self K volume).trans hK.integral_eq_one⟩

/-- Precomposing a multivariate density kernel with a linear isometric equivalence preserves it. -/
theorem IsMultivariateDensityKernel.comp_linearIsometryEquiv {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsMultivariateDensityKernel K)
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsMultivariateDensityKernel (fun x ↦ K (L x)) := by
  have hmp : MeasurePreserving L.toMeasurableEquiv volume volume := L.measurePreserving
  exact ⟨(hmp.integrable_comp_emb L.toMeasurableEquiv.measurableEmbedding).mpr hK.integrable,
    fun x ↦ hK.nonneg (L x), (hmp.integral_comp' K).trans hK.integral_eq_one⟩

/-- Weighting Lebesgue measure by `ENNReal.ofReal ∘ K` yields a Borel probability measure. -/
theorem IsMultivariateDensityKernel.isProbabilityMeasure_withDensity {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsMultivariateDensityKernel K) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (K x)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hK.integrable (ae_of_all _ hK.nonneg),
    hK.integral_eq_one, ENNReal.ofReal_one]⟩

/-- The $d$-dimensional standard isotropic Gaussian density kernel
$K_{\mathrm{G}, d}(x) = (2\pi)^{-d/2} \exp(-\|x\|^2 / 2)$ on `EuclideanSpace ℝ (Fin d)`. -/
def stdGaussianDensityKernel (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 / (2 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)

lemma stdGaussianDensityKernel_def (d : ℕ) :
    stdGaussianDensityKernel d =
      fun x ↦ 1 / (2 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := rfl

@[grind =] lemma stdGaussianDensityKernel_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stdGaussianDensityKernel d x =
      1 / (2 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := rfl

/-- The standard isotropic Gaussian kernel is strictly positive everywhere on $\mathbb{R}^d$. -/
theorem stdGaussianDensityKernel_pos (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < stdGaussianDensityKernel d x := by rw [stdGaussianDensityKernel_apply]; positivity

/-- The standard isotropic Gaussian kernel is nonnegative everywhere on $\mathbb{R}^d$. -/
theorem stdGaussianDensityKernel_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ stdGaussianDensityKernel d x := (stdGaussianDensityKernel_pos d x).le

/-- Evaluation of `stdGaussianDensityKernel` at the origin equals $(2\pi)^{-d/2}$. -/
@[simp, grind =] theorem stdGaussianDensityKernel_zero (d : ℕ) :
    stdGaussianDensityKernel d 0 = 1 / (2 * Real.pi) ^ ((d : ℝ) / 2) := by
  simp [stdGaussianDensityKernel_apply]

/-- Reflection symmetry of `stdGaussianDensityKernel` across the origin. -/
@[simp, grind =] theorem stdGaussianDensityKernel_neg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stdGaussianDensityKernel d (-x) = stdGaussianDensityKernel d x := by
  simp [stdGaussianDensityKernel_apply]

/-- The standard isotropic Gaussian kernel attains its global maximum at the origin. -/
theorem stdGaussianDensityKernel_le_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stdGaussianDensityKernel d x ≤ stdGaussianDensityKernel d 0 := by
  rw [stdGaussianDensityKernel_apply, stdGaussianDensityKernel_zero]
  exact mul_le_of_le_one_right (by positivity) <| Real.exp_le_one_iff.mpr <|
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖x‖)) zero_le_two

/-- Orthogonal / linear-isometry invariance of `stdGaussianDensityKernel`. -/
theorem stdGaussianDensityKernel_comp_linearIsometry {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    stdGaussianDensityKernel d (L x) = stdGaussianDensityKernel d x := by
  simp [stdGaussianDensityKernel_apply]

/-- Invariance of `stdGaussianDensityKernel` under any linear isometric equivalence. -/
@[simp] theorem stdGaussianDensityKernel_comp_linearIsometryEquiv {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    stdGaussianDensityKernel d (L x) = stdGaussianDensityKernel d x :=
  stdGaussianDensityKernel_comp_linearIsometry L.toLinearIsometry x

/-- Borel measurability of `stdGaussianDensityKernel d`. -/
@[fun_prop] theorem measurable_stdGaussianDensityKernel (d : ℕ) :
    Measurable (stdGaussianDensityKernel d) := by unfold stdGaussianDensityKernel; fun_prop

/-- **Coordinatewise product factorization** of `stdGaussianDensityKernel`. -/
theorem stdGaussianDensityKernel_eq_prod_gaussianPDFReal (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stdGaussianDensityKernel d x = ∏ i : Fin d, gaussianPDFReal 0 1 (x.ofLp i) := by
  rw [TauCeti.Probability.prod_gaussianPDFReal_zero_one (Fin d) x.ofLp, Fintype.card_fin,
    ← EuclideanSpace.real_norm_sq_eq, stdGaussianDensityKernel_apply]
  rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity), one_div]

/-- **The $d$-dimensional standard isotropic Gaussian kernel is a multivariate probability density
kernel** on `EuclideanSpace ℝ (Fin d)`. -/
theorem isMultivariateDensityKernel_stdGaussianDensityKernel (d : ℕ) :
    IsMultivariateDensityKernel (stdGaussianDensityKernel d) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let g : (Fin d → ℝ) → ℝ := fun y ↦ ∏ i : Fin d, gaussianPDFReal 0 1 (y i)
  have hfg : stdGaussianDensityKernel d = g ∘ e :=
    funext (stdGaussianDensityKernel_eq_prod_gaussianPDFReal d)
  have hg_int : Integrable g volume := by
    rw [volume_pi]; exact Integrable.fintype_prod fun _ ↦ integrable_gaussianPDFReal 0 1
  refine ⟨hfg ▸ (hmp.integrable_comp_emb e.measurableEmbedding).mpr hg_int,
    stdGaussianDensityKernel_nonneg d, ?_⟩
  rw [hfg, Function.comp_def, hmp.integral_comp' g]
  simp only [g, integral_fintype_prod_volume_eq_pow, Fintype.card_fin,
    integral_gaussianPDFReal_eq_one 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0), one_pow]

end MultivariateKernels

/-! ### 2. Multivariate Parzen–Rosenblatt KDE, Silverman bandwidth, and relative-mode filtering -/

section MultivariateKDECore
variable {d : ℕ}

/-- The multivariate Parzen–Rosenblatt kernel density estimator on `EuclideanSpace ℝ (Fin d)`:
$\hat{f}_{K, h}(X; x) = |X|^{-1} \sum_{y \in X} h^{-d} K(h^{-1}(x - y))$. -/
def multivariateKDE (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (X.card : ℝ)⁻¹ * ∑ y ∈ X, (1 / h ^ d) * K (h⁻¹ • (x - y))

lemma multivariateKDE_def (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    multivariateKDE K h X =
      fun x ↦ (X.card : ℝ)⁻¹ * ∑ y ∈ X, (1 / h ^ d) * K (h⁻¹ • (x - y)) := rfl

@[grind =] lemma multivariateKDE_apply (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    multivariateKDE K h X x = (X.card : ℝ)⁻¹ * ∑ y ∈ X, (1 / h ^ d) * K (h⁻¹ • (x - y)) := rfl

@[simp, grind =] lemma multivariateKDE_empty (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : multivariateKDE K h ∅ x = 0 := by simp [multivariateKDE_apply]

/-- Pointwise nonnegativity of `multivariateKDE` for $h > 0$ and a nonnegative kernel $K \ge 0$. -/
theorem multivariateKDE_nonneg {K : EuclideanSpace ℝ (Fin d) → ℝ} {h : ℝ} (hh : 0 < h)
    (hK : ∀ u, 0 ≤ K u) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ multivariateKDE K h X x := by
  rw [multivariateKDE_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (hK _))

/-- Diagonal sample-point lower bound: for $x \in X$, $h > 0$, and $K \ge 0$, retaining $y = x$
gives $\hat{f}_{K, h}(X; x) \ge K(0) / (|X| h^d)$. -/
theorem multivariateKDE_ge_of_mem {K : EuclideanSpace ℝ (Fin d) → ℝ} {h : ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ X) (hh : 0 < h) (hK : ∀ u, 0 ≤ K u) :
    K 0 / ((X.card : ℝ) * h ^ d) ≤ multivariateKDE K h X x := by
  rw [multivariateKDE_apply]
  have hsingle : (1 / h ^ d) * K 0 ≤ ∑ y ∈ X, (1 / h ^ d) * K (h⁻¹ • (x - y)) := by
    simpa only [sub_self, smul_zero] using
      Finset.single_le_sum (f := fun y ↦ (1 / h ^ d) * K (h⁻¹ • (x - y)))
        (fun _ _ ↦ mul_nonneg (by positivity) (hK _)) hx
  exact (by ring : K 0 / ((X.card : ℝ) * h ^ d) = (X.card : ℝ)⁻¹ * ((1 / h ^ d) * K 0)) ▸
    mul_le_mul_of_nonneg_left hsingle (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- At every sample point $x \in X$, `multivariateKDE K h X x > 0` for $h > 0$, $K \ge 0$,
$K(0) > 0$. -/
theorem multivariateKDE_pos_of_mem {K : EuclideanSpace ℝ (Fin d) → ℝ} {h : ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ X) (hh : 0 < h) (hK : ∀ u, 0 ≤ K u) (hK0 : 0 < K 0) :
    0 < multivariateKDE K h X x :=
  (div_pos hK0 (mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hx⟩)) (pow_pos hh d))).trans_le
    (multivariateKDE_ge_of_mem hx hh hK)

/-- Global strict positivity of the isotropic Gaussian multivariate KDE for nonempty $X$ and
$h > 0$. -/
theorem multivariateKDE_stdGaussian_pos {h : ℝ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : X.Nonempty) (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) :
    0 < multivariateKDE (stdGaussianDensityKernel d) h X x := by
  rw [multivariateKDE_apply]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hX.card_pos))
    (Finset.sum_pos (fun _ _ ↦ mul_pos (by positivity) (stdGaussianDensityKernel_pos d _)) hX)

/-- Lebesgue integrability of `multivariateKDE K h X` for integrable $K$ and $h > 0$. -/
theorem integrable_multivariateKDE {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Integrable K volume)
    {h : ℝ} (hh : 0 < h) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    Integrable (multivariateKDE K h X) volume := by
  rw [multivariateKDE_def]
  have hsmul := (integrable_comp_smul_iff volume K (inv_ne_zero hh.ne')).mpr hK
  exact (integrable_finsetSum X fun y _ ↦
    (hsmul.comp_sub_right y).const_mul (1 / h ^ d)).const_mul _

/-- **Mass preservation of `multivariateKDE`**: over a nonempty finite sample $X \subseteq
\mathbb{R}^d$, if $K$ is a multivariate probability density kernel and $h > 0$, then
$\int_{\mathbb{R}^d} \hat{f}_{K, h}(X; x)\,\mathrm{d}x = 1$. -/
theorem IsMultivariateDensityKernel.integral_multivariateKDE_eq_one
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsMultivariateDensityKernel K)
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty) {h : ℝ} (hh : 0 < h) :
    ∫ x, multivariateKDE K h X x = 1 := by
  have hsmul := (integrable_comp_smul_iff volume K (inv_ne_zero hh.ne')).mpr hK.integrable
  simp only [multivariateKDE_apply]
  rw [integral_const_mul,
    integral_finsetSum X fun y _ ↦ (hsmul.comp_sub_right y).const_mul (1 / h ^ d)]
  have hterm : ∀ y ∈ X, ∫ x, (1 / h ^ d) * K (h⁻¹ • (x - y)) = 1 := fun y _ ↦ by
    rw [integral_const_mul, integral_sub_right_eq_self (fun u ↦ K (h⁻¹ • u)) y,
      Measure.integral_comp_inv_smul_of_nonneg volume K hh.le, finrank_euclideanSpace_fin,
      hK.integral_eq_one, smul_eq_mul, mul_one, one_div, inv_mul_cancel₀ (pow_ne_zero d hh.ne')]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hX.card_pos.ne')]

/-- Over a nonempty finite sample and $h > 0$, `multivariateKDE K h X` is a multivariate density
kernel whenever $K$ is. -/
theorem IsMultivariateDensityKernel.isMultivariateDensityKernel_multivariateKDE
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsMultivariateDensityKernel K)
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty) {h : ℝ} (hh : 0 < h) :
    IsMultivariateDensityKernel (multivariateKDE K h X) :=
  ⟨integrable_multivariateKDE hK.integrable hh X, multivariateKDE_nonneg hh hK.nonneg X,
    hK.integral_multivariateKDE_eq_one hX hh⟩

/-- Left-translation equivariance of `multivariateKDE` on `EuclideanSpace ℝ (Fin d)`. -/
theorem multivariateKDE_map_add_left (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (v x : EuclideanSpace ℝ (Fin d)) :
    multivariateKDE K h (X.map (Equiv.addLeft v).toEmbedding) (v + x) =
      multivariateKDE K h X x := by simp [multivariateKDE_apply, add_sub_add_left_eq_sub]

/-- Right-translation equivariance of `multivariateKDE` on `EuclideanSpace ℝ (Fin d)`. -/
theorem multivariateKDE_map_add_right (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (v x : EuclideanSpace ℝ (Fin d)) :
    multivariateKDE K h (X.map (Equiv.addRight v).toEmbedding) (x + v) =
      multivariateKDE K h X x := by simp [multivariateKDE_apply, add_sub_add_right_eq_sub]

/-- Linear-isometry equivariance of `multivariateKDE`. -/
theorem multivariateKDE_map_linearIsometry (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (L : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    multivariateKDE K h (X.map ⟨L, L.injective⟩) (L x) = multivariateKDE (K ∘ L) h X x := by
  simp only [multivariateKDE_apply, Finset.card_map, Finset.sum_map, Function.Embedding.coeFn_mk,
    Function.comp_apply, ← map_sub, ← map_smul]

/-- Orthogonal / linear-isometry invariance of the isotropic Gaussian `multivariateKDE`. -/
theorem multivariateKDE_stdGaussian_map_linearIsometry (h : ℝ)
    (L : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (X : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    multivariateKDE (stdGaussianDensityKernel d) h (X.map ⟨L, L.injective⟩) (L x) =
      multivariateKDE (stdGaussianDensityKernel d) h X x := by
  rw [multivariateKDE_map_linearIsometry,
    show stdGaussianDensityKernel d ∘ L = stdGaussianDensityKernel d from
      funext (stdGaussianDensityKernel_comp_linearIsometry L)]

end MultivariateKDECore

section SilvermanAndMaxSample

/-- **Silverman's normal-reference bandwidth rule** in dimension $d$ for sample size $N$:
$h_{\mathrm{Sil}}(d, N) = \bigl(\frac{1}{4} N (d + 2)\bigr)^{-1 / (d + 4)}$. -/
def silvermanBandwidth (d N : ℕ) : ℝ :=
  ((1 / 4 : ℝ) * (N : ℝ) * ((d : ℝ) + 2)) ^ (-(1 : ℝ) / ((d : ℝ) + 4))

lemma silvermanBandwidth_def (d N : ℕ) :
    silvermanBandwidth d N =
      ((1 / 4 : ℝ) * (N : ℝ) * ((d : ℝ) + 2)) ^ (-(1 : ℝ) / ((d : ℝ) + 4)) := rfl

/-- Silverman's bandwidth is strictly positive for every positive sample size $N > 0$. -/
theorem silvermanBandwidth_pos {d N : ℕ} (hN : 0 < N) : 0 < silvermanBandwidth d N := by
  rw [silvermanBandwidth_def]
  have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Silverman's bandwidth is strictly decreasing in the sample size $N$ for $0 < N_1 < N_2$. -/
theorem silvermanBandwidth_strictAnti {d N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (h : N₁ < N₂) :
    silvermanBandwidth d N₂ < silvermanBandwidth d N₁ := by
  rw [silvermanBandwidth_def, silvermanBandwidth_def]
  set q : ℝ := (1 : ℝ) / ((d : ℝ) + 4)
  have hq : 0 < q := by dsimp [q]; positivity
  have ha₁ : 0 < (1 / 4 : ℝ) * (N₁ : ℝ) * ((d : ℝ) + 2) := by
    have : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁; positivity
  have ha₂ : 0 < (1 / 4 : ℝ) * (N₂ : ℝ) * ((d : ℝ) + 2) := by
    have : (0 : ℝ) < N₂ := Nat.cast_pos.mpr (hN₁.trans h); positivity
  have hlt : (1 / 4 : ℝ) * (N₁ : ℝ) * ((d : ℝ) + 2) <
      (1 / 4 : ℝ) * (N₂ : ℝ) * ((d : ℝ) + 2) := by
    have hN : (N₁ : ℝ) < (N₂ : ℝ) := Nat.cast_lt.mpr h
    have hd2 : 0 < (d : ℝ) + 2 := by positivity
    nlinarith
  rw [show -(1 : ℝ) / ((d : ℝ) + 4) = -q by dsimp [q]; ring, Real.rpow_neg ha₁.le,
    Real.rpow_neg ha₂.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos ha₁ q) (Real.rpow_lt_rpow ha₁.le hlt hq)

/-- Silverman's bandwidth converges to $0$ as $N \to \infty$ at rate $N^{-1 / (d + 4)}$. -/
theorem tendsto_silvermanBandwidth_atTop (d : ℕ) :
    Tendsto (silvermanBandwidth d) atTop (𝓝 0) := by
  set c : ℝ := (1 / 4 : ℝ) * ((d : ℝ) + 2)
  set q : ℝ := (1 : ℝ) / ((d : ℝ) + 4)
  have hc : 0 < c := by dsimp [c]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hrpow : Tendsto (fun N : ℕ ↦ ((c * (N : ℝ)) ^ q)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop hq).comp (Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop))
  refine hrpow.congr fun N ↦ ?_
  have hbase : c * (N : ℝ) = (1 / 4 : ℝ) * (N : ℝ) * ((d : ℝ) + 2) := by dsimp [c]; ring
  rw [silvermanBandwidth_def, ← hbase, show -(1 : ℝ) / ((d : ℝ) + 4) = -q by dsimp [q]; ring,
    Real.rpow_neg (by positivity)]

/-- Empirical maximum of a density or score function $\rho : \alpha \to \mathbb{R}$ over a finite
sample $X$, defined as $\sup (\rho(X))$. -/
def maxSampleDensity {α : Type*} (ρ : α → ℝ) (X : Finset α) : ℝ :=
  sSup (ρ '' (X : Set α))

lemma maxSampleDensity_def {α : Type*} (ρ : α → ℝ) (X : Finset α) :
    maxSampleDensity ρ X = sSup (ρ '' (X : Set α)) := rfl

/-- Over a nonempty finite sample $X$, `maxSampleDensity ρ X` coincides with `X.sup' hX ρ`. -/
theorem maxSampleDensity_eq_sup' {α : Type*} (ρ : α → ℝ) {X : Finset α} (hX : X.Nonempty) :
    maxSampleDensity ρ X = X.sup' hX ρ := by
  rw [maxSampleDensity_def]
  obtain ⟨x₀, hx₀, hsup⟩ := Finset.exists_mem_eq_sup' hX ρ
  exact IsGreatest.csSup_eq ⟨⟨x₀, hx₀, hsup.symm⟩, fun _ ⟨_, hx, hEq⟩ ↦ hEq ▸ Finset.le_sup' ρ hx⟩

/-- Every point $x \in X$ has score bounded above by `maxSampleDensity ρ X`. -/
theorem le_maxSampleDensity {α : Type*} (ρ : α → ℝ) {X : Finset α} {x : α} (hx : x ∈ X) :
    ρ x ≤ maxSampleDensity ρ X := by
  rw [maxSampleDensity_eq_sup' ρ ⟨x, hx⟩]; exact Finset.le_sup' ρ hx

/-- Over any nonempty finite sample $X$, `maxSampleDensity ρ X` is attained on $X$. -/
theorem exists_mem_eq_maxSampleDensity {α : Type*} (ρ : α → ℝ) {X : Finset α} (hX : X.Nonempty) :
    ∃ x ∈ X, ρ x = maxSampleDensity ρ X := by
  obtain ⟨x, hx, hsup⟩ := Finset.exists_mem_eq_sup' hX ρ
  exact ⟨x, hx, by rw [maxSampleDensity_eq_sup' ρ hX, hsup]⟩

end SilvermanAndMaxSample

section KDEFiltering
variable {d : ℕ}

/-- For a nonempty finite sample $X \subseteq \mathbb{R}^d$, $h > 0$, and $K \ge 0$ with
$K(0) > 0$, `maxSampleDensity (multivariateKDE K h X) X` is strictly positive. -/
theorem maxSampleDensity_multivariateKDE_pos {K : EuclideanSpace ℝ (Fin d) → ℝ} {h : ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty) (hh : 0 < h)
    (hK : ∀ u, 0 ≤ K u) (hK0 : 0 < K 0) :
    0 < maxSampleDensity (multivariateKDE K h X) X := by
  obtain ⟨x, hx⟩ := hX
  exact (multivariateKDE_pos_of_mem hx hh hK hK0).trans_le
    (le_maxSampleDensity (multivariateKDE K h X) hx)

/-- **Relative-mode KDE sample filter**: retains all sample points $x \in X$ whose KDE value
strictly exceeds $\gamma$ times the maximum sample KDE value on $X$. -/
def kdeFilteredSet (K : EuclideanSpace ℝ (Fin d) → ℝ) (h γ : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) : Finset (EuclideanSpace ℝ (Fin d)) :=
  X.filter (fun x ↦ γ * maxSampleDensity (multivariateKDE K h X) X < multivariateKDE K h X x)

lemma kdeFilteredSet_def (K : EuclideanSpace ℝ (Fin d) → ℝ) (h γ : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    kdeFilteredSet K h γ X =
      X.filter (fun x ↦ γ * maxSampleDensity (multivariateKDE K h X) X < multivariateKDE K h X x) :=
  rfl

@[simp, grind =] lemma mem_kdeFilteredSet_iff {K : EuclideanSpace ℝ (Fin d) → ℝ} {h γ : ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ kdeFilteredSet K h γ X ↔
      x ∈ X ∧ γ * maxSampleDensity (multivariateKDE K h X) X < multivariateKDE K h X x :=
  Finset.mem_filter

/-- Every KDE-filtered subset is contained in the original sample $X$. -/
theorem kdeFilteredSet_subset (K : EuclideanSpace ℝ (Fin d) → ℝ) (h γ : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) : kdeFilteredSet K h γ X ⊆ X :=
  Finset.filter_subset _ X

/-- Cardinality of `kdeFilteredSet K h γ X` never exceeds `X.card`. -/
theorem card_kdeFilteredSet_le (K : EuclideanSpace ℝ (Fin d) → ℝ) (h γ : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) : (kdeFilteredSet K h γ X).card ≤ X.card :=
  Finset.card_filter_le X _

/-- **Guaranteed nonemptiness of `kdeFilteredSet`**: for any nonempty sample $X$, $h > 0$,
nonnegative kernel $K$ with $K(0) > 0$, and relative threshold $\gamma < 1$, at least one sample
mode maximizer survives filtering. -/
theorem kdeFilteredSet_nonempty {K : EuclideanSpace ℝ (Fin d) → ℝ} {h γ : ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty) (hh : 0 < h)
    (hK : ∀ u, 0 ≤ K u) (hK0 : 0 < K 0) (hγ : γ < 1) :
    (kdeFilteredSet K h γ X).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := exists_mem_eq_maxSampleDensity (multivariateKDE K h X) hX
  have hM_pos : 0 < maxSampleDensity (multivariateKDE K h X) X :=
    maxSampleDensity_multivariateKDE_pos hX hh hK hK0
  refine ⟨x, mem_kdeFilteredSet_iff.mpr ⟨hx, ?_⟩⟩
  rw [hmax]; exact mul_lt_of_lt_one_left hM_pos hγ

/-- **Threshold antitonicity of `kdeFilteredSet`**: raising $\gamma_1$ to $\gamma_2 \ge \gamma_1$
shrinks the retained sample subset whenever $X$ is nonempty, $h > 0$, and $K \ge 0$. -/
theorem kdeFilteredSet_anti_threshold {K : EuclideanSpace ℝ (Fin d) → ℝ} {h γ₁ γ₂ : ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty) (hh : 0 < h)
    (hK : ∀ u, 0 ≤ K u) (hγ : γ₁ ≤ γ₂) :
    kdeFilteredSet K h γ₂ X ⊆ kdeFilteredSet K h γ₁ X := by
  obtain ⟨x₀, hx₀⟩ := hX
  have hM_nn : 0 ≤ maxSampleDensity (multivariateKDE K h X) X :=
    (multivariateKDE_nonneg hh hK X x₀).trans (le_maxSampleDensity (multivariateKDE K h X) hx₀)
  intro x hx; rw [mem_kdeFilteredSet_iff] at hx ⊢
  exact ⟨hx.1, (mul_le_mul_of_nonneg_right hγ hM_nn).trans_lt hx.2⟩

/-- Raising $\gamma_1$ to $\gamma_2 \ge \gamma_1$ monotonically decreases filtered sample size. -/
theorem card_kdeFilteredSet_anti_threshold {K : EuclideanSpace ℝ (Fin d) → ℝ} {h γ₁ γ₂ : ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty) (hh : 0 < h)
    (hK : ∀ u, 0 ≤ K u) (hγ : γ₁ ≤ γ₂) :
    (kdeFilteredSet K h γ₂ X).card ≤ (kdeFilteredSet K h γ₁ X).card :=
  Finset.card_le_card (kdeFilteredSet_anti_threshold hX hh hK hγ)

end KDEFiltering

/-! ### 3. Metric-space $k$-nearest-neighbor cluster energy and relative-minimum filtering -/

section KNearestNeighbor
variable {E : Type*} [MetricSpace E]

/-- A subset $N_x \subseteq X \setminus \{x\}$ of cardinality $k$ is a self-excluded
$k$-nearest-neighbor set of $x$ in $X$ if every point in $N_x$ is at least as close to $x$ as
every remaining point in $(X \setminus \{x\}) \setminus N_x$. -/
def IsKNearestNeighborSet (X : Finset E) (x : E) (k : ℕ) (N_x : Finset E) : Prop := by
  classical
  exact N_x ⊆ X.erase x ∧ N_x.card = k ∧ ∀ z ∈ N_x, ∀ w ∈ X.erase x \ N_x, dist x z ≤ dist x w

lemma isKNearestNeighborSet_def [DecidableEq E] (X : Finset E) (x : E) (k : ℕ)
    (N_x : Finset E) :
    IsKNearestNeighborSet X x k N_x =
      (N_x ⊆ X.erase x ∧ N_x.card = k ∧
        ∀ z ∈ N_x, ∀ w ∈ X.erase x \ N_x, dist x z ≤ dist x w) := by
  apply propext
  simp only [IsKNearestNeighborSet, Finset.subset_iff, Finset.mem_erase, Finset.mem_sdiff]

@[simp, grind =] lemma isKNearestNeighborSet_iff [DecidableEq E] {X : Finset E} {x : E} {k : ℕ}
    {N_x : Finset E} :
    IsKNearestNeighborSet X x k N_x ↔
      N_x ⊆ X.erase x ∧ N_x.card = k ∧
        ∀ z ∈ N_x, ∀ w ∈ X.erase x \ N_x, dist x z ≤ dist x w := by rw [isKNearestNeighborSet_def]

/-- Self-included variant: $N_x \subseteq X$ of cardinality $k$ is a self-included
$k$-nearest-neighbor set of $x$ in $X$ if every point in $N_x$ is at least as close to $x$ as
every point in $X \setminus N_x$. -/
def IsSelfKNearestNeighborSet (X : Finset E) (x : E) (k : ℕ) (N_x : Finset E) : Prop := by
  classical
  exact N_x ⊆ X ∧ N_x.card = k ∧ ∀ z ∈ N_x, ∀ w ∈ X \ N_x, dist x z ≤ dist x w

lemma isSelfKNearestNeighborSet_def [DecidableEq E] (X : Finset E) (x : E) (k : ℕ)
    (N_x : Finset E) :
    IsSelfKNearestNeighborSet X x k N_x =
      (N_x ⊆ X ∧ N_x.card = k ∧ ∀ z ∈ N_x, ∀ w ∈ X \ N_x, dist x z ≤ dist x w) := by
  apply propext
  simp only [IsSelfKNearestNeighborSet, Finset.subset_iff, Finset.mem_sdiff]

@[simp, grind =] lemma isSelfKNearestNeighborSet_iff [DecidableEq E] {X : Finset E} {x : E}
    {k : ℕ} {N_x : Finset E} :
    IsSelfKNearestNeighborSet X x k N_x ↔
      N_x ⊆ X ∧ N_x.card = k ∧ ∀ z ∈ N_x, ∀ w ∈ X \ N_x, dist x z ≤ dist x w := by
  rw [isSelfKNearestNeighborSet_def]

/-- **Equivalence between self-included and self-excluded $k$-nearest-neighbor sets**: for $x \in X$
and $k \ge 1$, $N_x$ is a self-included $k$NN set of $x$ in $X$ iff $x \in N_x$ and
$N_x \setminus \{x\}$ is a self-excluded $(k - 1)$NN set of $x$ in $X$. -/
theorem isSelfKNearestNeighborSet_iff_erase [DecidableEq E] {X : Finset E} {x : E} {k : ℕ}
    {N_x : Finset E} (hx : x ∈ X) (hk : 1 ≤ k) :
    IsSelfKNearestNeighborSet X x k N_x ↔
      x ∈ N_x ∧ IsKNearestNeighborSet X x (k - 1) (N_x.erase x) := by
  rw [isSelfKNearestNeighborSet_iff, isKNearestNeighborSet_iff]
  constructor
  · rintro ⟨hsub, hcard, hdist⟩
    have hxN : x ∈ N_x := by
      by_contra hxN
      obtain ⟨z, hz⟩ : N_x.Nonempty := Finset.card_pos.mp (by omega)
      have hle := hdist z hz x (Finset.mem_sdiff.mpr ⟨hx, hxN⟩)
      rw [dist_self] at hle
      exact hxN (dist_eq_zero.mp (le_antisymm hle dist_nonneg) ▸ hz)
    refine ⟨hxN, Finset.erase_subset_erase x hsub,
      by rw [Finset.card_erase_of_mem hxN, hcard], fun z hz w hw ↦ ?_⟩
    rcases Finset.mem_sdiff.mp hw with ⟨hw_er, hw_ner⟩
    rcases Finset.mem_erase.mp hw_er with ⟨hwx, hwX⟩
    exact hdist z (Finset.erase_subset x N_x hz) w
      (Finset.mem_sdiff.mpr ⟨hwX, fun hm ↦ hw_ner (Finset.mem_erase.mpr ⟨hwx, hm⟩)⟩)
  · rintro ⟨hxN, hsub, hcard, hdist⟩
    have hsubX : N_x ⊆ X := fun y hy ↦
      if hyx : y = x then hyx ▸ hx
      else Finset.erase_subset x X (hsub (Finset.mem_erase.mpr ⟨hyx, hy⟩))
    have hcard_eq : N_x.card = k := by
      have := Finset.one_le_card.mpr ⟨x, hxN⟩
      rw [Finset.card_erase_of_mem hxN] at hcard; omega
    refine ⟨hsubX, hcard_eq, fun z hz w hw ↦ ?_⟩
    rcases Finset.mem_sdiff.mp hw with ⟨hwX, hwN⟩
    by_cases hzx : z = x
    · subst hzx; rw [dist_self]; exact dist_nonneg
    · exact hdist z (Finset.mem_erase.mpr ⟨hzx, hz⟩) w
        (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun hEq ↦ hwN (hEq ▸ hxN), hwX⟩,
          fun hm ↦ hwN (Finset.erase_subset x N_x hm)⟩)

/-- **Canonical $k$-nearest-neighbor squared-distance cluster energy** of $x$ with respect to $X$:
$\mathcal{E}_{X, k}(x) = \inf \{\sum_{z \in S} \mathrm{dist}(x, z)^2 : S \subseteq X \setminus
\{x\},\; |S| = k\}$, which is independent of tie-breaking among equidistant neighbors. -/
def knnClusterEnergy (X : Finset E) (k : ℕ) (x : E) : ℝ := by
  classical
  exact sInf ((fun S : Finset E ↦ ∑ z ∈ S, dist x z ^ 2) ''
    {S : Finset E | S ⊆ X.erase x ∧ S.card = k})

lemma knnClusterEnergy_def [DecidableEq E] (X : Finset E) (k : ℕ) (x : E) :
    knnClusterEnergy X k x =
      sInf ((fun S : Finset E ↦ ∑ z ∈ S, dist x z ^ 2) ''
        {S : Finset E | S ⊆ X.erase x ∧ S.card = k}) := by
  unfold knnClusterEnergy
  have herase : @Finset.erase E (Classical.decEq E) X x = X.erase x := by ext y; simp
  rw [herase]

/-- **Existence of a $k$-nearest-neighbor set** whenever $k \le |X \setminus \{x\}|$. -/
theorem exists_isKNearestNeighborSet [DecidableEq E] {X : Finset E} {x : E} {k : ℕ}
    (hk : k ≤ (X.erase x).card) : ∃ N_x, IsKNearestNeighborSet X x k N_x := by
  induction k with
  | zero =>
    exact ⟨∅, isKNearestNeighborSet_iff.mpr ⟨Finset.empty_subset _, Finset.card_empty, by simp⟩⟩
  | succ k ih =>
    obtain ⟨S, hS⟩ := ih (Nat.le_of_succ_le hk)
    rw [isKNearestNeighborSet_iff] at hS
    rcases hS with ⟨hS_sub, hS_card, hS_dist⟩
    have hR_ne : (X.erase x \ S).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]; intro hemp
      have hcard_add := Finset.card_sdiff_add_card_inter (X.erase x) S
      rw [hemp, Finset.card_empty, Finset.inter_eq_right.mpr hS_sub, hS_card] at hcard_add; omega
    obtain ⟨z₀, hz₀, hz₀_min⟩ := Finset.exists_min_image (X.erase x \ S) (dist x) hR_ne
    rcases Finset.mem_sdiff.mp hz₀ with ⟨hz₀_er, hz₀_notS⟩
    refine ⟨insert z₀ S, isKNearestNeighborSet_iff.mpr ⟨Finset.insert_subset hz₀_er hS_sub,
      by rw [Finset.card_insert_of_notMem hz₀_notS, hS_card], fun z hz w hw ↦ ?_⟩⟩
    rcases Finset.mem_sdiff.mp hw with ⟨hw_er, hw_notIns⟩
    have hw_R : w ∈ X.erase x \ S :=
      Finset.mem_sdiff.mpr ⟨hw_er, fun hm ↦ hw_notIns (Finset.mem_insert_of_mem hm)⟩
    rcases Finset.mem_insert.mp hz with rfl | hzS
    · exact hz₀_min w hw_R
    · exact hS_dist z hzS w hw_R

/-- **Canonical tie-independence of $k$NN cluster energy**: every $k$-nearest-neighbor set $N_x$
of $x$ in $X$ achieves $\sum_{z \in N_x} \mathrm{dist}(x, z)^2 = \mathcal{E}_{X, k}(x)$. -/
theorem IsKNearestNeighborSet.sum_dist_sq_eq {X : Finset E} {x : E} {k : ℕ} {N_x : Finset E}
    (hN : IsKNearestNeighborSet X x k N_x) :
    ∑ z ∈ N_x, dist x z ^ 2 = knnClusterEnergy X k x := by
  classical
  rw [knnClusterEnergy_def]; rw [isKNearestNeighborSet_iff] at hN
  rcases hN with ⟨hN_sub, hN_card, hN_dist⟩
  symm
  refine IsLeast.csInf_eq ⟨⟨N_x, ⟨hN_sub, hN_card⟩, rfl⟩, ?_⟩
  rintro _ ⟨S, ⟨hS_sub, hS_card⟩, rfl⟩
  have hcard_diff : (N_x \ S).card = (S \ N_x).card := by
    have h1 := Finset.card_sdiff_add_card_inter N_x S
    have h2 := Finset.card_sdiff_add_card_inter S N_x
    rw [Finset.inter_comm] at h2; omega
  have hdiff_le : ∑ z ∈ N_x \ S, dist x z ^ 2 ≤ ∑ w ∈ S \ N_x, dist x w ^ 2 := by
    rcases (N_x \ S).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · obtain ⟨z₀, hz₀, hz₀_max⟩ := Finset.exists_max_image (N_x \ S) (fun z ↦ dist x z ^ 2) hne
      have hupper := Finset.sum_le_card_nsmul (N_x \ S) (fun z ↦ dist x z ^ 2) _ hz₀_max
      have hlower : (S \ N_x).card • (dist x z₀ ^ 2) ≤ ∑ w ∈ S \ N_x, dist x w ^ 2 :=
        Finset.card_nsmul_le_sum (S \ N_x) (fun w ↦ dist x w ^ 2) (dist x z₀ ^ 2) fun w hw ↦ by
          rcases Finset.mem_sdiff.mp hw with ⟨hwS, hwN⟩
          exact pow_le_pow_left₀ dist_nonneg (hN_dist z₀ (Finset.mem_sdiff.mp hz₀).1 w
            (Finset.mem_sdiff.mpr ⟨hS_sub hwS, hwN⟩)) 2
      exact hupper.trans (hcard_diff ▸ hlower)
  have hN_split : ∑ z ∈ N_x, dist x z ^ 2 =
      ∑ z ∈ N_x \ S, dist x z ^ 2 + ∑ z ∈ N_x ∩ S, dist x z ^ 2 := by
    conv_lhs => rw [← Finset.sdiff_union_inter N_x S]
    exact Finset.sum_union (Finset.disjoint_sdiff_inter N_x S)
  have hS_split : ∑ z ∈ S, dist x z ^ 2 =
      ∑ z ∈ S \ N_x, dist x z ^ 2 + ∑ z ∈ N_x ∩ S, dist x z ^ 2 := by
    conv_lhs => rw [← Finset.sdiff_union_inter S N_x]
    rw [Finset.sum_union (Finset.disjoint_sdiff_inter S N_x), Finset.inter_comm]
  linarith

/-- For $x \in X$ and $k \ge 1$, every self-included $k$-nearest-neighbor set $N_x$ achieves
$\sum_{z \in N_x} \mathrm{dist}(x, z)^2 = \sum_{z \in N_x \setminus \{x\}} \mathrm{dist}(x, z)^2 =
\mathcal{E}_{X, k - 1}(x)$. -/
theorem IsSelfKNearestNeighborSet.sum_dist_sq_eq [DecidableEq E] {X : Finset E} {x : E} {k : ℕ}
    {N_x : Finset E} (hx : x ∈ X) (hk : 1 ≤ k) (hN : IsSelfKNearestNeighborSet X x k N_x) :
    ∑ z ∈ N_x, dist x z ^ 2 = ∑ z ∈ N_x.erase x, dist x z ^ 2 ∧
      ∑ z ∈ N_x, dist x z ^ 2 = knnClusterEnergy X (k - 1) x := by
  rcases (isSelfKNearestNeighborSet_iff_erase hx hk).mp hN with ⟨hxN, hNer⟩
  have her : ∑ z ∈ N_x, dist x z ^ 2 = ∑ z ∈ N_x.erase x, dist x z ^ 2 := by
    rw [← Finset.add_sum_erase N_x (fun z ↦ dist x z ^ 2) hxN, dist_self]; simp
  exact ⟨her, her.trans hNer.sum_dist_sq_eq⟩

/-- Nonnegativity of `knnClusterEnergy X k x` whenever $k \le |X \setminus \{x\}|$. -/
theorem knnClusterEnergy_nonneg [DecidableEq E] {X : Finset E} {x : E} {k : ℕ}
    (hk : k ≤ (X.erase x).card) : 0 ≤ knnClusterEnergy X k x := by
  obtain ⟨N_x, hN⟩ := exists_isKNearestNeighborSet hk
  rw [← hN.sum_dist_sq_eq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Strict positivity of `knnClusterEnergy`** for $x \in X$, $k \ge 1$, and $k + 1 \le |X|$. -/
theorem knnClusterEnergy_pos {X : Finset E} {x : E} {k : ℕ} (hx : x ∈ X) (hk : 1 ≤ k)
    (hcard : k + 1 ≤ X.card) : 0 < knnClusterEnergy X k x := by
  classical
  have her_card : k ≤ (X.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨N_x, hN⟩ := exists_isKNearestNeighborSet her_card
  rw [← hN.sum_dist_sq_eq]; rw [isKNearestNeighborSet_iff] at hN
  rcases hN with ⟨hN_sub, hN_card, -⟩
  obtain ⟨z₀, hz₀⟩ : N_x.Nonempty := Finset.card_pos.mp (by omega)
  exact (sq_pos_of_pos (dist_pos.mpr (Finset.mem_erase.mp (hN_sub hz₀)).1.symm)).trans_le
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hz₀)

/-- Empirical minimum $k$NN cluster energy $m_{X, k} = \inf_{x \in X} \mathcal{E}_{X, k}(x)$. -/
def minKnnClusterEnergy (X : Finset E) (k : ℕ) : ℝ :=
  sInf (knnClusterEnergy X k '' (X : Set E))

lemma minKnnClusterEnergy_def (X : Finset E) (k : ℕ) :
    minKnnClusterEnergy X k = sInf (knnClusterEnergy X k '' (X : Set E)) := rfl

/-- Over a nonempty sample $X$, `minKnnClusterEnergy` equals `Finset.inf'`. -/
theorem minKnnClusterEnergy_eq_inf' {X : Finset E} (k : ℕ) (hX : X.Nonempty) :
    minKnnClusterEnergy X k = X.inf' hX (knnClusterEnergy X k) := by
  rw [minKnnClusterEnergy_def]
  obtain ⟨x₀, hx₀, hinf⟩ := Finset.exists_mem_eq_inf' hX (knnClusterEnergy X k)
  exact IsLeast.csInf_eq ⟨⟨x₀, hx₀, hinf.symm⟩,
    fun _ ⟨_, hx, hEq⟩ ↦ hEq ▸ Finset.inf'_le (knnClusterEnergy X k) hx⟩

/-- For every $x \in X$, `minKnnClusterEnergy X k ≤ knnClusterEnergy X k x`. -/
theorem minKnnClusterEnergy_le {X : Finset E} {x : E} (k : ℕ) (hx : x ∈ X) :
    minKnnClusterEnergy X k ≤ knnClusterEnergy X k x := by
  rw [minKnnClusterEnergy_eq_inf' k ⟨x, hx⟩]; exact Finset.inf'_le (knnClusterEnergy X k) hx

/-- Over any nonempty sample $X$, `minKnnClusterEnergy X k` is attained at some point $x \in X$. -/
theorem exists_mem_eq_minKnnClusterEnergy {X : Finset E} {k : ℕ} (hX : X.Nonempty) :
    ∃ x ∈ X, knnClusterEnergy X k x = minKnnClusterEnergy X k := by
  obtain ⟨x, hx, hinf⟩ := Finset.exists_mem_eq_inf' hX (knnClusterEnergy X k)
  exact ⟨x, hx, by rw [minKnnClusterEnergy_eq_inf' k hX, hinf]⟩

/-- **Strict positivity of `minKnnClusterEnergy`** for $k \ge 1$ and $k + 1 \le |X|$. -/
theorem minKnnClusterEnergy_pos {X : Finset E} {k : ℕ} (hk : 1 ≤ k) (hcard : k + 1 ≤ X.card) :
    0 < minKnnClusterEnergy X k := by
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx, hmin⟩ := exists_mem_eq_minKnnClusterEnergy (k := k) hX
  exact hmin ▸ knnClusterEnergy_pos hx hk hcard

/-- **Relative-minimum $k$NN sample filter**: retains all sample points $x \in X$ whose $k$NN
cluster energy is strictly smaller than $m_{X, k} / \gamma$. -/
def knnFilteredSet (X : Finset E) (k : ℕ) (γ : ℝ) : Finset E :=
  X.filter (fun x ↦ knnClusterEnergy X k x < minKnnClusterEnergy X k / γ)

lemma knnFilteredSet_def (X : Finset E) (k : ℕ) (γ : ℝ) :
    knnFilteredSet X k γ =
      X.filter (fun x ↦ knnClusterEnergy X k x < minKnnClusterEnergy X k / γ) := rfl

@[simp, grind =] lemma mem_knnFilteredSet_iff {X : Finset E} {k : ℕ} {γ : ℝ} {x : E} :
    x ∈ knnFilteredSet X k γ ↔
      x ∈ X ∧ knnClusterEnergy X k x < minKnnClusterEnergy X k / γ := Finset.mem_filter

/-- Every $k$NN-filtered subset is contained in the original sample $X$. -/
theorem knnFilteredSet_subset (X : Finset E) (k : ℕ) (γ : ℝ) : knnFilteredSet X k γ ⊆ X :=
  Finset.filter_subset _ X

/-- Cardinality of `knnFilteredSet X k γ` never exceeds `X.card`. -/
theorem card_knnFilteredSet_le (X : Finset E) (k : ℕ) (γ : ℝ) :
    (knnFilteredSet X k γ).card ≤ X.card := Finset.card_filter_le X _

/-- **Guaranteed nonemptiness of `knnFilteredSet`**: whenever $k \ge 1$, $k + 1 \le |X|$, and
$\gamma \in (0, 1)$, at least one minimum-energy cluster core point survives filtering. -/
theorem knnFilteredSet_nonempty {X : Finset E} {k : ℕ} {γ : ℝ} (hk : 1 ≤ k)
    (hcard : k + 1 ≤ X.card) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    (knnFilteredSet X k γ).Nonempty := by
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx, hmin⟩ := exists_mem_eq_minKnnClusterEnergy (k := k) hX
  have hm_pos : 0 < minKnnClusterEnergy X k := minKnnClusterEnergy_pos hk hcard
  refine ⟨x, mem_knnFilteredSet_iff.mpr ⟨hx, ?_⟩⟩
  rw [hmin, lt_div_iff₀ hγ.1]; exact mul_lt_of_lt_one_right hm_pos hγ.2

/-- **Threshold antitonicity of `knnFilteredSet`** for $k \ge 1$, $k + 1 \le |X|$, and
$0 < \gamma_1 \le \gamma_2$. -/
theorem knnFilteredSet_anti_threshold {X : Finset E} {k : ℕ} {γ₁ γ₂ : ℝ} (hk : 1 ≤ k)
    (hcard : k + 1 ≤ X.card) (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) :
    knnFilteredSet X k γ₂ ⊆ knnFilteredSet X k γ₁ := by
  have hm_nn : 0 ≤ minKnnClusterEnergy X k := (minKnnClusterEnergy_pos hk hcard).le
  intro x hx; rw [mem_knnFilteredSet_iff] at hx ⊢
  exact ⟨hx.1, hx.2.trans_le (div_le_div_of_nonneg_left hm_nn hγ₁ hγ)⟩

/-- Raising $\gamma_1 > 0$ to $\gamma_2 \ge \gamma_1$ decreases the $k$NN-filtered sample size. -/
theorem card_knnFilteredSet_anti_threshold {X : Finset E} {k : ℕ} {γ₁ γ₂ : ℝ} (hk : 1 ≤ k)
    (hcard : k + 1 ≤ X.card) (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) :
    (knnFilteredSet X k γ₂).card ≤ (knnFilteredSet X k γ₁).card :=
  Finset.card_le_card (knnFilteredSet_anti_threshold hk hcard hγ₁ hγ)

end KNearestNeighbor

/-! ### 4. Normed-space specialization and metric similarity equivariance -/

section NormedAndSimilarity

/-- Normed-space / Euclidean specialization of `IsKNearestNeighborSet.sum_dist_sq_eq`. -/
theorem IsKNearestNeighborSet.sum_norm_sub_sq_eq {F : Type*} [NormedAddCommGroup F]
    {X : Finset F} {x : F} {k : ℕ} {N_x : Finset F} (hN : IsKNearestNeighborSet X x k N_x) :
    ∑ z ∈ N_x, ‖x - z‖ ^ 2 = knnClusterEnergy X k x := by
  simpa only [dist_eq_norm] using hN.sum_dist_sq_eq

private lemma injective_of_dist_mul {E F : Type*} [MetricSpace E] [MetricSpace F]
    {f : E → F} {c : ℝ} (hc : 0 < c) (hf : ∀ x y, dist (f x) (f y) = c * dist x y) :
    Function.Injective f := fun x y hxy ↦ by
  have hd : c * dist x y = 0 := by rw [← hf x y, hxy, dist_self]
  exact dist_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hc.ne')

section Similarity
variable {E F : Type*} [MetricSpace E] [MetricSpace F] [DecidableEq F]

/-- **Scale equivariance of `knnClusterEnergy` under metric similarities** ($c > 0$). -/
theorem knnClusterEnergy_image_of_dist_mul {f : E → F} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) (X : Finset E) (k : ℕ) (x : E) :
    knnClusterEnergy (X.image f) k (f x) = c ^ 2 * knnClusterEnergy X k x := by
  classical
  have hinj : Function.Injective f := injective_of_dist_mul hc hf
  have herase : (X.image f).erase (f x) = (X.erase x).image f := by
    ext y; simp only [Finset.mem_erase, Finset.mem_image]
    exact ⟨fun ⟨hy, a, ha, hay⟩ ↦ ⟨a, ⟨fun hax ↦ hy (hay ▸ hax ▸ rfl), ha⟩, hay⟩,
      fun ⟨a, ⟨hax, ha⟩, hay⟩ ↦ ⟨fun hy ↦ hax (hinj (hay.trans hy)), a, ha, hay⟩⟩
  by_cases hk : k ≤ (X.erase x).card
  · obtain ⟨N_x, hN⟩ := exists_isKNearestNeighborSet hk
    have hN_orig := hN; rw [isKNearestNeighborSet_iff] at hN
    rcases hN with ⟨hN_sub, hN_card, hN_dist⟩
    have hNf : IsKNearestNeighborSet (X.image f) (f x) k (N_x.image f) := by
      rw [isKNearestNeighborSet_iff, herase]
      refine ⟨Finset.image_subset_image hN_sub,
        (Finset.card_image_of_injective N_x hinj).trans hN_card, fun z' hz' w' hw' ↦ ?_⟩
      rcases Finset.mem_image.mp hz' with ⟨z, hz, rfl⟩
      rcases Finset.mem_sdiff.mp hw' with ⟨hw_im, hw_notN⟩
      rcases Finset.mem_image.mp hw_im with ⟨w, hw_er, rfl⟩
      rw [hf x z, hf x w]
      exact mul_le_mul_of_nonneg_left (hN_dist z hz w
        (Finset.mem_sdiff.mpr ⟨hw_er, fun hm ↦ hw_notN (Finset.mem_image_of_mem f hm)⟩)) hc.le
    rw [← hNf.sum_dist_sq_eq, ← hN_orig.sum_dist_sq_eq, Finset.sum_image fun _ _ _ _ h ↦ hinj h,
      Finset.sum_congr rfl fun z _ ↦ by rw [hf x z, mul_pow], ← Finset.mul_sum]
  · rw [knnClusterEnergy_def, knnClusterEnergy_def, herase]
    have hemp₁ : {S : Finset E | S ⊆ X.erase x ∧ S.card = k} = ∅ := by
      ext S; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hsub hcard ↦ hk (hcard ▸ Finset.card_le_card hsub)
    have hemp₂ : {T : Finset F | T ⊆ (X.erase x).image f ∧ T.card = k} = ∅ := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hsub hcard
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj] at hle; exact hk (hcard ▸ hle)
    rw [hemp₁, hemp₂, Set.image_empty, Set.image_empty, Real.sInf_empty, mul_zero]

/-- **Scale equivariance of `minKnnClusterEnergy` under metric similarities** on nonempty $X$. -/
theorem minKnnClusterEnergy_image_of_dist_mul {f : E → F} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) {X : Finset E} (k : ℕ) (hX : X.Nonempty) :
    minKnnClusterEnergy (X.image f) k = c ^ 2 * minKnnClusterEnergy X k := by
  obtain ⟨x₀, hx₀, hmin⟩ := exists_mem_eq_minKnnClusterEnergy (k := k) hX
  rw [minKnnClusterEnergy_def]
  refine IsLeast.csInf_eq ⟨⟨f x₀, Finset.mem_coe.mpr (Finset.mem_image_of_mem f hx₀), ?_⟩, ?_⟩
  · rw [knnClusterEnergy_image_of_dist_mul hc hf X k x₀, hmin]
  · rintro _ ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨x, hx, rfl⟩
    rw [knnClusterEnergy_image_of_dist_mul hc hf X k x]
    exact mul_le_mul_of_nonneg_left (minKnnClusterEnergy_le k hx) (sq_nonneg c)

/-- **Metric similarity equivariance of `knnFilteredSet`** for $c > 0$ and $\gamma > 0$. -/
theorem knnFilteredSet_image_of_dist_mul {f : E → F} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) (X : Finset E) (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    knnFilteredSet (X.image f) k γ = (knnFilteredSet X k γ).image f := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [knnFilteredSet_def]
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  ext y; simp only [mem_knnFilteredSet_iff, Finset.mem_image]
  have hiff : ∀ x, knnClusterEnergy (X.image f) k (f x) < minKnnClusterEnergy (X.image f) k / γ ↔
      knnClusterEnergy X k x < minKnnClusterEnergy X k / γ := fun x ↦ by
    rw [lt_div_iff₀ hγ, lt_div_iff₀ hγ, knnClusterEnergy_image_of_dist_mul hc hf X k x,
      minKnnClusterEnergy_image_of_dist_mul hc hf k hX, mul_assoc]
    exact mul_lt_mul_iff_right₀ hc2
  exact ⟨fun ⟨⟨x, hx, hfx⟩, hlt⟩ ↦ ⟨x, ⟨hx, (hiff x).mp (hfx ▸ hlt)⟩, hfx⟩,
    fun ⟨x, ⟨hx, hlt⟩, hfx⟩ ↦ ⟨⟨x, hx, hfx⟩, hfx ▸ (hiff x).mpr hlt⟩⟩

/-- **Isometric equivariance of `knnFilteredSet`** for any metric isometry $f$ and $\gamma > 0$. -/
theorem knnFilteredSet_image_of_isometry {f : E → F} (hf : Isometry f) (X : Finset E) (k : ℕ)
    {γ : ℝ} (hγ : 0 < γ) :
    knnFilteredSet (X.image f) k γ = (knnFilteredSet X k γ).image f :=
  knnFilteredSet_image_of_dist_mul zero_lt_one (fun x y ↦ by rw [hf.dist_eq, one_mul]) X k hγ

end Similarity
end NormedAndSimilarity

/-! ### 5. Non-vacuous planar outlier-removal witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarOutlierWitnesses

private def planarAxisPt (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private lemma norm_planarAxisPt_sub (s t : ℝ) :
    ‖planarAxisPt s - planarAxisPt t‖ ^ 2 = (s - t) ^ 2 := by
  have he₀ : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  rw [planarAxisPt, planarAxisPt, ← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs]

private lemma dist_planarAxisPt_sq (s t : ℝ) :
    dist (planarAxisPt s) (planarAxisPt t) ^ 2 = (s - t) ^ 2 := by
  rw [dist_eq_norm, norm_planarAxisPt_sub]

private lemma planarAxisPt_ne {s t : ℝ} (hst : s ≠ t) : planarAxisPt s ≠ planarAxisPt t :=
  fun h ↦ hst <| sub_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    rw [← dist_planarAxisPt_sq, h, dist_self, zero_pow two_ne_zero]

private lemma exp_neg_le_inv_add_one {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 / (1 + t) := by
  rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp t])

private lemma subset_triple_eq_pair {α : Type*} [DecidableEq α] {S : Finset α} {p₀ p₁ p₂ : α}
    (hS : S ⊆ {p₀, p₁, p₂}) (h0 : p₀ ∈ S) (h1 : p₁ ∈ S) (h2 : p₂ ∉ S) : S = {p₀, p₁} := by
  ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hy3 := hS hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy3 ⊢
    rcases hy3 with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl; exact absurd hy h2]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption

private lemma isKNearestNeighborSet_singleton_of_le {E : Type*} [MetricSpace E]
    {X : Finset E} {x z₀ : E} (hz₀ : z₀ ∈ X) (hxz : z₀ ≠ x)
    (hle : ∀ w ∈ X, w ≠ x → w ≠ z₀ → dist x z₀ ^ 2 ≤ dist x w ^ 2) :
    IsKNearestNeighborSet X x 1 {z₀} := by
  classical
  rw [isKNearestNeighborSet_iff]
  refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hxz, hz₀⟩),
    Finset.card_singleton z₀, fun z hz w hw ↦ ?_⟩
  rcases Finset.mem_singleton.mp hz with rfl
  rcases Finset.mem_sdiff.mp hw with ⟨hw_er, hw_not⟩
  rcases Finset.mem_erase.mp hw_er with ⟨hwx, hwX⟩
  nlinarith [hle w hwX hwx (Finset.notMem_singleton.mp hw_not),
    dist_nonneg (x := x) (y := z), dist_nonneg (x := x) (y := w)]

private lemma card_planarTriple :
    ({planarAxisPt 0, planarAxisPt (1 / 2), planarAxisPt 4} :
      Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
  classical
  have hp01 : planarAxisPt 0 ≠ planarAxisPt (1 / 2) := planarAxisPt_ne (by norm_num)
  have hp02 : planarAxisPt 0 ≠ planarAxisPt 4 := planarAxisPt_ne (by norm_num)
  have hp12 : planarAxisPt (1 / 2) ≠ planarAxisPt 4 := planarAxisPt_ne (by norm_num)
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton,
    hp01, hp02, or_self, not_false_eq_true]), Finset.card_pair hp12]

private lemma multivariateKDE_planar_triple (s : ℝ) :
    multivariateKDE (stdGaussianDensityKernel 2) 1
      ({planarAxisPt 0, planarAxisPt (1 / 2), planarAxisPt 4} : Finset _) (planarAxisPt s) =
      (1 / (2 * Real.pi) ^ ((2 : ℝ) / 2) / 3) * (Real.exp (-s ^ 2 / 2) +
        Real.exp (-(s - 1 / 2) ^ 2 / 2) + Real.exp (-(s - 4) ^ 2 / 2)) := by
  classical
  have hp01 : planarAxisPt 0 ≠ planarAxisPt (1 / 2) := planarAxisPt_ne (by norm_num)
  have hp02 : planarAxisPt 0 ≠ planarAxisPt 4 := planarAxisPt_ne (by norm_num)
  have hp12 : planarAxisPt (1 / 2) ≠ planarAxisPt 4 := planarAxisPt_ne (by norm_num)
  rw [multivariateKDE_apply, card_planarTriple]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hp01, hp02, hp12,
    or_self, not_false_eq_true, Finset.sum_singleton, one_pow, div_one, one_mul, inv_one,
    one_smul, stdGaussianDensityKernel_apply, norm_planarAxisPt_sub, sub_zero, Nat.cast_ofNat]
  ring

/-- **Concrete planar KDE outlier-removal witness on `EuclideanSpace ℝ (Fin 2)`**: for
$X = \{(0, 0), (\frac{1}{2}, 0), (4, 0)\} \subseteq \mathbb{R}^2$ at $h = 1$ and $\gamma =
\frac{3}{4}$, `kdeFilteredSet (stdGaussianDensityKernel 2) 1 (3 / 4) X` retains $(0, 0)$ and
$(\frac{1}{2}, 0)$ and strictly excludes $(4, 0)$. -/
theorem exists_kdeFilteredSet_outlier_removal_fin2 :
    ∃ (X : Finset (EuclideanSpace ℝ (Fin 2))) (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)),
      p₀ ∈ X ∧ p₁ ∈ X ∧ p₂ ∈ X ∧ p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧ X.card = 3 ∧
      p₀ ∈ kdeFilteredSet (stdGaussianDensityKernel 2) 1 (3 / 4) X ∧
      p₁ ∈ kdeFilteredSet (stdGaussianDensityKernel 2) 1 (3 / 4) X ∧
      p₂ ∉ kdeFilteredSet (stdGaussianDensityKernel 2) 1 (3 / 4) X ∧
      (kdeFilteredSet (stdGaussianDensityKernel 2) 1 (3 / 4) X).card = 2 := by
  classical
  let p₀ := planarAxisPt 0; let p₁ := planarAxisPt (1 / 2); let p₂ := planarAxisPt 4
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁, p₂}
  let c : ℝ := 1 / (2 * Real.pi) ^ ((2 : ℝ) / 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hexp_18 : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8) := by linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]
  have hexp_8 : Real.exp (-8) ≤ 1 / 9 :=
    (exp_neg_le_inv_add_one (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by norm_num)
  have hexp_49 : Real.exp (-49 / 8) ≤ 8 / 57 := by
    simpa only [show -(49 / 8 : ℝ) = -49 / 8 by ring] using
      (exp_neg_le_inv_add_one (by norm_num : (0 : ℝ) ≤ 49 / 8)).trans_eq
        (by norm_num : (1 : ℝ) / (1 + 49 / 8) = 8 / 57)
  have hρ0_ge : (c / 3) * (15 / 8) ≤ multivariateKDE (stdGaussianDensityKernel 2) 1 X p₀ := by
    rw [show p₀ = planarAxisPt 0 from rfl, multivariateKDE_planar_triple 0,
      show (-(0 : ℝ) ^ 2 / 2) = 0 by norm_num, Real.exp_zero,
      show (-(0 - 1 / 2 : ℝ) ^ 2 / 2) = -1 / 8 by norm_num]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-(0 - 4 : ℝ) ^ 2 / 2)])
      (by positivity)
  have hρ0_le : multivariateKDE (stdGaussianDensityKernel 2) 1 X p₀ ≤ (c / 3) * (9 / 4) := by
    rw [show p₀ = planarAxisPt 0 from rfl, multivariateKDE_planar_triple 0,
      show (-(0 : ℝ) ^ 2 / 2) = 0 by norm_num, Real.exp_zero,
      show (-(0 - 4 : ℝ) ^ 2 / 2) = -8 by norm_num]
    have := Real.exp_le_one_iff.mpr (by norm_num : (-(0 - 1 / 2 : ℝ) ^ 2 / 2) ≤ 0)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hρ1_ge : (c / 3) * (15 / 8) ≤ multivariateKDE (stdGaussianDensityKernel 2) 1 X p₁ := by
    rw [show p₁ = planarAxisPt (1 / 2) from rfl, multivariateKDE_planar_triple (1 / 2),
      show (-(1 / 2 : ℝ) ^ 2 / 2) = -1 / 8 by norm_num,
      show (-(1 / 2 - 1 / 2 : ℝ) ^ 2 / 2) = 0 by norm_num, Real.exp_zero]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-(1 / 2 - 4 : ℝ) ^ 2 / 2)])
      (by positivity)
  have hρ1_le : multivariateKDE (stdGaussianDensityKernel 2) 1 X p₁ ≤ (c / 3) * (9 / 4) := by
    rw [show p₁ = planarAxisPt (1 / 2) from rfl, multivariateKDE_planar_triple (1 / 2),
      show (-(1 / 2 - 1 / 2 : ℝ) ^ 2 / 2) = 0 by norm_num, Real.exp_zero,
      show (-(1 / 2 - 4 : ℝ) ^ 2 / 2) = -49 / 8 by norm_num]
    have := Real.exp_le_one_iff.mpr (by norm_num : (-(1 / 2 : ℝ) ^ 2 / 2) ≤ 0)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hρ2_lt : multivariateKDE (stdGaussianDensityKernel 2) 1 X p₂ <
      (3 / 4 : ℝ) * ((c / 3) * (15 / 8)) := by
    rw [show p₂ = planarAxisPt 4 from rfl, multivariateKDE_planar_triple 4,
      show (-(4 : ℝ) ^ 2 / 2) = -8 by norm_num,
      show (-(4 - 1 / 2 : ℝ) ^ 2 / 2) = -49 / 8 by norm_num,
      show (-(4 - 4 : ℝ) ^ 2 / 2) = 0 by norm_num, Real.exp_zero]
    exact (mul_le_mul_of_nonneg_left (by linarith : Real.exp (-8) + Real.exp (-49 / 8) + 1 ≤
      214 / 171) (by positivity)).trans_lt
      ((mul_lt_mul_of_pos_left (by norm_num : (214 / 171 : ℝ) < (3 / 4) * (15 / 8))
        (by positivity)).trans_eq (by ring))
  have hM_ge := hρ0_ge.trans (le_maxSampleDensity _ (by simp [X] : p₀ ∈ X))
  have hM_le : maxSampleDensity (multivariateKDE (stdGaussianDensityKernel 2) 1 X) X ≤
      (c / 3) * (9 / 4) := by
    have hX_ne : X.Nonempty := ⟨p₀, by simp [X]⟩
    obtain ⟨y, hy, hmax⟩ := exists_mem_eq_maxSampleDensity _ hX_ne
    rw [← hmax]; simp only [X, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;>
      [exact hρ0_le; exact hρ1_le; exact hρ2_lt.le.trans (by nlinarith)]
  have hp0_in : p₀ ∈ kdeFilteredSet (stdGaussianDensityKernel 2) 1 (3 / 4) X :=
    mem_kdeFilteredSet_iff.mpr ⟨by simp [X], by nlinarith⟩
  have hp1_in : p₁ ∈ kdeFilteredSet (stdGaussianDensityKernel 2) 1 (3 / 4) X :=
    mem_kdeFilteredSet_iff.mpr ⟨by simp [X], by nlinarith⟩
  have hp2_out : p₂ ∉ kdeFilteredSet (stdGaussianDensityKernel 2) 1 (3 / 4) X := fun hm ↦ by
    linarith [(mem_kdeFilteredSet_iff.mp hm).2]
  refine ⟨X, p₀, p₁, p₂, by simp [X], by simp [X], by simp [X], planarAxisPt_ne (by norm_num),
    planarAxisPt_ne (by norm_num), planarAxisPt_ne (by norm_num), card_planarTriple,
    hp0_in, hp1_in, hp2_out, ?_⟩
  rw [subset_triple_eq_pair (kdeFilteredSet_subset _ _ _ X) hp0_in hp1_in hp2_out,
    Finset.card_pair (planarAxisPt_ne (by norm_num))]

/-- **Concrete planar $k$NN outlier-removal witness on `EuclideanSpace ℝ (Fin 2)`**: for
$X = \{(0, 0), (\frac{1}{2}, 0), (4, 0)\} \subseteq \mathbb{R}^2$ at $k = 1$ and $\gamma =
\frac{1}{2}$, `knnFilteredSet X 1 (1 / 2)` retains $(0, 0)$ and $(\frac{1}{2}, 0)$ (cluster energy
$\frac{1}{4}$) and strictly excludes $(4, 0)$ (cluster energy $\frac{49}{4}$). -/
theorem exists_knnFilteredSet_outlier_removal_fin2 :
    ∃ (X : Finset (EuclideanSpace ℝ (Fin 2))) (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)),
      p₀ ∈ X ∧ p₁ ∈ X ∧ p₂ ∈ X ∧ p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧ X.card = 3 ∧
      knnClusterEnergy X 1 p₀ = 1 / 4 ∧ knnClusterEnergy X 1 p₁ = 1 / 4 ∧
      knnClusterEnergy X 1 p₂ = 49 / 4 ∧ minKnnClusterEnergy X 1 = 1 / 4 ∧
      p₀ ∈ knnFilteredSet X 1 (1 / 2) ∧ p₁ ∈ knnFilteredSet X 1 (1 / 2) ∧
      p₂ ∉ knnFilteredSet X 1 (1 / 2) ∧ (knnFilteredSet X 1 (1 / 2)).card = 2 := by
  classical
  let p₀ := planarAxisPt 0; let p₁ := planarAxisPt (1 / 2); let p₂ := planarAxisPt 4
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁, p₂}
  have hd01 : dist p₀ p₁ ^ 2 = 1 / 4 := by rw [dist_planarAxisPt_sq]; norm_num
  have hd20 : dist p₂ p₀ ^ 2 = 16 := by rw [dist_planarAxisPt_sq]; norm_num
  have hd12 : dist p₁ p₂ ^ 2 = 49 / 4 := by rw [dist_planarAxisPt_sq]; norm_num
  have hE0 : knnClusterEnergy X 1 p₀ = 1 / 4 := by
    have hknn : IsKNearestNeighborSet X p₀ 1 {p₁} :=
      isKNearestNeighborSet_singleton_of_le (by simp [X]) (planarAxisPt_ne (by norm_num))
        fun w hw hw0 hw1 ↦ by
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;>
            [exact absurd rfl hw0; exact absurd rfl hw1; (rw [dist_comm p₀ p₂]; linarith)]
    rw [← hknn.sum_dist_sq_eq, Finset.sum_singleton, hd01]
  have hE1 : knnClusterEnergy X 1 p₁ = 1 / 4 := by
    have hknn : IsKNearestNeighborSet X p₁ 1 {p₀} :=
      isKNearestNeighborSet_singleton_of_le (by simp [X]) (planarAxisPt_ne (by norm_num))
        fun w hw hw1 hw0 ↦ by
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;>
            [exact absurd rfl hw0; exact absurd rfl hw1; (rw [dist_comm p₁ p₀]; linarith)]
    rw [← hknn.sum_dist_sq_eq, Finset.sum_singleton, dist_comm, hd01]
  have hE2 : knnClusterEnergy X 1 p₂ = 49 / 4 := by
    have hknn : IsKNearestNeighborSet X p₂ 1 {p₁} :=
      isKNearestNeighborSet_singleton_of_le (by simp [X]) (planarAxisPt_ne (by norm_num))
        fun w hw hw2 hw1 ↦ by
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;>
            [(rw [dist_comm p₂ p₁]; linarith); exact absurd rfl hw1; exact absurd rfl hw2]
    rw [← hknn.sum_dist_sq_eq, Finset.sum_singleton, dist_comm, hd12]
  have hmin : minKnnClusterEnergy X 1 = 1 / 4 := by
    refine le_antisymm ((minKnnClusterEnergy_le 1 (by simp [X] : p₀ ∈ X)).trans_eq hE0) ?_
    have hX_ne : X.Nonempty := ⟨p₀, by simp [X]⟩
    obtain ⟨y, hy, hymin⟩ := exists_mem_eq_minKnnClusterEnergy (k := 1) hX_ne
    rw [← hymin]; simp only [X, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> linarith
  have hp0_in : p₀ ∈ knnFilteredSet X 1 (1 / 2) :=
    mem_knnFilteredSet_iff.mpr ⟨by simp [X], by rw [hE0, hmin]; norm_num⟩
  have hp1_in : p₁ ∈ knnFilteredSet X 1 (1 / 2) :=
    mem_knnFilteredSet_iff.mpr ⟨by simp [X], by rw [hE1, hmin]; norm_num⟩
  have hp2_out : p₂ ∉ knnFilteredSet X 1 (1 / 2) := by
    rw [mem_knnFilteredSet_iff, hE2, hmin]; norm_num
  refine ⟨X, p₀, p₁, p₂, by simp [X], by simp [X], by simp [X], planarAxisPt_ne (by norm_num),
    planarAxisPt_ne (by norm_num), planarAxisPt_ne (by norm_num), card_planarTriple,
    hE0, hE1, hE2, hmin, hp0_in, hp1_in, hp2_out, ?_⟩
  rw [subset_triple_eq_pair (knnFilteredSet_subset X 1 (1 / 2)) hp0_in hp1_in hp2_out,
    Finset.card_pair (planarAxisPt_ne (by norm_num))]

end PlanarOutlierWitnesses
end ProbabilityTheory
end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Foundations for Quadratic Wasserstein Central Limit Theorems

Standard Lean axioms foundational infrastructure for multivariate and tensor-valued quadratic
Wasserstein
($W_2$) central limit theorems:

1. **Squared $2$-Wasserstein Kantorovich bridges and linear pushforwards**: primal Kantorovich
   identity `wassersteinEDist_two_sq_eq_transportCost`, single-coupling upper bound
   `wassersteinEDist_two_sq_le_lintegral`, continuous linear pushforward contraction
   `wassersteinEDist_two_sq_map_continuousLinearMap_le`, and exact invariance under linear
   isometric equivalences `wassersteinEDist_two_sq_map_linearIsometryEquiv`.
2. **Normalized independent sum laws**: `iidScaledSumLaw` ($S_k(\mu) = \mathrm{Law}(k^{-1/2}
   \sum_{i=1}^k Y_i)$), probability-measure preservation, boundary values $S_0(\mu) = \delta_0$
   and $S_1(\mu) = \mu$, functoriality under continuous linear maps, and exact Gaussian stability
   `iidScaledSumLaw_multivariateGaussian` and `iidScaledSumLaw_stdGaussian`.
3. **Fourth-moment matrices and isotropy criteria**: moment hierarchy ($L^4 \subseteq L^2
   \subseteq L^1$) from fourth-moment integrability, `fourthMomentMatrix`
   ($M_4(\mu)_{ij} = \int y_i y_j \|y\|_2^2\,\mathrm{d}\mu$), symmetry, Hilbert--Schmidt
   (Frobenius) norm identity and scalar fourth-moment upper bound
   `frobenius_norm_fourthMomentMatrix_le_integral_norm_pow_four`, inner-product isotropy criterion
   `covMatrix_eq_one_of_integral_zero_of_inner`, and non-Gaussianity of
   `TauCeti.Probability.rademacherMeasure`.
4. **Multinomial-weighted symmetric tensor powers and Wishart symmetric tensor laws**:
   `SymMultiIndex`, `SymEuclideanTensor`, `symEuclideanTensorPower` with exact inner-product and
   norm identities $\langle x^{\otimes d}, y^{\otimes d} \rangle = \langle x, y \rangle^d$ and
   $\|x^{\otimes d}\|_2 = \|x\|_2^d$, Gaussian $L^p$ integrability, `gaussianSymTensorLaw`,
   `gaussianSymTensorMean`, `centeredGaussianSymTensorLaw`, `wishartSymTensorLaw`,
   `gaussianSymTensorCovMatrix`, positive semidefiniteness, and the degree-$1$ exact Gaussian
   identification `symEuclideanTensorOneEquiv` and
   `wishartSymTensorLaw_one_eq_multivariateGaussian`.

## Main declarations

- `ProbabilityTheory.wassersteinEDist_two_sq_eq_transportCost`,
  `ProbabilityTheory.wassersteinEDist_two_sq_le_lintegral`,
  `ProbabilityTheory.wassersteinEDist_two_sq_map_continuousLinearMap_le`,
  `ProbabilityTheory.wassersteinEDist_map_linearIsometryEquiv`,
  `ProbabilityTheory.wassersteinEDist_two_sq_map_linearIsometryEquiv`.
- `ProbabilityTheory.iidScaledSumLaw`, `ProbabilityTheory.iidScaledSumLaw_zero`,
  `ProbabilityTheory.iidScaledSumLaw_one`,
  `ProbabilityTheory.iidScaledSumLaw_map_continuousLinearMap`,
  `ProbabilityTheory.iidScaledSumLaw_multivariateGaussian`,
  `ProbabilityTheory.iidScaledSumLaw_stdGaussian`,
  `ProbabilityTheory.rademacherMeasure_ne_gaussianReal`,
  `ProbabilityTheory.euclideanSpaceFinOneEquiv`.
- `ProbabilityTheory.memLp_id_four_of_integrable_norm_pow_four`,
  `ProbabilityTheory.memLp_id_two_of_integrable_norm_pow_four`,
  `ProbabilityTheory.integrable_id_of_integrable_norm_pow_four`,
  `ProbabilityTheory.fourthMomentMatrix`,
  `ProbabilityTheory.integrable_entry_fourthMomentMatrix`,
  `ProbabilityTheory.frobenius_norm_fourthMomentMatrix_eq_sqrt_sum`,
  `ProbabilityTheory.frobenius_norm_fourthMomentMatrix_le_integral_norm_pow_four`,
  `ProbabilityTheory.covMatrix_eq_one_of_integral_zero_of_inner`.
- `ProbabilityTheory.SymMultiIndex`, `ProbabilityTheory.SymEuclideanTensor`,
  `ProbabilityTheory.symEuclideanTensorPower`,
  `ProbabilityTheory.inner_symEuclideanTensorPower`,
  `ProbabilityTheory.norm_symEuclideanTensorPower`,
  `ProbabilityTheory.memLp_symEuclideanTensorPower_stdGaussian`,
  `ProbabilityTheory.gaussianSymTensorLaw`, `ProbabilityTheory.gaussianSymTensorMean`,
  `ProbabilityTheory.centeredGaussianSymTensorLaw`, `ProbabilityTheory.wishartSymTensorLaw`,
  `ProbabilityTheory.gaussianSymTensorCovMatrix`,
  `ProbabilityTheory.posSemidef_gaussianSymTensorCovMatrix`,
  `ProbabilityTheory.covMatrix_centeredGaussianSymTensorLaw`,
  `ProbabilityTheory.symEuclideanTensorOneEquiv`,
  `ProbabilityTheory.wishartSymTensorLaw_one_eq_multivariateGaussian`.
-/

public section

open MeasureTheory Complex
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

namespace ProbabilityTheory

/-! ### Squared quadratic Wasserstein Kantorovich bridges and linear pushforwards -/

section WassersteinBridge

private lemma edist_rpow_two_eq_ofReal_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    (z : E × E) :
    edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) := by
  rw [ENNReal.toReal_ofNat, edist_dist, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]

section NormedBridge

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E]

/-- On a separable normed space with Borel-compatible measurable opens, the square of the
$2$-Wasserstein extended distance equals the primal Kantorovich transport cost for the squared-norm
displacement $(x, y) \mapsto \|x - y\|^2$. -/
theorem wassersteinEDist_two_sq_eq_transportCost (μ ν : Measure E) :
    TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) =
      TauCeti.transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)) μ ν := by
  have h := TauCeti.wassersteinEDist_rpow_eq_transportCost (p := 2)
    (measurable_edist (α := E)) two_ne_zero ENNReal.ofNat_ne_top μ ν
  have hfun : (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) =
      fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) :=
    funext edist_rpow_two_eq_ofReal_norm_sub_sq
  rw [hfun, ENNReal.toReal_ofNat] at h
  exact h

/-- Every coupling $\pi$ of $\mu$ and $\nu$ on a separable normed space bounds the squared
$2$-Wasserstein distance from above by $\int \|x - y\|^2 \,\mathrm{d}\pi(x, y)$. -/
theorem wassersteinEDist_two_sq_le_lintegral {μ ν : Measure E} {π : Measure (E × E)}
    (hπ : TauCeti.IsCoupling π μ ν) :
    TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) ≤
      ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π := by
  have h := TauCeti.wassersteinEDist_rpow_le_lintegral (p := 2)
    (measurable_edist (α := E)) two_ne_zero ENNReal.ofNat_ne_top hπ
  have hfun : (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) =
      fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) :=
    funext edist_rpow_two_eq_ofReal_norm_sub_sq
  rw [hfun, ENNReal.toReal_ofNat] at h
  exact h

end NormedBridge

section LinearPushforward

/-- Pushing two probability measures forward along a continuous linear map $L \colon E \to F$
contracts their squared $2$-Wasserstein distance by at most $\|L\|_{\mathrm{op}}^2$. -/
theorem wassersteinEDist_two_sq_map_continuousLinearMap_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] (L : E →L[ℝ] F) (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 2 (μ.map L) (ν.map L) ^ (2 : ℝ) ≤
      ENNReal.ofReal (‖L‖ ^ 2) * TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := by
  have h1 := TauCeti.wassersteinEDist_map_le_mul (p := 2) (measurable_edist (α := F))
    L.continuous.measurable L.lipschitzWith μ ν
  have h2 := ENNReal.rpow_le_rpow h1 (zero_le_two : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two] at h2
  have hnorm : ((‖L‖₊ : ℝ≥0∞) ^ (2 : ℝ)) = ENNReal.ofReal (‖L‖ ^ 2) := by
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg L) zero_le_two, Real.rpow_two]
  rwa [hnorm] at h2

/-- Pushing two measures forward along a linear isometric equivalence preserves their
$p$-Wasserstein extended distance identically. -/
@[simp]
theorem wassersteinEDist_map_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (p : ℝ≥0∞) (μ ν : Measure E) :
    TauCeti.wassersteinEDist p (μ.map e) (ν.map e) = TauCeti.wassersteinEDist p μ ν :=
  TauCeti.wassersteinEDist_map_eq e.toHomeomorph.measurableEmbedding e.isometry μ ν

/-- Pushing two measures forward along a linear isometric equivalence preserves their squared
$2$-Wasserstein distance identically. -/
theorem wassersteinEDist_two_sq_map_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (μ ν : Measure E) :
    TauCeti.wassersteinEDist 2 (μ.map e) (ν.map e) ^ (2 : ℝ) =
      TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := by
  rw [wassersteinEDist_map_linearIsometryEquiv]

end LinearPushforward

end WassersteinBridge

/-! ### Normalized independent sum laws and Gaussian stability -/

section IidScaledSumLaw

section Defs

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]

/-- Law of the normalized independent sum $k^{-1/2} \sum_{i=0}^{k-1} Y_i$ for $Y_0, \dots, Y_{k-1}$
drawn independently from $\mu$. At $k = 0$, $0^{-1/2} = 0$ maps every tuple to $0$. -/
noncomputable def iidScaledSumLaw (μ : Measure E) (k : ℕ) : Measure E :=
  (Measure.pi fun _ : Fin k ↦ μ).map
    (fun x : Fin k → E ↦ (Real.sqrt (k : ℝ))⁻¹ • ∑ i : Fin k, x i)

theorem iidScaledSumLaw_def (μ : Measure E) (k : ℕ) :
    iidScaledSumLaw μ k =
      (Measure.pi fun _ : Fin k ↦ μ).map
        (fun x : Fin k → E ↦ (Real.sqrt (k : ℝ))⁻¹ • ∑ i : Fin k, x i) := by
  rfl

/-- If $\mu$ is a probability measure on a real module, then `iidScaledSumLaw μ k` is a probability
measure for every $k \in \mathbb{N}$. -/
instance instIsProbabilityMeasureIidScaledSumLaw (μ : Measure E) [IsProbabilityMeasure μ]
    (k : ℕ) : IsProbabilityMeasure (iidScaledSumLaw μ k) := by
  rw [iidScaledSumLaw]
  infer_instance

/-- At $k = 0$ samples, `iidScaledSumLaw μ 0` of a probability measure $\mu$ is the Dirac mass at
$0$. -/
@[simp, grind =]
theorem iidScaledSumLaw_zero (μ : Measure E) [IsProbabilityMeasure μ] :
    iidScaledSumLaw μ 0 = Measure.dirac 0 := by
  simp [iidScaledSumLaw]

/-- At $k = 1$ sample, `iidScaledSumLaw μ 1` of a probability measure $\mu$ equals $\mu$. -/
@[simp, grind =]
theorem iidScaledSumLaw_one (μ : Measure E) [IsProbabilityMeasure μ] :
    iidScaledSumLaw μ 1 = μ := by
  have hfun : (fun x : Fin 1 → E ↦ (Real.sqrt ((1 : ℕ) : ℝ))⁻¹ • ∑ i : Fin 1, x i) =
      Function.eval 0 := by
    ext x
    simp
  rw [iidScaledSumLaw, hfun]
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0).map_eq

end Defs

section NormedProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

private lemma measurable_iidScaledSum (k : ℕ) :
    Measurable (fun x : Fin k → E ↦ (Real.sqrt (k : ℝ))⁻¹ • ∑ i : Fin k, x i) := by
  fun_prop

/-- Continuous linear maps commute with `iidScaledSumLaw` for finite Borel measures on separable
normed spaces. -/
theorem iidScaledSumLaw_map_continuousLinearMap
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] (μ : Measure E) [IsFiniteMeasure μ] (k : ℕ) (L : E →L[ℝ] F) :
    (iidScaledSumLaw μ k).map L = iidScaledSumLaw (μ.map L) k := by
  have : IsFiniteMeasure (μ.map L) := Measure.isFiniteMeasure_map μ L
  rw [iidScaledSumLaw, iidScaledSumLaw,
    ← Measure.pi_map_pi (fun _ : Fin k ↦ L.continuous.measurable.aemeasurable),
    Measure.map_map L.continuous.measurable (measurable_iidScaledSum k),
    Measure.map_map (measurable_iidScaledSum k) (by fun_prop)]
  congr 1
  ext x
  simp [map_smul, map_sum]

/-- Linear isometric equivalences commute with `iidScaledSumLaw` for finite Borel measures on
separable normed spaces. -/
theorem iidScaledSumLaw_map_linearIsometryEquiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] (μ : Measure E) [IsFiniteMeasure μ] (k : ℕ) (e : E ≃ₗᵢ[ℝ] F) :
    (iidScaledSumLaw μ k).map e = iidScaledSumLaw (μ.map e) k :=
  iidScaledSumLaw_map_continuousLinearMap μ k e.toContinuousLinearEquiv.toContinuousLinearMap

end NormedProps

section GaussianStability

/-- For a positive-semidefinite covariance matrix $S$ and $k \ge 1$, the normalized $k$-sample sum
of $\mathcal{N}(m, S)$ has law $\mathcal{N}(\sqrt{k}\, m, S)$. -/
theorem iidScaledSumLaw_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {k : ℕ} (hk : 1 ≤ k) :
    iidScaledSumLaw (multivariateGaussian m S) k =
      multivariateGaussian (Real.sqrt (k : ℝ) • m) S := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrt_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  apply Measure.ext_of_charFun
  ext t
  rw [iidScaledSumLaw, charFun_apply,
    integral_map (measurable_iidScaledSum k).aemeasurable (by fun_prop)]
  have hinner (x : Fin k → EuclideanSpace ℝ ι) :
      cexp (↑⟪(Real.sqrt (k : ℝ))⁻¹ • ∑ j : Fin k, x j, t⟫ * I) =
        ∏ j : Fin k, cexp (↑⟪x j, (Real.sqrt (k : ℝ))⁻¹ • t⟫ * I) := by
    rw [real_inner_smul_left, sum_inner, ← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, Complex.ofReal_mul]
  simp_rw [hinner]
  rw [integral_fintype_prod_eq_prod
    (f := fun (_ : Fin k) (y : EuclideanSpace ℝ ι) ↦
      cexp (↑⟪y, (Real.sqrt (k : ℝ))⁻¹ • t⟫ * I))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← charFun_apply,
    charFun_multivariateGaussian hS]
  rw [← exp_natCast_mul]
  congr 1
  have hdot : (((Real.sqrt (k : ℝ))⁻¹ • t).ofLp ⬝ᵥ S *ᵥ ((Real.sqrt (k : ℝ))⁻¹ • t).ofLp) =
      ((Real.sqrt (k : ℝ))⁻¹ ^ 2) * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp) := by
    change ((Real.sqrt (k : ℝ))⁻¹ • t.ofLp) ⬝ᵥ S *ᵥ ((Real.sqrt (k : ℝ))⁻¹ • t.ofLp) = _
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hk_sq : (k : ℝ) * ((Real.sqrt (k : ℝ))⁻¹ ^ 2) = 1 := by
    rw [inv_pow, Real.sq_sqrt hk_pos.le, mul_inv_cancel₀ hk_pos.ne']
  have hk_lin : (k : ℝ) * (Real.sqrt (k : ℝ))⁻¹ = Real.sqrt (k : ℝ) := by
    calc
      (k : ℝ) * (Real.sqrt (k : ℝ))⁻¹
        = (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * (Real.sqrt (k : ℝ))⁻¹ := by
            rw [Real.mul_self_sqrt hk_pos.le]
      _ = Real.sqrt (k : ℝ) := mul_inv_cancel_right₀ hsqrt_ne (Real.sqrt (k : ℝ))
  rw [real_inner_smul_left, real_inner_smul_right, hdot]
  push_cast
  have hk_linC : (k : ℂ) * ((Real.sqrt (k : ℝ))⁻¹ : ℂ) = (Real.sqrt (k : ℝ) : ℂ) := by
    exact_mod_cast hk_lin
  have hk_sqC : (k : ℂ) * (((Real.sqrt (k : ℝ))⁻¹ : ℂ) ^ 2) = 1 := by
    exact_mod_cast hk_sq
  calc
    (k : ℂ) * (((Real.sqrt (k : ℝ))⁻¹ : ℂ) * ↑⟪t, m⟫ * I -
        (((Real.sqrt (k : ℝ))⁻¹ : ℂ) ^ 2 * ↑(t.ofLp ⬝ᵥ S *ᵥ t.ofLp)) / 2)
      = ((k : ℂ) * ((Real.sqrt (k : ℝ))⁻¹ : ℂ)) * ↑⟪t, m⟫ * I -
          ((k : ℂ) * (((Real.sqrt (k : ℝ))⁻¹ : ℂ) ^ 2)) * ↑(t.ofLp ⬝ᵥ S *ᵥ t.ofLp) / 2 := by ring
    _ = (Real.sqrt (k : ℝ) : ℂ) * ↑⟪t, m⟫ * I - ↑(t.ofLp ⬝ᵥ S *ᵥ t.ofLp) / 2 := by
        rw [hk_linC, hk_sqC, one_mul]

/-- Exact stability of the standard Gaussian measure on `EuclideanSpace ℝ ι` under normalized
$k$-sample summation for $k \ge 1$. -/
theorem iidScaledSumLaw_stdGaussian {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1 ≤ k) :
    iidScaledSumLaw (stdGaussian (EuclideanSpace ℝ ι)) k =
      stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  rw [← multivariateGaussian_zero_one,
    iidScaledSumLaw_multivariateGaussian 0 Matrix.PosSemidef.one hk, smul_zero,
    multivariateGaussian_zero_one]

/-- Exact stability of the standard Gaussian measure on any finite-dimensional real inner product
space under normalized $k$-sample summation for $k \ge 1$. -/
theorem iidScaledSumLaw_stdGaussian_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {k : ℕ} (hk : 1 ≤ k) :
    iidScaledSumLaw (stdGaussian H) k = stdGaussian H := by
  let e : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ H)) :=
    (stdOrthonormalBasis ℝ H).repr
  have hmap := iidScaledSumLaw_map_linearIsometryEquiv (stdGaussian H) k e
  rw [stdGaussian_map e, iidScaledSumLaw_stdGaussian hk, ← stdGaussian_map e] at hmap
  calc
    iidScaledSumLaw (stdGaussian H) k
      = ((iidScaledSumLaw (stdGaussian H) k).map e).map e.symm := by
          rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
          simp [Function.comp_def]
    _ = ((stdGaussian H).map e).map e.symm := by rw [hmap]
    _ = stdGaussian H := by
          rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
          simp [Function.comp_def]

end GaussianStability

end IidScaledSumLaw

/-! ### Canonical 1D Euclidean identification and symmetric Rademacher law -/

section Rademacher

/-- Canonical linear isometric equivalence between `ℝ` and `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def euclideanSpaceFinOneEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  invFun y := y.ofLp 0
  left_inv _ := rfl
  right_inv y := by
    ext i
    fin_cases i
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' r := by
    simp only [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rfl

@[simp, grind =]
theorem euclideanSpaceFinOneEquiv_apply (r : ℝ) (i : Fin 1) :
    (euclideanSpaceFinOneEquiv r).ofLp i = r := by
  rfl

@[simp, grind =]
theorem euclideanSpaceFinOneEquiv_symm_apply (y : EuclideanSpace ℝ (Fin 1)) :
    euclideanSpaceFinOneEquiv.symm y = y.ofLp 0 := by
  rfl

/-- Pushing `gaussianReal 0 1` forward along `euclideanSpaceFinOneEquiv` yields the standard
Gaussian measure on `EuclideanSpace ℝ (Fin 1)`. -/
@[simp]
theorem map_euclideanSpaceFinOneEquiv_gaussianReal :
    (gaussianReal 0 1).map euclideanSpaceFinOneEquiv =
      stdGaussian (EuclideanSpace ℝ (Fin 1)) := by
  have heval : (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (Function.eval 0) =
      gaussianReal 0 1 :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq
  rw [← heval, Measure.map_map euclideanSpaceFinOneEquiv.continuous.measurable (by fun_prop),
    ← map_pi_eq_stdGaussian (ι := Fin 1)]
  congr 1
  ext x i
  fin_cases i
  rfl

/-- Exact stability of `gaussianReal 0 1` under normalized $k$-sample summation for $k \ge 1$. -/
theorem iidScaledSumLaw_gaussianReal_zero_one {k : ℕ} (hk : 1 ≤ k) :
    iidScaledSumLaw (gaussianReal 0 1) k = gaussianReal 0 1 := by
  have hmap := iidScaledSumLaw_map_linearIsometryEquiv (gaussianReal 0 1) k
    euclideanSpaceFinOneEquiv
  rw [map_euclideanSpaceFinOneEquiv_gaussianReal, iidScaledSumLaw_stdGaussian hk,
    ← map_euclideanSpaceFinOneEquiv_gaussianReal] at hmap
  calc
    iidScaledSumLaw (gaussianReal 0 1) k
      = ((iidScaledSumLaw (gaussianReal 0 1) k).map euclideanSpaceFinOneEquiv).map
          euclideanSpaceFinOneEquiv.symm := by
          rw [Measure.map_map euclideanSpaceFinOneEquiv.symm.continuous.measurable
            euclideanSpaceFinOneEquiv.continuous.measurable]
          simp [Function.comp_def]
    _ = ((gaussianReal 0 1).map euclideanSpaceFinOneEquiv).map
          euclideanSpaceFinOneEquiv.symm := by rw [hmap]
    _ = gaussianReal 0 1 := by
          rw [Measure.map_map euclideanSpaceFinOneEquiv.symm.continuous.measurable
            euclideanSpaceFinOneEquiv.continuous.measurable]
          simp [Function.comp_def]

/-- `TauCeti.Probability.rademacherMeasure` is distinct from the standard Gaussian measure
`gaussianReal 0 1`. -/
theorem rademacherMeasure_ne_gaussianReal :
    TauCeti.Probability.rademacherMeasure ≠ gaussianReal 0 1 := by
  have h1 : TauCeti.Probability.rademacherMeasure {(1 : ℝ)} = 2⁻¹ := by
    simp [TauCeti.Probability.rademacherMeasure_singleton]
  have h2 : gaussianReal 0 1 {(1 : ℝ)} = 0 := by
    have : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal (by norm_num)
    exact measure_singleton (1 : ℝ)
  intro h
  rw [h, h2] at h1
  exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) h1.symm

end Rademacher

/-! ### Fourth-moment matrices, moment hierarchy, and inner-product isotropy -/

section FourthMomentMatrix

section MomentHierarchy

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E] {μ : Measure E}

/-- If $y \mapsto \|y\|^4$ is integrable against $\mu$, then the identity belongs to
$L^4(\mu; E)$. -/
theorem memLp_id_four_of_integrable_norm_pow_four (h : Integrable (fun y : E ↦ ‖y‖ ^ 4) μ) :
    MemLp id 4 μ := by
  have hrpow : MemLp (fun y : E ↦ ‖id y‖ ^ (4 : ℝ≥0∞).toReal) ((4 : ℝ≥0∞) / (4 : ℝ≥0∞)) μ := by
    have hdiv : (4 : ℝ≥0∞) / (4 : ℝ≥0∞) = 1 :=
      ENNReal.div_self (by norm_num) ENNReal.ofNat_ne_top
    rw [hdiv, ENNReal.toReal_ofNat, memLp_one_iff_integrable]
    simpa only [id_eq, Real.rpow_ofNat] using h
  exact (memLp_norm_rpow_iff (p := 4) (q := 4) (f := (id : E → E)) (μ := μ)
    aestronglyMeasurable_id (by norm_num) ENNReal.ofNat_ne_top).mp hrpow

/-- On a finite measure space, integrability of $y \mapsto \|y\|^4$ implies
$\mathrm{id} \in L^2(\mu; E)$. -/
theorem memLp_id_two_of_integrable_norm_pow_four [IsFiniteMeasure μ]
    (h : Integrable (fun y : E ↦ ‖y‖ ^ 4) μ) : MemLp id 2 μ :=
  (memLp_id_four_of_integrable_norm_pow_four h).mono_exponent (by norm_num)

/-- On a finite measure space, integrability of $y \mapsto \|y\|^4$ implies Bochner integrability
of the identity. -/
theorem integrable_id_of_integrable_norm_pow_four [IsFiniteMeasure μ]
    (h : Integrable (fun y : E ↦ ‖y‖ ^ 4) μ) : Integrable (fun y : E ↦ y) μ :=
  (memLp_id_four_of_integrable_norm_pow_four h).integrable (by norm_num)

/-- Every Gaussian Borel measure on a complete separable real normed space has integrable fourth
moment $y \mapsto \|y\|^4$. -/
theorem integrable_norm_pow_four_of_isGaussian [NormedSpace ℝ E] [CompleteSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] : Integrable (fun y : E ↦ ‖y‖ ^ 4) μ := by
  have h4 : MemLp id 4 μ := IsGaussian.memLp_id μ 4 (by norm_num)
  have h1 := (memLp_norm_rpow_iff (p := 4) (q := 4) (f := (id : E → E)) (μ := μ)
    aestronglyMeasurable_id (by norm_num) ENNReal.ofNat_ne_top).mpr h4
  have hdiv : (4 : ℝ≥0∞) / (4 : ℝ≥0∞) = 1 :=
    ENNReal.div_self (by norm_num) ENNReal.ofNat_ne_top
  rw [hdiv, ENNReal.toReal_ofNat, memLp_one_iff_integrable] at h1
  simpa only [id_eq, Real.rpow_ofNat] using h1

end MomentHierarchy

section MatrixAPI

variable {ι : Type*} [Fintype ι]

/-- Fourth-moment matrix $M_4(\mu) \in \mathbb{R}^{\iota \times \iota}$ of a measure $\mu$ on
`EuclideanSpace ℝ ι`, with entries $M_4(\mu)_{ij} = \int y_i y_j \|y\|_2^2 \,\mathrm{d}\mu(y)$. -/
noncomputable def fourthMomentMatrix (μ : Measure (EuclideanSpace ℝ ι)) : Matrix ι ι ℝ :=
  fun i j ↦ ∫ y, y.ofLp i * y.ofLp j * ‖y‖ ^ 2 ∂μ

theorem fourthMomentMatrix_def (μ : Measure (EuclideanSpace ℝ ι)) :
    fourthMomentMatrix μ = fun i j ↦ ∫ y, y.ofLp i * y.ofLp j * ‖y‖ ^ 2 ∂μ := by
  rfl

@[simp, grind =]
theorem fourthMomentMatrix_apply (μ : Measure (EuclideanSpace ℝ ι)) (i j : ι) :
    fourthMomentMatrix μ i j = ∫ y, y.ofLp i * y.ofLp j * ‖y‖ ^ 2 ∂μ := by
  rfl

/-- The fourth-moment matrix $M_4(\mu)$ is symmetric. -/
theorem isSymm_fourthMomentMatrix (μ : Measure (EuclideanSpace ℝ ι)) :
    (fourthMomentMatrix μ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, fourthMomentMatrix_apply]
  congr 1 with y
  ring

/-- Under `Matrix.Norms.Frobenius`, the norm of `fourthMomentMatrix μ` equals the square root of
the sum of squares of its entries. -/
theorem frobenius_norm_fourthMomentMatrix_eq_sqrt_sum (μ : Measure (EuclideanSpace ℝ ι)) :
    ‖fourthMomentMatrix μ‖ = Real.sqrt (∑ i : ι, ∑ j : ι, (fourthMomentMatrix μ i j) ^ 2) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- If $y \mapsto \|y\|_2^4$ is $\mu$-integrable, then every entry integrand
$y \mapsto y_i y_j \|y\|_2^2$ of `fourthMomentMatrix μ` is $\mu$-integrable. -/
theorem integrable_entry_fourthMomentMatrix {μ : Measure (EuclideanSpace ℝ ι)}
    (h4 : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 4) μ) (i j : ι) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ y.ofLp i * y.ofLp j * ‖y‖ ^ 2) μ := by
  have hm : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ ι ↦ y.ofLp i * y.ofLp j * ‖y‖ ^ 2) μ := by
    have hi : Continuous (fun y : EuclideanSpace ℝ ι ↦ y.ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have hj : Continuous (fun y : EuclideanSpace ℝ ι ↦ y.ofLp j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    exact ((hi.mul hj).mul (continuous_norm.pow 2)).aestronglyMeasurable
  refine h4.mono' hm (.of_forall fun y ↦ ?_)
  have hi : |y.ofLp i| ≤ ‖y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  have hj : |y.ofLp j| ≤ ‖y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y j
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖y‖)]
  calc
    |y.ofLp i| * |y.ofLp j| * ‖y‖ ^ 2
      ≤ ‖y‖ * ‖y‖ * ‖y‖ ^ 2 := by gcongr
    _ = ‖y‖ ^ 4 := by ring

/-- The Frobenius (Hilbert--Schmidt) norm of `fourthMomentMatrix μ` is bounded above by the scalar
fourth moment $\int \|y\|_2^4 \,\mathrm{d}\mu(y)$. -/
theorem frobenius_norm_fourthMomentMatrix_le_integral_norm_pow_four
    {μ : Measure (EuclideanSpace ℝ ι)}
    (h4 : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 4) μ) :
    ‖fourthMomentMatrix μ‖ ≤ ∫ y, ‖y‖ ^ 4 ∂μ := by
  rw [frobenius_norm_fourthMomentMatrix_eq_sqrt_sum]
  set M := fourthMomentMatrix μ
  set S := ∑ i : ι, ∑ j : ι, (M i j) ^ 2
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · rw [← hS0, Real.sqrt_zero]
    exact integral_nonneg fun y ↦ by positivity
  have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
  have hS_eq : S = ∫ y, ∑ i : ι, ∑ j : ι, M i j * (y.ofLp i * y.ofLp j * ‖y‖ ^ 2) ∂μ := by
    have hint : ∀ i j : ι,
        Integrable (fun y : EuclideanSpace ℝ ι ↦ M i j * (y.ofLp i * y.ofLp j * ‖y‖ ^ 2)) μ :=
      fun i j ↦ (integrable_entry_fourthMomentMatrix h4 i j).const_mul (M i j)
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, ← fourthMomentMatrix_apply, sq]
  have hpt : ∀ y : EuclideanSpace ℝ ι,
      (∑ i : ι, ∑ j : ι, M i j * (y.ofLp i * y.ofLp j * ‖y‖ ^ 2)) ≤
        Real.sqrt S * ‖y‖ ^ 4 := by
    intro y
    let A : EuclideanSpace ℝ (ι × ι) := WithLp.toLp 2 (fun p : ι × ι ↦ M p.1 p.2)
    let B : EuclideanSpace ℝ (ι × ι) := WithLp.toLp 2 (fun p : ι × ι ↦ y.ofLp p.1 * y.ofLp p.2)
    have hAB : ∑ i : ι, ∑ j : ι, M i j * (y.ofLp i * y.ofLp j) ≤ ‖A‖ * ‖B‖ := by
      have hcs := real_inner_le_norm A B
      have hinner : ⟪A, B⟫ = ∑ i : ι, ∑ j : ι, M i j * (y.ofLp i * y.ofLp j) := by
        rw [PiLp.inner_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [A, B, mul_comm]
      rwa [hinner] at hcs
    have hnormA : ‖A‖ = Real.sqrt S := by
      rw [PiLp.norm_eq_of_L2, Fintype.sum_prod_type]
      simp [A, S, Real.norm_eq_abs, sq_abs]
    have hnormB : ‖B‖ = ‖y‖ ^ 2 := by
      rw [PiLp.norm_eq_of_L2, Fintype.sum_prod_type]
      have hsum : (∑ x : ι, ∑ x_1 : ι, ‖y.ofLp x * y.ofLp x_1‖ ^ 2) = (‖y‖ ^ 2) ^ 2 := by
        simp_rw [Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, ← Finset.mul_sum, ← Finset.sum_mul,
          ← EuclideanSpace.real_norm_sq_eq]
        ring
      rw [hsum, Real.sqrt_sq (sq_nonneg ‖y‖)]
    rw [hnormA, hnormB] at hAB
    have hrew : (∑ i : ι, ∑ j : ι, M i j * (y.ofLp i * y.ofLp j * ‖y‖ ^ 2)) =
        (∑ i : ι, ∑ j : ι, M i j * (y.ofLp i * y.ofLp j)) * ‖y‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hrew]
    calc
      (∑ i : ι, ∑ j : ι, M i j * (y.ofLp i * y.ofLp j)) * ‖y‖ ^ 2
        ≤ (Real.sqrt S * ‖y‖ ^ 2) * ‖y‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hAB (sq_nonneg ‖y‖)
      _ = Real.sqrt S * ‖y‖ ^ 4 := by ring
  have hint_lhs : Integrable
      (fun y : EuclideanSpace ℝ ι ↦
        ∑ i : ι, ∑ j : ι, M i j * (y.ofLp i * y.ofLp j * ‖y‖ ^ 2)) μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_entry_fourthMomentMatrix h4 i j).const_mul (M i j)
  have hS_le : S ≤ Real.sqrt S * ∫ y, ‖y‖ ^ 4 ∂μ := by
    calc
      S = ∫ y, ∑ i : ι, ∑ j : ι, M i j * (y.ofLp i * y.ofLp j * ‖y‖ ^ 2) ∂μ := hS_eq
      _ ≤ ∫ y, Real.sqrt S * ‖y‖ ^ 4 ∂μ :=
          integral_mono hint_lhs (h4.const_mul (Real.sqrt S)) hpt
      _ = Real.sqrt S * ∫ y, ‖y‖ ^ 4 ∂μ := integral_const_mul (Real.sqrt S) _
  have hmul : Real.sqrt S * Real.sqrt S ≤ Real.sqrt S * ∫ y, ‖y‖ ^ 4 ∂μ := by
    rwa [Real.mul_self_sqrt hS_nonneg]
  exact le_of_mul_le_mul_left hmul hsqrt_pos

/-- If a centered probability measure $\mu$ on `EuclideanSpace ℝ ι` with finite second moment
satisfies $\int \langle u, y \rangle \langle v, y \rangle \,\mathrm{d}\mu(y) = \langle u, v \rangle$
for all $u, v$, then `TauCeti.covMatrix μ = 1`. -/
theorem covMatrix_eq_one_of_integral_zero_of_inner [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ)
    (h0 : ∫ y, y ∂μ = 0)
    (h_iso : ∀ u v : EuclideanSpace ℝ ι, ∫ y, ⟪u, y⟫ * ⟪v, y⟫ ∂μ = ⟪u, v⟫) :
    TauCeti.covMatrix μ = 1 := by
  have hcoord : ∀ i : ι, MemLp (fun y : EuclideanSpace ℝ ι ↦ y.ofLp i) 2 μ := fun i ↦ by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hμ2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hmean : ∀ i : ι, ∫ y, y.ofLp i ∂μ = 0 := fun i ↦ by
    have hev := eval_integral_piLp (q := 2) (fun j ↦ (hcoord j).integrable one_le_two) i
    rw [h0] at hev
    exact hev.symm
  ext i j
  rw [TauCeti.covMatrix_apply, covariance_eq_sub (hcoord i) (hcoord j), hmean i, hmean j, mul_zero,
    sub_zero]
  have h_eval := h_iso (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hin : ∀ (k : ι) (y : EuclideanSpace ℝ ι),
      ⟪EuclideanSpace.single k (1 : ℝ), y⟫ = y.ofLp k := by
    intro k y
    simp [EuclideanSpace.inner_single_left]
  simp_rw [hin] at h_eval
  change (∫ y, y.ofLp i * y.ofLp j ∂μ) = (1 : Matrix ι ι ℝ) i j
  rw [h_eval]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- The covariance matrix of `stdGaussian (EuclideanSpace ℝ ι)` is the identity matrix. -/
@[simp]
theorem covMatrix_stdGaussian [DecidableEq ι] :
    TauCeti.covMatrix (stdGaussian (EuclideanSpace ℝ ι)) = 1 := by
  rw [← multivariateGaussian_zero_one,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one]

end MatrixAPI

end FourthMomentMatrix

/-! ### Multinomial-weighted symmetric tensor powers and Wishart symmetric tensor laws -/

section WishartSymmetricTensor

/-- Multi-indices $\alpha \in \mathbb{N}^n$ of total degree $\sum_{r=0}^{n-1} \alpha_r = d$,
indexing the orthonormal basis of $\mathrm{Sym}_d(\mathbb{R}^n)$. -/
abbrev SymMultiIndex (n d : ℕ) : Type :=
  { I : Fin n → ℕ // I ∈ Finset.finAntidiagonal n d }

/-- Canonical Euclidean model $\mathrm{Sym}_d(\mathbb{R}^n) = \mathbb{R}^{\mathcal{I}_{n,d}}$ of
the $d$-th symmetric tensor power of $\mathbb{R}^n$. -/
abbrev SymEuclideanTensor (n d : ℕ) : Type :=
  EuclideanSpace ℝ (SymMultiIndex n d)

/-- Multinomial-weighted symmetric tensor power map $x \mapsto x^{\otimes d}$ from
`EuclideanSpace ℝ (Fin n)` into `SymEuclideanTensor n d`, with $\alpha$-coordinate
$\sqrt{\binom{d}{\alpha}} \prod_{r=0}^{n-1} x_r^{\alpha_r}$. -/
noncomputable def symEuclideanTensorPower (n d : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    SymEuclideanTensor n d :=
  WithLp.toLp 2 (fun I : SymMultiIndex n d ↦
    Real.sqrt (Nat.multinomial Finset.univ I.val : ℝ) * ∏ i : Fin n, (x.ofLp i) ^ I.val i)

theorem symEuclideanTensorPower_def (n d : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    symEuclideanTensorPower n d x =
      WithLp.toLp 2 (fun I : SymMultiIndex n d ↦
        Real.sqrt (Nat.multinomial Finset.univ I.val : ℝ) * ∏ i : Fin n, (x.ofLp i) ^ I.val i) := by
  rfl

@[simp, grind =]
theorem symEuclideanTensorPower_apply (n d : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (I : SymMultiIndex n d) :
    (symEuclideanTensorPower n d x).ofLp I =
      Real.sqrt (Nat.multinomial Finset.univ I.val : ℝ) * ∏ i : Fin n, (x.ofLp i) ^ I.val i := by
  rfl

/-- The symmetric tensor power map $x \mapsto x^{\otimes d}$ is continuous. -/
@[fun_prop]
theorem continuous_symEuclideanTensorPower (n d : ℕ) :
    Continuous (symEuclideanTensorPower n d) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun I ↦ ?_)
  fun_prop

/-- The symmetric tensor power map $x \mapsto x^{\otimes d}$ is Borel measurable. -/
@[fun_prop]
theorem measurable_symEuclideanTensorPower (n d : ℕ) :
    Measurable (symEuclideanTensorPower n d) :=
  (continuous_symEuclideanTensorPower n d).measurable

/-- Multinomial inner-product identity $\langle x^{\otimes d}, y^{\otimes d} \rangle =
\langle x, y \rangle^d$ on `SymEuclideanTensor n d`. -/
theorem inner_symEuclideanTensorPower (n d : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪symEuclideanTensorPower n d x, symEuclideanTensorPower n d y⟫ = ⟪x, y⟫ ^ d := by
  rw [PiLp.inner_apply]
  have hterm : ∀ I : SymMultiIndex n d,
      inner ℝ ((symEuclideanTensorPower n d x).ofLp I)
          ((symEuclideanTensorPower n d y).ofLp I) =
        (Nat.multinomial Finset.univ I.val : ℝ) *
          ∏ i : Fin n, (x.ofLp i * y.ofLp i) ^ I.val i := by
    intro I
    simp only [RCLike.inner_apply, conj_trivial, symEuclideanTensorPower_apply]
    have hsq : Real.sqrt (Nat.multinomial Finset.univ I.val : ℝ) *
        Real.sqrt (Nat.multinomial Finset.univ I.val : ℝ) =
        (Nat.multinomial Finset.univ I.val : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hprod : (∏ i : Fin n, (y.ofLp i) ^ I.val i) * (∏ i : Fin n, (x.ofLp i) ^ I.val i) =
        ∏ i : Fin n, (x.ofLp i * y.ofLp i) ^ I.val i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_comm, ← mul_pow]
    calc
      (Real.sqrt (Nat.multinomial Finset.univ I.val : ℝ) * ∏ i : Fin n, (y.ofLp i) ^ I.val i) *
          (Real.sqrt (Nat.multinomial Finset.univ I.val : ℝ) * ∏ i : Fin n, (x.ofLp i) ^ I.val i)
        = (Real.sqrt (Nat.multinomial Finset.univ I.val : ℝ) *
            Real.sqrt (Nat.multinomial Finset.univ I.val : ℝ)) *
          ((∏ i : Fin n, (y.ofLp i) ^ I.val i) * (∏ i : Fin n, (x.ofLp i) ^ I.val i)) := by ring
      _ = (Nat.multinomial Finset.univ I.val : ℝ) *
            ∏ i : Fin n, (x.ofLp i * y.ofLp i) ^ I.val i := by rw [hsq, hprod]
  simp_rw [hterm]
  have hcoe := Finset.sum_coe_sort (Finset.finAntidiagonal n d)
    (fun k : Fin n → ℕ ↦
      (Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin n, (x.ofLp i * y.ofLp i) ^ k i)
  rw [hcoe]
  have hfin : Finset.finAntidiagonal n d = Finset.piAntidiag (Finset.univ : Finset (Fin n)) d := by
    ext k
    simp [Finset.mem_finAntidiagonal, Finset.mem_piAntidiag]
  rw [hfin, ← Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i : Fin n ↦ x.ofLp i * y.ofLp i) d]
  congr 1
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Norm identity $\|x^{\otimes d}\|_2 = \|x\|_2^d$ for the symmetric tensor power map. -/
@[simp]
theorem norm_symEuclideanTensorPower (n d : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖symEuclideanTensorPower n d x‖ = ‖x‖ ^ d := by
  have hsq : ‖symEuclideanTensorPower n d x‖ ^ 2 = (‖x‖ ^ d) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_symEuclideanTensorPower, real_inner_self_eq_norm_sq,
      ← pow_mul, mul_comm, pow_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) d)).mp hsq

/-- Under `stdGaussian (EuclideanSpace ℝ (Fin n))`, the symmetric tensor power map belongs to $L^p$
for every finite exponent $p \ne \infty$. -/
theorem memLp_symEuclideanTensorPower_stdGaussian (n d : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (symEuclideanTensorPower n d) p (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hm : AEStronglyMeasurable (symEuclideanTensorPower n d) μ :=
    (measurable_symEuclideanTensorPower n d).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff.mpr ⟨hm, measure_lt_top μ _⟩
  rcases eq_or_ne d 0 with rfl | hd0
  · refine MemLp.of_bound hm 1 (.of_forall fun x ↦ ?_)
    simp [norm_symEuclideanTensorPower]
  · have hq0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    have hq_top : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
    have hpd_ne_top : p * (d : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top hp hq_top
    have hid : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (p * (d : ℝ≥0∞)) μ :=
      IsGaussian.memLp_id μ (p * (d : ℝ≥0∞)) hpd_ne_top
    have hrpow := (memLp_norm_rpow_iff (p := p * (d : ℝ≥0∞)) (q := (d : ℝ≥0∞))
      (f := (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) (μ := μ)
      aestronglyMeasurable_id hq0 hq_top).mpr hid
    have hdiv : p * (d : ℝ≥0∞) / (d : ℝ≥0∞) = p := ENNReal.mul_div_cancel_right hq0 hq_top
    rw [hdiv, ENNReal.toReal_natCast] at hrpow
    have hnorm : MemLp (fun x ↦ ‖symEuclideanTensorPower n d x‖) p μ := by
      simpa only [id_eq, norm_symEuclideanTensorPower, Real.rpow_natCast] using hrpow
    exact (memLp_norm_iff hm).mp hnorm

/-- Uncentered Gaussian symmetric tensor law $\gamma_{n,d} = \mathrm{Law}(w^{\otimes d})$ on
`SymEuclideanTensor n d` for $w \sim \mathcal{N}(0, I_n)$. -/
noncomputable def gaussianSymTensorLaw (n d : ℕ) : Measure (SymEuclideanTensor n d) :=
  (stdGaussian (EuclideanSpace ℝ (Fin n))).map (symEuclideanTensorPower n d)

theorem gaussianSymTensorLaw_def (n d : ℕ) :
    gaussianSymTensorLaw n d =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map (symEuclideanTensorPower n d) := by
  rfl

/-- `gaussianSymTensorLaw n d` is a Borel probability measure. -/
instance instIsProbabilityMeasureGaussianSymTensorLaw (n d : ℕ) :
    IsProbabilityMeasure (gaussianSymTensorLaw n d) := by
  rw [gaussianSymTensorLaw]
  infer_instance

/-- `gaussianSymTensorLaw n d` has finite moments of every finite order $p \ne \infty$. -/
theorem memLp_id_gaussianSymTensorLaw (n d : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp id p (gaussianSymTensorLaw n d) := by
  rw [gaussianSymTensorLaw, memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_symEuclideanTensorPower n d).aemeasurable]
  exact memLp_symEuclideanTensorPower_stdGaussian n d hp

/-- Mean vector $m_{n,d} = \mathbb{E}[w^{\otimes d}]$ of `gaussianSymTensorLaw n d`. -/
noncomputable def gaussianSymTensorMean (n d : ℕ) : SymEuclideanTensor n d :=
  ∫ z, z ∂gaussianSymTensorLaw n d

theorem gaussianSymTensorMean_def (n d : ℕ) :
    gaussianSymTensorMean n d = ∫ z, z ∂gaussianSymTensorLaw n d := by
  rfl

/-- Expectation representation $m_{n,d} = \int x^{\otimes d} \,\mathrm{d}\mathcal{N}(0, I_n)(x)$. -/
theorem gaussianSymTensorMean_eq_integral (n d : ℕ) :
    gaussianSymTensorMean n d =
      ∫ x, symEuclideanTensorPower n d x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [gaussianSymTensorMean, gaussianSymTensorLaw,
    integral_map (f := fun z : SymEuclideanTensor n d ↦ z)
      (measurable_symEuclideanTensorPower n d).aemeasurable aestronglyMeasurable_id]

/-- Centered single-sample Gaussian symmetric tensor law
$\tilde{\gamma}_{n,d} = \mathrm{Law}(w^{\otimes d} - \mathbb{E}[w^{\otimes d}])$. -/
noncomputable def centeredGaussianSymTensorLaw (n d : ℕ) : Measure (SymEuclideanTensor n d) :=
  (gaussianSymTensorLaw n d).map (fun z ↦ z - gaussianSymTensorMean n d)

theorem centeredGaussianSymTensorLaw_def (n d : ℕ) :
    centeredGaussianSymTensorLaw n d =
      (gaussianSymTensorLaw n d).map (fun z ↦ z - gaussianSymTensorMean n d) := by
  rfl

/-- `centeredGaussianSymTensorLaw n d` is a Borel probability measure. -/
instance instIsProbabilityMeasureCenteredGaussianSymTensorLaw (n d : ℕ) :
    IsProbabilityMeasure (centeredGaussianSymTensorLaw n d) := by
  rw [centeredGaussianSymTensorLaw]
  infer_instance

/-- `centeredGaussianSymTensorLaw n d` has finite moments of every finite order $p \ne \infty$. -/
theorem memLp_id_centeredGaussianSymTensorLaw (n d : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp id p (centeredGaussianSymTensorLaw n d) := by
  have hm : Measurable (fun z : SymEuclideanTensor n d ↦ z - gaussianSymTensorMean n d) :=
    measurable_id.sub measurable_const
  rw [centeredGaussianSymTensorLaw, memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable]
  exact (memLp_id_gaussianSymTensorLaw n d hp).sub (memLp_const _)

/-- `centeredGaussianSymTensorLaw n d` has zero mean. -/
@[simp]
theorem integral_id_centeredGaussianSymTensorLaw (n d : ℕ) :
    ∫ z, z ∂centeredGaussianSymTensorLaw n d = 0 := by
  have hint : Integrable (fun z : SymEuclideanTensor n d ↦ z) (gaussianSymTensorLaw n d) :=
    (memLp_id_gaussianSymTensorLaw n d ENNReal.one_ne_top).integrable le_rfl
  have hm : Measurable (fun z : SymEuclideanTensor n d ↦ z - gaussianSymTensorMean n d) :=
    measurable_id.sub measurable_const
  rw [centeredGaussianSymTensorLaw,
    integral_map hm.aemeasurable (f := fun z : SymEuclideanTensor n d ↦ z) aestronglyMeasurable_id,
    integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul,
    ← gaussianSymTensorMean_def, sub_self]

/-- Centered $k$-sample Gaussian Wishart symmetric tensor law
$W_{n,d,k} = S_k(\tilde{\gamma}_{n,d}) = \mathrm{Law}(k^{-1/2} \sum_{i=1}^k (w_i^{\otimes d} -
\mathbb{E}[w_i^{\otimes d}]))$. -/
noncomputable def wishartSymTensorLaw (n d k : ℕ) : Measure (SymEuclideanTensor n d) :=
  iidScaledSumLaw (centeredGaussianSymTensorLaw n d) k

theorem wishartSymTensorLaw_def (n d k : ℕ) :
    wishartSymTensorLaw n d k = iidScaledSumLaw (centeredGaussianSymTensorLaw n d) k := by
  rfl

/-- `wishartSymTensorLaw n d k` is a Borel probability measure. -/
instance instIsProbabilityMeasureWishartSymTensorLaw (n d k : ℕ) :
    IsProbabilityMeasure (wishartSymTensorLaw n d k) := by
  rw [wishartSymTensorLaw]
  infer_instance

/-- At $k = 0$ samples, `wishartSymTensorLaw n d 0` is the Dirac mass at $0$. -/
@[simp, grind =]
theorem wishartSymTensorLaw_zero (n d : ℕ) :
    wishartSymTensorLaw n d 0 = Measure.dirac 0 :=
  iidScaledSumLaw_zero (centeredGaussianSymTensorLaw n d)

/-- Single-sample covariance matrix $\Sigma_{n,d} = \mathrm{Cov}(\gamma_{n,d})$ on
`SymEuclideanTensor n d`. -/
noncomputable def gaussianSymTensorCovMatrix (n d : ℕ) :
    Matrix (SymMultiIndex n d) (SymMultiIndex n d) ℝ :=
  TauCeti.covMatrix (gaussianSymTensorLaw n d)

theorem gaussianSymTensorCovMatrix_def (n d : ℕ) :
    gaussianSymTensorCovMatrix n d = TauCeti.covMatrix (gaussianSymTensorLaw n d) := by
  rfl

/-- The covariance matrix $\Sigma_{n,d}$ is symmetric positive semidefinite for all $n, d \in
\mathbb{N}$. -/
theorem posSemidef_gaussianSymTensorCovMatrix (n d : ℕ) :
    (gaussianSymTensorCovMatrix n d).PosSemidef :=
  TauCeti.posSemidef_covMatrix (gaussianSymTensorLaw n d)
    (memLp_id_gaussianSymTensorLaw n d (p := 2) ENNReal.ofNat_ne_top)

/-- Centering preserves the symmetric tensor covariance matrix:
$\mathrm{Cov}(\tilde{\gamma}_{n,d}) = \Sigma_{n,d}$. -/
@[simp]
theorem covMatrix_centeredGaussianSymTensorLaw (n d : ℕ) :
    TauCeti.covMatrix (centeredGaussianSymTensorLaw n d) = gaussianSymTensorCovMatrix n d := by
  have h2 := memLp_id_gaussianSymTensorLaw n d (p := 2) ENNReal.ofNat_ne_top
  have hcoord : ∀ I : SymMultiIndex n d,
      Integrable (fun z : SymEuclideanTensor n d ↦ z.ofLp I) (gaussianSymTensorLaw n d) :=
    fun I ↦ by
      have hm : MemLp (fun z : SymEuclideanTensor n d ↦ z.ofLp I) 2 (gaussianSymTensorLaw n d) := by
        simpa only [id_eq, EuclideanSpace.coe_proj] using
          h2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj I)
      exact hm.integrable one_le_two
  have hsub : Measurable (fun z : SymEuclideanTensor n d ↦ z - gaussianSymTensorMean n d) :=
    measurable_id.sub measurable_const
  ext I J
  have hmI : AEStronglyMeasurable (fun z : SymEuclideanTensor n d ↦ z.ofLp I)
      ((gaussianSymTensorLaw n d).map (fun z ↦ z - gaussianSymTensorMean n d)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) I).continuous.measurable).aestronglyMeasurable
  have hmJ : AEStronglyMeasurable (fun z : SymEuclideanTensor n d ↦ z.ofLp J)
      ((gaussianSymTensorLaw n d).map (fun z ↦ z - gaussianSymTensorMean n d)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) J).continuous.measurable).aestronglyMeasurable
  rw [TauCeti.covMatrix_apply, gaussianSymTensorCovMatrix, TauCeti.covMatrix_apply,
    centeredGaussianSymTensorLaw, covariance_map hmI hmJ hsub.aemeasurable]
  change cov[fun z : SymEuclideanTensor n d ↦ z.ofLp I + -(gaussianSymTensorMean n d).ofLp I,
    fun z : SymEuclideanTensor n d ↦ z.ofLp J + -(gaussianSymTensorMean n d).ofLp J;
    gaussianSymTensorLaw n d] = _
  rw [covariance_add_const_left (hcoord I), covariance_add_const_right (hcoord J)]

/-! #### Degree-1 exact Gaussian identification -/

private lemma exists_unique_fin_of_mem_finAntidiagonal_one {n : ℕ} {I : Fin n → ℕ}
    (hI : I ∈ Finset.finAntidiagonal n 1) :
    ∃ j : Fin n, I = Pi.single j 1 := by
  rw [Finset.mem_finAntidiagonal] at hI
  have hex : ∃ j : Fin n, I j ≠ 0 := by
    by_contra! hall
    simp [hall] at hI
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, funext fun i ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    have hle : I i ≤ ∑ k : Fin n, I k :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [hI] at hle
    simp only [Pi.single_eq_same]
    omega
  · simp only [Pi.single_eq_of_ne hij]
    have hpair : I i + I j ≤ ∑ k : Fin n, I k := by
      rw [← Finset.sum_pair hij]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [hI] at hpair
    omega

/-- Canonical equivalence `Fin n ≃ SymMultiIndex n 1` sending `j` to the indicator multi-index
`Pi.single j 1`. -/
noncomputable def symMultiIndexOneEquiv (n : ℕ) : Fin n ≃ SymMultiIndex n 1 where
  toFun j := ⟨Pi.single j 1, by simp [Finset.mem_finAntidiagonal]⟩
  invFun I := Classical.choose (exists_unique_fin_of_mem_finAntidiagonal_one I.property)
  left_inv j := by
    set I : SymMultiIndex n 1 := ⟨Pi.single j 1, by simp [Finset.mem_finAntidiagonal]⟩
    have hspec : I.val = Pi.single
        (Classical.choose (exists_unique_fin_of_mem_finAntidiagonal_one I.property)) 1 :=
      Classical.choose_spec (exists_unique_fin_of_mem_finAntidiagonal_one I.property)
    by_contra hne
    have heval := congr_fun hspec j
    simp [I, Pi.single_eq_of_ne (Ne.symm hne)] at heval
  right_inv I := Subtype.ext
    (Classical.choose_spec (exists_unique_fin_of_mem_finAntidiagonal_one I.property)).symm

theorem symMultiIndexOneEquiv_apply_coe (n : ℕ) (j : Fin n) :
    (symMultiIndexOneEquiv n j).val = Pi.single j 1 := by
  rfl

private lemma symEuclideanTensorPower_one_apply_single (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    (symEuclideanTensorPower n 1 x).ofLp (symMultiIndexOneEquiv n j) = x.ofLp j := by
  rw [symEuclideanTensorPower_apply, symMultiIndexOneEquiv_apply_coe,
    Nat.multinomial_single Finset.univ j 1, Nat.cast_one, Real.sqrt_one, one_mul]
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- At degree $d = 1$, `symEuclideanTensorPower n 1` is a linear isometric equivalence between
`EuclideanSpace ℝ (Fin n)` and `SymEuclideanTensor n 1`. -/
noncomputable def symEuclideanTensorOneEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] SymEuclideanTensor n 1 where
  toFun := symEuclideanTensorPower n 1
  invFun z := WithLp.toLp 2 (fun j : Fin n ↦ z.ofLp (symMultiIndexOneEquiv n j))
  left_inv x := by
    ext j
    exact symEuclideanTensorPower_one_apply_single n x j
  right_inv z := by
    ext I
    obtain ⟨j, rfl⟩ := (symMultiIndexOneEquiv n).surjective I
    exact symEuclideanTensorPower_one_apply_single n _ j
  map_add' x y := by
    ext I
    obtain ⟨j, rfl⟩ := (symMultiIndexOneEquiv n).surjective I
    rw [PiLp.add_apply, symEuclideanTensorPower_one_apply_single,
      symEuclideanTensorPower_one_apply_single, symEuclideanTensorPower_one_apply_single,
      PiLp.add_apply]
  map_smul' c x := by
    ext I
    obtain ⟨j, rfl⟩ := (symMultiIndexOneEquiv n).surjective I
    rw [PiLp.smul_apply, symEuclideanTensorPower_one_apply_single,
      symEuclideanTensorPower_one_apply_single, RingHom.id_apply, PiLp.smul_apply]
  norm_map' x := by simp [norm_symEuclideanTensorPower]

@[simp, grind =]
theorem symEuclideanTensorOneEquiv_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    symEuclideanTensorOneEquiv n x = symEuclideanTensorPower n 1 x := by
  rfl

@[simp, grind =]
theorem symEuclideanTensorOneEquiv_symm_apply (n : ℕ) (z : SymEuclideanTensor n 1) (j : Fin n) :
    (symEuclideanTensorOneEquiv n).symm z j = z.ofLp (symMultiIndexOneEquiv n j) := by
  rfl

/-- At degree $d = 1$, `gaussianSymTensorLaw n 1` coincides with the standard Gaussian measure on
`SymEuclideanTensor n 1`. -/
@[simp]
theorem gaussianSymTensorLaw_one (n : ℕ) :
    gaussianSymTensorLaw n 1 = stdGaussian (SymEuclideanTensor n 1) := by
  have hfn : symEuclideanTensorPower n 1 = ⇑(symEuclideanTensorOneEquiv n) := rfl
  rw [gaussianSymTensorLaw, hfn, stdGaussian_map]

/-- At degree $d = 1$, the mean `gaussianSymTensorMean n 1` vanishes identically. -/
@[simp]
theorem gaussianSymTensorMean_one (n : ℕ) : gaussianSymTensorMean n 1 = 0 := by
  rw [gaussianSymTensorMean, gaussianSymTensorLaw_one, integral_id_stdGaussian]

/-- At degree $d = 1$, `centeredGaussianSymTensorLaw n 1` coincides with the standard Gaussian
measure on `SymEuclideanTensor n 1`. -/
@[simp]
theorem centeredGaussianSymTensorLaw_one (n : ℕ) :
    centeredGaussianSymTensorLaw n 1 = stdGaussian (SymEuclideanTensor n 1) := by
  simp [centeredGaussianSymTensorLaw]

/-- At degree $d = 1$, the symmetric tensor covariance matrix `gaussianSymTensorCovMatrix n 1` is
the identity matrix. -/
@[simp]
theorem gaussianSymTensorCovMatrix_one (n : ℕ) : gaussianSymTensorCovMatrix n 1 = 1 := by
  rw [gaussianSymTensorCovMatrix, gaussianSymTensorLaw_one, covMatrix_stdGaussian]

/-- At degree $d = 1$ and $k \ge 1$, the centered Wishart symmetric tensor law
`wishartSymTensorLaw n 1 k` equals `multivariateGaussian 0 (gaussianSymTensorCovMatrix n 1)`. -/
theorem wishartSymTensorLaw_one_eq_multivariateGaussian {n k : ℕ} (hk : 1 ≤ k) :
    wishartSymTensorLaw n 1 k = multivariateGaussian 0 (gaussianSymTensorCovMatrix n 1) := by
  rw [wishartSymTensorLaw, centeredGaussianSymTensorLaw_one, iidScaledSumLaw_stdGaussian hk,
    gaussianSymTensorCovMatrix_one, multivariateGaussian_zero_one]

end WishartSymmetricTensor

end ProbabilityTheory

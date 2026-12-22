module

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.Analysis.FractionalSobolev.RealSpace
public import PaperLib.Analysis.PositiveDefinite.Aronszajn

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous

/-!
# Sobolev Equivalence of the Isotropic Matérn Reproducing Kernel Hilbert Space

For a finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E` and
parameters `ν > 0` and `a > 0`, this module constructs the canonical Matérn reproducing kernel
Hilbert space `Real.MaternRKHS E hν ha` directly on the real fractional Sobolev space
`PaperLib.RealFracSobolev E (ν + d / 2)` and establishes its exact norm-equivalent RKHS
identification.

## Main declarations

* `Real.maternKernel`, `Real.maternKernel_def`, `Real.maternKernel_self`, `Real.maternKernel_symm`,
  `Real.maternKernel_pos`, `Real.maternKernel_le_one`, `Real.continuous_maternKernel`:
  the two-point Matérn kernel `K(x, y) = M_{ν, a}(x - y)`.
* `Real.maternCycleSpectralDensity`, `Real.maternCycleSpectralDensity_def`,
  `Real.maternCycleSpectralDensity_pos`, `Real.maternCycleSpectralDensity_neg`,
  `Real.continuous_maternCycleSpectralDensity`, `Real.integrable_maternCycleSpectralDensity`,
  `Real.integral_maternCycleSpectralDensity`,
  `Real.fourier_maternCorrelation_eq_maternCycleSpectralDensity`, `Real.maternWeightLowerConst`,
  `Real.maternWeightUpperConst`, `Real.maternWeightLowerConst_def`,
  `Real.maternWeightUpperConst_def`, `Real.maternWeightLowerConst_pos`,
  `Real.maternWeightUpperConst_pos`,
  `Real.maternWeightLowerConst_mul_le_inv_maternCycleSpectralDensity`,
  `Real.inv_maternCycleSpectralDensity_le_maternWeightUpperConst_mul`:
  cycle-frequency spectral density `(2π)^d f_{d, ν, a}(2π ξ)`, unit mass, and two-sided Sobolev
  weight bounds.
* `Real.memLp_maternWeightedFourier`, `Real.maternWeightedFourier`,
  `Real.maternWeightedFourier_ae`, `Real.norm_maternWeightedFourier_sq_eq_integral`,
  `Real.sqrt_maternWeightLowerConst_mul_norm_toBessel_le`,
  `Real.norm_maternWeightedFourier_le_sqrt_maternWeightUpperConst_mul_norm_toBessel`,
  `Real.integrable_fourierLp_of_matern`,
  `Real.integral_norm_fourierLp_le_norm_maternWeightedFourier`, `Real.maternContinuousRep`,
  `Real.maternContinuousRep_apply`, `Real.toLp_ae_eq_maternContinuousRep`,
  `Real.norm_maternContinuousRep_le`, `Real.maternContinuousRep_injective`,
  `Real.maternContinuousRep_eq_iff`, `Real.maternToZeroAtInftyCLM`, `Real.maternToBCFCLM`:
  Matérn-weighted `L²` Fourier transform and canonical `C₀` / `C_b` continuous representatives.
* `Real.MaternRKHS`, `Real.maternNormLowerConst`, `Real.maternNormUpperConst`,
  `Real.maternNormLowerConst_def`, `Real.maternNormUpperConst_def`,
  `Real.maternNormLowerConst_pos`, `Real.maternNormUpperConst_pos`,
  `Real.maternNormLowerConst_mul_norm_toSobolev_le`,
  `Real.norm_le_maternNormUpperConst_mul_norm_toSobolev`, `Real.maternRKHSToSobolevCLE`,
  `Real.maternKerElem`, `Real.maternKerElem_apply`, `Real.inner_maternKerElem_left`,
  `Real.kerFun_maternRKHS_one`, `Real.kernel_maternRKHS_one`, `Real.kernel_maternRKHS`,
  `Real.posSemidef_maternKernel`, `Real.norm_maternKerElem`:
  the Matérn RKHS, exact reproducing kernel identity, and two-sided Sobolev norm equivalence.
* `Real.exists_continuousLinearEquiv_of_kernel_eq_smul`,
  `Real.exists_continuousLinearEquiv_realFracSobolev_of_kernel_eq_mul_matern`,
  `Real.besselMaternKernel`, `Real.besselMaternKernel_def`,
  `Real.besselMaternKernel_eq_mul_maternCorrelation`,
  `Real.exists_continuousLinearEquiv_realFracSobolev_of_kernel_eq_besselMatern`,
  `Real.exists_continuousLinearEquiv_restrictSpace_of_kernel_eq_mul_matern`,
  `Real.maternKerElem_one_half_euclideanSpace_one_witness`,
  `Real.maternKerElem_one_half_ne_of_ne`:
  scaled, Bessel-form, and subset-restricted Matérn RKHS equivalences, and 1D `H¹(ℝ)` witnesses.

## References

* Nathan Powell, Jia Guo, Sai Tej Parachuri, John Burns, Boone Estes, et al., *Kernel Methods
  for Regression in Continuous Time over Subsets and Manifolds*, arXiv:2209.03804 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory Set TemperedDistribution
open scoped BesselPotentialSpace BoundedContinuousFunction ENNReal FourierTransform
  InnerProductSpace Real Topology ZeroAtInfty

namespace Real

/-! ### Two-point Matérn kernel and cycle-frequency spectral weight -/

section MaternKernelBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- The two-point isotropic **Matérn kernel** `K_{ν, a}(x, y) = M_{ν, a}(x - y)` on a normed
additive commutative group `E`. -/
def maternKernel (ν a : ℝ) (x y : E) : ℝ :=
  maternCorrelation ν a (x - y)

/-- Definitional formula for `Real.maternKernel`. -/
theorem maternKernel_def (ν a : ℝ) (x y : E) :
    maternKernel ν a x y = maternCorrelation ν a (x - y) := by rfl

@[simp, grind =]
theorem maternKernel_self (ν a : ℝ) (x : E) : maternKernel ν a x x = 1 := by
  simp [maternKernel_def]

/-- `Real.maternKernel` is symmetric in its two arguments. -/
theorem maternKernel_symm (ν a : ℝ) (x y : E) : maternKernel ν a x y = maternKernel ν a y x := by
  rw [maternKernel_def, maternKernel_def, ← neg_sub, maternCorrelation_neg]

/-- For `0 < ν` and `0 < a`, the two-point Matérn kernel is strictly positive everywhere. -/
theorem maternKernel_pos {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (x y : E) :
    0 < maternKernel ν a x y :=
  maternCorrelation_pos hν ha (x - y)

/-- For `0 < ν` and `0 < a`, the two-point Matérn kernel is jointly continuous on `E × E`. -/
theorem continuous_maternKernel {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    Continuous (fun p : E × E ↦ maternKernel ν a p.1 p.2) :=
  (continuous_maternCorrelation hν ha).comp (continuous_fst.sub continuous_snd)

/-- For `0 < ν` and `0 < a`, the Matérn correlation function is bounded above by `1`. -/
theorem maternCorrelation_le_one {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (h : E) :
    maternCorrelation ν a h ≤ 1 := by
  set x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ ‖h‖)
  have h1d : maternCorrelation ν a h = maternCorrelation ν a x := by
    rw [maternCorrelation_def, maternCorrelation_def]
    have hnorm : ‖x‖ = ‖h‖ := by simp [x, EuclideanSpace.norm_eq, Real.sqrt_sq (norm_nonneg h)]
    rw [hnorm]
  rw [h1d]
  have hinv := integral_cexp_inner_mul_maternSpectralDensity (E := EuclideanSpace ℝ (Fin 1)) hν ha x
  have hpos := maternCorrelation_pos hν ha x
  have hnorm_eq : ‖(maternCorrelation ν a x : ℂ)‖ = maternCorrelation ν a x := by
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [← hnorm_eq, ← hinv]
  calc ‖∫ ω : EuclideanSpace ℝ (Fin 1), Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I) *
          (maternSpectralDensity (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) ν a ω : ℂ)‖
      ≤ ∫ ω : EuclideanSpace ℝ (Fin 1), ‖Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I) *
          (maternSpectralDensity (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) ν a ω : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ ω : EuclideanSpace ℝ (Fin 1),
          maternSpectralDensity (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) ν a ω := by
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (maternSpectralDensity_pos _ hν ha ω).le]
    _ = 1 := integral_maternSpectralDensity (E := EuclideanSpace ℝ (Fin 1)) hν ha

/-- For `0 < ν` and `0 < a`, the two-point Matérn kernel is bounded above by `1`. -/
theorem maternKernel_le_one {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (x y : E) :
    maternKernel ν a x y ≤ 1 :=
  maternCorrelation_le_one hν ha (x - y)

end MaternKernelBasic

section MaternWeightConstants

/-- Lower comparison constant relating `(maternCycleSpectralDensity d ν a ξ)⁻¹` to
`(1 + ‖ξ‖²)^{ν + d / 2}`. -/
def maternWeightLowerConst (d : ℕ) (ν a : ℝ) : ℝ :=
  ((2 * π) ^ (d : ℝ) * (Gamma (ν + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * Gamma ν)) *
    a ^ (2 * ν))⁻¹ * (min (a ^ 2) ((2 * π) ^ 2)) ^ (ν + (d : ℝ) / 2)

/-- Upper comparison constant relating `(maternCycleSpectralDensity d ν a ξ)⁻¹` to
`(1 + ‖ξ‖²)^{ν + d / 2}`. -/
def maternWeightUpperConst (d : ℕ) (ν a : ℝ) : ℝ :=
  ((2 * π) ^ (d : ℝ) * (Gamma (ν + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * Gamma ν)) *
    a ^ (2 * ν))⁻¹ * (max (a ^ 2) ((2 * π) ^ 2)) ^ (ν + (d : ℝ) / 2)

/-- Definitional formula for `Real.maternWeightLowerConst`. -/
theorem maternWeightLowerConst_def (d : ℕ) (ν a : ℝ) :
    maternWeightLowerConst d ν a =
      ((2 * π) ^ (d : ℝ) * (Gamma (ν + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * Gamma ν)) *
        a ^ (2 * ν))⁻¹ * (min (a ^ 2) ((2 * π) ^ 2)) ^ (ν + (d : ℝ) / 2) := by rfl

/-- Definitional formula for `Real.maternWeightUpperConst`. -/
theorem maternWeightUpperConst_def (d : ℕ) (ν a : ℝ) :
    maternWeightUpperConst d ν a =
      ((2 * π) ^ (d : ℝ) * (Gamma (ν + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * Gamma ν)) *
        a ^ (2 * ν))⁻¹ * (max (a ^ 2) ((2 * π) ^ 2)) ^ (ν + (d : ℝ) / 2) := by rfl

/-- For `0 < ν` and `0 < a`, `Real.maternWeightLowerConst d ν a` is strictly positive. -/
theorem maternWeightLowerConst_pos (d : ℕ) {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    0 < maternWeightLowerConst d ν a := by
  rw [maternWeightLowerConst_def]
  have := Gamma_pos_of_pos hν
  have := Gamma_pos_of_pos (by positivity : 0 < ν + (d : ℝ) / 2)
  have hmin : 0 < min (a ^ 2) ((2 * π) ^ 2) := lt_min (sq_pos_of_pos ha) (by positivity)
  positivity

/-- For `0 < ν` and `0 < a`, `Real.maternWeightUpperConst d ν a` is strictly positive. -/
theorem maternWeightUpperConst_pos (d : ℕ) {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    0 < maternWeightUpperConst d ν a := by
  rw [maternWeightUpperConst_def]
  have := Gamma_pos_of_pos hν
  have := Gamma_pos_of_pos (by positivity : 0 < ν + (d : ℝ) / 2)
  have hmax : 0 < max (a ^ 2) ((2 * π) ^ 2) := lt_max_of_lt_left (sq_pos_of_pos ha)
  positivity

end MaternWeightConstants

section MaternCycleSpectralDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **cycle-frequency Matérn spectral density** `(2π)^d f_{d, ν, a}(2π ξ)`, which equals the
cycle-frequency Fourier transform `𝓕 M_{ν, a}(ξ)` on a `d`-dimensional inner product space. -/
def maternCycleSpectralDensity (d : ℕ) (ν a : ℝ) (ξ : E) : ℝ :=
  (2 * π) ^ (d : ℝ) * maternSpectralDensity d ν a ((2 * π) • ξ)

/-- Definitional formula for `Real.maternCycleSpectralDensity`. -/
theorem maternCycleSpectralDensity_def (d : ℕ) (ν a : ℝ) (ξ : E) :
    maternCycleSpectralDensity d ν a ξ =
      (2 * π) ^ (d : ℝ) * maternSpectralDensity d ν a ((2 * π) • ξ) := by rfl

/-- For `0 < ν` and `0 < a`, the cycle-frequency Matérn spectral density is strictly positive. -/
theorem maternCycleSpectralDensity_pos (d : ℕ) {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (ξ : E) :
    0 < maternCycleSpectralDensity d ν a ξ :=
  mul_pos (rpow_pos_of_pos (by positivity) _) (maternSpectralDensity_pos d hν ha _)

@[simp, grind =]
theorem maternCycleSpectralDensity_neg (d : ℕ) (ν a : ℝ) (ξ : E) :
    maternCycleSpectralDensity d ν a (-ξ) = maternCycleSpectralDensity d ν a ξ := by
  rw [maternCycleSpectralDensity_def, maternCycleSpectralDensity_def, smul_neg,
    maternSpectralDensity_neg]

/-- For `0 < a`, the cycle-frequency Matérn spectral density is continuous on `E`. -/
theorem continuous_maternCycleSpectralDensity (d : ℕ) (ν : ℝ) {a : ℝ} (ha : 0 < a) :
    Continuous (maternCycleSpectralDensity d ν a : E → ℝ) :=
  continuous_const.mul ((continuous_maternSpectralDensity d ν ha).comp
    (continuous_const.smul continuous_id))

private lemma inv_maternCycleSpectralDensity_eq (d : ℕ) (ν a : ℝ) (ξ : E) :
    (maternCycleSpectralDensity d ν a ξ)⁻¹ =
      ((2 * π) ^ (d : ℝ) * (Gamma (ν + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * Gamma ν)) *
        a ^ (2 * ν))⁻¹ * (a ^ 2 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (ν + (d : ℝ) / 2) := by
  rw [maternCycleSpectralDensity_def, maternSpectralDensity_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * π), mul_pow]
  have hrew : (2 * π) ^ (d : ℝ) *
      ((Gamma (ν + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * Gamma ν)) *
        (a ^ (2 * ν) / (a ^ 2 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (ν + (d : ℝ) / 2))) =
      ((2 * π) ^ (d : ℝ) * (Gamma (ν + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * Gamma ν)) *
        a ^ (2 * ν)) / (a ^ 2 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (ν + (d : ℝ) / 2) := by ring
  rw [hrew, inv_div, div_eq_inv_mul]

/-- Lower Japanese-bracket bound for the inverse cycle-frequency Matérn spectral density. -/
theorem maternWeightLowerConst_mul_le_inv_maternCycleSpectralDensity (d : ℕ) {ν a : ℝ}
    (hν : 0 < ν) (ha : 0 < a) (ξ : E) :
    maternWeightLowerConst d ν a * (1 + ‖ξ‖ ^ 2) ^ (ν + (d : ℝ) / 2) ≤
      (maternCycleSpectralDensity d ν a ξ)⁻¹ := by
  rw [maternWeightLowerConst_def, inv_maternCycleSpectralDensity_eq, mul_assoc]
  have hpre : 0 < ((2 * π) ^ (d : ℝ) * (Gamma (ν + (d : ℝ) / 2) /
      (π ^ ((d : ℝ) / 2) * Gamma ν)) * a ^ (2 * ν))⁻¹ := by
    have := Gamma_pos_of_pos hν; have := Gamma_pos_of_pos (by positivity : 0 < ν + (d : ℝ) / 2)
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hpre.le
  have hmin_pos : 0 < min (a ^ 2) ((2 * π) ^ 2) := lt_min (sq_pos_of_pos ha) (by positivity)
  rw [← mul_rpow hmin_pos.le (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2)]
  refine rpow_le_rpow (by positivity) ?_ (by positivity)
  nlinarith [min_le_left (a ^ 2) ((2 * π) ^ 2), min_le_right (a ^ 2) ((2 * π) ^ 2), sq_nonneg ‖ξ‖]

/-- Upper Japanese-bracket bound for the inverse cycle-frequency Matérn spectral density. -/
theorem inv_maternCycleSpectralDensity_le_maternWeightUpperConst_mul (d : ℕ) {ν a : ℝ}
    (hν : 0 < ν) (ha : 0 < a) (ξ : E) :
    (maternCycleSpectralDensity d ν a ξ)⁻¹ ≤
      maternWeightUpperConst d ν a * (1 + ‖ξ‖ ^ 2) ^ (ν + (d : ℝ) / 2) := by
  rw [maternWeightUpperConst_def, inv_maternCycleSpectralDensity_eq]
  have hpre : 0 < ((2 * π) ^ (d : ℝ) * (Gamma (ν + (d : ℝ) / 2) /
      (π ^ ((d : ℝ) / 2) * Gamma ν)) * a ^ (2 * ν))⁻¹ := by
    have := Gamma_pos_of_pos hν; have := Gamma_pos_of_pos (by positivity : 0 < ν + (d : ℝ) / 2)
    positivity
  have hmax_pos : 0 < max (a ^ 2) ((2 * π) ^ 2) := lt_max_of_lt_left (sq_pos_of_pos ha)
  have hpow : (a ^ 2 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (ν + (d : ℝ) / 2) ≤
      (max (a ^ 2) ((2 * π) ^ 2)) ^ (ν + (d : ℝ) / 2) * (1 + ‖ξ‖ ^ 2) ^ (ν + (d : ℝ) / 2) := by
    rw [← mul_rpow hmax_pos.le (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2)]
    refine rpow_le_rpow (by positivity) ?_ (by positivity)
    nlinarith [le_max_left (a ^ 2) ((2 * π) ^ 2), le_max_right (a ^ 2) ((2 * π) ^ 2), sq_nonneg ‖ξ‖]
  nlinarith

private lemma sqrt_inv_maternCycleSpectralDensity_le (d : ℕ) {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (ξ : E) :
    √(maternCycleSpectralDensity d ν a ξ)⁻¹ ≤
      √(maternWeightUpperConst d ν a) * (1 + ‖ξ‖ ^ 2) ^ ((ν + (d : ℝ) / 2) / 2) := by
  have hjb : √((1 + ‖ξ‖ ^ 2) ^ (ν + (d : ℝ) / 2)) = (1 + ‖ξ‖ ^ 2) ^ ((ν + (d : ℝ) / 2) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2)]
    congr 1; ring
  calc √(maternCycleSpectralDensity d ν a ξ)⁻¹
      ≤ √(maternWeightUpperConst d ν a * (1 + ‖ξ‖ ^ 2) ^ (ν + (d : ℝ) / 2)) :=
        Real.sqrt_le_sqrt (inv_maternCycleSpectralDensity_le_maternWeightUpperConst_mul d hν ha ξ)
    _ = √(maternWeightUpperConst d ν a) * (1 + ‖ξ‖ ^ 2) ^ ((ν + (d : ℝ) / 2) / 2) := by
        rw [Real.sqrt_mul (maternWeightUpperConst_pos d hν ha).le, hjb]

end MaternCycleSpectralDensity

section MaternCycleFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Cycle-frequency Fourier transform of `Real.maternCorrelation` in terms of
`Real.maternCycleSpectralDensity`. -/
theorem fourier_maternCorrelation_eq_maternCycleSpectralDensity {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (ξ : E) :
    𝓕 (fun h : E ↦ (maternCorrelation ν a h : ℂ)) ξ =
      (maternCycleSpectralDensity (Module.finrank ℝ E) ν a ξ : ℂ) := by
  rw [fourier_maternCorrelation hν ha ξ, Complex.real_smul, ← Complex.ofReal_mul,
    maternCycleSpectralDensity_def]

/-- For `0 < ν` and `0 < a`, the cycle-frequency Matérn spectral density is integrable on `E`. -/
theorem integrable_maternCycleSpectralDensity {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    Integrable (maternCycleSpectralDensity (Module.finrank ℝ E) ν a : E → ℝ) := by
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  exact ((integrable_maternSpectralDensity (E := E) hν ha).comp_smul h2pi).const_mul _

/-- For `0 < ν` and `0 < a`, the cycle-frequency Matérn spectral density integrates to `1`. -/
@[simp]
theorem integral_maternCycleSpectralDensity {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    ∫ ξ : E, maternCycleSpectralDensity (Module.finrank ℝ E) ν a ξ = 1 := by
  set d : ℕ := Module.finrank ℝ E
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  simp_rw [maternCycleSpectralDensity_def]
  rw [integral_const_mul, Measure.integral_comp_smul volume (maternSpectralDensity d ν a) (2 * π),
    smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos h2pi d)), ← rpow_natCast (2 * π) d,
    ← mul_assoc, mul_inv_cancel₀ (rpow_pos_of_pos h2pi _).ne', one_mul,
    integral_maternSpectralDensity hν ha]

end MaternCycleFourier

/-! ### Matérn-weighted Fourier transform and canonical continuous representatives -/

section MaternWeightedFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma lp_complex_norm_sq_eq_integral (g : Lp ℂ 2 (volume : Measure E)) :
    ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
  change Complex.reCLM (∫ x : E, ⟪g x, g x⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [Complex.reCLM_apply, ← Complex.ofReal_pow]

private lemma norm_toBessel_sq_eq_integral {s : ℝ} (u : PaperLib.RealFracSobolev E s) :
    ‖u.toBessel‖ ^ 2 = ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ s * ‖u.fourierLp ξ‖ ^ 2 := by
  rw [← BesselPotentialSpace.norm_fourier_toLp_eq, lp_complex_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [u.fourier_toBessel_toLp_ae] with ξ hξ
  rw [hξ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 2; ring

private lemma integrable_jb_mul_fourierLp_sq {s : ℝ} (u : PaperLib.RealFracSobolev E s) :
    Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ s * ‖u.fourierLp ξ‖ ^ 2) volume := by
  refine ((Lp.memLp (𝓕 u.toBessel.toLp)).integrable_norm_rpow two_ne_zero
    ENNReal.ofNat_ne_top).congr ?_
  filter_upwards [u.fourier_toBessel_toLp_ae] with ξ hξ
  rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 2; ring

/-- For `0 < ν`, `0 < a`, and `u : PaperLib.RealFracSobolev E (ν + dim E / 2)`, the Matérn-weighted
Fourier transform `ξ ↦ √(f_cyc(ξ)⁻¹) • u.fourierLp ξ` lies in `L²(E, ℂ)`. -/
theorem memLp_maternWeightedFourier {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    MemLp (fun ξ : E ↦
      (√(maternCycleSpectralDensity (Module.finrank ℝ E) ν a ξ)⁻¹ : ℝ) •
        u.fourierLp ξ) 2 volume := by
  have hjb : MemLp (fun ξ : E ↦
      (((1 + ‖ξ‖ ^ 2) ^ ((ν + (Module.finrank ℝ E : ℝ) / 2) / 2) : ℝ) : ℂ) •
        u.fourierLp ξ) 2 volume :=
    (Lp.memLp (𝓕 u.toBessel.toLp)).ae_eq u.fourier_toBessel_toLp_ae
  have hcont_w : Continuous (fun ξ : E ↦
      √(maternCycleSpectralDensity (Module.finrank ℝ E) ν a ξ)⁻¹) :=
    Real.continuous_sqrt.comp ((continuous_maternCycleSpectralDensity _ ν ha).inv₀ fun ξ ↦
      (maternCycleSpectralDensity_pos _ hν ha ξ).ne')
  have hmeas : AEStronglyMeasurable
      (fun ξ : E ↦ (√(maternCycleSpectralDensity (Module.finrank ℝ E) ν a ξ)⁻¹ : ℝ) •
        u.fourierLp ξ) volume :=
    hcont_w.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u.fourierLp)
  refine (hjb.const_smul (√(maternWeightUpperConst (Module.finrank ℝ E) ν a) : ℝ)).mono hmeas
    (.of_forall fun ξ ↦ ?_)
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (sqrt_inv_maternCycleSpectralDensity_le (Module.finrank ℝ E) hν ha ξ) (norm_nonneg _)

/-- The Matérn-weighted `L²` Fourier transform `ξ ↦ √(f_cyc(ξ)⁻¹) • u.fourierLp ξ` as an element of
`Lp ℂ 2 volume`. -/
def maternWeightedFourier {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    Lp ℂ 2 (volume : Measure E) :=
  (memLp_maternWeightedFourier hν ha u).toLp _

/-- Almost-everywhere evaluation of `Real.maternWeightedFourier`. -/
theorem maternWeightedFourier_ae {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    maternWeightedFourier hν ha u =ᵐ[volume]
      fun ξ : E ↦ (√(maternCycleSpectralDensity (Module.finrank ℝ E) ν a ξ)⁻¹ : ℝ) •
        u.fourierLp ξ :=
  (memLp_maternWeightedFourier hν ha u).coeFn_toLp

@[simp]
theorem maternWeightedFourier_zero {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    maternWeightedFourier hν ha
      (0 : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) = 0 := by
  refine Lp.ext ?_
  filter_upwards [maternWeightedFourier_ae hν ha 0, Lp.coeFn_zero ℂ 2 (volume : Measure E)]
    with ξ h1 h2
  rw [h1, PaperLib.RealFracSobolev.fourierLp_zero, h2, Pi.zero_apply, smul_zero]

@[simp]
theorem maternWeightedFourier_add {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u v : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    maternWeightedFourier hν ha (u + v) =
      maternWeightedFourier hν ha u + maternWeightedFourier hν ha v := by
  refine Lp.ext ?_
  filter_upwards [maternWeightedFourier_ae hν ha (u + v), maternWeightedFourier_ae hν ha u,
    maternWeightedFourier_ae hν ha v,
    Lp.coeFn_add (maternWeightedFourier hν ha u) (maternWeightedFourier hν ha v),
    Lp.coeFn_add u.fourierLp v.fourierLp] with ξ h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, PaperLib.RealFracSobolev.fourierLp_add, h5, Pi.add_apply,
    smul_add]

@[simp]
theorem maternWeightedFourier_neg {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    maternWeightedFourier hν ha (-u) = -maternWeightedFourier hν ha u := by
  refine Lp.ext ?_
  filter_upwards [maternWeightedFourier_ae hν ha (-u), maternWeightedFourier_ae hν ha u,
    Lp.coeFn_neg (maternWeightedFourier hν ha u), Lp.coeFn_neg u.fourierLp] with ξ h1 h2 h3 h4
  rw [h1, h3, Pi.neg_apply, h2, PaperLib.RealFracSobolev.fourierLp_neg, h4, Pi.neg_apply, smul_neg]

@[simp]
theorem maternWeightedFourier_sub {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u v : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    maternWeightedFourier hν ha (u - v) =
      maternWeightedFourier hν ha u - maternWeightedFourier hν ha v := by
  rw [sub_eq_add_neg, maternWeightedFourier_add, maternWeightedFourier_neg, ← sub_eq_add_neg]

@[simp]
theorem maternWeightedFourier_smul {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (c : ℝ)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    maternWeightedFourier hν ha (c • u) = (c : ℂ) • maternWeightedFourier hν ha u := by
  refine Lp.ext ?_
  filter_upwards [maternWeightedFourier_ae hν ha (c • u), maternWeightedFourier_ae hν ha u,
    Lp.coeFn_smul (c : ℂ) (maternWeightedFourier hν ha u),
    Lp.coeFn_smul (c : ℂ) u.fourierLp] with ξ h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, PaperLib.RealFracSobolev.fourierLp_smul, h4, Pi.smul_apply,
    smul_comm]

private lemma integrable_inv_maternCycleSpectralDensity_mul_fourierLp_sq {ν a : ℝ}
    (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    Integrable (fun ξ : E ↦
      (maternCycleSpectralDensity (Module.finrank ℝ E) ν a ξ)⁻¹ * ‖u.fourierLp ξ‖ ^ 2) volume := by
  refine ((Lp.memLp (maternWeightedFourier hν ha u)).integrable_norm_rpow two_ne_zero
    ENNReal.ofNat_ne_top).congr ?_
  filter_upwards [maternWeightedFourier_ae hν ha u] with ξ hξ
  rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (inv_nonneg.mpr (maternCycleSpectralDensity_pos _ hν ha ξ).le)]

/-- Exact spectral-integral formula for the squared `L²` norm of `Real.maternWeightedFourier`. -/
theorem norm_maternWeightedFourier_sq_eq_integral {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    ‖maternWeightedFourier hν ha u‖ ^ 2 =
      ∫ ξ : E, (maternCycleSpectralDensity (Module.finrank ℝ E) ν a ξ)⁻¹ *
        ‖u.fourierLp ξ‖ ^ 2 := by
  rw [lp_complex_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [maternWeightedFourier_ae hν ha u] with ξ hξ
  rw [hξ, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (inv_nonneg.mpr (maternCycleSpectralDensity_pos _ hν ha ξ).le)]

/-- Lower Bessel-potential norm comparison for `Real.maternWeightedFourier`. -/
theorem sqrt_maternWeightLowerConst_mul_norm_toBessel_le {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    √(maternWeightLowerConst (Module.finrank ℝ E) ν a) * ‖u.toBessel‖ ≤
      ‖maternWeightedFourier hν ha u‖ := by
  have hsq : (√(maternWeightLowerConst (Module.finrank ℝ E) ν a) * ‖u.toBessel‖) ^ 2 ≤
      ‖maternWeightedFourier hν ha u‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (maternWeightLowerConst_pos _ hν ha).le, norm_toBessel_sq_eq_integral,
      norm_maternWeightedFourier_sq_eq_integral, ← integral_const_mul]
    refine integral_mono ((integrable_jb_mul_fourierLp_sq u).const_mul _)
      (integrable_inv_maternCycleSpectralDensity_mul_fourierLp_sq hν ha u) fun ξ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (maternWeightLowerConst_mul_le_inv_maternCycleSpectralDensity _ hν ha ξ) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Upper Bessel-potential norm comparison for `Real.maternWeightedFourier`. -/
theorem norm_maternWeightedFourier_le_sqrt_maternWeightUpperConst_mul_norm_toBessel
    {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    ‖maternWeightedFourier hν ha u‖ ≤
      √(maternWeightUpperConst (Module.finrank ℝ E) ν a) * ‖u.toBessel‖ := by
  have hsq : ‖maternWeightedFourier hν ha u‖ ^ 2 ≤
      (√(maternWeightUpperConst (Module.finrank ℝ E) ν a) * ‖u.toBessel‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (maternWeightUpperConst_pos _ hν ha).le, norm_toBessel_sq_eq_integral,
      norm_maternWeightedFourier_sq_eq_integral, ← integral_const_mul]
    refine integral_mono (integrable_inv_maternCycleSpectralDensity_mul_fourierLp_sq hν ha u)
      ((integrable_jb_mul_fourierLp_sq u).const_mul _) fun ξ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (inv_maternCycleSpectralDensity_le_maternWeightUpperConst_mul _ hν ha ξ) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

private lemma memLp_sqrt_maternCycleSpectralDensity {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    MemLp (fun ξ : E ↦ √(maternCycleSpectralDensity (Module.finrank ℝ E) ν a ξ)) 2 volume := by
  have hcont : Continuous
      (fun ξ : E ↦ √(maternCycleSpectralDensity (Module.finrank ℝ E) ν a ξ)) :=
    Real.continuous_sqrt.comp (continuous_maternCycleSpectralDensity _ ν ha)
  refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr ?_
  refine (integrable_maternCycleSpectralDensity (E := E) hν ha).congr (.of_forall fun ξ ↦ ?_)
  exact (Real.sq_sqrt (maternCycleSpectralDensity_pos _ hν ha ξ).le).symm

private lemma norm_toLp_sqrt_maternCycleSpectralDensity {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    ‖(memLp_sqrt_maternCycleSpectralDensity (E := E) hν ha).toLp _‖ = 1 := by
  set g : Lp ℝ 2 (volume : Measure E) :=
    (memLp_sqrt_maternCycleSpectralDensity (E := E) hν ha).toLp _
  have hsq : ‖g‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc ∫ ξ : E, ⟪g ξ, g ξ⟫_ℝ
        = ∫ ξ : E, maternCycleSpectralDensity (Module.finrank ℝ E) ν a ξ := by
          refine integral_congr_ae ?_
          filter_upwards [(memLp_sqrt_maternCycleSpectralDensity (E := E) hν ha).coeFn_toLp]
            with ξ hξ
          rw [hξ, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt (maternCycleSpectralDensity_pos _ hν ha ξ).le]
      _ = 1 := integral_maternCycleSpectralDensity hν ha
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg g])

/-- For `0 < ν` and `0 < a`, every element of `PaperLib.RealFracSobolev E (ν + dim E / 2)` has an
integrable (`L¹`) `L²`-Fourier transform. -/
theorem integrable_fourierLp_of_matern {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    Integrable (u.fourierLp : E → ℂ) volume := by
  set g : Lp ℝ 2 (volume : Measure E) :=
    (memLp_sqrt_maternCycleSpectralDensity (E := E) hν ha).toLp _
  set h : Lp ℝ 2 (volume : Measure E) := (Lp.memLp (maternWeightedFourier hν ha u)).norm.toLp _
  have hint : Integrable (fun ξ : E ↦ g ξ * h ξ) volume := by
    simpa [RCLike.inner_apply, mul_comm] using L2.integrable_inner (𝕜 := ℝ) g h
  refine hint.mono' (Lp.aestronglyMeasurable u.fourierLp) ?_
  filter_upwards [(memLp_sqrt_maternCycleSpectralDensity (E := E) hν ha).coeFn_toLp,
    (Lp.memLp (maternWeightedFourier hν ha u)).norm.coeFn_toLp,
    maternWeightedFourier_ae hν ha u] with ξ hg hh hw
  rw [hg, hh, hw, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc,
    ← Real.sqrt_mul (maternCycleSpectralDensity_pos _ hν ha ξ).le,
    mul_inv_cancel₀ (maternCycleSpectralDensity_pos _ hν ha ξ).ne', Real.sqrt_one, one_mul]

/-- Exact Cauchy–Schwarz `L¹` Fourier bound: `∫ ‖u.fourierLp ξ‖ dξ ≤ ‖maternWeightedFourier u‖`. -/
theorem integral_norm_fourierLp_le_norm_maternWeightedFourier {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    ∫ ξ : E, ‖u.fourierLp ξ‖ ≤ ‖maternWeightedFourier hν ha u‖ := by
  set g : Lp ℝ 2 (volume : Measure E) :=
    (memLp_sqrt_maternCycleSpectralDensity (E := E) hν ha).toLp _
  set h : Lp ℝ 2 (volume : Measure E) := (Lp.memLp (maternWeightedFourier hν ha u)).norm.toLp _
  have hnorm_h : ‖h‖ = ‖maternWeightedFourier hν ha u‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [(Lp.memLp (maternWeightedFourier hν ha u)).norm.coeFn_toLp] with ξ hξ
    rw [hξ, norm_norm]
  have heq : (∫ ξ : E, ‖u.fourierLp ξ‖) = ⟪g, h⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_sqrt_maternCycleSpectralDensity (E := E) hν ha).coeFn_toLp,
      (Lp.memLp (maternWeightedFourier hν ha u)).norm.coeFn_toLp,
      maternWeightedFourier_ae hν ha u] with ξ hg hh hw
    rw [hg, hh, hw, RCLike.inner_apply, conj_trivial, mul_comm, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc,
      ← Real.sqrt_mul (maternCycleSpectralDensity_pos _ hν ha ξ).le,
      mul_inv_cancel₀ (maternCycleSpectralDensity_pos _ hν ha ξ).ne', Real.sqrt_one, one_mul]
  rw [heq]
  calc ⟪g, h⟫_ℝ ≤ ‖g‖ * ‖h‖ := real_inner_le_norm g h
    _ = ‖maternWeightedFourier hν ha u‖ := by
        rw [norm_toLp_sqrt_maternCycleSpectralDensity hν ha, hnorm_h, one_mul]

/-- The canonical continuous representative in `C₀(E, ℝ)` of an element
`u : PaperLib.RealFracSobolev E (ν + dim E / 2)`, defined by Fourier inversion
`x ↦ Re (𝓕⁻ (u.fourierLp) x)`. -/
def maternContinuousRep {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) : C₀(E, ℝ) where
  toFun x := (𝓕⁻ (u.fourierLp : E → ℂ) x).re
  continuous_toFun :=
    Complex.continuous_re.comp (integrable_fourierLp_of_matern hν ha u).continuous_fourierInv
  zero_at_infty' := by
    have hneg : 𝓕⁻ (u.fourierLp : E → ℂ) = 𝓕 (fun ξ ↦ u.fourierLp (-ξ)) :=
      Real.fourierInv_eq_fourier_comp_neg _
    have hlim : Tendsto (𝓕⁻ (u.fourierLp : E → ℂ)) (cocompact E) (𝓝 0) :=
      hneg ▸ tendsto_integral_exp_inner_smul_cocompact _
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp hlim

/-- Evaluation formula for `Real.maternContinuousRep`. -/
theorem maternContinuousRep_apply {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) (x : E) :
    maternContinuousRep hν ha u x = (𝓕⁻ (u.fourierLp : E → ℂ) x).re := by rfl

/-- `u.toLp` agrees almost everywhere with `maternContinuousRep hν ha u`. -/
theorem toLp_ae_eq_maternContinuousRep {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    u.toLp =ᵐ[volume] maternContinuousRep hν ha u := by
  have hmem1 : MemLp (u.fourierLp : E → ℂ) 1 volume :=
    memLp_one_iff_integrable.mpr (integrable_fourierLp_of_matern hν ha u)
  set v : Lp ℂ 1 (volume : Measure E) := hmem1.toLp (u.fourierLp : E → ℂ)
  have hv_ae : (v : E → ℂ) =ᵐ[volume] u.fourierLp := hmem1.coeFn_toLp
  have hfour : 𝓕 (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp)) =
      Lp.toTemperedDistribution v := by
    rw [Lp.fourier_toTemperedDistribution_eq, ← PaperLib.RealFracSobolev.fourierLp_def]
    ext φ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hv_ae.symm.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hae_c : (Complex.ofRealCLM.compLp u.toLp : E → ℂ) =ᵐ[volume] 𝓕⁻ (v : E → ℂ) :=
    Lp.ae_eq_fourierInv_of_fourier_eq hfour
  have hinv_eq : ∀ x : E, 𝓕⁻ (v : E → ℂ) x = 𝓕⁻ (u.fourierLp : E → ℂ) x := fun x ↦ by
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    exact integral_congr_ae (hv_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  filter_upwards [hae_c, Complex.ofRealCLM.coeFn_compLp u.toLp] with x hx1 hx2
  rw [maternContinuousRep_apply, ← hinv_eq x, ← hx1, hx2,
    Complex.ofRealCLM_apply, Complex.ofReal_re]

/-- Pointwise bound `|maternContinuousRep hν ha u x| ≤ ‖maternWeightedFourier hν ha u‖`. -/
theorem abs_maternContinuousRep_le {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) (x : E) :
    |maternContinuousRep hν ha u x| ≤ ‖maternWeightedFourier hν ha u‖ := by
  rw [maternContinuousRep_apply]
  calc |(𝓕⁻ (u.fourierLp : E → ℂ) x).re|
      ≤ ‖𝓕⁻ (u.fourierLp : E → ℂ) x‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ ξ : E, ‖u.fourierLp ξ‖ := by
        rw [Real.fourierInv_eq_fourier_comp_neg]
        refine (Real.norm_fourier_le_integral_norm _ x).trans_eq ?_
        exact integral_neg_eq_self (fun ξ ↦ ‖u.fourierLp ξ‖) volume
    _ ≤ ‖maternWeightedFourier hν ha u‖ :=
        integral_norm_fourierLp_le_norm_maternWeightedFourier hν ha u

/-- Uniform sup-norm bound `‖maternContinuousRep hν ha u‖ ≤ ‖maternWeightedFourier hν ha u‖`. -/
theorem norm_maternContinuousRep_le {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    ‖maternContinuousRep hν ha u‖ ≤ ‖maternWeightedFourier hν ha u‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (norm_nonneg _)]
  intro x
  simpa [Real.norm_eq_abs] using abs_maternContinuousRep_le hν ha u x

/-- Uniqueness characterization of `Real.maternContinuousRep`. -/
theorem maternContinuousRep_eq_iff {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) (g : C₀(E, ℝ)) :
    maternContinuousRep hν ha u = g ↔ u.toLp =ᵐ[volume] g := by
  constructor
  · intro h; exact h ▸ toLp_ae_eq_maternContinuousRep hν ha u
  · intro h
    refine ZeroAtInftyContinuousMap.ext (congrFun ?_)
    exact (Continuous.ae_eq_iff_eq (volume : Measure E) (maternContinuousRep hν ha u).continuous
      g.continuous).mp ((toLp_ae_eq_maternContinuousRep hν ha u).symm.trans h)

/-- `Real.maternContinuousRep` is injective on `PaperLib.RealFracSobolev E (ν + dim E / 2)`. -/
theorem maternContinuousRep_injective {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    Function.Injective (maternContinuousRep (E := E) hν ha) := by
  intro u v huv
  apply PaperLib.RealFracSobolev.ext
  apply Lp.ext
  filter_upwards [toLp_ae_eq_maternContinuousRep hν ha u,
    toLp_ae_eq_maternContinuousRep hν ha v] with x hu hv
  rw [hu, hv, huv]

@[simp]
theorem maternContinuousRep_zero {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    maternContinuousRep (E := E) hν ha 0 = 0 := by
  rw [maternContinuousRep_eq_iff]
  exact Lp.coeFn_zero ℝ 2 (volume : Measure E)

@[simp]
theorem maternContinuousRep_add {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u v : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    maternContinuousRep hν ha (u + v) =
      maternContinuousRep hν ha u + maternContinuousRep hν ha v := by
  rw [maternContinuousRep_eq_iff]
  filter_upwards [Lp.coeFn_add u.toLp v.toLp, toLp_ae_eq_maternContinuousRep hν ha u,
    toLp_ae_eq_maternContinuousRep hν ha v] with x hadd hu hv
  rw [PaperLib.RealFracSobolev.toLp_add, hadd, Pi.add_apply, hu, hv]
  rfl

@[simp]
theorem maternContinuousRep_smul {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (c : ℝ)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    maternContinuousRep hν ha (c • u) = c • maternContinuousRep hν ha u := by
  rw [maternContinuousRep_eq_iff]
  filter_upwards [Lp.coeFn_smul c u.toLp, toLp_ae_eq_maternContinuousRep hν ha u] with x hsmul hu
  rw [PaperLib.RealFracSobolev.toLp_smul, hsmul, Pi.smul_apply, hu, smul_eq_mul]
  rfl

/-- Lower constant in the two-sided norm equivalence between `Real.MaternRKHS E hν ha` and
`PaperLib.RealFracSobolev E (ν + dim E / 2)`. -/
def maternNormLowerConst (d : ℕ) (ν a : ℝ) : ℝ :=
  √(maternWeightLowerConst d ν a) / √(1 + (2 * π) ^ (2 * (ν + (d : ℝ) / 2)))

/-- Upper constant in the two-sided norm equivalence between `Real.MaternRKHS E hν ha` and
`PaperLib.RealFracSobolev E (ν + dim E / 2)`. -/
def maternNormUpperConst (d : ℕ) (ν a : ℝ) : ℝ :=
  √(maternWeightUpperConst d ν a) * 2 ^ ((ν + (d : ℝ) / 2) / 2)

/-- Definitional formula for `Real.maternNormLowerConst`. -/
theorem maternNormLowerConst_def (d : ℕ) (ν a : ℝ) :
    maternNormLowerConst d ν a =
      √(maternWeightLowerConst d ν a) / √(1 + (2 * π) ^ (2 * (ν + (d : ℝ) / 2))) := by rfl

/-- Definitional formula for `Real.maternNormUpperConst`. -/
theorem maternNormUpperConst_def (d : ℕ) (ν a : ℝ) :
    maternNormUpperConst d ν a =
      √(maternWeightUpperConst d ν a) * 2 ^ ((ν + (d : ℝ) / 2) / 2) := by rfl

/-- For `0 < ν` and `0 < a`, `Real.maternNormLowerConst d ν a` is strictly positive. -/
theorem maternNormLowerConst_pos (d : ℕ) {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    0 < maternNormLowerConst d ν a := by
  rw [maternNormLowerConst_def]
  have := maternWeightLowerConst_pos d hν ha
  positivity

/-- For `0 < ν` and `0 < a`, `Real.maternNormUpperConst d ν a` is strictly positive. -/
theorem maternNormUpperConst_pos (d : ℕ) {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    0 < maternNormUpperConst d ν a := by
  rw [maternNormUpperConst_def]
  have := maternWeightUpperConst_pos d hν ha
  positivity

private lemma norm_maternWeightedFourier_le_upper_mul_norm {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    ‖maternWeightedFourier hν ha u‖ ≤
      maternNormUpperConst (Module.finrank ℝ E) ν a * ‖u‖ := by
  have hs : 0 ≤ ν + (Module.finrank ℝ E : ℝ) / 2 := by positivity
  have h1 := norm_maternWeightedFourier_le_sqrt_maternWeightUpperConst_mul_norm_toBessel hν ha u
  have h2 := PaperLib.RealFracSobolev.norm_toBessel_le hs u
  have hcancel : (2 : ℝ) ^ ((ν + (Module.finrank ℝ E : ℝ) / 2) / 2) *
      (2 : ℝ) ^ (-(ν + (Module.finrank ℝ E : ℝ) / 2) / 2) = 1 := by
    rw [← Real.rpow_add two_pos,
      show (ν + (Module.finrank ℝ E : ℝ) / 2) / 2 +
        -(ν + (Module.finrank ℝ E : ℝ) / 2) / 2 = 0 by ring, Real.rpow_zero]
  have hb : ‖u.toBessel‖ ≤ 2 ^ ((ν + (Module.finrank ℝ E : ℝ) / 2) / 2) * ‖u‖ := by
    calc ‖u.toBessel‖ = 2 ^ ((ν + (Module.finrank ℝ E : ℝ) / 2) / 2) *
          (2 ^ (-(ν + (Module.finrank ℝ E : ℝ) / 2) / 2) * ‖u.toBessel‖) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ 2 ^ ((ν + (Module.finrank ℝ E : ℝ) / 2) / 2) * ‖u‖ :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [maternNormUpperConst_def]
  calc ‖maternWeightedFourier hν ha u‖
      ≤ √(maternWeightUpperConst (Module.finrank ℝ E) ν a) * ‖u.toBessel‖ := h1
    _ ≤ √(maternWeightUpperConst (Module.finrank ℝ E) ν a) *
          (2 ^ ((ν + (Module.finrank ℝ E : ℝ) / 2) / 2) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ = √(maternWeightUpperConst (Module.finrank ℝ E) ν a) *
          2 ^ ((ν + (Module.finrank ℝ E : ℝ) / 2) / 2) * ‖u‖ := by ring

private lemma lower_mul_norm_le_norm_maternWeightedFourier {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    maternNormLowerConst (Module.finrank ℝ E) ν a * ‖u‖ ≤
      ‖maternWeightedFourier hν ha u‖ := by
  have hs : 0 ≤ ν + (Module.finrank ℝ E : ℝ) / 2 := by positivity
  have h1 := sqrt_maternWeightLowerConst_mul_norm_toBessel_le hν ha u
  have h2 := PaperLib.RealFracSobolev.norm_le_norm_toBessel hs u
  have hden : 0 < √(1 + (2 * π) ^ (2 * (ν + (Module.finrank ℝ E : ℝ) / 2))) := by positivity
  rw [maternNormLowerConst_def, div_mul_eq_mul_div, div_le_iff₀ hden]
  calc √(maternWeightLowerConst (Module.finrank ℝ E) ν a) * ‖u‖
      ≤ √(maternWeightLowerConst (Module.finrank ℝ E) ν a) *
          (√(1 + (2 * π) ^ (2 * (ν + (Module.finrank ℝ E : ℝ) / 2))) * ‖u.toBessel‖) :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = (√(maternWeightLowerConst (Module.finrank ℝ E) ν a) * ‖u.toBessel‖) *
          √(1 + (2 * π) ^ (2 * (ν + (Module.finrank ℝ E : ℝ) / 2))) := by ring
    _ ≤ ‖maternWeightedFourier hν ha u‖ *
          √(1 + (2 * π) ^ (2 * (ν + (Module.finrank ℝ E : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_right h1 hden.le

/-- Continuous linear embedding `PaperLib.RealFracSobolev E (ν + dim E / 2) →L[ℝ] C₀(E, ℝ)`
sending each Sobolev element to its canonical continuous representative vanishing at infinity. -/
def maternToZeroAtInftyCLM {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2) →L[ℝ] C₀(E, ℝ) :=
  LinearMap.mkContinuous
    { toFun := maternContinuousRep hν ha
      map_add' := maternContinuousRep_add hν ha
      map_smul' := fun c u ↦ maternContinuousRep_smul hν ha c u }
    (maternNormUpperConst (Module.finrank ℝ E) ν a)
    (fun u ↦ (norm_maternContinuousRep_le hν ha u).trans
      (norm_maternWeightedFourier_le_upper_mul_norm hν ha u))

@[simp]
theorem maternToZeroAtInftyCLM_apply {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    maternToZeroAtInftyCLM hν ha u = maternContinuousRep hν ha u := by rfl

/-- Continuous linear embedding `PaperLib.RealFracSobolev E (ν + dim E / 2) →L[ℝ] (E →ᵇ ℝ)` into
bounded continuous functions. -/
def maternToBCFCLM {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2) →L[ℝ] (E →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (maternContinuousRep hν ha u).toBCF
      map_add' := fun u v ↦ by ext x; simp
      map_smul' := fun c u ↦ by ext x; simp }
    (maternNormUpperConst (Module.finrank ℝ E) ν a)
    (fun u ↦ by
      change ‖(maternContinuousRep hν ha u).toBCF‖ ≤ _
      rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (norm_maternContinuousRep_le hν ha u).trans
        (norm_maternWeightedFourier_le_upper_mul_norm hν ha u))

@[simp]
theorem maternToBCFCLM_apply {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) (x : E) :
    maternToBCFCLM hν ha u x = maternContinuousRep hν ha u x := by rfl

end MaternWeightedFourier

/-! ### The Matérn reproducing kernel Hilbert space `Real.MaternRKHS` -/

section MaternRKHSDef

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **Matérn reproducing kernel Hilbert space** of smoothness `ν > 0` and inverse scale `a > 0`
on a finite-dimensional real inner product space `E`, modeled directly on the real fractional
Sobolev space `PaperLib.RealFracSobolev E (ν + dim E / 2)` equipped with the exact spectral inner
product `⟪u, v⟫ = Re ⟪maternWeightedFourier u, maternWeightedFourier v⟫_ℂ`. -/
@[ext]
structure MaternRKHS {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) where
  /-- The underlying real fractional Sobolev element in `H^{ν + dim E / 2}(E; ℝ)`. -/
  toSobolev : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)

end MaternRKHSDef

namespace MaternRKHS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν a : ℝ} {hν : 0 < ν} {ha : 0 < a}

theorem toSobolev_injective : Function.Injective (toSobolev (E := E) (hν := hν) (ha := ha)) :=
  fun _ _ h ↦ MaternRKHS.ext h

instance : Zero (MaternRKHS E hν ha) where zero := ⟨0⟩

instance : Add (MaternRKHS E hν ha) where add u v := ⟨u.toSobolev + v.toSobolev⟩

instance : Neg (MaternRKHS E hν ha) where neg u := ⟨-u.toSobolev⟩

instance : Sub (MaternRKHS E hν ha) where sub u v := ⟨u.toSobolev - v.toSobolev⟩

instance : SMul ℝ (MaternRKHS E hν ha) where smul c u := ⟨c • u.toSobolev⟩

instance : SMul ℕ (MaternRKHS E hν ha) where smul n u := ⟨n • u.toSobolev⟩

instance : SMul ℤ (MaternRKHS E hν ha) where smul n u := ⟨n • u.toSobolev⟩

@[simp] theorem toSobolev_zero : (0 : MaternRKHS E hν ha).toSobolev = 0 := by rfl

@[simp] theorem toSobolev_add (u v : MaternRKHS E hν ha) :
    (u + v).toSobolev = u.toSobolev + v.toSobolev := by rfl

@[simp] theorem toSobolev_neg (u : MaternRKHS E hν ha) : (-u).toSobolev = -u.toSobolev := by rfl

@[simp] theorem toSobolev_sub (u v : MaternRKHS E hν ha) :
    (u - v).toSobolev = u.toSobolev - v.toSobolev := by rfl

@[simp] theorem toSobolev_smul (c : ℝ) (u : MaternRKHS E hν ha) :
    (c • u).toSobolev = c • u.toSobolev := by rfl

/-- Additive commutative group structure on `Real.MaternRKHS E hν ha`. -/
instance instAddCommGroup : AddCommGroup (MaternRKHS E hν ha) :=
  fast_instance% toSobolev_injective.addCommGroup _ toSobolev_zero toSobolev_add toSobolev_neg
    toSobolev_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `Real.MaternRKHS E hν ha`. -/
instance instModuleReal : Module ℝ (MaternRKHS E hν ha) :=
  fast_instance% toSobolev_injective.module ℝ
    { toFun := toSobolev, map_zero' := toSobolev_zero, map_add' := toSobolev_add } toSobolev_smul

/-- The real Hilbert inner product core on `Real.MaternRKHS E hν ha`. -/
abbrev innerCore : InnerProductSpace.Core ℝ (MaternRKHS E hν ha) where
  inner u v := RCLike.re ⟪maternWeightedFourier hν ha u.toSobolev,
    maternWeightedFourier hν ha v.toSobolev⟫_ℂ
  conj_inner_symm u v := by
    simp only [conj_trivial]
    rw [← inner_conj_symm]
    exact Complex.conj_re _
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact sq_nonneg _
  definite u hu := by
    have hnorm0 : ‖maternWeightedFourier hν ha u.toSobolev‖ = 0 := by
      have hsq : ‖maternWeightedFourier hν ha u.toSobolev‖ ^ 2 = 0 := by
        rwa [norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact sq_eq_zero_iff.mp hsq
    have hlow := lower_mul_norm_le_norm_maternWeightedFourier hν ha u.toSobolev
    rw [hnorm0] at hlow
    have hsobolev0 : ‖u.toSobolev‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hlow (maternNormLowerConst_pos _ hν ha))
        (norm_nonneg _)
    exact MaternRKHS.ext (norm_eq_zero.mp hsobolev0)
  add_left u v w := by
    simp only [toSobolev_add, maternWeightedFourier_add, inner_add_left, map_add]
  smul_left u v r := by
    simp only [toSobolev_smul, maternWeightedFourier_smul, inner_smul_left, RCLike.re_to_complex,
      conj_trivial, Complex.conj_ofReal, Complex.re_ofReal_mul]

/-- Normed additive commutative group structure on `Real.MaternRKHS E hν ha`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (MaternRKHS E hν ha) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

/-- Real Hilbert inner product space structure on `Real.MaternRKHS E hν ha`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (MaternRKHS E hν ha) :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

/-- Explicit formula for the inner product on `Real.MaternRKHS E hν ha`. -/
theorem inner_def (u v : MaternRKHS E hν ha) :
    ⟪u, v⟫_ℝ = RCLike.re ⟪maternWeightedFourier hν ha u.toSobolev,
      maternWeightedFourier hν ha v.toSobolev⟫_ℂ := by rfl

/-- The norm on `Real.MaternRKHS E hν ha` equals `‖maternWeightedFourier hν ha u.toSobolev‖`. -/
theorem norm_eq (u : MaternRKHS E hν ha) :
    ‖u‖ = ‖maternWeightedFourier hν ha u.toSobolev‖ := by
  have hsq : ‖u‖ ^ 2 = ‖maternWeightedFourier hν ha u.toSobolev‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_def, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Exact spectral-integral formula for the squared Matérn RKHS norm. -/
theorem norm_sq_eq_integral (u : MaternRKHS E hν ha) :
    ‖u‖ ^ 2 = ∫ ξ : E, (maternCycleSpectralDensity (Module.finrank ℝ E) ν a ξ)⁻¹ *
      ‖u.toSobolev.fourierLp ξ‖ ^ 2 := by
  rw [norm_eq, norm_maternWeightedFourier_sq_eq_integral]

end MaternRKHS

section MaternRKHSSobolevEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν a : ℝ}

/-- Explicit lower norm equivalence between `Real.MaternRKHS E hν ha` and
`PaperLib.RealFracSobolev E (ν + dim E / 2)`. -/
theorem maternNormLowerConst_mul_norm_toSobolev_le {hν : 0 < ν} {ha : 0 < a}
    (u : MaternRKHS E hν ha) :
    maternNormLowerConst (Module.finrank ℝ E) ν a * ‖u.toSobolev‖ ≤ ‖u‖ := by
  rw [MaternRKHS.norm_eq]
  exact lower_mul_norm_le_norm_maternWeightedFourier hν ha u.toSobolev

/-- Explicit upper norm equivalence between `Real.MaternRKHS E hν ha` and
`PaperLib.RealFracSobolev E (ν + dim E / 2)`. -/
theorem norm_le_maternNormUpperConst_mul_norm_toSobolev {hν : 0 < ν} {ha : 0 < a}
    (u : MaternRKHS E hν ha) :
    ‖u‖ ≤ maternNormUpperConst (Module.finrank ℝ E) ν a * ‖u.toSobolev‖ := by
  rw [MaternRKHS.norm_eq]
  exact norm_maternWeightedFourier_le_upper_mul_norm hν ha u.toSobolev

/-- Canonical continuous linear equivalence `Real.MaternRKHS E hν ha ≃L[ℝ]
PaperLib.RealFracSobolev E (ν + dim E / 2)`. -/
def maternRKHSToSobolevCLE (hν : 0 < ν) (ha : 0 < a) :
    MaternRKHS E hν ha ≃L[ℝ] PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2) :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := MaternRKHS.toSobolev
      invFun := MaternRKHS.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (maternNormLowerConst (Module.finrank ℝ E) ν a)⁻¹
    (maternNormUpperConst (Module.finrank ℝ E) ν a)
    (fun u ↦ by
      have hpos := maternNormLowerConst_pos (Module.finrank ℝ E) hν ha
      have hlow := maternNormLowerConst_mul_norm_toSobolev_le u
      calc ‖u.toSobolev‖ = (maternNormLowerConst (Module.finrank ℝ E) ν a)⁻¹ *
            (maternNormLowerConst (Module.finrank ℝ E) ν a * ‖u.toSobolev‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ ≤ (maternNormLowerConst (Module.finrank ℝ E) ν a)⁻¹ * ‖u‖ :=
            mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hpos.le))
    (fun u ↦ norm_le_maternNormUpperConst_mul_norm_toSobolev
      (MaternRKHS.mk (hν := hν) (ha := ha) u))

@[simp]
theorem maternRKHSToSobolevCLE_apply {hν : 0 < ν} {ha : 0 < a} (u : MaternRKHS E hν ha) :
    maternRKHSToSobolevCLE hν ha u = u.toSobolev := by rfl

@[simp]
theorem maternRKHSToSobolevCLE_symm_apply {hν : 0 < ν} {ha : 0 < a}
    (u : PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2)) :
    ((maternRKHSToSobolevCLE hν ha).symm u).toSobolev = u := by rfl

/-- `Real.MaternRKHS E hν ha` is a complete real Hilbert space. -/
instance MaternRKHS.instCompleteSpace {hν : 0 < ν} {ha : 0 < a} :
    CompleteSpace (MaternRKHS E hν ha) := by
  let e := maternRKHSToSobolevCLE (E := E) hν ha
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
  refine ⟨e.symm v, ?_⟩
  refine ((e.symm.continuous.tendsto v).comp hv).congr fun n ↦ ?_
  exact e.symm_apply_apply (u n)

/-- Continuous point evaluation at `x : E` on `Real.MaternRKHS E hν ha`. -/
def maternEvalCLM {hν : 0 < ν} {ha : 0 < a} (x : E) : MaternRKHS E hν ha →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ maternContinuousRep hν ha u.toSobolev x
      map_add' := fun u v ↦ by simp [MaternRKHS.toSobolev_add, maternContinuousRep_add]
      map_smul' := fun c u ↦ by simp [MaternRKHS.toSobolev_smul, maternContinuousRep_smul] }
    1 (fun u ↦ by
      rw [one_mul, Real.norm_eq_abs, MaternRKHS.norm_eq]
      exact abs_maternContinuousRep_le hν ha u.toSobolev x)

@[simp]
theorem maternEvalCLM_apply {hν : 0 < ν} {ha : 0 < a} (x : E) (u : MaternRKHS E hν ha) :
    maternEvalCLM x u = maternContinuousRep hν ha u.toSobolev x := by rfl

/-- Reproducing kernel Hilbert space structure `RKHS ℝ (MaternRKHS E hν ha) E ℝ` given by the
canonical continuous representative `Real.maternContinuousRep`. -/
instance MaternRKHS.instRKHS {hν : 0 < ν} {ha : 0 < a} :
    RKHS ℝ (MaternRKHS E hν ha) E ℝ where
  coeCLM := ContinuousLinearMap.pi fun x ↦ maternEvalCLM (hν := hν) (ha := ha) x
  coeCLM_injective := fun u v huv ↦ by
    apply MaternRKHS.ext
    apply maternContinuousRep_injective hν ha
    ext x
    exact congrFun huv x

/-- Pointwise evaluation of `u : Real.MaternRKHS E hν ha` equals its canonical continuous
representative `maternContinuousRep hν ha u.toSobolev x`. -/
theorem maternRKHS_apply {hν : 0 < ν} {ha : 0 < a} (u : MaternRKHS E hν ha) (x : E) :
    u x = maternContinuousRep hν ha u.toSobolev x := by
  change (RKHS.coeCLM ℝ u) x = _
  simp [RKHS.coeCLM]

/-- The underlying `L²` function `u.toSobolev.toLp` agrees almost everywhere with `u : E → ℝ`. -/
theorem maternRKHS_toLp_ae_eq {hν : 0 < ν} {ha : 0 < a} (u : MaternRKHS E hν ha) :
    u.toSobolev.toLp =ᵐ[volume] u := by
  filter_upwards [toLp_ae_eq_maternContinuousRep hν ha u.toSobolev] with x hx
  rw [hx, maternRKHS_apply]

/-- Every element of `Real.MaternRKHS E hν ha` is a continuous function on `E`. -/
theorem continuous_maternRKHS {hν : 0 < ν} {ha : 0 < a} (u : MaternRKHS E hν ha) :
    Continuous (u : E → ℝ) := by
  have heq : (u : E → ℝ) = maternContinuousRep hν ha u.toSobolev :=
    funext fun x ↦ maternRKHS_apply u x
  rw [heq]
  exact (maternContinuousRep hν ha u.toSobolev).continuous

end MaternRKHSSobolevEquiv

/-! ### Explicit Matérn reproducing kernel elements and exact kernel identification -/

section MaternReproducingKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν a : ℝ}

private lemma memLp_maternCorrelation_sub (hν : 0 < ν) (ha : 0 < a) (y : E) :
    MemLp (fun x : E ↦ maternCorrelation ν a (x - y)) 2 volume := by
  have hint : Integrable (fun x : E ↦ maternCorrelation ν a (x - y)) volume :=
    (integrable_maternCorrelation (E := E) hν ha).comp_sub_right y
  refine memLp_two_iff_integrable_sq hint.aestronglyMeasurable |>.mpr ?_
  refine hint.mono' (hint.aestronglyMeasurable.pow 2) (.of_forall fun x ↦ ?_)
  have hpos := maternCorrelation_pos hν ha (x - y)
  have hle1 := maternCorrelation_le_one hν ha (x - y)
  change ‖maternCorrelation ν a (x - y) ^ 2‖ ≤ maternCorrelation ν a (x - y)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_left hpos.le hle1

private lemma fourier_maternCorrelation_sub (hν : 0 < ν) (ha : 0 < a) (y ξ : E) :
    𝓕 (fun x : E ↦ (maternCorrelation ν a (x - y) : ℂ)) ξ =
      Real.fourierChar (-⟪y, ξ⟫_ℝ) •
        (maternCycleSpectralDensity (Module.finrank ℝ E) ν a ξ : ℂ) := by
  rw [Real.fourier_eq, ← fourier_maternCorrelation_eq_maternCycleSpectralDensity hν ha ξ,
    Real.fourier_eq, Circle.smul_def, smul_eq_mul, ← integral_const_mul,
    ← integral_add_right_eq_self _ y]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  simp only [add_sub_cancel_right]
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
  congr 1
  rw [inner_add_left]
  push_cast
  ring

private lemma fourierLp_maternCorrelation_sub_ae (hν : 0 < ν) (ha : 0 < a) (y : E) :
    (𝓕 (Complex.ofRealCLM.compLp ((memLp_maternCorrelation_sub hν ha y).toLp _)) :
      Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ Real.fourierChar (-⟪y, ξ⟫_ℝ) •
        (maternCycleSpectralDensity (Module.finrank ℝ E) ν a ξ : ℂ) := by
  set kLp : Lp ℝ 2 (volume : Measure E) := (memLp_maternCorrelation_sub hν ha y).toLp _
  set kc : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp kLp
  have hint_c : Integrable (fun x : E ↦ (maternCorrelation ν a (x - y) : ℂ)) volume :=
    ((integrable_maternCorrelation (E := E) hν ha).comp_sub_right y).ofReal
  have hkc_ae : (kc : E → ℂ) =ᵐ[volume] fun x : E ↦ (maternCorrelation ν a (x - y) : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp kLp,
      (memLp_maternCorrelation_sub hν ha y).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, Complex.ofRealCLM_apply]
  have hcont : Continuous (fun ξ : E ↦ Real.fourierChar (-⟪y, ξ⟫_ℝ) •
      (maternCycleSpectralDensity (Module.finrank ℝ E) ν a ξ : ℂ)) :=
    (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id).neg).smul
      (Complex.continuous_ofReal.comp (continuous_maternCycleSpectralDensity _ ν ha))
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 kc) hcont.locallyIntegrable fun φ ↦ ?_
  rw [← Lp.fourier_toTemperedDistribution_eq kc,
    Lp.fourier_toTemperedDistribution_apply kc hint_c hkc_ae φ]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [fourier_maternCorrelation_sub hν ha y ξ]

private lemma memSobolev_maternCorrelation_sub (hν : 0 < ν) (ha : 0 < a) (y : E) :
    TemperedDistribution.MemSobolev (ν + (Module.finrank ℝ E : ℝ) / 2) 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp
        ((memLp_maternCorrelation_sub hν ha y).toLp _))) := by
  set d : ℕ := Module.finrank ℝ E
  set s : ℝ := ν + (d : ℝ) / 2
  rw [PaperLib.RealFracSobolev.memSobolev_iff_memLp_japaneseBracket_smul_fourier]
  have hF_ae := fourierLp_maternCorrelation_sub_ae hν ha y
  let wF : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
    (Real.fourierChar (-⟪y, ξ⟫_ℝ) • (maternCycleSpectralDensity d ν a ξ : ℂ))
  have hjb_meas : AEStronglyMeasurable wF volume :=
    (Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne')).aestronglyMeasurable.smul
      ((Real.continuous_fourierChar.comp (continuous_const.inner continuous_id).neg).smul
        (Complex.continuous_ofReal.comp
          (continuous_maternCycleSpectralDensity d ν ha))).aestronglyMeasurable
  have hmem : MemLp wF 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hjb_meas).mpr ?_
    refine ((integrable_maternCycleSpectralDensity (E := E) hν ha).const_mul
      (maternWeightLowerConst d ν a)⁻¹).mono' (hjb_meas.norm.pow 2) (.of_forall fun ξ ↦ ?_)
    have hfpos := maternCycleSpectralDensity_pos d hν ha ξ
    have hlow := maternWeightLowerConst_mul_le_inv_maternCycleSpectralDensity d hν ha ξ
    have hcpos := maternWeightLowerConst_pos d hν ha
    have hjb_le : (1 + ‖ξ‖ ^ 2) ^ s ≤
        (maternWeightLowerConst d ν a)⁻¹ * (maternCycleSpectralDensity d ν a ξ)⁻¹ := by
      calc (1 + ‖ξ‖ ^ 2) ^ s = (maternWeightLowerConst d ν a)⁻¹ *
            (maternWeightLowerConst d ν a * (1 + ‖ξ‖ ^ 2) ^ s) := by
            rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
        _ ≤ (maternWeightLowerConst d ν a)⁻¹ * (maternCycleSpectralDensity d ν a ξ)⁻¹ :=
            mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hcpos.le)
    change ‖‖wF ξ‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [wF]
    rw [Circle.smul_def, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, Circle.norm_coe, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg hfpos.le, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show s / 2 * (2 : ℕ) = s by norm_num]
    calc (1 + ‖ξ‖ ^ 2) ^ s * maternCycleSpectralDensity d ν a ξ ^ 2
        ≤ ((maternWeightLowerConst d ν a)⁻¹ * (maternCycleSpectralDensity d ν a ξ)⁻¹) *
            maternCycleSpectralDensity d ν a ξ ^ 2 :=
          mul_le_mul_of_nonneg_right hjb_le (sq_nonneg _)
      _ = (maternWeightLowerConst d ν a)⁻¹ * maternCycleSpectralDensity d ν a ξ := by
          field_simp [hfpos.ne']
  refine hmem.ae_eq ?_
  filter_upwards [hF_ae] with ξ hξ
  dsimp only [wF]; rw [hξ]

/-- The explicit Matérn reproducing kernel vector `x ↦ M_{ν, a}(x - y)` as an element of
`Real.MaternRKHS E hν ha`. -/
def maternKerElem (hν : 0 < ν) (ha : 0 < a) (y : E) : MaternRKHS E hν ha :=
  ⟨⟨(memLp_maternCorrelation_sub hν ha y).toLp _, memSobolev_maternCorrelation_sub hν ha y⟩⟩

/-- Almost-everywhere `L²` formula for `Real.maternKerElem`. -/
theorem maternKerElem_toLp_ae (hν : 0 < ν) (ha : 0 < a) (y : E) :
    (maternKerElem hν ha y).toSobolev.toLp =ᵐ[volume]
      fun x : E ↦ maternCorrelation ν a (x - y) :=
  (memLp_maternCorrelation_sub hν ha y).coeFn_toLp

/-- Almost-everywhere `L²` Fourier transform of `Real.maternKerElem`. -/
theorem maternKerElem_fourierLp_ae (hν : 0 < ν) (ha : 0 < a) (y : E) :
    (maternKerElem hν ha y).toSobolev.fourierLp =ᵐ[volume]
      fun ξ : E ↦ Real.fourierChar (-⟪y, ξ⟫_ℝ) •
        (maternCycleSpectralDensity (Module.finrank ℝ E) ν a ξ : ℂ) := by
  rw [PaperLib.RealFracSobolev.fourierLp_def]
  exact fourierLp_maternCorrelation_sub_ae hν ha y

/-- Pointwise evaluation of `Real.maternKerElem hν ha y` equals `maternCorrelation ν a (x - y)`. -/
@[simp]
theorem maternKerElem_apply (hν : 0 < ν) (ha : 0 < a) (y x : E) :
    maternKerElem hν ha y x = maternCorrelation ν a (x - y) := by
  have hcont1 : Continuous (maternKerElem hν ha y : E → ℝ) := continuous_maternRKHS _
  have hcont2 : Continuous (fun z : E ↦ maternCorrelation ν a (z - y)) :=
    (continuous_maternCorrelation hν ha).comp (continuous_id.sub continuous_const)
  have hae : (maternKerElem hν ha y : E → ℝ) =ᵐ[volume]
      fun z : E ↦ maternCorrelation ν a (z - y) :=
    (maternRKHS_toLp_ae_eq (maternKerElem hν ha y)).symm.trans (maternKerElem_toLp_ae hν ha y)
  exact congrFun ((Continuous.ae_eq_iff_eq (volume : Measure E) hcont1 hcont2).mp hae) x

/-- **Exact reproducing property** of `Real.maternKerElem`: `⟪maternKerElem hν ha y, u⟫_ℝ = u y`
for every `u : Real.MaternRKHS E hν ha` and `y : E`. -/
theorem inner_maternKerElem_left {hν : 0 < ν} {ha : 0 < a} (y : E) (u : MaternRKHS E hν ha) :
    ⟪maternKerElem hν ha y, u⟫_ℝ = u y := by
  set d : ℕ := Module.finrank ℝ E
  rw [MaternRKHS.inner_def, L2.inner_def, RCLike.re_to_complex, maternRKHS_apply,
    maternContinuousRep_apply, Real.fourierInv_eq]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [maternWeightedFourier_ae hν ha (maternKerElem hν ha y).toSobolev,
    maternWeightedFourier_ae hν ha u.toSobolev, maternKerElem_fourierLp_ae hν ha y]
    with ξ hk hu hfk
  rw [hk, hu, hfk]
  have hfpos := maternCycleSpectralDensity_pos d hν ha ξ
  have hsq : √(maternCycleSpectralDensity d ν a ξ)⁻¹ *
      √(maternCycleSpectralDensity d ν a ξ)⁻¹ =
      (maternCycleSpectralDensity d ν a ξ)⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.mpr hfpos.le)
  have hstar_fc : starRingEnd ℂ (Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) =
      (Real.fourierChar ⟪ξ, y⟫_ℝ : ℂ) := by
    rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, real_inner_comm]
    push_cast; ring
  simp only [RCLike.inner_apply, Complex.real_smul, Circle.smul_def, smul_eq_mul, map_mul,
    Complex.conj_ofReal, hstar_fc]
  have hcancel : (((√(maternCycleSpectralDensity d ν a ξ)⁻¹ : ℝ) : ℂ) *
      ((√(maternCycleSpectralDensity d ν a ξ)⁻¹ : ℝ) : ℂ) *
      (maternCycleSpectralDensity d ν a ξ : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, hsq, ← Complex.ofReal_mul, inv_mul_cancel₀ hfpos.ne',
      Complex.ofReal_one]
  linear_combination (Real.fourierChar ⟪ξ, y⟫_ℝ : ℂ) * u.toSobolev.fourierLp ξ * hcancel

/-- `RKHS.kerFun (MaternRKHS E hν ha) y 1` equals `maternKerElem hν ha y`. -/
theorem kerFun_maternRKHS_one (hν : 0 < ν) (ha : 0 < a) (y : E) :
    RKHS.kerFun (MaternRKHS E hν ha) y 1 = maternKerElem hν ha y := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [RKHS.kerFun_inner, inner_maternKerElem_left, RCLike.inner_apply, conj_trivial, mul_one]

/-- **Exact reproducing kernel identity**: the scalar reproducing kernel of
`Real.MaternRKHS E hν ha` is `maternCorrelation ν a (x - y)`. -/
@[simp]
theorem kernel_maternRKHS_one (hν : 0 < ν) (ha : 0 < a) (x y : E) :
    RKHS.kernel (MaternRKHS E hν ha) x y 1 = maternCorrelation ν a (x - y) := by
  rw [← RKHS.kerFun_apply, kerFun_maternRKHS_one, maternKerElem_apply]

/-- Operator-valued reproducing kernel identity for `Real.MaternRKHS E hν ha`. -/
theorem kernel_maternRKHS (hν : 0 < ν) (ha : 0 < a) :
    RKHS.kernel (MaternRKHS E hν ha) =
      TauCeti.positiveDefiniteKernelOperator (maternKernel ν a) := by
  ext x y
  simp [TauCeti.positiveDefiniteKernelOperator_apply, maternKernel_def]

/-- The real two-point Matérn kernel `maternKernel ν a` is positive semidefinite on `E`. -/
theorem posSemidef_maternKernel {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    Matrix.PosSemidef (maternKernel ν a : E → E → ℝ) :=
  (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (H := MaternRKHS E hν ha)
    (fun x y ↦ kernel_maternRKHS_one hν ha x y)).1

/-- Every kernel element `maternKerElem hν ha y` has unit norm in `Real.MaternRKHS E hν ha`. -/
@[simp]
theorem norm_maternKerElem (hν : 0 < ν) (ha : 0 < a) (y : E) :
    ‖maternKerElem hν ha y‖ = 1 := by
  have hsq : ‖maternKerElem hν ha y‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_maternKerElem_left, maternKerElem_apply, sub_self,
      maternCorrelation_zero]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (maternKerElem hν ha y)])

/-- `Real.MaternRKHS E hν ha` is always nontrivial. -/
instance MaternRKHS.instNontrivial {hν : 0 < ν} {ha : 0 < a} :
    Nontrivial (MaternRKHS E hν ha) :=
  ⟨⟨maternKerElem hν ha 0, 0, fun h ↦ by
    have hnorm := congrArg (fun f : MaternRKHS E hν ha ↦ ‖f‖) h
    simp at hnorm⟩⟩

end MaternReproducingKernel

/-! ### Arbitrary, scaled, Bessel-form, and restricted Matérn RKHS equivalences -/

section ScaledAndRestrictedRKHS

/-- **Positive scalar kernel rescaling**: if two complete real scalar RKHSs `H₁` and `H₂` on `X`
satisfy `RKHS.kernel H₂ x y 1 = c * RKHS.kernel H₁ x y 1` for `0 < c`, then there exists a
function-preserving continuous linear equivalence `e : H₁ ≃L[ℝ] H₂` scaling norms by `(√c)⁻¹`. -/
theorem exists_continuousLinearEquiv_of_kernel_eq_smul {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ X ℝ]
    {c : ℝ} (hc : 0 < c)
    (hker : ∀ x y : X, RKHS.kernel H₂ x y 1 = c * RKHS.kernel H₁ x y 1) :
    ∃ e : H₁ ≃L[ℝ] H₂, (∀ f x, e f x = f x) ∧ ∀ f, ‖e f‖ = (√c)⁻¹ * ‖f‖ := by
  have hker_eq : RKHS.kernel H₂ = c • RKHS.kernel H₁ := by
    ext x y; simpa [Matrix.smul_apply] using hker x y
  have hpsd12 : (((√c)⁻¹ : ℝ) ^ 2 • RKHS.kernel H₂ - RKHS.kernel H₁).PosSemidef := by
    rw [hker_eq, smul_smul, inv_pow, Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne', one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  have hpsd21 : ((√c : ℝ) ^ 2 • RKHS.kernel H₁ - RKHS.kernel H₂).PosSemidef := by
    rw [hker_eq, Real.sq_sqrt hc.le, sub_self]; exact Matrix.PosSemidef.zero
  obtain ⟨T, hT_coe, hT_norm⟩ :=
    (RKHS.exists_clm_coe_eq_and_norm_le_iff_posSemidef (inv_nonneg.mpr (Real.sqrt_nonneg c))).mpr
      hpsd12
  obtain ⟨S, hS_coe, hS_norm⟩ :=
    (RKHS.exists_clm_coe_eq_and_norm_le_iff_posSemidef (Real.sqrt_nonneg c)).mpr hpsd21
  have hleft : Function.LeftInverse S T := fun f ↦ RKHS.ext fun x ↦ by rw [hS_coe, hT_coe]
  have hright : Function.RightInverse S T := fun g ↦ RKHS.ext fun x ↦ by rw [hT_coe, hS_coe]
  let e : H₁ ≃L[ℝ] H₂ := ContinuousLinearEquiv.ofContinuousLinearMap T S
    (ContinuousLinearMap.ext hright) (ContinuousLinearMap.ext hleft)
  refine ⟨e, fun f x ↦ hT_coe f x, fun f ↦ ?_⟩
  have hle1 : ‖T f‖ ≤ (√c)⁻¹ * ‖f‖ :=
    (T.le_opNorm f).trans (mul_le_mul_of_nonneg_right hT_norm (norm_nonneg f))
  have hle2 : ‖f‖ ≤ √c * ‖T f‖ := by
    calc ‖f‖ = ‖S (T f)‖ := by rw [hleft f]
      _ ≤ ‖S‖ * ‖T f‖ := S.le_opNorm _
      _ ≤ √c * ‖T f‖ := mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _)
  have hsqrt_pos : 0 < √c := Real.sqrt_pos.mpr hc
  have hge : (√c)⁻¹ * ‖f‖ ≤ ‖T f‖ := by
    calc (√c)⁻¹ * ‖f‖ ≤ (√c)⁻¹ * (√c * ‖T f‖) :=
          mul_le_mul_of_nonneg_left hle2 (inv_nonneg.mpr hsqrt_pos.le)
      _ = ‖T f‖ := by rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  exact le_antisymm hle1 hge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Sobolev equivalence for any (possibly scaled) Matérn RKHS**: if `H` is any complete real
scalar RKHS on `E` whose kernel satisfies `RKHS.kernel H x y 1 = c * M_{ν, a}(x - y)` for
`c > 0`, `ν > 0`, `a > 0`, then `H` is continuously linearly equivalent to
`PaperLib.RealFracSobolev E (ν + dim E / 2)`, preserving continuous representatives and satisfying
explicit two-sided norm bounds. -/
theorem exists_continuousLinearEquiv_realFracSobolev_of_kernel_eq_mul_matern
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    {c ν a : ℝ} (hc : 0 < c) (hν : 0 < ν) (ha : 0 < a)
    (hker : ∀ x y : E, RKHS.kernel H x y 1 = c * maternCorrelation ν a (x - y)) :
    ∃ e : H ≃L[ℝ] PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2),
      (∀ (f : H) (x : E), f x = maternContinuousRep hν ha (e f) x) ∧
      (∀ f : H, (√c)⁻¹ * maternNormLowerConst (Module.finrank ℝ E) ν a * ‖e f‖ ≤ ‖f‖) ∧
      (∀ f : H, ‖f‖ ≤ (√c)⁻¹ * maternNormUpperConst (Module.finrank ℝ E) ν a * ‖e f‖) := by
  obtain ⟨e₁, he₁_coe, he₁_norm⟩ :=
    exists_continuousLinearEquiv_of_kernel_eq_smul (H₁ := MaternRKHS E hν ha) (H₂ := H) hc
      fun x y ↦ by rw [hker, kernel_maternRKHS_one]
  let e : H ≃L[ℝ] PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2) :=
    e₁.symm.trans (maternRKHSToSobolevCLE hν ha)
  have hnorm_symm : ∀ f : H, ‖f‖ = (√c)⁻¹ * ‖e₁.symm f‖ := fun f ↦ by
    simpa using he₁_norm (e₁.symm f)
  refine ⟨e, fun f x ↦ ?_, fun f ↦ ?_, fun f ↦ ?_⟩
  · have hcoe := he₁_coe (e₁.symm f) x
    simp only [ContinuousLinearEquiv.apply_symm_apply] at hcoe
    change f x = maternContinuousRep hν ha (e₁.symm f).toSobolev x
    rw [← maternRKHS_apply, hcoe]
  · rw [hnorm_symm f, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (maternNormLowerConst_mul_norm_toSobolev_le (e₁.symm f)) (inv_nonneg.mpr (Real.sqrt_nonneg c))
  · rw [hnorm_symm f, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (norm_le_maternNormUpperConst_mul_norm_toSobolev (e₁.symm f))
      (inv_nonneg.mpr (Real.sqrt_nonneg c))

/-- The unnormalized **Bessel-form Matérn kernel** `(a ‖x - y‖)^ν K_ν(a ‖x - y‖)` (extended
continuously to `Γ(ν) / 2^(1 - ν)` on the diagonal `x = y`), commonly used in Sobolev RKHS and
statistical learning literature. -/
def besselMaternKernel {F : Type*} [NormedAddCommGroup F] (ν a : ℝ) (x y : F) : ℝ :=
  if ‖x - y‖ = 0 then Gamma ν / 2 ^ (1 - ν)
  else (a * ‖x - y‖) ^ ν * besselK ν (a * ‖x - y‖)

/-- Definitional formula for `Real.besselMaternKernel`. -/
theorem besselMaternKernel_def {F : Type*} [NormedAddCommGroup F] (ν a : ℝ) (x y : F) :
    besselMaternKernel ν a x y =
      if ‖x - y‖ = 0 then Gamma ν / 2 ^ (1 - ν)
      else (a * ‖x - y‖) ^ ν * besselK ν (a * ‖x - y‖) := by rfl

/-- Exact scaling relation between `Real.besselMaternKernel` and `Real.maternCorrelation`. -/
theorem besselMaternKernel_eq_mul_maternCorrelation {F : Type*} [NormedAddCommGroup F]
    {ν : ℝ} (hν : 0 < ν) (a : ℝ) (x y : F) :
    besselMaternKernel ν a x y = (Gamma ν / 2 ^ (1 - ν)) * maternCorrelation ν a (x - y) := by
  rw [besselMaternKernel_def]
  by_cases hxy : x = y
  · simp [hxy]
  · have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hnorm : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr hsub
    simp only [hnorm, ↓reduceIte, maternCorrelation_of_ne_zero ν a hsub]
    have hγ : Gamma ν ≠ 0 := (Gamma_pos_of_pos hν).ne'
    have h2 : (2 : ℝ) ^ (1 - ν) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
    field_simp [hγ, h2]

/-- **Sobolev equivalence for the unnormalized Bessel-form Matérn RKHS**: any complete real scalar
RKHS `H` on `E` with kernel `Real.besselMaternKernel ν a` (`ν > 0`, `a > 0`) is norm-equivalently
isomorphic to `PaperLib.RealFracSobolev E (ν + dim E / 2)`. -/
theorem exists_continuousLinearEquiv_realFracSobolev_of_kernel_eq_besselMatern
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (hker : ∀ x y : E, RKHS.kernel H x y 1 = besselMaternKernel ν a x y) :
    ∃ e : H ≃L[ℝ] PaperLib.RealFracSobolev E (ν + (Module.finrank ℝ E : ℝ) / 2),
      (∀ (f : H) (x : E), f x = maternContinuousRep hν ha (e f) x) ∧
      (∀ f : H, (√(Gamma ν / 2 ^ (1 - ν)))⁻¹ *
        maternNormLowerConst (Module.finrank ℝ E) ν a * ‖e f‖ ≤ ‖f‖) ∧
      (∀ f : H, ‖f‖ ≤ (√(Gamma ν / 2 ^ (1 - ν)))⁻¹ *
        maternNormUpperConst (Module.finrank ℝ E) ν a * ‖e f‖) := by
  have hc : 0 < Gamma ν / 2 ^ (1 - ν) :=
    div_pos (Gamma_pos_of_pos hν) (rpow_pos_of_pos two_pos _)
  exact exists_continuousLinearEquiv_realFracSobolev_of_kernel_eq_mul_matern hc hν ha
    fun x y ↦ (hker x y).trans (besselMaternKernel_eq_mul_maternCorrelation hν a x y)

/-- **Subset restriction equivalence for any (possibly scaled) Matérn RKHS**: if `T ⊆ E` and `H` is
a complete real scalar RKHS on `T` with kernel `(x, y) ↦ c * M_{ν, a}(x - y)` (`c > 0`), then `H`
is continuously linearly equivalent to `RKHS.RestrictSpace (MaternRKHS E hν ha) T`, preserving
functions on `T` and scaling norms by `√c`. -/
theorem exists_continuousLinearEquiv_restrictSpace_of_kernel_eq_mul_matern
    {T : Set E} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H T ℝ] {c ν a : ℝ} (hc : 0 < c) (hν : 0 < ν) (ha : 0 < a)
    (hker : ∀ x y : T, RKHS.kernel H x y 1 = c * maternCorrelation ν a (x.val - y.val)) :
    ∃ e : H ≃L[ℝ] RKHS.RestrictSpace (MaternRKHS E hν ha) T,
      (∀ (f : H) (x : T), e f x = f x) ∧ ∀ f : H, ‖e f‖ = √c * ‖f‖ := by
  obtain ⟨e₁, he₁_coe, he₁_norm⟩ :=
    exists_continuousLinearEquiv_of_kernel_eq_smul
      (H₁ := RKHS.RestrictSpace (MaternRKHS E hν ha) T) (H₂ := H) hc fun x y ↦ by
        rw [hker, RKHS.kernel_pullbackSpace, kernel_maternRKHS_one]
  refine ⟨e₁.symm, fun f x ↦ ?_, fun f ↦ ?_⟩
  · simpa using (he₁_coe (e₁.symm f) x).symm
  · have h := he₁_norm (e₁.symm f)
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h
    have hsqrt_pos : 0 < √c := Real.sqrt_pos.mpr hc
    calc ‖e₁.symm f‖ = √c * ((√c)⁻¹ * ‖e₁.symm f‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
      _ = √c * ‖f‖ := by rw [← h]

end ScaledAndRestrictedRKHS

/-! ### Concrete 1D witnesses (`d = 1`, `ν = 1 / 2`) -/

section ConcreteWitnesses

/-- Concrete 1D witness (`d = 1`, `ν = 1 / 2`): on `EuclideanSpace ℝ (Fin 1)` with `a > 0` and
center `y`, the exponential kernel function `x ↦ exp (-a * ‖x - y‖)` lies in
`PaperLib.RealFracSobolev (EuclideanSpace ℝ (Fin 1)) 1` (since `1 / 2 + 1 / 2 = 1`), realized as the
unit-norm Matérn kernel vector `maternKerElem` with explicit two-sided Sobolev norm bounds. -/
theorem maternKerElem_one_half_euclideanSpace_one_witness {a : ℝ} (ha : 0 < a)
    (y : EuclideanSpace ℝ (Fin 1)) :
    let hν : (0 : ℝ) < 1 / 2 := by norm_num
    let u : MaternRKHS (EuclideanSpace ℝ (Fin 1)) hν ha := maternKerElem hν ha y
    (∀ x : EuclideanSpace ℝ (Fin 1), u x = exp (-a * ‖x - y‖)) ∧
    ‖u‖ = 1 ∧
    u.toSobolev.toLp =ᵐ[volume] (fun x : EuclideanSpace ℝ (Fin 1) ↦ exp (-a * ‖x - y‖)) ∧
    maternNormLowerConst 1 (1 / 2) a * ‖u.toSobolev‖ ≤ 1 ∧
    1 ≤ maternNormUpperConst 1 (1 / 2) a * ‖u.toSobolev‖ := by
  intro hν u
  have h1 : ∀ x : EuclideanSpace ℝ (Fin 1), u x = exp (-a * ‖x - y‖) := fun x ↦ by
    dsimp [u]; rw [maternKerElem_apply, maternCorrelation_one_half ha]
  have h2 : ‖u‖ = 1 := norm_maternKerElem hν ha y
  have h3 : u.toSobolev.toLp =ᵐ[volume] fun x : EuclideanSpace ℝ (Fin 1) ↦ exp (-a * ‖x - y‖) := by
    filter_upwards [maternRKHS_toLp_ae_eq u] with x hx
    rw [hx, h1 x]
  have h4 : maternNormLowerConst 1 (1 / 2) a * ‖u.toSobolev‖ ≤ 1 := by
    simpa [finrank_euclideanSpace_fin, h2] using maternNormLowerConst_mul_norm_toSobolev_le u
  have h5 : 1 ≤ maternNormUpperConst 1 (1 / 2) a * ‖u.toSobolev‖ := by
    simpa [finrank_euclideanSpace_fin, h2] using norm_le_maternNormUpperConst_mul_norm_toSobolev u
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Non-degeneracy witness on `EuclideanSpace ℝ (Fin 1)`: distinct centers `y₁ ≠ y₂` produce
distinct Matérn kernel elements at `ν = 1 / 2`, `a > 0`. -/
theorem maternKerElem_one_half_ne_of_ne {a : ℝ} (ha : 0 < a)
    {y₁ y₂ : EuclideanSpace ℝ (Fin 1)} (hne : y₁ ≠ y₂) :
    maternKerElem (by norm_num : (0 : ℝ) < 1 / 2) ha y₁ ≠
      maternKerElem (by norm_num : (0 : ℝ) < 1 / 2) ha y₂ := by
  intro heq
  have hval := congrArg (fun f : MaternRKHS (EuclideanSpace ℝ (Fin 1)) _ ha ↦ f y₁) heq
  rw [maternKerElem_apply, maternKerElem_apply, sub_self, maternCorrelation_zero,
    maternCorrelation_one_half ha] at hval
  have hpos : 0 < a * ‖y₁ - y₂‖ := mul_pos ha (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hlt : exp (-a * ‖y₁ - y₂‖) < 1 := by
    rw [neg_mul, exp_lt_one_iff]; linarith
  linarith

end ConcreteWitnesses

end Real

end

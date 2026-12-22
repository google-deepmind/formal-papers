module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Statistics.Estimation.JamesStein.SteinRisk
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Covariance-Weighted Gaussian Stein Identity and Inverse-Norm Bounds

This module establishes the covariance-weighted multivariate Gaussian Stein integration-by-parts
identity together with inverse-norm integrability and Jensen lower bounds for anisotropic
multivariate Gaussian laws `multivariateGaussian μ V` on `EuclideanSpace ℝ ι`.

## Main declarations

- **Centered second moment & covariance-weighted Stein IBP (`PaperLib.ProbabilityTheory`)**:
  `PaperLib.ProbabilityTheory.integral_norm_sub_sq_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.integral_sub_mul_eq_integral_fderiv_multivariateGaussian_cov_of_bound`
  (and `..._cov`, `sum_integral_sub_mul_eq_integral_fderiv_multivariateGaussian_cov`).
- **Inverse-norm integrability & Jensen lower bounds (`PaperLib.ProbabilityTheory`)**:
  `PaperLib.ProbabilityTheory.integrable_inv_norm_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.integral_inv_norm_ge_inv_norm_add_sqrt_trace`,
  `PaperLib.ProbabilityTheory.integral_inv_norm_ge_inv_norm_add_sqrt_card_mul`.

## References

* S. B. Kologrivova, E. A. Pchelintsev, *Improved parameter estimation for a family of
  exponential distributions*, arXiv:2308.02641 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

private lemma inv_norm_le_sqrt_two_div_two_mul_rpow {u v R : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hR : 0 < R) (hsum : u ^ 2 + v ^ 2 ≤ R ^ 2) :
    R⁻¹ ≤ (Real.sqrt 2 / 2) * (u ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ))) := by
  have h0 : (u ^ (1 / 2 : ℝ)) ^ 2 = u := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu.le]; norm_num
  have h1 : (v ^ (1 / 2 : ℝ)) ^ 2 = v := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hv.le]; norm_num
  have hamgm : 2 * (u ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ)) ≤ u + v := by
    nlinarith [sq_nonneg (u ^ (1 / 2 : ℝ) - v ^ (1 / 2 : ℝ))]
  have hcs : u + v ≤ Real.sqrt 2 * R := (abs_le_of_sq_le_sq' (by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg (u - v), hsum])
      (by positivity)).2
  have hinv := inv_anti₀ (by positivity) (hamgm.trans hcs)
  rw [mul_inv] at hinv
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  calc R⁻¹ = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * R⁻¹) := by field_simp [hsqrt_ne]
    _ ≤ Real.sqrt 2 * (2 * (u ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg 2)
    _ = (Real.sqrt 2 / 2) * (u ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ))) := by
        rw [mul_inv, mul_inv, ← Real.rpow_neg hu.le, ← Real.rpow_neg hv.le]; ring

private lemma jensen_inv_le_integral_inv {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {S : α → ℝ} (hS_pos : ∀ᵐ x ∂μ, 0 < S x)
    (hS_int : Integrable S μ) (hinv_int : Integrable (fun x ↦ (S x)⁻¹) μ) :
    (∫ x, S x ∂μ)⁻¹ ≤ ∫ x, (S x)⁻¹ ∂μ := by
  let m : ℝ := ∫ x, S x ∂μ
  have hpt : ∀ᵐ x ∂μ, 2 * m⁻¹ - m⁻¹ ^ 2 * S x ≤ (S x)⁻¹ := by
    filter_upwards [hS_pos] with x hx
    rw [← sub_nonneg, show (S x)⁻¹ - (2 * m⁻¹ - m⁻¹ ^ 2 * S x) = (1 - S x * m⁻¹) ^ 2 * (S x)⁻¹ by
      calc (S x)⁻¹ - (2 * m⁻¹ - m⁻¹ ^ 2 * S x)
          = (S x)⁻¹ - 2 * (S x * (S x)⁻¹) * m⁻¹ + (S x * (S x)⁻¹) * S x * m⁻¹ ^ 2 := by
            rw [mul_inv_cancel₀ hx.ne']; ring
        _ = (1 - S x * m⁻¹) ^ 2 * (S x)⁻¹ := by ring]
    exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hx.le)
  have hm_id : m⁻¹ = 2 * m⁻¹ - m⁻¹ ^ 2 * m := by
    rcases eq_or_ne m 0 with hm0 | hm0
    · simp [hm0]
    · field_simp [hm0]; ring
  calc m⁻¹ = 2 * m⁻¹ - m⁻¹ ^ 2 * m := hm_id
    _ = ∫ x, (2 * m⁻¹ - m⁻¹ ^ 2 * S x) ∂μ := by
        rw [integral_sub (integrable_const _) (hS_int.const_mul _), integral_const,
          integral_const_mul]; simp [m]
    _ ≤ ∫ x, (S x)⁻¹ ∂μ :=
        integral_mono_ae ((integrable_const _).sub (hS_int.const_mul _)) hinv_int hpt

private lemma jensen_inv_le_of_integral_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {S : α → ℝ} (hS_nonneg : ∀ x, 0 ≤ S x) (hS_pos : ∀ᵐ x ∂μ, 0 < S x)
    (hS_meas : AEStronglyMeasurable S μ) (hS2_int : Integrable (fun x ↦ S x ^ 2) μ)
    (hinv_int : Integrable (fun x ↦ (S x)⁻¹) μ) {B : ℝ} (hB : 0 < B)
    (hB_sq : ∫ x, S x ^ 2 ∂μ ≤ B ^ 2) :
    B⁻¹ ≤ ∫ x, (S x)⁻¹ ∂μ := by
  have hS_int : Integrable S μ :=
    (hS2_int.add (integrable_const 1)).mono' hS_meas (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hS_nonneg x)]
      dsimp only [Pi.add_apply]; nlinarith [hS_nonneg x, sq_nonneg (S x - 1)])
  let m : ℝ := ∫ x, S x ∂μ
  have hm_pos : 0 < m := by
    rw [integral_pos_iff_support_of_nonneg hS_nonneg hS_int,
      measure_congr (show Function.support S =ᵐ[μ] Set.univ from by
        filter_upwards [hS_pos] with x hx; simp [hx.ne']), measure_univ]
    exact zero_lt_one
  have hm_le : m ≤ B := by
    have h2B : 2 * B * m ≤ ∫ x, (S x ^ 2 + B ^ 2) ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono (hS_int.const_mul _) (hS2_int.add (integrable_const (B ^ 2))) fun x ↦ ?_
      nlinarith [sq_nonneg (S x - B)]
    rw [integral_add hS2_int (integrable_const (B ^ 2)), integral_const] at h2B
    simp only [probReal_univ, one_smul] at h2B; nlinarith
  exact (inv_anti₀ hm_pos hm_le).trans (jensen_inv_le_integral_inv μ hS_pos hS_int hinv_int)

private lemma ae_eval_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) {p : ℝ → Prop} (hp : ∀ᵐ t ∂(μ i), p t) :
    ∀ᵐ x : ι → ℝ ∂(Measure.pi μ), p (x i) := by
  classical
  have heq : (Measure.pi μ).map (Function.eval i) = μ i := by simp [Measure.pi_map_eval μ i]
  rw [← heq] at hp
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hp

private lemma integrable_inv_pi_of_two_coords {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (u : ι → ℝ → ℝ) (hu_int : ∀ i, Integrable (fun t ↦ u i t ^ (-(1 / 2 : ℝ))) (μ i))
    {R : (ι → ℝ) → ℝ} (hR_meas : Measurable R)
    (hR_ae : ∀ᵐ x ∂Measure.pi μ, ∀ i₀ i₁, i₀ ≠ i₁ →
      0 < R x ∧ 0 < u i₀ (x i₀) ∧ 0 < u i₁ (x i₁) ∧ u i₀ (x i₀) ^ 2 + u i₁ (x i₁) ^ 2 ≤ R x ^ 2) :
    Integrable (fun x : ι → ℝ ↦ (R x)⁻¹) (Measure.pi μ) := by
  classical
  obtain ⟨i₀, i₁, h01⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  let f : ι → ℝ → ℝ := fun i t ↦ if i = i₀ ∨ i = i₁ then u i t ^ (-(1 / 2 : ℝ)) else 1
  have hprod_eq (x : ι → ℝ) :
      ∏ i : ι, f i (x i) = u i₀ (x i₀) ^ (-(1 / 2 : ℝ)) * u i₁ (x i₁) ^ (-(1 / 2 : ℝ)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (x i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i ↦ f i (x i))
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
      Finset.prod_eq_one fun j hj ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj; simp [f, hj.2, hj.1],
      mul_one]; simp [f]
  have hf_int : Integrable (fun x : ι → ℝ ↦ ∏ i : ι, f i (x i)) (Measure.pi μ) :=
    Integrable.fintype_prod (f := f) fun i ↦ by
      dsimp only [f]; split_ifs with hi
      · exact hu_int i
      · exact integrable_const 1
  refine (hf_int.const_mul (Real.sqrt 2 / 2)).mono' hR_meas.inv.aestronglyMeasurable ?_
  filter_upwards [hR_ae] with x hx; obtain ⟨hRpos, hu0, hu1, hsum2⟩ := hx i₀ i₁ h01
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hRpos.le), hprod_eq]
  exact inv_norm_le_sqrt_two_div_two_mul_rpow hu0 hu1 hRpos hsum2

private lemma integral_sum_add_perturbation_sub_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] (X θ : α → ι → ℝ) (g : α → ι → ℝ)
    {c : ℝ} (hgnorm : ∀ᵐ x ∂μ, ∑ i : ι, g x i ^ 2 = c ^ 2)
    (hX : Integrable (fun x ↦ ∑ i : ι, (X x i - θ x i) ^ 2) μ)
    (hcross : Integrable (fun x ↦ ∑ i : ι, (X x i - θ x i) * g x i) μ) :
    ∫ x, ∑ i : ι, (X x i + g x i - θ x i) ^ 2 ∂μ =
      (∫ x, ∑ i : ι, (X x i - θ x i) ^ 2 ∂μ) + c ^ 2 +
        2 * ∫ x, ∑ i : ι, (X x i - θ x i) * g x i ∂μ := by
  have hexp : ∀ᵐ x ∂μ, ∑ i : ι, (X x i + g x i - θ x i) ^ 2 =
      ((∑ i : ι, (X x i - θ x i) ^ 2) + 2 * (∑ i : ι, (X x i - θ x i) * g x i)) + c ^ 2 := by
    filter_upwards [hgnorm] with x hx
    calc ∑ i : ι, (X x i + g x i - θ x i) ^ 2
        = ∑ i : ι, ((X x i - θ x i) ^ 2 + 2 * ((X x i - θ x i) * g x i) + g x i ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((∑ i : ι, (X x i - θ x i) ^ 2) + 2 * (∑ i : ι, (X x i - θ x i) * g x i)) +
            ∑ i : ι, g x i ^ 2 := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by rw [hx]
  have h12 : Integrable (fun x ↦ (∑ i : ι, (X x i - θ x i) ^ 2) +
      2 * (∑ i : ι, (X x i - θ x i) * g x i)) μ := hX.add (hcross.const_mul 2)
  rw [integral_congr_ae hexp, integral_add h12 (integrable_const (c ^ 2)),
    integral_add hX (hcross.const_mul 2), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]; ring

private lemma tendsto_integral_div_sqrt_sq_add_inv {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f R : α → ℝ} (hf_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun x ↦ f x / Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹)) μ)
    (hR_nonneg : ∀ x, 0 ≤ R x) (hR_pos : ∀ᵐ x ∂μ, 0 < R x)
    {dom : α → ℝ} (hdom_int : Integrable dom μ)
    (hdom_bound : ∀ᵐ x ∂μ, |f x| ≤ dom x * R x) :
    Tendsto (fun n : ℕ ↦ ∫ x, f x / Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹) ∂μ) atTop
      (𝓝 (∫ x, f x / R x ∂μ)) := by
  have heps : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine tendsto_integral_of_dominated_convergence dom hf_meas hdom_int (fun n ↦ ?_) ?_
  · filter_upwards [hR_pos, hdom_bound] with x hRp hfb
    have hs_pos : 0 < Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹) := Real.sqrt_pos.mpr (by positivity)
    have hden : R x ≤ Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹) :=
      (Real.sqrt_sq (hR_nonneg x)).symm.le.trans
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs_pos]
    exact ((div_le_div_of_nonneg_right hfb hs_pos.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hfb) hRp hden)).trans_eq
      (by field_simp [hRp.ne'])
  · filter_upwards [hR_pos] with x hRp
    have hden : Tendsto (fun n : ℕ ↦ Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (R x)) := by
      simpa [Real.sqrt_sq (hR_nonneg x)] using
        (tendsto_const_nhds.add heps : Tendsto (fun n : ℕ ↦ R x ^ 2 + ((n : ℝ) + 1)⁻¹) _ _).sqrt
    exact tendsto_const_nhds.div hden hRp.ne'

section GaussianCovariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma multivariateGaussian_eq_map_sqrt (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ}
    (hV : V.PosSemidef) :
    multivariateGaussian μ V = (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map
        (fun z ↦ (CFC.sqrt V).toEuclideanLin z + μ) := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one (CFC.sqrt V) μ
  rw [map_zero, zero_add, Matrix.mul_one, hV.sqrt_mul_transpose_sqrt] at hmap; exact hmap.symm

private lemma det_cfcSqrt_ne_zero {V : Matrix ι ι ℝ} (hV : V.PosDef) : (CFC.sqrt V).det ≠ 0 := by
  intro hdet; have hpos := hV.det_pos
  rw [← CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg, Matrix.det_mul, hdet, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma toEuclideanLin_mul_cancel {A B : Matrix ι ι ℝ} (hAB : A * B = 1)
    (x : EuclideanSpace ℝ ι) : A.toEuclideanLin (B.toEuclideanLin x) = x := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hAB]; simp [Matrix.toLpLin_one]

private lemma ae_ne_const_multivariateGaussian_one [Nonempty ι] (v₀ : EuclideanSpace ℝ ι) :
    ∀ᵐ z ∂(multivariateGaussian 0 (1 : Matrix ι ι ℝ)), z ≠ v₀ := by
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi]; simp only [PiLp.zero_apply]
  refine (ae_map_iff (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.aemeasurable
    (measurableSet_singleton v₀).compl).mpr ?_
  inhabit ι
  have hsing : ∀ᵐ t ∂(gaussianReal 0 1), t ≠ v₀ default := by
    rw [ae_iff, show {t : ℝ | ¬t ≠ v₀ default} = {v₀ default} by ext t; simp]
    let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton _
  filter_upwards [ae_eval_pi (fun _ : ι ↦ gaussianReal 0 1) default hsing] with x hx heq
  exact hx (congrFun (congrArg WithLp.ofLp heq) default)

private lemma ae_ne_zero_multivariateGaussian_posDef [Nonempty ι] (μ : EuclideanSpace ℝ ι)
    {V : Matrix ι ι ℝ} (hV : V.PosDef) : ∀ᵐ y ∂(multivariateGaussian μ V), y ≠ 0 := by
  rw [multivariateGaussian_eq_map_sqrt μ hV.posSemidef]
  refine (ae_map_iff (by fun_prop : Measurable _).aemeasurable
    (measurableSet_singleton (0 : EuclideanSpace ℝ ι)).compl).mpr ?_
  let A : Matrix ι ι ℝ := CFC.sqrt V
  have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (det_cfcSqrt_ne_zero hV).isUnit
  filter_upwards [ae_ne_const_multivariateGaussian_one (-(A⁻¹.toEuclideanLin μ))] with z hz hzero
  apply hz
  calc z = A⁻¹.toEuclideanLin (A.toEuclideanLin z) := (toEuclideanLin_mul_cancel hinvA z).symm
    _ = A⁻¹.toEuclideanLin (-μ) := by rw [eq_neg_of_add_eq_zero_left hzero]
    _ = -(A⁻¹.toEuclideanLin μ) := map_neg _ _

/-- **Centered second moment** of `multivariateGaussian μ V`: for any positive-semidefinite
covariance matrix `V`, `∫ y, ‖y - μ‖ ^ 2 ∂(multivariateGaussian μ V) = V.trace`. -/
theorem integral_norm_sub_sq_multivariateGaussian (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ}
    (hV : V.PosSemidef) :
    ∫ y, ‖y - μ‖ ^ 2 ∂(multivariateGaussian μ V) = V.trace := by
  have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian μ V) IsGaussian.memLp_two_id μ
  rw [integral_id_multivariateGaussian, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    covMatrix_multivariateGaussian μ hV] at hcov
  exact hcov

private lemma fderiv_comp_sqrt_add_single (μ : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (i k : ι) (hg : Differentiable ℝ g)
    (z : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun w ↦ g ((CFC.sqrt V).toEuclideanLin w + μ) i) z (EuclideanSpace.single k 1) =
      ∑ j : ι, CFC.sqrt V j k * fderiv ℝ (fun y ↦ g y i) ((CFC.sqrt V).toEuclideanLin z + μ)
          (EuclideanSpace.single j 1) := by
  let φ := (CFC.sqrt V).toEuclideanLin.toContinuousLinearMap
  have hdiff_gi : Differentiable ℝ (fun y : EuclideanSpace ℝ ι ↦ g y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hg
  rw [show (fun w ↦ g ((CFC.sqrt V).toEuclideanLin w + μ) i) =
      (fun y ↦ g y i) ∘ (fun w ↦ φ w + μ) from rfl,
    fderiv_comp z (hdiff_gi _) ((φ.differentiable.add_const μ) _),
    ContinuousLinearMap.comp_apply, (φ.hasFDerivAt.add_const μ).fderiv,
    show φ (EuclideanSpace.single k 1) =
      ∑ j : ι, CFC.sqrt V j k • EuclideanSpace.single j (1 : ℝ) by
        ext r; simp [φ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Finset.sum_apply,
          Pi.single_apply],
    map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]; rfl

private lemma integral_sub_mul_eq_integral_fderiv_multivariateGaussian_cov_aux
    (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosSemidef)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (l i : ι) (hg : Differentiable ℝ g)
    (hint_z : ∀ k : ι, Integrable
      (fun z : EuclideanSpace ℝ ι ↦ z k * g ((CFC.sqrt V).toEuclideanLin z + μ) i)
      (multivariateGaussian 0 (1 : Matrix ι ι ℝ)))
    (hint_d : ∀ j : ι, Integrable (fun z : EuclideanSpace ℝ ι ↦
        fderiv ℝ (fun w ↦ g w i) ((CFC.sqrt V).toEuclideanLin z + μ) (EuclideanSpace.single j 1))
      (multivariateGaussian 0 (1 : Matrix ι ι ℝ))) :
    ∫ y, (y l - μ l) * g y i ∂(multivariateGaussian μ V) =
      ∫ y, ∑ j, V l j * fderiv ℝ (fun z ↦ g z i) y (EuclideanSpace.single j 1)
        ∂(multivariateGaussian μ V) := by
  have hdiff_gi : Differentiable ℝ (fun y : EuclideanSpace ℝ ι ↦ g y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hg
  have hmeas_ψ : Measurable (fun z : EuclideanSpace ℝ ι ↦ (CFC.sqrt V).toEuclideanLin z + μ) := by
    fun_prop
  have hdiff_f : Differentiable ℝ (fun z ↦ g ((CFC.sqrt V).toEuclideanLin z + μ) i) :=
    hdiff_gi.comp (((CFC.sqrt V).toEuclideanLin.toContinuousLinearMap.differentiable).add_const μ)
  have hmeas_rhs : Measurable (fun y : EuclideanSpace ℝ ι ↦
      ∑ j, V l j * fderiv ℝ (fun w ↦ g w i) y (EuclideanSpace.single j 1)) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_fderiv_apply_const ℝ (fun w ↦ g w i) (EuclideanSpace.single j 1)).const_mul _
  have hlhs : ∫ y, (y l - μ l) * g y i ∂(multivariateGaussian μ V) = ∑ k : ι, CFC.sqrt V l k *
        ∫ z, z k * g ((CFC.sqrt V).toEuclideanLin z + μ) i ∂(multivariateGaussian 0 1) := by
    have hcont_lhs : Continuous (fun y : EuclideanSpace ℝ ι ↦ (y l - μ l) * g y i) :=
      ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) l).sub continuous_const).mul
        hdiff_gi.continuous
    rw [multivariateGaussian_eq_map_sqrt μ hV,
      integral_map hmeas_ψ.aemeasurable hcont_lhs.aestronglyMeasurable,
      integral_congr_ae (g := fun z ↦ ∑ k : ι, CFC.sqrt V l k *
        (z k * g ((CFC.sqrt V).toEuclideanLin z + μ) i)) (ae_of_all _ fun z ↦ by
        simp only [PiLp.add_apply, add_sub_cancel_right, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring),
      integral_finsetSum Finset.univ (fun k _ ↦ (hint_z k).const_mul (CFC.sqrt V l k))]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul (CFC.sqrt V l k) _
  have hrhs : ∫ y, ∑ j, V l j * fderiv ℝ (fun w ↦ g w i) y (EuclideanSpace.single j 1)
      ∂(multivariateGaussian μ V) =
      ∑ k : ι, CFC.sqrt V l k * ∫ z, fderiv ℝ (fun w ↦ g ((CFC.sqrt V).toEuclideanLin w + μ) i) z
          (EuclideanSpace.single k 1) ∂(multivariateGaussian 0 1) := by
    rw [multivariateGaussian_eq_map_sqrt μ hV,
      integral_map hmeas_ψ.aemeasurable hmeas_rhs.aestronglyMeasurable]
    have hV_entry (j : ι) : V l j = ∑ k : ι, CFC.sqrt V l k * CFC.sqrt V j k := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using
        (congrFun (congrFun hV.sqrt_mul_transpose_sqrt l) j).symm
    have hswap (z : EuclideanSpace ℝ ι) : (∑ j, V l j * fderiv ℝ (fun w ↦ g w i)
            ((CFC.sqrt V).toEuclideanLin z + μ) (EuclideanSpace.single j 1)) =
          ∑ k, CFC.sqrt V l k * ∑ j, CFC.sqrt V j k * fderiv ℝ (fun w ↦ g w i)
              ((CFC.sqrt V).toEuclideanLin z + μ) (EuclideanSpace.single j 1) := by
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [hV_entry j, Finset.sum_mul], Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [integral_congr_ae (ae_of_all _ hswap), integral_finsetSum Finset.univ fun k _ ↦
        (integrable_finsetSum Finset.univ fun j _ ↦
          (hint_d j).const_mul (CFC.sqrt V j k)).const_mul (CFC.sqrt V l k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    exact congrArg (CFC.sqrt V l k * ·) (integral_congr_ae (ae_of_all _ fun z ↦
      (fderiv_comp_sqrt_add_single μ V g i k hg z).symm))
  rw [hlhs, hrhs]; refine Finset.sum_congr rfl fun k _ ↦ congrArg (CFC.sqrt V l k * ·) ?_
  have hibp := integral_sub_mul_eq_integral_fderiv_multivariateGaussian 0
    (fun w ↦ g ((CFC.sqrt V).toEuclideanLin w + μ) i) k hdiff_f (by simpa using hint_z k) (by
      rw [show (fun z ↦ fderiv ℝ (fun w ↦ g ((CFC.sqrt V).toEuclideanLin w + μ) i) z
            (EuclideanSpace.single k 1)) =
          fun z ↦ ∑ j : ι, CFC.sqrt V j k *
            fderiv ℝ (fun w ↦ g w i) ((CFC.sqrt V).toEuclideanLin z + μ)
              (EuclideanSpace.single j 1) from
        funext fun z ↦ fderiv_comp_sqrt_add_single μ V g i k hg z]
      exact integrable_finsetSum Finset.univ fun j _ ↦ (hint_d j).const_mul (CFC.sqrt V j k))
  simpa using hibp

/-- **Bounded covariance-weighted Gaussian integration by parts**: for any positive-semidefinite
covariance matrix `V` and globally differentiable `g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι`
with uniformly bounded coordinates and partial derivatives,
`∫ y, (y l - μ l) * g y i ∂(multivariateGaussian μ V) =
∫ y, ∑ j, V l j * fderiv ℝ (fun z ↦ g z i) y (EuclideanSpace.single j 1)
∂(multivariateGaussian μ V)`. -/
theorem integral_sub_mul_eq_integral_fderiv_multivariateGaussian_cov_of_bound
    (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosSemidef)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (l i : ι) (hg : Differentiable ℝ g)
    {A B : ℝ} (hA : ∀ y, |g y i| ≤ A)
    (hB : ∀ j y, |fderiv ℝ (fun z ↦ g z i) y (EuclideanSpace.single j 1)| ≤ B) :
    ∫ y, (y l - μ l) * g y i ∂(multivariateGaussian μ V) =
      ∫ y, ∑ j, V l j * fderiv ℝ (fun z ↦ g z i) y (EuclideanSpace.single j 1)
        ∂(multivariateGaussian μ V) := by
  have hdiff_f : Differentiable ℝ (fun z ↦ g ((CFC.sqrt V).toEuclideanLin z + μ) i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hg).comp
      (((CFC.sqrt V).toEuclideanLin.toContinuousLinearMap.differentiable).add_const μ)
  refine integral_sub_mul_eq_integral_fderiv_multivariateGaussian_cov_aux μ hV g l i hg
    (fun k ↦ ((((EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp
        IsGaussian.integrable_id).abs).mul_const A).mono'
      (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.mul hdiff_f.continuous).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hA _) (abs_nonneg _)))
    (fun j ↦ Integrable.of_bound
      ((measurable_fderiv_apply_const ℝ (fun w ↦ g w i) (EuclideanSpace.single j 1)).comp
        (by fun_prop)).aestronglyMeasurable B
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hB j _))

/-- **Covariance-weighted Gaussian integration by parts** (`L¹` version): for any positive-definite
covariance matrix `V` and globally differentiable `g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι`
whose coordinate products `(y m - μ m) * g y i` and partial derivatives
`fderiv ℝ (fun z ↦ g z i) y (EuclideanSpace.single j 1)` are integrable under
`multivariateGaussian μ V`,
`∫ y, (y l - μ l) * g y i ∂(multivariateGaussian μ V) =
∫ y, ∑ j, V l j * fderiv ℝ (fun z ↦ g z i) y (EuclideanSpace.single j 1)
∂(multivariateGaussian μ V)`. -/
theorem integral_sub_mul_eq_integral_fderiv_multivariateGaussian_cov
    (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (l i : ι) (hg : Differentiable ℝ g)
    (hxg : ∀ m, Integrable (fun y ↦ (y m - μ m) * g y i) (multivariateGaussian μ V))
    (hdg : ∀ j, Integrable (fun y ↦ fderiv ℝ (fun z ↦ g z i) y (EuclideanSpace.single j 1))
      (multivariateGaussian μ V)) :
    ∫ y, (y l - μ l) * g y i ∂(multivariateGaussian μ V) =
      ∫ y, ∑ j, V l j * fderiv ℝ (fun z ↦ g z i) y (EuclideanSpace.single j 1)
        ∂(multivariateGaussian μ V) := by
  let A : Matrix ι ι ℝ := CFC.sqrt V
  have hmψ : Measurable (fun z : EuclideanSpace ℝ ι ↦ A.toEuclideanLin z + μ) := by fun_prop
  have hint_ym (m : ι) :
      Integrable (fun z : EuclideanSpace ℝ ι ↦ ((A.toEuclideanLin z + μ) m - μ m) *
          g (A.toEuclideanLin z + μ) i)
        (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) := by
    have hm := hxg m; rw [multivariateGaussian_eq_map_sqrt μ hV.posSemidef] at hm
    exact (integrable_map_measure hm.aestronglyMeasurable hmψ.aemeasurable).mp hm
  refine integral_sub_mul_eq_integral_fderiv_multivariateGaussian_cov_aux μ hV.posSemidef g l i hg
    (fun k ↦ ?_) (fun j ↦ ?_)
  · have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (det_cfcSqrt_ne_zero hV).isUnit
    have hzk (z : EuclideanSpace ℝ ι) : z k * g (A.toEuclideanLin z + μ) i =
          ∑ m : ι, A⁻¹ k m * (((A.toEuclideanLin z + μ) m - μ m) * g (A.toEuclideanLin z + μ)
            i) := by
      have hk := congrFun (congrArg WithLp.ofLp (toEuclideanLin_mul_cancel hinvA z)) k
      dsimp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] at hk
      simp only [PiLp.add_apply, add_sub_cancel_right, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [← hk, Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    exact (integrable_finsetSum Finset.univ fun m _ ↦ (hint_ym m).const_mul (A⁻¹ k m)).congr
      (ae_of_all _ fun z ↦ (hzk z).symm)
  · have hd := hdg j; rw [multivariateGaussian_eq_map_sqrt μ hV.posSemidef] at hd
    exact (integrable_map_measure hd.aestronglyMeasurable hmψ.aemeasurable).mp hd

/-- **Trace covariance-weighted Gaussian Stein identity**: for any positive-definite covariance
matrix `V` and globally differentiable `g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` satisfying
`L¹` integrability of `(y l - μ l) * g y i` and
`fderiv ℝ (fun z ↦ g z i) y (EuclideanSpace.single j 1)`,
`∑ i, ∫ y, (y i - μ i) * g y i ∂(multivariateGaussian μ V) =
∫ y, ∑ i, ∑ j, V i j * fderiv ℝ (fun z ↦ g z i) y (EuclideanSpace.single j 1)
∂(multivariateGaussian μ V)`. -/
theorem sum_integral_sub_mul_eq_integral_fderiv_multivariateGaussian_cov
    (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hg : Differentiable ℝ g)
    (hxg : ∀ l i, Integrable (fun y ↦ (y l - μ l) * g y i) (multivariateGaussian μ V))
    (hdg : ∀ i j, Integrable (fun y ↦ fderiv ℝ (fun z ↦ g z i) y (EuclideanSpace.single j 1))
      (multivariateGaussian μ V)) :
    ∑ i, ∫ y, (y i - μ i) * g y i ∂(multivariateGaussian μ V) =
      ∫ y, ∑ i, ∑ j, V i j * fderiv ℝ (fun z ↦ g z i) y (EuclideanSpace.single j 1)
        ∂(multivariateGaussian μ V) := by
  rw [Finset.sum_congr rfl fun i _ ↦
      integral_sub_mul_eq_integral_fderiv_multivariateGaussian_cov μ hV g i i hg
        (fun m ↦ hxg m i) (fun j ↦ hdg i j),
    ← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hdg i j).const_mul (V i j)]

private lemma integrable_abs_rpow_neg_half_gaussianReal (m : ℝ) :
    Integrable (fun x : ℝ ↦ |x| ^ (-(1 / 2 : ℝ))) (gaussianReal m 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ gaussianPDFReal m 1 x * |x| ^ (-(1 / 2 : ℝ)))
      volume := ((measurable_gaussianPDFReal m 1).mul (by fun_prop)).aestronglyMeasurable
  have hball : IntegrableOn (fun x : ℝ ↦ gaussianPDFReal m 1 x * |x| ^ (-(1 / 2 : ℝ)))
      (Metric.ball 0 1) volume := by
    refine ((TauCeti.integrableOn_norm_rpow_ball (s := (-(1 / 2 : ℝ))) (E := ℝ) (mu := volume)
      (by norm_num) (R := 1)).const_mul (√(2 * Real.pi))⁻¹).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x _
    have hpdf : gaussianPDFReal m 1 x ≤ (√(2 * Real.pi))⁻¹ := by
      rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (x - m)]))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg m 1 x),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hpdf (Real.rpow_nonneg (abs_nonneg x) _)
  have hcompl : IntegrableOn (fun x : ℝ ↦ gaussianPDFReal m 1 x * |x| ^ (-(1 / 2 : ℝ)))
      (Metric.ball 0 1)ᶜ volume := by
    have h1 := (integrable_const (1 : ℝ) : Integrable _ (gaussianReal m 1))
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero] at h1
    refine (by simpa [smul_eq_mul] using h1 :
      Integrable (gaussianPDFReal m 1) volume).integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hx1 : 1 ≤ |x| := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt] using hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg m 1 x),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg m 1 x)
      (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num))
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : ℝ) 1), integrableOn_union]
  exact ⟨hball, hcompl⟩

private lemma integrable_inv_norm_multivariateGaussian_one (hcard : 2 ≤ Fintype.card ι)
    (m : EuclideanSpace ℝ ι) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖⁻¹) (multivariateGaussian m 1) := by
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi m, integrable_map_measure (by fun_prop)
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.aemeasurable]
  have hae_coord : ∀ᵐ x ∂(Measure.pi fun i ↦ gaussianReal (m i) 1), ∀ i : ι, x i ≠ 0 := by
    rw [Filter.eventually_all]; intro i
    have hsing : ∀ᵐ t ∂(gaussianReal (m i) 1), t ≠ 0 := by
      rw [ae_iff, show {t : ℝ | ¬t ≠ 0} = {0} by ext t; simp]
      let _ : NullSingletonClass (gaussianReal (m i) 1) :=
        nullSingletonClass_gaussianReal one_ne_zero
      exact measure_singleton 0
    exact ae_eval_pi (fun j ↦ gaussianReal (m j) 1) i hsing
  refine integrable_inv_pi_of_two_coords hcard (fun i ↦ gaussianReal (m i) 1)
    (fun _ t ↦ |t|) (fun i ↦ integrable_abs_rpow_neg_half_gaussianReal (m i)) (by fun_prop) ?_
  filter_upwards [hae_coord] with x hx i₀ i₁ h01
  refine ⟨norm_pos_iff.mpr fun h0 ↦ hx i₀ (congrFun (congrArg WithLp.ofLp h0) i₀),
    abs_pos.mpr (hx i₀), abs_pos.mpr (hx i₁), ?_⟩
  rw [sq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i₀, i₁} : Finset ι)) (fun i _ _ ↦ sq_nonneg (x i))
  rw [Finset.sum_insert (by simp [h01]), Finset.sum_singleton] at hle; linarith

/-- **Inverse-norm integrability**: whenever `2 ≤ Fintype.card ι` and `V` is positive definite,
`y ↦ ‖y‖⁻¹` is integrable under `multivariateGaussian μ V` for every mean `μ`. -/
theorem integrable_inv_norm_multivariateGaussian (hcard : 2 ≤ Fintype.card ι)
    (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖⁻¹) (multivariateGaussian μ V) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let A : Matrix ι ι ℝ := CFC.sqrt V
  let z₀ : EuclideanSpace ℝ ι := -(A⁻¹.toEuclideanLin μ)
  let φ := A⁻¹.toEuclideanLin.toContinuousLinearMap
  let C : ℝ := ‖φ‖ + 1
  have hshift : (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map (fun z ↦ z - z₀) =
      multivariateGaussian (-z₀) (1 : Matrix ι ι ℝ) := by
    simpa [sub_eq_add_neg, add_comm] using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one (-z₀) 1
  have hint_shift : Integrable (fun z : EuclideanSpace ℝ ι ↦ C * ‖z - z₀‖⁻¹)
      (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) := by
    have h1 := (integrable_inv_norm_multivariateGaussian_one hcard (-z₀)).const_mul C
    rw [← hshift] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable (by fun_prop)).mp h1
  rw [multivariateGaussian_eq_map_sqrt μ hV.posSemidef,
    integrable_map_measure (by fun_prop) (by fun_prop : Measurable _).aemeasurable]
  refine hint_shift.mono' (by fun_prop) ?_
  filter_upwards [ae_ne_const_multivariateGaussian_one z₀] with z hz
  have hAz₀ : A.toEuclideanLin z₀ = -μ := by
    simpa [z₀] using toEuclideanLin_mul_cancel
      (Matrix.mul_nonsing_inv A (det_cfcSqrt_ne_zero hV).isUnit) (-μ)
  have hrecover : z - z₀ = φ (A.toEuclideanLin z + μ) := by
    rw [show A.toEuclideanLin z + μ = A.toEuclideanLin (z - z₀) by simp [map_sub, hAz₀,
      sub_neg_eq_add]]
    exact (toEuclideanLin_mul_cancel
      (Matrix.nonsing_inv_mul A (det_cfcSqrt_ne_zero hV).isUnit) (z - z₀)).symm
  have hnorm_le : ‖z - z₀‖ ≤ C * ‖A.toEuclideanLin z + μ‖ :=
    (congrArg norm hrecover).trans_le ((φ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
  have hznz : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hψnz : 0 < ‖A.toEuclideanLin z + μ‖ := by
    by_contra! hle; have := hnorm_le.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      hle); linarith
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  rw [inv_le_iff_one_le_mul₀ hψnz, mul_right_comm, le_mul_inv_iff₀ hznz, one_mul]; exact hnorm_le

/-- **Jensen lower bound on inverse norm** under `multivariateGaussian μ V`: for
`2 ≤ Fintype.card ι` and positive-definite `V`,
`(‖μ‖ + Real.sqrt V.trace)⁻¹ ≤ ∫ y, ‖y‖⁻¹ ∂(multivariateGaussian μ V)`. -/
theorem integral_inv_norm_ge_inv_norm_add_sqrt_trace (hcard : 2 ≤ Fintype.card ι)
    (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    (‖μ‖ + Real.sqrt V.trace)⁻¹ ≤
      ∫ y : EuclideanSpace ℝ ι, ‖y‖⁻¹ ∂(multivariateGaussian μ V) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let γ := multivariateGaussian μ V
  have hnorm2_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm IsGaussian.memLp_two_id.aestronglyMeasurable).1
      IsGaussian.memLp_two_id
  have hdiff_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y - μ‖) γ :=
    (IsGaussian.memLp_two_id.sub (memLp_const μ)).norm.integrable one_le_two
  have hdiff_sq_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y - μ‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm
      (IsGaussian.memLp_two_id.sub (memLp_const μ)).aestronglyMeasurable).1
      (IsGaussian.memLp_two_id.sub (memLp_const μ))
  have htr_pos : 0 < V.trace := hV.trace_pos
  have hcs : ∫ y : EuclideanSpace ℝ ι, ‖y - μ‖ ∂γ ≤ Real.sqrt V.trace := by
    let r : ℝ := Real.sqrt V.trace
    have h2r : 2 * r * ∫ y : EuclideanSpace ℝ ι, ‖y - μ‖ ∂γ ≤
        ∫ y : EuclideanSpace ℝ ι, (‖y - μ‖ ^ 2 + r ^ 2) ∂γ := by
      rw [← integral_const_mul]
      refine integral_mono (hdiff_int.const_mul _) (hdiff_sq_int.add (integrable_const (r ^ 2)))
        fun y ↦ by nlinarith [sq_nonneg (‖y - μ‖ - r)]
    rw [integral_add hdiff_sq_int (integrable_const (r ^ 2)),
      integral_norm_sub_sq_multivariateGaussian μ hV.posSemidef, integral_const] at h2r
    simp only [probReal_univ, one_smul] at h2r
    nlinarith [Real.sqrt_pos.mpr htr_pos, Real.sq_sqrt htr_pos.le]
  have hB_sq : ∫ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 ∂γ ≤ (‖μ‖ + Real.sqrt V.trace) ^ 2 := by
    have h12 : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y - μ‖ ^ 2 + 2 * ‖μ‖ * ‖y - μ‖) γ :=
      hdiff_sq_int.add (hdiff_int.const_mul (2 * ‖μ‖))
    refine (integral_mono hnorm2_int (h12.add (integrable_const (‖μ‖ ^ 2))) fun y ↦ ?_).trans ?_
    · have htri : ‖y‖ ≤ ‖y - μ‖ + ‖μ‖ := by simpa [sub_add_cancel] using norm_add_le (y - μ) μ
      dsimp only [Pi.add_apply]; nlinarith [norm_nonneg y, norm_nonneg (y - μ), norm_nonneg μ]
    · dsimp only [Pi.add_apply]
      rw [integral_add h12 (integrable_const (‖μ‖ ^ 2)),
        integral_add hdiff_sq_int (hdiff_int.const_mul (2 * ‖μ‖)),
        integral_const_mul, integral_norm_sub_sq_multivariateGaussian μ hV.posSemidef,
        integral_const]
      simp only [probReal_univ, one_smul]; nlinarith [norm_nonneg μ, Real.sq_sqrt htr_pos.le]
  exact jensen_inv_le_of_integral_sq_le γ (fun _ ↦ norm_nonneg _)
    (by filter_upwards [ae_ne_zero_multivariateGaussian_posDef μ hV] with y hy
        exact norm_pos_iff.mpr hy)
    (by fun_prop : Continuous (norm : EuclideanSpace ℝ ι → ℝ)).aestronglyMeasurable
    hnorm2_int (integrable_inv_norm_multivariateGaussian hcard μ hV)
    (by linarith [norm_nonneg μ, Real.sqrt_pos.mpr htr_pos]) hB_sq

/-- **Eigenvalue-bound corollary of Jensen's inverse-norm lower bound**: when
`V.trace ≤ (Fintype.card ι : ℝ) * lmax`,
`(‖μ‖ + Real.sqrt ((Fintype.card ι : ℝ) * lmax))⁻¹ ≤
∫ y, ‖y‖⁻¹ ∂(multivariateGaussian μ V)`. -/
theorem integral_inv_norm_ge_inv_norm_add_sqrt_card_mul (hcard : 2 ≤ Fintype.card ι)
    (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) {lmax : ℝ}
    (htr : V.trace ≤ (Fintype.card ι : ℝ) * lmax) :
    (‖μ‖ + Real.sqrt ((Fintype.card ι : ℝ) * lmax))⁻¹ ≤
      ∫ y : EuclideanSpace ℝ ι, ‖y‖⁻¹ ∂(multivariateGaussian μ V) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hpos : 0 < ‖μ‖ + Real.sqrt V.trace := by
    linarith [norm_nonneg μ, Real.sqrt_pos.mpr hV.trace_pos]
  exact (inv_anti₀ hpos (add_le_add_right (Real.sqrt_le_sqrt htr) _)).trans
    (integral_inv_norm_ge_inv_norm_add_sqrt_trace hcard μ hV)

end GaussianCovariance

end PaperLib.ProbabilityTheory

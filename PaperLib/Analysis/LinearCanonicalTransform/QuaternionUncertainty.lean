module

public import PaperLib.Analysis.Fourier.Uncertainty.BecknerLog
public import PaperLib.Analysis.Fourier.Uncertainty.HeisenbergL2
public import PaperLib.Analysis.LinearCanonicalTransform.QuaternionTwoSided

import PaperLib.Analysis.Fourier.Uncertainty.MellinPolar
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Uncertainty Principles for the Two-Sided Quaternionic Linear Canonical Transform

This module establishes directional $L^2$ Heisenberg–Pauli–Weyl uncertainty principles and
Beckner's sharp 2D logarithmic uncertainty principle for the two-sided Quaternionic Linear Canonical
Transform (`twoSidedQLCT`, `twoSidedQLCTL2`) on `EuclideanSpace ℝ (Fin 2)` with values in
`ℍ := Quaternion ℝ`.

## Main declarations

* `Quaternion.heisenberg_twoSidedQFTL2`, `Quaternion.sqrt_heisenberg_twoSidedQFTL2`,
  `Quaternion.lintegral_heisenberg_twoSidedQFTL2`: directional $L^2$ Heisenberg uncertainty
  for `twoSidedQFTL2` in squared, square-root, and unconditional `ℝ≥0∞` forms.
* `Quaternion.heisenberg_twoSidedQLCTL2`, `Quaternion.sqrt_heisenberg_twoSidedQLCTL2`,
  `Quaternion.lintegral_heisenberg_twoSidedQLCTL2`: directional $L^2$ Heisenberg uncertainty
  for `twoSidedQLCTL2` in squared, square-root, and unconditional `ℝ≥0∞` forms.
* `Quaternion.heisenberg_twoSidedQLCT`, `Quaternion.sqrt_heisenberg_twoSidedQLCT`,
  `Quaternion.heisenberg_twoSidedQLCT_gaussian_eq`: $L^1 \cap L^2$ directional Heisenberg
  uncertainty for `twoSidedQLCT` and Gaussian saturation at
  `Matrix.SpecialLinearGroup.fourierMatrix`.
* `Quaternion.integrable_log_norm_mul_norm_sq_quat`,
  `Quaternion.beckner_logarithmic_uncertainty_twoSidedQFT`,
  `Quaternion.integrable_log_norm_mul_norm_twoSidedQLCT_sq`,
  `Quaternion.beckner_logarithmic_uncertainty_twoSidedQLCT`,
  `Quaternion.beckner_logarithmic_uncertainty_twoSidedQLCT_lt_without_log_B`: logarithmic
  moment integrability on `𝓢(EuclideanSpace ℝ (Fin 2), ℍ)`, Beckner's sharp logarithmic
  uncertainty for `twoSidedQFT` and `twoSidedQLCT`, and sharpness witness.

## References

* Mohammad Younus Bhat, Aamir Hamid Dar, *Uncertainty Principles for Quaternion Linear Canonical
  S Transform*, arXiv:2110.02170 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Quaternion FourierTransform RealInnerProductSpace SchwartzMap ENNReal

namespace Quaternion

/-! ### 1. Coordinate directions, measure pushforward, and `L²` chirp–QFT norm bridge -/

private lemma norm_euclideanSingle_one (s : Fin 2) :
    ‖(EuclideanSpace.single s (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  fin_cases s <;> simp

private lemma inner_euclideanSingle_one (x : EuclideanSpace ℝ (Fin 2)) (s : Fin 2) :
    ⟪x, EuclideanSpace.single s (1 : ℝ)⟫ = x s := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases s <;> simp

private lemma reflectSnd_coord_sq (ξ : EuclideanSpace ℝ (Fin 2)) (s : Fin 2) :
    reflectSnd ξ s ^ 2 = ξ s ^ 2 := by fin_cases s <;> simp

private lemma continuous_exp_smul_quat {θ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hθ : Continuous θ) (u : ℍ) : Continuous fun x ↦ NormedSpace.exp (θ x • u) :=
  (continuous_iff_continuousAt.mpr fun q ↦
    (NormedSpace.exp_analytic (𝕂 := ℝ) q).continuousAt).comp
    (hθ.smul (continuous_const : Continuous fun _ ↦ u))

private lemma map_volume_diag_cle (T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (a b : ℝ) (h0 : T (EuclideanSpace.single 0 1) 0 = a) (h1 : T (EuclideanSpace.single 0 1) 1 = 0)
    (h2 : T (EuclideanSpace.single 1 1) 0 = 0) (h3 : T (EuclideanSpace.single 1 1) 1 = b) :
    Measure.map T (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal |(a * b)⁻¹| • volume := by
  let bas := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdet : LinearMap.det (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      a * b := by
    rw [← LinearMap.det_toMatrix bas, Matrix.det_fin_two]
    simp [bas, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis, h0, h1, h2, h3]
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  change Measure.map T volume = _ at hmap; rwa [hdet] at hmap

private lemma map_volume_qlctScaleEquiv (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) :
    Measure.map (qlctScaleEquiv M₁ M₂ h₁ h₂) (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal ((2 * Real.pi) ^ 2 * (|M₁ 0 1| * |M₂ 0 1|)) • volume := by
  rw [map_volume_diag_cle (qlctScaleEquiv M₁ M₂ h₁ h₂) (2 * Real.pi * M₁ 0 1)⁻¹
    (2 * Real.pi * M₂ 0 1)⁻¹ (by simp [div_eq_inv_mul]) (by simp) (by simp)
    (by simp [div_eq_inv_mul]), mul_inv, inv_inv, inv_inv,
    show 2 * Real.pi * M₁ 0 1 * (2 * Real.pi * M₂ 0 1) =
      (2 * Real.pi) ^ 2 * (M₁ 0 1 * M₂ 0 1) by ring, abs_mul, abs_mul,
    abs_of_nonneg (by positivity)]

private lemma integrable_comp_qlctScaleEquiv {E : Type*} [NormedAddCommGroup E]
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {g : EuclideanSpace ℝ (Fin 2) → E} (hg : Integrable g volume) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦ g (qlctScaleEquiv M₁ M₂ h₁ h₂ w)) volume := by
  have hsm := hg.smul_measure (c := ENNReal.ofReal ((2 * Real.pi) ^ 2 * (|M₁ 0 1| * |M₂ 0 1|)))
    ENNReal.ofReal_ne_top
  rw [← map_volume_qlctScaleEquiv M₁ M₂ h₁ h₂] at hsm
  exact (integrable_map_measure hsm.aestronglyMeasurable
    (qlctScaleEquiv M₁ M₂ h₁ h₂).continuous.measurable.aemeasurable).mp hsm

private lemma integrable_comp_qlctScaleEquiv_symm {E : Type*} [NormedAddCommGroup E]
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) {g : EuclideanSpace ℝ (Fin 2) → E}
    (hg : Integrable g volume) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      g ((qlctScaleEquiv M₁ M₂ h₁ h₂).symm ξ)) volume := by
  have hmap : Measure.map (qlctScaleEquiv M₁ M₂ h₁ h₂).symm
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal (((2 * Real.pi) ^ 2 * (|M₁ 0 1| * |M₂ 0 1|))⁻¹) • volume := by
    rw [map_volume_diag_cle (qlctScaleEquiv M₁ M₂ h₁ h₂).symm
      (2 * Real.pi * M₁ 0 1) (2 * Real.pi * M₂ 0 1) (by simp) (by simp) (by simp) (by simp),
      abs_inv, show 2 * Real.pi * M₁ 0 1 * (2 * Real.pi * M₂ 0 1) =
        (2 * Real.pi) ^ 2 * (M₁ 0 1 * M₂ 0 1) by ring, abs_mul, abs_mul,
      abs_of_nonneg (by positivity)]
  have hsm := hg.smul_measure
    (c := ENNReal.ofReal (((2 * Real.pi) ^ 2 * (|M₁ 0 1| * |M₂ 0 1|))⁻¹)) ENNReal.ofReal_ne_top
  rw [← hmap] at hsm
  exact (integrable_map_measure hsm.aestronglyMeasurable
    (qlctScaleEquiv M₁ M₂ h₁ h₂).symm.continuous.measurable.aemeasurable).mp hsm

private lemma qlct_prefactor_sq_mul {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) :
    (1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))) ^ 2 *
        ((2 * Real.pi) ^ 2 * (|M₁ 0 1| * |M₂ 0 1|)) = 1 := by
  rw [one_div, inv_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀]
  positivity

private lemma qlctScaleEquiv_symm_coords {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) (w : EuclideanSpace ℝ (Fin 2)) :
    w 0 = 2 * Real.pi * M₁ 0 1 * qlctScaleEquiv M₁ M₂ h₁ h₂ w 0 ∧
      w 1 = 2 * Real.pi * M₂ 0 1 * qlctScaleEquiv M₁ M₂ h₁ h₂ w 1 := by
  have hw := (qlctScaleEquiv M₁ M₂ h₁ h₂).symm_apply_apply w
  exact ⟨by rw [← qlctScaleEquiv_symm_apply_zero M₁ M₂ h₁ h₂, hw],
    by rw [← qlctScaleEquiv_symm_apply_one M₁ M₂ h₁ h₂, hw]⟩

private lemma ae_pos_norm_qlctScaleEquiv {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) :
    ∀ᵐ w : EuclideanSpace ℝ (Fin 2) ∂volume, 0 < ‖qlctScaleEquiv M₁ M₂ h₁ h₂ w‖ := by
  have hzero : ∀ᵐ w : EuclideanSpace ℝ (Fin 2) ∂volume, w ≠ 0 := by
    rw [ae_iff]; simp only [Classical.not_not]; exact measure_singleton 0
  refine hzero.mono fun w hw0 ↦ norm_pos_iff.mpr fun h0 ↦ hw0 ?_
  have hsym := congrArg (qlctScaleEquiv M₁ M₂ h₁ h₂).symm h0
  rwa [(qlctScaleEquiv M₁ M₂ h₁ h₂).symm_apply_apply, map_zero] at hsym

private lemma memLp_chirpPhase (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) :
    MemLp (fun x ↦ NormedSpace.exp (θ₁ x • quatI) * f x * NormedSpace.exp (θ₂ x • quatJ))
      2 volume :=
  hf.norm.mono' (((continuous_exp_smul_quat hθ₁ quatI).aestronglyMeasurable.mul
    hf.aestronglyMeasurable).mul (continuous_exp_smul_quat hθ₂ quatJ).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [norm_mul, norm_mul, norm_exp_smul_quatI, norm_exp_smul_quatJ, one_mul, mul_one])

private def chirpPhaseL2Fun (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (memLp_chirpPhase θ₁ θ₂ hθ₁ hθ₂ (Lp.memLp f)).toLp
    (fun x ↦ NormedSpace.exp (θ₁ x • quatI) * f x * NormedSpace.exp (θ₂ x • quatJ))

private lemma coeFn_chirpPhaseL2Fun (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑(chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ f) =ᵐ[volume]
      fun x ↦ NormedSpace.exp (θ₁ x • quatI) * f x * NormedSpace.exp (θ₂ x • quatJ) :=
  (memLp_chirpPhase θ₁ θ₂ hθ₁ hθ₂ (Lp.memLp f)).coeFn_toLp

private lemma continuous_chirpPhaseL2Fun (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂) :
    Continuous (chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂) := by
  refine Metric.continuous_iff.mpr fun a ε hε ↦ ⟨ε, hε, fun b hb ↦ ?_⟩
  have hnorm : ‖chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ b - chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ a‖ = ‖b - a‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ b)
      (chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ a), coeFn_chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ b,
      coeFn_chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ a, Lp.coeFn_sub b a] with x hs1 hb1 ha1 hs2
    rw [hs1, Pi.sub_apply, hb1, ha1, hs2, Pi.sub_apply, ← sub_mul, ← mul_sub,
      norm_mul, norm_mul, norm_exp_smul_quatI, norm_exp_smul_quatJ, one_mul, mul_one]
  simpa [dist_eq_norm, hnorm] using hb

private def innerChirpL2Fun (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (_h₁ : M₁ 0 1 ≠ 0) (_h₂ : M₂ 0 1 ≠ 0) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  chirpPhaseL2Fun (fun x ↦ M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2)
    (fun x ↦ M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2) (by fun_prop) (by fun_prop)

private def qlctScaleL2CLM (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℝ]
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))) •
    Lp.compOfMapLeSmul ℝ (qlctScaleEquiv M₁ M₂ h₁ h₂).continuous.aemeasurable ENNReal.ofReal_ne_top
      (map_volume_qlctScaleEquiv M₁ M₂ h₁ h₂).le

private lemma coeFn_qlctScaleL2CLM (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑(qlctScaleL2CLM M₁ M₂ h₁ h₂ g) =ᵐ[volume] fun w ↦
      (1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))) •
        g (qlctScaleEquiv M₁ M₂ h₁ h₂ w) := by
  let P := Lp.compOfMapLeSmul (E := ℍ) (p := 2) ℝ
    (qlctScaleEquiv M₁ M₂ h₁ h₂).continuous.aemeasurable ENNReal.ofReal_ne_top
    (map_volume_qlctScaleEquiv M₁ M₂ h₁ h₂).le
  filter_upwards [Lp.coeFn_smul (1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))) (P g),
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (qlctScaleEquiv M₁ M₂ h₁ h₂).continuous.aemeasurable
      ENNReal.ofReal_ne_top (map_volume_qlctScaleEquiv M₁ M₂ h₁ h₂).le g] with w hw1 hw2
  change ⇑((1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))) • P g) w = _
  rw [hw1, Pi.smul_apply, hw2, Function.comp_apply]

private lemma twoSidedQLCTL2_eq_factorL2
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    twoSidedQLCTL2 M₁ M₂ h₁ h₂ f =
      chirpPhaseL2Fun (fun w ↦ M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4)
        (fun w ↦ M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4) (by fun_prop) (by fun_prop)
        (qlctScaleL2CLM M₁ M₂ h₁ h₂ (twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ f))) := by
  let outOp := chirpPhaseL2Fun (fun w ↦ M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4)
    (fun w ↦ M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4) (by fun_prop) (by fun_prop)
  let V : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    fun x ↦ outOp (qlctScaleL2CLM M₁ M₂ h₁ h₂ (twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ x)))
  have hV_cont : Continuous V := (continuous_chirpPhaseL2Fun _ _ _ _).comp
    ((qlctScaleL2CLM M₁ M₂ h₁ h₂).continuous.comp
      (twoSidedQFTL2.continuous.comp (continuous_chirpPhaseL2Fun _ _ _ _)))
  let u : ℕ → EuclideanSpace ℝ (Fin 2) → ℍ :=
    fun n ↦ Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) n) f
  have hu_mem (n : ℕ) : MemLp (u n) 2 volume :=
    (Lp.memLp f).mono ((Lp.aestronglyMeasurable f).indicator measurableSet_ball)
      (Eventually.of_forall fun x ↦ norm_indicator_le_norm_self f x)
  have hu_int (n : ℕ) : Integrable (u n) volume := by
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
    exact (integrable_indicator_iff measurableSet_ball).mpr
      (((Lp.memLp f).restrict (Metric.ball 0 n)).integrable (by norm_num))
  have hu_tendsto : Tendsto (fun n : ℕ ↦ (hu_mem n).toLp (u n)) atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_lim : Tendsto (fun n : ℕ ↦ ‖(hu_mem n).toLp (u n) - f‖ ^ 2) atTop (𝓝 0) := by
      have hint_eq (n : ℕ) : ‖(hu_mem n).toLp (u n) - f‖ ^ 2 = ∫ x, ‖u n x - f x‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hu_mem n).toLp (u n)) f, (hu_mem n).coeFn_toLp]
          with x hx1 hx2; rw [hx1, Pi.sub_apply, hx2]
      simp_rw [hint_eq]
      simpa using tendsto_integral_of_dominated_convergence
        (F := fun n x ↦ ‖u n x - f x‖ ^ 2) (f := fun _ ↦ (0 : ℝ)) (fun x ↦ ‖f x‖ ^ 2)
        (fun n ↦ (((hu_mem n).aestronglyMeasurable.sub (Lp.aestronglyMeasurable f)).norm.pow 2))
        ((Lp.memLp f).integrable_norm_pow two_ne_zero)
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) n <;> simp [u, hx])
        (Eventually.of_forall fun x ↦ by
          obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) n := by
            rw [Metric.mem_ball, dist_zero_right]; exact hN.trans_le (Nat.cast_le.mpr hn)
          simp [u, hx])
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ by dsimp only [Function.comp_apply]; rw [Real.sqrt_sq (norm_nonneg _)]
  have hagree (n : ℕ) :
      twoSidedQLCTL2 M₁ M₂ h₁ h₂ ((hu_mem n).toLp (u n)) = V ((hu_mem n).toLp (u n)) := by
    let unL2 := (hu_mem n).toLp (u n)
    have h_in_mem : MemLp (qlctInnerChirp M₁ M₂ h₁ h₂ (u n)) 2 volume := by
      rw [show qlctInnerChirp M₁ M₂ h₁ h₂ (u n) = _ from
        funext (qlctInnerChirp_def M₁ M₂ h₁ h₂ (u n))]
      exact memLp_chirpPhase _ _ (by fun_prop) (by fun_prop) (hu_mem n)
    have h_in_int : Integrable (qlctInnerChirp M₁ M₂ h₁ h₂ (u n)) volume :=
      (hu_int n).norm.mono' h_in_mem.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [norm_qlctInnerChirp])
    have h_in_lp : innerChirpL2Fun M₁ M₂ h₁ h₂ unL2 =
        h_in_mem.toLp (qlctInnerChirp M₁ M₂ h₁ h₂ (u n)) := by
      ext1
      filter_upwards [coeFn_chirpPhaseL2Fun (fun x ↦ M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2)
        (fun x ↦ M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2) (by fun_prop) (by fun_prop) unL2,
        (hu_mem n).coeFn_toLp, h_in_mem.coeFn_toLp] with x hx1 hx2 hx3
      change ⇑(innerChirpL2Fun M₁ M₂ h₁ h₂ unL2) x = _ at hx1
      rw [hx1, hx2, hx3, qlctInnerChirp_def]
    have h_qft : ⇑(twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ unL2)) =ᵐ[volume]
        twoSidedQFT (qlctInnerChirp M₁ M₂ h₁ h₂ (u n)) := by
      rw [h_in_lp]; exact coeFn_twoSidedQFTL2_toLp h_in_int h_in_mem
    have hqmp : QuasiMeasurePreserving (qlctScaleEquiv M₁ M₂ h₁ h₂) volume volume :=
      ⟨(qlctScaleEquiv M₁ M₂ h₁ h₂).continuous.aemeasurable, by
        rw [map_volume_qlctScaleEquiv M₁ M₂ h₁ h₂]
        exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _⟩
    ext1
    filter_upwards [coeFn_twoSidedQLCTL2_toLp h₁ h₂ (hu_int n) (hu_mem n),
      coeFn_chirpPhaseL2Fun _ _ _ _ (qlctScaleL2CLM M₁ M₂ h₁ h₂
        (twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ unL2))),
      coeFn_qlctScaleL2CLM M₁ M₂ h₁ h₂ (twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ unL2)),
      hqmp.ae_eq_comp h_qft] with w hwL hw_out hw_sc hw_qft
    dsimp only [Function.comp_apply] at hw_qft
    rw [hwL, twoSidedQLCT_eq_qlctOuterChirp_twoSidedQFT h₁ h₂ (u n) w, qlctOuterChirp_def]
    change _ = outOp (qlctScaleL2CLM M₁ M₂ h₁ h₂
      (twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ unL2))) w
    rw [hw_out, hw_sc, hw_qft, mul_smul_comm, smul_mul_assoc]; rfl
  exact tendsto_nhds_unique
    ((twoSidedQLCTL2 M₁ M₂ h₁ h₂).continuous.tendsto f |>.comp hu_tendsto)
    (((hV_cont.tendsto f).comp hu_tendsto).congr fun n ↦ (hagree n).symm)

private lemma norm_twoSidedQLCTL2_ae
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ f w‖) =ᵐ[volume]
      fun w ↦ (1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))) *
        ‖twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ f) (qlctScaleEquiv M₁ M₂ h₁ h₂ w)‖ := by
  have heq := twoSidedQLCTL2_eq_factorL2 M₁ M₂ h₁ h₂ f
  let g := twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ f)
  filter_upwards [coeFn_chirpPhaseL2Fun _ _ _ _ (qlctScaleL2CLM M₁ M₂ h₁ h₂ g),
    coeFn_qlctScaleL2CLM M₁ M₂ h₁ h₂ g] with w hw1 hw2
  rw [heq, hw1, norm_mul, norm_mul, norm_exp_smul_quatI, norm_exp_smul_quatJ, one_mul, mul_one,
    hw2, norm_smul, Real.norm_of_nonneg (by positivity)]

private lemma eq_zero_of_lintegral_coord_sq_mul_norm_sq_eq_zero (s : Fin 2)
    (g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (hg0 : ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (x s ^ 2 * ‖g x‖ ^ 2) = 0) :
    g = 0 := by
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single s (1 : ℝ)
  have hmeas_g : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x s ^ 2 * ‖g x‖ ^ 2)
      volume :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) s).pow 2).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable g).norm.pow 2)
  have hplane_null : volume {x : EuclideanSpace ℝ (Fin 2) | x s = 0} = 0 := by
    have hsub : {x : EuclideanSpace ℝ (Fin 2) | x s = 0} =
        ((Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin 2))))ᗮ :
          Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x
      rw [Set.mem_ofPred_eq, SetLike.mem_coe,
        Submodule.mem_orthogonal_singleton_iff_inner_left]
      dsimp only [e]; rw [inner_euclideanSingle_one]
    rw [hsub]
    refine Measure.addHaar_submodule volume
      (Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin 2))))ᗮ fun htop ↦ ?_
    have h0 : ⟪e, e⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (htop.symm ▸ Submodule.mem_top)
    rw [real_inner_self_eq_norm_sq, norm_euclideanSingle_one, one_pow] at h0; exact one_ne_zero h0
  have hne0 : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, x s ≠ 0 := by
    rw [ae_iff]; simpa only [Classical.not_not] using hplane_null
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [(lintegral_eq_zero_iff' hmeas_g.aemeasurable.ennreal_ofReal).mp hg0, hne0]
    with x hx0 hxne
  rcases mul_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hx0) (by positivity)) with h1 | h2
  · exact absurd (sq_eq_zero_iff.mp h1) hxne
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)

/-! ### 2. Directional `L²` and `L¹ ∩ L²` Heisenberg uncertainty for QFT and QLCT -/

private lemma integrable_split_coord_sq (s : Fin 2)
    {g : EuclideanSpace ℝ (Fin 2) → ℍ} {c : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x s ^ 2 * ‖g x‖ ^ 2) volume)
    (hc_meas : AEStronglyMeasurable c volume) (hc_le : ∀ᵐ x ∂volume, ‖c x‖ ^ 2 ≤ ‖g x‖ ^ 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ⟪x - 0, EuclideanSpace.single s (1 : ℝ)⟫ ^ 2 * ‖c x‖ ^ 2) volume := by
  have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ⟪x - 0, EuclideanSpace.single s (1 : ℝ)⟫ ^ 2 * ‖c x‖ ^ 2) volume :=
    ((((continuous_id.sub continuous_const).inner continuous_const).pow 2).aestronglyMeasurable).mul
      (hc_meas.norm.pow 2)
  refine hg.mono' hm (hc_le.mono fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), sub_zero, inner_euclideanSingle_one]
  exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)

/-- **Square-root directional Heisenberg uncertainty for `twoSidedQFTL2`**:
`(1 / (4 * Real.pi)) * ∫ x, ‖f x‖ ^ 2 ≤ Real.sqrt (∫ x, x s ^ 2 * ‖f x‖ ^ 2) *`
`Real.sqrt (∫ ξ, ξ s ^ 2 * ‖twoSidedQFTL2 f ξ‖ ^ 2)`. -/
theorem sqrt_heisenberg_twoSidedQFTL2 (s : Fin 2)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (hx : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x s ^ 2 * ‖f x‖ ^ 2) volume)
    (hξ : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ξ s ^ 2 * ‖twoSidedQFTL2 f ξ‖ ^ 2) volume) :
    1 / (4 * Real.pi) * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ≤
      Real.sqrt (∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2) *
        Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 2), ξ s ^ 2 * ‖twoSidedQFTL2 f ξ‖ ^ 2) := by
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single s (1 : ℝ)
  let fP : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := splitPlusCLM.compLp f
  let fM : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := splitMinusCLM.compLp f
  have hsplit_x : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖f x‖ ^ 2) =ᵐ[volume]
      fun x ↦ ‖fP x‖ ^ 2 + ‖fM x‖ ^ 2 := by
    filter_upwards [splitPlusCLM.coeFn_compLp f, splitMinusCLM.coeFn_compLp f] with x hxP hxM
    rw [hxP, hxM, norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq]
  have hsplit_wx : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x s ^ 2 * ‖f x‖ ^ 2) =ᵐ[volume]
      fun x ↦ ⟪x - 0, e⟫ ^ 2 * ‖fP x‖ ^ 2 + ⟪x - 0, e⟫ ^ 2 * ‖fM x‖ ^ 2 :=
    hsplit_x.mono fun x hx_eq ↦ by
      dsimp only at hx_eq ⊢; dsimp only [e]
      rw [sub_zero, inner_euclideanSingle_one, hx_eq, mul_add]
  have hsplit_wξ : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ s ^ 2 * ‖twoSidedQFTL2 f ξ‖ ^ 2) =ᵐ[volume]
      fun ξ ↦ reflectSnd ξ s ^ 2 * ‖(𝓕 fP : Lp ℂ 2 volume) (reflectSnd ξ)‖ ^ 2 +
        ⟪ξ - 0, e⟫ ^ 2 * ‖(𝓕 fM : Lp ℂ 2 volume) ξ‖ ^ 2 := by
    filter_upwards [splitPlusCLM_coeFn_twoSidedQFTL2 f, splitMinusCLM_coeFn_twoSidedQFTL2 f]
      with ξ hP hM
    dsimp only [e]; rw [norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (twoSidedQFTL2 f ξ),
      hP, hM, reflectSnd_coord_sq, sub_zero, inner_euclideanSingle_one, mul_add]
  have hxP := integrable_split_coord_sq s hx (Lp.aestronglyMeasurable fP)
    ((splitPlusCLM.coeFn_compLp f).mono fun x hx_eq ↦ by
      rw [hx_eq]; linarith [norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x),
        sq_nonneg ‖splitMinusCLM (f x)‖])
  have hxM := integrable_split_coord_sq s hx (Lp.aestronglyMeasurable fM)
    ((splitMinusCLM.coeFn_compLp f).mono fun x hx_eq ↦ by
      rw [hx_eq]; linarith [norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x),
        sq_nonneg ‖splitPlusCLM (f x)‖])
  have hξPr : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      reflectSnd ξ s ^ 2 * ‖(𝓕 fP : Lp ℂ 2 volume) (reflectSnd ξ)‖ ^ 2) volume := by
    have hm : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        reflectSnd ξ s ^ 2 * ‖(𝓕 fP : Lp ℂ 2 volume) (reflectSnd ξ)‖ ^ 2) volume :=
      ((((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) s).comp reflectSnd.continuous).pow
          2).aestronglyMeasurable).mul
        (((Lp.aestronglyMeasurable (𝓕 fP : Lp ℂ 2 volume)).comp_quasiMeasurePreserving
          measurePreserving_reflectSnd.quasiMeasurePreserving).norm.pow 2)
    refine hξ.mono' hm ((splitPlusCLM_coeFn_twoSidedQFTL2 f).mono fun ξ hP ↦ ?_)
    dsimp only at hP ⊢; rw [Real.norm_of_nonneg (by positivity), reflectSnd_coord_sq, ← hP]
    have hle : ‖splitPlusCLM (twoSidedQFTL2 f ξ)‖ ^ 2 ≤ ‖twoSidedQFTL2 f ξ‖ ^ 2 := by
      linarith [norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (twoSidedQFTL2 f ξ),
        sq_nonneg ‖splitMinusCLM (twoSidedQFTL2 f ξ)‖]
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  have hξP : Integrable (fun η : EuclideanSpace ℝ (Fin 2) ↦
      ⟪η - 0, e⟫ ^ 2 * ‖(𝓕 fP : Lp ℂ 2 volume) η‖ ^ 2) volume := by
    change Integrable ((fun η : EuclideanSpace ℝ (Fin 2) ↦
      η s ^ 2 * ‖(𝓕 fP : Lp ℂ 2 volume) η‖ ^ 2) ∘ reflectSnd) volume at hξPr
    exact ((measurePreserving_reflectSnd.integrable_comp_emb
      reflectSnd.toHomeomorph.measurableEmbedding).mp hξPr).congr
      (Eventually.of_forall fun η ↦ by dsimp only [e]; rw [sub_zero, inner_euclideanSingle_one])
  have hξM := integrable_split_coord_sq s hξ (Lp.aestronglyMeasurable (𝓕 fM))
    ((splitMinusCLM_coeFn_twoSidedQFTL2 f).mono fun ξ hM ↦ by
      rw [← hM]; linarith [norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (twoSidedQFTL2 f ξ),
        sq_nonneg ‖splitPlusCLM (twoSidedQFTL2 f ξ)‖])
  have hM_eq : ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 = (∫ x, ‖fP x‖ ^ 2) + ∫ x, ‖fM x‖ ^ 2 :=
    (integral_congr_ae hsplit_x).trans (integral_add ((Lp.memLp fP).integrable_norm_pow
      two_ne_zero) ((Lp.memLp fM).integrable_norm_pow two_ne_zero))
  have hA_eq : ∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2 =
      (∫ x, ⟪x - 0, e⟫ ^ 2 * ‖fP x‖ ^ 2) + ∫ x, ⟪x - 0, e⟫ ^ 2 * ‖fM x‖ ^ 2 :=
    (integral_congr_ae hsplit_wx).trans (integral_add hxP hxM)
  have hB_P_eq : ∫ η : EuclideanSpace ℝ (Fin 2), ⟪η - 0, e⟫ ^ 2 * ‖(𝓕 fP : Lp ℂ 2 volume) η‖ ^ 2 =
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        reflectSnd ξ s ^ 2 * ‖(𝓕 fP : Lp ℂ 2 volume) (reflectSnd ξ)‖ ^ 2 := by
    rw [← measurePreserving_reflectSnd.integral_comp reflectSnd.toHomeomorph.measurableEmbedding]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
      dsimp only [Function.comp_apply, e]; rw [sub_zero, inner_euclideanSingle_one])
  have hB_eq : ∫ ξ : EuclideanSpace ℝ (Fin 2), ξ s ^ 2 * ‖twoSidedQFTL2 f ξ‖ ^ 2 =
      (∫ η, ⟪η - 0, e⟫ ^ 2 * ‖(𝓕 fP : Lp ℂ 2 volume) η‖ ^ 2) +
        ∫ ξ, ⟪ξ - 0, e⟫ ^ 2 * ‖(𝓕 fM : Lp ℂ 2 volume) ξ‖ ^ 2 := by
    rw [integral_congr_ae hsplit_wξ, integral_add hξPr hξM, hB_P_eq]
  set AP := ∫ x, ⟪x - 0, e⟫ ^ 2 * ‖fP x‖ ^ 2
  set AM := ∫ x, ⟪x - 0, e⟫ ^ 2 * ‖fM x‖ ^ 2
  set BP := ∫ η, ⟪η - 0, e⟫ ^ 2 * ‖(𝓕 fP : Lp ℂ 2 volume) η‖ ^ 2
  set BM := ∫ ξ, ⟪ξ - 0, e⟫ ^ 2 * ‖(𝓕 fM : Lp ℂ 2 volume) ξ‖ ^ 2
  have hAP : 0 ≤ AP := integral_nonneg fun _ ↦ by positivity
  have hAM : 0 ≤ AM := integral_nonneg fun _ ↦ by positivity
  have hBP : 0 ≤ BP := integral_nonneg fun _ ↦ by positivity
  have hBM : 0 ≤ BM := integral_nonneg fun _ ↦ by positivity
  have hcs : Real.sqrt AP * Real.sqrt BP + Real.sqrt AM * Real.sqrt BM ≤
      Real.sqrt (AP + AM) * Real.sqrt (BP + BM) := by
    have hsq : (Real.sqrt AP * Real.sqrt BP + Real.sqrt AM * Real.sqrt BM) ^ 2 ≤
        (AP + AM) * (BP + BM) := by
      have hid : (Real.sqrt AP * Real.sqrt BP + Real.sqrt AM * Real.sqrt BM) ^ 2 +
          (Real.sqrt AP * Real.sqrt BM - Real.sqrt AM * Real.sqrt BP) ^ 2 =
          Real.sqrt AP ^ 2 * Real.sqrt BP ^ 2 + Real.sqrt AM ^ 2 * Real.sqrt BM ^ 2 +
            Real.sqrt AP ^ 2 * Real.sqrt BM ^ 2 + Real.sqrt AM ^ 2 * Real.sqrt BP ^ 2 := by ring
      rw [Real.sq_sqrt hAP, Real.sq_sqrt hAM, Real.sq_sqrt hBP, Real.sq_sqrt hBM] at hid
      nlinarith [sq_nonneg (Real.sqrt AP * Real.sqrt BM - Real.sqrt AM * Real.sqrt BP)]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_mul (add_nonneg hAP hAM)] at hsqrt
  rw [hM_eq, hA_eq, hB_eq, mul_add]
  exact (add_le_add (sqrt_directional_heisenberg_uncertainty_L2 (norm_euclideanSingle_one s)
    0 0 fP hxP hξP) (sqrt_directional_heisenberg_uncertainty_L2 (norm_euclideanSingle_one s)
    0 0 fM hxM hξM)).trans hcs

/-- **Squared directional Heisenberg uncertainty for `twoSidedQFTL2`**:
`(∫ x, ‖f x‖ ^ 2) ^ 2 ≤ 16 * Real.pi ^ 2 * (∫ x, x s ^ 2 * ‖f x‖ ^ 2) *`
`(∫ ξ, ξ s ^ 2 * ‖twoSidedQFTL2 f ξ‖ ^ 2)`. -/
theorem heisenberg_twoSidedQFTL2 (s : Fin 2)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (hx : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x s ^ 2 * ‖f x‖ ^ 2) volume)
    (hξ : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ξ s ^ 2 * ‖twoSidedQFTL2 f ξ‖ ^ 2) volume) :
    (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ^ 2 ≤
      16 * Real.pi ^ 2 * (∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2) *
        (∫ ξ : EuclideanSpace ℝ (Fin 2), ξ s ^ 2 * ‖twoSidedQFTL2 f ξ‖ ^ 2) := by
  have hsq := pow_le_pow_left₀ (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
    (sqrt_heisenberg_twoSidedQFTL2 s f hx hξ) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity),
    Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity), one_div, inv_pow,
    show (4 * Real.pi) ^ 2 = 16 * Real.pi ^ 2 by ring, inv_mul_le_iff₀ (by positivity)] at hsq
  linarith

/-- **Unconditional `ℝ≥0∞` directional Heisenberg uncertainty for `twoSidedQFTL2`**:
requires no moment-integrability hypotheses, interpreting infinite second moments as `⊤`. -/
theorem lintegral_heisenberg_twoSidedQFTL2 (s : Fin 2)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    (∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖f x‖ ^ 2)) ^ 2 ≤
      ENNReal.ofReal (16 * Real.pi ^ 2) *
        (∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (x s ^ 2 * ‖f x‖ ^ 2)) *
        (∫⁻ ξ : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal (ξ s ^ 2 * ‖twoSidedQFTL2 f ξ‖ ^ 2)) := by
  set A : ℝ≥0∞ := ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (x s ^ 2 * ‖f x‖ ^ 2)
  set B : ℝ≥0∞ := ∫⁻ ξ : EuclideanSpace ℝ (Fin 2),
    ENNReal.ofReal (ξ s ^ 2 * ‖twoSidedQFTL2 f ξ‖ ^ 2)
  have h16pi_ne : ENNReal.ofReal (16 * Real.pi ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith [sq_pos_of_pos Real.pi_pos]
  have hzero_mass (hf_zero : f = 0) :
      ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖f x‖ ^ 2) = 0 :=
    (lintegral_eq_zero_iff'
      (((Lp.aestronglyMeasurable f).norm.pow 2).aemeasurable.ennreal_ofReal)).mpr
      ((Lp.coeFn_zero ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))).mono fun x hx0 ↦ by
        simp only [hf_zero, Pi.pow_apply, Pi.zero_apply]
        rw [hx0, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero])
  by_cases hf0 : ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖f x‖ ^ 2) = 0
  · rw [hf0, zero_pow two_ne_zero]; exact zero_le
  by_cases hA_top : A = ⊤
  · have hB_ne0 : B ≠ 0 := fun hB0 ↦ by
      have hF0 := eq_zero_of_lintegral_coord_sq_mul_norm_sq_eq_zero s (twoSidedQFTL2 f) hB0
      have hnorm := norm_twoSidedQFTL2 f; rw [hF0, norm_zero] at hnorm
      exact hf0 (hzero_mass (norm_eq_zero.mp hnorm.symm))
    rw [hA_top, ENNReal.mul_top h16pi_ne, ENNReal.top_mul hB_ne0]; exact le_top
  by_cases hB_top : B = ⊤
  · have hA_ne0 : A ≠ 0 := fun hA0 ↦
      hf0 (hzero_mass (eq_zero_of_lintegral_coord_sq_mul_norm_sq_eq_zero s f hA0))
    rw [hB_top, ENNReal.mul_top (mul_ne_zero h16pi_ne hA_ne0)]; exact le_top
  have hx : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x s ^ 2 * ‖f x‖ ^ 2) volume :=
    ⟨(((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) s).pow 2).aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable f).norm.pow 2), by
      rw [HasFiniteIntegral, show ∫⁻ x, ‖x s ^ 2 * ‖f x‖ ^ 2‖ₑ = A from
        lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (by positivity)]
      exact Ne.lt_top hA_top⟩
  have hξ : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ξ s ^ 2 * ‖twoSidedQFTL2 f ξ‖ ^ 2) volume :=
    ⟨(((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) s).pow 2).aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable (twoSidedQFTL2 f)).norm.pow 2), by
      rw [HasFiniteIntegral, show ∫⁻ ξ, ‖ξ s ^ 2 * ‖twoSidedQFTL2 f ξ‖ ^ 2‖ₑ = B from
        lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (by positivity)]
      exact Ne.lt_top hB_top⟩
  rw [(ofReal_integral_eq_lintegral_ofReal ((Lp.memLp f).integrable_norm_pow two_ne_zero)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm,
      show A = ENNReal.ofReal (∫ x, x s ^ 2 * ‖f x‖ ^ 2) from
        (ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall fun _ ↦ by positivity)).symm,
      show B = ENNReal.ofReal (∫ ξ, ξ s ^ 2 * ‖twoSidedQFTL2 f ξ‖ ^ 2) from
        (ofReal_integral_eq_lintegral_ofReal hξ (Eventually.of_forall fun _ ↦ by positivity)).symm,
      ← ENNReal.ofReal_pow (integral_nonneg fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))]
  exact ENNReal.ofReal_le_ofReal (heisenberg_twoSidedQFTL2 s f hx hξ)

private lemma qlct_scale_coord_eq {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) (s : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    w s = 2 * Real.pi * (if s = 0 then M₁ 0 1 else M₂ 0 1) * qlctScaleEquiv M₁ M₂ h₁ h₂ w s := by
  fin_cases s <;> dsimp <;> simp only [qlctScaleEquiv_apply_zero, qlctScaleEquiv_apply_one]
  · field_simp [h₁]
  · field_simp [h₂]

private lemma ae_norm_innerChirp_sq_eq (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖innerChirpL2Fun M₁ M₂ h₁ h₂ f x‖ ^ 2) =ᵐ[volume]
      fun x ↦ ‖f x‖ ^ 2 :=
  (coeFn_chirpPhaseL2Fun _ _ _ _ f).mono fun x hx ↦ by
    dsimp only at hx ⊢
    rw [show (innerChirpL2Fun M₁ M₂ h₁ h₂ f : EuclideanSpace ℝ (Fin 2) → ℍ) x = _ from hx,
      norm_mul, norm_mul, norm_exp_smul_quatI, norm_exp_smul_quatJ, one_mul, mul_one]

/-- **Squared directional Heisenberg uncertainty for `twoSidedQLCTL2`**:
`(|B| ^ 2 / 4) * (∫ x, ‖f x‖ ^ 2) ^ 2 ≤ (∫ x, x s ^ 2 * ‖f x‖ ^ 2) *`
`(∫ w, w s ^ 2 * ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ f w‖ ^ 2)`, where
`B := if s = 0 then M₁ 0 1 else M₂ 0 1`. -/
theorem heisenberg_twoSidedQLCTL2
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (s : Fin 2) (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (hx : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x s ^ 2 * ‖f x‖ ^ 2) volume)
    (hw : Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦
      w s ^ 2 * ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ f w‖ ^ 2) volume) :
    let B := if s = 0 then M₁ 0 1 else M₂ 0 1
    (|B| ^ 2 / 4) * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ^ 2 ≤
      (∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2) *
        (∫ w : EuclideanSpace ℝ (Fin 2), w s ^ 2 * ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ f w‖ ^ 2) := by
  intro B
  let σ := qlctScaleEquiv M₁ M₂ h₁ h₂
  let c : ℝ := 1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
    ((2 * Real.pi * B) ^ 2 * c ^ 2) *
      (ξ s ^ 2 * ‖twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ f) ξ‖ ^ 2)
  have hB : B ≠ 0 := by dsimp [B]; split_ifs <;> assumption
  have hc_ne : (2 * Real.pi * B) ^ 2 * c ^ 2 ≠ 0 := by dsimp [c]; positivity
  have hae : (fun w : EuclideanSpace ℝ (Fin 2) ↦
      w s ^ 2 * ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ f w‖ ^ 2) =ᵐ[volume] fun w ↦ F (σ w) :=
    (norm_twoSidedQLCTL2_ae M₁ M₂ h₁ h₂ f).mono fun w hw' ↦ by
      dsimp only at hw'; dsimp only [F]; rw [hw', mul_pow, qlct_scale_coord_eq h₁ h₂ s w]; ring
  have hF_int : Integrable F volume :=
    (integrable_comp_qlctScaleEquiv_symm h₁ h₂ (hw.congr hae)).congr
      (Eventually.of_forall fun ξ ↦ by dsimp only; rw [σ.apply_symm_apply])
  have hξ_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ξ s ^ 2 * ‖twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ f) ξ‖ ^ 2) volume :=
    (integrable_const_mul_iff hc_ne.isUnit _).mp hF_int
  have hw_eq : ∫ w : EuclideanSpace ℝ (Fin 2), w s ^ 2 * ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ f w‖ ^ 2 =
      (2 * Real.pi) ^ 2 * B ^ 2 *
        ∫ ξ : EuclideanSpace ℝ (Fin 2),
          ξ s ^ 2 * ‖twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ f) ξ‖ ^ 2 := by
    rw [integral_congr_ae hae, integral_comp_qlctScaleEquiv h₁ h₂ F, smul_eq_mul]
    dsimp only [F]; rw [integral_const_mul, ← mul_assoc]
    have hcan : (2 * Real.pi) ^ 2 * (|M₁ 0 1| * |M₂ 0 1|) * ((2 * Real.pi * B) ^ 2 * c ^ 2) =
        (2 * Real.pi) ^ 2 * B ^ 2 := by
      dsimp only [c]; linear_combination ((2 * Real.pi) ^ 2 * B ^ 2) * qlct_prefactor_sq_mul h₁ h₂
    rw [hcan]
  have hchirp := ae_norm_innerChirp_sq_eq M₁ M₂ h₁ h₂ f
  have hchirp_w : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      x s ^ 2 * ‖innerChirpL2Fun M₁ M₂ h₁ h₂ f x‖ ^ 2) =ᵐ[volume] fun x ↦ x s ^ 2 * ‖f x‖ ^ 2 :=
    hchirp.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
  have hqft := heisenberg_twoSidedQFTL2 s (innerChirpL2Fun M₁ M₂ h₁ h₂ f)
    (hx.congr hchirp_w.symm) hξ_int
  rw [integral_congr_ae hchirp, integral_congr_ae hchirp_w] at hqft
  have hmul := mul_le_mul_of_nonneg_left hqft (show (0 : ℝ) ≤ |B| ^ 2 / 4 by positivity)
  calc (|B| ^ 2 / 4) * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ^ 2
      ≤ (|B| ^ 2 / 4) * (16 * Real.pi ^ 2 * (∫ x, x s ^ 2 * ‖f x‖ ^ 2) *
          (∫ ξ, ξ s ^ 2 * ‖twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ f) ξ‖ ^ 2)) := hmul
    _ = (∫ x, x s ^ 2 * ‖f x‖ ^ 2) * ((2 * Real.pi) ^ 2 * B ^ 2 *
          ∫ ξ, ξ s ^ 2 * ‖twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ f) ξ‖ ^ 2) := by
        rw [sq_abs]; ring
    _ = (∫ x, x s ^ 2 * ‖f x‖ ^ 2) * (∫ w, w s ^ 2 * ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ f w‖ ^ 2) := by
        rw [← hw_eq]

private lemma sqrt_heisenberg_of_sq {B M A W : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hsq : (|B| ^ 2 / 4) * M ^ 2 ≤ A * W) : (|B| / 2) * M ≤ Real.sqrt A * Real.sqrt W := by
  rw [show (|B| ^ 2 / 4) * M ^ 2 = ((|B| / 2) * M) ^ 2 by ring,
    show A * W = (Real.sqrt A * Real.sqrt W) ^ 2 by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hW]]
    at hsq
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (mul_nonneg (by positivity) hM), Real.sqrt_sq (by positivity)] at hsqrt

/-- **Square-root directional Heisenberg uncertainty for `twoSidedQLCTL2`**:
`(|B| / 2) * ∫ x, ‖f x‖ ^ 2 ≤ Real.sqrt (∫ x, x s ^ 2 * ‖f x‖ ^ 2) *`
`Real.sqrt (∫ w, w s ^ 2 * ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ f w‖ ^ 2)`. -/
theorem sqrt_heisenberg_twoSidedQLCTL2
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (s : Fin 2) (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (hx : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x s ^ 2 * ‖f x‖ ^ 2) volume)
    (hw : Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦
      w s ^ 2 * ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ f w‖ ^ 2) volume) :
    let B := if s = 0 then M₁ 0 1 else M₂ 0 1
    (|B| / 2) * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ≤
      Real.sqrt (∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2) *
        Real.sqrt (∫ w : EuclideanSpace ℝ (Fin 2),
          w s ^ 2 * ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ f w‖ ^ 2) :=
  sqrt_heisenberg_of_sq (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ by positivity) (integral_nonneg fun _ ↦ by positivity)
    (heisenberg_twoSidedQLCTL2 h₁ h₂ s f hx hw)

/-- **Unconditional `ℝ≥0∞` directional Heisenberg uncertainty for `twoSidedQLCTL2`**:
requires no moment-integrability hypotheses, interpreting infinite second moments as `⊤`. -/
theorem lintegral_heisenberg_twoSidedQLCTL2
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (s : Fin 2) (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    let B := if s = 0 then M₁ 0 1 else M₂ 0 1
    ENNReal.ofReal (|B| ^ 2 / 4) *
        (∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖f x‖ ^ 2)) ^ 2 ≤
      (∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (x s ^ 2 * ‖f x‖ ^ 2)) *
        (∫⁻ w : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal (w s ^ 2 * ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ f w‖ ^ 2)) := by
  intro B
  let σ := qlctScaleEquiv M₁ M₂ h₁ h₂
  let c : ℝ := 1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
    ((2 * Real.pi * B) ^ 2 * c ^ 2) *
      (ξ s ^ 2 * ‖twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ f) ξ‖ ^ 2)
  have hchirp := ae_norm_innerChirp_sq_eq M₁ M₂ h₁ h₂ f
  have hmass :
      (∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖innerChirpL2Fun M₁ M₂ h₁ h₂ f x‖ ^ 2)) =
        ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖f x‖ ^ 2) :=
    lintegral_congr_ae (hchirp.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hx_eq :
      (∫⁻ x : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal (x s ^ 2 * ‖innerChirpL2Fun M₁ M₂ h₁ h₂ f x‖ ^ 2)) =
        ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (x s ^ 2 * ‖f x‖ ^ 2) :=
    lintegral_congr_ae (hchirp.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hw_eq :
      (∫⁻ w : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal (w s ^ 2 * ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ f w‖ ^ 2)) =
        ENNReal.ofReal ((2 * Real.pi) ^ 2 * B ^ 2) *
          (∫⁻ ξ : EuclideanSpace ℝ (Fin 2),
            ENNReal.ofReal (ξ s ^ 2 * ‖twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ f) ξ‖ ^ 2)) := by
    have hae : (fun w : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (w s ^ 2 * ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ f w‖ ^ 2)) =ᵐ[volume]
        fun w ↦ ENNReal.ofReal (F (σ w)) :=
      (norm_twoSidedQLCTL2_ae M₁ M₂ h₁ h₂ f).mono fun w hw ↦ congrArg ENNReal.ofReal (by
        dsimp only at hw; dsimp only [F, c]; rw [hw, mul_pow, qlct_scale_coord_eq h₁ h₂ s w]; ring)
    have hξ_meas : AEMeasurable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (ξ s ^ 2 *
          ‖twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ f) ξ‖ ^ 2)) volume :=
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) s).pow 2).aemeasurable.mul
        ((Lp.aestronglyMeasurable
          (twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ f))).norm.aemeasurable.pow_const
          2)).ennreal_ofReal
    have hF_meas : AEMeasurable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (F ξ)) volume :=
      (aemeasurable_const.mul (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) s).pow
        2).aemeasurable.mul ((Lp.aestronglyMeasurable
          (twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ f))).norm.aemeasurable.pow_const
          2))).ennreal_ofReal
    have hF_map : AEMeasurable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (F ξ))
        (Measure.map σ volume) := by
      rw [map_volume_qlctScaleEquiv M₁ M₂ h₁ h₂]; exact hF_meas.smul_measure _
    have hmap := lintegral_map' hF_map σ.continuous.measurable.aemeasurable
    rw [map_volume_qlctScaleEquiv M₁ M₂ h₁ h₂, lintegral_smul_measure] at hmap
    rw [lintegral_congr_ae hae, ← hmap]
    have hconst : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (F ξ)) =
        fun ξ ↦ ENNReal.ofReal ((2 * Real.pi * B) ^ 2 * c ^ 2) *
          ENNReal.ofReal (ξ s ^ 2 *
            ‖twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ f) ξ‖ ^ 2) := by
      funext ξ; dsimp only [F]; rw [← ENNReal.ofReal_mul (by positivity)]
    rw [hconst, lintegral_const_mul'' _ hξ_meas, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; dsimp only [c]
    linear_combination ((2 * Real.pi) ^ 2 * B ^ 2) * qlct_prefactor_sq_mul h₁ h₂
  have hqft := lintegral_heisenberg_twoSidedQFTL2 s (innerChirpL2Fun M₁ M₂ h₁ h₂ f)
  rw [hmass, hx_eq] at hqft
  calc ENNReal.ofReal (|B| ^ 2 / 4) *
        (∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖f x‖ ^ 2)) ^ 2
      ≤ ENNReal.ofReal (|B| ^ 2 / 4) *
          (ENNReal.ofReal (16 * Real.pi ^ 2) *
            (∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (x s ^ 2 * ‖f x‖ ^ 2)) *
            (∫⁻ ξ : EuclideanSpace ℝ (Fin 2),
              ENNReal.ofReal (ξ s ^ 2 *
                ‖twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ f) ξ‖ ^ 2))) := by
        gcongr
    _ = (∫⁻ x, ENNReal.ofReal (x s ^ 2 * ‖f x‖ ^ 2)) *
          ((ENNReal.ofReal (|B| ^ 2 / 4) * ENNReal.ofReal (16 * Real.pi ^ 2)) *
            (∫⁻ ξ, ENNReal.ofReal (ξ s ^ 2 *
              ‖twoSidedQFTL2 (innerChirpL2Fun M₁ M₂ h₁ h₂ f) ξ‖ ^ 2))) := by ring
    _ = (∫⁻ x, ENNReal.ofReal (x s ^ 2 * ‖f x‖ ^ 2)) *
          (∫⁻ w, ENNReal.ofReal (w s ^ 2 * ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ f w‖ ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          show (|B| ^ 2 / 4) * (16 * Real.pi ^ 2) = (2 * Real.pi) ^ 2 * B ^ 2 by
            rw [sq_abs]; ring,
          ← hw_eq]

/-- **Function-level `L¹ ∩ L²` squared directional Heisenberg uncertainty for `twoSidedQLCT`**:
for `f ∈ L¹(ℝ², ℍ) ∩ L²(ℝ², ℍ)` with finite spatial and frequency coordinate second moments,
`(|B| ^ 2 / 4) * (∫ x, ‖f x‖ ^ 2) ^ 2 ≤ (∫ x, x s ^ 2 * ‖f x‖ ^ 2) *`
`(∫ w, w s ^ 2 * ‖twoSidedQLCT M₁ M₂ h₁ h₂ f w‖ ^ 2)`. -/
theorem heisenberg_twoSidedQLCT
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (s : Fin 2) {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hx : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x s ^ 2 * ‖f x‖ ^ 2) volume)
    (hw : Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦
      w s ^ 2 * ‖twoSidedQLCT M₁ M₂ h₁ h₂ f w‖ ^ 2) volume) :
    let B := if s = 0 then M₁ 0 1 else M₂ 0 1
    (|B| ^ 2 / 4) * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ^ 2 ≤
      (∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2) *
        (∫ w : EuclideanSpace ℝ (Fin 2), w s ^ 2 * ‖twoSidedQLCT M₁ M₂ h₁ h₂ f w‖ ^ 2) := by
  have hL2 := heisenberg_twoSidedQLCTL2 h₁ h₂ s (hf₂.toLp f)
    (hx.congr (hf₂.coeFn_toLp.symm.mono fun _ h ↦ by dsimp only; rw [h]))
    (hw.congr ((coeFn_twoSidedQLCTL2_toLp h₁ h₂ hf₁ hf₂).symm.mono fun _ h ↦ by
      dsimp only; rw [h]))
  have h1 : ∫ x : EuclideanSpace ℝ (Fin 2), ‖(hf₂.toLp f) x‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 :=
    integral_congr_ae (hf₂.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])
  have h2 : ∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖(hf₂.toLp f) x‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2 :=
    integral_congr_ae (hf₂.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])
  have h3 : ∫ w : EuclideanSpace ℝ (Fin 2),
        w s ^ 2 * ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ (hf₂.toLp f) w‖ ^ 2 =
      ∫ w : EuclideanSpace ℝ (Fin 2), w s ^ 2 * ‖twoSidedQLCT M₁ M₂ h₁ h₂ f w‖ ^ 2 :=
    integral_congr_ae ((coeFn_twoSidedQLCTL2_toLp h₁ h₂ hf₁ hf₂).mono fun _ h ↦ by
      dsimp only; rw [h])
  rwa [h1, h2, h3] at hL2

/-- **Function-level `L¹ ∩ L²` square-root directional Heisenberg uncertainty for `twoSidedQLCT`**:
`(|B| / 2) * ∫ x, ‖f x‖ ^ 2 ≤ Real.sqrt (∫ x, x s ^ 2 * ‖f x‖ ^ 2) *`
`Real.sqrt (∫ w, w s ^ 2 * ‖twoSidedQLCT M₁ M₂ h₁ h₂ f w‖ ^ 2)`. -/
theorem sqrt_heisenberg_twoSidedQLCT
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (s : Fin 2) {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hx : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x s ^ 2 * ‖f x‖ ^ 2) volume)
    (hw : Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦
      w s ^ 2 * ‖twoSidedQLCT M₁ M₂ h₁ h₂ f w‖ ^ 2) volume) :
    let B := if s = 0 then M₁ 0 1 else M₂ 0 1
    (|B| / 2) * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ≤
      Real.sqrt (∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2) *
        Real.sqrt (∫ w : EuclideanSpace ℝ (Fin 2),
          w s ^ 2 * ‖twoSidedQLCT M₁ M₂ h₁ h₂ f w‖ ^ 2) :=
  sqrt_heisenberg_of_sq (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ by positivity) (integral_nonneg fun _ ↦ by positivity)
    (heisenberg_twoSidedQLCT h₁ h₂ s hf₁ hf₂ hx hw)

private lemma norm_coe_exp_neg_pi_eq_gaussian (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ)‖ =
      ‖SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (Real.pi : ℂ))
        (by simpa using Real.pi_pos) x‖ := by
  rw [SchwartzMap.gaussian_apply, Complex.norm_exp]
  have hre : (-(Real.pi : ℂ) * ((‖x‖ : ℂ) ^ 2)).re = -Real.pi * ‖x‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]; simp [Real.norm_of_nonneg (Real.exp_pos _).le]

/-- **Non-vacuity and exact Gaussian saturation witness**: at
`M₁ = M₂ = Matrix.SpecialLinearGroup.fourierMatrix` (`|B| = 1`), the standard Gaussian
`f(x) = exp (-π ‖x‖²)` has strictly positive `L²` mass and achieves exact equality in
`heisenberg_twoSidedQLCT`. -/
theorem heisenberg_twoSidedQLCT_gaussian_eq (s : Fin 2) :
    let F := Matrix.SpecialLinearGroup.fourierMatrix
    let f : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ)
    let B := if s = 0 then F 0 1 else F 0 1
    0 < ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 ∧
      (|B| ^ 2 / 4) * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ^ 2 =
        (∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2) *
          (∫ w : EuclideanSpace ℝ (Fin 2),
            w s ^ 2 * ‖twoSidedQLCT F F (by simp [F]) (by simp [F]) f w‖ ^ 2) := by
  intro F f B
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single s (1 : ℝ)
  let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (Real.pi : ℂ))
      (by simpa using Real.pi_pos)
  have hmass : ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [f]; rw [norm_coe_exp_neg_pi_eq_gaussian x])
  have hx_eq : ∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin 2), ⟪x, e⟫ ^ 2 * ‖g x‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [f]; rw [norm_coe_exp_neg_pi_eq_gaussian x, inner_euclideanSingle_one])
  have hFg (ξ : EuclideanSpace ℝ (Fin 2)) : 𝓕 g ξ = g ξ := by
    have h := SchwartzMap.fourier_gaussian_real_apply (E := EuclideanSpace ℝ (Fin 2)) Real.pi_pos ξ
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    have hdiv1 : Real.pi / Real.pi = 1 := div_self Real.pi_ne_zero
    have hdiv2 : Real.pi ^ 2 / Real.pi = Real.pi := by field_simp [Real.pi_ne_zero]
    simp only [g, SchwartzMap.gaussian_apply] at h ⊢; rw [hfin, hdiv1, hdiv2] at h; simp
  have h1 : F 0 1 ≠ 0 := by simp [F]
  have hw_eq : ∫ w : EuclideanSpace ℝ (Fin 2),
        w s ^ 2 * ‖twoSidedQLCT F F (by simp [F]) (by simp [F]) f w‖ ^ 2 =
      4 * Real.pi ^ 2 * ∫ ξ : EuclideanSpace ℝ (Fin 2), ⟪ξ, e⟫ ^ 2 * ‖𝓕 g ξ‖ ^ 2 := by
    have hsc (w : EuclideanSpace ℝ (Fin 2)) :
        qlctScaleEquiv F F h1 h1 w = (2 * Real.pi)⁻¹ • w := by
      ext i; fin_cases i <;> simp [F, div_eq_inv_mul]
    have hpt (w : EuclideanSpace ℝ (Fin 2)) :
        w s ^ 2 * ‖twoSidedQLCT F F (by simp [F]) (by simp [F]) f w‖ ^ 2 =
          (qlctScaleEquiv F F h1 h1 w s) ^ 2 * ‖g (qlctScaleEquiv F F h1 h1 w)‖ ^ 2 := by
      rw [twoSidedQLCT_fourierMatrix_eq, norm_smul, norm_mul, norm_mul, norm_exp_smul_quatI,
        norm_exp_smul_quatJ, one_mul, mul_one, twoSidedQFT_gaussian,
        Real.norm_of_nonneg (by positivity), hsc, PiLp.smul_apply, smul_eq_mul,
        ← norm_coe_exp_neg_pi_eq_gaussian ((2 * Real.pi)⁻¹ • w), mul_pow, mul_pow, one_div]
      ring
    have hcov := integral_comp_qlctScaleEquiv h1 h1
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ s ^ 2 * ‖g ξ‖ ^ 2)
    simp only [F, Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one, abs_one, mul_one,
      smul_eq_mul] at hcov
    rw [integral_congr_ae (Eventually.of_forall hpt), hcov,
      show ((2 * Real.pi) ^ 2 : ℝ) = 4 * Real.pi ^ 2 by ring]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [inner_euclideanSingle_one, hFg])
  have hB : |B| = 1 := by simp [B, F]
  refine ⟨hmass ▸ SchwartzMap.integral_norm_gaussian_sq_pos Real.pi_pos, ?_⟩
  rw [hB, one_pow, hmass, hx_eq, hw_eq]
  linarith [SchwartzMap.directional_heisenberg_eq_gaussian Real.pi_pos (norm_euclideanSingle_one s)]

/-! ### 3. Beckner logarithmic uncertainty for `twoSidedQFT` and `twoSidedQLCT` -/

private lemma hasTemperateGrowth_exp_quad (a : ℝ) (i : Fin 2) (u : ℍ)
    (h_eq : ∀ θ : ℝ, NormedSpace.exp (θ • u) = ↑(Real.cos θ) + Real.sin θ • u) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦
      NormedSpace.exp ((a * x i ^ 2) • u)).HasTemperateGrowth := by
  have hθ : (fun x : EuclideanSpace ℝ (Fin 2) ↦ a * x i ^ 2).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const a).mul ((EuclideanSpace.proj i).hasTemperateGrowth.pow 2)
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ NormedSpace.exp ((a * x i ^ 2) • u)) =
      (fun x ↦ Real.cos (a * x i ^ 2) • (1 : ℍ)) + fun x ↦ Real.sin (a * x i ^ 2) • u := by
    funext x; dsimp only [Pi.add_apply]; rw [h_eq]; ext <;> simp
  rw [heq]
  exact ((Real.hasTemperateGrowth_cos.comp hθ).smul
    (Function.HasTemperateGrowth.const (1 : ℍ))).add
    ((Real.hasTemperateGrowth_sin.comp hθ).smul (Function.HasTemperateGrowth.const u))

private def innerChirpSchwartz (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (_h₁ : M₁ 0 1 ≠ 0) (_h₂ : M₂ 0 1 ≠ 0)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ)
    (hasTemperateGrowth_exp_quad (M₂ 0 0 / (2 * M₂ 0 1)) 1 quatJ exp_smul_quatJ)
    (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ).flip
      (hasTemperateGrowth_exp_quad (M₁ 0 0 / (2 * M₁ 0 1)) 0 quatI exp_smul_quatI) f)

private lemma innerChirpSchwartz_apply (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) (x : EuclideanSpace ℝ (Fin 2)) :
    innerChirpSchwartz M₁ M₂ h₁ h₂ f x = qlctInnerChirp M₁ M₂ h₁ h₂ f x := by
  simp only [innerChirpSchwartz, SchwartzMap.bilinLeftCLM_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.flip_apply, qlctInnerChirp_def]

/-- Logarithmic-weight integrability for any quaternionic Schwartz function on `ℝ²`. -/
theorem integrable_log_norm_mul_norm_sq_quat (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖x‖ * ‖f x‖ ^ 2) volume := by
  have hP := SchwartzMap.integrable_log_norm_mul_norm_sq_finTwo (f.postcompCLM splitPlusCLM)
  have hM := SchwartzMap.integrable_log_norm_mul_norm_sq_finTwo (f.postcompCLM splitMinusCLM)
  refine (hP.add hM).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  change Real.log ‖x‖ * ‖splitPlusCLM (f x)‖ ^ 2 + Real.log ‖x‖ * ‖splitMinusCLM (f x)‖ ^ 2 =
    Real.log ‖x‖ * ‖f x‖ ^ 2
  rw [← mul_add, ← norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq]

/-- **Beckner's sharp 2D logarithmic uncertainty principle for `twoSidedQFT`** on
`𝓢(EuclideanSpace ℝ (Fin 2), ℍ)`:
`(deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log Real.pi) * ∫ x, ‖f x‖ ^ 2 ≤`
`∫ x, Real.log ‖x‖ * ‖f x‖ ^ 2 + ∫ ξ, Real.log ‖ξ‖ * ‖twoSidedQFT f ξ‖ ^ 2`. -/
private theorem beckner_logarithmic_uncertainty_twoSidedQFT (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
    (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log Real.pi) *
        (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ≤
      (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2) +
        (∫ ξ : EuclideanSpace ℝ (Fin 2), Real.log ‖ξ‖ * ‖twoSidedQFT f ξ‖ ^ 2) := by
  let fP : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := f.postcompCLM splitPlusCLM
  let fM : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := f.postcompCLM splitMinusCLM
  have hP := SchwartzMap.beckner_logarithmic_uncertainty_finTwo fP
  have hM := SchwartzMap.beckner_logarithmic_uncertainty_finTwo fM
  have hmass : ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 =
      (∫ x, ‖fP x‖ ^ 2) + ∫ x, ‖fM x‖ ^ 2 := by
    rw [← integral_add ((fP.memLp 2 (by simp) volume).integrable_norm_pow two_ne_zero)
      ((fM.memLp 2 (by simp) volume).integrable_norm_pow two_ne_zero)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x))
  have hx_eq : ∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2 =
      (∫ x, Real.log ‖x‖ * ‖fP x‖ ^ 2) + ∫ x, Real.log ‖x‖ * ‖fM x‖ ^ 2 := by
    rw [← integral_add (SchwartzMap.integrable_log_norm_mul_norm_sq_finTwo fP)
      (SchwartzMap.integrable_log_norm_mul_norm_sq_finTwo fM)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x), mul_add]; rfl)
  have hPr_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Real.log ‖ξ‖ * ‖𝓕 fP (reflectSnd ξ)‖ ^ 2) volume :=
    ((measurePreserving_reflectSnd.integrable_comp_emb
      reflectSnd.toHomeomorph.measurableEmbedding).mpr
      (SchwartzMap.integrable_log_norm_mul_norm_sq_finTwo (𝓕 fP))).congr
      (Eventually.of_forall fun ξ ↦ by dsimp only [Function.comp_apply]; rw [norm_reflectSnd])
  have hPr_val : ∫ η : EuclideanSpace ℝ (Fin 2), Real.log ‖η‖ * ‖𝓕 fP η‖ ^ 2 =
      ∫ ξ : EuclideanSpace ℝ (Fin 2), Real.log ‖ξ‖ * ‖𝓕 fP (reflectSnd ξ)‖ ^ 2 := by
    rw [← measurePreserving_reflectSnd.integral_comp reflectSnd.toHomeomorph.measurableEmbedding]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
      dsimp only [Function.comp_apply]; rw [norm_reflectSnd])
  have hξ_eq : ∫ ξ : EuclideanSpace ℝ (Fin 2), Real.log ‖ξ‖ * ‖twoSidedQFT f ξ‖ ^ 2 =
      (∫ η, Real.log ‖η‖ * ‖𝓕 fP η‖ ^ 2) + ∫ ξ, Real.log ‖ξ‖ * ‖𝓕 fM ξ‖ ^ 2 := by
    rw [hPr_val, ← integral_add hPr_int
      (SchwartzMap.integrable_log_norm_mul_norm_sq_finTwo (𝓕 fM))]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
      dsimp only
      rw [norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (twoSidedQFT f ξ),
        splitPlusCLM_twoSidedQFT (f.integrable (μ := volume)) ξ,
        splitMinusCLM_twoSidedQFT (f.integrable (μ := volume)) ξ,
        SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, mul_add]; rfl)
  rw [hmass, hx_eq, hξ_eq, mul_add]; linarith

/-- Logarithmic-weight integrability for `twoSidedQLCT M₁ M₂ h₁ h₂ f` when `f` is Schwartz and
`M₁ 0 1 ≠ 0`, `M₂ 0 1 ≠ 0`. -/
theorem integrable_log_norm_mul_norm_twoSidedQLCT_sq
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦
      Real.log ‖w‖ * ‖twoSidedQLCT M₁ M₂ h₁ h₂ f w‖ ^ 2) volume :=
  (integrable_log_norm_mul_norm_sq_quat (twoSidedQLCTSchwartz M₁ M₂ h₁ h₂ f)).congr
    (Eventually.of_forall fun w ↦ by dsimp only; rw [twoSidedQLCTSchwartz_apply])

private lemma qlct_scale_log_integral_eq
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {g : EuclideanSpace ℝ (Fin 2) → ℍ} (hg_sq : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) volume)
    (hg_log : Integrable (fun ξ ↦ Real.log ‖ξ‖ * ‖g ξ‖ ^ 2) volume) (r : ℝ) :
    let σ := qlctScaleEquiv M₁ M₂ h₁ h₂
    let c : ℝ := 1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))
    Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦
        (Real.log r + Real.log ‖σ w‖) * (c ^ 2 * ‖g (σ w)‖ ^ 2)) volume ∧
      ∫ w : EuclideanSpace ℝ (Fin 2),
          (Real.log r + Real.log ‖σ w‖) * (c ^ 2 * ‖g (σ w)‖ ^ 2) =
        Real.log r * (∫ ξ : EuclideanSpace ℝ (Fin 2), ‖g ξ‖ ^ 2) +
          (∫ ξ : EuclideanSpace ℝ (Fin 2), Real.log ‖ξ‖ * ‖g ξ‖ ^ 2) := by
  intro σ c
  have h1 := (integrable_comp_qlctScaleEquiv h₁ h₂ hg_sq).const_mul (Real.log r * c ^ 2)
  have h2 := (integrable_comp_qlctScaleEquiv h₁ h₂ hg_log).const_mul (c ^ 2)
  have hsplit : (fun w : EuclideanSpace ℝ (Fin 2) ↦
        (Real.log r + Real.log ‖σ w‖) * (c ^ 2 * ‖g (σ w)‖ ^ 2)) =
      fun w ↦ (Real.log r * c ^ 2) * ‖g (σ w)‖ ^ 2 +
        c ^ 2 * (Real.log ‖σ w‖ * ‖g (σ w)‖ ^ 2) := funext fun w ↦ by ring
  refine ⟨(h1.add h2).congr (Eventually.of_forall fun w ↦ by dsimp only [Pi.add_apply]; ring), ?_⟩
  rw [hsplit, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_comp_qlctScaleEquiv h₁ h₂ (fun ξ ↦ ‖g ξ‖ ^ 2),
    integral_comp_qlctScaleEquiv h₁ h₂ (fun ξ ↦ Real.log ‖ξ‖ * ‖g ξ‖ ^ 2),
    smul_eq_mul, smul_eq_mul]
  linear_combination (Real.log r * (∫ ξ, ‖g ξ‖ ^ 2) +
    ∫ ξ, Real.log ‖ξ‖ * ‖g ξ‖ ^ 2) * qlct_prefactor_sq_mul h₁ h₂

/-- **Beckner's logarithmic uncertainty principle for the two-sided QLCT**:
for every `f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)` and `M₁, M₂ ∈ SL(2, ℝ)` with `M₁ 0 1 ≠ 0` and
`M₂ 0 1 ≠ 0`,
`(deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) + Real.log 2 + Real.log (min |M₁ 0 1| |M₂ 0 1|))`
`* (∫ x, ‖f x‖ ^ 2) ≤ (∫ x, Real.log ‖x‖ * ‖f x‖ ^ 2) +`
`(∫ w, Real.log ‖w‖ * ‖twoSidedQLCT M₁ M₂ h₁ h₂ f w‖ ^ 2)`. -/
theorem beckner_logarithmic_uncertainty_twoSidedQLCT
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
    (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) + Real.log 2 +
          Real.log (min |M₁ 0 1| |M₂ 0 1|)) *
        (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ≤
      (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2) +
        (∫ w : EuclideanSpace ℝ (Fin 2),
          Real.log ‖w‖ * ‖twoSidedQLCT M₁ M₂ h₁ h₂ f w‖ ^ 2) := by
  let h : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) := innerChirpSchwartz M₁ M₂ h₁ h₂ f
  let σ := qlctScaleEquiv M₁ M₂ h₁ h₂
  let c : ℝ := 1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))
  let m : ℝ := min |M₁ 0 1| |M₂ 0 1|
  have hm_pos : 0 < m := lt_min (abs_pos.mpr h₁) (abs_pos.mpr h₂)
  have hnorm_h (x : EuclideanSpace ℝ (Fin 2)) : ‖h x‖ = ‖f x‖ := by
    rw [innerChirpSchwartz_apply, norm_qlctInnerChirp]
  have hmass_h : ∫ x : EuclideanSpace ℝ (Fin 2), ‖h x‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hnorm_h x])
  have hx_h : ∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖h x‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hnorm_h x])
  have hqlct_norm (w : EuclideanSpace ℝ (Fin 2)) :
      ‖twoSidedQLCT M₁ M₂ h₁ h₂ f w‖ = c * ‖twoSidedQFT h (σ w)‖ := by
    rw [twoSidedQLCT_eq_qlctOuterChirp_twoSidedQFT h₁ h₂ f w, norm_qlctOuterChirp,
      show qlctInnerChirp M₁ M₂ h₁ h₂ f = h from
        funext fun x ↦ (innerChirpSchwartz_apply M₁ M₂ h₁ h₂ f x).symm]
    rfl
  have hnorm_w_ge (w : EuclideanSpace ℝ (Fin 2)) : 2 * Real.pi * m * ‖σ w‖ ≤ ‖w‖ := by
    have hsq : (2 * Real.pi * m * ‖σ w‖) ^ 2 ≤ ‖w‖ ^ 2 := by
      obtain ⟨h0, h1'⟩ := qlctScaleEquiv_symm_coords h₁ h₂ w
      have hm1 : m ^ 2 ≤ M₁ 0 1 ^ 2 := by
        rw [← sq_abs (M₁ 0 1)]; exact pow_le_pow_left₀ hm_pos.le (min_le_left _ _) 2
      have hm2 : m ^ 2 ≤ M₂ 0 1 ^ 2 := by
        rw [← sq_abs (M₂ 0 1)]; exact pow_le_pow_left₀ hm_pos.le (min_le_right _ _) 2
      rw [mul_pow, EuclideanSpace.norm_sq_eq w, EuclideanSpace.norm_sq_eq (σ w), Fin.sum_univ_two,
        Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, sq_abs, sq_abs, h0, h1']
      calc (2 * Real.pi * m) ^ 2 * (σ w 0 ^ 2 + σ w 1 ^ 2)
          = (2 * Real.pi) ^ 2 * (m ^ 2 * σ w 0 ^ 2 + m ^ 2 * σ w 1 ^ 2) := by ring
        _ ≤ (2 * Real.pi) ^ 2 * (M₁ 0 1 ^ 2 * σ w 0 ^ 2 + M₂ 0 1 ^ 2 * σ w 1 ^ 2) := by gcongr
        _ = (2 * Real.pi * M₁ 0 1 * σ w 0) ^ 2 + (2 * Real.pi * M₂ 0 1 * σ w 1) ^ 2 := by ring
    nlinarith [norm_nonneg (σ w), norm_nonneg w, hm_pos, Real.pi_pos]
  have hae_le : (fun w : EuclideanSpace ℝ (Fin 2) ↦
        (Real.log (2 * Real.pi * m) + Real.log ‖σ w‖) * (c ^ 2 * ‖twoSidedQFT h (σ w)‖ ^ 2))
      ≤ᵐ[volume] fun w ↦ Real.log ‖w‖ * ‖twoSidedQLCT M₁ M₂ h₁ h₂ f w‖ ^ 2 :=
    (ae_pos_norm_qlctScaleEquiv h₁ h₂).mono fun w hσ_pos ↦ by
      dsimp only
      have hlog_le : Real.log (2 * Real.pi * m) + Real.log ‖σ w‖ ≤ Real.log ‖w‖ := by
        rw [← Real.log_mul (by positivity) hσ_pos.ne']
        exact Real.log_le_log (by positivity) (hnorm_w_ge w)
      rw [hqlct_norm w, mul_pow]; exact mul_le_mul_of_nonneg_right hlog_le (by positivity)
  have hint_qft_sq : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖twoSidedQFT h ξ‖ ^ 2)
      volume := by
    refine (((twoSidedQFTSchwartz h).memLp 2 (by simp) volume).integrable_norm_pow
      two_ne_zero).congr ?_
    exact Eventually.of_forall fun ξ ↦ by dsimp only; rw [twoSidedQFTSchwartz_apply]
  have hint_qft_log : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Real.log ‖ξ‖ * ‖twoSidedQFT h ξ‖ ^ 2) volume := by
    refine (integrable_log_norm_mul_norm_sq_quat (twoSidedQFTSchwartz h)).congr ?_
    exact Eventually.of_forall fun ξ ↦ by dsimp only; rw [twoSidedQFTSchwartz_apply]
  obtain ⟨hint_lhs, hlhs_val⟩ := qlct_scale_log_integral_eq h₁ h₂ hint_qft_sq hint_qft_log
    (2 * Real.pi * m)
  have hmono := integral_mono_ae hint_lhs (integrable_log_norm_mul_norm_twoSidedQLCT_sq h₁ h₂ f)
    hae_le
  rw [hlhs_val,
    integral_norm_twoSidedQFT_sq (h.integrable (μ := volume)) (h.memLp 2 (by simp) volume),
    hmass_h] at hmono
  have hqft := beckner_logarithmic_uncertainty_twoSidedQFT h
  rw [hmass_h, hx_h] at hqft
  have hlog_eq : Real.log (2 * Real.pi * m) - Real.log Real.pi = Real.log 2 + Real.log m := by
    rw [Real.log_mul (by positivity) hm_pos.ne', Real.log_mul two_ne_zero Real.pi_ne_zero]; ring
  have hcoeff : (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) + Real.log 2 + Real.log m) *
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) =
      Real.log (2 * Real.pi * m) * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) +
        (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log Real.pi) *
          (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) := by
    rw [add_assoc (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2)), ← hlog_eq]; ring
  linarith [hcoeff, hmono, hqft]

/-- **Sharpness witness for the `Real.log (min |M₁ 0 1| |M₂ 0 1|)` term**: for the unimodular
matrix `M` with `M 0 1 = 1 / 100` (`[[0, 1/100], [-100, 0]]`) and the standard Gaussian
`f(x) = exp (-π ‖x‖²)`, the logarithmic uncertainty sum is strictly smaller than
`(deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log 2) * ∫ x, ‖f x‖ ^ 2`. -/
theorem beckner_logarithmic_uncertainty_twoSidedQLCT_lt_without_log_B :
    let M : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
      ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 1 => (1 / 100 : ℝ) | 1, 0 => (-100 : ℝ) | _, _ => 0,
        by rw [Matrix.det_fin_two]; norm_num⟩
    let f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (Real.pi : ℂ))
        (by simpa using Real.pi_pos)).postcompCLM
        ((LinearMap.mkContinuous (Algebra.linearMap ℝ ℍ) 1 fun r ↦ by
          simp [Algebra.linearMap_apply]).comp Complex.reCLM)
    M 0 1 ≠ 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), f x = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ)) ∧
      ∀ (hM : M 0 1 ≠ 0),
        (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2) +
            (∫ w : EuclideanSpace ℝ (Fin 2), Real.log ‖w‖ * ‖twoSidedQLCT M M hM hM f w‖ ^ 2) <
          (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log 2) *
            (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) := by
  intro M f
  let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (Real.pi : ℂ))
      (by simpa using Real.pi_pos)
  have hf_val (x : EuclideanSpace ℝ (Fin 2)) : f x = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) := by
    change ((g x).re : ℍ) = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ)
    congr 1; rw [SchwartzMap.gaussian_apply]
    have hre : -(Real.pi : ℂ) * ((‖x‖ : ℂ) ^ 2) = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hre, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hB : M 0 1 = 1 / 100 := rfl
  have hB_ne : M 0 1 ≠ 0 := by rw [hB]; norm_num
  refine ⟨hB_ne, hf_val, fun hM ↦ ?_⟩
  have hnorm_fg (x : EuclideanSpace ℝ (Fin 2)) : ‖f x‖ = ‖g x‖ := by
    rw [hf_val, norm_coe_exp_neg_pi_eq_gaussian]
  have hmass : ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hnorm_fg x])
  have hx_val : ∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2 =
      (1 / 2) * (-Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) *
        ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 := by
    calc ∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2
        = ∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖g x‖ ^ 2 :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hnorm_fg x])
      _ = (1 / 2) * (-Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) *
            ∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2 :=
          SchwartzMap.integral_log_norm_mul_norm_gaussian_pi_sq_finTwo
      _ = _ := by rw [hmass]
  have hA : M 0 0 = 0 := rfl
  let σ := qlctScaleEquiv M M hM hM
  let c : ℝ := 1 / (2 * Real.pi * Real.sqrt (|M 0 1| * |M 0 1|))
  have h_in : qlctInnerChirp M M hM hM f = f := by funext x; simp [qlctInnerChirp_def, hA]
  have hqlct_norm (w : EuclideanSpace ℝ (Fin 2)) :
      ‖twoSidedQLCT M M hM hM f w‖ = c * ‖f (σ w)‖ := by
    rw [twoSidedQLCT_eq_qlctOuterChirp_twoSidedQFT hM hM f w, norm_qlctOuterChirp,
      Function.comp_apply, h_in]
    conv_lhs =>
      rw [show (⇑f : EuclideanSpace ℝ (Fin 2) → ℍ) =
        fun x ↦ (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) from funext hf_val,
        twoSidedQFT_gaussian, ← hf_val (σ w)]
  have hσ_norm (w : EuclideanSpace ℝ (Fin 2)) : ‖w‖ = 2 * Real.pi * (1 / 100) * ‖σ w‖ := by
    have hsq : ‖w‖ ^ 2 = (2 * Real.pi * (1 / 100) * ‖σ w‖) ^ 2 := by
      obtain ⟨h0, h1'⟩ := qlctScaleEquiv_symm_coords hM hM w
      rw [hB] at h0 h1'
      rw [mul_pow, EuclideanSpace.norm_sq_eq w, EuclideanSpace.norm_sq_eq (σ w), Fin.sum_univ_two,
        Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, sq_abs, sq_abs, h0, h1']
      ring
    exact (sq_eq_sq₀ (norm_nonneg w) (by positivity)).mp hsq
  have hint_sq : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖f ξ‖ ^ 2) volume := by
    refine ((g.memLp 2 (by simp) volume).integrable_norm_pow two_ne_zero).congr ?_
    exact Eventually.of_forall fun ξ ↦ by dsimp only; rw [← hnorm_fg ξ]
  have hae_w : (fun w : EuclideanSpace ℝ (Fin 2) ↦
        Real.log ‖w‖ * ‖twoSidedQLCT M M hM hM f w‖ ^ 2) =ᵐ[volume] fun w ↦
      (Real.log (2 * Real.pi * (1 / 100)) + Real.log ‖σ w‖) * (c ^ 2 * ‖f (σ w)‖ ^ 2) :=
    (ae_pos_norm_qlctScaleEquiv hM hM).mono fun w hσ_pos ↦ by
      dsimp only; rw [hqlct_norm w, mul_pow, hσ_norm w, Real.log_mul (by positivity) hσ_pos.ne']
  have hw_val : ∫ w : EuclideanSpace ℝ (Fin 2), Real.log ‖w‖ * ‖twoSidedQLCT M M hM hM f w‖ ^ 2 =
      Real.log (2 * Real.pi * (1 / 100)) * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) +
        (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2) := by
    rw [integral_congr_ae hae_w, (qlct_scale_log_integral_eq hM hM hint_sq
      (integrable_log_norm_mul_norm_sq_quat f) (2 * Real.pi * (1 / 100))).2]
  have hpos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 :=
    hmass ▸ SchwartzMap.integral_norm_gaussian_sq_pos Real.pi_pos
  have hlog_lhs : Real.log (2 * Real.pi * (1 / 100)) - Real.log (2 * Real.pi) = -Real.log 100 := by
    rw [Real.log_mul Real.two_pi_pos.ne' (by norm_num), one_div, Real.log_inv]; ring
  have hlog_rhs : (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log 2) =
      -Real.eulerMascheroniConstant - Real.log 8 := by
    rw [Real.deriv_Gamma_div_Gamma_one_half_eq,
      show Real.log 8 = 3 * Real.log 2 by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; push_cast; ring]
    ring
  have hlog_lt : Real.log 8 < Real.log 100 := Real.log_lt_log (by norm_num) (by norm_num)
  rw [hw_val, hx_val, hlog_rhs]
  have hsum : (1 / 2) * (-Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) *
        (∫ x, ‖f x‖ ^ 2) +
      (Real.log (2 * Real.pi * (1 / 100)) * (∫ x, ‖f x‖ ^ 2) +
        (1 / 2) * (-Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) *
          (∫ x, ‖f x‖ ^ 2)) =
      (-Real.eulerMascheroniConstant +
        (Real.log (2 * Real.pi * (1 / 100)) - Real.log (2 * Real.pi))) * (∫ x, ‖f x‖ ^ 2) := by
    ring
  rw [hsum, hlog_lhs]
  nlinarith

end Quaternion

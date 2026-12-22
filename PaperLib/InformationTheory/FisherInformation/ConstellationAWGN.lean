module

public import PaperLib.InformationTheory.GaussianChannel
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Complex AWGN Kernel, Finite-Constellation Mixture Density, and Mutual Information

This module develops the planar Gaussian transition kernel $K_v(z) = (\pi v)^{-1} \exp(-|z|^2/v)$,
its bridge to the bivariate heat kernel and the proper complex Gaussian probability measure
$\mathcal{CN}(m, v)$, the uniform finite-constellation output mixture density $p_v(z)$, uniform
polynomial-times-Gaussian integrability bounds, finite-constellation mutual information in nats
and bits, and the Gaussian-input reference MMSE asymptotics.

## Main declarations

* `InformationTheory.complexAWGNKernelDensity`, `complexAWGNKernelDensity_eq_heatKernel`,
  `complexGaussian1D_eq_withDensity`, `integral_complexGaussian1D`: planar Gaussian transition
  density and its bridge to `TauCeti.heatKernel` and `complexGaussian1D`.
* `InformationTheory.constellationMixtureDensity`, `integrable_constellationMixtureDensity`,
  `integral_constellationMixtureDensity`: Gaussian-smoothed constellation output density.
* `InformationTheory.integrable_norm_pow_mul_exp_neg_mul_sq`, `integrable_poly_exp_bound`,
  `logMixBound`, `abs_log_constellationMixtureDensity_le`,
  `integrable_poly2_mul_one_add_logMixBound`, `integrable_mixture_mul_log`: uniform
  polynomial-Gaussian and logarithmic bounds on compact noise-variance intervals.
* `InformationTheory.constellationAWGNMutualInfoNat`, `constellationAWGNMutualInfoBits`,
  `constellationAWGNMutualInfoNat_eq_entropy`, `constellationAWGNMutualInfoNat_nonneg`,
  `constellationAWGNMutualInfoBits_nonneg`, `constellationAWGNMutualInfoNat_le_log_card`,
  `constellationAWGNMutualInfoBits_le_logb_card`, `constellationAWGNMutualInfoNat_lt_log_card`,
  `constellationAWGNMutualInfoBits_lt_logb_card`: finite-constellation mutual information,
  differential-entropy formula, and cardinality bounds.
* `InformationTheory.complexGaussianMMSE`, `tendsto_mul_complexGaussianMMSE_atTop`: Gaussian-input
  reference MMSE and high-SNR normalization limit.

## References

* Subin Shin, Jaehoon Lee, Seok-Hwan Park, Jeonghun Park, *Fronthaul Compression for Uplink
  Cloud-RAN with Finite-Alphabet Inputs: A Reverse Mercury/Waterfilling Approach*,
  arXiv:2609.21265 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

namespace InformationTheory

/-! ### 1. Complex AWGN kernel density, Gaussian bridge, and mixture density -/

section KernelAndMixture

/-- Planar complex AWGN transition density $(\pi v)^{-1} \exp(-|z|^2 / v)$ on `ℂ`. -/
def complexAWGNKernelDensity (v : ℝ) (z : ℂ) : ℝ :=
  (Real.pi * v)⁻¹ * Real.exp (-Complex.normSq z / v)

/-- Unapplied definitional unfolding of `complexAWGNKernelDensity`. -/
theorem complexAWGNKernelDensity_def (v : ℝ) :
    complexAWGNKernelDensity v =
      fun z : ℂ ↦ (Real.pi * v)⁻¹ * Real.exp (-Complex.normSq z / v) := (rfl)

/-- Pointwise evaluation of `complexAWGNKernelDensity`. -/
@[simp, grind =]
theorem complexAWGNKernelDensity_apply (v : ℝ) (z : ℂ) :
    complexAWGNKernelDensity v z = (Real.pi * v)⁻¹ * Real.exp (-Complex.normSq z / v) := (rfl)

/-- For `v > 0`, `complexAWGNKernelDensity v z` is strictly positive on `ℂ`. -/
theorem complexAWGNKernelDensity_pos {v : ℝ} (hv : 0 < v) (z : ℂ) :
    0 < complexAWGNKernelDensity v z := by rw [complexAWGNKernelDensity_apply]; positivity

/-- For `v ≥ 0`, `complexAWGNKernelDensity v z` is nonnegative on `ℂ`. -/
theorem complexAWGNKernelDensity_nonneg {v : ℝ} (hv : 0 ≤ v) (z : ℂ) :
    0 ≤ complexAWGNKernelDensity v z := by rw [complexAWGNKernelDensity_apply]; positivity

/-- For `v > 0`, `complexAWGNKernelDensity v z ≤ (Real.pi * v)⁻¹`. -/
theorem complexAWGNKernelDensity_le {v : ℝ} (hv : 0 < v) (z : ℂ) :
    complexAWGNKernelDensity v z ≤ (Real.pi * v)⁻¹ :=
  mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Complex.normSq_nonneg z)) hv.le))

/-- Identification of `complexAWGNKernelDensity v z` with
`TauCeti.heatKernel (v / 4) (complexToR2 z)`. -/
theorem complexAWGNKernelDensity_eq_heatKernel (v : ℝ) (z : ℂ) :
    complexAWGNKernelDensity v z = TauCeti.heatKernel (v / 4) (complexToR2 z) := by
  rw [TauCeti.heatKernel_apply, complexAWGNKernelDensity_apply, norm_complexToR2,
    Complex.normSq_eq_norm_sq, show (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 by simp,
    show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
    show 4 * Real.pi * (v / 4) = Real.pi * v by ring,
    show -‖z‖ ^ 2 / (4 * (v / 4)) = -‖z‖ ^ 2 / v by ring]

/-- Continuity of the planar Gaussian transition density `complexAWGNKernelDensity v`. -/
theorem continuous_complexAWGNKernelDensity (v : ℝ) :
    Continuous (complexAWGNKernelDensity v) :=
  continuous_const.mul (continuous_exp.comp (Complex.continuous_normSq.neg.div_const v))

/-- The planar coordinate map `complexToR2` preserves Lebesgue measure. -/
theorem measurePreserving_complexToR2 :
    MeasurePreserving complexToR2 (volume : Measure ℂ) volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp Complex.volume_preserving_equiv_pi

/-- For `v > 0` and any `m : ℂ`, `z ↦ complexAWGNKernelDensity v (z - m)` is integrable. -/
theorem integrable_complexAWGNKernelDensity {v : ℝ} (hv : 0 < v) (m : ℂ) :
    Integrable (fun z : ℂ ↦ complexAWGNKernelDensity v (z - m)) := by
  have h1 : Integrable (fun z : ℂ ↦ TauCeti.heatKernel (v / 4) (complexToR2 z)) :=
    (measurePreserving_complexToR2.integrable_comp_emb complexToR2.measurableEmbedding).mpr
      (TauCeti.integrable_heatKernel (by positivity : 0 < v / 4))
  simpa only [sub_eq_add_neg] using (h1.congr (ae_of_all _ fun z ↦
    (complexAWGNKernelDensity_eq_heatKernel v z).symm)).comp_add_right (-m)

/-- Total Lebesgue mass of `z ↦ complexAWGNKernelDensity v (z - m)` equals `1` for `v > 0`. -/
theorem integral_complexAWGNKernelDensity {v : ℝ} (hv : 0 < v) (m : ℂ) :
    ∫ z : ℂ, complexAWGNKernelDensity v (z - m) = 1 := by
  rw [integral_sub_right_eq_self (complexAWGNKernelDensity v) m,
    integral_congr_ae (ae_of_all _ (complexAWGNKernelDensity_eq_heatKernel v)),
    measurePreserving_complexToR2.integral_comp'
      (TauCeti.heatKernel (v / 4) : EuclideanSpace ℝ (Fin 2) → ℝ),
    TauCeti.integral_heatKernel (by positivity : 0 < v / 4)]

/-- For `v > 0`, `complexGaussian1D m v` equals Lebesgue measure on `ℂ` with density
`z ↦ ENNReal.ofReal (complexAWGNKernelDensity v (z - m))`. -/
theorem complexGaussian1D_eq_withDensity (m : ℂ) {v : ℝ} (hv : 0 < v) :
    complexGaussian1D m v =
      volume.withDensity fun z : ℂ ↦ ENNReal.ofReal (complexAWGNKernelDensity v (z - m)) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := (v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS : S.PosDef := by
    rw [show S = Matrix.diagonal fun _ : Fin 2 ↦ v / 2 by
      ext i j; by_cases h : i = j <;> simp [S, h]]
    exact Matrix.PosDef.diagonal fun _ ↦ div_pos hv two_pos
  have hS_inv : S⁻¹ = (v / 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := Matrix.inv_eq_right_inv (by
    dsimp only [S]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (div_pos hv two_pos).ne', one_smul])
  have hpdf : ∀ y : EuclideanSpace ℝ (Fin 2),
      TauCeti.Probability.multivariateGaussianPDFReal (complexToR2 m) S y =
        complexAWGNKernelDensity v (complexToR2.symm y - m) := fun y ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
    rw [complexAWGNKernelDensity_apply]
    have hpi : (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
      rw [show (Fintype.card (Fin 2) : ℝ) = 2 by simp, show -(2 : ℝ) / 2 = -1 by norm_num,
        Real.rpow_neg_one]
    have hsdet : S.det ^ (-(1 : ℝ) / 2) = (v / 2)⁻¹ := by
      rw [show S.det = (v / 2) ^ 2 by simp [S, Fintype.card_fin], ← Real.rpow_natCast,
        ← Real.rpow_mul (div_pos hv two_pos).le, Nat.cast_ofNat,
        show (2 : ℝ) * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
    have hquad : ⟪y - complexToR2 m, S⁻¹.toEuclideanLin (y - complexToR2 m)⟫ / 2 =
        Complex.normSq (complexToR2.symm y - m) / v := by
      rw [show S⁻¹.toEuclideanLin (y - complexToR2 m) = (v / 2)⁻¹ • (y - complexToR2 m) by
          rw [hS_inv]; simp, real_inner_smul_right, real_inner_self_eq_norm_sq,
        show ‖y - complexToR2 m‖ = ‖complexToR2.symm y - m‖ by
          rw [← norm_complexToR2 (complexToR2.symm y - m), complexToR2_sub,
            MeasurableEquiv.apply_symm_apply], ← Complex.normSq_eq_norm_sq]
      field_simp [hv.ne']
    rw [hpi, hsdet, show -⟪y - complexToR2 m, S⁻¹.toEuclideanLin (y - complexToR2 m)⟫ / 2 =
        -(⟪y - complexToR2 m, S⁻¹.toEuclideanLin (y - complexToR2 m)⟫ / 2) by ring,
      hquad, ← neg_div]
    congr 1; field_simp [hv.ne']
  apply MeasurableEquiv.map_measurableEquiv_injective complexToR2
  rw [map_complexToR2_complexGaussian1D m hv.le,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS (complexToR2 m),
    MeasurableEquiv.map_withDensity, measurePreserving_complexToR2.map_eq]
  exact withDensity_congr_ae (ae_of_all _ fun y ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDF_def]; dsimp only; rw [hpdf y])

private lemma measurable_ofReal_kernel (m : ℂ) (v : ℝ) :
    Measurable fun z : ℂ ↦ ENNReal.ofReal (complexAWGNKernelDensity v (z - m)) :=
  ((continuous_complexAWGNKernelDensity v).comp
    (continuous_id.sub continuous_const)).measurable.ennreal_ofReal

/-- Integration against `complexGaussian1D m v` (`v > 0`) reduces to Lebesgue integration. -/
theorem integral_complexGaussian1D (m : ℂ) {v : ℝ} (hv : 0 < v)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    ∫ z : ℂ, f z ∂complexGaussian1D m v =
      ∫ z : ℂ, complexAWGNKernelDensity v (z - m) • f z := by
  rw [complexGaussian1D_eq_withDensity m hv, integral_withDensity_eq_integral_toReal_smul
    (measurable_ofReal_kernel m v) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (complexAWGNKernelDensity_nonneg hv.le _)])

/-- Integrability against `complexGaussian1D m v` (`v > 0`) reduces to Lebesgue integrability
weighted by `complexAWGNKernelDensity v (z - m)`. -/
theorem integrable_complexGaussian1D_iff (m : ℂ) {v : ℝ} (hv : 0 < v)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    Integrable f (complexGaussian1D m v) ↔
      Integrable (fun z : ℂ ↦ complexAWGNKernelDensity v (z - m) • f z) := by
  rw [complexGaussian1D_eq_withDensity m hv, integrable_withDensity_iff_integrable_smul'
    (measurable_ofReal_kernel m v) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (ae_of_all _ fun z ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (complexAWGNKernelDensity_nonneg hv.le _)])

/-- Uniform Gaussian-smoothed output density $p_v(z) = |\iota|^{-1} \sum_i K_v(z - x_i)$. -/
def constellationMixtureDensity {ι : Type*} [Fintype ι] (x : ι → ℂ) (v : ℝ) (z : ℂ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, complexAWGNKernelDensity v (z - x i)

/-- Unapplied definitional unfolding of `constellationMixtureDensity`. -/
theorem constellationMixtureDensity_def {ι : Type*} [Fintype ι] (x : ι → ℂ) (v : ℝ) :
    constellationMixtureDensity x v =
      fun z : ℂ ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, complexAWGNKernelDensity v (z - x i) := (rfl)

/-- Pointwise evaluation of `constellationMixtureDensity`. -/
@[simp, grind =]
theorem constellationMixtureDensity_apply {ι : Type*} [Fintype ι]
    (x : ι → ℂ) (v : ℝ) (z : ℂ) :
    constellationMixtureDensity x v z =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, complexAWGNKernelDensity v (z - x i) := (rfl)

/-- For a nonempty constellation and `v > 0`, `constellationMixtureDensity x v z > 0`. -/
theorem constellationMixtureDensity_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) (z : ℂ) : 0 < constellationMixtureDensity x v z :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.sum_pos (fun i _ ↦ complexAWGNKernelDensity_pos hv (z - x i)) Finset.univ_nonempty)

/-- For `v ≥ 0`, `constellationMixtureDensity x v z ≥ 0`. -/
theorem constellationMixtureDensity_nonneg {ι : Type*} [Fintype ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 ≤ v) (z : ℂ) : 0 ≤ constellationMixtureDensity x v z :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ complexAWGNKernelDensity_nonneg hv (z - x i))

/-- For `v > 0`, `constellationMixtureDensity x v z ≤ (Real.pi * v)⁻¹`. -/
theorem constellationMixtureDensity_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) (z : ℂ) :
    constellationMixtureDensity x v z ≤ (Real.pi * v)⁻¹ := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    complexAWGNKernelDensity_le hv (z - x i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul])

/-- Continuity of the Gaussian-smoothed constellation output density
`constellationMixtureDensity x v`. -/
theorem continuous_constellationMixtureDensity {ι : Type*} [Fintype ι]
    (x : ι → ℂ) (v : ℝ) : Continuous (constellationMixtureDensity x v) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
    (continuous_complexAWGNKernelDensity v).comp (continuous_id.sub continuous_const))

/-- For `v > 0`, `constellationMixtureDensity x v` is Lebesgue integrable on `ℂ`. -/
theorem integrable_constellationMixtureDensity {ι : Type*} [Fintype ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) : Integrable (constellationMixtureDensity x v) :=
  (integrable_finsetSum _ fun i _ ↦ integrable_complexAWGNKernelDensity hv (x i)).const_mul _

/-- For a nonempty constellation and `v > 0`, `constellationMixtureDensity x v` has mass `1`. -/
theorem integral_constellationMixtureDensity {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) : ∫ z : ℂ, constellationMixtureDensity x v z = 1 := by
  rw [constellationMixtureDensity_def, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_complexAWGNKernelDensity hv (x i)]
  simp_rw [integral_complexAWGNKernelDensity hv]
  simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

end KernelAndMixture

/-! ### 2. Polynomial-times-Gaussian integrability and uniform `[v₀, v₁]` bounds -/

section PolynomialGaussianBounds

/-- For `b > 0` and any `k : ℕ`, `z ↦ ‖z‖ ^ k * Real.exp (-b * ‖z‖ ^ 2)` is integrable on `ℂ`. -/
theorem integrable_norm_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ k * Real.exp (-b * ‖z‖ ^ 2)) := by
  set a : ℝ := b / 2
  have ha : 0 < a := div_pos hb two_pos
  have hexp_int : Integrable (fun z : ℂ ↦ Real.exp (-a * ‖z‖ ^ 2)) :=
    ((integrable_complexAWGNKernelDensity (inv_pos.mpr ha) 0).const_mul (Real.pi * a⁻¹)).congr
      (ae_of_all _ fun z ↦ by
        dsimp only; rw [sub_zero, complexAWGNKernelDensity_apply, Complex.normSq_eq_norm_sq,
          div_inv_eq_mul]; field_simp [Real.pi_pos.ne', ha.ne'])
  refine (hexp_int.const_mul (1 + (k.factorial : ℝ) / a ^ k)).mono' (by fun_prop)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : ‖z‖ ^ k ≤ 1 + ‖z‖ ^ (2 * k) := by
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · exact (pow_le_one₀ (norm_nonneg z) hz).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ hz.le (by omega : k ≤ 2 * k)).trans
        (le_add_of_nonneg_left zero_le_one)
  have hfac := ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
    (Real.pow_div_factorial_le_exp (x := a * ‖z‖ ^ 2) (by positivity) k)).trans_eq (mul_comm _ _)
  rw [mul_pow, ← pow_mul] at hfac
  have heven : ‖z‖ ^ (2 * k) ≤ ((k.factorial : ℝ) / a ^ k) * Real.exp (a * ‖z‖ ^ 2) :=
    (div_le_div_of_nonneg_right hfac (pow_nonneg ha.le k)).trans_eq'
      (by field_simp [pow_ne_zero k ha.ne']) |>.trans_eq (by ring)
  have hexp_mul : Real.exp (a * ‖z‖ ^ 2) * Real.exp (-b * ‖z‖ ^ 2) = Real.exp (-a * ‖z‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; dsimp only [a]; ring
  have hexp_le : Real.exp (-b * ‖z‖ ^ 2) ≤ Real.exp (-a * ‖z‖ ^ 2) :=
    Real.exp_le_exp.mpr (by dsimp only [a]; nlinarith [sq_nonneg ‖z‖])
  calc ‖z‖ ^ k * Real.exp (-b * ‖z‖ ^ 2)
      ≤ (1 + ((k.factorial : ℝ) / a ^ k) * Real.exp (a * ‖z‖ ^ 2)) *
          Real.exp (-b * ‖z‖ ^ 2) := by gcongr; exact hpow.trans (by gcongr)
    _ ≤ Real.exp (-a * ‖z‖ ^ 2) + ((k.factorial : ℝ) / a ^ k) * Real.exp (-a * ‖z‖ ^ 2) := by
        rw [add_mul, one_mul, mul_assoc, hexp_mul]; gcongr
    _ = _ := by ring

/-- Quartic-in-norm polynomial times Gaussian envelope is integrable on `ℂ` for `b > 0`. -/
theorem integrable_poly_exp_bound (A B C b : ℝ) (hb : 0 < b) :
    Integrable (fun z : ℂ ↦ (A + B * ‖z‖ ^ 2 + C * ‖z‖ ^ 4) * Real.exp (-b * ‖z‖ ^ 2)) := by
  have heq : (fun z : ℂ ↦ (A + B * ‖z‖ ^ 2 + C * ‖z‖ ^ 4) * Real.exp (-b * ‖z‖ ^ 2)) =
      fun z ↦ A * (‖z‖ ^ 0 * Real.exp (-b * ‖z‖ ^ 2)) +
        B * (‖z‖ ^ 2 * Real.exp (-b * ‖z‖ ^ 2)) + C * (‖z‖ ^ 4 * Real.exp (-b * ‖z‖ ^ 2)) :=
    funext fun z ↦ by simp only [pow_zero, one_mul]; ring
  rw [heq]
  exact (((integrable_norm_pow_mul_exp_neg_mul_sq hb 0).const_mul A).add
    ((integrable_norm_pow_mul_exp_neg_mul_sq hb 2).const_mul B)).add
    ((integrable_norm_pow_mul_exp_neg_mul_sq hb 4).const_mul C)

/-- Upper bound `Complex.normSq (z - w) ≤ 2 * ‖z‖ ^ 2 + 2 * R ^ 2` when `‖w‖ ≤ R`. -/
theorem normSq_sub_le {z w : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) :
    Complex.normSq (z - w) ≤ 2 * ‖z‖ ^ 2 + 2 * R ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  have htri : ‖z - w‖ ≤ ‖z‖ + R := (norm_sub_le z w).trans (by gcongr)
  nlinarith [sq_nonneg (‖z‖ - R), norm_nonneg (z - w), norm_nonneg z]

/-- Lower bound `‖z‖ ^ 2 / 2 - R ^ 2 ≤ Complex.normSq (z - w)` when `‖w‖ ≤ R`. -/
theorem half_norm_sq_sub_le_normSq_sub {z w : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) :
    ‖z‖ ^ 2 / 2 - R ^ 2 ≤ Complex.normSq (z - w) := by
  rw [Complex.normSq_eq_norm_sq]
  have htri : ‖z‖ ≤ ‖z - w‖ + R :=
    (show ‖z‖ = ‖(z - w) + w‖ by ring_nf) ▸ (norm_add_le _ _).trans (by gcongr)
  nlinarith [sq_nonneg (‖z - w‖ - R), norm_nonneg (z - w), norm_nonneg z]

/-- Uniform Gaussian upper bound on `complexAWGNKernelDensity v (z - w)` for `v ∈ [v₀, v₁]` and
`‖w‖ ≤ R`. -/
theorem complexAWGNKernelDensity_le_of_mem_Icc {v₀ v₁ v : ℝ} (hv₀ : 0 < v₀)
    (hv : v ∈ Set.Icc v₀ v₁) {z w : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) :
    complexAWGNKernelDensity v (z - w) ≤
      (Real.pi * v₀)⁻¹ * Real.exp (R ^ 2 / v₀) * Real.exp (-‖z‖ ^ 2 / (2 * v₁)) := by
  have hv_pos : 0 < v := hv₀.trans_le hv.1
  have hv₁ : 0 < v₁ := hv_pos.trans_le hv.2
  rw [complexAWGNKernelDensity_apply]
  have h1 : -Complex.normSq (z - w) / v ≤ R ^ 2 / v - ‖z‖ ^ 2 / (2 * v) :=
    (div_le_div_of_nonneg_right (neg_le_neg (half_norm_sq_sub_le_normSq_sub hw))
      hv_pos.le).trans_eq (by ring)
  have h2 : R ^ 2 / v ≤ R ^ 2 / v₀ := div_le_div_of_nonneg_left (sq_nonneg R) hv₀ hv.1
  have h3 : ‖z‖ ^ 2 / (2 * v₁) ≤ ‖z‖ ^ 2 / (2 * v) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr; exact hv.2)
  have hexp : Real.exp (-Complex.normSq (z - w) / v) ≤
      Real.exp (R ^ 2 / v₀) * Real.exp (-‖z‖ ^ 2 / (2 * v₁)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (h1.trans ((sub_le_sub h2 h3).trans_eq (by ring)))
  have hcoef : (Real.pi * v)⁻¹ ≤ (Real.pi * v₀)⁻¹ := by gcongr; exact hv.1
  exact (mul_le_mul hcoef hexp (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

/-- Uniform Gaussian upper bound on `constellationMixtureDensity x v z` for `v ∈ [v₀, v₁]`. -/
theorem constellationMixtureDensity_le_of_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v₀ v₁ v : ℝ} (hv₀ : 0 < v₀) (hv : v ∈ Set.Icc v₀ v₁) (z : ℂ) :
    constellationMixtureDensity x v z ≤
      (Real.pi * v₀)⁻¹ * Real.exp ((∑ i : ι, ‖x i‖) ^ 2 / v₀) *
        Real.exp (-‖z‖ ^ 2 / (2 * v₁)) := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ i : ι, complexAWGNKernelDensity v (z - x i) ≤
      ∑ _i : ι, (Real.pi * v₀)⁻¹ * Real.exp ((∑ j : ι, ‖x j‖) ^ 2 / v₀) *
        Real.exp (-‖z‖ ^ 2 / (2 * v₁)) :=
    Finset.sum_le_sum fun i _ ↦ complexAWGNKernelDensity_le_of_mem_Icc hv₀ hv (z := z)
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul])

/-- Quadratic dominating bound for `|Real.log (constellationMixtureDensity x v z)|` on `[v₀, v₁]`.
-/
def logMixBound {ι : Type*} [Fintype ι] (x : ι → ℂ) (v₀ v₁ : ℝ) (z : ℂ) : ℝ :=
  max |Real.log ((Real.pi * v₀)⁻¹)|
      |Real.log ((Real.pi * v₁)⁻¹ * Real.exp (-2 * (∑ i : ι, ‖x i‖) ^ 2 / v₀))| +
    (2 / v₀) * ‖z‖ ^ 2

/-- Unapplied definitional unfolding of `logMixBound`. -/
theorem logMixBound_def {ι : Type*} [Fintype ι] (x : ι → ℂ) (v₀ v₁ : ℝ) :
    logMixBound x v₀ v₁ = fun z : ℂ ↦
      max |Real.log ((Real.pi * v₀)⁻¹)|
          |Real.log ((Real.pi * v₁)⁻¹ * Real.exp (-2 * (∑ i : ι, ‖x i‖) ^ 2 / v₀))| +
        (2 / v₀) * ‖z‖ ^ 2 := (rfl)

/-- Pointwise evaluation of `logMixBound`. -/
@[simp, grind =]
theorem logMixBound_apply {ι : Type*} [Fintype ι] (x : ι → ℂ) (v₀ v₁ : ℝ) (z : ℂ) :
    logMixBound x v₀ v₁ z =
      max |Real.log ((Real.pi * v₀)⁻¹)|
          |Real.log ((Real.pi * v₁)⁻¹ * Real.exp (-2 * (∑ i : ι, ‖x i‖) ^ 2 / v₀))| +
        (2 / v₀) * ‖z‖ ^ 2 := (rfl)

/-- Uniform quadratic upper bound on `|Real.log (constellationMixtureDensity x v z)|` for
`v ∈ [v₀, v₁]`. -/
theorem abs_log_constellationMixtureDensity_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v₀ v₁ v : ℝ} (hv₀ : 0 < v₀) (hv : v ∈ Set.Icc v₀ v₁) (z : ℂ) :
    |Real.log (constellationMixtureDensity x v z)| ≤ logMixBound x v₀ v₁ z := by
  set R : ℝ := ∑ i : ι, ‖x i‖
  have hv_pos : 0 < v := hv₀.trans_le hv.1
  have hv₁ : 0 < v₁ := hv_pos.trans_le hv.2
  have hlog_ub : Real.log (constellationMixtureDensity x v z) ≤ Real.log ((Real.pi * v₀)⁻¹) :=
    Real.log_le_log (constellationMixtureDensity_pos x hv_pos z)
      ((constellationMixtureDensity_le x hv_pos z).trans (by gcongr; exact hv.1))
  set c₁ : ℝ := (Real.pi * v₁)⁻¹ * Real.exp (-2 * R ^ 2 / v₀)
  have hc₁ : 0 < c₁ := by positivity
  have hker_lb : ∀ i : ι, c₁ * Real.exp (-2 * ‖z‖ ^ 2 / v₀) ≤
      complexAWGNKernelDensity v (z - x i) := fun i ↦ by
    have hns := normSq_sub_le (z := z)
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i))
    have h1 := div_le_div_of_nonneg_right (neg_le_neg hns) hv_pos.le
    have h2 : -(2 * ‖z‖ ^ 2 + 2 * R ^ 2) / v₀ ≤ -(2 * ‖z‖ ^ 2 + 2 * R ^ 2) / v := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hv₀ hv.1
    have h4 : (Real.pi * v₁)⁻¹ ≤ (Real.pi * v)⁻¹ := by gcongr; exact hv.2
    have h5 : Real.exp (-2 * R ^ 2 / v₀ + -2 * ‖z‖ ^ 2 / v₀) ≤
        Real.exp (-Complex.normSq (z - x i) / v) := Real.exp_le_exp.mpr
      ((show -2 * R ^ 2 / v₀ + -2 * ‖z‖ ^ 2 / v₀ = -(2 * ‖z‖ ^ 2 + 2 * R ^ 2) / v₀ by
        ring).symm ▸ h2.trans h1)
    rw [complexAWGNKernelDensity_apply]
    exact (mul_le_mul h4 h5 (Real.exp_pos _).le (by positivity)).trans_eq'
      (by dsimp only [c₁]; rw [mul_assoc, ← Real.exp_add])
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hp_lb : c₁ * Real.exp (-2 * ‖z‖ ^ 2 / v₀) ≤ constellationMixtureDensity x v z := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hker_lb i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    exact (le_of_eq (by field_simp [hcard.ne'])).trans
      (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hlog_lb : Real.log c₁ - (2 / v₀) * ‖z‖ ^ 2 ≤
      Real.log (constellationMixtureDensity x v z) := by
    have hl := Real.log_le_log (mul_pos hc₁ (Real.exp_pos _)) hp_lb
    rw [Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    linarith [show -2 * ‖z‖ ^ 2 / v₀ = -(2 / v₀ * ‖z‖ ^ 2) by ring]
  rw [abs_le, logMixBound_apply]
  exact ⟨by linarith [neg_abs_le (Real.log c₁),
      le_max_right |Real.log ((Real.pi * v₀)⁻¹)| |Real.log c₁|],
    by linarith [le_abs_self (Real.log ((Real.pi * v₀)⁻¹)),
      le_max_left |Real.log ((Real.pi * v₀)⁻¹)| |Real.log c₁|,
      show (0 : ℝ) ≤ (2 / v₀) * ‖z‖ ^ 2 by positivity]⟩

/-- Integrability of quadratic polynomial times Gaussian times `(1 + logMixBound x v₀ v₁ z)`. -/
theorem integrable_poly2_mul_one_add_logMixBound {ι : Type*} [Fintype ι]
    (x : ι → ℂ) (v₀ : ℝ) {v₁ : ℝ} (hv₁ : 0 < v₁) (A B : ℝ) :
    Integrable (fun z : ℂ ↦ (A + B * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2 / (2 * v₁)) *
      (1 + logMixBound x v₀ v₁ z)) := by
  set C₀ : ℝ := max |Real.log ((Real.pi * v₀)⁻¹)|
    |Real.log ((Real.pi * v₁)⁻¹ * Real.exp (-2 * (∑ i : ι, ‖x i‖) ^ 2 / v₀))|
  refine (integrable_poly_exp_bound (A * (1 + C₀)) (A * (2 / v₀) + B * (1 + C₀))
    (B * (2 / v₀)) (2 * v₁)⁻¹ (by positivity)).congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [logMixBound_apply]
  rw [show -‖z‖ ^ 2 / (2 * v₁) = -(2 * v₁)⁻¹ * ‖z‖ ^ 2 by ring]; ring

/-- Any continuous `f` dominated by `(A + B * ‖z‖ ^ 2) * exp (-‖z‖ ^ 2 / (2 * v))` makes
`f z * Real.log (constellationMixtureDensity x v z)` integrable. -/
theorem integrable_mul_log_of_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) {A B : ℝ} {f : ℂ → ℝ} (hf_cont : Continuous f)
    (hf_le : ∀ z : ℂ, ‖f z‖ ≤ (A + B * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2 / (2 * v))) :
    Integrable (fun z : ℂ ↦ f z * Real.log (constellationMixtureDensity x v z)) := by
  refine (integrable_poly2_mul_one_add_logMixBound x v hv A B).mono'
    (hf_cont.mul ((continuous_constellationMixtureDensity x v).log fun z ↦
      (constellationMixtureDensity_pos x hv z).ne')).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (hf_le z)
    ((abs_log_constellationMixtureDensity_le x hv ⟨le_rfl, le_rfl⟩ z).trans (by linarith))
    (abs_nonneg _) ((norm_nonneg (f z)).trans (hf_le z))

/-- Integrability of `p_v(z) * Real.log (p_v(z))` on `ℂ` for `v > 0`. -/
theorem integrable_mixture_mul_log {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun z : ℂ ↦ constellationMixtureDensity x v z *
      Real.log (constellationMixtureDensity x v z)) :=
  integrable_mul_log_of_bound x hv (continuous_constellationMixtureDensity x v)
    (A := (Real.pi * v)⁻¹ * Real.exp ((∑ i : ι, ‖x i‖) ^ 2 / v)) (B := 0) fun z ↦ by
      rw [Real.norm_of_nonneg (constellationMixtureDensity_nonneg x hv.le z)]
      exact (constellationMixtureDensity_le_of_mem_Icc x hv ⟨le_rfl, le_rfl⟩ z).trans_eq
        (by ring)

/-- Integrability of `K_v(z - x i) * Real.log (p_v(z))` on `ℂ` for `v > 0`. -/
theorem integrable_kernel_mul_log_mixture {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) (i : ι) :
    Integrable (fun z : ℂ ↦ complexAWGNKernelDensity v (z - x i) *
      Real.log (constellationMixtureDensity x v z)) :=
  integrable_mul_log_of_bound x hv
    ((continuous_complexAWGNKernelDensity v).comp (continuous_id.sub continuous_const))
    (A := (Real.pi * v)⁻¹ * Real.exp ((∑ j : ι, ‖x j‖) ^ 2 / v)) (B := 0) fun z ↦ by
      rw [Real.norm_of_nonneg (complexAWGNKernelDensity_nonneg hv.le _)]
      exact (complexAWGNKernelDensity_le_of_mem_Icc hv ⟨le_rfl, le_rfl⟩
        (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i))).trans_eq
        (by ring)

/-- Integrability of `K_v(z - m) * Real.log (K_v(z - m))` on `ℂ` for `v > 0`. -/
theorem integrable_kernel_mul_log_kernel {v : ℝ} (hv : 0 < v) (m : ℂ) :
    Integrable (fun z : ℂ ↦ complexAWGNKernelDensity v (z - m) *
      Real.log (complexAWGNKernelDensity v (z - m))) := by
  rw [show (fun z ↦ complexAWGNKernelDensity v (z - m) *
        Real.log (complexAWGNKernelDensity v (z - m))) =
      fun z ↦ (-Real.log (Real.pi * v)) * complexAWGNKernelDensity v (z - m) -
        complexAWGNKernelDensity v (z - m) * (Complex.normSq (z - m) / v) from funext fun z ↦ by
      rw [complexAWGNKernelDensity_apply, Real.log_mul (inv_ne_zero (mul_pos Real.pi_pos hv).ne')
        (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
      simp only [← complexAWGNKernelDensity_apply]; ring]
  refine ((integrable_complexAWGNKernelDensity hv m).const_mul _).sub ?_
  have h2 : Integrable (fun z : ℂ ↦ ‖z - m‖ ^ 2) (complexGaussian1D m v) := by
    have hsub := (memLp_id_complexGaussian1D m v 2 (by simp)).sub (memLp_const m)
    exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  exact ((integrable_complexGaussian1D_iff m hv _).mp (h2.div_const v)).congr
    (ae_of_all _ fun z ↦ by dsimp only; rw [smul_eq_mul, Complex.normSq_eq_norm_sq])

end PolynomialGaussianBounds

/-! ### 3. Constellation mutual information and differential-entropy identity -/

section MutualInfo

/-- Mutual information (in nats) of a uniform finite constellation `x : ι → ℂ` over the scalar
complex AWGN channel at SNR `γ : ℝ`, defined as `0` for `γ ≤ 0`. -/
def constellationAWGNMutualInfoNat {ι : Type*} [Fintype ι] (x : ι → ℂ) (γ : ℝ) : ℝ :=
  if 0 < γ then
    Real.log (Fintype.card ι) - (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      ∫ n : ℂ, Real.log (∑ j : ι,
        Real.exp (-γ * (Complex.normSq (x i - x j + n) - Complex.normSq n)))
        ∂complexGaussian1D 0 γ⁻¹
  else 0

/-- Definitional unfolding of `constellationAWGNMutualInfoNat`. -/
theorem constellationAWGNMutualInfoNat_def {ι : Type*} [Fintype ι] (x : ι → ℂ) (γ : ℝ) :
    constellationAWGNMutualInfoNat x γ =
      if 0 < γ then
        Real.log (Fintype.card ι) - (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          ∫ n : ℂ, Real.log (∑ j : ι,
            Real.exp (-γ * (Complex.normSq (x i - x j + n) - Complex.normSq n)))
            ∂complexGaussian1D 0 γ⁻¹
      else 0 := (rfl)

/-- For `γ ≤ 0`, `constellationAWGNMutualInfoNat x γ` vanishes. -/
@[simp, grind =]
theorem constellationAWGNMutualInfoNat_of_nonpos {ι : Type*} [Fintype ι]
    (x : ι → ℂ) {γ : ℝ} (hγ : γ ≤ 0) : constellationAWGNMutualInfoNat x γ = 0 := by
  rw [constellationAWGNMutualInfoNat_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hγ)

/-- For `γ > 0`, `constellationAWGNMutualInfoNat x γ` equals its positive-SNR integral. -/
theorem constellationAWGNMutualInfoNat_of_pos {ι : Type*} [Fintype ι]
    (x : ι → ℂ) {γ : ℝ} (hγ : 0 < γ) :
    constellationAWGNMutualInfoNat x γ =
      Real.log (Fintype.card ι) - (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        ∫ n : ℂ, Real.log (∑ j : ι,
          Real.exp (-γ * (Complex.normSq (x i - x j + n) - Complex.normSq n)))
          ∂complexGaussian1D 0 γ⁻¹ := by
  rw [constellationAWGNMutualInfoNat_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hγ h

/-- Mutual information (in bits) of a uniform finite constellation `x : ι → ℂ` over the scalar
complex AWGN channel at SNR `γ : ℝ`. -/
def constellationAWGNMutualInfoBits {ι : Type*} [Fintype ι] (x : ι → ℂ) (γ : ℝ) : ℝ :=
  constellationAWGNMutualInfoNat x γ / Real.log 2

/-- Unapplied definitional unfolding of `constellationAWGNMutualInfoBits`. -/
theorem constellationAWGNMutualInfoBits_def {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    constellationAWGNMutualInfoBits x =
      fun γ : ℝ ↦ constellationAWGNMutualInfoNat x γ / Real.log 2 := (rfl)

/-- Conversion between bit and nat mutual information for a finite constellation. -/
@[grind =]
theorem constellationAWGNMutualInfoBits_apply {ι : Type*} [Fintype ι]
    (x : ι → ℂ) (γ : ℝ) :
    constellationAWGNMutualInfoBits x γ = constellationAWGNMutualInfoNat x γ / Real.log 2 := (rfl)

/-- For `γ ≤ 0`, `constellationAWGNMutualInfoBits x γ` vanishes. -/
@[simp, grind =]
theorem constellationAWGNMutualInfoBits_of_nonpos {ι : Type*} [Fintype ι]
    (x : ι → ℂ) {γ : ℝ} (hγ : γ ≤ 0) : constellationAWGNMutualInfoBits x γ = 0 := by
  rw [constellationAWGNMutualInfoBits_apply, constellationAWGNMutualInfoNat_of_nonpos x hγ,
    zero_div]

/-- Integrability of the log likelihood-ratio sum under `complexGaussian1D 0 γ⁻¹` (`γ > 0`). -/
theorem integrable_log_ratioSum {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {γ : ℝ} (hγ : 0 < γ) (i : ι) :
    Integrable (fun n : ℂ ↦ Real.log (∑ j : ι,
      Real.exp (-γ * (Complex.normSq (x i - x j + n) - Complex.normSq n))))
      (complexGaussian1D 0 γ⁻¹) := by
  set S : ℂ → ℝ := fun n ↦
    ∑ j : ι, Real.exp (-γ * (Complex.normSq (x i - x j + n) - Complex.normSq n))
  set M : ℂ → ℝ := fun n ↦ ∑ j : ι, (Complex.normSq (x i - x j) + 2 * ‖x i - x j‖ * ‖n‖)
  have hdiff : ∀ j : ι, ∀ n : ℂ, |Complex.normSq (x i - x j + n) - Complex.normSq n| ≤
      Complex.normSq (x i - x j) + 2 * ‖x i - x j‖ * ‖n‖ := fun j n ↦ by
    have hpow : Complex.normSq (x i - x j + n) - Complex.normSq n =
        Complex.normSq (x i - x j) + 2 * ((x i - x j).re * n.re + (x i - x j).im * n.im) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
    have hcs : |(x i - x j).re * n.re + (x i - x j).im * n.im| ≤ ‖x i - x j‖ * ‖n‖ := by
      rw [← inner_complexToR2]
      exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_complexToR2, norm_complexToR2])
    rw [hpow]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (Complex.normSq_nonneg _), abs_mul, abs_of_pos two_pos]; linarith
  have hM_nn : ∀ (n : ℂ) (j : ι), 0 ≤ Complex.normSq (x i - x j) + 2 * ‖x i - x j‖ * ‖n‖ :=
    fun n j ↦ add_nonneg (Complex.normSq_nonneg _)
      (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (norm_nonneg _))
  have hS_pos : ∀ n : ℂ, 0 < S n :=
    fun n ↦ Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hn_int : Integrable (fun n : ℂ ↦ ‖n‖) (complexGaussian1D 0 γ⁻¹) :=
    ((memLp_id_complexGaussian1D 0 γ⁻¹ 1 (by simp)).integrable le_rfl).norm
  have hM_int : Integrable (fun n : ℂ ↦ Real.log (Fintype.card ι) + γ * M n)
      (complexGaussian1D 0 γ⁻¹) := (integrable_const _).add
    ((integrable_finsetSum _ fun j _ ↦ (integrable_const _).add (hn_int.const_mul _)).const_mul γ)
  have hS_cont : Continuous S := continuous_finsetSum _ fun j _ ↦ continuous_exp.comp
    (((Complex.continuous_normSq.comp (continuous_const.add continuous_id)).sub
      Complex.continuous_normSq).const_mul (-γ))
  refine hM_int.mono' (hS_cont.log fun n ↦ (hS_pos n).ne').aestronglyMeasurable
    (ae_of_all _ fun n ↦ ?_)
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have h1 : Real.exp (-γ * M n) ≤ S n := (Real.exp_le_exp.mpr (by
    have hle1 := (le_abs_self _).trans ((hdiff j₀ n).trans
      (Finset.single_le_sum (fun j _ ↦ hM_nn n j) (Finset.mem_univ j₀)))
    nlinarith)).trans (Finset.single_le_sum (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀))
  have h2 : S n ≤ (Fintype.card ι : ℝ) * Real.exp (γ * M n) := by
    refine (Finset.sum_le_sum (g := fun _ : ι ↦ Real.exp (γ * M n)) fun j _ ↦
      Real.exp_le_exp.mpr ?_).trans_eq (by simp)
    have hle1 := (neg_le_abs _).trans ((hdiff j n).trans
      (Finset.single_le_sum (fun k _ ↦ hM_nn n k) (Finset.mem_univ j)))
    nlinarith
  have hl1 : -(γ * M n) ≤ Real.log (S n) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hl2 : Real.log (S n) ≤ Real.log (Fintype.card ι) + γ * M n := by
    have hlog2 := Real.log_le_log (hS_pos n) h2
    rwa [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog2
  have hlog_card_nn : 0 ≤ Real.log (Fintype.card ι) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos)
  rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, hl2⟩

/-- Equivalence between constellation mutual information and differential output entropy minus
noise entropy `1 + log (π γ⁻¹)` for `γ > 0`. -/
theorem constellationAWGNMutualInfoNat_eq_entropy {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {γ : ℝ} (hγ : 0 < γ) :
    constellationAWGNMutualInfoNat x γ =
      -(∫ z : ℂ, constellationMixtureDensity x γ⁻¹ z *
          Real.log (constellationMixtureDensity x γ⁻¹ z)) -
        (1 + Real.log (Real.pi * γ⁻¹)) := by
  set v : ℝ := γ⁻¹
  have hv : 0 < v := inv_pos.mpr hγ
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hint_sum : ∫ z : ℂ, constellationMixtureDensity x v z *
        Real.log (constellationMixtureDensity x v z) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ z : ℂ,
        complexAWGNKernelDensity v (z - x i) * Real.log (constellationMixtureDensity x v z) := by
    rw [show (fun z ↦ constellationMixtureDensity x v z *
          Real.log (constellationMixtureDensity x v z)) =
        fun z ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          complexAWGNKernelDensity v (z - x i) * Real.log (constellationMixtureDensity x v z) from
        funext fun z ↦ by rw [constellationMixtureDensity_apply, mul_assoc, Finset.sum_mul],
      integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_kernel_mul_log_mixture x hv i]
  have hshift : ∀ i : ι, ∫ z : ℂ, complexAWGNKernelDensity v (z - x i) *
        Real.log (constellationMixtureDensity x v z) =
      ∫ n : ℂ, Real.log (constellationMixtureDensity x v (x i + n)) ∂complexGaussian1D 0 v := by
    intro i
    rw [← integral_add_left_eq_self (fun z ↦ complexAWGNKernelDensity v (z - x i) *
        Real.log (constellationMixtureDensity x v z)) (x i), integral_complexGaussian1D 0 hv]
    exact integral_congr_ae (ae_of_all _ fun n ↦ by
      dsimp only; rw [sub_zero, smul_eq_mul, add_sub_cancel_left])
  have hlog_expand : ∀ i : ι, ∀ n : ℂ,
      Real.log (constellationMixtureDensity x v (x i + n)) =
        -Real.log (Fintype.card ι) - Real.log (Real.pi * v) - Complex.normSq n / v +
          Real.log (∑ j : ι,
            Real.exp (-γ * (Complex.normSq (x i - x j + n) - Complex.normSq n))) := fun i n ↦ by
    set S : ℝ := ∑ j : ι, Real.exp (-γ * (Complex.normSq (x i - x j + n) - Complex.normSq n))
    have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hprod : constellationMixtureDensity x v (x i + n) =
        ((Fintype.card ι : ℝ) * (Real.pi * v))⁻¹ * Real.exp (-Complex.normSq n / v) * S := by
      rw [constellationMixtureDensity_apply]
      have hterm : ∀ j : ι, complexAWGNKernelDensity v (x i + n - x j) =
          (Real.pi * v)⁻¹ * Real.exp (-Complex.normSq n / v) *
            Real.exp (-γ * (Complex.normSq (x i - x j + n) - Complex.normSq n)) := fun j ↦ by
        rw [complexAWGNKernelDensity_apply, mul_assoc, ← Real.exp_add]
        congr 2; rw [show x i + n - x j = x i - x j + n by ring]
        dsimp only [v]; field_simp [hγ.ne']; ring
      simp_rw [hterm, ← Finset.mul_sum]; rw [mul_inv]; ring
    rw [hprod, Real.log_mul (mul_ne_zero (inv_ne_zero (mul_ne_zero hcard_pos.ne'
        (mul_pos Real.pi_pos hv).ne')) (Real.exp_pos _).ne') hS_pos.ne',
      Real.log_mul (inv_ne_zero (mul_ne_zero hcard_pos.ne' (mul_pos Real.pi_pos hv).ne'))
        (Real.exp_pos _).ne',
      Real.log_inv, Real.log_mul hcard_pos.ne' (mul_pos Real.pi_pos hv).ne', Real.log_exp]
    ring
  have hnorm_sq_int : Integrable (fun n : ℂ ↦ Complex.normSq n / v) (complexGaussian1D 0 v) :=
    ((integrable_norm_sq_complexGaussian1D 0 v).div_const v).congr
      (ae_of_all _ fun n ↦ by dsimp only; rw [Complex.normSq_eq_norm_sq])
  have hnorm_sq_eval : ∫ n : ℂ, Complex.normSq n / v ∂complexGaussian1D 0 v = 1 := by
    rw [integral_div, show ∫ n : ℂ, Complex.normSq n ∂complexGaussian1D 0 v = v by
      simp_rw [Complex.normSq_eq_norm_sq]; exact integral_norm_sq_complexGaussian1D hv.le,
      div_self hv.ne']
  have heach : ∀ i : ι,
      ∫ n : ℂ, Real.log (constellationMixtureDensity x v (x i + n)) ∂complexGaussian1D 0 v =
        -Real.log (Fintype.card ι) - (1 + Real.log (Real.pi * v)) +
          ∫ n : ℂ, Real.log (∑ j : ι,
            Real.exp (-γ * (Complex.normSq (x i - x j + n) - Complex.normSq n)))
            ∂complexGaussian1D 0 v := fun i ↦ by
    simp_rw [hlog_expand i]
    have h123 : Integrable (fun n : ℂ ↦ -Real.log (Fintype.card ι) - Real.log (Real.pi * v) -
        Complex.normSq n / v) (complexGaussian1D 0 v) :=
      ((integrable_const _).sub (integrable_const _)).sub hnorm_sq_int
    rw [integral_add h123 (integrable_log_ratioSum x hγ i),
      integral_sub (integrable_const _) hnorm_sq_int, integral_const, probReal_univ,
      smul_eq_mul, one_mul, hnorm_sq_eval]
    ring
  rw [constellationAWGNMutualInfoNat_of_pos x hγ, hint_sum]
  simp_rw [hshift, heach, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [mul_add, show (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) *
      (-Real.log (Fintype.card ι) - (1 + Real.log (Real.pi * v)))) =
      -Real.log (Fintype.card ι) - (1 + Real.log (Real.pi * v)) by field_simp [hcard_pos.ne']]
  ring

/-- Nonnegativity of `constellationAWGNMutualInfoNat` for all `γ : ℝ`. -/
theorem constellationAWGNMutualInfoNat_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) (γ : ℝ) : 0 ≤ constellationAWGNMutualInfoNat x γ := by
  rcases le_or_gt γ 0 with hγ | hγ
  · rw [constellationAWGNMutualInfoNat_of_nonpos x hγ]
  · set v : ℝ := γ⁻¹
    have hv : 0 < v := inv_pos.mpr hγ
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hkl : ∀ i : ι, 0 ≤ ∫ z : ℂ, complexAWGNKernelDensity v (z - x i) *
        Real.log (complexAWGNKernelDensity v (z - x i) /
          constellationMixtureDensity x v z) := fun i ↦ by
      have hle : ∀ z : ℂ, complexAWGNKernelDensity v (z - x i) -
          constellationMixtureDensity x v z ≤ complexAWGNKernelDensity v (z - x i) *
            Real.log (complexAWGNKernelDensity v (z - x i) /
              constellationMixtureDensity x v z) := fun z ↦ by
        have hk := complexAWGNKernelDensity_pos hv (z - x i)
        have hp := constellationMixtureDensity_pos x hv z
        have hlog := Real.log_le_sub_one_of_pos (div_pos hp hk)
        rw [Real.log_div hp.ne' hk.ne'] at hlog
        have hlog' : 1 - constellationMixtureDensity x v z /
            complexAWGNKernelDensity v (z - x i) ≤
            Real.log (complexAWGNKernelDensity v (z - x i) / constellationMixtureDensity x v z) :=
          by rw [Real.log_div hk.ne' hp.ne']; linarith
        exact (le_of_eq (by field_simp [hk.ne'])).trans (mul_le_mul_of_nonneg_left hlog' hk.le)
      have hint_rhs : Integrable (fun z : ℂ ↦ complexAWGNKernelDensity v (z - x i) *
          Real.log (complexAWGNKernelDensity v (z - x i) /
            constellationMixtureDensity x v z)) :=
        ((integrable_kernel_mul_log_kernel hv (x i)).sub
          (integrable_kernel_mul_log_mixture x hv i)).congr (ae_of_all _ fun z ↦ by
          simp only [Pi.sub_apply, Real.log_div (complexAWGNKernelDensity_pos hv _).ne'
            (constellationMixtureDensity_pos x hv z).ne']; ring)
      have hint_lhs : Integrable (fun z : ℂ ↦ complexAWGNKernelDensity v (z - x i) -
          constellationMixtureDensity x v z) :=
        (integrable_complexAWGNKernelDensity hv (x i)).sub
          (integrable_constellationMixtureDensity x hv)
      have h0 : ∫ z : ℂ, (complexAWGNKernelDensity v (z - x i) -
          constellationMixtureDensity x v z) = 0 := by
        rw [integral_sub (integrable_complexAWGNKernelDensity hv (x i))
            (integrable_constellationMixtureDensity x hv),
          integral_complexAWGNKernelDensity hv (x i),
          integral_constellationMixtureDensity x hv, sub_self]
      linarith [integral_mono hint_lhs hint_rhs hle]
    have hlogK_eval : ∀ i : ι, ∫ z : ℂ, complexAWGNKernelDensity v (z - x i) *
          Real.log (complexAWGNKernelDensity v (z - x i)) = -(1 + Real.log (Real.pi * v)) :=
      fun i ↦ by
      rw [← integral_add_left_eq_self (fun z ↦ complexAWGNKernelDensity v (z - x i) *
          Real.log (complexAWGNKernelDensity v (z - x i))) (x i)]
      simp_rw [add_sub_cancel_left]
      rw [show (fun n : ℂ ↦ complexAWGNKernelDensity v n *
            Real.log (complexAWGNKernelDensity v n)) =
          fun n ↦ complexAWGNKernelDensity v (n - 0) • (-Real.log (Real.pi * v) - ‖n‖ ^ 2 / v)
          from funext fun n ↦ by
            rw [sub_zero, smul_eq_mul, complexAWGNKernelDensity_apply,
              Real.log_mul (inv_ne_zero (mul_pos Real.pi_pos hv).ne') (Real.exp_pos _).ne',
              Real.log_inv, Real.log_exp]; simp only [Complex.normSq_eq_norm_sq]; ring,
        ← integral_complexGaussian1D 0 hv, integral_sub (integrable_const _)
          ((integrable_norm_sq_complexGaussian1D 0 v).div_const v),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div,
        integral_norm_sq_complexGaussian1D hv.le, div_self hv.ne']
      ring
    have heq_mi : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        ∫ z : ℂ, complexAWGNKernelDensity v (z - x i) *
          Real.log (complexAWGNKernelDensity v (z - x i) /
            constellationMixtureDensity x v z) = constellationAWGNMutualInfoNat x γ := by
      have hterm : ∀ i : ι, ∫ z : ℂ, complexAWGNKernelDensity v (z - x i) *
          Real.log (complexAWGNKernelDensity v (z - x i) / constellationMixtureDensity x v z) =
          -(1 + Real.log (Real.pi * v)) - ∫ z : ℂ, complexAWGNKernelDensity v (z - x i) *
            Real.log (constellationMixtureDensity x v z) := fun i ↦ by
        rw [show (fun z ↦ complexAWGNKernelDensity v (z - x i) *
              Real.log (complexAWGNKernelDensity v (z - x i) /
                constellationMixtureDensity x v z)) =
            fun z ↦ complexAWGNKernelDensity v (z - x i) *
              Real.log (complexAWGNKernelDensity v (z - x i)) -
              complexAWGNKernelDensity v (z - x i) * Real.log (constellationMixtureDensity x v z)
            from funext fun z ↦ by
              rw [Real.log_div (complexAWGNKernelDensity_pos hv _).ne'
                (constellationMixtureDensity_pos x hv z).ne']; ring,
          integral_sub (integrable_kernel_mul_log_kernel hv (x i))
            (integrable_kernel_mul_log_mixture x hv i), hlogK_eval i]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_sub]
      rw [show (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * -(1 + Real.log (Real.pi * v))) =
          -(1 + Real.log (Real.pi * v)) by field_simp [hcard_pos.ne'],
        constellationAWGNMutualInfoNat_eq_entropy x hγ,
        show (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ z : ℂ, complexAWGNKernelDensity v (z - x i) *
            Real.log (constellationMixtureDensity x v z) =
          ∫ z : ℂ, constellationMixtureDensity x v z *
            Real.log (constellationMixtureDensity x v z) by
          rw [← integral_finsetSum _ fun i _ ↦ integrable_kernel_mul_log_mixture x hv i,
            ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun z ↦ by
            dsimp only; rw [constellationMixtureDensity_apply, mul_assoc, Finset.sum_mul])]
      ring
    linarith [mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι)))
      (Finset.sum_nonneg (s := Finset.univ) fun (i : ι) _ ↦ hkl i)]

/-- Nonnegativity of `constellationAWGNMutualInfoBits` for all `γ : ℝ`. -/
theorem constellationAWGNMutualInfoBits_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) (γ : ℝ) : 0 ≤ constellationAWGNMutualInfoBits x γ :=
  div_nonneg (constellationAWGNMutualInfoNat_nonneg x γ) (Real.log_pos one_lt_two).le

/-- Upper bound `constellationAWGNMutualInfoNat x γ ≤ Real.log (Fintype.card ι)`. -/
theorem constellationAWGNMutualInfoNat_le_log_card {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) (γ : ℝ) : constellationAWGNMutualInfoNat x γ ≤ Real.log (Fintype.card ι) := by
  rcases le_or_gt γ 0 with hγ | hγ
  · rw [constellationAWGNMutualInfoNat_of_nonpos x hγ]
    exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos)
  · rw [constellationAWGNMutualInfoNat_of_pos x hγ]
    have hlog_nn : ∀ i : ι, 0 ≤ ∫ n : ℂ, Real.log (∑ j : ι,
        Real.exp (-γ * (Complex.normSq (x i - x j + n) - Complex.normSq n)))
        ∂complexGaussian1D 0 γ⁻¹ := fun i ↦ integral_nonneg fun n ↦ Real.log_nonneg (by
      rw [show (1 : ℝ) = Real.exp (-γ * (Complex.normSq (x i - x i + n) - Complex.normSq n)) by
        simp]
      exact Finset.single_le_sum
        (f := fun j : ι ↦ Real.exp (-γ * (Complex.normSq (x i - x j + n) - Complex.normSq n)))
        (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i))
    linarith [mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι)))
      (Finset.sum_nonneg (s := Finset.univ) fun (i : ι) _ ↦ hlog_nn i)]

/-- Upper bound `constellationAWGNMutualInfoBits x γ ≤ Real.logb 2 (Fintype.card ι)`. -/
theorem constellationAWGNMutualInfoBits_le_logb_card {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) (γ : ℝ) :
    constellationAWGNMutualInfoBits x γ ≤ Real.logb 2 (Fintype.card ι) :=
  div_le_div_of_nonneg_right (constellationAWGNMutualInfoNat_le_log_card x γ)
    (Real.log_pos one_lt_two).le

/-- Strictly below alphabet entropy when `1 < Fintype.card ι` and `0 < γ`. -/
theorem constellationAWGNMutualInfoNat_lt_log_card {ι : Type*} [Fintype ι]
    (hcard : 1 < Fintype.card ι) (x : ι → ℂ) {γ : ℝ} (hγ : 0 < γ) :
    constellationAWGNMutualInfoNat x γ < Real.log (Fintype.card ι) := by
  classical
  have instNe : Nonempty ι := Fintype.card_pos_iff.mp (zero_lt_one.trans hcard)
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hcard
  have hv : 0 < γ⁻¹ := inv_pos.mpr hγ
  let f : ι → ℂ → ℝ := fun k n ↦ Real.log (∑ m : ι,
    Real.exp (-γ * (Complex.normSq (x k - x m + n) - Complex.normSq n)))
  have hf_nn : ∀ k n, 0 ≤ f k n := fun k n ↦ Real.log_nonneg (by
    rw [show (1 : ℝ) = Real.exp (-γ * (Complex.normSq (x k - x k + n) - Complex.normSq n)) by
      simp]
    exact Finset.single_le_sum
      (f := fun m : ι ↦ Real.exp (-γ * (Complex.normSq (x k - x m + n) - Complex.normSq n)))
      (fun m _ ↦ (Real.exp_pos _).le) (Finset.mem_univ k))
  have hfi_pos : ∀ n : ℂ, 0 < f i n := fun n ↦ Real.log_pos (by
    have hpair : 1 + Real.exp (-γ * (Complex.normSq (x i - x j + n) - Complex.normSq n)) ≤
        ∑ m : ι, Real.exp (-γ * (Complex.normSq (x i - x m + n) - Complex.normSq n)) := by
      rw [show (1 : ℝ) = Real.exp (-γ * (Complex.normSq (x i - x i + n) - Complex.normSq n)) by
          simp, ← Finset.sum_pair hij (f := fun m ↦
          Real.exp (-γ * (Complex.normSq (x i - x m + n) - Complex.normSq n)))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun m _ _ ↦ (Real.exp_pos _).le
    linarith [Real.exp_pos (-γ * (Complex.normSq (x i - x j + n) - Complex.normSq n))])
  have hint_pos : 0 < ∫ n : ℂ, f i n ∂complexGaussian1D 0 γ⁻¹ := by
    rw [integral_complexGaussian1D 0 hv]
    have hfun_pos : ∀ n : ℂ, 0 < complexAWGNKernelDensity γ⁻¹ (n - 0) • f i n :=
      fun n ↦ mul_pos (complexAWGNKernelDensity_pos hv _) (hfi_pos n)
    have hsupp : Function.support (fun n : ℂ ↦ complexAWGNKernelDensity γ⁻¹ (n - 0) • f i n) =
        Set.univ := Set.ext fun n ↦ by
      simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq]; exact (hfun_pos n).ne'
    rw [integral_pos_iff_support_of_nonneg (fun n ↦ (hfun_pos n).le)
      ((integrable_complexGaussian1D_iff 0 hv (f i)).mp (integrable_log_ratioSum x hγ i)), hsupp]
    simp
  have hsum_pos : 0 < ∑ k : ι, ∫ n : ℂ, f k n ∂complexGaussian1D 0 γ⁻¹ := lt_of_lt_of_le hint_pos
    (Finset.single_le_sum (f := fun k : ι ↦ ∫ n : ℂ, f k n ∂complexGaussian1D 0 γ⁻¹)
      (fun k _ ↦ integral_nonneg (hf_nn k)) (Finset.mem_univ i))
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (zero_lt_one.trans hcard)
  rw [constellationAWGNMutualInfoNat_of_pos x hγ]
  linarith [mul_pos (inv_pos.mpr hcard_pos) hsum_pos]

/-- Strictly below alphabet bit entropy when `1 < Fintype.card ι` and `0 < γ`. -/
theorem constellationAWGNMutualInfoBits_lt_logb_card {ι : Type*} [Fintype ι]
    (hcard : 1 < Fintype.card ι) (x : ι → ℂ) {γ : ℝ} (hγ : 0 < γ) :
    constellationAWGNMutualInfoBits x γ < Real.logb 2 (Fintype.card ι) :=
  div_lt_div_of_pos_right (constellationAWGNMutualInfoNat_lt_log_card hcard x hγ)
    (Real.log_pos one_lt_two)

end MutualInfo

/-! ### 4. Gaussian-input reference MMSE -/

section GaussianReference

/-- MMSE `(1 + γ)⁻¹` of a unit-variance proper complex Gaussian input over the scalar complex AWGN
channel at SNR `γ : ℝ`. -/
def complexGaussianMMSE (γ : ℝ) : ℝ := (1 + γ)⁻¹

/-- Definitional unfolding of `complexGaussianMMSE`. -/
theorem complexGaussianMMSE_def : complexGaussianMMSE = fun γ : ℝ ↦ (1 + γ)⁻¹ := (rfl)

/-- Pointwise evaluation of `complexGaussianMMSE`. -/
@[simp, grind =]
theorem complexGaussianMMSE_apply (γ : ℝ) : complexGaussianMMSE γ = (1 + γ)⁻¹ := (rfl)

/-- High-SNR normalization limit `γ * complexGaussianMMSE γ → 1` as `γ → ∞`. -/
theorem tendsto_mul_complexGaussianMMSE_atTop :
    Tendsto (fun γ : ℝ ↦ γ * complexGaussianMMSE γ) atTop (𝓝 1) := by
  have hlim : Tendsto (fun γ : ℝ ↦ (γ⁻¹ + 1)⁻¹) atTop (𝓝 ((0 + 1)⁻¹)) :=
    (tendsto_inv_atTop_zero.add_const 1).inv₀ (by norm_num)
  rw [show (0 + 1 : ℝ)⁻¹ = 1 by norm_num] at hlim
  refine hlim.congr' (eventually_ge_atTop (1 : ℝ) |>.mono fun γ hγ ↦ ?_)
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  dsimp only
  rw [complexGaussianMMSE_apply]
  field_simp [hγ_pos.ne']

end GaussianReference

end InformationTheory
